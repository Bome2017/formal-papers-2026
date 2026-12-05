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

public import Papers.arxiv_2610_22073.ZStrongApproximationBase

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Independence.InfinitePi

/-!
# Strong Gaussian Approximation of `(Z_j)` via KMT (Section 3, Proposition 3.3)

Proves `prop_ASIP_for_Z` (`\label{prop: ASIP for Z}`) unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) using
`ProbabilityTheory.komlos_major_tusnady_strong_coupling`.

## Main results

- `Papers.«arxiv-2610.22073».prop_ASIP_for_Z`

## Source correspondence

`Strong_invariance_principle-2.tex` (`arXiv:2610.22073`):
- Section 3, Proposition 3.3 (`\label{prop: ASIP for Z}`, lines 556–623): `prop_ASIP_for_Z`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal BigOperators Topology

namespace Papers.arxiv_2610_22073

/-! ### 4. Tail Estimates and Unconditional Proposition 3.3 -/

section TailBounds

private lemma piece1_tail_bound {X : Type*} [MeasurableSpace X] {T : X → X} {μ : Measure X}
    [IsProbabilityMeasure μ] (fam : KosloffVolnyRademacherFamily T μ)
    (hT : MeasurePreserving T μ μ)
    {Q₀ : Measure E₀} [IsProbabilityMeasure Q₀]
    (hQ₀_fst : Q₀.map Prod.fst = Measure.infinitePi (fun _ : ℕ ↦ radDiffNormMeasure))
    (hQ₀_snd : Q₀.map Prod.snd = Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)) :
    ∃ (C₁ : ℝ) (N₁ : ℕ), 0 < C₁ ∧ ∀ n : ℕ, N₁ ≤ n →
      ((Measure.infinitePi (fun _ : ℕ ↦ Q₀)).prod
        (Measure.pi (fun _ : Fin 4 ↦ gaussianReal 0 (Real.toNNReal sigmaSq))))
        {q : Ω_Z | (n : ℝ) ^ ((5 : ℝ) / 12) <
          |∑ j ∈ Finset.Icc 1 3, zApprox j q - ∑ j ∈ Finset.Icc 1 3, yCoupled fam j q|} ≤
        ENNReal.ofReal (C₁ / (n : ℝ) ^ ((3 : ℝ) / 2)) := by
  let P_E := Measure.infinitePi (fun _ : ℕ ↦ Q₀)
  let P_U := Measure.pi (fun _ : Fin 4 ↦ gaussianReal 0 (Real.toNNReal sigmaSq))
  let P_Z := P_E.prod P_U
  have : IsProbabilityMeasure P_Z := inferInstance
  let B₁₂₃ : ℝ := 2 * ∑ j ∈ Finset.Icc 1 3, ∑ k ∈ kWindow j, aSeq k
  have hz_ae : ∀ᵐ q ∂P_Z, |∑ j ∈ Finset.Icc 1 3, zApprox j q| ≤ B₁₂₃ := by
    let idx : Finset (ℕ × ℕ) :=
      (Finset.Icc 1 3).biUnion fun j ↦ (kWindow j).image (fun k ↦ (k, j - pSeq k))
    have hcoord : ∀ p ∈ idx, ∀ᵐ q ∂P_Z, |(q.1 p.1).1 p.2| ≤ Real.sqrt 2 := by
      intro p _
      have hlaw := map_eval_coord_P_Z Prod.fst measurable_fst hQ₀_fst P_U p.1 p.2
      have hm : Measurable (fun q : Ω_Z ↦ (q.1 p.1).1 p.2) :=
        (measurable_pi_apply p.2).comp (measurable_fst.comp ((measurable_pi_apply p.1).comp
          measurable_fst))
      have hset : MeasurableSet {x : ℝ | |x| ≤ Real.sqrt 2} :=
        measurableSet_le continuous_abs.measurable measurable_const
      exact (ae_map_iff hm.aemeasurable hset).mp
        (hlaw.symm ▸ ae_abs_le_sqrt_two_radDiffNormMeasure)
    filter_upwards [(ae_ball_iff idx.countable_toSet).mpr hcoord] with q hq
    calc |∑ j ∈ Finset.Icc 1 3, zApprox j q|
        ≤ ∑ j ∈ Finset.Icc 1 3, |zApprox j q| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.Icc 1 3, ∑ k ∈ kWindow j,
            |Real.sqrt 2 * aSeq k * (q.1 k).1 (j - pSeq k)| := by
          gcongr with j hj; exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.Icc 1 3, ∑ k ∈ kWindow j, (Real.sqrt 2 * |aSeq k| * Real.sqrt 2) := by
          gcongr with j hj k hk
          rw [abs_mul, abs_mul, abs_of_pos (Real.sqrt_pos.mpr (by norm_num))]
          exact mul_le_mul_of_nonneg_left (hq (k, j - pSeq k)
            (Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_image.mpr ⟨k, hk, rfl⟩⟩)) (by positivity)
      _ = B₁₂₃ := by
          dsimp [B₁₂₃]; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hk2 : 2 ≤ k := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
          rw [abs_of_pos (aSeq_pos hk2)]
          calc Real.sqrt 2 * aSeq k * Real.sqrt 2
              = (Real.sqrt 2 * Real.sqrt 2) * aSeq k := by ring
            _ = 2 * aSeq k := by rw [Real.mul_self_sqrt (by norm_num)]
  let Y123 : Ω_Z → ℝ := fun q ↦ ∑ j ∈ Finset.Icc 1 3, yCoupled fam j q
  have hY123_meas : Measurable Y123 :=
    Finset.measurable_sum _ fun j _ ↦ measurable_yCoupled fam j
  have hY123_lp : MemLp Y123 4 P_Z := by
    have hcoord : ∀ j : ℕ, MemLp (yCoupled fam j) 4 P_Z := fun j ↦
      (memLp_id_gaussianReal (μ := 0) (v := Real.toNNReal sigmaSq) 4).comp_measurePreserving
        ⟨measurable_yCoupled fam j, map_yCoupled_eq fam hT hQ₀_snd j⟩
    have h123 : Y123 = fun q ↦ (yCoupled fam 1 q + yCoupled fam 2 q) + yCoupled fam 3 q := by
      ext q; dsimp [Y123]
      have : Finset.Icc 1 3 = {1, 2, 3} := by decide
      rw [this, Finset.sum_insert (by decide : 1 ∉ ({2, 3} : Finset ℕ)),
        Finset.sum_insert (by decide : 2 ∉ ({3} : Finset ℕ)), Finset.sum_singleton]; ring
    rw [h123]; exact ((hcoord 1).add (hcoord 2)).add (hcoord 3)
  let M₄ : ℝ := ∫ q, (Y123 q) ^ 4 ∂P_Z
  have hpow4 : ∀ q : Ω_Z, ‖Y123 q‖ ^ 4 = (Y123 q) ^ 4 := fun q ↦ by
    rw [Real.norm_eq_abs, show |Y123 q| ^ 4 = (|Y123 q| ^ 2) ^ 2 by ring, sq_abs]; ring
  have hint4 : Integrable (fun q : Ω_Z ↦ (Y123 q) ^ 4) P_Z := by
    simpa only [hpow4] using hY123_lp.integrable_norm_pow'
  rcases eventually_atTop.mp (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 5 / 12)).comp
      tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (2 * B₁₂₃))) with ⟨N₁, hN₁⟩
  refine ⟨16 * M₄ + 1, max N₁ 1, by positivity, fun n hn ↦ ?_⟩
  have hnN : N₁ ≤ n := (le_max_left _ _).trans hn
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hN₁n : 2 * B₁₂₃ ≤ (n : ℝ) ^ ((5 : ℝ) / 12) := hN₁ n hnN
  have hB_half : B₁₂₃ ≤ (n : ℝ) ^ ((5 : ℝ) / 12) / 2 := by linarith
  have hmono : P_Z {q : Ω_Z | (n : ℝ) ^ ((5 : ℝ) / 12) <
      |∑ j ∈ Finset.Icc 1 3, zApprox j q - ∑ j ∈ Finset.Icc 1 3, yCoupled fam j q|} ≤
      P_Z {q : Ω_Z | (n : ℝ) ^ ((5 : ℝ) / 12) / 2 < |Y123 q|} := by
    refine measure_mono_ae ?_
    filter_upwards [hz_ae] with q hzq hlt
    have htri : |∑ j ∈ Finset.Icc 1 3, zApprox j q - Y123 q| ≤
        |∑ j ∈ Finset.Icc 1 3, zApprox j q| + |Y123 q| := abs_sub _ _
    change (n : ℝ) ^ ((5 : ℝ) / 12) < |∑ j ∈ Finset.Icc 1 3, zApprox j q - Y123 q| at hlt
    linarith
  have hden4 : ((n : ℝ) ^ ((5 : ℝ) / 12) / 2) ^ 4 = (n : ℝ) ^ ((5 : ℝ) / 3) / 16 := by
    rw [div_pow, show (2 : ℝ) ^ 4 = 16 by norm_num, ← Real.rpow_natCast ((n : ℝ) ^ _),
      ← Real.rpow_mul hn_pos.le]; norm_num
  have ht4_pos : 0 < ((n : ℝ) ^ ((5 : ℝ) / 12) / 2) ^ 4 := by positivity
  have hmark : P_Z {q : Ω_Z | (n : ℝ) ^ ((5 : ℝ) / 12) / 2 < |Y123 q|} *
      ENNReal.ofReal (((n : ℝ) ^ ((5 : ℝ) / 12) / 2) ^ 4) ≤ ENNReal.ofReal M₄ := by
    rw [mul_comm]
    calc ENNReal.ofReal (((n : ℝ) ^ ((5 : ℝ) / 12) / 2) ^ 4) *
            P_Z {q : Ω_Z | (n : ℝ) ^ ((5 : ℝ) / 12) / 2 < |Y123 q|}
        ≤ ENNReal.ofReal (((n : ℝ) ^ ((5 : ℝ) / 12) / 2) ^ 4) *
            P_Z {q : Ω_Z | ENNReal.ofReal (((n : ℝ) ^ ((5 : ℝ) / 12) / 2) ^ 4) ≤
              ENNReal.ofReal ((Y123 q) ^ 4)} := by
          gcongr; intro hq; refine ENNReal.ofReal_le_ofReal ?_
          calc (((n : ℝ) ^ ((5 : ℝ) / 12) / 2) ^ 4) ≤ |Y123 _| ^ 4 :=
                pow_le_pow_left₀ (by positivity) hq.le 4
            _ = (Y123 _) ^ 4 := by rw [← Real.norm_eq_abs, hpow4]
      _ ≤ ∫⁻ q : Ω_Z, ENNReal.ofReal ((Y123 q) ^ 4) ∂P_Z :=
          mul_meas_ge_le_lintegral ((hY123_meas.pow_const 4).ennreal_ofReal) _
      _ = ENNReal.ofReal M₄ :=
          (ofReal_integral_eq_lintegral_ofReal hint4
            (Eventually.of_forall fun _ ↦ by positivity)).symm
  rw [← ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr ht4_pos).ne')
    (Or.inl ENNReal.ofReal_ne_top)] at hmark
  refine hmono.trans (hmark.trans ?_)
  rw [← ENNReal.ofReal_div_of_pos ht4_pos]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [hden4, div_div_eq_mul_div, mul_comm M₄ 16]
  have hM₄_nn : 0 ≤ M₄ := integral_nonneg fun q ↦ by positivity
  calc 16 * M₄ / (n : ℝ) ^ ((5 : ℝ) / 3)
      ≤ (16 * M₄ + 1) / (n : ℝ) ^ ((5 : ℝ) / 3) := by gcongr; linarith
    _ ≤ (16 * M₄ + 1) / (n : ℝ) ^ ((3 : ℝ) / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by norm_num))

private lemma log2_le_self_nonneg {x : ℝ} (hx : 0 ≤ x) : log2 x ≤ x := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · simp [log2_def]
  · have h1 : Real.log (x / 2) ≤ x / 2 - 1 := Real.log_le_sub_one_of_pos (half_pos hx_pos)
    have h2 : Real.log (x / 2) = Real.log x - Real.log 2 := Real.log_div hx_pos.ne' two_ne_zero
    have h3 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos zero_lt_two]
    have h4 : Real.log x ≤ Real.log 2 * x := by
      have : (2 / 3 : ℝ) * x ≤ Real.log 2 * x :=
        mul_le_mul_of_nonneg_right two_thirds_lt_log_two.le hx_pos.le
      linarith
    rw [log2_def]; exact (div_le_iff₀ log_two_pos).mpr (by linarith)

private lemma aSeq_le_one {k : ℕ} (hk : 2 ≤ k) : aSeq k ≤ 1 := by
  rw [aSeq_eq hk, one_div]
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlogk : 1 ≤ log2 k := by rw [← log2_two]; exact log2_le_log2 (by norm_num) hk_real
  exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by nlinarith))

private lemma sum_Icc_zApprox_sub_yTilde_eq (n : ℕ) (q : Ω_Z) :
    ∑ j ∈ Finset.Icc 4 n, (zApprox j q - yTilde j q) =
      ∑ k ∈ Finset.Icc 2 (Nat.floor ((log2 ((n : ℝ) + 1)) ^ 2)),
        Real.sqrt 2 * aSeq k *
          ∑ j ∈ (Finset.Icc 4 n).filter (fun j ↦ pSeq k ≤ j ∧ j ≤ dSeq k),
            ((q.1 k).1 (j - pSeq k) - (q.1 k).2 (j - pSeq k)) := by
  let K := Finset.Icc 2 (Nat.floor ((log2 ((n : ℝ) + 1)) ^ 2))
  have hj_eq : ∀ j ∈ Finset.Icc 4 n,
      zApprox j q - yTilde j q =
        ∑ k ∈ K,
          if pSeq k ≤ j ∧ j ≤ dSeq k then
            Real.sqrt 2 * aSeq k * ((q.1 k).1 (j - pSeq k) - (q.1 k).2 (j - pSeq k))
          else 0 := by
    intro j hj
    have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2
    rw [zApprox_apply, yTilde_apply, ← Finset.sum_sub_distrib]
    have hsub_term : ∀ k,
        Real.sqrt 2 * aSeq k * (q.1 k).1 (j - pSeq k) -
          Real.sqrt 2 * aSeq k * (q.1 k).2 (j - pSeq k) =
        Real.sqrt 2 * aSeq k * ((q.1 k).1 (j - pSeq k) - (q.1 k).2 (j - pSeq k)) :=
      fun k ↦ by ring
    simp_rw [hsub_term]
    symm; rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun k _ ↦ rfl
    ext k; simp only [K, Finset.mem_filter, Finset.mem_Icc, kWindow_def]
    constructor
    · rintro ⟨⟨hk2, _⟩, hpj, hjd⟩; exact ⟨⟨hk2, k_le_kUpperBound_of_pSeq_le hpj⟩, hpj, hjd⟩
    · rintro ⟨⟨hk2, _⟩, hpj, hjd⟩
      have hk_floor : k ≤ Nat.floor ((log2 ((n : ℝ) + 1)) ^ 2) :=
        Nat.le_floor (pSeq_le_iff.mp (hpj.trans hjn)).le
      exact ⟨⟨hk2, hk_floor⟩, hpj, hjd⟩
  rw [Finset.sum_congr rfl hj_eq, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]; symm; rw [Finset.sum_filter]

private lemma abs_sum_filter_diff_le_two_mul_eMaxDev (n k : ℕ) (e : E₀) :
    |∑ j ∈ (Finset.Icc 4 n).filter (fun j ↦ pSeq k ≤ j ∧ j ≤ dSeq k),
        (e.1 (j - pSeq k) - e.2 (j - pSeq k))| ≤
      2 * eMaxDev n e := by
  let S := (Finset.Icc 4 n).filter (fun j ↦ pSeq k ≤ j ∧ j ≤ dSeq k)
  let A : ℕ := max 4 (pSeq k)
  let B : ℕ := min n (dSeq k)
  have hS_eq : S = Finset.Icc A B := by
    ext j; simp only [S, A, B, Finset.mem_filter, Finset.mem_Icc]; omega
  by_cases hAB : A ≤ B
  · have hbij : ∑ j ∈ Finset.Icc A B, (e.1 (j - pSeq k) - e.2 (j - pSeq k)) =
        ∑ m ∈ Finset.Ico (A - pSeq k) (B - pSeq k + 1), (e.1 m - e.2 m) := by
      refine Finset.sum_bij (fun j _ ↦ j - pSeq k) ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_Icc] at hj; rw [Finset.mem_Ico]
        have hpA : pSeq k ≤ A := le_max_right _ _; omega
      · intro j₁ hj₁ j₂ hj₂ heq
        rw [Finset.mem_Icc] at hj₁ hj₂
        have hpA : pSeq k ≤ A := le_max_right _ _; omega
      · intro m hm
        rw [Finset.mem_Ico] at hm
        refine ⟨m + pSeq k, Finset.mem_Icc.mpr ?_, ?_⟩
        · have hpA : pSeq k ≤ A := le_max_right _ _; omega
        · omega
      · intro _ _; rfl
    rw [show (Finset.Icc 4 n).filter (fun j ↦ pSeq k ≤ j ∧ j ≤ dSeq k) = S from rfl, hS_eq, hbij]
    have hBn : B ≤ n := min_le_left _ _
    exact abs_sum_Ico_le_two_mul_eMaxDev (by omega) (by omega) e
  · have hemp : S = ∅ := by rw [hS_eq]; exact Finset.Icc_eq_empty hAB
    rw [show (Finset.Icc 4 n).filter (fun j ↦ pSeq k ≤ j ∧ j ≤ dSeq k) = S from rfl, hemp,
      Finset.sum_empty, abs_zero]
    exact mul_nonneg (by norm_num) (eMaxDev_nonneg n e)

private lemma piece2_tail_bound {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P₀] {ξ : ℕ → Ω₀ → ℝ} {W : ℝ≥0 → Ω₀ → ℝ}
    {C_KMT K_KMT lam_KMT : ℝ}
    (hC_pos : 0 < C_KMT) (hK_pos : 0 < K_KMT) (hlam_pos : 0 < lam_KMT)
    (hξ : ∀ m, AEMeasurable (ξ m) P₀) (hW : IsBrownianReal W P₀)
    (htail : ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, 0 ≤ x →
      P₀.real {ω | C_KMT * Real.log (n : ℝ) + x < kmtMaxDeviation ξ W n ω} ≤
        K_KMT * Real.exp (-lam_KMT * x)) :
    let Q₀ := P₀.map (kmtPushMap ξ W)
    ∃ (C₂ : ℝ) (N₂ : ℕ), 0 < C₂ ∧ ∀ n : ℕ, N₂ ≤ n →
      ((Measure.infinitePi (fun _ : ℕ ↦ Q₀)).prod
        (Measure.pi (fun _ : Fin 4 ↦ gaussianReal 0 (Real.toNNReal sigmaSq))))
        {q : Ω_Z | (n : ℝ) ^ ((5 : ℝ) / 12) <
          |∑ j ∈ Finset.Icc 4 n, zApprox j q - ∑ j ∈ Finset.Icc 4 n, yTilde j q|} ≤
        ENNReal.ofReal (C₂ / (n : ℝ) ^ ((3 : ℝ) / 2)) := by
  intro Q₀
  have hpush := aemeasurable_kmtPushMap hξ (fun t ↦ hW.toIsPreBrownianReal.aemeasurable t)
  have : IsProbabilityMeasure Q₀ :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hpush MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  let P_E := Measure.infinitePi (fun _ : ℕ ↦ Q₀)
  let P_U := Measure.pi (fun _ : Fin 4 ↦ gaussianReal 0 (Real.toNNReal sigmaSq))
  let P_Z := P_E.prod P_U
  let C_det : ℝ := 2 * Real.sqrt 2 * (C_KMT + 5 / lam_KMT) / (Real.log 2) ^ 2
  have hC_det_pos : 0 < C_det := by positivity [log_two_pos]
  have hev_det : ∀ᶠ n : ℕ in atTop,
      C_det * (Real.log ((n : ℝ) + 1)) ^ 3 ≤ (n : ℝ) ^ ((5 : ℝ) / 12) := by
    have hpow_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / 6)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 6)).comp tendsto_natCast_atTop_atTop
    filter_upwards [hpow_lim.eventually (eventually_ge_atTop (C_det * 12 ^ 3 * 2)),
      eventually_ge_atTop 1] with n hn_pow hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hn1_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
    have hlog_le : Real.log ((n : ℝ) + 1) ≤ 12 * ((n : ℝ) + 1) ^ ((1 : ℝ) / 12) := by
      have ha_pos : 0 < ((n : ℝ) + 1) ^ ((1 : ℝ) / 12) := Real.rpow_pos_of_pos hn1_pos _
      have h1 := Real.log_le_sub_one_of_pos ha_pos
      have h2 := Real.log_rpow hn1_pos ((1 : ℝ) / 12)
      linarith
    have hlog_bd : Real.log ((n : ℝ) + 1) ≤
        12 * (2 : ℝ) ^ ((1 : ℝ) / 12) * (n : ℝ) ^ ((1 : ℝ) / 12) :=
      calc Real.log ((n : ℝ) + 1) ≤ 12 * ((n : ℝ) + 1) ^ ((1 : ℝ) / 12) := hlog_le
        _ ≤ 12 * (2 * (n : ℝ)) ^ ((1 : ℝ) / 12) := by gcongr; linarith
        _ = 12 * (2 : ℝ) ^ ((1 : ℝ) / 12) * (n : ℝ) ^ ((1 : ℝ) / 12) := by
            rw [Real.mul_rpow (by norm_num) hn_pos.le]; ring
    have hcube : (Real.log ((n : ℝ) + 1)) ^ 3 ≤ 12 ^ 3 * 2 * (n : ℝ) ^ ((1 : ℝ) / 4) := by
      calc (Real.log ((n : ℝ) + 1)) ^ 3
          ≤ (12 * (2 : ℝ) ^ ((1 : ℝ) / 12) * (n : ℝ) ^ ((1 : ℝ) / 12)) ^ 3 :=
            pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog_bd 3
        _ = 12 ^ 3 * ((2 : ℝ) ^ ((1 : ℝ) / 12)) ^ (3 : ℕ) *
              ((n : ℝ) ^ ((1 : ℝ) / 12)) ^ (3 : ℕ) := by ring
        _ = 12 ^ 3 * (2 : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4) := by
            rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num),
              ← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le]; norm_num
        _ ≤ 12 ^ 3 * 2 * (n : ℝ) ^ ((1 : ℝ) / 4) := by
            have h2le : (2 : ℝ) ^ ((1 : ℝ) / 4) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            rw [Real.rpow_one] at h2le; gcongr
    calc C_det * (Real.log ((n : ℝ) + 1)) ^ 3
        ≤ C_det * (12 ^ 3 * 2 * (n : ℝ) ^ ((1 : ℝ) / 4)) :=
          mul_le_mul_of_nonneg_left hcube hC_det_pos.le
      _ = (C_det * 12 ^ 3 * 2) * (n : ℝ) ^ ((1 : ℝ) / 4) := by ring
      _ ≤ (n : ℝ) ^ ((1 : ℝ) / 6) * (n : ℝ) ^ ((1 : ℝ) / 4) :=
          mul_le_mul_of_nonneg_right hn_pow (Real.rpow_nonneg hn_pos.le _)
      _ = (n : ℝ) ^ ((5 : ℝ) / 12) := by rw [← Real.rpow_add hn_pos]; norm_num
  rw [eventually_atTop] at hev_det
  rcases hev_det with ⟨N₂, hN₂⟩
  refine ⟨K_KMT, max N₂ 1, hK_pos, fun n hn ↦ ?_⟩
  have hnN : N₂ ≤ n := (le_max_left _ _).trans hn
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  let K_n : Finset ℕ := Finset.Icc 2 (Nat.floor ((log2 ((n : ℝ) + 1)) ^ 2))
  let x : ℝ := (5 / lam_KMT) * Real.log ((n : ℝ) + 1)
  have hx_nn : 0 ≤ x := mul_nonneg (by positivity) (Real.log_nonneg (by linarith))
  let B_kmt : ℝ := C_KMT * Real.log ((n + 1 : ℕ) : ℝ) + x
  have hB_eq : B_kmt = (C_KMT + 5 / lam_KMT) * Real.log ((n : ℝ) + 1) := by
    dsimp [B_kmt, x]; push_cast; ring
  have hB_nn : 0 ≤ B_kmt := by
    rw [hB_eq]; exact mul_nonneg (by positivity) (Real.log_nonneg (by linarith))
  let E_bad : Set Ω_Z := ⋃ k ∈ K_n, {q : Ω_Z | B_kmt < eMaxDev n (q.1 k)}
  have hcard_le : (K_n.card : ℝ) ≤ (log2 ((n : ℝ) + 1)) ^ 2 := by
    have hcard_nat : K_n.card ≤ Nat.floor ((log2 ((n : ℝ) + 1)) ^ 2) := by
      dsimp [K_n]; rw [Nat.card_Icc]; omega
    calc (K_n.card : ℝ) ≤ (Nat.floor ((log2 ((n : ℝ) + 1)) ^ 2) : ℝ) := by exact_mod_cast hcard_nat
      _ ≤ (log2 ((n : ℝ) + 1)) ^ 2 := Nat.floor_le (sq_nonneg _)
  have hsub : {q : Ω_Z | (n : ℝ) ^ ((5 : ℝ) / 12) <
      |∑ j ∈ Finset.Icc 4 n, zApprox j q - ∑ j ∈ Finset.Icc 4 n, yTilde j q|} ⊆ E_bad := by
    intro q hq
    by_contra hnot
    simp only [E_bad, mem_iUnion, mem_ofPred_eq, not_exists, not_lt] at hnot
    have hsum_le : |∑ j ∈ Finset.Icc 4 n, zApprox j q - ∑ j ∈ Finset.Icc 4 n, yTilde j q| ≤
        (K_n.card : ℝ) * (2 * Real.sqrt 2 * B_kmt) := by
      rw [← Finset.sum_sub_distrib, sum_Icc_zApprox_sub_yTilde_eq]
      calc |∑ k ∈ K_n, Real.sqrt 2 * aSeq k *
              ∑ j ∈ (Finset.Icc 4 n).filter (fun j ↦ pSeq k ≤ j ∧ j ≤ dSeq k),
                ((q.1 k).1 (j - pSeq k) - (q.1 k).2 (j - pSeq k))|
          ≤ ∑ k ∈ K_n, |Real.sqrt 2 * aSeq k *
              ∑ j ∈ (Finset.Icc 4 n).filter (fun j ↦ pSeq k ≤ j ∧ j ≤ dSeq k),
                ((q.1 k).1 (j - pSeq k) - (q.1 k).2 (j - pSeq k))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ K_n, (2 * Real.sqrt 2 * B_kmt) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
            rw [abs_mul, abs_mul, abs_of_pos (Real.sqrt_pos.mpr (by norm_num)),
              abs_of_pos (aSeq_pos hk2)]
            have ha1 : aSeq k ≤ 1 := aSeq_le_one hk2
            have hdev : |∑ j ∈ (Finset.Icc 4 n).filter (fun j ↦ pSeq k ≤ j ∧ j ≤ dSeq k),
                ((q.1 k).1 (j - pSeq k) - (q.1 k).2 (j - pSeq k))| ≤ 2 * B_kmt :=
              (abs_sum_filter_diff_le_two_mul_eMaxDev n k (q.1 k)).trans
                (mul_le_mul_of_nonneg_left (hnot k hk) (by norm_num))
            calc Real.sqrt 2 * aSeq k *
                  |∑ j ∈ (Finset.Icc 4 n).filter (fun j ↦ pSeq k ≤ j ∧ j ≤ dSeq k),
                    ((q.1 k).1 (j - pSeq k) - (q.1 k).2 (j - pSeq k))|
                ≤ Real.sqrt 2 * 1 * (2 * B_kmt) := by gcongr
              _ = 2 * Real.sqrt 2 * B_kmt := by ring
        _ = (K_n.card : ℝ) * (2 * Real.sqrt 2 * B_kmt) := by simp
    have hdet_le : (K_n.card : ℝ) * (2 * Real.sqrt 2 * B_kmt) ≤
        C_det * (Real.log ((n : ℝ) + 1)) ^ 3 := by
      calc (K_n.card : ℝ) * (2 * Real.sqrt 2 * B_kmt)
          ≤ (log2 ((n : ℝ) + 1)) ^ 2 * (2 * Real.sqrt 2 * B_kmt) :=
            mul_le_mul_of_nonneg_right hcard_le (by positivity)
        _ = C_det * (Real.log ((n : ℝ) + 1)) ^ 3 := by
            rw [hB_eq, log2_def]; dsimp [C_det]; ring
    simp only [mem_ofPred_eq] at hq
    linarith [hN₂ n hnN]
  have hprob_k : ∀ k ∈ K_n,
      P_Z {q : Ω_Z | B_kmt < eMaxDev n (q.1 k)} ≤
        ENNReal.ofReal (K_KMT * Real.exp (-lam_KMT * x)) := by
    intro k _
    have hmk : Measurable (fun q : Ω_Z ↦ q.1 k) := (measurable_pi_apply k).comp measurable_fst
    have hmp : P_Z.map (fun q : Ω_Z ↦ q.1 k) = Q₀ := by
      have hc : (fun q : Ω_Z ↦ q.1 k) = (fun ω : ℕ → E₀ ↦ ω k) ∘ Prod.fst := rfl
      rw [hc, ← Measure.map_map (measurable_pi_apply k) measurable_fst,
        measurePreserving_fst.map_eq, Measure.infinitePi_map_eval]
    have hset : MeasurableSet {e : E₀ | B_kmt < eMaxDev n e} :=
      measurableSet_lt measurable_const (measurable_eMaxDev n)
    have hpre : {q : Ω_Z | B_kmt < eMaxDev n (q.1 k)} =
        (fun q : Ω_Z ↦ q.1 k) ⁻¹' {e : E₀ | B_kmt < eMaxDev n e} := rfl
    rw [hpre, ← Measure.map_apply hmk hset, hmp]
    exact kmtPushMap_tail_bound hξ hW htail n hx_nn
  have hprob_bad : P_Z E_bad ≤
      (K_n.card : ℝ≥0∞) * ENNReal.ofReal (K_KMT * Real.exp (-lam_KMT * x)) := by
    calc P_Z E_bad
        ≤ ∑ k ∈ K_n, P_Z {q : Ω_Z | B_kmt < eMaxDev n (q.1 k)} := measure_biUnion_finset_le _ _
      _ ≤ ∑ _k ∈ K_n, ENNReal.ofReal (K_KMT * Real.exp (-lam_KMT * x)) :=
          Finset.sum_le_sum hprob_k
      _ = (K_n.card : ℝ≥0∞) * ENNReal.ofReal (K_KMT * Real.exp (-lam_KMT * x)) := by simp
  refine (measure_mono hsub).trans (hprob_bad.trans ?_)
  rw [show (K_n.card : ℝ≥0∞) = ENNReal.ofReal (K_n.card : ℝ) from by simp,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hexp_eq : Real.exp (-lam_KMT * x) = ((n : ℝ) + 1)⁻¹ ^ 5 := by
    have harg : -lam_KMT * x = -((5 : ℕ) * Real.log ((n : ℝ) + 1)) := by
      dsimp [x]; field_simp [hlam_pos.ne']
    rw [harg, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by linarith), inv_pow]
  have hlog2_sq_le : (log2 ((n : ℝ) + 1)) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 := by
    have hlog2_le : log2 ((n : ℝ) + 1) ≤ (n : ℝ) + 1 := log2_le_self_nonneg (by linarith)
    have hlog2_nn : 0 ≤ log2 ((n : ℝ) + 1) := log2_nonneg (by linarith)
    gcongr
  rw [hexp_eq]
  calc (K_n.card : ℝ) * (K_KMT * ((n : ℝ) + 1)⁻¹ ^ 5)
      ≤ ((n : ℝ) + 1) ^ 2 * (K_KMT * ((n : ℝ) + 1)⁻¹ ^ 5) :=
        mul_le_mul_of_nonneg_right (hcard_le.trans hlog2_sq_le) (by positivity)
    _ = K_KMT / ((n : ℝ) + 1) ^ 3 := by
        rw [inv_pow]; field_simp [(by linarith : (n : ℝ) + 1 ≠ 0)]
    _ ≤ K_KMT / (n : ℝ) ^ ((3 : ℝ) / 2) := by
        apply div_le_div_of_nonneg_left hK_pos.le (by positivity)
        calc (n : ℝ) ^ ((3 : ℝ) / 2) ≤ (n : ℝ) ^ (3 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by norm_num)
          _ = (n : ℝ) ^ (3 : ℕ) := Real.rpow_natCast _ 3
          _ ≤ ((n : ℝ) + 1) ^ (3 : ℕ) := by gcongr; linarith

private lemma piece3_tail_bound {X : Type*} [MeasurableSpace X] {T : X → X} {μ : Measure X}
    [IsProbabilityMeasure μ] (fam : KosloffVolnyRademacherFamily T μ)
    (hT : MeasurePreserving T μ μ)
    {b : ℕ → ℝ} (hb_pos : ∀ᶠ n : ℕ in atTop, 0 < b n)
    (hb_scale : Tendsto (fun n : ℕ ↦ b n * Real.sqrt (log2 (log2 n))) atTop atTop)
    {Q₀ : Measure E₀} [IsProbabilityMeasure Q₀]
    (hQ₀_snd : Q₀.map Prod.snd = Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)) :
    ∃ (C₃ : ℝ) (N₃ : ℕ), 0 < C₃ ∧ ∀ n : ℕ, N₃ ≤ n →
      ((Measure.infinitePi (fun _ : ℕ ↦ Q₀)).prod
        (Measure.pi (fun _ : Fin 4 ↦ gaussianReal 0 (Real.toNNReal sigmaSq))))
        {q : Ω_Z | Real.sqrt n * b n / 3 <
          |∑ j ∈ Finset.Icc 4 n, yTilde j q - ∑ j ∈ Finset.Icc 4 n, yCoupled fam j q|} ≤
        ENNReal.ofReal (C₃ / (n : ℝ) ^ ((3 : ℝ) / 2)) := by
  let P_E := Measure.infinitePi (fun _ : ℕ ↦ Q₀)
  let P_U := Measure.pi (fun _ : Fin 4 ↦ gaussianReal 0 (Real.toNNReal sigmaSq))
  let P_Z := P_E.prod P_U
  have : IsProbabilityMeasure P_Z := inferInstance
  have hP_U : iIndepFun (fun (i : Fin 4) (u : Fin 4 → ℝ) ↦ u i) P_U :=
    iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
  have hY_indep : iIndepFun (yCoupled fam) P_Z :=
    iIndepFun_yCoupled fam hQ₀_snd hP_U
  obtain ⟨C₀, N₀_var, hC₀_pos, hC₀⟩ := sum_norm_indepZ_sub_sigma_sq_le fam hT
  have hsq_lim : Tendsto (fun n : ℕ ↦ b n ^ 2 * log2 (log2 n)) atTop atTop := by
    rw [tendsto_atTop] at hb_scale ⊢
    intro B
    rcases eventually_atTop.mp (hb_scale (max (Real.sqrt (max B 0)) 1)) with ⟨N, hN⟩
    refine eventually_atTop.mpr ⟨max N 16, fun n hn ↦ ?_⟩
    have hn_real : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_right _ _).trans hn
    have hlogn : 4 ≤ log2 n := by rw [← log2_sixteen]; exact log2_le_log2 (by norm_num) hn_real
    have hloglogn : 2 ≤ log2 (log2 n) := by
      rw [← log2_four]; exact log2_le_log2 (by norm_num) hlogn
    have h1 := hN n ((le_max_left _ _).trans hn)
    have hpos1 : 0 ≤ max (Real.sqrt (max B 0)) 1 := by positivity
    have hmul : (max (Real.sqrt (max B 0)) 1) ^ 2 ≤
        (b n * Real.sqrt (log2 (log2 n))) ^ 2 := by nlinarith
    have hsq_id : (b n * Real.sqrt (log2 (log2 n))) ^ 2 = b n ^ 2 * log2 (log2 n) := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]
    have hmax_ge : B ≤ (max (Real.sqrt (max B 0)) 1) ^ 2 := by
      calc B ≤ max B 0 := le_max_left B 0
        _ = (Real.sqrt (max B 0)) ^ 2 := (Real.sq_sqrt (le_max_right B 0)).symm
        _ ≤ (max (Real.sqrt (max B 0)) 1) ^ 2 := by
            have := le_max_left (Real.sqrt (max B 0)) 1
            nlinarith [Real.sqrt_nonneg (max B 0)]
    linarith
  have hev_large : ∀ᶠ n : ℕ in atTop, 27 * C₀ * Real.log 2 ≤ b n ^ 2 * log2 (log2 n) :=
    hsq_lim.eventually (eventually_ge_atTop (27 * C₀ * Real.log 2))
  rw [eventually_atTop] at hb_pos hev_large
  rcases hb_pos with ⟨N₁, hN₁⟩
  rcases hev_large with ⟨N₂, hN₂⟩
  refine ⟨2, max (max N₁ N₂) (max N₀_var 16), by norm_num, fun n hn ↦ ?_⟩
  have hn1 : N₁ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hn2 : N₂ ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hn0v : N₀_var ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hn16 : 16 ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have hn_real : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
  have hlogn : 4 ≤ log2 n := by rw [← log2_sixteen]; exact log2_le_log2 (by norm_num) hn_real
  have hloglogn : 2 ≤ log2 (log2 n) := by rw [← log2_four]; exact log2_le_log2 (by norm_num) hlogn
  let r : ℕ → ℝ := fun j ↦ Real.sqrt (∫ x, (indepZ fam T j x) ^ 2 ∂μ) / sigma - 1
  have hdiff_eq : ∀ j ∈ Finset.Icc 4 n, ∀ q : Ω_Z,
      yTilde j q - yCoupled fam j q = r j * yCoupled fam j q := by
    intro j hj q
    have hj4 : 4 ≤ j := (Finset.mem_Icc.mp hj).1
    have hsqrt_ne : Real.sqrt (∫ x, (indepZ fam T j x) ^ 2 ∂μ) ≠ 0 :=
      (Real.sqrt_pos.mpr (integral_sq_indepZ_pos fam hT hj4)).ne'
    rw [yCoupled_of_le fam hj4 q]; dsimp [r]
    field_simp [sigma_pos.ne', hsqrt_ne]
  have hsum_eq : (fun q : Ω_Z ↦
      ∑ j ∈ Finset.Icc 4 n, yTilde j q - ∑ j ∈ Finset.Icc 4 n, yCoupled fam j q) =
      fun q : Ω_Z ↦ ∑ j ∈ Finset.Icc 4 n, r j * yCoupled fam j q := by
    ext q; rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j hj ↦ hdiff_eq j hj q
  let w : ℕ → ℝ≥0 := fun j ↦ Real.toNNReal (r j ^ 2) * Real.toNNReal sigmaSq
  have hw_coe : ∀ j : ℕ,
      (w j : ℝ) = (Real.sqrt (∫ x, (indepZ fam T j x) ^ 2 ∂μ) - sigma) ^ 2 := by
    intro j; simp only [w]
    rw [NNReal.coe_mul, Real.coe_toNNReal _ (sq_nonneg _),
      Real.coe_toNNReal _ sigmaSq_pos.le, ← sigma_sq]
    dsimp [r]; field_simp [sigma_pos.ne']
  have hsubg_term : ∀ j ∈ Finset.Icc 4 n,
      HasSubgaussianMGF (fun q : Ω_Z ↦ r j * yCoupled fam j q) (w j) P_Z := by
    intro j _
    have hlaw_j : HasLaw (yCoupled fam j) (gaussianReal 0 (Real.toNNReal sigmaSq)) P_Z :=
      ⟨(measurable_yCoupled fam j).aemeasurable, map_yCoupled_eq fam hT hQ₀_snd j⟩
    have hw_eq : w j = ⟨r j ^ 2, sq_nonneg (r j)⟩ * Real.toNNReal sigmaSq := by
      dsimp [w]; congr 1; apply NNReal.coe_injective
      rw [Real.coe_toNNReal _ (sq_nonneg _)]; rfl
    exact hw_eq ▸ (hasSubgaussianMGF_of_hasLaw_gaussianReal hlaw_j).const_mul (r j)
  have hsubg_sum : HasSubgaussianMGF (fun q : Ω_Z ↦ ∑ j ∈ Finset.Icc 4 n, r j * yCoupled fam j q)
      (∑ j ∈ Finset.Icc 4 n, w j) P_Z :=
    HasSubgaussianMGF.sum_of_iIndepFun
      (hY_indep.comp (fun j y ↦ r j * y) (fun _ ↦ measurable_const_mul _)) hsubg_term
  have hV_le : ((∑ j ∈ Finset.Icc 4 n, w j : ℝ≥0) : ℝ) ≤
      C₀ * (n : ℝ) / (log2 n * log2 (log2 n)) := by
    push_cast; simp_rw [hw_coe]; exact hC₀ n hn0v
  have ht_pos : 0 < Real.sqrt n * b n / 3 := by positivity [hN₁ n hn1]
  have hset_eq : {q : Ω_Z | Real.sqrt n * b n / 3 <
      |∑ j ∈ Finset.Icc 4 n, yTilde j q - ∑ j ∈ Finset.Icc 4 n, yCoupled fam j q|} =
      {q : Ω_Z | Real.sqrt n * b n / 3 < |∑ j ∈ Finset.Icc 4 n, r j * yCoupled fam j q|} := by
    ext q; simp [congrFun hsum_eq q]
  rw [hset_eq]
  refine (hasSubgaussianMGF_abs_tail_of_le hsubg_sum ht_pos hV_le).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have hexp_arg : (Real.sqrt n * b n / 3) ^ 2 / (2 * (C₀ * (n : ℝ) / (log2 n * log2 (log2 n)))) =
      (b n ^ 2 * log2 (log2 n)) / (18 * C₀) * log2 n := by
    have hsq : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt (by linarith)
    rw [div_pow, mul_pow, hsq]
    field_simp [hC₀_pos.ne', (by linarith : (n : ℝ) ≠ 0),
      (by linarith : log2 n ≠ 0), (by linarith : log2 (log2 n) ≠ 0)]
    ring
  have hlog_ge : ((3 : ℝ) / 2) * Real.log (n : ℝ) ≤
      (b n ^ 2 * log2 (log2 n)) / (18 * C₀) * log2 n := by
    have h1 : ((3 : ℝ) / 2) * Real.log 2 ≤ (b n ^ 2 * log2 (log2 n)) / (18 * C₀) := by
      rw [le_div_iff₀ (by positivity)]; linarith [hN₂ n hn2]
    have hmul := mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ log2 n)
    have hlog2_id : Real.log 2 * log2 n = Real.log (n : ℝ) := by
      rw [log2_def]; exact mul_div_cancel₀ _ log_two_pos.ne'
    linarith
  have hneg : -(Real.sqrt n * b n / 3) ^ 2 /
      (2 * (C₀ * (n : ℝ) / (log2 n * log2 (log2 n)))) =
      -((b n ^ 2 * log2 (log2 n)) / (18 * C₀) * log2 n) := by rw [neg_div, hexp_arg]
  have hexp_le : Real.exp (-((b n ^ 2 * log2 (log2 n)) / (18 * C₀) * log2 n)) ≤
      ((n : ℝ) ^ ((3 : ℝ) / 2))⁻¹ := by
    calc Real.exp (-((b n ^ 2 * log2 (log2 n)) / (18 * C₀) * log2 n))
        ≤ Real.exp (-(((3 : ℝ) / 2) * Real.log (n : ℝ))) := Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp (Real.log (n : ℝ) * ((3 : ℝ) / 2)))⁻¹ := by rw [Real.exp_neg]; congr 2; ring
      _ = ((n : ℝ) ^ ((3 : ℝ) / 2))⁻¹ := by
          rw [← Real.rpow_def_of_pos (by linarith : (0 : ℝ) < n)]
  rw [hneg]
  calc 2 * Real.exp (-((b n ^ 2 * log2 (log2 n)) / (18 * C₀) * log2 n))
      ≤ 2 * ((n : ℝ) ^ ((3 : ℝ) / 2))⁻¹ := mul_le_mul_of_nonneg_left hexp_le (by norm_num)
    _ = 2 / (n : ℝ) ^ ((3 : ℝ) / 2) := (div_eq_mul_inv _ _).symm

private lemma rate_n512_le_third_eventually {b : ℕ → ℝ}
    (hb_pos : ∀ᶠ n : ℕ in atTop, 0 < b n)
    (hb_scale : Tendsto (fun n : ℕ ↦ b n * Real.sqrt (log2 (log2 n))) atTop atTop) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ ((5 : ℝ) / 12) ≤ Real.sqrt n * b n / 3 := by
  have hrate_lim : Tendsto (fun n : ℕ ↦ b n * (n : ℝ) ^ ((1 : ℝ) / 12)) atTop atTop := by
    have hlog_le : ∀ᶠ n : ℕ in atTop, Real.sqrt (log2 (log2 n)) ≤ (n : ℝ) ^ ((1 : ℝ) / 12) := by
      have hpow_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / 12)) atTop atTop :=
        (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 12)).comp tendsto_natCast_atTop_atTop
      filter_upwards [hpow_lim.eventually (eventually_ge_atTop 18), eventually_ge_atTop 16] with
        n hn18 hn16
      have hn_real : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
      have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
      have hlogn : 4 ≤ log2 n := by rw [← log2_sixteen]; exact log2_le_log2 (by norm_num) hn_real
      have hloglogn : 2 ≤ log2 (log2 n) := by
        rw [← log2_four]; exact log2_le_log2 (by norm_num) hlogn
      have hll_le_ln : log2 (log2 n) ≤ (3 / 2) * Real.log (n : ℝ) := by
        have h1 : log2 (log2 n) ≤ log2 n := log2_le_self_nonneg (by linarith)
        have h2 : log2 n ≤ (3 / 2) * Real.log (n : ℝ) := by
          rw [log2_def, div_le_iff₀ log_two_pos]
          nlinarith [two_thirds_lt_log_two, Real.log_nonneg (by linarith : (1 : ℝ) ≤ n)]
        exact h1.trans h2
      have hlog_pow : Real.log ((n : ℝ) ^ ((1 : ℝ) / 12)) =
          ((1 : ℝ) / 12) * Real.log (n : ℝ) := Real.log_rpow hn_pos _
      have hlog_le1 : Real.log ((n : ℝ) ^ ((1 : ℝ) / 12)) ≤ (n : ℝ) ^ ((1 : ℝ) / 12) := by
        linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos ((1 : ℝ) / 12))]
      have hln_le : (3 / 2) * Real.log (n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 6) := by
        calc (3 / 2) * Real.log (n : ℝ) ≤ 18 * (n : ℝ) ^ ((1 : ℝ) / 12) := by linarith
          _ ≤ (n : ℝ) ^ ((1 : ℝ) / 12) * (n : ℝ) ^ ((1 : ℝ) / 12) :=
              mul_le_mul_of_nonneg_right hn18 (Real.rpow_nonneg hn_pos.le _)
          _ = (n : ℝ) ^ ((1 : ℝ) / 6) := by rw [← Real.rpow_add hn_pos]; norm_num
      calc Real.sqrt (log2 (log2 n))
          ≤ Real.sqrt ((n : ℝ) ^ ((1 : ℝ) / 6)) := Real.sqrt_le_sqrt (hll_le_ln.trans hln_le)
        _ = ((n : ℝ) ^ ((1 : ℝ) / 6)) ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow _
        _ = (n : ℝ) ^ ((1 : ℝ) / 12) := by rw [← Real.rpow_mul hn_pos.le]; norm_num
    refine tendsto_atTop_mono' atTop ?_ hb_scale
    filter_upwards [hb_pos, hlog_le] with n hbn hle
    exact mul_le_mul_of_nonneg_left hle hbn.le
  filter_upwards [hrate_lim.eventually (eventually_ge_atTop 3), eventually_ge_atTop 1] with
    n hn3 hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsplit : (n : ℝ) ^ ((5 : ℝ) / 12) = Real.sqrt n * ((n : ℝ) ^ (-(1 : ℝ) / 12)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn_pos]; norm_num
  have hinv_le : (n : ℝ) ^ (-(1 : ℝ) / 12) ≤ b n / 3 := by
    have hpos12 : 0 < (n : ℝ) ^ ((1 : ℝ) / 12) := Real.rpow_pos_of_pos hn_pos _
    have hneg : (n : ℝ) ^ (-(1 : ℝ) / 12) = ((n : ℝ) ^ ((1 : ℝ) / 12))⁻¹ := by
      rw [← Real.rpow_neg hn_pos.le]; norm_num
    rw [hneg, inv_le_iff_one_le_mul₀' hpos12]; linarith
  rw [hsplit]
  calc Real.sqrt n * (n : ℝ) ^ (-(1 : ℝ) / 12)
      ≤ Real.sqrt n * (b n / 3) := mul_le_mul_of_nonneg_left hinv_le (Real.sqrt_nonneg _)
    _ = Real.sqrt n * b n / 3 := by ring

/-- **Proposition 3.3** (`\label{prop: ASIP for Z}`, lines 556–623), proved unconditionally under
standard Lean axioms via `ProbabilityTheory.komlos_major_tusnady_strong_coupling`: for every
sequence `b_n` satisfying `b_n > 0` eventually and `b_n √(log₂ log₂ n) → ∞`, there exists a joint
probability coupling `π` on `(ℕ → ℝ) × (ℕ → ℝ)` of `(Z_j)_{j ∈ ℕ}` and an i.i.d. `N(0, σ²)`
sequence `(Y_j)_{j ∈ ℕ}` together with `C > 0` and `N ∈ ℕ` such that for all `n > N`,
`π(|∑_{j=1}^n Z'_j - ∑_{j=1}^n Y_j| > √n · b_n) ≤ C / n^{3/2}`. -/
theorem prop_ASIP_for_Z {X : Type*} [MeasurableSpace X] {T : X → X} {μ : Measure X}
    [IsProbabilityMeasure μ]
    (fam : KosloffVolnyRademacherFamily T μ) (hT : MeasurePreserving T μ μ)
    {b : ℕ → ℝ} (hb_pos : ∀ᶠ n : ℕ in atTop, 0 < b n)
    (hb_scale : Tendsto (fun n : ℕ ↦ b n * Real.sqrt (log2 (log2 n))) atTop atTop) :
    ∃ (π : ProbabilityMeasure ((ℕ → ℝ) × (ℕ → ℝ))) (C : ℝ) (N : ℕ),
      0 < C ∧
      TauCeti.IsCoupling π.toMeasure
        (μ.map (fun x j ↦ indepZ fam T j x))
        (Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 (Real.toNNReal sigmaSq))) ∧
      ∀ n : ℕ, N < n →
        π.toMeasure {p | Real.sqrt n * b n <
          |∑ j ∈ Finset.Icc 1 n, p.1 j - ∑ j ∈ Finset.Icc 1 n, p.2 j|} ≤
          ENNReal.ofReal (C / (n : ℝ) ^ ((3 : ℝ) / 2)) := by
  obtain ⟨C_KMT, K_KMT, lam_KMT, hC_pos, hK_pos, hlam_pos,
      Ω₀, mΩ₀, P₀, hP₀, ξ, W, hξ_indep, hξ_law, hW, hKMT_tail⟩ :=
    komlos_major_tusnady_strong_coupling
      integral_id_radDiffNormMeasure integral_sq_radDiffNormMeasure
      one_pos integrable_exp_abs_radDiffNormMeasure
  let Q₀ : Measure E₀ := P₀.map (kmtPushMap ξ W)
  have hpush := aemeasurable_kmtPushMap (fun m ↦ (hξ_law m).aemeasurable)
    (fun t ↦ hW.toIsPreBrownianReal.aemeasurable t)
  have : IsProbabilityMeasure Q₀ :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hpush MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hQ₀_fst : Q₀.map Prod.fst = Measure.infinitePi (fun _ : ℕ ↦ radDiffNormMeasure) :=
    kmtPushMap_fst_map hξ_indep hξ_law hW
  have hQ₀_snd : Q₀.map Prod.snd = Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1) :=
    kmtPushMap_snd_map (fun m ↦ (hξ_law m).aemeasurable) hW
  let P_E : Measure (ℕ → E₀) := Measure.infinitePi (fun _ : ℕ ↦ Q₀)
  let P_U : Measure (Fin 4 → ℝ) :=
    Measure.pi (fun _ : Fin 4 ↦ gaussianReal 0 (Real.toNNReal sigmaSq))
  let P_Z : Measure Ω_Z := P_E.prod P_U
  have : IsProbabilityMeasure P_Z := inferInstance
  have hP_U : iIndepFun (fun (i : Fin 4) (u : Fin 4 → ℝ) ↦ u i) P_U :=
    iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
  let φ_ZY : Ω_Z → (ℕ → ℝ) × (ℕ → ℝ) := fun q ↦ (fun j ↦ zApprox j q, fun j ↦ yCoupled fam j q)
  have hφ_ZY_meas : Measurable φ_ZY :=
    (measurable_pi_iff.mpr measurable_zApprox).prodMk
      (measurable_pi_iff.mpr (measurable_yCoupled fam))
  let π : ProbabilityMeasure ((ℕ → ℝ) × (ℕ → ℝ)) :=
    ⟨P_Z.map φ_ZY,
      ⟨by rw [Measure.map_apply hφ_ZY_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩⟩
  have hZ_joint : P_Z.map (fun q j ↦ zApprox j q) = μ.map (fun x j ↦ indepZ fam T j x) := by
    have hmap : (fun j ↦ P_Z.map (zApprox j)) = fun j ↦ μ.map (indepZ fam T j) :=
      funext fun j ↦ map_zApprox_eq fam hT hQ₀_fst P_U j
    rw [(iIndepFun_zApprox hQ₀_fst P_U).map_fun_eq_infinitePi_map measurable_zApprox,
      (iIndepFun_indepZ fam hT.measurable).map_fun_eq_infinitePi_map
        (measurable_indepZ fam hT.measurable), hmap]
  have hY_joint : P_Z.map (fun q j ↦ yCoupled fam j q) =
      Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 (Real.toNNReal sigmaSq)) := by
    have hmap : (fun j ↦ P_Z.map (yCoupled fam j)) =
        fun _ ↦ gaussianReal 0 (Real.toNNReal sigmaSq) :=
      funext fun j ↦ map_yCoupled_eq fam hT hQ₀_snd j
    rw [(iIndepFun_yCoupled fam hQ₀_snd hP_U).map_fun_eq_infinitePi_map
      (measurable_yCoupled fam), hmap]
  have hπ_coup : TauCeti.IsCoupling π.toMeasure
      (μ.map (fun x j ↦ indepZ fam T j x))
      (Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 (Real.toNNReal sigmaSq))) :=
    TauCeti.isCoupling_map_prodMk_of_aemeasurable
      (measurable_pi_iff.mpr measurable_zApprox).aemeasurable
      (measurable_pi_iff.mpr (measurable_yCoupled fam)).aemeasurable hZ_joint hY_joint
  obtain ⟨C₁, N₁, hC₁_pos, hP₁⟩ := piece1_tail_bound fam hT hQ₀_fst hQ₀_snd
  obtain ⟨C₂, N₂, hC₂_pos, hP₂⟩ :=
    piece2_tail_bound hC_pos hK_pos hlam_pos (fun m ↦ (hξ_law m).aemeasurable) hW hKMT_tail
  obtain ⟨C₃, N₃, hC₃_pos, hP₃⟩ := piece3_tail_bound fam hT hb_pos hb_scale hQ₀_snd
  rcases eventually_atTop.mp (rate_n512_le_third_eventually hb_pos hb_scale) with ⟨N_R, hN_R⟩
  refine ⟨π, C₁ + C₂ + C₃, max 3 (max (max N₁ N₂) (max N₃ N_R)),
    by positivity, hπ_coup, fun n hn ↦ ?_⟩
  have hn3_lt : 3 < n := lt_of_le_of_lt (le_max_left _ _) hn
  have hmax : max (max N₁ N₂) (max N₃ N_R) ≤ n := (le_max_right 3 _).trans hn.le
  have hn1 : N₁ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hmax)
  have hn2 : N₂ ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hmax)
  have hn3 : N₃ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hmax)
  have hnR : N_R ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hmax)
  have hn_rate : (n : ℝ) ^ ((5 : ℝ) / 12) ≤ Real.sqrt n * b n / 3 := hN_R n hnR
  have hS_meas : MeasurableSet {p : (ℕ → ℝ) × (ℕ → ℝ) | Real.sqrt n * b n <
      |∑ j ∈ Finset.Icc 1 n, p.1 j - ∑ j ∈ Finset.Icc 1 n, p.2 j|} :=
    measurableSet_lt measurable_const
      ((Finset.measurable_sum _ fun j _ ↦ (measurable_pi_apply j).comp measurable_fst).sub
        (Finset.measurable_sum _ fun j _ ↦ (measurable_pi_apply j).comp measurable_snd)).norm
  dsimp [π]; rw [Measure.map_apply hφ_ZY_meas hS_meas]
  let E₁ : Set Ω_Z := {q | (n : ℝ) ^ ((5 : ℝ) / 12) <
    |∑ j ∈ Finset.Icc 1 3, zApprox j q - ∑ j ∈ Finset.Icc 1 3, yCoupled fam j q|}
  let E₂ : Set Ω_Z := {q | (n : ℝ) ^ ((5 : ℝ) / 12) <
    |∑ j ∈ Finset.Icc 4 n, zApprox j q - ∑ j ∈ Finset.Icc 4 n, yTilde j q|}
  let E₃ : Set Ω_Z := {q | Real.sqrt n * b n / 3 <
    |∑ j ∈ Finset.Icc 4 n, yTilde j q - ∑ j ∈ Finset.Icc 4 n, yCoupled fam j q|}
  have hsub : φ_ZY ⁻¹' {p | Real.sqrt n * b n <
      |∑ j ∈ Finset.Icc 1 n, p.1 j - ∑ j ∈ Finset.Icc 1 n, p.2 j|} ⊆ E₁ ∪ (E₂ ∪ E₃) := by
    intro q hq
    simp only [mem_preimage, mem_ofPred_eq, φ_ZY] at hq
    rw [mem_union, mem_union]; by_contra hnot; push Not at hnot
    rcases hnot with ⟨h1, h2, h3⟩
    simp only [E₁, E₂, E₃, mem_ofPred_eq, not_lt] at h1 h2 h3
    have hsplit_Icc : Finset.Icc 1 n = Finset.Icc 1 3 ∪ Finset.Icc 4 n := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj_Icc : Disjoint (Finset.Icc 1 3) (Finset.Icc 4 n) := by
      rw [Finset.disjoint_left]; intro j hj1 hj2; simp only [Finset.mem_Icc] at hj1 hj2; omega
    have hid : ∑ j ∈ Finset.Icc 1 n, zApprox j q - ∑ j ∈ Finset.Icc 1 n, yCoupled fam j q =
        (∑ j ∈ Finset.Icc 1 3, zApprox j q - ∑ j ∈ Finset.Icc 1 3, yCoupled fam j q) +
        ((∑ j ∈ Finset.Icc 4 n, zApprox j q - ∑ j ∈ Finset.Icc 4 n, yTilde j q) +
         (∑ j ∈ Finset.Icc 4 n, yTilde j q - ∑ j ∈ Finset.Icc 4 n, yCoupled fam j q)) := by
      rw [hsplit_Icc, Finset.sum_union hdisj_Icc, Finset.sum_union hdisj_Icc]; ring
    have htri : |∑ j ∈ Finset.Icc 1 n, zApprox j q - ∑ j ∈ Finset.Icc 1 n, yCoupled fam j q| ≤
        |∑ j ∈ Finset.Icc 1 3, zApprox j q - ∑ j ∈ Finset.Icc 1 3, yCoupled fam j q| +
        (|∑ j ∈ Finset.Icc 4 n, zApprox j q - ∑ j ∈ Finset.Icc 4 n, yTilde j q| +
         |∑ j ∈ Finset.Icc 4 n, yTilde j q - ∑ j ∈ Finset.Icc 4 n, yCoupled fam j q|) := by
      rw [hid]; exact (abs_add_le _ _).trans (add_le_add_right (abs_add_le _ _) _)
    change Real.sqrt n * b n <
      |∑ j ∈ Finset.Icc 1 n, zApprox j q - ∑ j ∈ Finset.Icc 1 n, yCoupled fam j q| at hq
    linarith
  calc P_Z (φ_ZY ⁻¹' _)
      ≤ P_Z (E₁ ∪ (E₂ ∪ E₃)) := measure_mono hsub
    _ ≤ P_Z E₁ + (P_Z E₂ + P_Z E₃) :=
        (measure_union_le E₁ _).trans (add_le_add_right (measure_union_le E₂ E₃) (P_Z E₁))
    _ ≤ ENNReal.ofReal (C₁ / (n : ℝ) ^ ((3 : ℝ) / 2)) +
          (ENNReal.ofReal (C₂ / (n : ℝ) ^ ((3 : ℝ) / 2)) +
            ENNReal.ofReal (C₃ / (n : ℝ) ^ ((3 : ℝ) / 2))) := by
        gcongr; exacts [hP₁ n hn1, hP₂ n hn2, hP₃ n hn3]
    _ = ENNReal.ofReal ((C₁ + C₂ + C₃) / (n : ℝ) ^ ((3 : ℝ) / 2)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

end TailBounds

end Papers.arxiv_2610_22073

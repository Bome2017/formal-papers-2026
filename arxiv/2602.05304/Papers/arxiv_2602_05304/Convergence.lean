module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feng Zhu, Robert W. Heath Jr., Aritra Mitra, "A
   Short and Unified Convergence Analysis of the SAG, SAGA, and IAG Algorithms",
   arXiv:2602.05304 (v2), https://arxiv.org/abs/2602.05304. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.ReversibleBernstein
public import Papers.arxiv_2602_05304.BurnIn
public import Papers.arxiv_2602_05304.Lyapunov
public import TauCeti.Probability.Moments.Bernstein

public import Mathlib.Probability.Independence.InfinitePi

/-!
# High-Probability and Deterministic Convergence Theorems for SAG and SAGA

Main I.I.D. uniform sampling convergence theorems from Feng Zhu, Robert W. Heath Jr., and Aritra
Mitra, *A Short and Unified Convergence Analysis of the SAG, SAGA, and IAG Algorithms*
(`arXiv:2602.05304v2`):

1. Deterministic strongly convex and non-convex convergence rates on `GoodStalenessEvent K τ seq`.
2. High-probability bounded staleness under I.I.D. uniform component sampling via Bernstein's
   inequality (`prob_goodStalenessEvent_ge_one_sub`, `piUniform_goodStalenessEvent_ge`,
   `prob_staleness_le_ge_one_sub`, and `piUniform_staleness_le_ge`), yielding Theorem 3.9
   (`sag_sc_high_prob_convergence`, `saga_sc_high_prob_convergence`) and Theorem 3.10
   (`sag_nonconvex_high_prob_convergence`, `saga_nonconvex_high_prob_convergence`).

## Main declarations

* `Papers.«arxiv-2602.05304».sag_sc_convergence_of_goodStalenessEvent`,
  `saga_sc_convergence_of_goodStalenessEvent`,
  `sag_nonconvex_convergence_of_goodStalenessEvent`,
  `saga_nonconvex_convergence_of_goodStalenessEvent`:
  deterministic rates conditioned on `GoodStalenessEvent K τ seq`.
* `Papers.«arxiv-2602.05304».prob_goodStalenessEvent_ge_one_sub`,
  `piUniform_goodStalenessEvent_ge`, `prob_staleness_le_ge_one_sub`, `piUniform_staleness_le_ge`:
  Lemma 3.1 (bounded staleness with probability `≥ 1 - δ` under I.I.D. uniform sampling).
* `Papers.«arxiv-2602.05304».sag_sc_high_prob_convergence`,
  `saga_sc_high_prob_convergence`:
  Theorem 3.9 (high-probability linear convergence of SAG and SAGA in the strongly convex case).
* `Papers.«arxiv-2602.05304».sag_nonconvex_high_prob_convergence`,
  `saga_nonconvex_high_prob_convergence`:
  Theorem 3.10 (high-probability stationarity rate of SAG and SAGA in the non-convex case).

## Source correspondence

From `camera_ready.tex` (`arXiv:2602.05304v2`):

* Lemma 3.1 (Bounded Staleness): `prob_goodStalenessEvent_ge_one_sub`,
  `piUniform_goodStalenessEvent_ge`, `prob_staleness_le_ge_one_sub`, `piUniform_staleness_le_ge`.
* Theorem 3.9 (SAG/SAGA, Strongly Convex Case): `sag_sc_convergence_of_goodStalenessEvent`,
  `saga_sc_convergence_of_goodStalenessEvent`, `sag_sc_high_prob_convergence`,
  `saga_sc_high_prob_convergence`.
* Theorem 3.10 (SAG/SAGA, Non-Convex Case): `sag_nonconvex_convergence_of_goodStalenessEvent`,
  `saga_nonconvex_convergence_of_goodStalenessEvent`, `sag_nonconvex_high_prob_convergence`,
  `saga_nonconvex_high_prob_convergence`.
-/

@[expose] public section

noncomputable section

open Finset InnerProductSpace MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2602_05304

/-! ### 1. Deterministic convergence conditioned on `GoodStalenessEvent` -/

section DeterministicConditional

private lemma minNormRadius_zero_dim {N : ℕ} (xStar : EuclideanSpace ℝ (Fin 0))
    (xStar_i : Fin N → EuclideanSpace ℝ (Fin 0)) :
    minNormRadius xStar xStar_i = 0 := by
  have h0 : xStar = 0 := Subsingleton.elim _ _
  have hi : ∀ i, xStar_i i = 0 := fun i ↦ Subsingleton.elim _ _
  rw [minNormRadius_def, h0]
  simp only [hi, norm_zero]
  induction (Finset.univ : Finset (Fin N)) using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [ha, ih]

/-- Deterministic strongly convex convergence bound for SAG on `GoodStalenessEvent K τ seq`:
when `0 < L`, `0 < μ`, `0 < τ < K`, `α = 1 / (16 * L * τ)`, and `κ = L / μ`,
`f(x_K^{SAG}) - f(x^*) ≤ 6 * L * B ^ 2 * (1 - 1 / (64 * τ * κ)) ^ K`. -/
theorem sag_sc_convergence_of_goodStalenessEvent {N d K τ : ℕ} [NeZero N] {L μ : ℝ}
    (hL : 0 < L) (hμ : 0 < μ) (hτ : 0 < τ) (hτK : τ < K)
    {f_i : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i, TauCeti.HasLipschitzGrad L (f_i i) (gradient (f_i i)))
    (hconv : StrongConvexOn Set.univ μ (compositeObj f_i))
    {xStar : EuclideanSpace ℝ (Fin d)} (hmin : IsMinOn (compositeObj f_i) Set.univ xStar)
    {xStar_i : Fin N → EuclideanSpace ℝ (Fin d)}
    (hmin_i : ∀ i, IsMinOn (f_i i) Set.univ (xStar_i i))
    {seq : ℕ → Fin N} (hG : GoodStalenessEvent K τ seq) :
    let α := 1 / (16 * L * (τ : ℝ))
    let κ := L / μ
    let B := minNormRadius xStar xStar_i
    suboptGap f_i xStar (sagIterate f_i seq α K) ≤
      6 * L * B ^ 2 * (1 - 1 / (64 * (τ : ℝ) * κ)) ^ K := by
  intro α κ B
  have hτ_pos : (0 : ℝ) < (τ : ℝ) := Nat.cast_pos.2 hτ
  have hB : 0 ≤ B := minNormRadius_nonneg xStar xStar_i
  have hrate_eq : 1 - α * μ / 4 = 1 - 1 / (64 * (τ : ℝ) * κ) := by
    dsimp only [α, κ]; field_simp [hL.ne', hμ.ne', hτ_pos.ne']; ring
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · have hsub : sagIterate f_i seq α K = xStar := Subsingleton.elim _ _
    have hB0 : B = 0 := minNormRadius_zero_dim xStar xStar_i
    simp [suboptGap_apply, hsub, hB0]
  · have : Nonempty (Fin d) := ⟨⟨0, hd_pos⟩⟩
    have hμ_le_L : μ ≤ L := hconv.le_of_hasLipschitzGrad (hasLipschitzGrad_compositeObj hf)
    have hκ : 1 ≤ κ := (one_le_div hμ).2 hμ_le_L
    have hq_nn : 0 ≤ 1 - 1 / (64 * (τ : ℝ) * κ) := by
      have hτ1 : (1 : ℝ) ≤ (τ : ℝ) := by exact_mod_cast hτ
      have h1 : (1 : ℝ) ≤ 64 * (τ : ℝ) * κ := by nlinarith
      have h2 : 1 / (64 * (τ : ℝ) * κ) ≤ 1 := (div_le_one (by positivity)).2 h1
      linarith
    have hiter := suboptGap_sagIterate_le_pow_mul_lyapunovVal hL hμ hτ hτK.le hf hconv hmin hG
    have hburn := lyapunovVal_sagIterate_tau_le hL hτ hf hmin hmin_i seq
    have hbern := three_mul_pow_sub_tau_le_six hL hB hκ hτ hτK.le
    dsimp only at hiter hburn
    rw [hrate_eq] at hiter
    calc suboptGap f_i xStar (sagIterate f_i seq α K)
        ≤ (1 - 1 / (64 * (τ : ℝ) * κ)) ^ (K - τ) *
            lyapunovVal f_i xStar L α (fun m ↦ sagGrad f_i seq (sagIterate f_i seq α) m) τ
              (sagIterate f_i seq α) τ := hiter
      _ ≤ (1 - 1 / (64 * (τ : ℝ) * κ)) ^ (K - τ) * (3 * L * B ^ 2) :=
            mul_le_mul_of_nonneg_left hburn (pow_nonneg hq_nn _)
      _ = 3 * L * B ^ 2 * (1 - 1 / (64 * (τ : ℝ) * κ)) ^ (K - τ) := by ring
      _ ≤ 6 * L * B ^ 2 * (1 - 1 / (64 * (τ : ℝ) * κ)) ^ K := hbern

/-- Deterministic strongly convex convergence bound for SAGA on `GoodStalenessEvent K τ seq`:
when `0 < L`, `0 < μ`, `0 < τ < K`, `α = 1 / (16 * L * τ)`, and `κ = L / μ`,
`f(x_K^{SAGA}) - f(x^*) ≤ 6 * L * B ^ 2 * (1 - 1 / (64 * τ * κ)) ^ K`. -/
theorem saga_sc_convergence_of_goodStalenessEvent {N d K τ : ℕ} [NeZero N] {L μ : ℝ}
    (hL : 0 < L) (hμ : 0 < μ) (hτ : 0 < τ) (hτK : τ < K)
    {f_i : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i, TauCeti.HasLipschitzGrad L (f_i i) (gradient (f_i i)))
    (hconv : StrongConvexOn Set.univ μ (compositeObj f_i))
    {xStar : EuclideanSpace ℝ (Fin d)} (hmin : IsMinOn (compositeObj f_i) Set.univ xStar)
    {xStar_i : Fin N → EuclideanSpace ℝ (Fin d)}
    (hmin_i : ∀ i, IsMinOn (f_i i) Set.univ (xStar_i i))
    {seq : ℕ → Fin N} (hG : GoodStalenessEvent K τ seq) :
    let α := 1 / (16 * L * (τ : ℝ))
    let κ := L / μ
    let B := minNormRadius xStar xStar_i
    suboptGap f_i xStar (sagaIterate f_i seq α K) ≤
      6 * L * B ^ 2 * (1 - 1 / (64 * (τ : ℝ) * κ)) ^ K := by
  intro α κ B
  have hτ_pos : (0 : ℝ) < (τ : ℝ) := Nat.cast_pos.2 hτ
  have hB : 0 ≤ B := minNormRadius_nonneg xStar xStar_i
  have hrate_eq : 1 - α * μ / 4 = 1 - 1 / (64 * (τ : ℝ) * κ) := by
    dsimp only [α, κ]; field_simp [hL.ne', hμ.ne', hτ_pos.ne']; ring
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · have hsub : sagaIterate f_i seq α K = xStar := Subsingleton.elim _ _
    have hB0 : B = 0 := minNormRadius_zero_dim xStar xStar_i
    simp [suboptGap_apply, hsub, hB0]
  · have : Nonempty (Fin d) := ⟨⟨0, hd_pos⟩⟩
    have hμ_le_L : μ ≤ L := hconv.le_of_hasLipschitzGrad (hasLipschitzGrad_compositeObj hf)
    have hκ : 1 ≤ κ := (one_le_div hμ).2 hμ_le_L
    have hq_nn : 0 ≤ 1 - 1 / (64 * (τ : ℝ) * κ) := by
      have hτ1 : (1 : ℝ) ≤ (τ : ℝ) := by exact_mod_cast hτ
      have h1 : (1 : ℝ) ≤ 64 * (τ : ℝ) * κ := by nlinarith
      have h2 : 1 / (64 * (τ : ℝ) * κ) ≤ 1 := (div_le_one (by positivity)).2 h1
      linarith
    have hiter := suboptGap_sagaIterate_le_pow_mul_lyapunovVal hL hμ hτ hτK.le hf hconv hmin hG
    have hburn := lyapunovVal_sagaIterate_tau_le hL hτ hf hmin hmin_i seq
    have hbern := three_mul_pow_sub_tau_le_six hL hB hκ hτ hτK.le
    dsimp only at hiter hburn
    rw [hrate_eq] at hiter
    calc suboptGap f_i xStar (sagaIterate f_i seq α K)
        ≤ (1 - 1 / (64 * (τ : ℝ) * κ)) ^ (K - τ) *
            lyapunovVal f_i xStar L α (fun m ↦ sagaGrad f_i seq (sagaIterate f_i seq α) m) τ
              (sagaIterate f_i seq α) τ := hiter
      _ ≤ (1 - 1 / (64 * (τ : ℝ) * κ)) ^ (K - τ) * (3 * L * B ^ 2) :=
            mul_le_mul_of_nonneg_left hburn (pow_nonneg hq_nn _)
      _ = 3 * L * B ^ 2 * (1 - 1 / (64 * (τ : ℝ) * κ)) ^ (K - τ) := by ring
      _ ≤ 6 * L * B ^ 2 * (1 - 1 / (64 * (τ : ℝ) * κ)) ^ K := hbern

/-- Deterministic non-convex stationarity rate for SAG on `GoodStalenessEvent K τ seq`
when `2 * τ ≤ K`. -/
theorem sag_nonconvex_convergence_of_goodStalenessEvent {N d K τ : ℕ} [NeZero N] {L : ℝ}
    (hL : 0 < L) (hτ : 0 < τ) (hK : 2 * τ ≤ K)
    {f_i : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i, TauCeti.HasLipschitzGrad L (f_i i) (gradient (f_i i)))
    {xStar : EuclideanSpace ℝ (Fin d)} (hmin : IsMinOn (compositeObj f_i) Set.univ xStar)
    {xStar_i : Fin N → EuclideanSpace ℝ (Fin d)}
    (hmin_i : ∀ i, IsMinOn (f_i i) Set.univ (xStar_i i))
    {seq : ℕ → Fin N} (hG : GoodStalenessEvent K τ seq) :
    let α := 1 / (16 * L * (τ : ℝ))
    let B := minNormRadius xStar xStar_i
    (1 / ((K - τ : ℕ) : ℝ)) *
      ∑ k ∈ Finset.Ico τ K, ‖gradient (compositeObj f_i) (sagIterate f_i seq α k)‖ ^ 2 ≤
      768 * L ^ 2 * B ^ 2 * (τ : ℝ) / (K : ℝ) := by
  intro α B
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 (by omega)
  have h1 := avg_norm_gradient_sq_sagIterate_le hL hτ hK hf hmin hG
  have h2 := lyapunovVal_sagIterate_tau_le hL hτ hf hmin hmin_i seq
  dsimp only at h1 h2
  have hmul : 256 * L * (τ : ℝ) *
      lyapunovVal f_i xStar L α (fun m ↦ sagGrad f_i seq (sagIterate f_i seq α) m) τ
        (sagIterate f_i seq α) τ ≤ 768 * L ^ 2 * B ^ 2 * (τ : ℝ) := by
    have hcoeff : 0 ≤ 256 * L * (τ : ℝ) := by positivity
    nlinarith
  exact h1.trans (div_le_div_of_nonneg_right hmul hK_pos.le)

/-- Deterministic non-convex stationarity rate for SAGA on `GoodStalenessEvent K τ seq`
when `2 * τ ≤ K`. -/
theorem saga_nonconvex_convergence_of_goodStalenessEvent {N d K τ : ℕ} [NeZero N] {L : ℝ}
    (hL : 0 < L) (hτ : 0 < τ) (hK : 2 * τ ≤ K)
    {f_i : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i, TauCeti.HasLipschitzGrad L (f_i i) (gradient (f_i i)))
    {xStar : EuclideanSpace ℝ (Fin d)} (hmin : IsMinOn (compositeObj f_i) Set.univ xStar)
    {xStar_i : Fin N → EuclideanSpace ℝ (Fin d)}
    (hmin_i : ∀ i, IsMinOn (f_i i) Set.univ (xStar_i i))
    {seq : ℕ → Fin N} (hG : GoodStalenessEvent K τ seq) :
    let α := 1 / (16 * L * (τ : ℝ))
    let B := minNormRadius xStar xStar_i
    (1 / ((K - τ : ℕ) : ℝ)) *
      ∑ k ∈ Finset.Ico τ K, ‖gradient (compositeObj f_i) (sagaIterate f_i seq α k)‖ ^ 2 ≤
      768 * L ^ 2 * B ^ 2 * (τ : ℝ) / (K : ℝ) := by
  intro α B
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 (by omega)
  have h1 := avg_norm_gradient_sq_sagaIterate_le hL hτ hK hf hmin hG
  have h2 := lyapunovVal_sagaIterate_tau_le hL hτ hf hmin hmin_i seq
  dsimp only at h1 h2
  have hmul : 256 * L * (τ : ℝ) *
      lyapunovVal f_i xStar L α (fun m ↦ sagaGrad f_i seq (sagaIterate f_i seq α) m) τ
        (sagaIterate f_i seq α) τ ≤ 768 * L ^ 2 * B ^ 2 * (τ : ℝ) := by
    have hcoeff : 0 ≤ 256 * L * (τ : ℝ) := by positivity
    nlinarith
  exact h1.trans (div_le_div_of_nonneg_right hmul hK_pos.le)

end DeterministicConditional

/-! ### 2. Lemma 3.1 and Theorems 3.9–3.10 under I.I.D. uniform sampling -/

section IIDUniform

private lemma tau_pos_of_log_bound {N K τ : ℕ} [NeZero N] {c δ : ℝ}
    (hc : 0 < c) (hK : 0 < K) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hτ : c * (N : ℝ) * Real.log ((N : ℝ) * (K : ℝ) / δ) ≤ (τ : ℝ)) :
    0 < τ := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.2 (NeZero.pos N)
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.2 hK
  have harg : 1 < (N : ℝ) * (K : ℝ) / δ := by
    rw [one_lt_div hδ0]
    nlinarith
  have hlog : 0 < Real.log ((N : ℝ) * (K : ℝ) / δ) := Real.log_pos harg
  have hpos : (0 : ℝ) < (τ : ℝ) := lt_of_lt_of_le (by positivity) hτ
  exact Nat.cast_pos.1 hpos

private lemma measurableSet_goodStalenessEvent {Ω : Type*} [MeasurableSpace Ω]
    {N : ℕ} (K τ : ℕ) (seq : Ω → ℕ → Fin N) (hmeas : ∀ k, Measurable (fun ω ↦ seq ω k)) :
    MeasurableSet {ω | GoodStalenessEvent K τ (seq ω)} := by
  classical
  have h1 : ∀ (i : Fin N) (k : ℕ),
      MeasurableSet {ω | ∃ s ∈ Finset.Ico (k - τ) k, seq ω s = i} := fun i k ↦ by
    have heq : {ω | ∃ s ∈ Finset.Ico (k - τ) k, seq ω s = i} =
        ⋃ s ∈ Finset.Ico (k - τ) k, (fun ω ↦ seq ω s) ⁻¹' {i} := by
      ext ω; simp
    rw [heq]
    exact Finset.measurableSet_biUnion _ fun s _ ↦ (hmeas s) (MeasurableSet.singleton i)
  have heq_all : {ω | GoodStalenessEvent K τ (seq ω)} =
      ⋂ i : Fin N, ⋂ k ∈ Finset.Icc τ (K - 1),
        {ω | ∃ s ∈ Finset.Ico (k - τ) k, seq ω s = i} := by
    ext ω
    simp only [GoodStalenessEvent_def, Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_Icc,
      Finset.mem_Ico, and_imp]
  rw [heq_all]
  exact MeasurableSet.iInter fun i ↦
    Finset.measurableSet_biInter _ fun k _ ↦ h1 i k

private lemma union_bound_goodStalenessEvent {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {N K τ : ℕ} [NeZero N] (hK : 0 < K) {δ : ℝ} (hδ0 : 0 < δ)
    (seq : Ω → ℕ → Fin N) (hmeas : ∀ k, Measurable (fun ω ↦ seq ω k))
    (hwin : ∀ (i : Fin N) (k : ℕ), τ ≤ k → k ≤ K - 1 →
      P.real {ω | ¬ ∃ s ∈ Finset.Ico (k - τ) k, seq ω s = i} ≤ δ / ((N : ℝ) * (K : ℝ))) :
    1 - δ ≤ P.real {ω | GoodStalenessEvent K τ (seq ω)} := by
  classical
  let pairs : Finset (Fin N × ℕ) := Finset.univ ×ˢ Finset.Icc τ (K - 1)
  have hcompl_sub : {ω | ¬ GoodStalenessEvent K τ (seq ω)} ⊆
      ⋃ p ∈ pairs, {ω | ¬ ∃ s ∈ Finset.Ico (p.2 - τ) p.2, seq ω s = p.1} := by
    intro ω hω
    simp only [GoodStalenessEvent_def, not_forall, not_exists, not_and] at hω
    rcases hω with ⟨i, k, hτk, hkK, hno⟩
    rw [Set.mem_iUnion₂]
    refine ⟨(i, k), Finset.mem_product.2 ⟨Finset.mem_univ i, Finset.mem_Icc.2 ⟨hτk, hkK⟩⟩, ?_⟩
    simpa [not_exists, not_and] using hno
  have hunion_le : P.real {ω | ¬ GoodStalenessEvent K τ (seq ω)} ≤ δ := by
    calc P.real {ω | ¬ GoodStalenessEvent K τ (seq ω)}
        ≤ P.real (⋃ p ∈ pairs, {ω | ¬ ∃ s ∈ Finset.Ico (p.2 - τ) p.2, seq ω s = p.1}) :=
          measureReal_mono hcompl_sub (measure_ne_top P _)
      _ ≤ ∑ p ∈ pairs, P.real {ω | ¬ ∃ s ∈ Finset.Ico (p.2 - τ) p.2, seq ω s = p.1} := by
          simp_rw [Measure.real]
          rw [← ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top P _)]
          exact ENNReal.toReal_mono
            (ENNReal.sum_ne_top.2 fun _ _ ↦ measure_ne_top P _)
            (measure_biUnion_finset_le pairs _)
      _ ≤ ∑ _p ∈ pairs, (δ / ((N : ℝ) * (K : ℝ))) := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          rw [Finset.mem_product, Finset.mem_Icc] at hp
          exact hwin p.1 p.2 hp.2.1 hp.2.2
      _ = (pairs.card : ℝ) * (δ / ((N : ℝ) * (K : ℝ))) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((N : ℝ) * (K : ℝ)) * (δ / ((N : ℝ) * (K : ℝ))) := by
          have hcard : (pairs.card : ℝ) ≤ (N : ℝ) * (K : ℝ) := by
            have hnat : pairs.card ≤ N * K := by
              simp only [pairs, Finset.card_product, Finset.card_univ, Fintype.card_fin]
              have hicc : (Finset.Icc τ (K - 1)).card ≤ K := by
                calc (Finset.Icc τ (K - 1)).card ≤ (Finset.range K).card :=
                      Finset.card_le_card fun x hx ↦
                        Finset.mem_range.2 (by rw [Finset.mem_Icc] at hx; omega)
                  _ = K := Finset.card_range K
              exact Nat.mul_le_mul_left N hicc
            exact_mod_cast hnat
          exact mul_le_mul_of_nonneg_right hcard (by positivity)
      _ ≤ δ := by
          have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (NeZero.pos N)
          have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 hK
          have hne : (N : ℝ) * (K : ℝ) ≠ 0 := by positivity
          rw [mul_div_cancel₀ _ hne]
  have hmeas_good : MeasurableSet {ω | GoodStalenessEvent K τ (seq ω)} :=
    measurableSet_goodStalenessEvent K τ seq hmeas
  have hcompl_eq : {ω | ¬ GoodStalenessEvent K τ (seq ω)} =
      {ω | GoodStalenessEvent K τ (seq ω)}ᶜ := rfl
  have hcompl_val : P.real {ω | GoodStalenessEvent K τ (seq ω)}ᶜ =
      1 - P.real {ω | GoodStalenessEvent K τ (seq ω)} := by
    rw [Measure.real, measure_compl hmeas_good (measure_ne_top P _), measure_univ,
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
    rfl
  rw [hcompl_eq, hcompl_val] at hunion_le
  linarith

/-- Lemma 3.1 (Bounded Staleness): under I.I.D. uniform component sampling from `Fin N`, for any
`δ ∈ (0, 1)` and `τ ≥ (8 * N / 3) * log (N * K / δ)`, `GoodStalenessEvent K τ (seq ω)` holds with
probability at least `1 - δ`. -/
theorem prob_goodStalenessEvent_ge_one_sub {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {N K τ : ℕ} [NeZero N] (hK : 0 < K) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hτ : (8 * (N : ℝ) / 3) * Real.log ((N : ℝ) * (K : ℝ) / δ) ≤ (τ : ℝ))
    (seq : Ω → ℕ → Fin N) (hmeas : ∀ k, Measurable (fun ω ↦ seq ω k))
    (hindep : iIndepFun (fun k ω ↦ seq ω k) P)
    (hunif : ∀ (k : ℕ) (i : Fin N), P.real {ω | seq ω k = i} = 1 / (N : ℝ)) :
    1 - δ ≤ P.real {ω | GoodStalenessEvent K τ (seq ω)} := by
  have hτ_pos : 0 < τ :=
    tau_pos_of_log_bound (N := N) (c := 8 / 3) (by norm_num) hK hδ0 hδ1 (by linarith)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (NeZero.pos N)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.2 (NeZero.pos N)
  have hτ_real : (0 : ℝ) < (τ : ℝ) := Nat.cast_pos.2 hτ_pos
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 hK
  refine union_bound_goodStalenessEvent P hK hδ0 seq hmeas fun i k hτk _hkK ↦ ?_
  let p : ℝ := 1 / (N : ℝ)
  have hp_pos : 0 < p := by dsimp only [p]; positivity
  have hp_le1 : p ≤ 1 := by dsimp only [p]; exact div_le_one_of_le₀ hN1 (by positivity)
  let X : ℕ → Ω → ℝ := fun s ω ↦ p - if seq ω s = i then 1 else 0
  have hX_meas : ∀ s, Measurable (X s) := fun s ↦
    (Measurable.of_discrete (f := fun c : Fin N ↦ p - if c = i then (1 : ℝ) else 0)).comp (hmeas s)
  have hX_indep : iIndepFun X P :=
    hindep.comp (fun _ (c : Fin N) ↦ p - if c = i then (1 : ℝ) else 0)
      fun _ ↦ Measurable.of_discrete
  have hX_bound_abs : ∀ s ω, |X s ω| ≤ 1 := fun s ω ↦ by
    dsimp only [X]
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  have hX_memLp : ∀ s, MemLp (X s) 2 P := fun s ↦
    MemLp.of_bound (hX_meas s).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hX_bound_abs s ω)
  have hX_mean : ∀ s, P[X s] = 0 := fun s ↦ by
    have h1 : ∀ ω, X s ω = p - {ω | seq ω s = i}.indicator (fun _ ↦ (1 : ℝ)) ω := fun ω ↦ by
      simp [X, Set.indicator]
    have hms : MeasurableSet {ω | seq ω s = i} := (hmeas s) (MeasurableSet.singleton i)
    simp_rw [h1]
    rw [integral_sub (integrable_const p) ((integrable_const (1 : ℝ)).indicator hms),
      integral_const, probReal_univ, one_smul, integral_indicator hms,
      setIntegral_const, smul_eq_mul, mul_one, Measure.real]
    simpa [Measure.real, p] using sub_eq_zero.2 (hunif s i).symm
  have hX_sq_le : ∀ s, ∫ ω, X s ω ^ 2 ∂P ≤ p := fun s ↦ by
    have hsq_eq : ∀ ω, X s ω ^ 2 =
        p ^ 2 + {ω | seq ω s = i}.indicator (fun _ ↦ 1 - 2 * p) ω := fun ω ↦ by
      simp only [X, Set.indicator, Set.mem_ofPred_eq]
      split_ifs <;> ring
    have hms : MeasurableSet {ω | seq ω s = i} := (hmeas s) (MeasurableSet.singleton i)
    simp_rw [hsq_eq]
    rw [integral_add (integrable_const _) ((integrable_const _).indicator hms),
      integral_const, probReal_univ, one_smul, integral_indicator hms,
      setIntegral_const, smul_eq_mul]
    have hm : P.real {ω | seq ω s = i} = p := hunif s i
    change p ^ 2 + P.real {ω | seq ω s = i} * (1 - 2 * p) ≤ p
    rw [hm]
    nlinarith [sq_nonneg p]
  let W : Finset ℕ := Finset.Ico (k - τ) k
  have hW_card : W.card = τ := by simp [W]; omega
  let ε : ℝ := (τ : ℝ) * p
  have hε_pos : 0 < ε := mul_pos hτ_real hp_pos
  have hsub : {ω | ¬ ∃ s ∈ W, seq ω s = i} ⊆ {ω | ε ≤ ∑ s ∈ W, X s ω} := by
    intro ω hω
    simp only [not_exists, not_and] at hω
    have hsum : ∑ s ∈ W, X s ω = ε := by
      have hterm : ∀ s ∈ W, X s ω = p := fun s hs ↦ by
        simp [X, hω s hs]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, hW_card, nsmul_eq_mul]
    simp [hsum]
  have hbern := hX_indep.measureReal_sum_ge_le_of_ae_le (s := W) (b := 1) (ε := ε)
    (fun s _ ↦ hX_memLp s) (fun s _ ↦ hX_mean s)
    (fun s _ ↦ Filter.Eventually.of_forall fun ω ↦ by
      linarith [(abs_le.1 (hX_bound_abs s ω)).2]) hε_pos.le
  have hvar_sum : ∑ s ∈ W, ∫ ω, X s ω ^ 2 ∂P ≤ (τ : ℝ) * p := by
    calc ∑ s ∈ W, ∫ ω, X s ω ^ 2 ∂P ≤ ∑ _s ∈ W, p := Finset.sum_le_sum fun s _ ↦ hX_sq_le s
      _ = (τ : ℝ) * p := by simp [Finset.sum_const, hW_card, nsmul_eq_mul]
  have hden_pos : 0 < 2 * (∑ s ∈ W, ∫ ω, X s ω ^ 2 ∂P + 1 * ε / 3) := by
    have hnn : 0 ≤ ∑ s ∈ W, ∫ ω, X s ω ^ 2 ∂P :=
      Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
    linarith
  have hden_le : 2 * (∑ s ∈ W, ∫ ω, X s ω ^ 2 ∂P + 1 * ε / 3) ≤ (8 / 3 : ℝ) * ((τ : ℝ) * p) := by
    dsimp only [ε]; linarith
  have hexp_arg : -ε ^ 2 / (2 * (∑ s ∈ W, ∫ ω, X s ω ^ 2 ∂P + 1 * ε / 3)) ≤
      -(3 * (τ : ℝ) / (8 * (N : ℝ))) := by
    have h1 : ε ^ 2 / ((8 / 3 : ℝ) * ((τ : ℝ) * p)) ≤
        ε ^ 2 / (2 * (∑ s ∈ W, ∫ ω, X s ω ^ 2 ∂P + 1 * ε / 3)) :=
      div_le_div_of_nonneg_left (sq_nonneg ε) hden_pos hden_le
    have h2 : ε ^ 2 / ((8 / 3 : ℝ) * ((τ : ℝ) * p)) = 3 * (τ : ℝ) / (8 * (N : ℝ)) := by
      dsimp only [ε, p]
      field_simp [hτ_real.ne', hN_pos.ne']
    rw [neg_div, neg_le_neg_iff]
    linarith
  have hlog_le : Real.log ((N : ℝ) * (K : ℝ) / δ) ≤ 3 * (τ : ℝ) / (8 * (N : ℝ)) := by
    have hmul : 8 * (N : ℝ) * Real.log ((N : ℝ) * (K : ℝ) / δ) ≤ 3 * (τ : ℝ) := by linarith
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hexp_le : Real.exp (-(3 * (τ : ℝ) / (8 * (N : ℝ)))) ≤ δ / ((N : ℝ) * (K : ℝ)) := by
    have hpos_frac : 0 < δ / ((N : ℝ) * (K : ℝ)) := by positivity
    rw [← Real.exp_log hpos_frac, Real.exp_le_exp]
    have hinv : Real.log (δ / ((N : ℝ) * (K : ℝ))) = -Real.log ((N : ℝ) * (K : ℝ) / δ) := by
      rw [← Real.log_inv, inv_div]
    linarith
  exact (measureReal_mono hsub).trans
    (hbern.trans ((Real.exp_le_exp.2 hexp_arg).trans hexp_le))

/-- Canonical product-space specialization of Lemma 3.1 on `Ω = ℕ → Fin N` with the infinite
product of the uniform distribution on `Fin N`. -/
theorem piUniform_goodStalenessEvent_ge {N K τ : ℕ} [NeZero N] (hK : 0 < K)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hτ : (8 * (N : ℝ) / 3) * Real.log ((N : ℝ) * (K : ℝ) / δ) ≤ (τ : ℝ)) :
    let u : Fin N → ℝ := fun _ ↦ 1 / (N : ℝ)
    let hu_nn : ∀ i, 0 ≤ u i := fun _ ↦ by positivity
    let hu_sum : ∑ i : Fin N, u i = 1 := by
      simp [u, Finset.sum_const, nsmul_eq_mul]
    let P := Measure.infinitePi (fun _ : ℕ ↦ probVecMeasure u hu_nn hu_sum)
    1 - δ ≤ P.real {ω : ℕ → Fin N | GoodStalenessEvent K τ ω} := by
  intro u hu_nn hu_sum P
  have hmeas : ∀ k : ℕ, Measurable (fun ω : ℕ → Fin N ↦ ω k) := fun k ↦ measurable_pi_apply k
  have hindep : iIndepFun (fun k (ω : ℕ → Fin N) ↦ ω k) P :=
    iIndepFun_infinitePi fun _ ↦ measurable_id
  have hunif : ∀ (k : ℕ) (i : Fin N), P.real {ω : ℕ → Fin N | ω k = i} = 1 / (N : ℝ) := by
    intro k i
    have hset : {ω : ℕ → Fin N | ω k = i} =
        Set.pi ({k} : Finset ℕ) (fun _ ↦ ({i} : Set (Fin N))) := by
      ext ω; simp
    have hmeas_eval : P {ω : ℕ → Fin N | ω k = i} = ENNReal.ofReal (u i) := by
      rw [hset, Measure.infinitePi_pi _ fun _ _ ↦ MeasurableSet.singleton i,
        Finset.prod_singleton, probVecMeasure_apply_singleton]
    rw [Measure.real, hmeas_eval, ENNReal.toReal_ofReal (hu_nn i)]
  exact prob_goodStalenessEvent_ge_one_sub P hK hδ0 hδ1 hτ id hmeas hindep hunif

/-- Corollary of Lemma 3.1 stated directly in terms of component staleness `k - lastVisit`:
under I.I.D. uniform component sampling from `Fin N`, `k - lastVisit (seq ω) i k ≤ τ` holds
simultaneously for all `i : Fin N` and `k ≤ K - 1` with probability at least `1 - δ`. -/
theorem prob_staleness_le_ge_one_sub {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {N K τ : ℕ} [NeZero N] (hK : 0 < K) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hτ : (8 * (N : ℝ) / 3) * Real.log ((N : ℝ) * (K : ℝ) / δ) ≤ (τ : ℝ))
    (seq : Ω → ℕ → Fin N) (hmeas : ∀ k, Measurable (fun ω ↦ seq ω k))
    (hindep : iIndepFun (fun k ω ↦ seq ω k) P)
    (hunif : ∀ (k : ℕ) (i : Fin N), P.real {ω | seq ω k = i} = 1 / (N : ℝ)) :
    1 - δ ≤ P.real {ω | ∀ i : Fin N, ∀ k ≤ K - 1, k - lastVisit (seq ω) i k ≤ τ} := by
  refine (prob_goodStalenessEvent_ge_one_sub P hK hδ0 hδ1 hτ seq hmeas hindep hunif).trans ?_
  exact measureReal_mono fun _ hG i _ hkK ↦ staleness_le_of_goodStalenessEvent hG i hkK

/-- Canonical product-space specialization of `prob_staleness_le_ge_one_sub` on `Ω = ℕ → Fin N`
with the infinite product of the uniform distribution on `Fin N`. -/
theorem piUniform_staleness_le_ge {N K τ : ℕ} [NeZero N] (hK : 0 < K)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hτ : (8 * (N : ℝ) / 3) * Real.log ((N : ℝ) * (K : ℝ) / δ) ≤ (τ : ℝ)) :
    let u : Fin N → ℝ := fun _ ↦ 1 / (N : ℝ)
    let hu_nn : ∀ i, 0 ≤ u i := fun _ ↦ by positivity
    let hu_sum : ∑ i : Fin N, u i = 1 := by
      simp [u, Finset.sum_const, nsmul_eq_mul]
    let P := Measure.infinitePi (fun _ : ℕ ↦ probVecMeasure u hu_nn hu_sum)
    1 - δ ≤ P.real {ω : ℕ → Fin N | ∀ i : Fin N, ∀ k ≤ K - 1, k - lastVisit ω i k ≤ τ} := by
  intro u hu_nn hu_sum P
  exact (piUniform_goodStalenessEvent_ge hK hδ0 hδ1 hτ).trans
    (measureReal_mono fun _ hG i _ hkK ↦ staleness_le_of_goodStalenessEvent hG i hkK)

/-- Theorem 3.9 (SAG, Strongly Convex Case): under I.I.D. uniform component sampling, for any
`δ ∈ (0, 1)`, `τ ≥ (8 * N / 3) * log (N * K / δ)` with `τ < K`, and `α = 1 / (16 * L * τ)`,
`f(x_K^{SAG}) - f(x^*) ≤ 6 * L * B ^ 2 * (1 - 1 / (64 * τ * κ)) ^ K` with probability `≥ 1 - δ`. -/
theorem sag_sc_high_prob_convergence {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {N d K τ : ℕ} [NeZero N] {L μ δ : ℝ}
    (hL : 0 < L) (hμ : 0 < μ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hτ : (8 * (N : ℝ) / 3) * Real.log ((N : ℝ) * (K : ℝ) / δ) ≤ (τ : ℝ))
    (hτK : τ < K)
    {f_i : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i, TauCeti.HasLipschitzGrad L (f_i i) (gradient (f_i i)))
    (hconv : StrongConvexOn Set.univ μ (compositeObj f_i))
    {xStar : EuclideanSpace ℝ (Fin d)} (hmin : IsMinOn (compositeObj f_i) Set.univ xStar)
    {xStar_i : Fin N → EuclideanSpace ℝ (Fin d)}
    (hmin_i : ∀ i, IsMinOn (f_i i) Set.univ (xStar_i i))
    (seq : Ω → ℕ → Fin N) (hmeas : ∀ k, Measurable (fun ω ↦ seq ω k))
    (hindep : iIndepFun (fun k ω ↦ seq ω k) P)
    (hunif : ∀ (k : ℕ) (i : Fin N), P.real {ω | seq ω k = i} = 1 / (N : ℝ)) :
    let α := 1 / (16 * L * (τ : ℝ))
    let κ := L / μ
    let B := minNormRadius xStar xStar_i
    1 - δ ≤ P.real {ω | suboptGap f_i xStar (sagIterate f_i (seq ω) α K) ≤
      6 * L * B ^ 2 * (1 - 1 / (64 * (τ : ℝ) * κ)) ^ K} := by
  intro α κ B
  have hK : 0 < K := Nat.zero_lt_of_lt hτK
  have hτ_pos : 0 < τ :=
    tau_pos_of_log_bound (N := N) (c := 8 / 3) (by norm_num) hK hδ0 hδ1 (by linarith)
  have hprob := prob_goodStalenessEvent_ge_one_sub P hK hδ0 hδ1 hτ seq hmeas hindep hunif
  refine hprob.trans (measureReal_mono fun ω hG ↦ ?_)
  exact sag_sc_convergence_of_goodStalenessEvent hL hμ hτ_pos hτK hf hconv hmin hmin_i hG

/-- Theorem 3.9 (SAGA, Strongly Convex Case): under I.I.D. uniform component sampling, for any
`δ ∈ (0, 1)`, `τ ≥ (8 * N / 3) * log (N * K / δ)` with `τ < K`, and `α = 1 / (16 * L * τ)`,
`f(x_K^{SAGA}) - f(x^*) ≤ 6 * L * B ^ 2 * (1 - 1 / (64 * τ * κ)) ^ K` with probability `≥ 1 - δ`. -/
theorem saga_sc_high_prob_convergence {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {N d K τ : ℕ} [NeZero N] {L μ δ : ℝ}
    (hL : 0 < L) (hμ : 0 < μ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hτ : (8 * (N : ℝ) / 3) * Real.log ((N : ℝ) * (K : ℝ) / δ) ≤ (τ : ℝ))
    (hτK : τ < K)
    {f_i : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i, TauCeti.HasLipschitzGrad L (f_i i) (gradient (f_i i)))
    (hconv : StrongConvexOn Set.univ μ (compositeObj f_i))
    {xStar : EuclideanSpace ℝ (Fin d)} (hmin : IsMinOn (compositeObj f_i) Set.univ xStar)
    {xStar_i : Fin N → EuclideanSpace ℝ (Fin d)}
    (hmin_i : ∀ i, IsMinOn (f_i i) Set.univ (xStar_i i))
    (seq : Ω → ℕ → Fin N) (hmeas : ∀ k, Measurable (fun ω ↦ seq ω k))
    (hindep : iIndepFun (fun k ω ↦ seq ω k) P)
    (hunif : ∀ (k : ℕ) (i : Fin N), P.real {ω | seq ω k = i} = 1 / (N : ℝ)) :
    let α := 1 / (16 * L * (τ : ℝ))
    let κ := L / μ
    let B := minNormRadius xStar xStar_i
    1 - δ ≤ P.real {ω | suboptGap f_i xStar (sagaIterate f_i (seq ω) α K) ≤
      6 * L * B ^ 2 * (1 - 1 / (64 * (τ : ℝ) * κ)) ^ K} := by
  intro α κ B
  have hK : 0 < K := Nat.zero_lt_of_lt hτK
  have hτ_pos : 0 < τ :=
    tau_pos_of_log_bound (N := N) (c := 8 / 3) (by norm_num) hK hδ0 hδ1 (by linarith)
  have hprob := prob_goodStalenessEvent_ge_one_sub P hK hδ0 hδ1 hτ seq hmeas hindep hunif
  refine hprob.trans (measureReal_mono fun ω hG ↦ ?_)
  exact saga_sc_convergence_of_goodStalenessEvent hL hμ hτ_pos hτK hf hconv hmin hmin_i hG

/-- Theorem 3.10 (SAG, Non-Convex Case): under I.I.D. uniform component sampling, for any
`δ ∈ (0, 1)`, `τ ≥ (8 * N / 3) * log (N * K / δ)` with `K ≥ 2 * τ`, and `α = 1 / (16 * L * τ)`,
`(1 / (K - τ)) ∑_{k=τ}^{K-1} ‖∇ f(x_k^{SAG})‖^2 ≤ 768 * L^2 * B^2 * τ / K` with probability
at least `1 - δ`. -/
theorem sag_nonconvex_high_prob_convergence {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {N d K τ : ℕ} [NeZero N] {L δ : ℝ}
    (hL : 0 < L) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hτ : (8 * (N : ℝ) / 3) * Real.log ((N : ℝ) * (K : ℝ) / δ) ≤ (τ : ℝ))
    (hK : 2 * τ ≤ K)
    {f_i : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i, TauCeti.HasLipschitzGrad L (f_i i) (gradient (f_i i)))
    {xStar : EuclideanSpace ℝ (Fin d)} (hmin : IsMinOn (compositeObj f_i) Set.univ xStar)
    {xStar_i : Fin N → EuclideanSpace ℝ (Fin d)}
    (hmin_i : ∀ i, IsMinOn (f_i i) Set.univ (xStar_i i))
    (seq : Ω → ℕ → Fin N) (hmeas : ∀ k, Measurable (fun ω ↦ seq ω k))
    (hindep : iIndepFun (fun k ω ↦ seq ω k) P)
    (hunif : ∀ (k : ℕ) (i : Fin N), P.real {ω | seq ω k = i} = 1 / (N : ℝ)) :
    let α := 1 / (16 * L * (τ : ℝ))
    let B := minNormRadius xStar xStar_i
    1 - δ ≤ P.real {ω | (1 / ((K - τ : ℕ) : ℝ)) *
      ∑ k ∈ Finset.Ico τ K, ‖gradient (compositeObj f_i) (sagIterate f_i (seq ω) α k)‖ ^ 2 ≤
      768 * L ^ 2 * B ^ 2 * (τ : ℝ) / (K : ℝ)} := by
  intro α B
  rcases eq_or_lt_of_le (Nat.zero_le K) with rfl | hK_pos
  · have huniv : {ω | (1 / ((0 - τ : ℕ) : ℝ)) *
        ∑ k ∈ Finset.Ico τ 0, ‖gradient (compositeObj f_i) (sagIterate f_i (seq ω) α k)‖ ^ 2 ≤
        768 * L ^ 2 * B ^ 2 * (τ : ℝ) / ((0 : ℕ) : ℝ)} = Set.univ := by
      ext ω; simp
    rw [huniv, probReal_univ]
    linarith
  · have hτ_pos : 0 < τ :=
      tau_pos_of_log_bound (N := N) (c := 8 / 3) (by norm_num) hK_pos hδ0 hδ1 (by linarith)
    have hprob := prob_goodStalenessEvent_ge_one_sub P hK_pos hδ0 hδ1 hτ seq hmeas hindep hunif
    refine hprob.trans (measureReal_mono fun ω hG ↦ ?_)
    exact sag_nonconvex_convergence_of_goodStalenessEvent hL hτ_pos hK hf hmin hmin_i hG

/-- Theorem 3.10 (SAGA, Non-Convex Case): under I.I.D. uniform component sampling, for any
`δ ∈ (0, 1)`, `τ ≥ (8 * N / 3) * log (N * K / δ)` with `K ≥ 2 * τ`, and `α = 1 / (16 * L * τ)`,
`(1 / (K - τ)) ∑_{k=τ}^{K-1} ‖∇ f(x_k^{SAGA})‖^2 ≤ 768 * L^2 * B^2 * τ / K` with probability
at least `1 - δ`. -/
theorem saga_nonconvex_high_prob_convergence {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {N d K τ : ℕ} [NeZero N] {L δ : ℝ}
    (hL : 0 < L) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hτ : (8 * (N : ℝ) / 3) * Real.log ((N : ℝ) * (K : ℝ) / δ) ≤ (τ : ℝ))
    (hK : 2 * τ ≤ K)
    {f_i : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i, TauCeti.HasLipschitzGrad L (f_i i) (gradient (f_i i)))
    {xStar : EuclideanSpace ℝ (Fin d)} (hmin : IsMinOn (compositeObj f_i) Set.univ xStar)
    {xStar_i : Fin N → EuclideanSpace ℝ (Fin d)}
    (hmin_i : ∀ i, IsMinOn (f_i i) Set.univ (xStar_i i))
    (seq : Ω → ℕ → Fin N) (hmeas : ∀ k, Measurable (fun ω ↦ seq ω k))
    (hindep : iIndepFun (fun k ω ↦ seq ω k) P)
    (hunif : ∀ (k : ℕ) (i : Fin N), P.real {ω | seq ω k = i} = 1 / (N : ℝ)) :
    let α := 1 / (16 * L * (τ : ℝ))
    let B := minNormRadius xStar xStar_i
    1 - δ ≤ P.real {ω | (1 / ((K - τ : ℕ) : ℝ)) *
      ∑ k ∈ Finset.Ico τ K, ‖gradient (compositeObj f_i) (sagaIterate f_i (seq ω) α k)‖ ^ 2 ≤
      768 * L ^ 2 * B ^ 2 * (τ : ℝ) / (K : ℝ)} := by
  intro α B
  rcases eq_or_lt_of_le (Nat.zero_le K) with rfl | hK_pos
  · have huniv : {ω | (1 / ((0 - τ : ℕ) : ℝ)) *
        ∑ k ∈ Finset.Ico τ 0, ‖gradient (compositeObj f_i) (sagaIterate f_i (seq ω) α k)‖ ^ 2 ≤
        768 * L ^ 2 * B ^ 2 * (τ : ℝ) / ((0 : ℕ) : ℝ)} = Set.univ := by
      ext ω; simp
    rw [huniv, probReal_univ]
    linarith
  · have hτ_pos : 0 < τ :=
      tau_pos_of_log_bound (N := N) (c := 8 / 3) (by norm_num) hK_pos hδ0 hδ1 (by linarith)
    have hprob := prob_goodStalenessEvent_ge_one_sub P hK_pos hδ0 hδ1 hτ seq hmeas hindep hunif
    refine hprob.trans (measureReal_mono fun ω hG ↦ ?_)
    exact saga_nonconvex_convergence_of_goodStalenessEvent hL hτ_pos hK hf hmin hmin_i hG

end IIDUniform

end Papers.arxiv_2602_05304

end

module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ran Zhang, Shunchang Su, Xue Ren, "Traveling waves for SIR model on two-dimensional lattice",
arXiv:2602.16172 (v1), https://arxiv.org/abs/2602.16172. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2602_16172.TruncatedEstimates

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# Existence, Strict Bounds, and Harnack Shift-Ratio Estimates for Traveling Wave Profiles

This module formalizes Section 3.2 Steps 1–3 and Lemma `\label{10}` (`ll. 735–868`) of Ran Zhang,
Shunchang Su, and Xue Ren, *Traveling waves for SIR model on two-dimensional lattice*
(`arXiv:2602.16172v1`):

- **Step 1 — Diagonal Arzelà–Ascoli extraction as `X_n → ∞`**: taking a sequence of truncated
  fixed points `(S_{X_n}, I_{X_n})` with `X_n = truncThreshold cfg + n + 1` and using their
  uniform global Lipschitz constants from `truncFixedPoint_lipschitz_global`, recursive diagonal
  subsequence extraction on `[-m - 1, m + 1]` combined with the Fundamental Theorem of Calculus
  yields a global `C¹` wave profile solution `(S, I)` sandwiched between `(S⁻, I⁻)` and
  `(S⁺, I⁺)` and converging to `(S₀, 0)` as `ξ → -∞`
  (`exists_waveProfileSolution_of_critWaveSpeed_lt`).
- **Step 2 & Step 3 — Strict positivity and upper bounds**: any nonnegative bounded wave profile
  solution with `I ≥ I⁻` satisfies `0 < S(ξ) < S₀` and `0 < I(ξ)` on `ℝ`
  (`waveProfile_I_pos_of_lowerI`, `waveProfile_pos_bounds`, `waveProfile_strict_bounds`), and when
  `I(ξ) ≤ I₀ = (β S₀ - μ₂) / (α μ₂)` the strict inequality `I(ξ) < I₀` holds everywhere
  (`waveProfile_I_lt_defaultI₀`, `exists_waveProfileSolution_strict_bounds`).
- **Lemma `\label{10}` — Uniform shift-ratio and logarithmic derivative bounds**: using the
  strictly increasing weighted profile `W(ξ) = e^{ν ξ} I(ξ)` with `ν = (4 d₂ + μ₂) / c` and
  two-step integration on `[ξ, ξ + h]` and `[ξ - h / 2, ξ]`, the ratios
  `I(ξ ± sin θ) / I(ξ)`, `I(ξ ± cos θ) / I(ξ)`, and `|I'(ξ) / I(ξ)|` are uniformly bounded on `ℝ`
  for every direction `θ ∈ ℝ` (`waveProfile_I_shift_ratio_bdd`, `waveProfile_deriv_I_div_bdd`).

## Main declarations

- `exists_waveProfileSolution_of_critWaveSpeed_lt`.
- `waveProfile_I_pos_of_lowerI`, `waveProfile_pos_bounds`, `waveProfile_strict_bounds`,
  `waveProfile_I_lt_defaultI₀`, `exists_waveProfileSolution_strict_bounds`.
- `waveProfile_I_shift_ratio_bdd`, `waveProfile_deriv_I_div_bdd`.

## Source correspondence

Structured against `ZhangSuRen_Arxiv.tex` (`ll. 735–868`):
- Step 1 (`ll. 735–770`): `exists_waveProfileSolution_of_critWaveSpeed_lt`.
- Step 2 (`ll. 772–795`): `waveProfile_I_pos_of_lowerI`, `waveProfile_pos_bounds`,
  `waveProfile_strict_bounds`.
- Step 3 (`ll. 797–799`): `waveProfile_I_lt_defaultI₀`,
  `exists_waveProfileSolution_strict_bounds`.
- Lemma `\label{10}` (`ll. 802–868`): `waveProfile_I_shift_ratio_bdd`,
  `waveProfile_deriv_I_div_bdd`.
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set Topology

namespace Papers.arxiv_2602_16172

/-! ### 1. Step 1: Diagonal Arzelà–Ascoli extraction on compact intervals -/

private noncomputable def waveRhsS (P : SIRWaveParams) (θ c : ℝ) (S I : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  (P.d₁ * waveShiftOp θ S ξ + P.Λ - sirIncidence P (S ξ) (I ξ) - P.μ₁ * S ξ) / c

private noncomputable def waveRhsI (P : SIRWaveParams) (θ c : ℝ) (S I : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  (P.d₂ * waveShiftOp θ I ξ + sirIncidence P (S ξ) (I ξ) - P.μ₂ * I ξ) / c

private lemma continuous_waveRhsS {P : SIRWaveParams} (θ c : ℝ) {S I : ℝ → ℝ}
    (hS : Continuous S) (hI : Continuous I) (hI_nonneg : ∀ ξ : ℝ, 0 ≤ I ξ) :
    Continuous (waveRhsS P θ c S I) := by
  have hden : ∀ ξ : ℝ, 1 + P.α * I ξ ≠ 0 := fun ξ ↦ (P.one_add_α_mul_pos (hI_nonneg ξ)).ne'
  unfold waveRhsS
  exact (((((continuous_const.mul (continuous_waveShiftOp θ hS)).add continuous_const).sub
    (continuous_sirIncidence P hS hI hden)).sub (continuous_const.mul hS)).div_const c)

private lemma continuous_waveRhsI {P : SIRWaveParams} (θ c : ℝ) {S I : ℝ → ℝ}
    (hS : Continuous S) (hI : Continuous I) (hI_nonneg : ∀ ξ : ℝ, 0 ≤ I ξ) :
    Continuous (waveRhsI P θ c S I) := by
  have hden : ∀ ξ : ℝ, 1 + P.α * I ξ ≠ 0 := fun ξ ↦ (P.one_add_α_mul_pos (hI_nonneg ξ)).ne'
  unfold waveRhsI
  exact ((((continuous_const.mul (continuous_waveShiftOp θ hI)).add
    (continuous_sirIncidence P hS hI hden)).sub (continuous_const.mul hI)).div_const c)

private lemma exists_subseq_tendstoUniformlyOn_Icc {F : ℕ → ℝ → ℝ × ℝ}
    (hcont : ∀ n : ℕ, Continuous (F n)) {Q : Set (ℝ × ℝ)} (hQ : IsCompact Q)
    (hbd : ∀ (n : ℕ) (ξ : ℝ), F n ξ ∈ Q) {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ (n : ℕ) (x y : ℝ), dist (F n x) (F n y) ≤ L * dist x y)
    (m : ℕ) (ψ : ℕ → ℕ) :
    ∃ (σ : ℕ → ℕ) (g : Set.Icc (-(m + 1 : ℝ)) (m + 1) → ℝ × ℝ),
      StrictMono σ ∧ Continuous g ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
        ∀ x : Set.Icc (-(m + 1 : ℝ)) (m + 1), dist (F (ψ (σ k)) x.1) (g x) < ε := by
  let K := Set.Icc (-(m + 1 : ℝ)) (m + 1)
  have : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_Icc
  let e := ContinuousMap.isometryEquivBoundedOfCompact K (ℝ × ℝ)
  let seq : ℕ → BoundedContinuousFunction K (ℝ × ℝ) := fun k ↦
    e ⟨fun x : K ↦ F (ψ k) x.1, (hcont (ψ k)).comp continuous_subtype_val⟩
  let A : Set (BoundedContinuousFunction K (ℝ × ℝ)) := Set.range seq
  have hA_in : ∀ (f : BoundedContinuousFunction K (ℝ × ℝ)) (x : K), f ∈ A → f x ∈ Q := by
    rintro f x ⟨k, rfl⟩
    exact hbd (ψ k) x.1
  have hA_eq : Equicontinuous ((↑) : A → K → ℝ × ℝ) := by
    intro x
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    refine ⟨ε / (L + 1), div_pos hε (by positivity), ?_⟩
    rintro y hy ⟨f, k, rfl⟩
    have hdist : dist (seq k y) (seq k x) ≤ L * dist y x := hLip (ψ k) y.1 x.1
    have h1 : L * dist y x ≤ (L + 1) * dist y x :=
      mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
    have h2 : (L + 1) * dist y x < (L + 1) * (ε / (L + 1)) :=
      mul_lt_mul_of_pos_left hy (by positivity)
    have hm : (L + 1) * (ε / (L + 1)) = ε := mul_div_cancel₀ _ (by positivity)
    exact (dist_comm _ _).trans_lt (hdist.trans_lt (h1.trans_lt (hm ▸ h2)))
  have hA_comp : IsCompact (closure A) := BoundedContinuousFunction.arzela_ascoli Q hQ A hA_in hA_eq
  have hmem : ∀ k : ℕ, seq k ∈ closure A := fun k ↦ subset_closure ⟨k, rfl⟩
  obtain ⟨limB, _, σ, hσ_mono, hσ_tend⟩ := hA_comp.tendsto_subseq hmem
  refine ⟨σ, fun x ↦ limB x, hσ_mono, limB.continuous, fun ε hε ↦ ?_⟩
  rw [Metric.tendsto_atTop] at hσ_tend
  obtain ⟨N, hN⟩ := hσ_tend ε hε
  refine eventually_atTop.mpr ⟨N, fun k hk x ↦ ?_⟩
  exact (BoundedContinuousFunction.dist_coe_le_dist x).trans_lt (hN k hk)

private structure DiagStage (F : ℕ → ℝ → ℝ × ℝ) (m : ℕ) where
  subseq : ℕ → ℕ
  lim : Set.Icc (-(m + 1 : ℝ)) (m + 1) → ℝ × ℝ
  mono : StrictMono subseq
  cont : Continuous lim
  tendsto : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
    ∀ x : Set.Icc (-(m + 1 : ℝ)) (m + 1), dist (F (subseq k) x.1) (lim x) < ε

private noncomputable def diagStage {F : ℕ → ℝ → ℝ × ℝ}
    (hcont : ∀ n : ℕ, Continuous (F n)) {Q : Set (ℝ × ℝ)} (hQ : IsCompact Q)
    (hbd : ∀ (n : ℕ) (ξ : ℝ), F n ξ ∈ Q) {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ (n : ℕ) (x y : ℝ), dist (F n x) (F n y) ≤ L * dist x y) :
    ∀ m : ℕ, DiagStage F m
  | 0 =>
    let h := exists_subseq_tendstoUniformlyOn_Icc hcont hQ hbd hL hLip 0 id
    { subseq := h.choose
      lim := h.choose_spec.choose
      mono := h.choose_spec.choose_spec.1
      cont := h.choose_spec.choose_spec.2.1
      tendsto := h.choose_spec.choose_spec.2.2 }
  | m + 1 =>
    let prev := diagStage hcont hQ hbd hL hLip m
    let h := exists_subseq_tendstoUniformlyOn_Icc hcont hQ hbd hL hLip (m + 1) prev.subseq
    { subseq := prev.subseq ∘ h.choose
      lim := h.choose_spec.choose
      mono := prev.mono.comp h.choose_spec.choose_spec.1
      cont := h.choose_spec.choose_spec.2.1
      tendsto := h.choose_spec.choose_spec.2.2 }

private lemma exists_diag_subseq_tendsto_Icc {F : ℕ → ℝ → ℝ × ℝ}
    (hcont : ∀ n : ℕ, Continuous (F n)) {Q : Set (ℝ × ℝ)} (hQ : IsCompact Q)
    (hbd : ∀ (n : ℕ) (ξ : ℝ), F n ξ ∈ Q) {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ (n : ℕ) (x y : ℝ), dist (F n x) (F n y) ≤ L * dist x y) :
    ∃ (φ : ℕ → ℕ) (f : ℝ → ℝ × ℝ),
      StrictMono φ ∧ Continuous f ∧ (∀ ξ : ℝ, f ξ ∈ Q) ∧
      ∀ (m : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ k in atTop,
        ∀ ξ ∈ Set.Icc (-(m + 1 : ℝ)) (m + 1), dist (F (φ k) ξ) (f ξ) < ε := by
  have href : ∀ m d : ℕ, ∃ τ : ℕ → ℕ,
      StrictMono τ ∧
      (diagStage hcont hQ hbd hL hLip (m + d)).subseq =
        (diagStage hcont hQ hbd hL hLip m).subseq ∘ τ := by
    intro m d
    induction d with
    | zero => exact ⟨id, strictMono_id, rfl⟩
    | succ d ih =>
      obtain ⟨τ, hτ, heq⟩ := ih
      let h := exists_subseq_tendstoUniformlyOn_Icc hcont hQ hbd hL hLip
        (m + d + 1) (diagStage hcont hQ hbd hL hLip (m + d)).subseq
      refine ⟨τ ∘ h.choose, hτ.comp h.choose_spec.choose_spec.1, ?_⟩
      exact congrArg (· ∘ h.choose) heq
  let φ : ℕ → ℕ := fun k ↦ (diagStage hcont hQ hbd hL hLip k).subseq k
  have hφ_mono : StrictMono φ := by
    intro a b hab
    let d := b - a - 1
    have hb_eq : b = a + (d + 1) := by omega
    obtain ⟨τ, hτ, heq⟩ := href a (d + 1)
    have hle : b ≤ τ b := hτ.id_le b
    have hlt : a < τ b := hab.trans_le hle
    have hstage_eq :
        (diagStage hcont hQ hbd hL hLip (a + (d + 1))).subseq b =
          (diagStage hcont hQ hbd hL hLip b).subseq b :=
      congrArg (fun n ↦ (diagStage hcont hQ hbd hL hLip n).subseq b) hb_eq.symm
    calc φ a = (diagStage hcont hQ hbd hL hLip a).subseq a := rfl
      _ < (diagStage hcont hQ hbd hL hLip a).subseq (τ b) :=
          (diagStage hcont hQ hbd hL hLip a).mono hlt
      _ = ((diagStage hcont hQ hbd hL hLip a).subseq ∘ τ) b := rfl
      _ = (diagStage hcont hQ hbd hL hLip (a + (d + 1))).subseq b := by rw [← heq]
      _ = φ b := hstage_eq
  let f : ℝ → ℝ × ℝ := fun ξ ↦ limUnder atTop (fun k ↦ F (φ k) ξ)
  have hstage_lim : ∀ (m : ℕ) (x : Set.Icc (-(m + 1 : ℝ)) (m + 1)),
      Tendsto (fun k ↦ F (φ k) x.1) atTop
        (𝓝 ((diagStage hcont hQ hbd hL hLip m).lim x)) := by
    intro m x
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((diagStage hcont hQ hbd hL hLip m).tendsto ε hε)
    refine ⟨max m N, fun k hk ↦ ?_⟩
    have hkm : m ≤ k := le_of_max_le_left hk
    have hkN : N ≤ k := le_of_max_le_right hk
    have hk_eq : k = m + (k - m) := by omega
    obtain ⟨τ, hτ, heq⟩ := href m (k - m)
    have hτ_ge : N ≤ τ k := hkN.trans (hτ.id_le k)
    have hstage_eq :
        (diagStage hcont hQ hbd hL hLip k).subseq k =
          (diagStage hcont hQ hbd hL hLip (m + (k - m))).subseq k :=
      congrArg (fun n ↦ (diagStage hcont hQ hbd hL hLip n).subseq k) hk_eq
    have hφ_eq : φ k = (diagStage hcont hQ hbd hL hLip m).subseq (τ k) := by
      calc φ k = (diagStage hcont hQ hbd hL hLip k).subseq k := rfl
        _ = (diagStage hcont hQ hbd hL hLip (m + (k - m))).subseq k := hstage_eq
        _ = ((diagStage hcont hQ hbd hL hLip m).subseq ∘ τ) k := by rw [heq]
        _ = (diagStage hcont hQ hbd hL hLip m).subseq (τ k) := rfl
    rw [hφ_eq]
    exact hN (τ k) hτ_ge x
  have hf_eq : ∀ (m : ℕ) (x : Set.Icc (-(m + 1 : ℝ)) (m + 1)),
      f x.1 = (diagStage hcont hQ hbd hL hLip m).lim x :=
    fun m x ↦ (hstage_lim m x).limUnder_eq
  have hf_mem : ∀ ξ : ℝ, f ξ ∈ Q := by
    intro ξ
    let m := Nat.ceil |ξ|
    have hξ_mem : ξ ∈ Set.Icc (-(m + 1 : ℝ)) (m + 1) := by
      have habs := abs_le.mp (Nat.le_ceil |ξ|)
      exact ⟨by linarith [habs.1], by linarith [habs.2]⟩
    rw [hf_eq m ⟨ξ, hξ_mem⟩]
    exact hQ.isClosed.mem_of_tendsto (hstage_lim m ⟨ξ, hξ_mem⟩)
      (Eventually.of_forall fun k ↦ hbd (φ k) ξ)
  have hf_cont : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro ξ
    let m := Nat.ceil |ξ|
    have habs := abs_le.mp (Nat.le_ceil |ξ|)
    have hnhds : Set.Icc (-(m + 1 : ℝ)) (m + 1) ∈ 𝓝 ξ :=
      Icc_mem_nhds (by linarith [habs.1]) (by linarith [habs.2])
    have hcongr : f =ᶠ[𝓝 ξ] fun η ↦
        (diagStage hcont hQ hbd hL hLip m).lim ⟨max (-(m + 1 : ℝ)) (min η (m + 1)),
          ⟨le_max_left _ _, max_le (by linarith [habs.1, habs.2]) (min_le_right _ _)⟩⟩ := by
      filter_upwards [hnhds] with η hη
      rw [hf_eq m ⟨η, hη⟩]
      congr 1
      apply Subtype.ext
      simp only [min_eq_left hη.2]
      exact (max_eq_right hη.1).symm
    refine ContinuousAt.congr ?_ hcongr.symm
    exact ((diagStage hcont hQ hbd hL hLip m).cont.comp ((continuous_const.max
      (continuous_id.min continuous_const)).subtype_mk _)).continuousAt
  refine ⟨φ, f, hφ_mono, hf_cont, hf_mem, fun m ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((diagStage hcont hQ hbd hL hLip m).tendsto ε hε)
  refine eventually_atTop.mpr ⟨max m N, fun k hk ξ hξ ↦ ?_⟩
  have hkm : m ≤ k := le_of_max_le_left hk
  have hkN : N ≤ k := le_of_max_le_right hk
  have hk_eq : k = m + (k - m) := by omega
  obtain ⟨τ, hτ, heq⟩ := href m (k - m)
  have hτ_ge : N ≤ τ k := hkN.trans (hτ.id_le k)
  have hstage_eq :
      (diagStage hcont hQ hbd hL hLip k).subseq k =
        (diagStage hcont hQ hbd hL hLip (m + (k - m))).subseq k :=
    congrArg (fun n ↦ (diagStage hcont hQ hbd hL hLip n).subseq k) hk_eq
  have hφ_eq : φ k = (diagStage hcont hQ hbd hL hLip m).subseq (τ k) := by
    calc φ k = (diagStage hcont hQ hbd hL hLip k).subseq k := rfl
      _ = (diagStage hcont hQ hbd hL hLip (m + (k - m))).subseq k := hstage_eq
      _ = ((diagStage hcont hQ hbd hL hLip m).subseq ∘ τ) k := by rw [heq]
      _ = (diagStage hcont hQ hbd hL hLip m).subseq (τ k) := rfl
  rw [hf_eq m ⟨ξ, hξ⟩, hφ_eq]
  exact hN (τ k) hτ_ge ⟨ξ, hξ⟩

/-- **Step 1 (`ll. 735–770`)**: For any supercritical wave speed `c > critWaveSpeed P θ` (`1 < ℜ₀`)
and sub/supersolution configuration `cfg : SubSuperConfig P θ c`, extracting a diagonal
Arzelà–Ascoli limit of truncated fixed points as `X_n → ∞` yields a global `C¹` wave profile
solution `(S, I)` of `IsWaveProfileSolution P θ c S I` sandwiched between `(S⁻, I⁻)` and `(S⁺, I⁺)`
and converging to `(S₀, 0)` as `ξ → -∞`. -/
theorem exists_waveProfileSolution_of_critWaveSpeed_lt {P : SIRWaveParams} {θ c : ℝ}
    (hR : 1 < P.basicReprodNum) (hc : critWaveSpeed P θ < c) (cfg : SubSuperConfig P θ c) :
    ∃ S I : ℝ → ℝ,
      IsWaveProfileSolution P θ c S I ∧
      (∀ ξ : ℝ, lowerS P cfg.ε₁ cfg.M₁ ξ ≤ S ξ ∧ S ξ ≤ upperS P ξ) ∧
      (∀ ξ : ℝ, lowerI (subRootLambda₁ P θ c) cfg.ε₂ cfg.M₂ ξ ≤ I ξ ∧
        I ξ ≤ upperI (subRootLambda₁ P θ c) cfg.I₀ ξ) ∧
      Tendsto (fun ξ ↦ (S ξ, I ξ)) atBot (𝓝 (P.s0, 0)) := by
  have hc_pos : 0 < c := (critWaveSpeed_pos θ hR).trans hc
  have hlam₁ : 0 < subRootLambda₁ P θ c := subRootLambda₁_pos hR hc
  let X : ℕ → ℝ := fun n ↦ truncThreshold cfg + (n : ℝ) + 1
  have hX : ∀ n : ℕ, truncThreshold cfg < X n := fun n ↦ by
    dsimp only [X]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hu_ex : ∀ n : ℕ,
      ∃ u ∈ truncWaveSet P θ c cfg (X n), IsFixedPt (truncOp P θ c cfg (X n)) u :=
    fun n ↦ exists_truncFixedPoint hR hc cfg (hX n)
  let u : ∀ n : ℕ, C(Set.Icc (-(X n)) (X n), ℝ × ℝ) := fun n ↦ (hu_ex n).choose
  have hu_mem : ∀ n : ℕ, u n ∈ truncWaveSet P θ c cfg (X n) := fun n ↦ (hu_ex n).choose_spec.1
  have hu_fix : ∀ n : ℕ, IsFixedPt (truncOp P θ c cfg (X n)) (u n) :=
    fun n ↦ (hu_ex n).choose_spec.2
  let S_n : ℕ → ℝ → ℝ := fun n ↦ truncExtendS P cfg.ε₁ cfg.M₁ (X n) (u n)
  let I_n : ℕ → ℝ → ℝ := fun n ↦ truncExtendI (subRootLambda₁ P θ c) cfg.ε₂ cfg.M₂ (X n) (u n)
  let F_n : ℕ → ℝ → ℝ × ℝ := fun n ξ ↦ (S_n n ξ, I_n n ξ)
  have hS_n_bd : ∀ (n : ℕ) (ξ : ℝ),
      lowerS P cfg.ε₁ cfg.M₁ ξ ≤ S_n n ξ ∧ S_n n ξ ≤ upperS P ξ :=
    fun n ξ ↦ truncExtendS_bounds (hX n) (hu_mem n) ξ
  have hI_n_bd : ∀ (n : ℕ) (ξ : ℝ),
      lowerI (subRootLambda₁ P θ c) cfg.ε₂ cfg.M₂ ξ ≤ I_n n ξ ∧
        I_n n ξ ≤ upperI (subRootLambda₁ P θ c) cfg.I₀ ξ :=
    fun n ξ ↦ truncExtendI_bounds hR hc (hX n) (hu_mem n) ξ
  let Q : Set (ℝ × ℝ) := Set.Icc 0 P.s0 ×ˢ Set.Icc 0 cfg.I₀
  have hQ : IsCompact Q := isCompact_Icc.prod isCompact_Icc
  have hF_bd : ∀ (n : ℕ) (ξ : ℝ), F_n n ξ ∈ Q := by
    intro n ξ
    refine ⟨⟨(lowerS_nonneg P cfg.ε₁ cfg.M₁ ξ).trans (hS_n_bd n ξ).1, ?_⟩,
      ⟨(lowerI_nonneg _ cfg.ε₂ cfg.M₂ ξ).trans (hI_n_bd n ξ).1,
        (hI_n_bd n ξ).2.trans (upperI_le_const _ _ ξ)⟩⟩
    simpa only [upperS_apply] using (hS_n_bd n ξ).2
  obtain ⟨_, _, L_S, L_I, _, _, hL_S_pos, hL_I_pos, hglob⟩ :=
    truncFixedPoint_lipschitz_global hR hc cfg
  let L : ℝ := max L_S L_I
  have hL_pos : 0 < L := lt_max_of_lt_left hL_S_pos
  have hF_Lip : ∀ (n : ℕ) (x y : ℝ), dist (F_n n x) (F_n n y) ≤ L * dist x y := by
    intro n x y
    have hLxy := (hglob (hX n) (hu_mem n) (hu_fix n)).2 x y
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff]
    exact ⟨hLxy.1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)),
      hLxy.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))⟩
  have hF_cont : ∀ n : ℕ, Continuous (F_n n) :=
    fun n ↦ (continuous_truncExtendS (hX n) (hu_mem n)).prodMk
      (continuous_truncExtendI (hX n) (hu_mem n))
  obtain ⟨φ, f, hφ_mono, hf_cont, _, hunif⟩ :=
    exists_diag_subseq_tendsto_Icc hF_cont hQ hF_bd hL_pos.le hF_Lip
  let S : ℝ → ℝ := fun ξ ↦ (f ξ).1
  let I : ℝ → ℝ := fun ξ ↦ (f ξ).2
  have hS_cont : Continuous S := continuous_fst.comp hf_cont
  have hI_cont : Continuous I := continuous_snd.comp hf_cont
  have hunif_SI : ∀ (m : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ k in atTop,
      ∀ ξ ∈ Set.Icc (-(m + 1 : ℝ)) (m + 1),
        |S_n (φ k) ξ - S ξ| < ε ∧ |I_n (φ k) ξ - I ξ| < ε := by
    intro m ε hε
    filter_upwards [hunif m ε hε] with k hk ξ hξ
    have hd := hk ξ hξ
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff] at hd
    exact hd
  have hS_sand : ∀ ξ : ℝ, lowerS P cfg.ε₁ cfg.M₁ ξ ≤ S ξ ∧ S ξ ≤ upperS P ξ := by
    intro ξ
    let m := Nat.ceil |ξ|
    have hξ_mem : ξ ∈ Set.Icc (-(m + 1 : ℝ)) (m + 1) := by
      have habs := abs_le.mp (Nat.le_ceil |ξ|)
      exact ⟨by linarith [habs.1], by linarith [habs.2]⟩
    have hlim : Tendsto (fun k ↦ S_n (φ k) ξ) atTop (𝓝 (S ξ)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hunif_SI m ε hε)
      exact ⟨N, fun k hk ↦ (hN k hk ξ hξ_mem).1⟩
    exact ⟨ge_of_tendsto' hlim fun k ↦ (hS_n_bd (φ k) ξ).1,
      le_of_tendsto' hlim fun k ↦ (hS_n_bd (φ k) ξ).2⟩
  have hI_sand : ∀ ξ : ℝ, lowerI (subRootLambda₁ P θ c) cfg.ε₂ cfg.M₂ ξ ≤ I ξ ∧
      I ξ ≤ upperI (subRootLambda₁ P θ c) cfg.I₀ ξ := by
    intro ξ
    let m := Nat.ceil |ξ|
    have hξ_mem : ξ ∈ Set.Icc (-(m + 1 : ℝ)) (m + 1) := by
      have habs := abs_le.mp (Nat.le_ceil |ξ|)
      exact ⟨by linarith [habs.1], by linarith [habs.2]⟩
    have hlim : Tendsto (fun k ↦ I_n (φ k) ξ) atTop (𝓝 (I ξ)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hunif_SI m ε hε)
      exact ⟨N, fun k hk ↦ (hN k hk ξ hξ_mem).2⟩
    exact ⟨ge_of_tendsto' hlim fun k ↦ (hI_n_bd (φ k) ξ).1,
      le_of_tendsto' hlim fun k ↦ (hI_n_bd (φ k) ξ).2⟩
  have hI_nonneg : ∀ ξ : ℝ, 0 ≤ I ξ :=
    fun ξ ↦ (lowerI_nonneg _ cfg.ε₂ cfg.M₂ ξ).trans (hI_sand ξ).1
  have hint_le : ∀ {a b : ℝ}, a ≤ b →
      (∫ ξ in a..b, waveRhsS P θ c S I ξ) = S b - S a ∧
      (∫ ξ in a..b, waveRhsI P θ c S I ξ) = I b - I a := by
    intro a b hab
    let m := Nat.ceil (max |a| |b| + 2)
    have hm_bound : max |a| |b| + 2 ≤ (m : ℝ) := Nat.le_ceil _
    have ha_abs := abs_le.mp ((le_max_left |a| |b|).trans (by linarith))
    have hb_abs := abs_le.mp ((le_max_right |a| |b|).trans (by linarith))
    have hsub_shift : ∀ ξ ∈ Set.Icc a b,
        ξ ∈ Set.Icc (-(m + 1 : ℝ)) (m + 1) ∧
        ξ + Real.sin θ ∈ Set.Icc (-(m + 1 : ℝ)) (m + 1) ∧
        ξ - Real.sin θ ∈ Set.Icc (-(m + 1 : ℝ)) (m + 1) ∧
        ξ + Real.cos θ ∈ Set.Icc (-(m + 1 : ℝ)) (m + 1) ∧
        ξ - Real.cos θ ∈ Set.Icc (-(m + 1 : ℝ)) (m + 1) := by
      intro ξ hξ
      have hs1 := Real.neg_one_le_sin θ
      have hs2 := Real.sin_le_one θ
      have hc1 := Real.neg_one_le_cos θ
      have hc2 := Real.cos_le_one θ
      refine ⟨⟨by linarith [hξ.1, ha_abs.1], by linarith [hξ.2, hb_abs.2]⟩,
        ⟨by linarith [hξ.1, ha_abs.1], by linarith [hξ.2, hb_abs.2]⟩,
        ⟨by linarith [hξ.1, ha_abs.1], by linarith [hξ.2, hb_abs.2]⟩,
        ⟨by linarith [hξ.1, ha_abs.1], by linarith [hξ.2, hb_abs.2]⟩,
        ⟨by linarith [hξ.1, ha_abs.1], by linarith [hξ.2, hb_abs.2]⟩⟩
    have hsub_X : ∀ᶠ k in atTop, Set.Icc a b ⊆ Set.Ioo (-(X (φ k))) (X (φ k)) := by
      refine eventually_atTop.mpr ⟨m + 2, fun k hk ξ hξ ↦ ?_⟩
      have hφ_ge : (m + 2 : ℝ) ≤ (φ k : ℝ) := by exact_mod_cast hk.trans (hφ_mono.id_le k)
      have hX_ge : (m + 3 : ℝ) ≤ X (φ k) := by
        have := truncThreshold_pos cfg; dsimp only [X]; linarith
      exact ⟨by linarith [hξ.1, ha_abs.1], by linarith [hξ.2, hb_abs.2]⟩
    have hftc_k : ∀ᶠ k in atTop,
        (∫ ξ in a..b, waveRhsS P θ c (S_n (φ k)) (I_n (φ k)) ξ) = S_n (φ k) b - S_n (φ k) a ∧
        (∫ ξ in a..b, waveRhsI P θ c (S_n (φ k)) (I_n (φ k)) ξ) = I_n (φ k) b - I_n (φ k) a := by
      filter_upwards [hsub_X] with k hk
      have hI_n_nn : ∀ ξ, 0 ≤ I_n (φ k) ξ :=
        fun ξ ↦ (lowerI_nonneg _ cfg.ε₂ cfg.M₂ ξ).trans (hI_n_bd (φ k) ξ).1
      refine ⟨intervalIntegral.integral_eq_sub_of_hasDerivAt (fun ξ hξ ↦ ?_)
          ((continuous_waveRhsS θ c (continuous_truncExtendS (hX (φ k)) (hu_mem (φ k)))
            (continuous_truncExtendI (hX (φ k)) (hu_mem (φ k))) hI_n_nn).intervalIntegrable a b),
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun ξ hξ ↦ ?_)
          ((continuous_waveRhsI θ c (continuous_truncExtendS (hX (φ k)) (hu_mem (φ k)))
            (continuous_truncExtendI (hX (φ k)) (hu_mem (φ k))) hI_n_nn).intervalIntegrable a b)⟩
      · rw [Set.uIcc_of_le hab] at hξ
        exact hasDerivAt_truncExtendS_Ioo hR hc (hX (φ k)) (hu_mem (φ k)) (hu_fix (φ k)) (hk hξ)
      · rw [Set.uIcc_of_le hab] at hξ
        exact hasDerivAt_truncExtendI_Ioo hR hc (hX (φ k)) (hu_mem (φ k)) (hu_fix (φ k)) (hk hξ)
    let C_S : ℝ := (8 * P.d₁ + P.β / P.α + P.μ₁ + P.β * P.s0) / c
    let C_I : ℝ := (8 * P.d₂ + P.β / P.α + P.β * P.s0 + P.μ₂) / c
    have hC_S_pos : 0 < C_S := by
      have hd₁ := P.hd₁; have hβ := P.hβ; have hα := P.hα; have hμ₁ := P.hμ₁
      have hs₀ := P.s0_pos; positivity
    have hC_I_pos : 0 < C_I := by
      have hd₂ := P.hd₂; have hβ := P.hβ; have hα := P.hα; have hμ₂ := P.hμ₂
      have hs₀ := P.s0_pos; positivity
    have hdiff_bound : ∀ (k : ℕ) (δ : ℝ), 0 < δ →
        (∀ ξ ∈ Set.Icc (-(m + 1 : ℝ)) (m + 1),
          |S_n (φ k) ξ - S ξ| < δ ∧ |I_n (φ k) ξ - I ξ| < δ) →
        ∀ ξ ∈ Set.Icc a b,
          |waveRhsS P θ c (S_n (φ k)) (I_n (φ k)) ξ - waveRhsS P θ c S I ξ| ≤ C_S * δ ∧
          |waveRhsI P θ c (S_n (φ k)) (I_n (φ k)) ξ - waveRhsI P θ c S I ξ| ≤ C_I * δ := by
      intro k δ _ hδ ξ hξ
      obtain ⟨h0, h1, h2, h3, h4⟩ := hsub_shift ξ hξ
      have hS0 := (hδ ξ h0).1.le
      have hI0 := (hδ ξ h0).2.le
      have hshiftS : |waveShiftOp θ (S_n (φ k)) ξ - waveShiftOp θ S ξ| ≤ 8 * δ := by
        simp only [waveShiftOp_apply]
        have t1 := (hδ _ h1).1.le
        have t2 := (hδ _ h2).1.le
        have t3 := (hδ _ h3).1.le
        have t4 := (hδ _ h4).1.le
        rw [abs_le]
        constructor <;> linarith
          [abs_le.mp (by linarith : |S_n (φ k) (ξ + Real.sin θ) - S (ξ + Real.sin θ)| ≤ δ),
           abs_le.mp (by linarith : |S_n (φ k) (ξ - Real.sin θ) - S (ξ - Real.sin θ)| ≤ δ),
           abs_le.mp (by linarith : |S_n (φ k) (ξ + Real.cos θ) - S (ξ + Real.cos θ)| ≤ δ),
           abs_le.mp (by linarith : |S_n (φ k) (ξ - Real.cos θ) - S (ξ - Real.cos θ)| ≤ δ),
           abs_le.mp hS0]
      have hshiftI : |waveShiftOp θ (I_n (φ k)) ξ - waveShiftOp θ I ξ| ≤ 8 * δ := by
        simp only [waveShiftOp_apply]
        have t1 := (hδ _ h1).2.le
        have t2 := (hδ _ h2).2.le
        have t3 := (hδ _ h3).2.le
        have t4 := (hδ _ h4).2.le
        rw [abs_le]
        constructor <;> linarith
          [abs_le.mp (by linarith : |I_n (φ k) (ξ + Real.sin θ) - I (ξ + Real.sin θ)| ≤ δ),
           abs_le.mp (by linarith : |I_n (φ k) (ξ - Real.sin θ) - I (ξ - Real.sin θ)| ≤ δ),
           abs_le.mp (by linarith : |I_n (φ k) (ξ + Real.cos θ) - I (ξ + Real.cos θ)| ≤ δ),
           abs_le.mp (by linarith : |I_n (φ k) (ξ - Real.cos θ) - I (ξ - Real.cos θ)| ≤ δ),
           abs_le.mp hI0]
      have hinc : |sirIncidence P (S_n (φ k) ξ) (I_n (φ k) ξ) - sirIncidence P (S ξ) (I ξ)| ≤
          (P.β / P.α + P.β * P.s0) * δ := by
        have hI_n_nn : 0 ≤ I_n (φ k) ξ :=
          (lowerI_nonneg _ cfg.ε₂ cfg.M₂ ξ).trans (hI_n_bd (φ k) ξ).1
        have h0' := abs_sirIncidence_sub_le P (S_n (φ k) ξ) (S ξ) hI_n_nn (hI_nonneg ξ)
        have hS_abs : |S ξ| ≤ P.s0 := abs_le.mpr
          ⟨by linarith [(lowerS_nonneg P cfg.ε₁ cfg.M₁ ξ).trans (hS_sand ξ).1, P.s0_pos],
           by simpa only [upperS_apply] using (hS_sand ξ).2⟩
        have ha := mul_le_mul_of_nonneg_right hS0 (div_pos P.hβ P.hα).le
        have hb := mul_le_mul (mul_le_mul_of_nonneg_left hS_abs P.hβ.le) hI0 (abs_nonneg _)
          (mul_nonneg P.hβ.le P.s0_pos.le)
        linarith
      refine ⟨?_, ?_⟩
      · unfold waveRhsS
        rw [← sub_div, abs_div, abs_of_pos hc_pos,
          show C_S * δ = (8 * P.d₁ + P.β / P.α + P.μ₁ + P.β * P.s0) * δ / c by
            dsimp only [C_S]; ring]
        refine div_le_div_of_nonneg_right ?_ hc_pos.le
        have hd1 : |P.d₁ * (waveShiftOp θ (S_n (φ k)) ξ - waveShiftOp θ S ξ)| ≤
            8 * P.d₁ * δ := by
          rw [abs_mul, abs_of_pos P.hd₁]
          exact (mul_le_mul_of_nonneg_left hshiftS P.hd₁.le).trans_eq (by ring)
        have hm1 : |P.μ₁ * (S_n (φ k) ξ - S ξ)| ≤ P.μ₁ * δ := by
          rw [abs_mul, abs_of_pos P.hμ₁]; exact mul_le_mul_of_nonneg_left hS0 P.hμ₁.le
        have heq :
            (P.d₁ * waveShiftOp θ (S_n (φ k)) ξ + P.Λ -
              sirIncidence P (S_n (φ k) ξ) (I_n (φ k) ξ) - P.μ₁ * S_n (φ k) ξ) -
            (P.d₁ * waveShiftOp θ S ξ + P.Λ - sirIncidence P (S ξ) (I ξ) - P.μ₁ * S ξ) =
            P.d₁ * (waveShiftOp θ (S_n (φ k)) ξ - waveShiftOp θ S ξ) -
              (sirIncidence P (S_n (φ k) ξ) (I_n (φ k) ξ) - sirIncidence P (S ξ) (I ξ)) -
              P.μ₁ * (S_n (φ k) ξ - S ξ) := by ring
        rw [heq]
        have t1 := (abs_sub _ _).trans (add_le_add hd1 hinc)
        exact ((abs_sub _ _).trans (add_le_add t1 hm1)).trans_eq (by ring)
      · unfold waveRhsI
        rw [← sub_div, abs_div, abs_of_pos hc_pos,
          show C_I * δ = (8 * P.d₂ + P.β / P.α + P.β * P.s0 + P.μ₂) * δ / c by
            dsimp only [C_I]; ring]
        refine div_le_div_of_nonneg_right ?_ hc_pos.le
        have hd2 : |P.d₂ * (waveShiftOp θ (I_n (φ k)) ξ - waveShiftOp θ I ξ)| ≤
            8 * P.d₂ * δ := by
          rw [abs_mul, abs_of_pos P.hd₂]
          exact (mul_le_mul_of_nonneg_left hshiftI P.hd₂.le).trans_eq (by ring)
        have hm2 : |P.μ₂ * (I_n (φ k) ξ - I ξ)| ≤ P.μ₂ * δ := by
          rw [abs_mul, abs_of_pos P.hμ₂]; exact mul_le_mul_of_nonneg_left hI0 P.hμ₂.le
        have heq :
            (P.d₂ * waveShiftOp θ (I_n (φ k)) ξ +
              sirIncidence P (S_n (φ k) ξ) (I_n (φ k) ξ) - P.μ₂ * I_n (φ k) ξ) -
            (P.d₂ * waveShiftOp θ I ξ + sirIncidence P (S ξ) (I ξ) - P.μ₂ * I ξ) =
            P.d₂ * (waveShiftOp θ (I_n (φ k)) ξ - waveShiftOp θ I ξ) +
              (sirIncidence P (S_n (φ k) ξ) (I_n (φ k) ξ) - sirIncidence P (S ξ) (I ξ)) -
              P.μ₂ * (I_n (φ k) ξ - I ξ) := by ring
        rw [heq]
        have t1 := (abs_add_le _ _).trans (add_le_add hd2 hinc)
        exact ((abs_sub _ _).trans (add_le_add t1 hm2)).trans_eq (by ring)
    have htend_intS : Tendsto
        (fun k ↦ ∫ ξ in a..b, waveRhsS P θ c (S_n (φ k)) (I_n (φ k)) ξ) atTop
        (𝓝 (∫ ξ in a..b, waveRhsS P θ c S I ξ)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      let δ := ε / (C_S * (|b - a| + 1))
      have hδ : 0 < δ := div_pos hε (by positivity)
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hunif_SI m δ hδ)
      refine ⟨N, fun k hk ↦ ?_⟩
      have hI_n_nn : ∀ ξ, 0 ≤ I_n (φ k) ξ :=
        fun ξ ↦ (lowerI_nonneg _ cfg.ε₂ cfg.M₂ ξ).trans (hI_n_bd (φ k) ξ).1
      have hint1 := (continuous_waveRhsS (P := P) θ c
        (continuous_truncExtendS (hX (φ k)) (hu_mem (φ k)))
        (continuous_truncExtendI (hX (φ k)) (hu_mem (φ k))) hI_n_nn).intervalIntegrable
        (μ := volume) a b
      have hint2 := (continuous_waveRhsS (P := P) θ c hS_cont hI_cont hI_nonneg).intervalIntegrable
        (μ := volume) a b
      rw [Real.dist_eq, ← intervalIntegral.integral_sub hint1 hint2]
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
        (C := C_S * δ) (fun ξ hξ ↦ by
          rw [Set.uIoc_of_le hab] at hξ
          rw [Real.norm_eq_abs]
          exact (hdiff_bound k δ hδ (hN k hk) ξ ⟨hξ.1.le, hξ.2⟩).1)
      rw [Real.norm_eq_abs] at hnorm
      have hlt : C_S * δ * |b - a| < ε := by
        have h1 : C_S * δ * |b - a| < C_S * δ * (|b - a| + 1) :=
          mul_lt_mul_of_pos_left (lt_add_one _) (mul_pos hC_S_pos hδ)
        have h2 : C_S * δ * (|b - a| + 1) = ε := by
          dsimp only [δ]
          field_simp
        linarith
      exact hnorm.trans_lt hlt
    have htend_intI : Tendsto
        (fun k ↦ ∫ ξ in a..b, waveRhsI P θ c (S_n (φ k)) (I_n (φ k)) ξ) atTop
        (𝓝 (∫ ξ in a..b, waveRhsI P θ c S I ξ)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      let δ := ε / (C_I * (|b - a| + 1))
      have hδ : 0 < δ := div_pos hε (by positivity)
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hunif_SI m δ hδ)
      refine ⟨N, fun k hk ↦ ?_⟩
      have hI_n_nn : ∀ ξ, 0 ≤ I_n (φ k) ξ :=
        fun ξ ↦ (lowerI_nonneg _ cfg.ε₂ cfg.M₂ ξ).trans (hI_n_bd (φ k) ξ).1
      have hint1 := (continuous_waveRhsI (P := P) θ c
        (continuous_truncExtendS (hX (φ k)) (hu_mem (φ k)))
        (continuous_truncExtendI (hX (φ k)) (hu_mem (φ k))) hI_n_nn).intervalIntegrable
        (μ := volume) a b
      have hint2 := (continuous_waveRhsI (P := P) θ c hS_cont hI_cont hI_nonneg).intervalIntegrable
        (μ := volume) a b
      rw [Real.dist_eq, ← intervalIntegral.integral_sub hint1 hint2]
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
        (C := C_I * δ) (fun ξ hξ ↦ by
          rw [Set.uIoc_of_le hab] at hξ
          rw [Real.norm_eq_abs]
          exact (hdiff_bound k δ hδ (hN k hk) ξ ⟨hξ.1.le, hξ.2⟩).2)
      rw [Real.norm_eq_abs] at hnorm
      have hlt : C_I * δ * |b - a| < ε := by
        have h1 : C_I * δ * |b - a| < C_I * δ * (|b - a| + 1) :=
          mul_lt_mul_of_pos_left (lt_add_one _) (mul_pos hC_I_pos hδ)
        have h2 : C_I * δ * (|b - a| + 1) = ε := by
          dsimp only [δ]
          field_simp
        linarith
      exact hnorm.trans_lt hlt
    have ha_mem : a ∈ Set.Icc (-(m + 1 : ℝ)) (m + 1) :=
      ⟨by linarith [ha_abs.1], by linarith [ha_abs.2]⟩
    have hb_mem : b ∈ Set.Icc (-(m + 1 : ℝ)) (m + 1) :=
      ⟨by linarith [hb_abs.1], by linarith [hb_abs.2]⟩
    have htend_Sb : Tendsto (fun k ↦ S_n (φ k) b) atTop (𝓝 (S b)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hunif_SI m ε hε)
      exact ⟨N, fun k hk ↦ (hN k hk b hb_mem).1⟩
    have htend_Sa : Tendsto (fun k ↦ S_n (φ k) a) atTop (𝓝 (S a)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hunif_SI m ε hε)
      exact ⟨N, fun k hk ↦ (hN k hk a ha_mem).1⟩
    have htend_Ib : Tendsto (fun k ↦ I_n (φ k) b) atTop (𝓝 (I b)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hunif_SI m ε hε)
      exact ⟨N, fun k hk ↦ (hN k hk b hb_mem).2⟩
    have htend_Ia : Tendsto (fun k ↦ I_n (φ k) a) atTop (𝓝 (I a)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hunif_SI m ε hε)
      exact ⟨N, fun k hk ↦ (hN k hk a ha_mem).2⟩
    have htend_rhsS : Tendsto (fun k ↦ S_n (φ k) b - S_n (φ k) a) atTop (𝓝 (S b - S a)) :=
      htend_Sb.sub htend_Sa
    have htend_rhsI : Tendsto (fun k ↦ I_n (φ k) b - I_n (φ k) a) atTop (𝓝 (I b - I a)) :=
      htend_Ib.sub htend_Ia
    refine ⟨tendsto_nhds_unique (htend_intS.congr' (hftc_k.mono fun _ h ↦ h.1)) htend_rhsS,
      tendsto_nhds_unique (htend_intI.congr' (hftc_k.mono fun _ h ↦ h.2)) htend_rhsI⟩
  have hint_all : ∀ ξ : ℝ,
      (∫ t in (0 : ℝ)..ξ, waveRhsS P θ c S I t) = S ξ - S 0 ∧
      (∫ t in (0 : ℝ)..ξ, waveRhsI P θ c S I t) = I ξ - I 0 := by
    intro ξ
    rcases le_total 0 ξ with h0ξ | hξ0
    · exact hint_le h0ξ
    · obtain ⟨h1, h2⟩ := hint_le hξ0
      rw [intervalIntegral.integral_symm 0 ξ] at h1 h2
      exact ⟨by linarith, by linarith⟩
  have hS_deriv : ∀ ξ : ℝ, HasDerivAt S (waveRhsS P θ c S I ξ) ξ := by
    intro ξ
    have hc_rhs := continuous_waveRhsS (P := P) θ c hS_cont hI_cont hI_nonneg
    have hd := (intervalIntegral.integral_hasStrictDerivAt_right
      (hc_rhs.intervalIntegrable 0 ξ) (hc_rhs.stronglyMeasurableAtFilter volume (𝓝 ξ))
      hc_rhs.continuousAt).hasDerivAt
    have hfun : (fun u ↦ ∫ t in (0 : ℝ)..u, waveRhsS P θ c S I t) = fun u ↦ S u - S 0 := by
      ext u; exact (hint_all u).1
    rw [hfun] at hd
    simpa using hd.add_const (S 0)
  have hI_deriv : ∀ ξ : ℝ, HasDerivAt I (waveRhsI P θ c S I ξ) ξ := by
    intro ξ
    have hc_rhs := continuous_waveRhsI (P := P) θ c hS_cont hI_cont hI_nonneg
    have hd := (intervalIntegral.integral_hasStrictDerivAt_right
      (hc_rhs.intervalIntegrable 0 ξ) (hc_rhs.stronglyMeasurableAtFilter volume (𝓝 ξ))
      hc_rhs.continuousAt).hasDerivAt
    have hfun : (fun u ↦ ∫ t in (0 : ℝ)..u, waveRhsI P θ c S I t) = fun u ↦ I u - I 0 := by
      ext u; exact (hint_all u).2
    rw [hfun] at hd
    simpa using hd.add_const (I 0)
  have hsol : IsWaveProfileSolution P θ c S I := by
    refine ⟨fun ξ ↦ (hS_deriv ξ).differentiableAt, fun ξ ↦ (hI_deriv ξ).differentiableAt,
      fun ξ ↦ ?_, fun ξ ↦ ?_⟩
    · rw [(hS_deriv ξ).deriv, waveRhsS, mul_div_cancel₀ _ hc_pos.ne']
    · rw [(hI_deriv ξ).deriv, waveRhsI, mul_div_cancel₀ _ hc_pos.ne']
  have hS_bot : Tendsto S atBot (𝓝 P.s0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le
      (tendsto_lowerS_atBot P cfg.hε₁_pos cfg.M₁) tendsto_const_nhds
      (fun ξ ↦ (hS_sand ξ).1) (fun ξ ↦ by simpa only [upperS_apply] using (hS_sand ξ).2)
  have hI_bot : Tendsto I atBot (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le
      (tendsto_lowerI_atBot hlam₁ cfg.hε₂_pos cfg.M₂)
      (tendsto_upperI_atBot hlam₁ cfg.hI₀_pos.le)
      (fun ξ ↦ (hI_sand ξ).1) (fun ξ ↦ (hI_sand ξ).2)
  exact ⟨S, I, hsol, hS_sand, hI_sand, hS_bot.prodMk_nhds hI_bot⟩

/-! ### 2. Steps 2 and 3: Strict positivity and upper bounds -/

/-- **Step 2a (`ll. 773–783`)**: Any nonnegative wave profile solution with `c > 0` dominating
`lowerI lam₁ ε₂ M₂` (`ε₂ > 0`, `M₂ > 0`) satisfies `0 < I(ξ)` for all `ξ ∈ ℝ` and every
propagation direction `θ ∈ ℝ`. -/
theorem waveProfile_I_pos_of_lowerI {P : SIRWaveParams} {θ c lam₁ ε₂ M₂ : ℝ}
    {S I : ℝ → ℝ} (hsol : IsWaveProfileSolution P θ c S I) (_hc : 0 < c)
    (hI_nonneg : ∀ ξ : ℝ, 0 ≤ I ξ) (hε₂ : 0 < ε₂) (hM₂ : 0 < M₂)
    (hI_lower : ∀ ξ : ℝ, lowerI lam₁ ε₂ M₂ ξ ≤ I ξ) :
    ∀ ξ : ℝ, 0 < I ξ := by
  let δ : ℝ := max |Real.sin θ| |Real.cos θ|
  have hδ_pos : 0 < δ := by
    by_contra hle
    push Not at hle
    have hs : Real.sin θ = 0 :=
      abs_nonpos_iff.mp ((le_max_left _ _).trans hle)
    have hc' : Real.cos θ = 0 :=
      abs_nonpos_iff.mp ((le_max_right _ _).trans hle)
    have h1 := Real.sin_sq_add_cos_sq θ
    rw [hs, hc'] at h1
    norm_num at h1
  have hstep : ∀ η : ℝ, I η = 0 → I (η - δ) = 0 := by
    intro η hη
    have hmin : IsLocalMin I η :=
      Eventually.of_forall fun y ↦ hη ▸ hI_nonneg y
    have hderiv : deriv I η = 0 := hmin.deriv_eq_zero
    have heq := hsol.2.2.2 η
    rw [hderiv, mul_zero, hη, sirIncidence_zero_right, mul_zero, add_zero, sub_zero] at heq
    have hshift : waveShiftOp θ I η = 0 :=
      (mul_eq_zero.mp heq.symm).resolve_left P.hd₂.ne'
    rw [waveShiftOp_apply, hη, mul_zero, sub_zero] at hshift
    have hs1 : I (η + Real.sin θ) = 0 := by
      linarith [hI_nonneg (η + Real.sin θ), hI_nonneg (η - Real.sin θ),
        hI_nonneg (η + Real.cos θ), hI_nonneg (η - Real.cos θ)]
    have hs2 : I (η - Real.sin θ) = 0 := by
      linarith [hI_nonneg (η + Real.sin θ), hI_nonneg (η - Real.sin θ),
        hI_nonneg (η + Real.cos θ), hI_nonneg (η - Real.cos θ)]
    have hc1 : I (η + Real.cos θ) = 0 := by
      linarith [hI_nonneg (η + Real.sin θ), hI_nonneg (η - Real.sin θ),
        hI_nonneg (η + Real.cos θ), hI_nonneg (η - Real.cos θ)]
    have hc2 : I (η - Real.cos θ) = 0 := by
      linarith [hI_nonneg (η + Real.sin θ), hI_nonneg (η - Real.sin θ),
        hI_nonneg (η + Real.cos θ), hI_nonneg (η - Real.cos θ)]
    rcases le_total |Real.cos θ| |Real.sin θ| with hsc | hcs
    · have hδ_eq : δ = |Real.sin θ| := max_eq_left hsc
      rcases le_total 0 (Real.sin θ) with hs_nn | hs_np
      · have : η - δ = η - Real.sin θ := by rw [hδ_eq, abs_of_nonneg hs_nn]
        rwa [this]
      · have : η - δ = η + Real.sin θ := by rw [hδ_eq, abs_of_nonpos hs_np]; ring
        rwa [this]
    · have hδ_eq : δ = |Real.cos θ| := max_eq_right hcs
      rcases le_total 0 (Real.cos θ) with hc_nn | hc_np
      · have : η - δ = η - Real.cos θ := by rw [hδ_eq, abs_of_nonneg hc_nn]
        rwa [this]
      · have : η - δ = η + Real.cos θ := by rw [hδ_eq, abs_of_nonpos hc_np]; ring
        rwa [this]
  intro ξ
  by_contra hle
  have hξ0 : I ξ = 0 := le_antisymm (not_lt.mp hle) (hI_nonneg ξ)
  have hiter : ∀ n : ℕ, I (ξ - (n : ℝ) * δ) = 0 := by
    intro n
    induction n with
    | zero => simpa using hξ0
    | succ n ih =>
      have hrew : ξ - ((n + 1 : ℕ) : ℝ) * δ = (ξ - (n : ℝ) * δ) - δ := by
        push_cast; ring
      rw [hrew]
      exact hstep _ ih
  obtain ⟨n, hn⟩ := exists_nat_gt ((ξ - cornerILow ε₂ M₂) / δ)
  have hlt_corner : ξ - (n : ℝ) * δ < cornerILow ε₂ M₂ := by
    rw [div_lt_iff₀ hδ_pos] at hn
    linarith
  have hlow_pos : 0 < lowerI lam₁ ε₂ M₂ (ξ - (n : ℝ) * δ) := by
    rw [lowerI_of_lt_cornerILow hε₂ hM₂ hlt_corner]
    rw [cornerILow_def, lt_div_iff₀ hε₂, mul_comm] at hlt_corner
    have hexp : Real.exp (ε₂ * (ξ - (n : ℝ) * δ)) < 1 / M₂ := by
      simpa only [Real.exp_log (one_div_pos.mpr hM₂)] using Real.exp_lt_exp.mpr hlt_corner
    have hprod : M₂ * Real.exp (ε₂ * (ξ - (n : ℝ) * δ)) < 1 := by
      have hm := mul_lt_mul_of_pos_left hexp hM₂
      rwa [mul_one_div_cancel hM₂.ne'] at hm
    exact mul_pos (Real.exp_pos _) (sub_pos.mpr hprod)
  have hle_zero := hlow_pos.trans_le (hI_lower (ξ - (n : ℝ) * δ))
  rw [hiter n] at hle_zero
  exact lt_irrefl 0 hle_zero

/-- **Step 2b (`ll. 785–795`)**: Any wave profile solution `(S, I)` with `c > 0`, `0 ≤ S ≤ S₀`,
and `0 < I` satisfies strict susceptible bounds `0 < S(ξ) < S₀` for all `ξ ∈ ℝ`. -/
theorem waveProfile_pos_bounds {P : SIRWaveParams} {θ c : ℝ} {S I : ℝ → ℝ}
    (hsol : IsWaveProfileSolution P θ c S I) (_hc : 0 < c)
    (hS_nonneg : ∀ ξ : ℝ, 0 ≤ S ξ) (hS_le : ∀ ξ : ℝ, S ξ ≤ P.s0)
    (hI_pos : ∀ ξ : ℝ, 0 < I ξ) :
    (∀ ξ : ℝ, 0 < S ξ) ∧ (∀ ξ : ℝ, S ξ < P.s0) := by
  refine ⟨fun ξ₁ ↦ ?_, fun ξ₂ ↦ ?_⟩
  · by_contra hle
    have hS1 : S ξ₁ = 0 := le_antisymm (not_lt.mp hle) (hS_nonneg ξ₁)
    have hmin : IsLocalMin S ξ₁ :=
      Eventually.of_forall fun y ↦ hS1 ▸ hS_nonneg y
    have hderiv : deriv S ξ₁ = 0 := hmin.deriv_eq_zero
    have hshift : 0 ≤ waveShiftOp θ S ξ₁ :=
      waveShiftOp_nonneg_of_forall_ge fun y ↦ hS1 ▸ hS_nonneg y
    have heq := hsol.2.2.1 ξ₁
    rw [hderiv, mul_zero, hS1, sirIncidence_zero_left, mul_zero, sub_zero, sub_zero] at heq
    have hd1 := P.hd₁
    have hΛ := P.hΛ
    linarith [mul_nonneg hd1.le hshift]
  · by_contra hge
    have hS2 : S ξ₂ = P.s0 := le_antisymm (hS_le ξ₂) (not_lt.mp hge)
    have hmax : IsLocalMax S ξ₂ :=
      Eventually.of_forall fun y ↦ hS2 ▸ hS_le y
    have hderiv : deriv S ξ₂ = 0 := hmax.deriv_eq_zero
    have hshift : waveShiftOp θ S ξ₂ ≤ 0 :=
      waveShiftOp_nonpos_of_forall_le fun y ↦ hS2 ▸ hS_le y
    have heq := hsol.2.2.1 ξ₂
    rw [hderiv, mul_zero, hS2, P.μ₁_mul_s0] at heq
    have hd1 := P.hd₁
    have hinc := sirIncidence_pos P P.s0_pos (hI_pos ξ₂)
    linarith [mul_nonpos_of_nonneg_of_nonpos hd1.le hshift]

/-- Combined Step 2 strict positivity and upper-bound theorem (`0 < S < S₀` and `0 < I`). -/
theorem waveProfile_strict_bounds {P : SIRWaveParams} {θ c lam₁ ε₂ M₂ : ℝ}
    {S I : ℝ → ℝ} (hsol : IsWaveProfileSolution P θ c S I) (hc : 0 < c)
    (hS_nonneg : ∀ ξ : ℝ, 0 ≤ S ξ) (hS_le : ∀ ξ : ℝ, S ξ ≤ P.s0)
    (hI_nonneg : ∀ ξ : ℝ, 0 ≤ I ξ) (hε₂ : 0 < ε₂) (hM₂ : 0 < M₂)
    (hI_lower : ∀ ξ : ℝ, lowerI lam₁ ε₂ M₂ ξ ≤ I ξ) :
    (∀ ξ : ℝ, 0 < S ξ) ∧ (∀ ξ : ℝ, S ξ < P.s0) ∧ (∀ ξ : ℝ, 0 < I ξ) := by
  have hI_pos := waveProfile_I_pos_of_lowerI hsol hc hI_nonneg hε₂ hM₂ hI_lower
  obtain ⟨hS_pos, hS_lt⟩ := waveProfile_pos_bounds hsol hc hS_nonneg hS_le hI_pos
  exact ⟨hS_pos, hS_lt, hI_pos⟩

/-- **Step 3 (`ll. 797–799`)**: When `S(ξ) < S₀`, `0 < I(ξ)`, and `I(ξ) ≤ I₀` for
`I₀ = (β S₀ - μ₂) / (α μ₂)`, the strict inequality `I(ξ) < I₀` holds for all `ξ ∈ ℝ`. -/
theorem waveProfile_I_lt_defaultI₀ {P : SIRWaveParams} {θ c : ℝ} {S I : ℝ → ℝ}
    (hsol : IsWaveProfileSolution P θ c S I) (_hc : 0 < c)
    (hS_lt : ∀ ξ : ℝ, S ξ < P.s0) (hI_pos : ∀ ξ : ℝ, 0 < I ξ)
    (hI_le : ∀ ξ : ℝ, I ξ ≤ (P.β * P.s0 - P.μ₂) / (P.α * P.μ₂)) :
    ∀ ξ : ℝ, I ξ < (P.β * P.s0 - P.μ₂) / (P.α * P.μ₂) := by
  let I₀ := (P.β * P.s0 - P.μ₂) / (P.α * P.μ₂)
  intro ξ₃
  by_contra hge
  have hI3 : I ξ₃ = I₀ := le_antisymm (hI_le ξ₃) (not_lt.mp hge)
  have hI₀_pos : 0 < I₀ := hI3 ▸ hI_pos ξ₃
  have hmax : IsLocalMax I ξ₃ :=
    Eventually.of_forall fun y ↦ hI3 ▸ hI_le y
  have hderiv : deriv I ξ₃ = 0 := hmax.deriv_eq_zero
  have hshift : waveShiftOp θ I ξ₃ ≤ 0 :=
    waveShiftOp_nonpos_of_forall_le fun y ↦ hI3 ▸ hI_le y
  have heq := hsol.2.2.2 ξ₃
  rw [hderiv, mul_zero, hI3] at heq
  have hinc_eq : sirIncidence P P.s0 I₀ = P.μ₂ * I₀ := by
    have hden : 1 + P.α * I₀ ≠ 0 := (P.one_add_α_mul_pos hI₀_pos.le).ne'
    rw [sirIncidence_apply, div_eq_iff hden]
    have hαI₀ : P.α * I₀ = (P.β * P.s0 - P.μ₂) / P.μ₂ := by
      dsimp only [I₀]
      field_simp [P.hα.ne', P.hμ₂.ne']
    rw [hαI₀]
    field_simp [P.hμ₂.ne']
    ring
  have hinc_lt : sirIncidence P (S ξ₃) I₀ < sirIncidence P P.s0 I₀ := by
    have hden_pos : 0 < 1 + P.α * I₀ := P.one_add_α_mul_pos hI₀_pos.le
    rw [sirIncidence_apply, sirIncidence_apply, div_lt_div_iff₀ hden_pos hden_pos]
    exact mul_lt_mul_of_pos_right
      (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left (hS_lt ξ₃) P.hβ) hI₀_pos) hden_pos
  have hd2 := P.hd₂
  linarith [mul_nonpos_of_nonneg_of_nonpos hd2.le hshift]

/-- Combined existence and strict bounds (Steps 1–3) for `1 < ℜ₀` and `c > critWaveSpeed P θ`:
there exists a global `C¹` wave profile solution `(S, I)` satisfying `0 < S(ξ) < S₀`,
`0 < I(ξ) < (β S₀ - μ₂) / (α μ₂)` everywhere on `ℝ`, and `(S(ξ), I(ξ)) → (S₀, 0)` as `ξ → -∞`. -/
theorem exists_waveProfileSolution_strict_bounds {P : SIRWaveParams} {θ c : ℝ}
    (hR : 1 < P.basicReprodNum) (hc : critWaveSpeed P θ < c) :
    ∃ S I : ℝ → ℝ,
      IsWaveProfileSolution P θ c S I ∧
      (∀ ξ : ℝ, 0 < S ξ) ∧
      (∀ ξ : ℝ, S ξ < P.s0) ∧
      (∀ ξ : ℝ, 0 < I ξ) ∧
      (∀ ξ : ℝ, I ξ < (P.β * P.s0 - P.μ₂) / (P.α * P.μ₂)) ∧
      Tendsto (fun ξ ↦ (S ξ, I ξ)) atBot (𝓝 (P.s0, 0)) := by
  have hc_pos : 0 < c := (critWaveSpeed_pos θ hR).trans hc
  obtain ⟨cfg, hcfg_I₀⟩ := exists_subSuperConfig_defaultI₀ hR hc
  obtain ⟨S, I, hsol, hS_sand, hI_sand, hbot⟩ :=
    exists_waveProfileSolution_of_critWaveSpeed_lt hR hc cfg
  have hS_nn : ∀ ξ, 0 ≤ S ξ := fun ξ ↦ (lowerS_nonneg P cfg.ε₁ cfg.M₁ ξ).trans (hS_sand ξ).1
  have hS_le : ∀ ξ, S ξ ≤ P.s0 :=
    fun ξ ↦ by simpa only [upperS_apply] using (hS_sand ξ).2
  have hI_nn : ∀ ξ, 0 ≤ I ξ :=
    fun ξ ↦ (lowerI_nonneg _ cfg.ε₂ cfg.M₂ ξ).trans (hI_sand ξ).1
  obtain ⟨hS_pos, hS_lt, hI_pos⟩ := waveProfile_strict_bounds hsol hc_pos hS_nn hS_le hI_nn
    cfg.hε₂_pos (zero_lt_one.trans cfg.hM₂_gt_one) (fun ξ ↦ (hI_sand ξ).1)
  have hI_le : ∀ ξ, I ξ ≤ (P.β * P.s0 - P.μ₂) / (P.α * P.μ₂) := by
    intro ξ
    have h1 := (hI_sand ξ).2.trans (upperI_le_const _ _ ξ)
    rwa [hcfg_I₀] at h1
  exact ⟨S, I, hsol, hS_pos, hS_lt, hI_pos,
    waveProfile_I_lt_defaultI₀ hsol hc_pos hS_lt hI_pos hI_le, hbot⟩

/-! ### 3. Lemma `\label{10}`: Uniform shift-ratio and logarithmic derivative bounds -/

private lemma waveProfile_I_single_shift_ratio_bdd {P : SIRWaveParams} {θ c h : ℝ} {S I : ℝ → ℝ}
    (hsol : IsWaveProfileSolution P θ c S I) (hc : 0 < c)
    (hS_nonneg : ∀ ξ : ℝ, 0 ≤ S ξ) (hI_pos : ∀ ξ : ℝ, 0 < I ξ)
    (hh_mem : h = Real.sin θ ∨ h = -Real.sin θ ∨ h = Real.cos θ ∨ h = -Real.cos θ) :
    ∃ M > 0, ∀ ξ : ℝ, I (ξ + h) / I ξ ≤ M := by
  let ν : ℝ := (4 * P.d₂ + P.μ₂) / c
  have hν_pos : 0 < ν := by
    have hd₂ := P.hd₂; have hμ₂ := P.hμ₂; positivity
  let W : ℝ → ℝ := fun ξ ↦ Real.exp (ν * ξ) * I ξ
  have hW_pos : ∀ ξ : ℝ, 0 < W ξ := fun ξ ↦ mul_pos (Real.exp_pos _) (hI_pos ξ)
  have hW_deriv : ∀ ξ : ℝ, HasDerivAt W (Real.exp (ν * ξ) * (ν * I ξ + deriv I ξ)) ξ := by
    intro ξ
    have hlin : HasDerivAt (fun s ↦ ν * s) ν ξ := by
      simpa using (hasDerivAt_id ξ).const_mul ν
    have hexp : HasDerivAt (fun s ↦ Real.exp (ν * s)) (ν * Real.exp (ν * ξ)) ξ := by
      convert hlin.exp using 1
      ring
    convert hexp.mul (hsol.2.1 ξ).hasDerivAt using 1
    ring
  have hW'_cont : Continuous (deriv W) := by
    have hform : deriv W = fun t ↦ Real.exp (ν * t) * (ν * I t + deriv I t) := by
      ext t; exact (hW_deriv t).deriv
    rw [hform]
    have hderivI_cont := hsol.continuous_deriv_I hc.ne'
      (fun t ↦ (P.one_add_α_mul_pos (hI_pos t).le).ne')
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      ((continuous_const.mul hsol.continuous_I).add hderivI_cont)
  have hW_ge_shift : ∀ ξ : ℝ, (P.d₂ / c) * Real.exp (ν * ξ) * I (ξ + h) ≤ deriv W ξ := by
    intro ξ
    rw [(hW_deriv ξ).deriv]
    have heq := hsol.2.2.2 ξ
    have hcomb : c * (ν * I ξ + deriv I ξ) =
        P.d₂ * (I (ξ + Real.sin θ) + I (ξ - Real.sin θ) +
          I (ξ + Real.cos θ) + I (ξ - Real.cos θ)) + sirIncidence P (S ξ) (I ξ) := by
      have hcν : c * ν = 4 * P.d₂ + P.μ₂ := mul_div_cancel₀ _ hc.ne'
      rw [waveShiftOp_apply] at heq
      linear_combination heq + I ξ * hcν
    have h4 : I (ξ + h) ≤ I (ξ + Real.sin θ) + I (ξ - Real.sin θ) +
        I (ξ + Real.cos θ) + I (ξ - Real.cos θ) := by
      rcases hh_mem with rfl | rfl | rfl | rfl
      · linarith [hI_pos (ξ - Real.sin θ), hI_pos (ξ + Real.cos θ), hI_pos (ξ - Real.cos θ)]
      · rw [← sub_eq_add_neg]
        linarith [hI_pos (ξ + Real.sin θ), hI_pos (ξ + Real.cos θ), hI_pos (ξ - Real.cos θ)]
      · linarith [hI_pos (ξ + Real.sin θ), hI_pos (ξ - Real.sin θ), hI_pos (ξ - Real.cos θ)]
      · rw [← sub_eq_add_neg]
        linarith [hI_pos (ξ + Real.sin θ), hI_pos (ξ - Real.sin θ), hI_pos (ξ + Real.cos θ)]
    have hinc_nn : 0 ≤ sirIncidence P (S ξ) (I ξ) :=
      sirIncidence_nonneg P (hS_nonneg ξ) (hI_pos ξ).le
    have hmul : P.d₂ * I (ξ + h) ≤ c * (ν * I ξ + deriv I ξ) := by
      linarith [mul_le_mul_of_nonneg_left h4 P.hd₂.le]
    have hdiv : (P.d₂ / c) * I (ξ + h) ≤ ν * I ξ + deriv I ξ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hc]
      linarith
    calc (P.d₂ / c) * Real.exp (ν * ξ) * I (ξ + h)
      _ = Real.exp (ν * ξ) * ((P.d₂ / c) * I (ξ + h)) := by ring
      _ ≤ Real.exp (ν * ξ) * (ν * I ξ + deriv I ξ) :=
          mul_le_mul_of_nonneg_left hdiv (Real.exp_pos _).le
  have hW_mono : Monotone W := by
    refine strictMono_of_deriv_pos (fun ξ ↦ ?_) |>.monotone
    have hpos : 0 < (P.d₂ / c) * Real.exp (ν * ξ) * I (ξ + h) :=
      mul_pos (mul_pos (div_pos P.hd₂ hc) (Real.exp_pos _)) (hI_pos _)
    exact hpos.trans_le (hW_ge_shift ξ)
  rcases le_or_gt h 0 with hh_le | hh_pos
  · refine ⟨Real.exp (-ν * h), Real.exp_pos _, fun ξ ↦ ?_⟩
    have hw : W (ξ + h) ≤ W ξ := hW_mono (by linarith)
    dsimp only [W] at hw
    have hexp_split : Real.exp (ν * (ξ + h)) = Real.exp (ν * ξ) * Real.exp (ν * h) := by
      rw [mul_add, Real.exp_add]
    rw [hexp_split] at hw
    have h1 : Real.exp (ν * h) * I (ξ + h) ≤ I ξ :=
      le_of_mul_le_mul_left (by linarith) (Real.exp_pos (ν * ξ))
    rw [div_le_iff₀ (hI_pos ξ)]
    have h2 : I (ξ + h) ≤ Real.exp (-ν * h) * I ξ := by
      have hm := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-ν * h)).le
      have hexp_cancel : Real.exp (-ν * h) * (Real.exp (ν * h) * I (ξ + h)) = I (ξ + h) := by
        rw [← mul_assoc, ← Real.exp_add, show -ν * h + ν * h = 0 by ring, Real.exp_zero, one_mul]
      rwa [hexp_cancel] at hm
    linarith
  · have hW_ge_W : ∀ ξ : ℝ, (P.d₂ / c) * Real.exp (-ν * h) * W (ξ + h) ≤ deriv W ξ := by
      intro ξ
      calc (P.d₂ / c) * Real.exp (-ν * h) * W (ξ + h)
        _ = (P.d₂ / c) * (Real.exp (-ν * h) * Real.exp (ν * (ξ + h))) * I (ξ + h) := by
            dsimp only [W]; ring
        _ = (P.d₂ / c) * Real.exp (ν * ξ) * I (ξ + h) := by
            rw [← Real.exp_add, show -ν * h + ν * (ξ + h) = ν * ξ by ring]
        _ ≤ deriv W ξ := hW_ge_shift ξ
    let C₁ : ℝ := (P.d₂ / c) ^ 2 * h * Real.exp (-2 * ν * h)
    have hC₁_pos : 0 < C₁ := by
      have hd₂ := P.hd₂; positivity
    have hW_deriv_C₁ : ∀ s : ℝ, C₁ * W (s + h) ≤ deriv W s := by
      intro s
      have hint_eq : (∫ t in s..(s + h), deriv W t) = W (s + h) - W s :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t _ ↦ (hW_deriv t).deriv ▸ hW_deriv t) (hW'_cont.intervalIntegrable s (s + h))
      have hint_lb : (∫ t in s..(s + h), (P.d₂ / c) * Real.exp (-ν * h) * W (s + h)) ≤
          ∫ t in s..(s + h), deriv W t := by
        refine intervalIntegral.integral_mono_on (by linarith)
          intervalIntegrable_const (hW'_cont.intervalIntegrable s (s + h))
          (fun t ht ↦ ?_)
        have hw_le : W (s + h) ≤ W (t + h) := hW_mono (by linarith [ht.1])
        have hc_nn : 0 ≤ (P.d₂ / c) * Real.exp (-ν * h) := by
          have hd₂ := P.hd₂; positivity
        exact (mul_le_mul_of_nonneg_left hw_le hc_nn).trans (hW_ge_W t)
      rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] at hint_lb
      have hW_step : (P.d₂ / c) * h * Real.exp (-ν * h) * W (s + h) ≤ W (s + h) := by
        linarith [hW_pos s]
      have hc_nn : 0 ≤ (P.d₂ / c) * Real.exp (-ν * h) := by
        have hd₂ := P.hd₂; positivity
      calc C₁ * W (s + h)
        _ = (P.d₂ / c) * Real.exp (-ν * h) *
              ((P.d₂ / c) * h * Real.exp (-ν * h) * W (s + h)) := by
            dsimp only [C₁]
            rw [show -2 * ν * h = -ν * h + -ν * h by ring, Real.exp_add]
            ring
        _ ≤ (P.d₂ / c) * Real.exp (-ν * h) * W (s + h) :=
            mul_le_mul_of_nonneg_left hW_step hc_nn
        _ ≤ deriv W s := hW_ge_W s
    let K : ℝ := 2 / (C₁ * h)
    have hK_pos : 0 < K := by positivity
    have hW_half : ∀ x : ℝ, W (x + h / 2) ≤ K * W x := by
      intro x
      have hint_eq : (∫ t in (x - h / 2)..x, deriv W t) = W x - W (x - h / 2) :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t _ ↦ (hW_deriv t).deriv ▸ hW_deriv t)
          (hW'_cont.intervalIntegrable (x - h / 2) x)
      have hint_lb : (∫ t in (x - h / 2)..x, C₁ * W (x + h / 2)) ≤
          ∫ t in (x - h / 2)..x, deriv W t := by
        refine intervalIntegral.integral_mono_on (by linarith)
          intervalIntegrable_const (hW'_cont.intervalIntegrable (x - h / 2) x)
          (fun t ht ↦ ?_)
        have hw_le : W (x + h / 2) ≤ W (t + h) := hW_mono (by linarith [ht.1])
        exact (mul_le_mul_of_nonneg_left hw_le hC₁_pos.le).trans (hW_deriv_C₁ t)
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_sub_cancel] at hint_lb
      have hWx : (h / 2) * (C₁ * W (x + h / 2)) ≤ W x := by
        linarith [hW_pos (x - h / 2)]
      calc W (x + h / 2)
        _ = K * ((h / 2) * (C₁ * W (x + h / 2))) := by
            dsimp only [K]; field_simp
        _ ≤ K * W x := mul_le_mul_of_nonneg_left hWx hK_pos.le
    refine ⟨K ^ 2 * Real.exp (-ν * h), by positivity, fun ξ ↦ ?_⟩
    have hw1 : W (ξ + h / 2) ≤ K * W ξ := hW_half ξ
    have hw2 : W (ξ + h) ≤ K * W (ξ + h / 2) := by
      simpa only [add_assoc, add_halves] using hW_half (ξ + h / 2)
    have hw_full : W (ξ + h) ≤ K ^ 2 * W ξ := by
      calc W (ξ + h) ≤ K * W (ξ + h / 2) := hw2
        _ ≤ K * (K * W ξ) := mul_le_mul_of_nonneg_left hw1 hK_pos.le
        _ = K ^ 2 * W ξ := by ring
    dsimp only [W] at hw_full
    have hexp_split : Real.exp (ν * (ξ + h)) = Real.exp (ν * ξ) * Real.exp (ν * h) := by
      rw [mul_add, Real.exp_add]
    rw [hexp_split] at hw_full
    have h1 : Real.exp (ν * h) * I (ξ + h) ≤ K ^ 2 * I ξ :=
      le_of_mul_le_mul_left (by linarith) (Real.exp_pos (ν * ξ))
    rw [div_le_iff₀ (hI_pos ξ)]
    have h2 : I (ξ + h) ≤ K ^ 2 * Real.exp (-ν * h) * I ξ := by
      have hm := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-ν * h)).le
      have hexp_cancel : Real.exp (-ν * h) * (Real.exp (ν * h) * I (ξ + h)) = I (ξ + h) := by
        rw [← mul_assoc, ← Real.exp_add, show -ν * h + ν * h = 0 by ring, Real.exp_zero, one_mul]
      calc I (ξ + h) = Real.exp (-ν * h) * (Real.exp (ν * h) * I (ξ + h)) := hexp_cancel.symm
        _ ≤ Real.exp (-ν * h) * (K ^ 2 * I ξ) := hm
        _ = K ^ 2 * Real.exp (-ν * h) * I ξ := by ring
    linarith

/-- **Lemma `\label{10}` (Part 1, `ll. 802–860`)**: For any wave profile solution `(S, I)` with
`c > 0`, `0 ≤ S`, and `0 < I`, the four directional shift ratios `I(ξ ± sin θ) / I(ξ)` and
`I(ξ ± cos θ) / I(ξ)` are uniformly bounded on `ℝ` for every direction `θ ∈ ℝ`. -/
theorem waveProfile_I_shift_ratio_bdd {P : SIRWaveParams} {θ c : ℝ} {S I : ℝ → ℝ}
    (hsol : IsWaveProfileSolution P θ c S I) (hc : 0 < c)
    (hS_nonneg : ∀ ξ : ℝ, 0 ≤ S ξ) (hI_pos : ∀ ξ : ℝ, 0 < I ξ) :
    ∃ M_shift > 0, ∀ ξ : ℝ,
      I (ξ + Real.sin θ) / I ξ ≤ M_shift ∧
      I (ξ - Real.sin θ) / I ξ ≤ M_shift ∧
      I (ξ + Real.cos θ) / I ξ ≤ M_shift ∧
      I (ξ - Real.cos θ) / I ξ ≤ M_shift := by
  obtain ⟨M₁, hM₁, h1⟩ :=
    waveProfile_I_single_shift_ratio_bdd hsol hc hS_nonneg hI_pos (Or.inl rfl)
  obtain ⟨M₂, hM₂, h2⟩ :=
    waveProfile_I_single_shift_ratio_bdd hsol hc hS_nonneg hI_pos (Or.inr (Or.inl rfl))
  obtain ⟨M₃, hM₃, h3⟩ :=
    waveProfile_I_single_shift_ratio_bdd hsol hc hS_nonneg hI_pos (Or.inr (Or.inr (Or.inl rfl)))
  obtain ⟨M₄, hM₄, h4⟩ :=
    waveProfile_I_single_shift_ratio_bdd hsol hc hS_nonneg hI_pos (Or.inr (Or.inr (Or.inr rfl)))
  let M_shift := max (max M₁ M₂) (max M₃ M₄)
  have hM_pos : 0 < M_shift := lt_max_of_lt_left (lt_max_of_lt_left hM₁)
  refine ⟨M_shift, hM_pos, fun ξ ↦ ⟨?_, ?_, ?_, ?_⟩⟩
  · exact (h1 ξ).trans ((le_max_left _ _).trans (le_max_left _ _))
  · simpa only [sub_eq_add_neg] using
      (h2 ξ).trans ((le_max_right _ _).trans (le_max_left _ _))
  · exact (h3 ξ).trans ((le_max_left _ _).trans (le_max_right _ _))
  · simpa only [sub_eq_add_neg] using
      (h4 ξ).trans ((le_max_right _ _).trans (le_max_right _ _))

/-- **Lemma `\label{10}` (Part 2, `ll. 861–868`)**: For any wave profile solution `(S, I)` with
`c > 0`, `0 ≤ S ≤ S₀`, and `0 < I`, the logarithmic derivative `|I'(ξ) / I(ξ)|` is uniformly
bounded on `ℝ`. -/
theorem waveProfile_deriv_I_div_bdd {P : SIRWaveParams} {θ c : ℝ} {S I : ℝ → ℝ}
    (hsol : IsWaveProfileSolution P θ c S I) (hc : 0 < c)
    (hS_nonneg : ∀ ξ : ℝ, 0 ≤ S ξ) (hS_le : ∀ ξ : ℝ, S ξ ≤ P.s0)
    (hI_pos : ∀ ξ : ℝ, 0 < I ξ) :
    ∃ M_deriv > 0, ∀ ξ : ℝ, |deriv I ξ / I ξ| ≤ M_deriv := by
  obtain ⟨M_shift, hM_shift, hshift⟩ :=
    waveProfile_I_shift_ratio_bdd hsol hc hS_nonneg hI_pos
  let M_deriv : ℝ := ((4 * P.d₂ + P.μ₂) + (4 * P.d₂ * M_shift + P.β * P.s0)) / c
  have hM_pos : 0 < M_deriv := by
    have hd₂ := P.hd₂; have hμ₂ := P.hμ₂; have hβ := P.hβ; have hs₀ := P.s0_pos; positivity
  refine ⟨M_deriv, hM_pos, fun ξ ↦ ?_⟩
  have hIξ := hI_pos ξ
  have heq := hsol.2.2.2 ξ
  rw [waveShiftOp_apply] at heq
  have hdiv_eq : deriv I ξ / I ξ =
      (P.d₂ * (I (ξ + Real.sin θ) / I ξ + I (ξ - Real.sin θ) / I ξ +
        I (ξ + Real.cos θ) / I ξ + I (ξ - Real.cos θ) / I ξ - 4) +
        P.β * S ξ / (1 + P.α * I ξ) - P.μ₂) / c := by
    rw [div_eq_div_iff hIξ.ne' hc.ne']
    have hinc : sirIncidence P (S ξ) (I ξ) = (P.β * S ξ / (1 + P.α * I ξ)) * I ξ := by
      rw [sirIncidence_apply]; ring
    rw [hinc] at heq
    have hmul : deriv I ξ * c =
        (P.d₂ * (I (ξ + Real.sin θ) + I (ξ - Real.sin θ) +
          I (ξ + Real.cos θ) + I (ξ - Real.cos θ) - 4 * I ξ) +
          (P.β * S ξ / (1 + P.α * I ξ)) * I ξ - P.μ₂ * I ξ) := by linarith
    calc deriv I ξ * c
      _ = P.d₂ * (I (ξ + Real.sin θ) + I (ξ - Real.sin θ) +
            I (ξ + Real.cos θ) + I (ξ - Real.cos θ) - 4 * I ξ) +
            (P.β * S ξ / (1 + P.α * I ξ)) * I ξ - P.μ₂ * I ξ := hmul
      _ = (P.d₂ * (I (ξ + Real.sin θ) / I ξ + I (ξ - Real.sin θ) / I ξ +
            I (ξ + Real.cos θ) / I ξ + I (ξ - Real.cos θ) / I ξ - 4) +
            P.β * S ξ / (1 + P.α * I ξ) - P.μ₂) * I ξ := by
          field_simp [hIξ.ne']
  obtain ⟨hs1, hs2, hc1, hc2⟩ := hshift ξ
  have hr1 : 0 ≤ I (ξ + Real.sin θ) / I ξ := div_nonneg (hI_pos _).le hIξ.le
  have hr2 : 0 ≤ I (ξ - Real.sin θ) / I ξ := div_nonneg (hI_pos _).le hIξ.le
  have hr3 : 0 ≤ I (ξ + Real.cos θ) / I ξ := div_nonneg (hI_pos _).le hIξ.le
  have hr4 : 0 ≤ I (ξ - Real.cos θ) / I ξ := div_nonneg (hI_pos _).le hIξ.le
  have hinc_nn : 0 ≤ P.β * S ξ / (1 + P.α * I ξ) :=
    div_nonneg (mul_nonneg P.hβ.le (hS_nonneg ξ)) (P.one_add_α_mul_pos hIξ.le).le
  have hinc_le : P.β * S ξ / (1 + P.α * I ξ) ≤ P.β * P.s0 := by
    have hden_ge : 1 ≤ 1 + P.α * I ξ := by
      have := mul_nonneg P.hα.le hIξ.le; linarith
    exact (div_le_self (mul_nonneg P.hβ.le (hS_nonneg ξ)) hden_ge).trans
      (mul_le_mul_of_nonneg_left (hS_le ξ) P.hβ.le)
  rw [hdiv_eq, abs_div, abs_of_pos hc,
    show M_deriv = ((4 * P.d₂ + P.μ₂) + (4 * P.d₂ * M_shift + P.β * P.s0)) / c by rfl]
  refine div_le_div_of_nonneg_right ?_ hc.le
  rw [abs_le]
  have hd₂ := P.hd₂
  have hμ₂ := P.hμ₂
  have hβ := P.hβ
  have hs₀ := P.s0_pos
  constructor <;> nlinarith

end Papers.arxiv_2602_16172

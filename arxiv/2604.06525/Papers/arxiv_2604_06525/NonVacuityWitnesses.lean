module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yao Ji, Guanghui Lan, "Stochastic
   Auto-conditioned Fast Gradient Methods with Optimal Rates", arXiv:2604.06525,
   https://arxiv.org/abs/2604.06525. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_06525.ErrataCounterexamples

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Joint Intended-Domain Non-Vacuity Witnesses

Instantiates all hypotheses and conclusions of the five headline results of `arXiv:2604.06525`—
Theorem 1 (`theorem_fixedN_expectation`), Corollary 1 (`corollary_fixedN_weak_guarantee`),
Theorem 2 (`theorem_anytime_expectation`), Theorem 3 (`theorem_variance_adaptive_expectation`),
and Theorem 4 (`theorem_highProb_convergence`)—on a genuine non-degenerate 2D stochastic
quadratic optimization problem over `EuclideanSpace ℝ (Fin 2)` with non-zero initial distance,
non-zero initial gradient, genuinely random iterates (`x 1 true ≠ x 1 false`), non-trivial horizon
`N = 2`, non-trivial stopping event `A_N = {true}` (`μ.real A_N = 1 / 2`), and positive
high-probability confidence bound at `Λ = 5`.
-/

public section
noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real
open Set (univ univ_nonempty mem_singleton Subset subset_univ)
open scoped ENNReal RealInnerProductSpace

namespace Papers.arxiv_2604_06525

section NonVacuityWitnesses

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private def e2_0 : E2 := WithLp.toLp 2 ![1, 0]
private def e2_1 : E2 := WithLp.toLp 2 ![0, 1]
private def epsW : ℝ := 1 / 10000

private theorem norm_e2_1 : ‖e2_1‖ = 1 := by
  rw [EuclideanSpace.norm_eq]; simp [e2_1]

private theorem e2_1_ne_zero : e2_1 ≠ 0 := by
  intro h; have := norm_e2_1; rw [h, norm_zero] at this; norm_num at this

private theorem top_eq_bool_ms :
    (⊤ : MeasurableSpace Bool) = (inferInstance : MeasurableSpace Bool) :=
  MeasurableSpace.ext fun _ ↦ iff_of_true trivial MeasurableSet.of_discrete

private def oneCoinFiltration : Filtration ℕ (inferInstance : MeasurableSpace Bool) where
  seq k := if k = 0 then ⊥ else ⊤
  mono' i j hij := by
    by_cases hi : i = 0
    · subst hi; simp
    · have hj : j ≠ 0 := by omega
      simp [hi, hj]
  le' k := by by_cases hk : k = 0 <;> simp [hk, top_eq_bool_ms]

private abbrev fairCoin : Measure Bool :=
  bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩

private theorem isProb_fairCoin : IsProbabilityMeasure fairCoin := inferInstance

private theorem integral_coin_eps (v : E2) :
    ∫ b : Bool, (if b then epsW else -epsW) • v ∂fairCoin = 0 := by
  rw [fairCoin, integral_bernoulliMeasure]
  simp only [epsW, ↓reduceIte, Bool.false_eq_true, smul_smul]
  norm_num

private theorem empLocalSmooth_quad_le_one (u : E2) :
    empLocalSmooth u ((1 / 2 : ℝ) * ‖u‖ ^ 2) ≤ 1 := by
  rw [empLocalSmooth_def]
  by_cases hu : ‖u‖ = 0
  · simp [hu]
  · have h2 : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 hu
    rw [show 2 * ((1 / 2 : ℝ) * ‖u‖ ^ 2) = ‖u‖ ^ 2 by ring, div_self h2]

private theorem stepsizeFixedN_le_three_eta1 {β η₁ : ℝ} {barL : ℕ → ℝ}
    (hβ0 : 0 < β) (hη₁ : 0 < η₁) {k : ℕ} (hk : k ∈ Finset.Icc 1 3) :
    stepsizeFixedN β η₁ barL k ≤ 3 * η₁ := by
  have h1 : k = 1 ∨ k = 2 ∨ k = 3 := by rw [Finset.mem_Icc] at hk; omega
  rcases h1 with rfl | rfl | rfl
  · change η₁ ≤ 3 * η₁; linarith
  · rw [stepsizeFixedN_two]
    exact (guardedMin_le_growth _ _ _).trans ((min_le_left _ _).trans (by nlinarith))
  · rw [stepsizeFixedN_succ_succ_succ]
    have h2 : stepsizeFixedN β η₁ barL 2 ≤ 2 * η₁ := by
      rw [stepsizeFixedN_two]
      exact (guardedMin_le_growth _ _ _).trans ((min_le_left _ _).trans (by nlinarith))
    exact (guardedMin_le_growth _ _ _).trans (by push_cast; linarith)

private theorem stepsizeAnytime_le_two_eta1 {β η₁ : ℝ} {barL : ℕ → ℝ}
    (hβ0 : 0 < β) (hβ : β ≤ 1 / 8) (hη₁ : 0 < η₁) {k : ℕ} (hk : k ∈ Finset.Icc 1 3) :
    stepsizeAnytime β η₁ barL k ≤ 2 * η₁ := by
  have h1 : k = 1 ∨ k = 2 ∨ k = 3 := by rw [Finset.mem_Icc] at hk; omega
  rcases h1 with rfl | rfl | rfl
  · change η₁ ≤ 2 * η₁; linarith
  · rw [stepsizeAnytime_two]
    refine (guardedMin_le_growth _ _ _).trans ?_
    have : 2 * (1 - β) / (3 - β) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    nlinarith
  · rw [stepsizeAnytime_succ_succ_succ]
    have h2 : stepsizeAnytime β η₁ barL 2 ≤ η₁ := by
      rw [stepsizeAnytime_two]
      refine (guardedMin_le_growth _ _ _).trans ?_
      have : 2 * (1 - β) / (3 - β) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      nlinarith
    refine (guardedMin_le_growth _ _ _).trans ?_
    have hpos := stepsizeAnytime_pos (β := β) (barL := barL) (by linarith) hη₁ 2
    have hcoef : (((2 : ℕ) : ℝ) * (((3 : ℕ) : ℝ) + 2 - β) / ((3 : ℕ) : ℝ) ^ 2) ≤ 2 := by
      norm_num; linarith
    have hmul : (((2 : ℕ) : ℝ) * (((3 : ℕ) : ℝ) + 2 - β) / ((3 : ℕ) : ℝ) ^ 2) *
        stepsizeAnytime β η₁ barL 2 ≤ 2 * η₁ := by
      calc _ ≤ 2 * stepsizeAnytime β η₁ barL 2 := mul_le_mul_of_nonneg_right hcoef hpos.le
        _ ≤ 2 * η₁ := by linarith
    simpa [Nat.cast_ofNat] using hmul

private theorem sm_top_bool {α : Type*} [TopologicalSpace α] (f : Bool → α) :
    StronglyMeasurable[(⊤ : MeasurableSpace Bool)] f := by
  rw [top_eq_bool_ms]
  have h : f = Set.piecewise ({true} : Set Bool) (fun _ ↦ f true) (fun _ ↦ f false) := by
    ext b; cases b <;> simp [Set.piecewise]
  rw [h]
  exact StronglyMeasurable.piecewise MeasurableSet.of_discrete stronglyMeasurable_const
    stronglyMeasurable_const

private theorem condExp_top_bool {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    (f : Bool → α) : fairCoin[f | (⊤ : MeasurableSpace Bool)] = f := by
  have hsm : StronglyMeasurable[inferInstance] f := by
    simpa [top_eq_bool_ms] using sm_top_bool f
  have hint : Integrable f fairCoin :=
    Integrable.of_bound hsm.aestronglyMeasurable (max ‖f true‖ ‖f false‖)
      (Eventually.of_forall fun b ↦ by cases b <;> simp)
  rw [top_eq_bool_ms]
  exact condExp_of_stronglyMeasurable le_rfl hsm hint

private theorem oneCoin_step1_top {k : ℕ} (hk : 1 ≤ k) : fStep1 oneCoinFiltration k = ⊤ := by
  change oneCoinFiltration (3 * k - 2) = ⊤
  simp [oneCoinFiltration, show 3 * k - 2 ≠ 0 by omega]

private theorem oneCoin_full_top {k : ℕ} (hk : 1 ≤ k) : fFull oneCoinFiltration k = ⊤ := by
  change oneCoinFiltration (3 * k) = ⊤
  simp [oneCoinFiltration, show 3 * k ≠ 0 by omega]

private def g1W (b : Bool) : E2 := e2_0 + (if b then epsW else -epsW) • e2_1

private def zF1 (η₁ : ℝ) (b : Bool) : E2 :=
  anchoredProxStep Set.univ (fun _ ↦ 0) e2_0 e2_0 (g1W b) η₁ 0
private def xF1 (η₁ : ℝ) (b : Bool) : E2 :=
  ((1 / 2 : ℝ) / (1 + 1 / 2)) • e2_0 + ((1 : ℝ) / (1 + 1 / 2)) • zF1 η₁ b
private def barLF1 (η₁ : ℝ) (b : Bool) : ℝ :=
  empLocalSmooth (xF1 η₁ b - e2_0) ((1 / 2) * ‖xF1 η₁ b - e2_0‖ ^ 2)
private def ηF2 (β η₁ : ℝ) (b : Bool) : ℝ :=
  stepsizeFixedN β η₁ (fun j ↦ if j = 1 then barLF1 η₁ b else 0) 2
private def zF2 (β η₁ : ℝ) (b : Bool) : E2 :=
  anchoredProxStep Set.univ (fun _ ↦ 0) e2_0 e2_0 (xF1 η₁ b) (ηF2 β η₁ b) 0
private def xF2 (β η₁ : ℝ) (b : Bool) : E2 :=
  ((1 : ℝ) / (1 + 1)) • xF1 η₁ b + ((1 : ℝ) / (1 + 1)) • zF2 β η₁ b
private def yF2 (β η₁ : ℝ) (b : Bool) : E2 := (1 - β) • e2_0 + β • zF2 β η₁ b
private def barLF2 (β η₁ : ℝ) (b : Bool) : ℝ :=
  empLocalSmooth (xF2 β η₁ b - xF1 η₁ b) ((1 / 2) * ‖xF2 β η₁ b - xF1 η₁ b‖ ^ 2)
private def ηF3 (β η₁ : ℝ) (b : Bool) : ℝ :=
  stepsizeFixedN β η₁ (fun j ↦ if j = 1 then barLF1 η₁ b else if j = 2 then barLF2 β η₁ b else 0) 3
private def zF3 (β η₁ : ℝ) (b : Bool) : E2 :=
  anchoredProxStep Set.univ (fun _ ↦ 0) (yF2 β η₁ b) e2_0 (xF2 β η₁ b) (ηF3 β η₁ b) 0
private def yF3 (β η₁ : ℝ) (b : Bool) : E2 := (1 - β) • yF2 β η₁ b + β • zF3 β η₁ b

private def xF (β η₁ : ℝ) : ℕ → Bool → E2
  | 0, _ => e2_0
  | 1, b => xF1 η₁ b
  | _, b => xF2 β η₁ b

private def yF (β η₁ : ℝ) : ℕ → Bool → E2
  | 0, _ => e2_0
  | 1, _ => e2_0
  | 2, b => yF2 β η₁ b
  | _, b => yF3 β η₁ b

private def zF (β η₁ : ℝ) : ℕ → Bool → E2
  | 0, _ => e2_0
  | 1, b => zF1 η₁ b
  | 2, b => zF2 β η₁ b
  | _, b => zF3 β η₁ b

private def zA1 (η₁ : ℝ) (b : Bool) : E2 :=
  anchoredProxStep Set.univ (fun _ ↦ 0) e2_0 e2_0 (g1W b) η₁ 1
private def xA1 (β η₁ : ℝ) (b : Bool) : E2 :=
  (((3 - β) / 2) / (1 + (3 - β) / 2)) • e2_0 + (1 / (1 + (3 - β) / 2)) • zA1 η₁ b
private def barLA1 (β η₁ : ℝ) (b : Bool) : ℝ :=
  empLocalSmooth (xA1 β η₁ b - e2_0) ((1 / 2) * ‖xA1 β η₁ b - e2_0‖ ^ 2)
private def ηA2 (β η₁ : ℝ) (b : Bool) : ℝ :=
  stepsizeAnytime β η₁ (fun j ↦ if j = 1 then barLA1 β η₁ b else 0) 2
private def zA2 (β η₁ : ℝ) (b : Bool) : E2 :=
  anchoredProxStep Set.univ (fun _ ↦ 0) e2_0 e2_0 (xA1 β η₁ b) (ηA2 β η₁ b) (2 : ℝ)⁻¹
private def xA2 (β η₁ : ℝ) (b : Bool) : E2 :=
  (((4 - β) / 2) / (1 + (4 - β) / 2)) • xA1 β η₁ b + (1 / (1 + (4 - β) / 2)) • zA2 β η₁ b
private def yA2 (β η₁ : ℝ) (b : Bool) : E2 := (1 - β) • e2_0 + β • zA2 β η₁ b
private def barLA2 (β η₁ : ℝ) (b : Bool) : ℝ :=
  empLocalSmooth (xA2 β η₁ b - xA1 β η₁ b) ((1 / 2) * ‖xA2 β η₁ b - xA1 β η₁ b‖ ^ 2)
private def ηA3 (β η₁ : ℝ) (b : Bool) : ℝ :=
  stepsizeAnytime β η₁
    (fun j ↦ if j = 1 then barLA1 β η₁ b else if j = 2 then barLA2 β η₁ b else 0) 3
private def zA3 (β η₁ : ℝ) (b : Bool) : E2 :=
  anchoredProxStep Set.univ (fun _ ↦ 0) (yA2 β η₁ b) e2_0 (xA2 β η₁ b) (ηA3 β η₁ b) (3 : ℝ)⁻¹
private def yA3 (β η₁ : ℝ) (b : Bool) : E2 := (1 - β) • yA2 β η₁ b + β • zA3 β η₁ b

private def xA (β η₁ : ℝ) : ℕ → Bool → E2
  | 0, _ => e2_0
  | 1, b => xA1 β η₁ b
  | _, b => xA2 β η₁ b

private def yA (β η₁ : ℝ) : ℕ → Bool → E2
  | 0, _ => e2_0
  | 1, _ => e2_0
  | 2, b => yA2 β η₁ b
  | _, b => yA3 β η₁ b

private def zA (β η₁ : ℝ) : ℕ → Bool → E2
  | 0, _ => e2_0
  | 1, b => zA1 η₁ b
  | 2, b => zA2 β η₁ b
  | _, b => zA3 β η₁ b

/-- **Joint intended-domain non-vacuity witness for Theorem 1 (`theorem_fixedN_expectation`) and
Corollary 1 (`corollary_fixedN_weak_guarantee`)**: on `EuclideanSpace ℝ (Fin 2)` with
`f(x) = (1/2) ‖x‖^2`, `h = 0`, `x₀ = (1, 0) ≠ 0 = x*`, `N = 2`, `β = 1/8`, `η₁ = 1/16`, and
fair-coin first-step gradient noise `± 10⁻⁴ e₂`, there exist genuinely random iterates
(`x 1 true ≠ x 1 false`) satisfying every hypothesis and conclusion of both
`theorem_fixedN_expectation` and `corollary_fixedN_weak_guarantee`. -/
theorem witness_fixedN_expectation_and_weak_guarantee :
    ∃ (μ : Measure Bool) (x y : ℕ → Bool → EuclideanSpace ℝ (Fin 2)) (barL η : ℕ → Bool → ℝ),
      IsProbabilityMeasure μ ∧
      x 1 true ≠ x 1 false ∧
      let β : ℝ := 1 / 8; let η₁ : ℝ := 1 / 16; let tildeD : ℝ := 1; let v₀ : ℝ := 1 / 10
      let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun u ↦ (1 / 2) * ‖u‖ ^ 2
      let h : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 0
      let Ψ := compositeObj f h
      let D0Sq := D0SqFixedN η₁ (‖(WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)) + 0‖ ^ 2)
        (‖(0 : EuclideanSpace ℝ (Fin 2)) - WithLp.toLp 2 ![1, 0]‖ ^ 2) tildeD
      let ℒ₀ := max (1 / (32 * (1 - β) * η₁)) 1
      (∫ b, (Ψ (x 2 b) - Ψ 0) ∂μ ≤ 32 * ℒ₀ * D0Sq / (β * (2 : ℝ) ^ 2) * 1) ∧
      (∫ b, ‖y 3 b - 0‖ ^ 2 ∂μ ≤ D0Sq * 1) ∧
      ((Finset.Icc 2 2).inf' (by decide)
        (fun k ↦ ∫ b, ‖reducedGradient Set.univ h (y k b) (x k b) (η (k + 1) b)‖ ^ 2 ∂μ) ≤
          4096 * ℒ₀ ^ 2 * D0Sq / (β ^ 2 * (2 : ℝ) ^ 3) * 1) ∧
      ((∫ b, Real.sqrt (Ψ (x 2 b) - Ψ 0) ∂μ) ^ 2 ≤
        32 * D0Sq / (β * (2 : ℝ) ^ 2) *
          max ((∫ b, hatLFixedN β η₁ (fun j ↦ barL j b) 2 * v₀ ∂μ) / v₀)
            (∫ b, hatLFixedN β η₁ (fun j ↦ barL j b) 2 ∂μ)) := by
  let β : ℝ := 1 / 8; let η₁ : ℝ := 1 / 16; let tildeD : ℝ := 1; let v₀ : ℝ := 1 / 10
  let f : E2 → ℝ := fun u ↦ (1 / 2) * ‖u‖ ^ 2
  let h : E2 → ℝ := fun _ ↦ 0
  let x : ℕ → Bool → E2 := xF β η₁
  let y : ℕ → Bool → E2 := yF β η₁
  let z : ℕ → Bool → E2 := zF β η₁
  let g : ℕ → Bool → E2 := fun k b ↦ if k = 1 then g1W b else x (k - 1) b
  let gBarCurr : ℕ → Bool → E2 := fun k b ↦ x k b
  let gBarPrev : ℕ → Bool → E2 := fun k b ↦ x (k - 1) b
  let tRem : ℕ → Bool → ℝ := fun k b ↦ (1 / 2) * ‖x k b - x (k - 1) b‖ ^ 2
  let barL : ℕ → Bool → ℝ := fun k b ↦ empLocalSmooth (x k b - x (k - 1) b) (tRem k b)
  let η : ℕ → Bool → ℝ := fun k b ↦ stepsizeFixedN β η₁ (fun j ↦ barL j b) k
  let Ltilde : ℕ → Bool → ℝ := fun _ _ ↦ 1
  let Lpop : ℕ → Bool → ℝ := fun _ _ ↦ 1
  let v : ℕ → Bool → ℝ := fun _ _ ↦ v₀
  let a : ℕ → Bool → ℝ := fun k b ↦ aSeq ctildeFixedN β (fun i ↦ v i b) k
  let σ : ℕ → Bool → ℝ := fun _ _ ↦ epsW
  let δ : ℕ → Bool → ℝ := fun _ _ ↦ epsW
  let m : ℕ → Bool → ℕ := fun _ _ ↦ 1
  let n : ℕ → Bool → ℕ := fun _ _ ↦ 1000000
  have hx1_ne : x 1 true ≠ x 1 false := by
    have hz_t : z 1 true = e2_0 - η₁ • (e2_0 + epsW • e2_1) := by
      change anchoredProxStep Set.univ (fun _ ↦ 0) e2_0 e2_0 (g1W true) η₁ 0 = _
      rw [anchoredProxStep_univ_zero _ _ _ (by norm_num) le_rfl]
      simp [g1W]
    have hz_f : z 1 false = e2_0 - η₁ • (e2_0 + (-epsW) • e2_1) := by
      change anchoredProxStep Set.univ (fun _ ↦ 0) e2_0 e2_0 (g1W false) η₁ 0 = _
      rw [anchoredProxStep_univ_zero _ _ _ (by norm_num) le_rfl]
      simp [g1W]
    intro heq
    have hx_diff : x 1 true - x 1 false = (2 / 3 : ℝ) • (z 1 true - z 1 false) := by
      change xF1 η₁ true - xF1 η₁ false = (2 / 3 : ℝ) • (zF1 η₁ true - zF1 η₁ false)
      unfold xF1
      have h13 : ((1 / 2 : ℝ) / (1 + 1 / 2)) = 1 / 3 := by norm_num
      have h23 : ((1 : ℝ) / (1 + 1 / 2)) = 2 / 3 := by norm_num
      rw [h13, h23, smul_sub]
      abel
    rw [heq, sub_self, hz_t, hz_f] at hx_diff
    have hsm : (-(2 / 3 * η₁ * (2 * epsW) : ℝ)) • e2_1 = 0 := by
      rw [hx_diff]; simp only [smul_add, smul_sub, smul_smul]; module
    rcases smul_eq_zero.mp hsm with hsc | hv
    · dsimp only [η₁, epsW] at hsc; norm_num at hsc
    · exact e2_1_ne_zero hv
  have hz_rec : ∀ k ∈ Finset.Icc 1 (2 + 1), ∀ b,
      z k b = anchoredProxStep Set.univ h (y (k - 1) b) e2_0 (g k b) (η k b) 0 := by
    intro k hk b
    have hk' : k = 1 ∨ k = 2 ∨ k = 3 := by rw [Finset.mem_Icc] at hk; omega
    rcases hk' with rfl | rfl | rfl
    · rfl
    · have hη2 : η 2 b = ηF2 β η₁ b := by
        simp only [η, ηF2, stepsizeFixedN_two, barL, tRem, x, xF, barLF1, ↓reduceIte]
      simp only [z, y, g, zF, zF2, yF, x, xF, hη2, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]; rfl
    · have hη3 : η 3 b = ηF3 β η₁ b := by
        have h1 : barL 1 b = barLF1 η₁ b := rfl
        have h2 : barL 2 b = barLF2 β η₁ b := rfl
        dsimp only [η, ηF3]
        rw [stepsizeFixedN_succ_succ_succ, stepsizeFixedN_succ_succ_succ,
          stepsizeFixedN_two, stepsizeFixedN_two]
        simp only [h1, h2, ↓reduceIte, show (2 : ℕ) ≠ 1 by decide]
      simp only [z, y, g, zF, zF3, yF, x, xF, hη3, show (3 : ℕ) ≠ 1 by decide, ↓reduceIte]; rfl
  have hx_rec : ∀ k ∈ Finset.Icc 1 2, ∀ b, x k b =
      (((k : ℝ) / 2) / (1 + (k : ℝ) / 2)) • x (k - 1) b + (1 / (1 + (k : ℝ) / 2)) • z k b := by
    intro k hk b
    have hk' : k = 1 ∨ k = 2 := by rw [Finset.mem_Icc] at hk; omega
    rcases hk' with rfl | rfl
    · dsimp only [x, z, xF, zF, xF1]; norm_num
    · dsimp only [x, z, xF, zF, xF2]; norm_num
  have hy_rec : ∀ k ∈ Finset.Icc 2 (2 + 1), ∀ b,
      y k b = (1 - β) • y (k - 1) b + β • z k b := by
    intro k hk b
    have hk' : k = 2 ∨ k = 3 := by rw [Finset.mem_Icc] at hk; omega
    rcases hk' with rfl | rfl <;> rfl
  have hη_ub : ∀ k ∈ Finset.Icc 1 3, ∀ b, η k b ≤ 3 * η₁ := fun k hk b ↦
    stepsizeFixedN_le_three_eta1 (by norm_num) (by norm_num) hk
  have hη_nn : ∀ k ∈ Finset.Icc 1 3, ∀ b, 0 ≤ η k b := fun k _ b ↦
    (stepsizeFixedN_pos (barL := fun j ↦ barL j b) (by norm_num) (by norm_num) (by norm_num) k).le
  have hg_ce : ∀ k ∈ Finset.Icc 1 3, fairCoin[g k | fFull oneCoinFiltration (k - 1)] =ᵐ[fairCoin]
      fun b ↦ x (k - 1) b := fun k hk ↦ by
    have hk' : k = 1 ∨ k = 2 ∨ k = 3 := by rw [Finset.mem_Icc] at hk; omega
    rcases hk' with rfl | rfl | rfl
    · have h0 : fFull oneCoinFiltration 0 = ⊥ := rfl
      have hg1 : g 1 = fun b ↦ e2_0 + (if b then epsW else -epsW) • e2_1 := rfl
      rw [h0, condExp_bot, hg1, integral_add (integrable_const _) Integrable.of_finite,
        integral_const, probReal_univ, one_smul, integral_coin_eps, add_zero]
      rfl
    · rw [oneCoin_full_top le_rfl, condExp_top_bool]
      exact EventuallyEq.of_eq (funext fun b ↦ by simp [g])
    · rw [oneCoin_full_top (by omega), condExp_top_bool]
      exact EventuallyEq.of_eq (funext fun b ↦ by simp [g])
  have hg_var : ∀ k ∈ Finset.Icc 1 3,
      fairCoin[fun b ↦ ‖g k b - x (k - 1) b‖ ^ 2 | fFull oneCoinFiltration (k - 1)] ≤ᵐ[fairCoin]
        fun b ↦ σ (k - 1) b ^ 2 / (m k b : ℝ) := fun k hk ↦ by
    have hk' : k = 1 ∨ k = 2 ∨ k = 3 := by rw [Finset.mem_Icc] at hk; omega
    rcases hk' with rfl | rfl | rfl
    · have hconst : (fun b : Bool ↦ ‖g 1 b - x 0 b‖ ^ 2) = fun _ ↦ epsW ^ 2 := by
        ext b; cases b <;> simp [g, g1W, x, xF, norm_smul, norm_e2_1, epsW]
      rw [hconst, condExp_const (fFull_le oneCoinFiltration 0)]
      exact Eventually.of_forall fun _ ↦ by simp [σ, m]
    · rw [oneCoin_full_top le_rfl, condExp_top_bool]
      exact Eventually.of_forall fun _ ↦ by
        simp only [g, σ, m, OfNat.ofNat_ne_one, ↓reduceIte, sub_self, norm_zero,
          zero_pow (by norm_num : 2 ≠ 0), epsW]; positivity
    · rw [oneCoin_full_top (by omega), condExp_top_bool]
      exact Eventually.of_forall fun _ ↦ by
        simp only [g, σ, m, OfNat.ofNat_ne_one, ↓reduceIte, sub_self, norm_zero,
          zero_pow (by norm_num : 2 ≠ 0), epsW]; positivity
  have hv_max_eq : ∀ k b, vMax (fun i ↦ v i b) k = v₀ := fun k b ↦
    le_antisymm (vMax_le fun _ _ ↦ le_rfl) (le_vMax (v := fun i ↦ v i b) (Nat.zero_le k))
  have hthm := theorem_fixedN_expectation (μ := fairCoin) (ℱ := oneCoinFiltration) (X := Set.univ)
    (f := f) (h := h) (gradF := id) (x := x) (y := y) (z := z) (g := g) (gBarCurr := gBarCurr)
    (gBarPrev := gBarPrev) (tRem := tRem) (Ltilde := Ltilde) (Lpop := Lpop) (barL := barL)
    (η := η) (v := v) (a := a) (σ := σ) (δ := δ) (m := m) (n := n) (x₀ := e2_0) (xStar := 0)
    (s₀ := 0) (β := β) (η₁ := η₁) (tildeD := tildeD) (v₀ := v₀) (N := 2) (ℒ := 1) (vMaxBound := v₀)
    univ_nonempty isClosed_univ convex_univ convexOn_half_norm_sq (convexOn_const 0 convex_univ)
    continuousOn_const.lowerSemicontinuousOn (fun u _ ↦ hasGradientAt_half_norm_sq u)
    isMinimizerOn_half_norm_sq (zero_mem_subdiff_hExt_univ_zero e2_0) (by omega) (by norm_num)
    le_rfl (by norm_num) (by norm_num) (by norm_num) trivial (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ ↦ rfl) hz_rec hx_rec hy_rec (fun _ _ _ ↦ by positivity)
    (fun j _ b h0 ↦ sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by
      dsimp only [tRem] at h0; dsimp only [gBarCurr, gBarPrev]; rw [sub_zero]; linarith))))
    (fun _ _ _ ↦ by dsimp only [Ltilde, tRem]; ring)
    (fun _ _ b ↦ by simp only [Lpop, f, id_eq]; rw [taylor_rem_half_norm_sq]; ring)
    (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ _ ↦ by norm_num) (fun _ _ _ ↦ rfl)
    (fun _ _ _ ↦ le_rfl) (fun _ _ _ ↦ by norm_num)
    (fun k hk b ↦ by
      have hsq : η k b ^ 2 ≤ (3 * η₁) ^ 2 := by nlinarith [hη_nn k hk b, hη_ub k hk b]
      rw [cFixedN_def]; dsimp only [σ, β, tildeD, m, η, η₁, epsW] at hsq ⊢
      norm_num at hsq ⊢; linarith)
    (fun j hj b ↦ by
      have hk := Icc_subset_Icc_right (by omega : 2 ≤ 3) hj
      have hsq : η j b ^ 2 ≤ (3 * η₁) ^ 2 := by nlinarith [hη_nn j hk b, hη_ub j hk b]
      rw [cFixedN_def]; dsimp only [σ, δ, β, tildeD, n, η, η₁, epsW] at hsq ⊢
      norm_num at hsq ⊢; linarith)
    (fun j hj b ↦ by
      have hk := Icc_subset_Icc_right (by omega : 2 ≤ 3) hj
      have hsq : η j b ^ 2 ≤ (3 * η₁) ^ 2 := by nlinarith [hη_nn j hk b, hη_ub j hk b]
      rw [hv_max_eq _ b, ctildeFixedN_def]
      dsimp only [β, v₀, n, η, η₁] at hsq ⊢
      norm_num at hsq ⊢; linarith)
    (fun j hj ↦ by rw [oneCoin_full_top (Finset.mem_Icc.mp hj).1]; exact sm_top_bool _)
    (fun _ _ ↦ stronglyMeasurable_const)
    (fun j hj ↦ by rw [oneCoin_step1_top (Finset.mem_Icc.mp hj).1]; exact sm_top_bool _)
    (fun _ _ ↦ stronglyMeasurable_const)
    (fun _ _ ↦ stronglyMeasurable_const)
    (fun _ _ ↦ measurable_const)
    (fun _ _ ↦ measurable_const)
    hg_ce hg_var
    (fun j hj ↦ by
      rw [oneCoin_step1_top (Finset.mem_Icc.mp hj).1, condExp_top_bool]
      exact Eventually.of_forall fun _ ↦ by
        simp only [gBarCurr, id_eq, sub_self, norm_zero, zero_pow (by norm_num : 2 ≠ 0),
          δ, n, epsW]; positivity)
    (fun j hj ↦ by
      rw [oneCoin_step1_top (Finset.mem_Icc.mp hj).1, condExp_top_bool]
      exact Eventually.of_forall fun _ ↦ by
        simp only [gBarPrev, id_eq, sub_self, norm_zero, zero_pow (by norm_num : 2 ≠ 0),
          σ, n, epsW]; positivity)
    (fun j hj ↦ by
      rw [oneCoin_step1_top (Finset.mem_Icc.mp hj).1, condExp_top_bool]
      exact Eventually.of_forall fun _ ↦ by
        simp only [Ltilde, Lpop, sub_self, zero_pow (by norm_num : 2 ≠ 0), v, n, v₀]; positivity)
    (fun _ _ ↦ Integrable.of_finite) (fun _ _ ↦ Integrable.of_finite)
    (fun _ _ ↦ Integrable.of_finite) (fun _ _ ↦ Integrable.of_finite)
    (fun _ _ ↦ Integrable.of_finite)
    (fun _ _ _ ↦ empLocalSmooth_quad_le_one _) (fun _ _ _ ↦ le_rfl)
  have hcor := corollary_fixedN_weak_guarantee (μ := fairCoin) (ℱ := oneCoinFiltration)
    (X := Set.univ) (f := f) (h := h) (gradF := id) (x := x) (y := y) (z := z) (g := g)
    (gBarCurr := gBarCurr) (gBarPrev := gBarPrev) (tRem := tRem) (Ltilde := Ltilde) (Lpop := Lpop)
    (barL := barL) (η := η) (v := v) (a := a) (σ := σ) (δ := δ) (m := m) (n := n) (x₀ := e2_0)
    (xStar := 0) (s₀ := 0) (β := β) (η₁ := η₁) (tildeD := tildeD) (v₀ := v₀) (N := 2)
    univ_nonempty isClosed_univ convex_univ convexOn_half_norm_sq (convexOn_const 0 convex_univ)
    continuousOn_const.lowerSemicontinuousOn (fun u _ ↦ hasGradientAt_half_norm_sq u)
    isMinimizerOn_half_norm_sq (zero_mem_subdiff_hExt_univ_zero e2_0) (by omega) (by norm_num)
    le_rfl (by norm_num) (by norm_num) (by norm_num) trivial (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ ↦ rfl) hz_rec hx_rec hy_rec (fun _ _ _ ↦ by positivity)
    (fun j _ b h0 ↦ sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by
      dsimp only [tRem] at h0; dsimp only [gBarCurr, gBarPrev]; rw [sub_zero]; linarith))))
    (fun _ _ _ ↦ by dsimp only [Ltilde, tRem]; ring)
    (fun _ _ b ↦ by simp only [Lpop, f, id_eq]; rw [taylor_rem_half_norm_sq]; ring)
    (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ _ ↦ by norm_num) (fun _ _ _ ↦ rfl)
    (fun _ _ _ ↦ le_rfl) (fun _ _ _ ↦ by norm_num)
    (fun k hk b ↦ by
      have hsq : η k b ^ 2 ≤ (3 * η₁) ^ 2 := by nlinarith [hη_nn k hk b, hη_ub k hk b]
      rw [cFixedN_def]; dsimp only [σ, β, tildeD, m, η, η₁, epsW] at hsq ⊢
      norm_num at hsq ⊢; linarith)
    (fun j hj b ↦ by
      have hk := Icc_subset_Icc_right (by omega : 2 ≤ 3) hj
      have hsq : η j b ^ 2 ≤ (3 * η₁) ^ 2 := by nlinarith [hη_nn j hk b, hη_ub j hk b]
      rw [cFixedN_def]; dsimp only [σ, δ, β, tildeD, n, η, η₁, epsW] at hsq ⊢
      norm_num at hsq ⊢; linarith)
    (fun j hj b ↦ by
      have hk := Icc_subset_Icc_right (by omega : 2 ≤ 3) hj
      have hsq : η j b ^ 2 ≤ (3 * η₁) ^ 2 := by nlinarith [hη_nn j hk b, hη_ub j hk b]
      rw [hv_max_eq _ b, ctildeFixedN_def]
      dsimp only [β, v₀, n, η, η₁] at hsq ⊢
      norm_num at hsq ⊢; linarith)
    (fun j hj ↦ by rw [oneCoin_full_top (Finset.mem_Icc.mp hj).1]; exact sm_top_bool _)
    (fun _ _ ↦ stronglyMeasurable_const)
    (fun j hj ↦ by rw [oneCoin_step1_top (Finset.mem_Icc.mp hj).1]; exact sm_top_bool _)
    (fun _ _ ↦ stronglyMeasurable_const)
    (fun _ _ ↦ stronglyMeasurable_const)
    (fun _ _ ↦ measurable_const)
    (fun _ _ ↦ measurable_const)
    hg_ce hg_var
    (fun j hj ↦ by
      rw [oneCoin_step1_top (Finset.mem_Icc.mp hj).1, condExp_top_bool]
      exact Eventually.of_forall fun _ ↦ by
        simp only [gBarCurr, id_eq, sub_self, norm_zero, zero_pow (by norm_num : 2 ≠ 0),
          δ, n, epsW]; positivity)
    (fun j hj ↦ by
      rw [oneCoin_step1_top (Finset.mem_Icc.mp hj).1, condExp_top_bool]
      exact Eventually.of_forall fun _ ↦ by
        simp only [gBarPrev, id_eq, sub_self, norm_zero, zero_pow (by norm_num : 2 ≠ 0),
          σ, n, epsW]; positivity)
    (fun j hj ↦ by
      rw [oneCoin_step1_top (Finset.mem_Icc.mp hj).1, condExp_top_bool]
      exact Eventually.of_forall fun _ ↦ by
        simp only [Ltilde, Lpop, sub_self, zero_pow (by norm_num : 2 ≠ 0), v, n, v₀]; positivity)
    (fun _ _ ↦ Integrable.of_finite) (fun _ _ ↦ Integrable.of_finite)
    (fun _ _ ↦ Integrable.of_finite) (fun _ _ ↦ Integrable.of_finite)
    (fun _ _ ↦ Integrable.of_finite) Integrable.of_finite
  dsimp only at hthm hcor
  have hvR : max (v₀ / v₀) (1 : ℝ) = 1 := by simp [v₀]
  rw [hvR] at hthm
  simp_rw [hv_max_eq] at hcor
  exact ⟨fairCoin, x, y, barL, η, isProb_fairCoin, hx1_ne, hthm.1, hthm.2.1, hthm.2.2 le_rfl,
    hcor.1⟩

/-- **Joint intended-domain non-vacuity witness for Theorems 2, 3, and 4**
(`theorem_anytime_expectation`, `theorem_variance_adaptive_expectation`, and
`theorem_highProb_convergence`): on `EuclideanSpace ℝ (Fin 2)` with `f(x) = (1/2) ‖x‖^2`, `h = 0`,
`x₀ = (1, 0) ≠ 0 = x*`, `N = 2`, `β = 1/8`, `η₁ = 1/16`, fair-coin first-step gradient noise
`± 10⁻⁴ e₂`, nontrivial stopping event `A_N = {true}` (`μ.real A_N = 1 / 2`), and confidence
level `Λ = 5`, there exist genuinely random anytime iterates (`x 1 true ≠ x 1 false`) satisfying
every hypothesis and conclusion of Theorems 2, 3, and 4 simultaneously. -/
theorem witness_anytime_variance_adaptive_and_highProb :
    ∃ (μ : Measure Bool) (x : ℕ → Bool → EuclideanSpace ℝ (Fin 2)) (S : Set Bool),
      IsProbabilityMeasure μ ∧
      x 1 true ≠ x 1 false ∧
      let β : ℝ := 1 / 8; let η₁ : ℝ := 1 / 16; let tildeD : ℝ := 1; let Λ : ℝ := 5
      let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun u ↦ (1 / 2) * ‖u‖ ^ 2
      let h : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 0
      let Ψ := compositeObj f h
      let D0Sq : ℝ := D0SqAnytime η₁
        (‖(WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)) + 0‖ ^ 2)
        (‖(0 : EuclideanSpace ℝ (Fin 2)) - WithLp.toLp 2 ![1, 0]‖ ^ 2) tildeD
      let ℒ₀Star : ℝ := max ((3 - β) / (32 * (1 - β) * η₁)) 1
      (∫ b, (Ψ (x 2 b) - Ψ 0) ∂μ ≤
        96 * (((2 : ℝ) + 2) / 2) ^ β * ℒ₀Star * D0Sq / (β * (2 : ℝ) ^ 2) * 1) ∧
      ((μ.real {true})⁻¹ * ∫ b in ({true} : Set Bool), (Ψ (x 2 b) - Ψ 0) ∂μ ≤
        (μ.real {true})⁻¹ *
          (96 * (((2 : ℝ) + 2) / 2) ^ β * ℒ₀Star * D0Sq / (β * (2 : ℝ) ^ 2) * 1)) ∧
      (0 < 1 - ((2 : ℝ) + 1) * Real.exp (-Λ ^ 2 / 3) - 4 * ((2 : ℝ) + 1) * Real.exp (-Λ) ∧
        1 - ((2 : ℝ) + 1) * Real.exp (-Λ ^ 2 / 3) - 4 * ((2 : ℝ) + 1) * Real.exp (-Λ) ≤
          μ.real S) := by
  let β : ℝ := 1 / 8; let η₁ : ℝ := 1 / 16; let tildeD : ℝ := 1; let v₀ : ℝ := 1 / 10
  let Λ : ℝ := 5
  let f : E2 → ℝ := fun u ↦ (1 / 2) * ‖u‖ ^ 2
  let h : E2 → ℝ := fun _ ↦ 0
  let x : ℕ → Bool → E2 := xA β η₁
  let y : ℕ → Bool → E2 := yA β η₁
  let z : ℕ → Bool → E2 := zA β η₁
  let g : ℕ → Bool → E2 := fun k b ↦ if k = 1 then g1W b else x (k - 1) b
  let gBarCurr : ℕ → Bool → E2 := fun k b ↦ x k b
  let gBarPrev : ℕ → Bool → E2 := fun k b ↦ x (k - 1) b
  let tRem : ℕ → Bool → ℝ := fun k b ↦ (1 / 2) * ‖x k b - x (k - 1) b‖ ^ 2
  let barL : ℕ → Bool → ℝ := fun k b ↦ empLocalSmooth (x k b - x (k - 1) b) (tRem k b)
  let η : ℕ → Bool → ℝ := fun k b ↦ stepsizeAnytime β η₁ (fun j ↦ barL j b) k
  let Ltilde : ℕ → Bool → ℝ := fun _ _ ↦ 1
  let Lpop : ℕ → Bool → ℝ := fun _ _ ↦ 1
  let v : ℕ → Bool → ℝ := fun _ _ ↦ v₀
  let σ : ℕ → Bool → ℝ := fun _ _ ↦ epsW
  let δ : ℕ → Bool → ℝ := fun _ _ ↦ epsW
  let m : ℕ → Bool → ℕ := fun _ _ ↦ 1
  let n : ℕ → Bool → ℕ := fun _ _ ↦ 1000000000
  let Z1 : ℕ → Bool → ℝ := fun k _ ↦ if k = 1 then 1 else 0
  let Z0 : ℕ → Bool → ℝ := fun _ _ ↦ 0
  let aHP : ℕ → Bool → ℝ := fun k _ ↦ aSeq (ctildeLambda Λ) β (fun _ ↦ v₀) k
  let S : Set Bool := hpGoodEvent id x z g η aHP Z1 Z0 Z0 Z0 0
    (D0SqAnytime η₁ (‖e2_0 + 0‖ ^ 2) (‖e2_0 - 0‖ ^ 2) tildeD) tildeD
    (ctildeLambda Λ / β * v₀) β Λ 2
  have hx1_ne : x 1 true ≠ x 1 false := by
    have hz_t : z 1 true = (1 / 2 : ℝ) • (e2_0 + e2_0 - η₁ • (e2_0 + epsW • e2_1)) := by
      change anchoredProxStep Set.univ (fun _ ↦ 0) e2_0 e2_0 (g1W true) η₁ 1 = _
      rw [anchoredProxStep_univ_zero _ _ _ (by norm_num) zero_le_one]
      simp only [g1W, one_smul, ↓reduceIte]; norm_num
    have hz_f : z 1 false = (1 / 2 : ℝ) • (e2_0 + e2_0 - η₁ • (e2_0 + (-epsW) • e2_1)) := by
      change anchoredProxStep Set.univ (fun _ ↦ 0) e2_0 e2_0 (g1W false) η₁ 1 = _
      rw [anchoredProxStep_univ_zero _ _ _ (by norm_num) zero_le_one]
      simp only [g1W, one_smul, Bool.false_eq_true, ↓reduceIte]; norm_num
    intro heq
    have hx_diff : x 1 true - x 1 false =
        (1 / (1 + (3 - β) / 2)) • (z 1 true - z 1 false) := by
      change xA1 β η₁ true - xA1 β η₁ false = (1 / (1 + (3 - β) / 2)) • (zA1 η₁ true - zA1 η₁ false)
      unfold xA1; rw [smul_sub]; abel
    rw [heq, sub_self, hz_t, hz_f] at hx_diff
    have hsm : (-(1 / (1 + (3 - β) / 2) * (1 / 2) * η₁ * (2 * epsW) : ℝ)) • e2_1 = 0 := by
      rw [hx_diff]; simp only [smul_add, smul_sub, smul_smul]; module
    rcases smul_eq_zero.mp hsm with hsc | hv
    · dsimp only [β, η₁, epsW] at hsc; norm_num at hsc
    · exact e2_1_ne_zero hv
  have hz_rec : ∀ k ∈ Finset.Icc 1 (2 + 1), ∀ b,
      z k b = anchoredProxStep Set.univ h (y (k - 1) b) e2_0 (g k b) (η k b) (k : ℝ)⁻¹ := by
    intro k hk b
    have hk' : k = 1 ∨ k = 2 ∨ k = 3 := by rw [Finset.mem_Icc] at hk; omega
    rcases hk' with rfl | rfl | rfl
    · change zA1 η₁ b = anchoredProxStep Set.univ (fun _ ↦ 0) e2_0 e2_0 (g1W b) η₁ ((1 : ℕ) : ℝ)⁻¹
      rw [Nat.cast_one, inv_one]; rfl
    · have hη2 : η 2 b = ηA2 β η₁ b := by
        simp only [η, ηA2, stepsizeAnytime_two, barL, tRem, x, xA, barLA1, ↓reduceIte]
      simp only [z, y, g, zA, zA2, yA, x, xA, hη2, Nat.cast_ofNat, show (2 : ℕ) ≠ 1 by decide,
        ↓reduceIte]
      rfl
    · have hη3 : η 3 b = ηA3 β η₁ b := by
        have h1 : barL 1 b = barLA1 β η₁ b := rfl
        have h2 : barL 2 b = barLA2 β η₁ b := rfl
        dsimp only [η, ηA3]
        rw [stepsizeAnytime_succ_succ_succ, stepsizeAnytime_succ_succ_succ,
          stepsizeAnytime_two, stepsizeAnytime_two]
        simp only [h1, h2, ↓reduceIte, show (2 : ℕ) ≠ 1 by decide]
      simp only [z, y, g, zA, zA3, yA, x, xA, hη3, Nat.cast_ofNat, show (3 : ℕ) ≠ 1 by decide,
        ↓reduceIte]
      rfl
  have hx_rec : ∀ k ∈ Finset.Icc 1 2, ∀ b, x k b =
      ((((k : ℝ) + 2 - β) / 2) / (1 + ((k : ℝ) + 2 - β) / 2)) • x (k - 1) b +
        (1 / (1 + ((k : ℝ) + 2 - β) / 2)) • z k b := by
    intro k hk b
    have hk' : k = 1 ∨ k = 2 := by rw [Finset.mem_Icc] at hk; omega
    rcases hk' with rfl | rfl
    · simp only [x, z, xA, xA1, zA, Nat.cast_one, show (1 : ℝ) + 2 - β = 3 - β by ring]
    · simp only [x, z, xA, xA2, zA, Nat.cast_ofNat, show (2 : ℝ) + 2 - β = 4 - β by ring]
  have hy_rec : ∀ k ∈ Finset.Icc 2 (2 + 1), ∀ b, y k b = (1 - β) • y (k - 1) b + β • z k b := by
    intro k hk b
    have hk' : k = 2 ∨ k = 3 := by rw [Finset.mem_Icc] at hk; omega
    rcases hk' with rfl | rfl <;> rfl
  have hη_ub : ∀ k ∈ Finset.Icc 1 3, ∀ b, η k b ≤ 2 * η₁ := fun k hk b ↦
    stepsizeAnytime_le_two_eta1 (by norm_num) le_rfl (by norm_num) hk
  have hη_nn : ∀ k ∈ Finset.Icc 1 3, ∀ b, 0 ≤ η k b := fun k _ b ↦
    (stepsizeAnytime_pos (β := β) (barL := fun j ↦ barL j b) (by norm_num) (by norm_num) k).le
  have hg_unb : ∀ k ∈ Finset.Icc 1 3,
      fairCoin[fun b ↦ g k b - x (k - 1) b | fFull oneCoinFiltration (k - 1)] =ᵐ[fairCoin] 0 := by
    intro k hk
    have hk' : k = 1 ∨ k = 2 ∨ k = 3 := by rw [Finset.mem_Icc] at hk; omega
    rcases hk' with rfl | rfl | rfl
    · have h0 : fFull oneCoinFiltration 0 = ⊥ := rfl
      have hdiff : (fun b : Bool ↦ g 1 b - x 0 b) = fun b ↦ (if b then epsW else -epsW) • e2_1 := by
        ext b; simp [g, g1W, x, xA]
      rw [h0, condExp_bot, hdiff, integral_coin_eps]; rfl
    · rw [oneCoin_full_top le_rfl, condExp_top_bool]
      exact EventuallyEq.of_eq (funext fun b ↦ by simp [g])
    · rw [oneCoin_full_top (by omega), condExp_top_bool]
      exact EventuallyEq.of_eq (funext fun b ↦ by simp [g])
  have hg_var : ∀ k ∈ Finset.Icc 1 3,
      fairCoin[fun b ↦ ‖g k b - x (k - 1) b‖ ^ 2 | fFull oneCoinFiltration (k - 1)] ≤ᵐ[fairCoin]
        fun b ↦ σ (k - 1) b ^ 2 / (m k b : ℝ) := fun k hk ↦ by
    have hk' : k = 1 ∨ k = 2 ∨ k = 3 := by rw [Finset.mem_Icc] at hk; omega
    rcases hk' with rfl | rfl | rfl
    · have hconst : (fun b : Bool ↦ ‖g 1 b - x 0 b‖ ^ 2) = fun _ ↦ epsW ^ 2 := by
        ext b; cases b <;> simp [g, g1W, x, xA, norm_smul, norm_e2_1, epsW]
      rw [hconst, condExp_const (fFull_le oneCoinFiltration 0)]
      exact Eventually.of_forall fun _ ↦ by simp [σ, m]
    · rw [oneCoin_full_top le_rfl, condExp_top_bool]
      exact Eventually.of_forall fun _ ↦ by
        simp only [g, σ, m, OfNat.ofNat_ne_one, ↓reduceIte, sub_self, norm_zero,
          zero_pow (by norm_num : 2 ≠ 0), epsW]; positivity
    · rw [oneCoin_full_top (by omega), condExp_top_bool]
      exact Eventually.of_forall fun _ ↦ by
        simp only [g, σ, m, OfNat.ofNat_ne_one, ↓reduceIte, sub_self, norm_zero,
          zero_pow (by norm_num : 2 ≠ 0), epsW]; positivity
  have hv_max_eq : ∀ k b, vMax (fun i ↦ v i b) k = v₀ := fun k b ↦
    le_antisymm (vMax_le fun _ _ ↦ le_rfl) (le_vMax (v := fun i ↦ v i b) (Nat.zero_le k))
  have hthm2 := theorem_anytime_expectation (μ := fairCoin) (ℱ := oneCoinFiltration) (X := Set.univ)
    (f := f) (h := h) (gradF := id) (x₀ := e2_0) (xStar := 0) (s₀ := 0) (x := x) (y := y) (z := z)
    (g := g) (gBarCurr := gBarCurr) (gBarPrev := gBarPrev) (tRem := tRem) (Ltilde := Ltilde)
    (Lpop := Lpop) (barL := barL) (v := v) (σ := σ) (δ := δ) (m := m) (n := n) (β := β) (η₁ := η₁)
    (v₀ := v₀) (tildeD := tildeD) (N := 2) (ℒ := 1) (vMaxBound := v₀)
    univ_nonempty convex_univ isClosed_univ convexOn_half_norm_sq (convexOn_const 0 convex_univ)
    continuousOn_const.lowerSemicontinuousOn (fun u _ ↦ hasGradientAt_half_norm_sq u) trivial
    isMinimizerOn_half_norm_sq (zero_mem_subdiff_hExt_univ_zero e2_0) (by omega) (by norm_num)
    le_rfl (by norm_num) (by norm_num) (by norm_num) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
    hz_rec hx_rec hy_rec (fun _ _ _ ↦ by positivity)
    (fun j _ b h0 ↦ sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by
      dsimp only [tRem] at h0; dsimp only [gBarCurr, gBarPrev]; rw [sub_zero]; linarith))))
    (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ by dsimp only [Ltilde, tRem]; ring)
    (fun _ _ b ↦ by simp only [Lpop, f, id_eq]; rw [taylor_rem_half_norm_sq]; ring)
    (fun _ ↦ rfl) (fun _ _ _ ↦ by norm_num)
    (fun j hj ↦ by rw [oneCoin_step1_top (Finset.mem_Icc.mp hj).1]; exact sm_top_bool _)
    (fun _ _ ↦ stronglyMeasurable_const) (fun _ _ ↦ stronglyMeasurable_const)
    (fun _ _ ↦ stronglyMeasurable_const)
    (fun j hj ↦ by rw [oneCoin_full_top (Finset.mem_Icc.mp hj).1]; exact sm_top_bool _)
    (fun _ _ ↦ measurable_const) (fun _ _ ↦ measurable_const)
    (fun _ _ _ ↦ le_rfl) (fun _ _ _ ↦ by norm_num)
    (fun _ _ ↦ Integrable.of_finite) hg_unb
    (fun _ _ ↦ Integrable.of_finite) (fun _ _ ↦ Integrable.of_finite)
    (fun _ _ ↦ Integrable.of_finite) hg_var
    (fun j hj ↦ by
      rw [oneCoin_step1_top (Finset.mem_Icc.mp hj).1, condExp_top_bool]
      exact Eventually.of_forall fun _ ↦ by
        simp only [gBarCurr, id_eq, sub_self, norm_zero, zero_pow (by norm_num : 2 ≠ 0),
          δ, n, epsW]; positivity)
    (fun j hj ↦ by
      rw [oneCoin_step1_top (Finset.mem_Icc.mp hj).1, condExp_top_bool]
      exact Eventually.of_forall fun _ ↦ by
        simp only [gBarPrev, id_eq, sub_self, norm_zero, zero_pow (by norm_num : 2 ≠ 0),
          σ, n, epsW]; positivity)
    (fun _ _ ↦ Integrable.of_finite)
    (fun j hj ↦ by
      rw [oneCoin_step1_top (Finset.mem_Icc.mp hj).1, condExp_top_bool]
      exact Eventually.of_forall fun _ ↦ by
        simp only [Ltilde, Lpop, sub_self, zero_pow (by norm_num : 2 ≠ 0), v, n, v₀]; positivity)
    (fun k hk b ↦ by
      have hsq : η k b ^ 2 ≤ (2 * η₁) ^ 2 := by nlinarith [hη_nn k hk b, hη_ub k hk b]
      have hk3 : (k : ℝ) ≤ 3 := by exact_mod_cast (Finset.mem_Icc.mp hk).2
      have hprod : ((k : ℝ) + 2) * η k b ^ 2 ≤ 5 * (2 * η₁) ^ 2 :=
        mul_le_mul (by linarith) hsq (sq_nonneg _) (by positivity)
      rw [cAnytime_def]; dsimp only [σ, β, tildeD, m, η, η₁, epsW] at hprod ⊢
      norm_num at hprod ⊢; linarith)
    (fun k hk b ↦ by
      have hk3 := Icc_subset_Icc_right (by omega : 2 ≤ 3) hk
      have hsq : η k b ^ 2 ≤ (2 * η₁) ^ 2 := by nlinarith [hη_nn k hk3 b, hη_ub k hk3 b]
      have hkr : (k : ℝ) ≤ 2 := by exact_mod_cast (Finset.mem_Icc.mp hk).2
      have hprod : ((k : ℝ) + 2) * η k b ^ 2 ≤ 4 * (2 * η₁) ^ 2 :=
        mul_le_mul (by linarith) hsq (sq_nonneg _) (by positivity)
      rw [cAnytime_def]; dsimp only [σ, δ, β, tildeD, n, η, η₁, epsW] at hprod ⊢
      norm_num at hprod ⊢; linarith)
    (fun k hk b ↦ by
      have hk3 := Icc_subset_Icc_right (by omega : 2 ≤ 3) hk
      have hsq : η k b ^ 2 ≤ (2 * η₁) ^ 2 := by nlinarith [hη_nn k hk3 b, hη_ub k hk3 b]
      have hkr : (k : ℝ) ≤ 2 := by exact_mod_cast (Finset.mem_Icc.mp hk).2
      have hprod : ((k : ℝ) + 2) * η k b ^ 2 ≤ 4 * (2 * η₁) ^ 2 :=
        mul_le_mul (by linarith) hsq (sq_nonneg _) (by positivity)
      rw [hv_max_eq _ b, ctildeAnytime_def]
      dsimp only [β, v₀, n, η, η₁] at hprod ⊢
      norm_num at hprod ⊢; linarith)
    (fun _ _ _ ↦ empLocalSmooth_quad_le_one _) (fun _ _ _ ↦ le_rfl)
  let A_full : ℕ → Set Bool := fun k ↦ if k = 0 then Set.univ else {true}
  let A_step1 : ℕ → Set Bool := fun _ ↦ {true}
  have hthm3 := theorem_variance_adaptive_expectation (μ := fairCoin) (ℱ := oneCoinFiltration)
    (X := Set.univ) (f := f) (h := h) (gradF := id) (x₀ := e2_0) (xStar := 0) (s₀ := 0) (x := x)
    (y := y) (z := z) (g := g) (gBarCurr := gBarCurr) (gBarPrev := gBarPrev) (tRem := tRem)
    (Ltilde := Ltilde) (Lpop := Lpop) (barL := barL) (v := v) (σ := σ) (δ := δ) (m := m) (n := n)
    (β := β) (η₁ := η₁) (v₀ := v₀) (tildeD := tildeD) (N := 2) (A_full := A_full)
    (A_step1 := A_step1) (vHat := v) (σHat := σ) (δHat := δ) (ℒ := 1) (vMaxBound := v₀)
    univ_nonempty convex_univ isClosed_univ convexOn_half_norm_sq (convexOn_const 0 convex_univ)
    continuousOn_const.lowerSemicontinuousOn (fun u _ ↦ hasGradientAt_half_norm_sq u) trivial
    isMinimizerOn_half_norm_sq (zero_mem_subdiff_hExt_univ_zero e2_0) (by omega) (by norm_num)
    le_rfl (by norm_num) (by norm_num) (by norm_num) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
    hz_rec hx_rec hy_rec (fun _ _ _ ↦ by positivity)
    (fun j _ b h0 ↦ sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by
      dsimp only [tRem] at h0; dsimp only [gBarCurr, gBarPrev]; rw [sub_zero]; linarith))))
    (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ by dsimp only [Ltilde, tRem]; ring)
    (fun _ _ b ↦ by simp only [Lpop, f, id_eq]; rw [taylor_rem_half_norm_sq]; ring)
    (fun _ ↦ rfl) (fun _ _ _ ↦ by norm_num)
    (fun j hj ↦ by rw [oneCoin_step1_top (Finset.mem_Icc.mp hj).1]; exact sm_top_bool _)
    (fun _ _ ↦ stronglyMeasurable_const) (fun _ _ ↦ stronglyMeasurable_const)
    (fun _ _ ↦ stronglyMeasurable_const)
    (fun j hj ↦ by rw [oneCoin_full_top (Finset.mem_Icc.mp hj).1]; exact sm_top_bool _)
    (fun _ _ ↦ measurable_const) (fun _ _ ↦ measurable_const)
    (fun _ _ _ ↦ le_rfl) (fun _ _ _ ↦ by norm_num)
    (fun _ _ ↦ Integrable.of_finite) hg_unb
    (fun _ _ ↦ Integrable.of_finite) (fun _ _ ↦ Integrable.of_finite)
    (fun _ _ ↦ Integrable.of_finite) hg_var
    (fun j hj ↦ by
      rw [oneCoin_step1_top (Finset.mem_Icc.mp hj).1, condExp_top_bool]
      exact Eventually.of_forall fun _ ↦ by
        simp only [gBarCurr, id_eq, sub_self, norm_zero, zero_pow (by norm_num : 2 ≠ 0),
          δ, n, epsW]; positivity)
    (fun j hj ↦ by
      rw [oneCoin_step1_top (Finset.mem_Icc.mp hj).1, condExp_top_bool]
      exact Eventually.of_forall fun _ ↦ by
        simp only [gBarPrev, id_eq, sub_self, norm_zero, zero_pow (by norm_num : 2 ≠ 0),
          σ, n, epsW]; positivity)
    (fun _ _ ↦ Integrable.of_finite)
    (fun j hj ↦ by
      rw [oneCoin_step1_top (Finset.mem_Icc.mp hj).1, condExp_top_bool]
      exact Eventually.of_forall fun _ ↦ by
        simp only [Ltilde, Lpop, sub_self, zero_pow (by norm_num : 2 ≠ 0), v, n, v₀]; positivity)
    (fun k _ ↦ by
      cases k with
      | zero => simp only [A_full, ↓reduceIte]; exact MeasurableSet.univ
      | succ r => rw [oneCoin_full_top (Nat.succ_pos r)]; simp [A_full])
    (fun k hk ↦ by rw [oneCoin_step1_top (Finset.mem_Icc.mp hk).1]; simp [A_step1])
    (fun k hk ↦ by simp [A_full, A_step1, show k ≠ 0 by rw [Finset.mem_Icc] at hk; omega])
    (fun k _ ↦ by
      dsimp only [A_step1, A_full]; split_ifs
      · exact subset_univ _
      · exact Subset.rfl)
    (fun _ _ _ _ ↦ le_rfl) (fun _ _ _ _ ↦ le_rfl) (fun _ _ _ _ ↦ le_rfl)
    (fun k hk b ↦ by
      have hsq : η k b ^ 2 ≤ (2 * η₁) ^ 2 := by nlinarith [hη_nn k hk b, hη_ub k hk b]
      have hk3 : (k : ℝ) ≤ 3 := by exact_mod_cast (Finset.mem_Icc.mp hk).2
      have hprod : ((k : ℝ) + 2) * η k b ^ 2 ≤ 5 * (2 * η₁) ^ 2 :=
        mul_le_mul (by linarith) hsq (sq_nonneg _) (by positivity)
      rw [cAnytime_def]; dsimp only [σ, β, tildeD, m, η, η₁, epsW] at hprod ⊢
      norm_num at hprod ⊢; linarith)
    (fun k hk b ↦ by
      have hk3 := Icc_subset_Icc_right (by omega : 2 ≤ 3) hk
      have hsq : η k b ^ 2 ≤ (2 * η₁) ^ 2 := by nlinarith [hη_nn k hk3 b, hη_ub k hk3 b]
      have hkr : (k : ℝ) ≤ 2 := by exact_mod_cast (Finset.mem_Icc.mp hk).2
      have hprod : ((k : ℝ) + 2) * η k b ^ 2 ≤ 4 * (2 * η₁) ^ 2 :=
        mul_le_mul (by linarith) hsq (sq_nonneg _) (by positivity)
      rw [cAnytime_def]; dsimp only [σ, δ, β, tildeD, n, η, η₁, epsW] at hprod ⊢
      norm_num at hprod ⊢; linarith)
    (fun k hk b ↦ by
      have hk3 := Icc_subset_Icc_right (by omega : 2 ≤ 3) hk
      have hsq : η k b ^ 2 ≤ (2 * η₁) ^ 2 := by nlinarith [hη_nn k hk3 b, hη_ub k hk3 b]
      have hkr : (k : ℝ) ≤ 2 := by exact_mod_cast (Finset.mem_Icc.mp hk).2
      have hprod : ((k : ℝ) + 2) * η k b ^ 2 ≤ 4 * (2 * η₁) ^ 2 :=
        mul_le_mul (by linarith) hsq (sq_nonneg _) (by positivity)
      rw [hv_max_eq _ b, ctildeAnytime_def]
      dsimp only [β, v₀, n, η, η₁] at hprod ⊢
      norm_num at hprod ⊢; linarith)
    (fun _ _ _ ↦ empLocalSmooth_quad_le_one _) (fun _ _ _ ↦ le_rfl)
  have hthm4 := theorem_highProb_convergence (μ := fairCoin) (ℱ := oneCoinFiltration)
    (X := Set.univ) (f := f) (h := h) (gradF := id) (x₀ := e2_0) (xStar := 0) (s₀ := 0)
    (x := x) (y := y) (z := z)
    (g := g) (gBarPrev := gBarPrev) (gBarCurr := gBarCurr) (tRem := tRem) (Ltilde := Ltilde)
    (Lpop := Lpop) (barL := barL) (v := v) (σ := σ) (δ := δ) (Z₁ := Z1) (Z₂ := Z0) (Z₃ := Z0)
    (Z₄ := Z0) (m := m) (n := n) (tildeD := tildeD) (v₀ := v₀) (β := β) (η₁ := η₁) (Λ := Λ) (N := 2)
    univ_nonempty isClosed_univ convex_univ convexOn_half_norm_sq (convexOn_const 0 convex_univ)
    continuousOn_const.lowerSemicontinuousOn (fun u _ ↦ hasGradientAt_half_norm_sq u) trivial
    isMinimizerOn_half_norm_sq (zero_mem_subdiff_hExt_univ_zero e2_0) (by omega) (by norm_num)
    le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ ↦ rfl) hz_rec hx_rec hy_rec (fun _ _ _ ↦ by positivity)
    (fun j _ b h0 ↦ sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by
      dsimp only [tRem] at h0; dsimp only [gBarCurr, gBarPrev]; rw [sub_zero]; linarith))))
    (fun _ _ _ ↦ by dsimp only [Ltilde, tRem]; ring)
    (fun _ _ b ↦ by simp only [Lpop, f, id_eq]; rw [taylor_rem_half_norm_sq]; ring)
    (fun _ _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ _ ↦ by dsimp only [σ, epsW]; norm_num)
    (fun _ _ _ ↦ le_rfl)
    (fun k hk b ↦ by
      have hsq : η k b ^ 2 ≤ (2 * η₁) ^ 2 := by nlinarith [hη_nn k hk b, hη_ub k hk b]
      have hk3 : (k : ℝ) ≤ 3 := by exact_mod_cast (Finset.mem_Icc.mp hk).2
      have hprod : ((k : ℝ) + 2) * η k b ^ 2 ≤ 5 * (2 * η₁) ^ 2 :=
        mul_le_mul (by linarith) hsq (sq_nonneg _) (by positivity)
      rw [cLambda_def]; dsimp only [Λ, σ, β, tildeD, m, η, η₁, epsW] at hprod ⊢
      norm_num at hprod ⊢; linarith)
    (fun _ _ _ ↦ by norm_num)
    (fun k hk b ↦ by
      have hk3 := Icc_subset_Icc_right (by omega : 2 ≤ 3) hk
      have hsq : η k b ^ 2 ≤ (2 * η₁) ^ 2 := by nlinarith [hη_nn k hk3 b, hη_ub k hk3 b]
      have hkr : (k : ℝ) ≤ 2 := by exact_mod_cast (Finset.mem_Icc.mp hk).2
      have hprod : ((k : ℝ) + 2) * η k b ^ 2 ≤ 4 * (2 * η₁) ^ 2 :=
        mul_le_mul (by linarith) hsq (sq_nonneg _) (by positivity)
      rw [hv_max_eq _ b, ctildeLambda_def]
      dsimp only [Λ, β, v₀, n, η, η₁] at hprod ⊢
      norm_num at hprod ⊢; linarith)
    (fun k hk b ↦ by
      have hk3 := Icc_subset_Icc_right (by omega : 2 ≤ 3) hk
      have hsq : η k b ^ 2 ≤ (2 * η₁) ^ 2 := by nlinarith [hη_nn k hk3 b, hη_ub k hk3 b]
      have hkr : (k : ℝ) ≤ 2 := by exact_mod_cast (Finset.mem_Icc.mp hk).2
      have hprod : ((k : ℝ) + 2) * η k b ^ 2 ≤ 4 * (2 * η₁) ^ 2 :=
        mul_le_mul (by linarith) hsq (sq_nonneg _) (by positivity)
      rw [cLambda_def]; dsimp only [Λ, σ, δ, β, tildeD, n, η, η₁, epsW] at hprod ⊢
      norm_num at hprod ⊢; linarith)
    (fun j hj ↦ by rw [oneCoin_full_top (Finset.mem_Icc.mp hj).1]; exact sm_top_bool _)
    (fun _ _ ↦ stronglyMeasurable_const)
    (fun j hj ↦ by rw [oneCoin_full_top (Finset.mem_Icc.mp hj).1]; exact sm_top_bool _)
    (fun _ _ ↦ stronglyMeasurable_const) (fun _ _ ↦ measurable_const)
    (fun k hk ↦ by
      rw [oneCoin_full_top (by have := (Finset.mem_Icc.mp hk).1; omega)]; exact sm_top_bool _)
    (fun _ _ ↦ Integrable.of_finite)
    (fun k hk ↦ hg_unb k (Icc_subset_Icc_left (by omega : 1 ≤ 2) hk))
    (fun k _ _ ↦ by dsimp only [Z1]; split_ifs <;> norm_num)
    (fun _ _ _ ↦ le_rfl) (fun _ _ _ ↦ le_rfl) (fun _ _ _ ↦ le_rfl)
    (fun _ _ ↦ Integrable.of_finite) (fun _ _ ↦ Integrable.of_finite)
    (fun _ _ ↦ Integrable.of_finite) (fun _ _ ↦ Integrable.of_finite)
    (fun k _ ↦ by
      dsimp only [Z1]; split_ifs
      · rw [condExp_const (fFull_le oneCoinFiltration (k - 1))]
      · rw [Real.exp_zero, condExp_const (fFull_le oneCoinFiltration (k - 1))]
        exact Eventually.of_forall fun _ ↦ Real.one_le_exp zero_le_one)
    (fun k _ ↦ by
      dsimp only [Z0]; rw [Real.exp_zero, condExp_const (fStep1_le oneCoinFiltration k)]
      exact Eventually.of_forall fun _ ↦ Real.one_le_exp zero_le_one)
    (fun k _ ↦ by
      dsimp only [Z0]; rw [Real.exp_zero, condExp_const (fStep1_le oneCoinFiltration k)]
      exact Eventually.of_forall fun _ ↦ Real.one_le_exp zero_le_one)
    (fun k _ ↦ by
      dsimp only [Z0]; rw [Real.exp_zero, condExp_const (fStep1_le oneCoinFiltration k)]
      exact Eventually.of_forall fun _ ↦ Real.one_le_exp zero_le_one)
    (fun k hk b ↦ by
      have hk' : k = 1 ∨ k = 2 ∨ k = 3 := by rw [Finset.mem_Icc] at hk; omega
      rcases hk' with rfl | rfl | rfl
      · cases b <;> simp [g, g1W, x, xA, Z1, σ, m, norm_smul, norm_e2_1, epsW]
      · simp [g, Z1]
      · simp [g, Z1])
    (fun _ _ _ ↦ by simp [gBarCurr, Z0])
    (fun _ _ _ ↦ by simp [gBarPrev, Z0])
    (fun _ _ _ ↦ by simp [Ltilde, Lpop, Z0])
  dsimp only at hthm2 hthm3 hthm4
  have hvR : max (v₀ / v₀) (1 : ℝ) = 1 := by simp [v₀]
  rw [hvR] at hthm2 hthm3
  have htrue_pos : 0 < fairCoin.real {true} := by
    have hv : fairCoin.real {true} = 1 / 2 :=
      bernoulliMeasure_real_apply_of_mem_of_notMem (p := ⟨1 / 2, by constructor <;> norm_num⟩)
        (measurableSet_singleton true) (mem_singleton true) (by decide)
    linarith
  have hprob_pos : 0 < 1 - ((2 : ℝ) + 1) * Real.exp (-Λ ^ 2 / 3) -
      4 * ((2 : ℝ) + 1) * Real.exp (-Λ) := by
    have he5 := exp_five_gt_140
    have h1 : Real.exp (-Λ) < 1 / 140 := by
      rw [show -Λ = -(5 : ℝ) from rfl, Real.exp_neg]
      exact inv_lt_of_inv_lt₀ (by norm_num) (by linarith)
    have h2 : Real.exp (-Λ ^ 2 / 3) < 1 / 140 :=
      (Real.exp_le_exp.mpr (by dsimp only [Λ]; norm_num : -Λ ^ 2 / 3 ≤ -(5 : ℝ))).trans_lt
        (by rw [Real.exp_neg]; exact inv_lt_of_inv_lt₀ (by norm_num) (by linarith))
    linarith
  exact ⟨fairCoin, x, S, isProb_fairCoin, hx1_ne, hthm2.1, (hthm3.2.2.2 htrue_pos).1, hprob_pos,
    hthm4.1⟩

end NonVacuityWitnesses

end Papers.arxiv_2604_06525

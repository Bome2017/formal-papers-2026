module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Sun Mao, Lei Liu, Kun Yang, F. Richard Yu, Duist Niyato, and Chau Yuen,
   "Resource Allocation for STAR-RIS-enhanced Metaverse Systems with Augmented Reality",
   arXiv:2602.17123 (v1), https://arxiv.org/abs/2602.17123v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2602_17123.ConvergenceComplexity
public import Papers.arxiv_2602_17123.Defs
public import Papers.arxiv_2602_17123.PowerControl
public import Papers.arxiv_2602_17123.ResourceAllocation
public import Papers.arxiv_2602_17123.StarRisBeamforming

/-!
# FDMA Service Latency Minimization Extension

Orthogonal frequency division multiple access (FDMA) extension for STAR-RIS-enhanced Metaverse
AR systems (`arXiv:2602.17123v1`, Section IV, eqs. (31)–(34)): perspective concavity of the FDMA
rate function `R_k^{FDMA}`, equivalence and convexity of the joint transmit power and bandwidth
allocation subproblem (34), closed-form local CPU frequency optimality, lifted STAR-RIS
beamforming equivalence, monotone descent and convergence of Algorithm 3, and polynomial complexity
analysis.

## Main declarations

- **Perspective concavity & FDMA subproblem (34) convexity**: `fdmaRate_nonneg`,
  `fdmaRate_perspective`, `concaveOn_fdmaRate_unit`, `concaveOn_fdmaRate`,
  `fdmaPowerBwSubproblem_equiv`, `convex_fdmaPowerBwFeasible`, `convexOn_fdmaPowerBwObj`.
- **FDMA beamforming & local CPU subproblems**: `fdmaRateLifted`,
  `fdmaRateLifted_eq_fdmaRate`, `fdmaOptimalLocalFreq_pos`, `fdmaOptimalLocalFreq_le_userMaxFreq`,
  `fdmaOptimalLocalFreq_minimizes_userLatency`.
- **Algorithm 3 convergence & complexity (Section IV)**: `algorithm3_latency_step`,
  `algorithm3_schedule_feasible`, `algorithm3_latency_antitone`,
  `algorithm3_latency_bddBelow`, `algorithm3_latency_tendsto`, `fdmaPowerBwIpmComplexity`,
  `algorithm3Complexity`, `algorithm3Complexity_eq_sum_steps`, `algorithm3Complexity_pos`,
  `algorithm3Complexity_poly_bound`.

## Source correspondence

Corresponds to Section IV (eqs. (31)–(34) and Algorithm 3) of Sun Mao et al.,
*Resource Allocation for STAR-RIS-enhanced Metaverse Systems with Augmented Reality*,
`arXiv:2602.17123v1`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2602_17123

/-! ### 1. Perspective Concavity of FDMA Rate & Convexity of Subproblem (34) -/

section FdmaConvexity

variable {K N : ℕ} (net : StarRisNetwork K N)

/-- Nonnegativity of the FDMA uplink rate `fdmaRate net bk pk cfg k` for `0 ≤ pk`. -/
theorem fdmaRate_nonneg (bk : ℝ) {pk : ℝ} (hpk : 0 ≤ pk) (cfg : StarRisConfig N) (k : Fin K) :
    0 ≤ fdmaRate net bk pk cfg k := by
  by_cases hbk : 0 < bk
  · rw [fdmaRate_of_pos net hbk]
    have hden : 0 < bk * net.bandwidth * net.noisePsd :=
      mul_pos (mul_pos hbk net.bandwidth_pos) net.noisePsd_pos
    have hfrac : 0 ≤ pk * effectiveGain net cfg k / (bk * net.bandwidth * net.noisePsd) :=
      div_nonneg (mul_nonneg hpk (effectiveGain_nonneg net cfg k)) hden.le
    have hlog : 0 ≤ Real.logb 2 (1 + pk * effectiveGain net cfg k /
        (bk * net.bandwidth * net.noisePsd)) :=
      Real.logb_nonneg one_lt_two (by linarith)
    exact mul_nonneg (mul_nonneg hbk.le net.bandwidth_pos.le) hlog
  · rw [fdmaRate_of_nonpos net (not_lt.mp hbk)]

/-- Perspective scaling identity for `fdmaRate`: for `b_k > 0`,
`R_k^{FDMA}(b_k, p_k, Γ_r, Γ_t) = b_k R_k^{FDMA}(1, p_k / b_k, Γ_r, Γ_t)`. -/
theorem fdmaRate_perspective {bk : ℝ} (hbk : 0 < bk) (pk : ℝ) (cfg : StarRisConfig N)
    (k : Fin K) :
    fdmaRate net bk pk cfg k = bk * fdmaRate net 1 (pk / bk) cfg k := by
  rw [fdmaRate_of_pos net hbk, fdmaRate_of_pos net zero_lt_one]
  have hden : bk * net.bandwidth * net.noisePsd =
      bk * (1 * net.bandwidth * net.noisePsd) := by ring
  have hfrac :
      pk * effectiveGain net cfg k / (bk * net.bandwidth * net.noisePsd) =
        (pk / bk) * effectiveGain net cfg k / (1 * net.bandwidth * net.noisePsd) := by
    have hbk0 : bk ≠ 0 := hbk.ne'
    have hB0 : net.bandwidth ≠ 0 := net.bandwidth_pos.ne'
    have hN0 : net.noisePsd ≠ 0 := net.noisePsd_pos.ne'
    field_simp
  rw [hfrac]
  ring

private lemma log_comb_ge_fdma {x y a b : ℝ} (hx : 0 < x) (hy : 0 < y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * Real.log x + b * Real.log y ≤ Real.log (a * x + b * y) := by
  have hw : 0 < a * x + b * y := by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [zero_add] at hab
      rw [hab, zero_mul, zero_add, one_mul]
      exact hy
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hx) (mul_nonneg hb hy.le)
  have h1 : Real.log x - Real.log (a * x + b * y) ≤ x / (a * x + b * y) - 1 := by
    rw [← Real.log_div hx.ne' hw.ne']
    exact Real.log_le_sub_one_of_pos (div_pos hx hw)
  have h2 : Real.log y - Real.log (a * x + b * y) ≤ y / (a * x + b * y) - 1 := by
    rw [← Real.log_div hy.ne' hw.ne']
    exact Real.log_le_sub_one_of_pos (div_pos hy hw)
  have hcomb := add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
  have hrhs : a * (x / (a * x + b * y) - 1) + b * (y / (a * x + b * y) - 1) = 0 := by
    have hw' : a * x + b * y ≠ 0 := hw.ne'
    calc
      a * (x / (a * x + b * y) - 1) + b * (y / (a * x + b * y) - 1)
        = (a * x + b * y) / (a * x + b * y) - (a + b) := by ring
      _ = 1 - 1 := by rw [div_self hw', hab]
      _ = 0 := sub_self 1
  have hlhs :
      a * (Real.log x - Real.log (a * x + b * y)) +
        b * (Real.log y - Real.log (a * x + b * y)) =
      a * Real.log x + b * Real.log y - Real.log (a * x + b * y) := by
    calc
      a * (Real.log x - Real.log (a * x + b * y)) +
          b * (Real.log y - Real.log (a * x + b * y))
        = a * Real.log x + b * Real.log y - (a + b) * Real.log (a * x + b * y) := by ring
      _ = a * Real.log x + b * Real.log y - Real.log (a * x + b * y) := by rw [hab, one_mul]
  linarith

private lemma fdmaRate_comb_of_left_zero {K N : ℕ} (net : StarRisNetwork K N)
    (cfg : StarRisConfig N) (k : Fin K) {b₁ p₁ b₂ p₂ a b : ℝ}
    (hp₁ : 0 ≤ p₁) (hb₂ : 0 ≤ b₂) (hp₂ : 0 ≤ p₂) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ha1 : a * b₁ = 0) :
    a * fdmaRate net b₁ p₁ cfg k + b * fdmaRate net b₂ p₂ cfg k ≤
      fdmaRate net (a * b₁ + b * b₂) (a * p₁ + b * p₂) cfg k := by
  have hzero1 : a * fdmaRate net b₁ p₁ cfg k = 0 := by
    rcases mul_eq_zero.mp ha1 with rfl | rfl
    · ring
    · rw [fdmaRate_of_nonpos net le_rfl, mul_zero]
  have hb_sum_eq : a * b₁ + b * b₂ = b * b₂ := by linarith
  rw [hzero1, zero_add, hb_sum_eq]
  rcases eq_or_lt_of_le (mul_nonneg hb hb₂) with hb20 | hb2_pos
  · have hb2' : b * b₂ = 0 := hb20.symm
    have hzero2 : b * fdmaRate net b₂ p₂ cfg k = 0 := by
      rcases mul_eq_zero.mp hb2' with rfl | rfl
      · ring
      · rw [fdmaRate_of_nonpos net le_rfl, mul_zero]
    rw [hzero2, hb2', fdmaRate_of_nonpos net le_rfl]
  · have hb_pos : 0 < b := lt_of_le_of_ne hb (fun h ↦ by subst h; simp at hb2_pos)
    have hb2 : 0 < b₂ := lt_of_le_of_ne hb₂ (fun h ↦ by subst h; simp at hb2_pos)
    rw [fdmaRate_of_pos net hb2, fdmaRate_of_pos net hb2_pos]
    let g : ℝ := effectiveGain net cfg k
    have hg : 0 ≤ g := effectiveGain_nonneg net cfg k
    let N₀ : ℝ := net.bandwidth * net.noisePsd
    have hN₀ : 0 < N₀ := mul_pos net.bandwidth_pos net.noisePsd_pos
    have harg_le : 1 + p₂ * g / (b₂ * N₀) ≤
        1 + (a * p₁ + b * p₂) * g / (b * b₂ * N₀) := by
      have h1 : 1 + p₂ * g / (b₂ * N₀) = 1 + (b * p₂) * g / (b * b₂ * N₀) := by
        have hb0 : b ≠ 0 := hb_pos.ne'
        field_simp
      rw [h1]
      have hnum : (b * p₂) * g ≤ (a * p₁ + b * p₂) * g := by nlinarith [mul_nonneg ha hp₁]
      exact add_le_add_right
        (div_le_div_of_nonneg_right hnum (mul_pos (mul_pos hb_pos hb2) hN₀).le) 1
    have hpos1 : 0 < 1 + p₂ * g / (b₂ * N₀) :=
      add_pos_of_pos_of_nonneg zero_lt_one
        (div_nonneg (mul_nonneg hp₂ hg) (mul_pos hb2 hN₀).le)
    have hlog_le :
        Real.logb 2 (1 + p₂ * g / (b₂ * N₀)) ≤
          Real.logb 2 (1 + (a * p₁ + b * p₂) * g / (b * b₂ * N₀)) :=
      Real.logb_le_logb_of_le one_lt_two hpos1 harg_le
    have hbb_nn : 0 ≤ b * (b₂ * net.bandwidth) :=
      mul_nonneg hb (mul_nonneg hb2.le net.bandwidth_pos.le)
    calc
      b * (b₂ * net.bandwidth *
          Real.logb 2 (1 + p₂ * effectiveGain net cfg k / (b₂ * net.bandwidth * net.noisePsd)))
        = b * (b₂ * net.bandwidth) * Real.logb 2 (1 + p₂ * g / (b₂ * N₀)) := by
          dsimp only [g, N₀]
          ring
      _ ≤ b * (b₂ * net.bandwidth) *
            Real.logb 2 (1 + (a * p₁ + b * p₂) * g / (b * b₂ * N₀)) :=
          mul_le_mul_of_nonneg_left hlog_le hbb_nn
      _ = b * b₂ * net.bandwidth *
            Real.logb 2
              (1 + (a * p₁ + b * p₂) * effectiveGain net cfg k /
                (b * b₂ * net.bandwidth * net.noisePsd)) := by
          dsimp only [g, N₀]
          ring

private lemma fdmaRate_comb_of_pos {K N : ℕ} (net : StarRisNetwork K N)
    (cfg : StarRisConfig N) (k : Fin K) {b₁ p₁ b₂ p₂ a b : ℝ}
    (hb₁ : 0 ≤ b₁) (hp₁ : 0 ≤ p₁) (hb₂ : 0 ≤ b₂) (hp₂ : 0 ≤ p₂)
    (ha1_pos : 0 < a * b₁) (hb2_pos : 0 < b * b₂) :
    a * fdmaRate net b₁ p₁ cfg k + b * fdmaRate net b₂ p₂ cfg k ≤
      fdmaRate net (a * b₁ + b * b₂) (a * p₁ + b * p₂) cfg k := by
  have hb1 : 0 < b₁ := lt_of_le_of_ne hb₁ (fun h ↦ by subst h; simp at ha1_pos)
  have hb2 : 0 < b₂ := lt_of_le_of_ne hb₂ (fun h ↦ by subst h; simp at hb2_pos)
  let g : ℝ := effectiveGain net cfg k
  have hg : 0 ≤ g := effectiveGain_nonneg net cfg k
  let N₀ : ℝ := net.bandwidth * net.noisePsd
  have hN₀ : 0 < N₀ := mul_pos net.bandwidth_pos net.noisePsd_pos
  let C : ℝ := net.bandwidth / Real.log 2
  have hC : 0 < C := div_pos net.bandwidth_pos (Real.log_pos one_lt_two)
  have hfdma_eq : ∀ bk pk, 0 < bk →
      fdmaRate net bk pk cfg k = C * (bk * Real.log (1 + pk * g / (bk * N₀))) := by
    intro bk pk hbk
    rw [fdmaRate_of_pos net hbk, Real.logb]
    dsimp only [C, g, N₀]
    rw [← mul_assoc bk net.bandwidth net.noisePsd]
    ring
  let Bsum : ℝ := a * b₁ + b * b₂
  have hBsum : 0 < Bsum := add_pos ha1_pos hb2_pos
  rw [hfdma_eq b₁ p₁ hb1, hfdma_eq b₂ p₂ hb2, hfdma_eq Bsum (a * p₁ + b * p₂) hBsum]
  let w₁ : ℝ := (a * b₁) / Bsum
  let w₂ : ℝ := (b * b₂) / Bsum
  have hw₁ : 0 ≤ w₁ := div_nonneg ha1_pos.le hBsum.le
  have hw₂ : 0 ≤ w₂ := div_nonneg hb2_pos.le hBsum.le
  have hw_sum : w₁ + w₂ = 1 := by
    dsimp only [w₁, w₂, Bsum]
    rw [← add_div, div_self hBsum.ne']
  have hx1 : 0 < 1 + p₁ * g / (b₁ * N₀) :=
    add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (mul_nonneg hp₁ hg) (mul_pos hb1 hN₀).le)
  have hx2 : 0 < 1 + p₂ * g / (b₂ * N₀) :=
    add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (mul_nonneg hp₂ hg) (mul_pos hb2 hN₀).le)
  have hcomb_arg :
      w₁ * (1 + p₁ * g / (b₁ * N₀)) + w₂ * (1 + p₂ * g / (b₂ * N₀)) =
        1 + (a * p₁ + b * p₂) * g / (Bsum * N₀) := by
    have hB0 : Bsum ≠ 0 := hBsum.ne'
    have hb10 : b₁ ≠ 0 := hb1.ne'
    have hb20 : b₂ ≠ 0 := hb2.ne'
    have hN0' : N₀ ≠ 0 := hN₀.ne'
    dsimp only [w₁, w₂]
    field_simp
    dsimp only [Bsum]
    ring
  have hlog := log_comb_ge_fdma hx1 hx2 hw₁ hw₂ hw_sum
  rw [hcomb_arg] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog (mul_pos hC hBsum).le
  have hlhs_eq :
      C * Bsum * (w₁ * Real.log (1 + p₁ * g / (b₁ * N₀)) +
          w₂ * Real.log (1 + p₂ * g / (b₂ * N₀))) =
        a * (C * (b₁ * Real.log (1 + p₁ * g / (b₁ * N₀)))) +
          b * (C * (b₂ * Real.log (1 + p₂ * g / (b₂ * N₀)))) := by
    have hB0 : Bsum ≠ 0 := hBsum.ne'
    dsimp only [w₁, w₂]
    calc
      C * Bsum * ((a * b₁ / Bsum) * Real.log (1 + p₁ * g / (b₁ * N₀)) +
          (b * b₂ / Bsum) * Real.log (1 + p₂ * g / (b₂ * N₀)))
        = C * (a * b₁ * Real.log (1 + p₁ * g / (b₁ * N₀)) +
            b * b₂ * Real.log (1 + p₂ * g / (b₂ * N₀))) := by
            rw [mul_assoc C Bsum, mul_add]
            congr 2 <;> field_simp
      _ = a * (C * (b₁ * Real.log (1 + p₁ * g / (b₁ * N₀)))) +
            b * (C * (b₂ * Real.log (1 + p₂ * g / (b₂ * N₀)))) := by ring
  linarith

/-- Joint perspective concavity of the FDMA uplink rate
`(b_k, p_k) ↦ R_k^{FDMA}(b_k, p_k, Γ_r, Γ_t)` on `{x : ℝ × ℝ | 0 ≤ x.1 ∧ 0 ≤ x.2}`. -/
theorem concaveOn_fdmaRate (cfg : StarRisConfig N) (k : Fin K) :
    ConcaveOn ℝ {x : ℝ × ℝ | 0 ≤ x.1 ∧ 0 ≤ x.2}
      (fun x ↦ fdmaRate net x.1 x.2 cfg k) := by
  refine ⟨fun x₁ hx₁ x₂ hx₂ a b ha hb _ ↦
      ⟨add_nonneg (mul_nonneg ha hx₁.1) (mul_nonneg hb hx₂.1),
       add_nonneg (mul_nonneg ha hx₁.2) (mul_nonneg hb hx₂.2)⟩,
    fun x₁ hx₁ x₂ hx₂ a b ha hb _ ↦ ?_⟩
  rcases x₁ with ⟨b₁, p₁⟩
  rcases x₂ with ⟨b₂, p₂⟩
  rcases hx₁ with ⟨hb₁, hp₁⟩
  rcases hx₂ with ⟨hb₂, hp₂⟩
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hb₁ hp₁ hb₂ hp₂ ⊢
  rcases eq_or_lt_of_le (mul_nonneg ha hb₁) with ha10 | ha1_pos
  · exact fdmaRate_comb_of_left_zero net cfg k hp₁ hb₂ hp₂ ha hb ha10.symm
  · rcases eq_or_lt_of_le (mul_nonneg hb hb₂) with hb20 | hb2_pos
    · rw [add_comm (a * fdmaRate net b₁ p₁ cfg k), add_comm (a * b₁), add_comm (a * p₁)]
      exact fdmaRate_comb_of_left_zero net cfg k hp₂ hb₁ hp₁ hb ha hb20.symm
    · exact fdmaRate_comb_of_pos net cfg k hb₁ hp₁ hb₂ hp₂ ha1_pos hb2_pos

/-- Pointwise concavity of `p ↦ fdmaRate net 1 p cfg k` on `{p : ℝ | 0 ≤ p}`. -/
theorem concaveOn_fdmaRate_unit (cfg : StarRisConfig N) (k : Fin K) :
    ConcaveOn ℝ {p : ℝ | 0 ≤ p} (fun p ↦ fdmaRate net 1 p cfg k) := by
  refine ⟨fun p₁ hp₁ p₂ hp₂ a b ha hb _ ↦ add_nonneg (mul_nonneg ha hp₁) (mul_nonneg hb hp₂),
    fun p₁ hp₁ p₂ hp₂ a b ha hb hab ↦ ?_⟩
  have h2 := @(concaveOn_fdmaRate net cfg k).2
    (1, p₁) ⟨zero_le_one, hp₁⟩ (1, p₂) ⟨zero_le_one, hp₂⟩ a b ha hb hab
  have h1 : a * (1 : ℝ) + b * (1 : ℝ) = 1 := by linarith
  simpa only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, h1] using h2

/-- Equivalence between the fractional FDMA power-and-bandwidth subproblem and the
epigraph-transformed subproblem `IsFdmaPowerBwFeasible net fL fS cfg`. -/
theorem fdmaPowerBwSubproblem_equiv (fL fS : Fin K → ℝ) (cfg : StarRisConfig N)
    (b p : Fin K → ℝ) (t : ℝ)
    (hEl : ∀ k, localEnergy net fL k < net.userMaxEnergy k) :
    ((∀ k, 0 ≤ b k) ∧
     (∑ k : Fin K, b k ≤ 1) ∧
     (∀ k, 0 ≤ p k ∧ p k ≤ net.userMaxPower k) ∧
     (∀ k, 0 < fdmaRate net (b k) (p k) cfg k) ∧
     (∀ k, localLatency net fL k +
       net.pixelBits * net.modelSize k ^ 2 / fdmaRate net (b k) (p k) cfg k +
       edgeLatency net fS k ≤ t) ∧
     (∀ k, localEnergy net fL k +
       net.pixelBits * p k * net.modelSize k ^ 2 / fdmaRate net (b k) (p k) cfg k ≤
       net.userMaxEnergy k)) ↔
    IsFdmaPowerBwFeasible net fL fS cfg b p t := by
  rw [isFdmaPowerBwFeasible_def]
  constructor
  · rintro ⟨hb, hbsum, hp, hR, hT, hE⟩
    refine ⟨hb, hbsum, hp, hR, fun k ↦ ?_, fun k ↦ ?_, hEl, fun k ↦ ?_⟩
    · have hcomm : 0 < net.pixelBits * net.modelSize k ^ 2 / fdmaRate net (b k) (p k) cfg k :=
        div_pos (mul_pos net.pixelBits_pos (sq_pos_of_pos (net.modelSize_pos k))) (hR k)
      linarith [hT k]
    · have hdt : 0 < t - localLatency net fL k - edgeLatency net fS k := by
        have hcomm : 0 < net.pixelBits * net.modelSize k ^ 2 / fdmaRate net (b k) (p k) cfg k :=
          div_pos (mul_pos net.pixelBits_pos (sq_pos_of_pos (net.modelSize_pos k))) (hR k)
        linarith [hT k]
      rw [div_le_iff₀ hdt]
      have hT' : net.pixelBits * net.modelSize k ^ 2 / fdmaRate net (b k) (p k) cfg k ≤
          t - localLatency net fL k - edgeLatency net fS k := by linarith [hT k]
      rw [div_le_iff₀ (hR k)] at hT'
      linarith
    · have hdE : 0 < net.userMaxEnergy k - localEnergy net fL k := sub_pos.mpr (hEl k)
      rw [div_le_iff₀ hdE]
      have hE' : net.pixelBits * p k * net.modelSize k ^ 2 / fdmaRate net (b k) (p k) cfg k ≤
          net.userMaxEnergy k - localEnergy net fL k := by linarith [hE k]
      rw [div_le_iff₀ (hR k)] at hE'
      linarith
  · rintro ⟨hb, hbsum, hp, hR, hdt, hT, hEl', hE⟩
    refine ⟨hb, hbsum, hp, hR, fun k ↦ ?_, fun k ↦ ?_⟩
    · have hdt' : 0 < t - localLatency net fL k - edgeLatency net fS k := by
        linarith [hdt k]
      have hTk := (div_le_iff₀ hdt').mp (hT k)
      have hdiv : net.pixelBits * net.modelSize k ^ 2 / fdmaRate net (b k) (p k) cfg k ≤
          t - localLatency net fL k - edgeLatency net fS k :=
        (div_le_iff₀ (hR k)).mpr (by linarith)
      linarith
    · have hdE : 0 < net.userMaxEnergy k - localEnergy net fL k := sub_pos.mpr (hEl' k)
      have hEk := (div_le_iff₀ hdE).mp (hE k)
      have hdiv : net.pixelBits * p k * net.modelSize k ^ 2 / fdmaRate net (b k) (p k) cfg k ≤
          net.userMaxEnergy k - localEnergy net fL k :=
        (div_le_iff₀ (hR k)).mpr (by linarith)
      linarith

/-- Convexity of the feasible set
`{x : (Fin K → ℝ) × (Fin K → ℝ) × ℝ | IsFdmaPowerBwFeasible net fL fS cfg x.1 x.2.1 x.2.2}`
in `(b, p, t)`. -/
theorem convex_fdmaPowerBwFeasible (fL fS : Fin K → ℝ) (cfg : StarRisConfig N) :
    Convex ℝ {x : (Fin K → ℝ) × (Fin K → ℝ) × ℝ |
      IsFdmaPowerBwFeasible net fL fS cfg x.1 x.2.1 x.2.2} := by
  rintro ⟨b₁, p₁, t₁⟩ hx₁ ⟨b₂, p₂, t₂⟩ hx₂ a c ha hc hac
  rw [Set.mem_ofPred_eq, isFdmaPowerBwFeasible_def] at hx₁ hx₂ ⊢
  rcases hx₁ with ⟨hb₁, hbs₁, hp₁, hR₁, hdt₁, hT₁, hEl₁, hE₁⟩
  rcases hx₂ with ⟨hb₂, hbs₂, hp₂, hR₂, hdt₂, hT₂, _, hE₂⟩
  have hb1' : ∀ k, 0 ≤ b₁ k := hb₁
  have hp1' : ∀ k, 0 ≤ p₁ k := fun k ↦ (hp₁ k).1
  have hb2' : ∀ k, 0 ≤ b₂ k := hb₂
  have hp2' : ∀ k, 0 ≤ p₂ k := fun k ↦ (hp₂ k).1
  have hconc : ∀ k, a * fdmaRate net (b₁ k) (p₁ k) cfg k +
      c * fdmaRate net (b₂ k) (p₂ k) cfg k ≤
      fdmaRate net (a * b₁ k + c * b₂ k) (a * p₁ k + c * p₂ k) cfg k := by
    intro k
    have h2 := @(concaveOn_fdmaRate net cfg k).2
      (b₁ k, p₁ k) ⟨hb1' k, hp1' k⟩ (b₂ k, p₂ k) ⟨hb2' k, hp2' k⟩ a c ha hc hac
    simpa only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] using h2
  simp only [Prod.smul_fst, Prod.fst_add, Prod.smul_snd, Prod.snd_add, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  refine ⟨fun k ↦ add_nonneg (mul_nonneg ha (hb1' k)) (mul_nonneg hc (hb2' k)), ?_,
      fun k ↦ ⟨add_nonneg (mul_nonneg ha (hp1' k)) (mul_nonneg hc (hp2' k)), ?_⟩,
      fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, hEl₁, fun k ↦ ?_⟩
  · calc
      ∑ k : Fin K, (a * b₁ k + c * b₂ k)
        = a * ∑ k : Fin K, b₁ k + c * ∑ k : Fin K, b₂ k := by
          simp only [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ a * 1 + c * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left hbs₁ ha) (mul_le_mul_of_nonneg_left hbs₂ hc)
      _ = 1 := by linarith
  · calc
      a * p₁ k + c * p₂ k
        ≤ a * net.userMaxPower k + c * net.userMaxPower k :=
          add_le_add (mul_le_mul_of_nonneg_left (hp₁ k).2 ha)
            (mul_le_mul_of_nonneg_left (hp₂ k).2 hc)
      _ = net.userMaxPower k := by
          calc
            a * net.userMaxPower k + c * net.userMaxPower k
              = (a + c) * net.userMaxPower k := by ring
            _ = net.userMaxPower k := by rw [hac, one_mul]
  · have hpos :
        0 < a * fdmaRate net (b₁ k) (p₁ k) cfg k + c * fdmaRate net (b₂ k) (p₂ k) cfg k := by
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · rw [zero_add] at hac
        rw [hac, zero_mul, zero_add, one_mul]
        exact hR₂ k
      · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos (hR₁ k)) (mul_nonneg hc (hR₂ k).le)
    exact hpos.trans_le (hconc k)
  · calc
      localLatency net fL k + edgeLatency net fS k
        = (a + c) * (localLatency net fL k + edgeLatency net fS k) := by rw [hac, one_mul]
      _ = a * (localLatency net fL k + edgeLatency net fS k) +
            c * (localLatency net fL k + edgeLatency net fS k) := by ring
      _ < a * t₁ + c * t₂ := by
        rcases eq_or_lt_of_le ha with rfl | ha_pos
        · rw [zero_add] at hac
          rw [hac, zero_mul, zero_add, one_mul, zero_mul, zero_add, one_mul]
          exact hdt₂ k
        · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (hdt₁ k) ha_pos)
            (mul_le_mul_of_nonneg_left (hdt₂ k).le hc)
  · set c₀ : ℝ := localLatency net fL k + edgeLatency net fS k
    set w : ℝ := net.pixelBits * net.modelSize k ^ 2
    have hw : 0 ≤ w := mul_nonneg net.pixelBits_pos.le (sq_nonneg _)
    have hinv := (convexOn_inv_sub hw c₀).2 (hdt₁ k) (hdt₂ k) ha hc hac
    have hsub1 : t₁ - localLatency net fL k - edgeLatency net fS k = t₁ - c₀ := by ring
    have hsub2 : t₂ - localLatency net fL k - edgeLatency net fS k = t₂ - c₀ := by ring
    have hsub3 : a * t₁ + c * t₂ - localLatency net fL k - edgeLatency net fS k =
        a * t₁ + c * t₂ - c₀ := by ring
    rw [hsub3]
    calc
      w / (a * t₁ + c * t₂ - c₀)
        ≤ a * (w / (t₁ - c₀)) + c * (w / (t₂ - c₀)) := hinv
      _ ≤ a * fdmaRate net (b₁ k) (p₁ k) cfg k + c * fdmaRate net (b₂ k) (p₂ k) cfg k := by
        rw [← hsub1, ← hsub2]
        exact add_le_add (mul_le_mul_of_nonneg_left (hT₁ k) ha)
          (mul_le_mul_of_nonneg_left (hT₂ k) hc)
      _ ≤ fdmaRate net (a * b₁ k + c * b₂ k) (a * p₁ k + c * p₂ k) cfg k := hconc k
  · have hlin :
        net.pixelBits * (a * p₁ k + c * p₂ k) * net.modelSize k ^ 2 /
          (net.userMaxEnergy k - localEnergy net fL k) =
        a * (net.pixelBits * p₁ k * net.modelSize k ^ 2 /
          (net.userMaxEnergy k - localEnergy net fL k)) +
        c * (net.pixelBits * p₂ k * net.modelSize k ^ 2 /
          (net.userMaxEnergy k - localEnergy net fL k)) := by
      ring
    rw [hlin]
    calc
      a * (net.pixelBits * p₁ k * net.modelSize k ^ 2 /
            (net.userMaxEnergy k - localEnergy net fL k)) +
          c * (net.pixelBits * p₂ k * net.modelSize k ^ 2 /
            (net.userMaxEnergy k - localEnergy net fL k))
        ≤ a * fdmaRate net (b₁ k) (p₁ k) cfg k + c * fdmaRate net (b₂ k) (p₂ k) cfg k :=
          add_le_add (mul_le_mul_of_nonneg_left (hE₁ k) ha)
            (mul_le_mul_of_nonneg_left (hE₂ k) hc)
      _ ≤ fdmaRate net (a * b₁ k + c * b₂ k) (a * p₁ k + c * p₂ k) cfg k := hconc k

/-- Convexity of the linear epigraph objective `(b, p, t) ↦ t` on the convex feasible set of
`IsFdmaPowerBwFeasible net fL fS cfg`. -/
theorem convexOn_fdmaPowerBwObj (fL fS : Fin K → ℝ) (cfg : StarRisConfig N) :
    ConvexOn ℝ {x : (Fin K → ℝ) × (Fin K → ℝ) × ℝ |
        IsFdmaPowerBwFeasible net fL fS cfg x.1 x.2.1 x.2.2}
      (fun x ↦ x.2.2) := by
  refine ⟨convex_fdmaPowerBwFeasible net fL fS cfg, fun x₁ _ x₂ _ a c _ _ _ ↦ ?_⟩
  simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul, le_refl]

end FdmaConvexity

/-! ### 2. FDMA Local CPU Optimality, Lifting, Algorithm 3 Convergence, and Complexity -/

section FdmaAlgorithm3

variable {K N : ℕ} (net : StarRisNetwork K N)

/-- Strict positivity of FDMA closed-form local CPU frequency `fdmaOptimalLocalFreq`. -/
theorem fdmaOptimalLocalFreq_pos (b p : Fin K → ℝ) (cfg : StarRisConfig N) (k : Fin K)
    (hE : net.pixelBits * p k * net.modelSize k ^ 2 / fdmaRate net (b k) (p k) cfg k <
      net.userMaxEnergy k) :
    0 < fdmaOptimalLocalFreq net b p cfg k := by
  rw [fdmaOptimalLocalFreq_def]
  refine lt_min ?_ (net.userMaxFreq_pos k)
  exact Real.sqrt_pos.mpr
    (div_pos (sub_pos.mpr hE) (mul_pos net.switchedCap_pos (net.workload_pos k)))

/-- Upper bound `fdmaOptimalLocalFreq net b p cfg k ≤ net.userMaxFreq k`. -/
theorem fdmaOptimalLocalFreq_le_userMaxFreq (b p : Fin K → ℝ) (cfg : StarRisConfig N)
    (k : Fin K) :
    fdmaOptimalLocalFreq net b p cfg k ≤ net.userMaxFreq k := by
  rw [fdmaOptimalLocalFreq_def]
  exact min_le_right _ _

/-- Closed-form optimal local CPU frequency `fdmaOptimalLocalFreq` minimizes per-user latency
subject to the FDMA energy budget `κ w_k f_{l,k}^2 + E_{c,k}^{FDMA} ≤ E_{k,max}`. -/
theorem fdmaOptimalLocalFreq_minimizes_userLatency (b p : Fin K → ℝ) (cfg : StarRisConfig N)
    {fL : Fin K → ℝ}
    (hEng : ∀ k, net.switchedCap * net.workload k * fL k ^ 2 +
      net.pixelBits * p k * net.modelSize k ^ 2 / fdmaRate net (b k) (p k) cfg k ≤
        net.userMaxEnergy k)
    (hBnd : ∀ k, 0 < fL k ∧ fL k ≤ net.userMaxFreq k)
    (tC tS : Fin K → ℝ) (k : Fin K) :
    localLatency net (fdmaOptimalLocalFreq net b p cfg) k + tC k + tS k ≤
      localLatency net fL k + tC k + tS k := by
  set ec : ℝ := net.pixelBits * p k * net.modelSize k ^ 2 / fdmaRate net (b k) (p k) cfg k
  have hfL_pos : 0 < fL k := (hBnd k).1
  have hw_nn : 0 ≤ net.switchedCap * net.workload k * fL k ^ 2 :=
    mul_nonneg (mul_nonneg net.switchedCap_pos.le (net.workload_pos k).le) (sq_nonneg _)
  have hEc_le : ec ≤ net.userMaxEnergy k := by linarith [hEng k]
  have hsqrt :
      fL k ≤ Real.sqrt ((net.userMaxEnergy k - ec) / (net.switchedCap * net.workload k)) :=
    (localFreq_energy_le_iff net hfL_pos.le hEc_le).mp (hEng k)
  have hle : fL k ≤ fdmaOptimalLocalFreq net b p cfg k := by
    rw [fdmaOptimalLocalFreq_def]
    exact le_min hsqrt (hBnd k).2
  have hloc :
      localLatency net (fdmaOptimalLocalFreq net b p cfg) k ≤ localLatency net fL k := by
    rw [localLatency_def, localLatency_def]
    exact div_le_div_of_nonneg_left (net.workload_pos k).le hfL_pos hle
  linarith

/-- Matrix-lifted FDMA transmission rate `R_k^{FDMA}(b_k, p_k, V̂_t, V̂_r)`. -/
noncomputable def fdmaRateLifted (bk pk : ℝ)
    (Vt Vr : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (k : Fin K) : ℝ :=
  if 0 < bk then
    bk * net.bandwidth *
      Real.logb 2 (1 + pk *
        ((selectModeMatrix (net.space k) Vr Vt * liftedChannelMatrix net k).trace).re /
        (bk * net.bandwidth * net.noisePsd))
  else 0

lemma fdmaRateLifted_def (bk pk : ℝ) (Vt Vr : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
    (k : Fin K) :
    fdmaRateLifted net bk pk Vt Vr k =
      if 0 < bk then
        bk * net.bandwidth *
          Real.logb 2 (1 + pk *
            ((selectModeMatrix (net.space k) Vr Vt * liftedChannelMatrix net k).trace).re /
            (bk * net.bandwidth * net.noisePsd))
      else 0 :=
  rfl

/-- Exact equality between lifted matrix rate `fdmaRateLifted` and `fdmaRate`. -/
@[simp] theorem fdmaRateLifted_eq_fdmaRate (bk pk : ℝ) (cfg : StarRisConfig N) (k : Fin K) :
    fdmaRateLifted net bk pk (liftedBeamMatrix cfg .transmit)
      (liftedBeamMatrix cfg .reflect) k = fdmaRate net bk pk cfg k := by
  rw [fdmaRateLifted_def, fdmaRate_def]
  have hsel :
      selectModeMatrix (net.space k) (liftedBeamMatrix cfg .reflect)
          (liftedBeamMatrix cfg .transmit) =
        liftedBeamMatrix cfg (net.space k) := by
    cases net.space k <;> rfl
  rw [hsel, trace_liftedBeamMatrix_mul_liftedChannelMatrix]

private lemma fdma_localEnergy_lt_userMaxEnergy {K N : ℕ} (net : StarRisNetwork K N)
    {s : FdmaSchedule K N} (hp0 : ∀ k, 0 ≤ s.p k)
    (hR0 : ∀ k, 0 < fdmaRate net (s.b k) (s.p k) s.cfg k)
    (hE0 : ∀ k, localEnergy net s.fL k +
      net.pixelBits * s.p k * net.modelSize k ^ 2 / fdmaRate net (s.b k) (s.p k) s.cfg k ≤
        net.userMaxEnergy k) (k : Fin K) :
    localEnergy net s.fL k < net.userMaxEnergy k := by
  have hb_pos : 0 < s.b k := by
    by_contra hle
    have hRk := hR0 k
    rw [fdmaRate_of_nonpos net (not_lt.mp hle)] at hRk
    exact lt_irrefl 0 hRk
  have hp_pos : 0 < s.p k := by
    by_contra hple
    have hp_zero : s.p k = 0 := le_antisymm (not_lt.mp hple) (hp0 k)
    have hRk := hR0 k
    rw [fdmaRate_of_pos net hb_pos, hp_zero, zero_mul, zero_div, add_zero,
      Real.logb_one, mul_zero] at hRk
    exact lt_irrefl 0 hRk
  have hcomm_pos :
      0 < net.pixelBits * s.p k * net.modelSize k ^ 2 / fdmaRate net (s.b k) (s.p k) s.cfg k :=
    div_pos (mul_pos (mul_pos net.pixelBits_pos hp_pos) (sq_pos_of_pos (net.modelSize_pos k)))
      (hR0 k)
  linarith [hE0 k]

/-- One-step feasibility preservation and minimax latency descent along `Algorithm3Iterate`:
every step preserves `IsFdmaFeasible net` and satisfies
`fdmaMaxServiceLatency net (alg.schedule (n + 1)) ≤ fdmaMaxServiceLatency net (alg.schedule n)`. -/
theorem algorithm3_latency_step [NeZero K] (alg : Algorithm3Iterate K N net) (n : ℕ)
    (hn : IsFdmaFeasible net (alg.schedule n)) :
    IsFdmaFeasible net (alg.schedule (n + 1)) ∧
      fdmaMaxServiceLatency net (alg.schedule (n + 1)) ≤
        fdmaMaxServiceLatency net (alg.schedule n) := by
  set s := alg.schedule n
  set sNext := alg.schedule (n + 1)
  have htPrev : ∀ k, fdmaTotalLatency net s k ≤ fdmaMaxServiceLatency net s :=
    fun k ↦ fdmaTotalLatency_le_fdmaMaxServiceLatency net s k
  rw [isFdmaFeasible_def] at hn
  rcases hn with ⟨hb0, hbsum0, hfL0, hp0, hR0, hE0, hfS_sum0, hfS_pos0⟩
  have hEl0 : ∀ k, localEnergy net s.fL k < net.userMaxEnergy k :=
    fun k ↦ fdma_localEnergy_lt_userMaxEnergy net (fun j ↦ (hp0 j).1) hR0 hE0 k
  have hfeas_pw0 :
      IsFdmaPowerBwFeasible net s.fL s.fS s.cfg s.b s.p (fdmaMaxServiceLatency net s) := by
    rw [← fdmaPowerBwSubproblem_equiv net s.fL s.fS s.cfg s.b s.p _ hEl0]
    refine ⟨hb0, hbsum0, hp0, hR0, fun k ↦ ?_, hE0⟩
    have htk := htPrev k
    rw [fdmaTotalLatency_def] at htk
    exact htk
  obtain ⟨t1, hpOpt⟩ := alg.powerBw_step n
  rw [isOptimalFdmaPowerBwStep_def] at hpOpt
  have ht1_le : t1 ≤ fdmaMaxServiceLatency net s := hpOpt.2 s.b s.p _ hfeas_pw0
  have hfeas1 := hpOpt.1
  rw [isFdmaPowerBwFeasible_def] at hfeas1
  rcases hfeas1 with ⟨hb1, hbsum1, hp1, hR1, hdt1, hT1, hEl1, hE1⟩
  have hfeas_cfg0 : IsFdmaBeamformingConfigFeasible net s.fL sNext.b sNext.p s.fS s.cfg t1 :=
    ⟨hR1, hdt1, hT1, hEl1, hE1⟩
  obtain ⟨t2, hcfgImp⟩ := alg.beam_step n
  rw [isImprovingFdmaBeamformingStep_def] at hcfgImp
  have ht2_le : t2 ≤ t1 := hcfgImp.2 t1 hfeas_cfg0
  have hfeas2 := hcfgImp.1
  rw [isFdmaBeamformingConfigFeasible_def] at hfeas2
  rcases hfeas2 with ⟨hR2, hdt2, hT2, hEl2, hE2⟩
  have hEng2 :
      ∀ k, net.switchedCap * net.workload k * s.fL k ^ 2 +
        net.pixelBits * sNext.p k * net.modelSize k ^ 2 /
          fdmaRate net (sNext.b k) (sNext.p k) sNext.cfg k ≤ net.userMaxEnergy k := by
    intro k
    have hdE : 0 < net.userMaxEnergy k - localEnergy net s.fL k := sub_pos.mpr (hEl2 k)
    have hk := (div_le_iff₀ hdE).mp (hE2 k)
    have hdiv :
        net.pixelBits * sNext.p k * net.modelSize k ^ 2 /
            fdmaRate net (sNext.b k) (sNext.p k) sNext.cfg k ≤
          net.userMaxEnergy k - localEnergy net s.fL k :=
      (div_le_iff₀ (hR2 k)).mpr (by linarith)
    rw [localEnergy_def] at hdiv
    linarith
  have hE_rem :
      ∀ k, net.pixelBits * sNext.p k * net.modelSize k ^ 2 /
          fdmaRate net (sNext.b k) (sNext.p k) sNext.cfg k < net.userMaxEnergy k := by
    intro k
    have hl_pos : 0 < net.switchedCap * net.workload k * s.fL k ^ 2 :=
      mul_pos (mul_pos net.switchedCap_pos (net.workload_pos k)) (sq_pos_of_pos (hfL0 k).1)
    linarith [hEng2 k]
  have hfL_next_eq := alg.freq_step n
  have hfL_pos3 : ∀ k, 0 < sNext.fL k := by
    intro k
    change 0 < (alg.schedule (n + 1)).fL k
    rw [hfL_next_eq]
    exact fdmaOptimalLocalFreq_pos net sNext.b sNext.p sNext.cfg k (hE_rem k)
  have hfL_le3 : ∀ k, sNext.fL k ≤ net.userMaxFreq k := by
    intro k
    change (alg.schedule (n + 1)).fL k ≤ net.userMaxFreq k
    rw [hfL_next_eq]
    exact fdmaOptimalLocalFreq_le_userMaxFreq net sNext.b sNext.p sNext.cfg k
  have hEng3 :
      ∀ k, localEnergy net sNext.fL k +
        net.pixelBits * sNext.p k * net.modelSize k ^ 2 /
          fdmaRate net (sNext.b k) (sNext.p k) sNext.cfg k ≤ net.userMaxEnergy k := by
    intro k
    have hpos := (hfL_pos3 k).le
    have hle := (localFreq_energy_le_iff net hpos (hE_rem k).le).mpr (by
      change (alg.schedule (n + 1)).fL k ≤ _
      rw [hfL_next_eq, fdmaOptimalLocalFreq_def]
      exact min_le_left _ _)
    rw [localEnergy_def]
    linarith
  let tC : Fin K → ℝ :=
    fun k ↦ net.pixelBits * net.modelSize k ^ 2 / fdmaRate net (sNext.b k) (sNext.p k) sNext.cfg k
  have ht2_lat : ∀ k, localLatency net sNext.fL k + tC k + edgeLatency net s.fS k ≤ t2 := by
    intro k
    have hlat2 : localLatency net s.fL k + tC k + edgeLatency net s.fS k ≤ t2 := by
      have hdt2' : 0 < t2 - localLatency net s.fL k - edgeLatency net s.fS k := by
        linarith [hdt2 k]
      have hk := (div_le_iff₀ hdt2').mp (hT2 k)
      have hdiv : tC k ≤ t2 - localLatency net s.fL k - edgeLatency net s.fS k :=
        (div_le_iff₀ (hR2 k)).mpr (by linarith)
      linarith
    have hmin :=
      fdmaOptimalLocalFreq_minimizes_userLatency net sNext.b sNext.p sNext.cfg hEng2 hfL0 tC
        (edgeLatency net s.fS) k
    have hfL_min : localLatency net sNext.fL k + tC k + edgeLatency net s.fS k ≤
        localLatency net s.fL k + tC k + edgeLatency net s.fS k := by
      change localLatency net (alg.schedule (n + 1)).fL k + tC k + edgeLatency net s.fS k ≤ _
      rw [hfL_next_eq]
      exact hmin
    exact hfL_min.trans hlat2
  have hbs_init : IsBsSubproblemFeasible net (localLatency net sNext.fL) tC s.fS t2 :=
    ⟨ht2_lat, hfS_sum0, hfS_pos0⟩
  obtain ⟨t4, hbsOpt⟩ := alg.bs_step n
  rw [isOptimalBsStep_def] at hbsOpt
  have ht4_le : t4 ≤ t2 := hbsOpt.2 s.fS t2 hbs_init
  have hfeas4 := hbsOpt.1
  rw [isBsSubproblemFeasible_def] at hfeas4
  rcases hfeas4 with ⟨ht4_lat, hfS_sum4, hfS_pos4⟩
  refine ⟨?_, ?_⟩
  · rw [isFdmaFeasible_def]
    exact ⟨hb1, hbsum1, fun k ↦ ⟨hfL_pos3 k, hfL_le3 k⟩, hp1, hR2, hEng3, hfS_sum4, hfS_pos4⟩
  · have hmax_le : fdmaMaxServiceLatency net sNext ≤ t4 := by
      refine (fdmaMaxServiceLatency_le_iff net sNext).mpr fun k ↦ ?_
      rw [fdmaTotalLatency_def]
      exact ht4_lat k
    exact hmax_le.trans (ht4_le.trans (ht2_le.trans ht1_le))

/-- Every iterate `alg.schedule n` of an `Algorithm3Iterate` trajectory remains feasible for
`IsFdmaFeasible net` for all `n : ℕ`. -/
theorem algorithm3_schedule_feasible [NeZero K] (alg : Algorithm3Iterate K N net) (n : ℕ) :
    IsFdmaFeasible net (alg.schedule n) := by
  induction n with
  | zero => exact alg.init_feasible
  | succ n ih => exact (algorithm3_latency_step net alg n ih).1

/-- Monotone non-increasing descent of the worst-case FDMA service latency
`n ↦ fdmaMaxServiceLatency net (alg.schedule n)` along any `Algorithm3Iterate` trajectory. -/
theorem algorithm3_latency_antitone [NeZero K] (alg : Algorithm3Iterate K N net) :
    Antitone (fun n ↦ fdmaMaxServiceLatency net (alg.schedule n)) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  exact (algorithm3_latency_step net alg n (algorithm3_schedule_feasible net alg n)).2

/-- Boundedness below of the worst-case FDMA service latency sequence along an `Algorithm3Iterate`
trajectory by `w_0 / f_{0,max}`. -/
theorem algorithm3_latency_bddBelow [NeZero K] (alg : Algorithm3Iterate K N net) :
    BddBelow (Set.range (fun n ↦ fdmaMaxServiceLatency net (alg.schedule n))) := by
  refine ⟨net.workload 0 / net.userMaxFreq 0, ?_⟩
  rintro _ ⟨n, rfl⟩
  have hn := algorithm3_schedule_feasible net alg n
  have hf0_pos : 0 < (alg.schedule n).fL 0 := (hn.2.2.1 0).1
  have hf0_le : (alg.schedule n).fL 0 ≤ net.userMaxFreq 0 := (hn.2.2.1 0).2
  have hloc_le : net.workload 0 / net.userMaxFreq 0 ≤ localLatency net (alg.schedule n).fL 0 := by
    rw [localLatency_def]
    exact div_le_div_of_nonneg_left (net.workload_pos 0).le hf0_pos hf0_le
  have hcomm_pos : 0 < net.pixelBits * net.modelSize 0 ^ 2 /
      fdmaRate net ((alg.schedule n).b 0) ((alg.schedule n).p 0) (alg.schedule n).cfg 0 :=
    div_pos (mul_pos net.pixelBits_pos (sq_pos_of_pos (net.modelSize_pos 0))) (hn.2.2.2.2.1 0)
  have hedge_pos : 0 < edgeLatency net (alg.schedule n).fS 0 := by
    rw [edgeLatency_def]
    exact div_pos
      (mul_pos (mul_pos net.pixelBits_pos (sq_pos_of_pos (net.modelSize_pos 0)))
        (net.cyclesPerBit_pos 0))
      (hn.2.2.2.2.2.2.2 0)
  have htot_le := fdmaTotalLatency_le_fdmaMaxServiceLatency net (alg.schedule n) 0
  rw [fdmaTotalLatency_def] at htot_le
  linarith

/-- Infimal convergence of the worst-case FDMA service latency sequence along an `Algorithm3Iterate`
trajectory: for any nonempty user population `[NeZero K]`, the sequence converges to its infimum as
`n → ∞`. -/
theorem algorithm3_latency_tendsto [NeZero K] (alg : Algorithm3Iterate K N net) :
    Filter.Tendsto (fun n ↦ fdmaMaxServiceLatency net (alg.schedule n)) Filter.atTop
      (nhds (⨅ n, fdmaMaxServiceLatency net (alg.schedule n))) :=
  tendsto_atTop_ciInf (algorithm3_latency_antitone net alg)
    (algorithm3_latency_bddBelow net alg)

/-- Interior-point operation count `(2K + 1)^2 (7K + 2) √(5K + 1) ln(1 / ε₄)` for the convex
joint FDMA transmit power and bandwidth allocation subproblem with `2K + 1` variables and `5K + 1`
constraints. -/
noncomputable def fdmaPowerBwIpmComplexity (K : ℕ) (ε₄ : ℝ) : ℝ :=
  ((2 : ℝ) * K + 1) ^ 2 * (7 * K + 2) * Real.sqrt (5 * K + 1) * Real.log (1 / ε₄)

lemma fdmaPowerBwIpmComplexity_def (K : ℕ) (ε₄ : ℝ) :
    fdmaPowerBwIpmComplexity K ε₄ =
      ((2 : ℝ) * K + 1) ^ 2 * (7 * K + 2) * Real.sqrt (5 * K + 1) * Real.log (1 / ε₄) :=
  rfl

/-- Total FDMA alternating optimization operation count over `N₃` outer iterations and `N₁` inner
beamforming iterations. -/
noncomputable def algorithm3Complexity (N₃ N₁ K N : ℕ) (ε₄ ε₂ ε₃ : ℝ) : ℝ :=
  (N₃ : ℝ) * (fdmaPowerBwIpmComplexity K ε₄ + algorithm1Complexity N₁ K N ε₂ +
    bsAllocIpmComplexity K ε₃ + K)

lemma algorithm3Complexity_def (N₃ N₁ K N : ℕ) (ε₄ ε₂ ε₃ : ℝ) :
    algorithm3Complexity N₃ N₁ K N ε₄ ε₂ ε₃ =
      (N₃ : ℝ) * (fdmaPowerBwIpmComplexity K ε₄ + algorithm1Complexity N₁ K N ε₂ +
        bsAllocIpmComplexity K ε₃ + K) :=
  rfl

/-- Exact step-by-step additive decomposition of `algorithm3Complexity` across its power-bandwidth,
beamforming, local frequency, and base-station computation steps. -/
theorem algorithm3Complexity_eq_sum_steps (N₃ N₁ K N : ℕ) (ε₄ ε₂ ε₃ : ℝ) :
    algorithm3Complexity N₃ N₁ K N ε₄ ε₂ ε₃ =
      (N₃ : ℝ) * (fdmaPowerBwIpmComplexity K ε₄ + N₁ * algorithm1PerIterComplexity K N ε₂ +
        localFreqClosedFormComplexity K + bsAllocIpmComplexity K ε₃) := by
  rw [algorithm3Complexity_def, algorithm1Complexity_def, localFreqClosedFormComplexity_def]
  ring

/-- Strict positivity of `algorithm3Complexity` for nonempty user sets, positive iteration counts
`N₁, N₃ > 0`, and interior-point tolerances `0 < ε₄, ε₂, ε₃ < 1`. -/
theorem algorithm3Complexity_pos {N₃ N₁ K N : ℕ} [NeZero K]
    (hN₁ : 0 < N₁) (hN₃ : 0 < N₃) {ε₄ ε₂ ε₃ : ℝ}
    (hε₄ : 0 < ε₄ ∧ ε₄ < 1) (hε₂ : 0 < ε₂ ∧ ε₂ < 1) (hε₃ : 0 < ε₃ ∧ ε₃ < 1) :
    0 < algorithm3Complexity N₃ N₁ K N ε₄ ε₂ ε₃ := by
  rw [algorithm3Complexity_def, fdmaPowerBwIpmComplexity_def, algorithm1Complexity_def,
    algorithm1PerIterComplexity_def, bsAllocIpmComplexity_def]
  have hK : (0 : ℝ) < K := Nat.cast_pos.mpr (NeZero.pos K)
  have hN₁' : (0 : ℝ) < N₁ := Nat.cast_pos.mpr hN₁
  have hN₃' : (0 : ℝ) < N₃ := Nat.cast_pos.mpr hN₃
  have hl₄ : 0 < Real.log (1 / ε₄) := Real.log_pos ((one_lt_div hε₄.1).mpr hε₄.2)
  have hl₂ : 0 < Real.log (1 / ε₂) := Real.log_pos ((one_lt_div hε₂.1).mpr hε₂.2)
  have hl₃ : 0 < Real.log (1 / ε₃) := Real.log_pos ((one_lt_div hε₃.1).mpr hε₃.2)
  have h1 :
      0 < ((2 : ℝ) * K + 1) ^ 2 * (7 * K + 2) * Real.sqrt (5 * K + 1) * Real.log (1 / ε₄) :=
    mul_pos (mul_pos (mul_pos (sq_pos_of_pos (by positivity)) (by positivity))
      (Real.sqrt_pos.mpr (by positivity))) hl₄
  have h2 :
      0 < (N₁ : ℝ) * ((2 * ((N : ℝ) + 1) ^ 2 + 5 * N + 2 * K + 5) *
        (2 * ((N : ℝ) + 1) ^ 2 + 1) ^ 2 * Real.sqrt (5 * N + 2 * K + 4) *
        Real.log (1 / ε₂)) :=
    mul_pos hN₁' (mul_pos (mul_pos (mul_pos (by positivity) (sq_pos_of_pos (by positivity)))
      (Real.sqrt_pos.mpr (by positivity))) hl₂)
  have h3 :
      0 < (3 * (K : ℝ) + 2) * ((K : ℝ) + 1) ^ 2 * Real.sqrt (2 * K + 1) * Real.log (1 / ε₃) :=
    mul_pos (mul_pos (mul_pos (by linarith) (sq_pos_of_pos (by linarith)))
      (Real.sqrt_pos.mpr (by positivity))) hl₃
  exact mul_pos hN₃' (by linarith)

private lemma fdmaPowerBwIpmComplexity_poly_bound (K N : ℕ) {ε₄ : ℝ} (hε₄ : 0 < ε₄ ∧ ε₄ < 1) :
    fdmaPowerBwIpmComplexity K ε₄ ≤ 84 * Real.log (1 / ε₄) * ((K : ℝ) + N + 1) ^ 7 := by
  let S : ℝ := (K : ℝ) + N + 1
  have hS1 : 1 ≤ S := by
    change 1 ≤ (K : ℝ) + N + 1
    linarith [Nat.cast_nonneg (α := ℝ) K, Nat.cast_nonneg (α := ℝ) N]
  have hl₄ : 0 < Real.log (1 / ε₄) := Real.log_pos ((one_lt_div hε₄.1).mpr hε₄.2)
  rw [fdmaPowerBwIpmComplexity_def]
  have ha : ((2 : ℝ) * K + 1) ^ 2 ≤ 4 * S ^ 2 := by
    have hle : (2 : ℝ) * K + 1 ≤ 2 * S := by
      change (2 : ℝ) * K + 1 ≤ 2 * ((K : ℝ) + N + 1)
      linarith [Nat.cast_nonneg (α := ℝ) N]
    calc
      ((2 : ℝ) * K + 1) ^ 2 ≤ (2 * S) ^ 2 := pow_le_pow_left₀ (by positivity) hle 2
      _ = 4 * S ^ 2 := by ring
  have hb : (7 : ℝ) * K + 2 ≤ 7 * S := by
    change (7 : ℝ) * K + 2 ≤ 7 * ((K : ℝ) + N + 1)
    linarith [Nat.cast_nonneg (α := ℝ) N]
  have hc : Real.sqrt (5 * (K : ℝ) + 1) ≤ 3 * S := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hlin : 5 * (K : ℝ) + 1 ≤ 5 * S := by
      change 5 * (K : ℝ) + 1 ≤ 5 * ((K : ℝ) + N + 1)
      linarith [Nat.cast_nonneg (α := ℝ) N]
    nlinarith
  have hab12 : ((2 : ℝ) * K + 1) ^ 2 * (7 * (K : ℝ) + 2) ≤ (4 * S ^ 2) * (7 * S) :=
    mul_le_mul ha hb (by positivity) (by positivity)
  have hpow :
      ((2 : ℝ) * K + 1) ^ 2 * (7 * (K : ℝ) + 2) * Real.sqrt (5 * (K : ℝ) + 1) ≤ 84 * S ^ 4 := by
    calc
      (((2 : ℝ) * K + 1) ^ 2 * (7 * (K : ℝ) + 2)) * Real.sqrt (5 * (K : ℝ) + 1)
        ≤ ((4 * S ^ 2) * (7 * S)) * (3 * S) :=
          mul_le_mul hab12 hc (Real.sqrt_nonneg _) (by positivity)
      _ = 84 * S ^ 4 := by ring
  have hS47 : S ^ 4 ≤ S ^ 7 := pow_le_pow_right₀ hS1 (by norm_num)
  have h4 :
      ((2 : ℝ) * K + 1) ^ 2 * (7 * (K : ℝ) + 2) * Real.sqrt (5 * (K : ℝ) + 1) ≤ 84 * S ^ 7 := by
    linarith
  calc
    ((2 : ℝ) * K + 1) ^ 2 * (7 * K + 2) * Real.sqrt (5 * K + 1) * Real.log (1 / ε₄)
      ≤ (84 * S ^ 7) * Real.log (1 / ε₄) := mul_le_mul_of_nonneg_right h4 hl₄.le
    _ = 84 * Real.log (1 / ε₄) * S ^ 7 := by ring

/-- Degree-7 polynomial upper bound on `algorithm3Complexity` in `(K + N + 1)^7` for any
iteration counts `(N₃, N₁)` and tolerances `0 < ε₄, ε₂, ε₃ < 1`. -/
theorem algorithm3Complexity_poly_bound (N₃ N₁ K N : ℕ) {ε₄ ε₂ ε₃ : ℝ}
    (hε₄ : 0 < ε₄ ∧ ε₄ < 1) (hε₂ : 0 < ε₂ ∧ ε₂ < 1) (hε₃ : 0 < ε₃ ∧ ε₃ < 1) :
    algorithm3Complexity N₃ N₁ K N ε₄ ε₂ ε₃ ≤
      (N₃ : ℝ) * (84 * Real.log (1 / ε₄) + 189 * (N₁ : ℝ) * Real.log (1 / ε₂) +
        9 * Real.log (1 / ε₃) + 1) * ((K : ℝ) + N + 1) ^ 7 := by
  let S : ℝ := (K : ℝ) + N + 1
  have hS1 : 1 ≤ S := by
    change 1 ≤ (K : ℝ) + N + 1
    linarith [Nat.cast_nonneg (α := ℝ) K, Nat.cast_nonneg (α := ℝ) N]
  have hK_le : (K : ℝ) ≤ S := by
    change (K : ℝ) ≤ (K : ℝ) + N + 1
    linarith [Nat.cast_nonneg (α := ℝ) N]
  have hp4 := fdmaPowerBwIpmComplexity_poly_bound K N hε₄
  have h2_bound := algorithm1Complexity_poly_bound N₁ K N hε₂
  have h3_bound := bsAllocIpmComplexity_poly_bound K N hε₃
  have hS17 : (K : ℝ) ≤ S ^ 7 := by
    have h17 : S ≤ S ^ 7 := by
      calc
        S = S ^ 1 := (pow_one S).symm
        _ ≤ S ^ 7 := pow_le_pow_right₀ hS1 (by norm_num)
    exact hK_le.trans h17
  rw [algorithm3Complexity_def]
  have hN3_nn : (0 : ℝ) ≤ N₃ := Nat.cast_nonneg N₃
  have hsum :
      fdmaPowerBwIpmComplexity K ε₄ + algorithm1Complexity N₁ K N ε₂ +
          bsAllocIpmComplexity K ε₃ + (K : ℝ) ≤
        (84 * Real.log (1 / ε₄) + 189 * (N₁ : ℝ) * Real.log (1 / ε₂) +
          9 * Real.log (1 / ε₃) + 1) * S ^ 7 := by
    linarith
  calc
    (N₃ : ℝ) * (fdmaPowerBwIpmComplexity K ε₄ + algorithm1Complexity N₁ K N ε₂ +
        bsAllocIpmComplexity K ε₃ + (K : ℝ))
      ≤ (N₃ : ℝ) * ((84 * Real.log (1 / ε₄) + 189 * (N₁ : ℝ) * Real.log (1 / ε₂) +
          9 * Real.log (1 / ε₃) + 1) * S ^ 7) :=
        mul_le_mul_of_nonneg_left hsum hN3_nn
    _ = (N₃ : ℝ) * (84 * Real.log (1 / ε₄) + 189 * (N₁ : ℝ) * Real.log (1 / ε₂) +
          9 * Real.log (1 / ε₃) + 1) * S ^ 7 := by ring

end FdmaAlgorithm3

end Papers.arxiv_2602_17123

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milutin Obradovic, Nikola Tuneski,
   "First-order Schwartian derivative and some classes of univalent functions",
   arXiv:2606.03433, https://arxiv.org/abs/2606.03433. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_03433.Defs
public import Papers.arxiv_2606_03433.ProkhorovSzynal

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Analytic.OfScalars

/-!
# Section 2 (Theorems 1–3): Sharp Bounds for $\mathcal{R}(\alpha)$, $\mathcal{C}(\alpha)$,
and $\mathcal{G}(\alpha)$

Formalizes **Theorem 1** (`\label{th1}`, lines 197–243), **Theorem 2** (`\label{th2}`,
lines 248–288), and **Theorem 3** (`\label{th3}`, lines 290–329) of Milutin Obradović and Nikola
Tuneski, *First-order Schwartian derivative and some classes of univalent functions*
(`arXiv:2606.03433v1`), proved under standard Lean axioms:

- **Theorem 1** (`theorem_one_boundedTurning` and `theorem_one_boundedTurning_sharp`): for
  $f \in \mathcal{R}(\alpha)$ ($0 \le \alpha < 1$), derives Equation (5) for $a_2, a_3, a_4$ and
  proves $|S'_f(0)| \le 12(1 - \alpha)$, sharp for
  $f'(z) = \alpha + (1 - \alpha)\frac{1 + z^3}{1 - z^3}$.
- **Theorem 2** (`theorem_two_convex` and `theorem_two_convex_sharp`): for
  $f \in \mathcal{C}(\alpha)$ ($-\frac{1}{2} \le \alpha < 1$), derives Equations (6)–(7) and
  proves $|S'_f(0)| \le 4(1 - \alpha)$, sharp for
  $f(z) = \int_0^z (1 - t^3)^{-\frac{2}{3}(1 - \alpha)}\, dt$.
- **Theorem 3** (`theorem_three_ozaki` and `theorem_three_ozaki_sharp`): for
  $f \in \mathcal{G}(\alpha)$ ($0 < \alpha \le 1$), derives Equations (8)–(9) and proves
  $|S'_f(0)| \le \alpha^2 + 2\alpha$, sharp for
  $f(z) = \frac{1 - (1 - z)^{\alpha + 1}}{\alpha + 1}$.
-/

public section

namespace Papers.arxiv_2606_03433

open Complex Filter Metric Set Topology

/-! ### 1. Shared Cayley-transform and Taylor-coefficient helpers -/

private lemma taylorCoeffZero_mul_low {p q : ℂ → ℂ}
    (hp : DifferentiableOn ℂ p (Metric.ball 0 1))
    (hq : DifferentiableOn ℂ q (Metric.ball 0 1)) :
    taylorCoeffZero (fun z ↦ p z * q z) 1 =
        taylorCoeffZero p 0 * taylorCoeffZero q 1 +
          taylorCoeffZero p 1 * taylorCoeffZero q 0 ∧
      taylorCoeffZero (fun z ↦ p z * q z) 2 =
        taylorCoeffZero p 0 * taylorCoeffZero q 2 +
          taylorCoeffZero p 1 * taylorCoeffZero q 1 +
          taylorCoeffZero p 2 * taylorCoeffZero q 0 ∧
      taylorCoeffZero (fun z ↦ p z * q z) 3 =
        taylorCoeffZero p 0 * taylorCoeffZero q 3 +
          taylorCoeffZero p 1 * taylorCoeffZero q 2 +
          taylorCoeffZero p 2 * taylorCoeffZero q 1 +
          taylorCoeffZero p 3 * taylorCoeffZero q 0 := by
  have hp_sm : ContDiffAt ℂ (3 : ℕ) p 0 :=
    (hp.analyticAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).contDiffAt.of_le le_top
  have hq_sm : ContDiffAt ℂ (3 : ℕ) q 0 :=
    (hq.analyticAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).contDiffAt.of_le le_top
  have h1 : iteratedDeriv 1 (fun z ↦ p z * q z) 0 = p 0 * deriv q 0 + deriv p 0 * q 0 := by
    have hmul := iteratedDeriv_mul (n := 1) (hp_sm.of_le (by norm_num)) (hq_sm.of_le (by norm_num))
    rw [show (fun z ↦ p z * q z) = p * q from rfl, hmul]
    simp [Finset.sum_range_succ, iteratedDeriv_zero, iteratedDeriv_one]
  have h2 : iteratedDeriv 2 (fun z ↦ p z * q z) 0 =
      p 0 * iteratedDeriv 2 q 0 + 2 * deriv p 0 * deriv q 0 + iteratedDeriv 2 p 0 * q 0 := by
    have hmul := iteratedDeriv_mul (n := 2) (hp_sm.of_le (by norm_num)) (hq_sm.of_le (by norm_num))
    rw [show (fun z ↦ p z * q z) = p * q from rfl, hmul]
    simp [Finset.sum_range_succ, Nat.choose, iteratedDeriv_zero, iteratedDeriv_one]
  have h3 : iteratedDeriv 3 (fun z ↦ p z * q z) 0 =
      p 0 * iteratedDeriv 3 q 0 + 3 * deriv p 0 * iteratedDeriv 2 q 0 +
        3 * iteratedDeriv 2 p 0 * deriv q 0 + iteratedDeriv 3 p 0 * q 0 := by
    have hmul := iteratedDeriv_mul (n := 3) hp_sm hq_sm
    rw [show (fun z ↦ p z * q z) = p * q from rfl, hmul]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      iteratedDeriv_zero, iteratedDeriv_one, Nat.choose]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · simp only [taylorCoeffZero_def, iteratedDeriv_zero, iteratedDeriv_one, Nat.factorial]
    rw [← iteratedDeriv_one (f := fun z ↦ p z * q z), h1]
    push_cast
    ring
  · simp only [taylorCoeffZero_def, iteratedDeriv_zero, iteratedDeriv_one, Nat.factorial]
    rw [h2]
    push_cast
    ring
  · simp only [taylorCoeffZero_def, iteratedDeriv_zero, iteratedDeriv_one, Nat.factorial]
    rw [h3]
    push_cast
    ring

private lemma taylorCoeffZero_congr_ball {f g : ℂ → ℂ}
    (heq : Set.EqOn f g (Metric.ball 0 1)) (k : ℕ) :
    taylorCoeffZero f k = taylorCoeffZero g k := by
  have hloc : f =ᶠ[𝓝 (0 : ℂ)] g :=
    Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos)) heq
  rw [taylorCoeffZero_def, taylorCoeffZero_def, hloc.iteratedDeriv_eq k]

private lemma taylorCoeffZero_deriv_eq {f : ℂ → ℂ} (k : ℕ) :
    taylorCoeffZero (deriv f) k = ((k + 1 : ℕ) : ℂ) * taylorCoeffZero f (k + 1) := by
  simp only [taylorCoeffZero_def, ← iteratedDeriv_succ', Nat.factorial_succ, Nat.cast_mul]
  have hk : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  field_simp [hk]

private lemma taylorCoeffZero_const_add_mul {c d : ℂ} {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) {k : ℕ} (hk : 1 ≤ k) :
    taylorCoeffZero (fun z ↦ c + d * g z) k = d * taylorCoeffZero g k := by
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun m : ℕ ↦
        (if m = 0 then c + d * taylorCoeffZero g 0 else d * taylorCoeffZero g m) * z ^ m)
        (c + d * g z) := by
    intro z hz
    have hs := (hasSum_taylorCoeffZero_mul_pow hg hz).mul_left d
    have h0 : HasSum (fun m : ℕ ↦ (if m = 0 then c else 0) * z ^ m) c := by
      convert hasSum_ite_eq (0 : ℕ) c using 1
      ext m
      rcases m with _ | m
      · simp
      · simp
    have hadd := h0.add hs
    refine hadd.congr_fun fun m ↦ ?_
    rcases m with _ | m
    · simp
    · simp; ring
  have hk0 : k ≠ 0 := by omega
  simpa [hk0] using taylorCoeffZero_eq_of_hasSum_on_ball hsum k

private lemma taylorCoeffZero_deriv_mul_id {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (k : ℕ) :
    taylorCoeffZero (deriv (fun z ↦ z * deriv f z)) k =
      ((k + 1 : ℕ) : ℂ) ^ 2 * taylorCoeffZero f (k + 1) := by
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun m : ℕ ↦ ((m : ℂ) * taylorCoeffZero f m) * z ^ m) (z * deriv f z) := by
    intro z hz
    have hd_diff : DifferentiableOn ℂ (deriv f) (Metric.ball 0 1) := hf.deriv isOpen_ball
    have hs := (hasSum_taylorCoeffZero_mul_pow hd_diff hz).mul_left z
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
    refine hs.congr_fun fun m ↦ ?_
    rw [taylorCoeffZero_deriv_eq m, pow_succ']
    ring
  have hmul : taylorCoeffZero (fun z ↦ z * deriv f z) (k + 1) =
      ((k + 1 : ℕ) : ℂ) * taylorCoeffZero f (k + 1) :=
    taylorCoeffZero_eq_of_hasSum_on_ball hsum (k + 1)
  rw [taylorCoeffZero_deriv_eq k, hmul]
  ring

private lemma isSchwarzMap_cayleySchwarzMap {p : ℂ → ℂ} (hp : IsNormalizedCaratheodory p) :
    IsSchwarzMap (cayleySchwarzMap p) := by
  obtain ⟨hdiff, h0, hle, _⟩ := hp.cayleySchwarzMap_spec
  refine isSchwarzMap_iff.mpr ⟨hdiff, fun z hz ↦ ?_, h0⟩
  rw [mem_ball_zero_iff] at hz ⊢
  exact lt_of_le_of_lt (hle z (mem_ball_zero_iff.mpr hz)) hz

private lemma taylorCoeffZero_caratheodory_eq_schwarz {p : ℂ → ℂ}
    (hp : IsNormalizedCaratheodory p) :
    let ω := cayleySchwarzMap p
    taylorCoeffZero p 1 = 2 * taylorCoeffZero ω 1 ∧
      taylorCoeffZero p 2 = 2 * (taylorCoeffZero ω 2 + (taylorCoeffZero ω 1) ^ 2) ∧
      taylorCoeffZero p 3 =
        2 * (taylorCoeffZero ω 3 + 2 * taylorCoeffZero ω 1 * taylorCoeffZero ω 2 +
          (taylorCoeffZero ω 1) ^ 3) := by
  dsimp only
  set ω := cayleySchwarzMap p
  obtain ⟨hω_diff, hω0, hω_le, hp_eq⟩ := hp.cayleySchwarzMap_spec
  have hp_diff : DifferentiableOn ℂ p (Metric.ball 0 1) :=
    (isCaratheodoryOnDisc_iff.mp (isNormalizedCaratheodory_iff.mp hp).1).1
  have h1m_diff : DifferentiableOn ℂ (fun z ↦ 1 - ω z) (Metric.ball 0 1) :=
    (differentiableOn_const 1).sub hω_diff
  have hrel : Set.EqOn (fun z ↦ (1 - ω z) * p z) (fun z ↦ 1 + ω z) (Metric.ball 0 1) := by
    intro z hz
    dsimp only
    have hne : 1 - ω z ≠ 0 := by
      intro h0
      have h1 : ω z = 1 := by linear_combination -h0
      have hlt : ‖ω z‖ < 1 := lt_of_le_of_lt (hω_le z hz) (mem_ball_zero_iff.mp hz)
      rw [h1, norm_one] at hlt
      linarith
    rw [hp_eq z hz, mul_div_cancel₀ _ hne]
  have hsub_c : ∀ k : ℕ, 1 ≤ k →
      taylorCoeffZero (fun z ↦ 1 - ω z) k = -taylorCoeffZero ω k := by
    intro k hk
    have hfun : (fun z ↦ (1 : ℂ) - ω z) = fun z ↦ (1 : ℂ) + (-1 : ℂ) * ω z := by
      ext z; ring
    rw [hfun, taylorCoeffZero_const_add_mul hω_diff hk]
    ring
  have hadd_c : ∀ k : ℕ, 1 ≤ k →
      taylorCoeffZero (fun z ↦ 1 + ω z) k = taylorCoeffZero ω k := by
    intro k hk
    have hfun : (fun z ↦ (1 : ℂ) + ω z) = fun z ↦ (1 : ℂ) + (1 : ℂ) * ω z := by
      ext z; ring
    rw [hfun, taylorCoeffZero_const_add_mul hω_diff hk, one_mul]
  have h1m0 : taylorCoeffZero (fun z ↦ 1 - ω z) 0 = 1 := by
    rw [taylorCoeffZero_zero]; dsimp [ω]; rw [hω0, sub_zero]
  have hp0 : taylorCoeffZero p 0 = 1 := by
    simp [taylorCoeffZero_zero, (isNormalizedCaratheodory_iff.mp hp).2]
  have ⟨hm1, hm2, hm3⟩ := taylorCoeffZero_mul_low h1m_diff hp_diff
  rw [taylorCoeffZero_congr_ball hrel 1, hadd_c 1 (by omega), h1m0, hp0,
    hsub_c 1 (by omega)] at hm1
  rw [taylorCoeffZero_congr_ball hrel 2, hadd_c 2 (by omega), h1m0, hp0,
    hsub_c 1 (by omega), hsub_c 2 (by omega)] at hm2
  rw [taylorCoeffZero_congr_ball hrel 3, hadd_c 3 (by omega), h1m0, hp0,
    hsub_c 1 (by omega), hsub_c 2 (by omega), hsub_c 3 (by omega)] at hm3
  have hp1 : taylorCoeffZero p 1 = 2 * taylorCoeffZero ω 1 := by linear_combination -hm1
  have hp2 : taylorCoeffZero p 2 = 2 * (taylorCoeffZero ω 2 + (taylorCoeffZero ω 1) ^ 2) := by
    rw [hp1] at hm2; linear_combination -hm2
  have hp3 : taylorCoeffZero p 3 =
      2 * (taylorCoeffZero ω 3 + 2 * taylorCoeffZero ω 1 * taylorCoeffZero ω 2 +
        (taylorCoeffZero ω 1) ^ 3) := by
    rw [hp1, hp2] at hm3; linear_combination -hm3
  exact ⟨hp1, hp2, hp3⟩

private lemma coeffs_of_log_deriv_caratheodory {f p : ℂ → ℂ} {t : ℝ}
    (hf : IsNormalizedAnalytic f) (hp : IsNormalizedCaratheodory p)
    (heq : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      deriv (fun w ↦ w * deriv f w) z = (1 + (t : ℂ) * (p z - 1)) * deriv f z) :
    let ω := cayleySchwarzMap p
    let c₁ := taylorCoeffZero ω 1
    let c₂ := taylorCoeffZero ω 2
    let c₃ := taylorCoeffZero ω 3
    taylorCoeffZero f 2 = (t : ℂ) * c₁ ∧
      taylorCoeffZero f 3 = ((t : ℂ) / 3) * (c₂ + (1 + 2 * (t : ℂ)) * c₁ ^ 2) ∧
      taylorCoeffZero f 4 =
        ((t : ℂ) / 6) *
          (c₃ + (2 + 3 * (t : ℂ)) * c₁ * c₂ +
            (1 + 3 * (t : ℂ) + 2 * (t : ℂ) ^ 2) * c₁ ^ 3) ∧
      deriv (TauCeti.schwarzian f) 0 =
        4 * (t : ℂ) * (c₃ + (2 - (t : ℂ)) * c₁ * c₂ + (1 - (t : ℂ)) * c₁ ^ 3) := by
  dsimp only
  set ω := cayleySchwarzMap p
  set q : ℂ → ℂ := fun z ↦ 1 + (t : ℂ) * (p z - 1)
  have hp_diff : DifferentiableOn ℂ p (Metric.ball 0 1) :=
    (isCaratheodoryOnDisc_iff.mp (isNormalizedCaratheodory_iff.mp hp).1).1
  have hq_diff : DifferentiableOn ℂ q (Metric.ball 0 1) :=
    (differentiableOn_const 1).add
      ((differentiableOn_const (t : ℂ)).mul (hp_diff.sub (differentiableOn_const 1)))
  have hfd_diff : DifferentiableOn ℂ (deriv f) (Metric.ball 0 1) :=
    hf.differentiableOn.deriv isOpen_ball
  have hq0 : taylorCoeffZero q 0 = 1 := by
    simp [q, taylorCoeffZero_zero, (isNormalizedCaratheodory_iff.mp hp).2]
  have hq_k : ∀ k : ℕ, 1 ≤ k → taylorCoeffZero q k = (t : ℂ) * taylorCoeffZero p k := by
    intro k hk
    have hq_eq : q = fun z ↦ (1 - (t : ℂ)) + (t : ℂ) * p z := by
      ext z; dsimp [q]; ring
    rw [hq_eq, taylorCoeffZero_const_add_mul hp_diff hk]
  have ⟨hp1, hp2, hp3⟩ := taylorCoeffZero_caratheodory_eq_schwarz hp
  have hfd0 : taylorCoeffZero (deriv f) 0 = 1 := by
    rw [taylorCoeffZero_zero, hf.deriv_zero]
  have ⟨hm1, hm2, hm3⟩ := taylorCoeffZero_mul_low hq_diff hfd_diff
  rw [← taylorCoeffZero_congr_ball heq 1, taylorCoeffZero_deriv_mul_id hf.differentiableOn 1,
    hq0, hfd0, hq_k 1 (by omega), taylorCoeffZero_deriv_eq 1, hp1] at hm1
  rw [← taylorCoeffZero_congr_ball heq 2, taylorCoeffZero_deriv_mul_id hf.differentiableOn 2,
    hq0, hfd0, hq_k 1 (by omega), hq_k 2 (by omega),
    taylorCoeffZero_deriv_eq 1, taylorCoeffZero_deriv_eq 2, hp1, hp2] at hm2
  rw [← taylorCoeffZero_congr_ball heq 3, taylorCoeffZero_deriv_mul_id hf.differentiableOn 3,
    hq0, hfd0, hq_k 1 (by omega), hq_k 2 (by omega), hq_k 3 (by omega),
    taylorCoeffZero_deriv_eq 1, taylorCoeffZero_deriv_eq 2, taylorCoeffZero_deriv_eq 3,
    hp1, hp2, hp3] at hm3
  push_cast at hm1 hm2 hm3
  have ha2 : taylorCoeffZero f 2 = (t : ℂ) * taylorCoeffZero ω 1 := by
    linear_combination hm1 / 2
  have ha3 : taylorCoeffZero f 3 =
      ((t : ℂ) / 3) * (taylorCoeffZero ω 2 + (1 + 2 * (t : ℂ)) * (taylorCoeffZero ω 1) ^ 2) := by
    rw [ha2] at hm2
    linear_combination hm2 / 6
  have ha4 : taylorCoeffZero f 4 =
      ((t : ℂ) / 6) *
        (taylorCoeffZero ω 3 + (2 + 3 * (t : ℂ)) * taylorCoeffZero ω 1 * taylorCoeffZero ω 2 +
          (1 + 3 * (t : ℂ) + 2 * (t : ℂ) ^ 2) * (taylorCoeffZero ω 1) ^ 3) := by
    rw [ha2, ha3] at hm3
    linear_combination hm3 / 12
  refine ⟨ha2, ha3, ha4, ?_⟩
  rw [deriv_schwarzian_zero_of_isNormalizedAnalytic hf, ha2, ha3, ha4]
  ring

/-! ### 2. Termwise power-series primitive on the unit disc (for sharpness witnesses) -/

private noncomputable def discPrimitive (g : ℂ → ℂ) (z : ℂ) : ℂ :=
  FormalMultilinearSeries.ofScalarsSum (E := ℂ)
    (fun n ↦ if n = 0 then 0 else taylorCoeffZero g (n - 1) / (n : ℂ)) z

private lemma discPrimitive_spec {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) :
    DifferentiableOn ℂ (discPrimitive g) (Metric.ball 0 1) ∧
      discPrimitive g 0 = 0 ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv (discPrimitive g) z = g z := by
  let c : ℕ → ℂ := fun n ↦ if n = 0 then 0 else taylorCoeffZero g (n - 1) / (n : ℂ)
  let p := FormalMultilinearSeries.ofScalars ℂ c
  have hp_rad : (1 : ENNReal) ≤ p.radius := by
    refine le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_
    obtain ⟨r₀, rfl⟩ : ∃ r₀ : NNReal, (r₀ : ENNReal) = r :=
      ⟨r.toNNReal, ENNReal.coe_toNNReal (ne_top_of_lt hr)⟩
    have hr₀_lt : (r₀ : ℝ) < 1 := by exact_mod_cast hr
    have hr₀_norm : ‖((r₀ : ℝ) : ℂ)‖ = (r₀ : ℝ) := by simp
    have hmem : ((r₀ : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, hr₀_norm]
      exact hr₀_lt
    have hsum := hasSum_taylorCoeffZero_mul_pow hg hmem
    have htend : Tendsto (fun n : ℕ ↦ ‖taylorCoeffZero g n * ((r₀ : ℝ) : ℂ) ^ n‖) atTop (𝓝 0) := by
      simpa using hsum.summable.tendsto_atTop_zero.norm
    obtain ⟨C₀, hC₀⟩ := (Metric.isBounded_range_of_tendsto _ htend).subset_closedBall (0 : ℝ)
    let C : ℝ := max C₀ 0
    have hbound : ∀ n : ℕ, ‖p n‖ * (r₀ : ℝ) ^ n ≤ C := by
      intro n
      have hpn : ‖p n‖ = ‖c n‖ := by simp [p]
      rw [hpn]
      rcases n with _ | k
      · simp [c, C]
      · have hck : ‖c (k + 1)‖ ≤ ‖taylorCoeffZero g k‖ := by
          simp only [c, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, norm_div,
            Complex.norm_natCast]
          exact div_le_self (norm_nonneg _) (by exact_mod_cast Nat.succ_pos k)
        have hmem_k : ‖taylorCoeffZero g k * ((r₀ : ℝ) : ℂ) ^ k‖ ∈ Metric.closedBall (0 : ℝ) C₀ :=
          hC₀ ⟨k, rfl⟩
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_of_nonneg (norm_nonneg _),
          norm_mul, norm_pow, hr₀_norm] at hmem_k
        have hr_pow : (r₀ : ℝ) ^ (k + 1) ≤ (r₀ : ℝ) ^ k := by
          rw [pow_succ]
          exact mul_le_of_le_one_right (pow_nonneg r₀.2 k) hr₀_lt.le
        calc ‖c (k + 1)‖ * (r₀ : ℝ) ^ (k + 1)
            ≤ ‖taylorCoeffZero g k‖ * (r₀ : ℝ) ^ (k + 1) :=
              mul_le_mul_of_nonneg_right hck (pow_nonneg r₀.2 _)
          _ ≤ ‖taylorCoeffZero g k‖ * (r₀ : ℝ) ^ k :=
              mul_le_mul_of_nonneg_left hr_pow (norm_nonneg _)
          _ ≤ C₀ := hmem_k
          _ ≤ C := le_max_left _ _
    exact p.le_radius_of_bound C hbound
  have hfp : HasFPowerSeriesOnBall (discPrimitive g) p 0 1 := by
    have hpos : (0 : ENNReal) < p.radius := lt_of_lt_of_le zero_lt_one hp_rad
    exact (p.hasFPowerSeriesOnBall hpos).mono zero_lt_one hp_rad
  have hlt_of_mem : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖z‖ₑ < (1 : ENNReal) := by
    intro z hz
    rw [← ENNReal.ofReal_one, ← ofReal_norm]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (mem_ball_zero_iff.mp hz)
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    have hmem : z ∈ Metric.eball (0 : ℂ) 1 := by
      simpa [Metric.mem_eball, edist_zero_right] using hlt_of_mem z hz
    exact (hfp.analyticAt_of_mem hmem).differentiableAt.differentiableWithinAt
  · have h0 := hfp.coeff_zero 1
    simpa [p, c, FormalMultilinearSeries.ofScalars] using h0.symm
  · intro z hz
    have hd := hfp.iteratedDeriv_eq_tsum_descFactorial_mul_pow (hlt_of_mem z hz) 1
    rw [iteratedDeriv_one] at hd
    rw [hd]
    have hsum := hasSum_taylorCoeffZero_mul_pow hg hz
    have hsum_shift : HasSum (fun k : ℕ ↦ (k.descFactorial 1 : ℂ) * c k * z ^ (k - 1)) (g z) := by
      rw [← hasSum_nat_add_iff' 1]
      have hterm0 : ∑ i ∈ Finset.range 1, (i.descFactorial 1 : ℂ) * c i * z ^ (i - 1) = 0 := by
        simp [c]
      rw [hterm0, sub_zero]
      refine hsum.congr_fun fun m ↦ ?_
      have hm : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      simp only [c, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.descFactorial_one]
      field_simp [hm]
    exact hsum_shift.tsum_eq

/-! ### 3. Theorem 1: Functions of bounded turning $\mathcal{R}(\alpha)$ -/

/-- **Equation (5)** (`\label{eq-5}`, `MONT-2026-3-v1.tex`, lines 211–217) and first-order
Schwarzian identity for $f \in \mathcal{R}(\alpha)$ ($0 \le \alpha < 1$). -/
theorem boundedTurning_coeffs_and_deriv_schwarzian {α : ℝ} (hα1 : α < 1) {f : ℂ → ℂ}
    (hf : IsBoundedTurningOfOrder α f) :
    let p : ℂ → ℂ := fun z ↦ (deriv f z - (α : ℂ)) / ((1 - α : ℝ) : ℂ)
    let ω := cayleySchwarzMap p
    IsSchwarzMap ω ∧
      taylorCoeffZero f 2 = ((1 - α : ℝ) : ℂ) * taylorCoeffZero ω 1 ∧
      taylorCoeffZero f 3 =
        ((2 / 3 : ℝ) : ℂ) * ((1 - α : ℝ) : ℂ) *
          (taylorCoeffZero ω 2 + (taylorCoeffZero ω 1) ^ 2) ∧
      taylorCoeffZero f 4 =
        ((1 / 2 : ℝ) : ℂ) * ((1 - α : ℝ) : ℂ) *
          (taylorCoeffZero ω 3 + 2 * taylorCoeffZero ω 1 * taylorCoeffZero ω 2 +
            (taylorCoeffZero ω 1) ^ 3) ∧
      ‖deriv (TauCeti.schwarzian f) 0‖ =
        12 * (1 - α) * prokhorovSzynalPsi ω ((2 / 3) * (4 * α - 1))
          ((6 * α ^ 2 - 4 * α + 1) / 3) := by
  dsimp only
  set p : ℂ → ℂ := fun z ↦ (deriv f z - (α : ℂ)) / ((1 - α : ℝ) : ℂ)
  set ω := cayleySchwarzMap p
  have h1α_pos : 0 < 1 - α := by linarith
  have h1αC : ((1 - α : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1α_pos.ne'
  have hp_car : IsNormalizedCaratheodory p := by
    refine isNormalizedCaratheodory_iff.mpr ⟨isCaratheodoryOnDisc_iff.mpr ⟨?_, ?_⟩, ?_⟩
    · exact ((hf.isNormalizedAnalytic.differentiableOn.deriv isOpen_ball).sub
        (differentiableOn_const _)).div_const _
    · intro z hz
      dsimp [p]
      rw [Complex.div_ofReal_re, Complex.sub_re, Complex.ofReal_re]
      exact div_nonneg (sub_nonneg.mpr (hf.re_deriv_gt hz).le) h1α_pos.le
    · dsimp [p]
      rw [hf.isNormalizedAnalytic.deriv_zero, show (1 : ℂ) - (α : ℂ) = ((1 - α : ℝ) : ℂ) by
        push_cast; ring, div_self h1αC]
  have hω : IsSchwarzMap ω := isSchwarzMap_cayleySchwarzMap hp_car
  have ⟨hp1, hp2, hp3⟩ := taylorCoeffZero_caratheodory_eq_schwarz hp_car
  have hfd_eq : Set.EqOn (deriv f) (fun z ↦ (α : ℂ) + ((1 - α : ℝ) : ℂ) * p z)
      (Metric.ball 0 1) := by
    intro z _
    dsimp [p]
    field_simp [h1αC]
    ring
  have hp_diff : DifferentiableOn ℂ p (Metric.ball 0 1) :=
    (isCaratheodoryOnDisc_iff.mp (isNormalizedCaratheodory_iff.mp hp_car).1).1
  have hfd_k : ∀ k : ℕ, 1 ≤ k →
      taylorCoeffZero (deriv f) k = ((1 - α : ℝ) : ℂ) * taylorCoeffZero p k := by
    intro k hk
    rw [taylorCoeffZero_congr_ball hfd_eq k, taylorCoeffZero_const_add_mul hp_diff hk]
  have ha2 : taylorCoeffZero f 2 = ((1 - α : ℝ) : ℂ) * taylorCoeffZero ω 1 := by
    have h := hfd_k 1 (by omega)
    rw [taylorCoeffZero_deriv_eq 1, hp1] at h
    push_cast at h ⊢
    linear_combination h / 2
  have ha3 : taylorCoeffZero f 3 =
      ((2 / 3 : ℝ) : ℂ) * ((1 - α : ℝ) : ℂ) *
        (taylorCoeffZero ω 2 + (taylorCoeffZero ω 1) ^ 2) := by
    have h := hfd_k 2 (by omega)
    rw [taylorCoeffZero_deriv_eq 2, hp2] at h
    push_cast at h ⊢
    linear_combination h / 3
  have ha4 : taylorCoeffZero f 4 =
      ((1 / 2 : ℝ) : ℂ) * ((1 - α : ℝ) : ℂ) *
        (taylorCoeffZero ω 3 + 2 * taylorCoeffZero ω 1 * taylorCoeffZero ω 2 +
          (taylorCoeffZero ω 1) ^ 3) := by
    have h := hfd_k 3 (by omega)
    rw [taylorCoeffZero_deriv_eq 3, hp3] at h
    push_cast at h ⊢
    linear_combination h / 4
  refine ⟨hω, ha2, ha3, ha4, ?_⟩
  rw [deriv_schwarzian_zero_of_isNormalizedAnalytic hf.isNormalizedAnalytic, ha2, ha3, ha4,
    prokhorovSzynalPsi_apply]
  have hS :
      24 * (((1 / 2 : ℝ) : ℂ) * ((1 - α : ℝ) : ℂ) *
          (taylorCoeffZero ω 3 + 2 * taylorCoeffZero ω 1 * taylorCoeffZero ω 2 +
            (taylorCoeffZero ω 1) ^ 3) -
        2 * (((1 - α : ℝ) : ℂ) * taylorCoeffZero ω 1) *
          (((2 / 3 : ℝ) : ℂ) * ((1 - α : ℝ) : ℂ) *
            (taylorCoeffZero ω 2 + (taylorCoeffZero ω 1) ^ 2)) +
        (((1 - α : ℝ) : ℂ) * taylorCoeffZero ω 1) ^ 3) =
      ((12 * (1 - α) : ℝ) : ℂ) *
        (taylorCoeffZero ω 3 + (((2 / 3) * (4 * α - 1) : ℝ) : ℂ) *
            taylorCoeffZero ω 1 * taylorCoeffZero ω 2 +
          (((6 * α ^ 2 - 4 * α + 1) / 3 : ℝ) : ℂ) * (taylorCoeffZero ω 1) ^ 3) := by
    push_cast
    ring
  rw [hS, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]

/-- **Theorem 1** (`\label{th1}`, `MONT-2026-3-v1.tex`, lines 197–200):
if $f \in \mathcal{R}(\alpha)$ with $0 \le \alpha < 1$, then $|S'_f(0)| \le 12(1 - \alpha)$. -/
theorem theorem_one_boundedTurning {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {f : ℂ → ℂ}
    (hf : IsBoundedTurningOfOrder α f) :
    ‖deriv (TauCeti.schwarzian f) 0‖ ≤ 12 * (1 - α) := by
  obtain ⟨hω, _, _, _, hS⟩ := boundedTurning_coeffs_and_deriv_schwarzian hα1 hf
  rw [hS]
  have hmem := theorem_one_params_mem_D1_union_D2 hα0 hα1
  have hle : prokhorovSzynalPsi _ ((2 / 3) * (4 * α - 1)) ((6 * α ^ 2 - 4 * α + 1) / 3) ≤ 1 :=
    lemma_one_prokhorov_szynal_D1_D2 hω (Or.inl hmem)
  nlinarith

/-- Extremal function for Theorem 1 (`MONT-2026-3-v1.tex`, line 242): the normalized primitive on
$\mathbb{D}$ with $f'(z) = \alpha + (1 - \alpha)\frac{1 + z^3}{1 - z^3}$. -/
noncomputable def extremalBoundedTurning (α : ℝ) : ℂ → ℂ :=
  discPrimitive (fun z ↦ (α : ℂ) + ((1 - α : ℝ) : ℂ) * cayleyCaratheodoryKernel (z ^ 3))

/-- Sharpness of **Theorem 1** (`MONT-2026-3-v1.tex`, line 242): for every $0 \le \alpha < 1$,
`extremalBoundedTurning α` satisfies $f'(z) = \alpha + (1 - \alpha)\frac{1 + z^3}{1 - z^3}$ on
$\mathbb{D}$, belongs to $\mathcal{R}(\alpha)$, and attains $|S'_f(0)| = 12(1 - \alpha)$. -/
theorem theorem_one_boundedTurning_sharp {α : ℝ} (hα1 : α < 1) :
    IsBoundedTurningOfOrder α (extremalBoundedTurning α) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        deriv (extremalBoundedTurning α) z =
          (α : ℂ) + ((1 - α : ℝ) : ℂ) * ((1 + z ^ 3) / (1 - z ^ 3))) ∧
      ‖deriv (TauCeti.schwarzian (extremalBoundedTurning α)) 0‖ = 12 * (1 - α) := by
  let g : ℂ → ℂ := fun z ↦ (α : ℂ) + ((1 - α : ℝ) : ℂ) * cayleyCaratheodoryKernel (z ^ 3)
  have hz3_maps : Set.MapsTo (fun z : ℂ ↦ z ^ 3) (Metric.ball 0 1) (Metric.ball 0 1) := by
    intro z hz
    rw [mem_ball_zero_iff] at hz ⊢
    simpa [norm_pow] using pow_lt_one₀ (norm_nonneg z) hz (by norm_num)
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) := by
    have hk :=
      (isCaratheodoryOnDisc_iff.mp
        (isNormalizedCaratheodory_iff.mp isNormalizedCaratheodory_cayleyCaratheodoryKernel).1).1
    exact (differentiableOn_const _).add
      ((differentiableOn_const _).mul (hk.comp (differentiableOn_id.pow 3) hz3_maps))
  obtain ⟨hf_diff, hf0, hf_deriv⟩ := discPrimitive_spec hg_diff
  have hf_eq : extremalBoundedTurning α = discPrimitive g := rfl
  rw [hf_eq]
  have h1α_pos : 0 < 1 - α := by linarith
  have h1αC : ((1 - α : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1α_pos.ne'
  have hnorm : IsNormalizedAnalytic (discPrimitive g) := by
    refine isNormalizedAnalytic_iff.mpr ⟨hf_diff, hf0, ?_⟩
    rw [hf_deriv 0 (mem_ball_self one_pos)]
    simp [g]
  have hR : IsBoundedTurningOfOrder α (discPrimitive g) := by
    refine isBoundedTurningOfOrder_iff.mpr ⟨hnorm, fun z hz ↦ ?_⟩
    rw [hf_deriv z hz]
    dsimp [g]
    have hre := isNormalizedCaratheodory_cayleyCaratheodoryKernel.re_pos (hz3_maps hz)
    simp only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero]
    nlinarith
  have hderiv_form : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      deriv (discPrimitive g) z =
        (α : ℂ) + ((1 - α : ℝ) : ℂ) * ((1 + z ^ 3) / (1 - z ^ 3)) := by
    intro z hz
    rw [hf_deriv z hz]
    simp [g, cayleyCaratheodoryKernel_apply]
  refine ⟨hR, hderiv_form, ?_⟩
  have hS := (boundedTurning_coeffs_and_deriv_schwarzian hα1 hR).2.2.2.2
  rw [hS]
  let p : ℂ → ℂ := fun z ↦ (deriv (discPrimitive g) z - (α : ℂ)) / ((1 - α : ℝ) : ℂ)
  have hω_eq : Set.EqOn (cayleySchwarzMap p) (fun z : ℂ ↦ z ^ 3) (Metric.ball 0 1) := by
    intro z hz
    have hne : 1 - z ^ 3 ≠ 0 := by
      intro h0
      have h1 : z ^ 3 = 1 := by linear_combination -h0
      have hlt : ‖z ^ 3‖ < 1 := mem_ball_zero_iff.mp (hz3_maps hz)
      rw [h1, norm_one] at hlt
      linarith
    have hpz : p z = (1 + z ^ 3) / (1 - z ^ 3) := by
      dsimp [p]
      rw [hderiv_form z hz]
      field_simp [h1αC]
      ring
    rw [cayleySchwarzMap_apply, hpz]
    field_simp [hne]
    ring
  have hpsi : prokhorovSzynalPsi (cayleySchwarzMap p) ((2 / 3) * (4 * α - 1))
      ((6 * α ^ 2 - 4 * α + 1) / 3) = 1 := by
    rw [prokhorovSzynalPsi_apply, taylorCoeffZero_congr_ball hω_eq 1,
      taylorCoeffZero_congr_ball hω_eq 2, taylorCoeffZero_congr_ball hω_eq 3,
      ← prokhorovSzynalPsi_apply]
    exact (prokhorovSzynalPsi_pow_three _ _).2
  change 12 * (1 - α) * prokhorovSzynalPsi (cayleySchwarzMap p) ((2 / 3) * (4 * α - 1))
    ((6 * α ^ 2 - 4 * α + 1) / 3) = 12 * (1 - α)
  rw [hpsi, mul_one]

/-! ### 4. Theorem 2: Convex functions of order $\alpha$, $\mathcal{C}(\alpha)$ -/

/-- **Equations (6)–(7)** (`\label{eq-6}`, `\label{eq-7}`, `MONT-2026-3-v1.tex`, lines 253–273)
for $f \in \mathcal{C}(\alpha)$ ($\alpha < 1$). -/
theorem convex_coeffs_and_deriv_schwarzian {α : ℝ} (hα1 : α < 1) {f : ℂ → ℂ}
    (hf : IsConvexOfOrder α f) :
    let p : ℂ → ℂ := fun z ↦ (1 + z * deriv (deriv f) z / deriv f z - (α : ℂ)) / ((1 - α : ℝ) : ℂ)
    let ω := cayleySchwarzMap p
    IsSchwarzMap ω ∧
      taylorCoeffZero f 2 = ((1 - α : ℝ) : ℂ) * taylorCoeffZero ω 1 ∧
      taylorCoeffZero f 3 =
        ((1 / 3 : ℝ) : ℂ) * ((1 - α : ℝ) : ℂ) *
          (taylorCoeffZero ω 2 + ((3 - 2 * α : ℝ) : ℂ) * (taylorCoeffZero ω 1) ^ 2) ∧
      taylorCoeffZero f 4 =
        ((1 / 6 : ℝ) : ℂ) * ((1 - α : ℝ) : ℂ) *
          (taylorCoeffZero ω 3 + ((5 - 3 * α : ℝ) : ℂ) * taylorCoeffZero ω 1 * taylorCoeffZero ω 2 +
            ((2 * α ^ 2 - 7 * α + 6 : ℝ) : ℂ) * (taylorCoeffZero ω 1) ^ 3) ∧
      ‖deriv (TauCeti.schwarzian f) 0‖ =
        4 * (1 - α) * prokhorovSzynalPsi ω (α + 1) α := by
  dsimp only
  set p : ℂ → ℂ := fun z ↦ (1 + z * deriv (deriv f) z / deriv f z - (α : ℂ)) / ((1 - α : ℝ) : ℂ)
  set ω := cayleySchwarzMap p
  have h1α_pos : 0 < 1 - α := by linarith
  have h1αC : ((1 - α : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1α_pos.ne'
  have hfd_diff : DifferentiableOn ℂ (deriv f) (Metric.ball 0 1) :=
    hf.isNormalizedAnalytic.differentiableOn.deriv isOpen_ball
  have hp_car : IsNormalizedCaratheodory p := by
    refine isNormalizedCaratheodory_iff.mpr ⟨isCaratheodoryOnDisc_iff.mpr ⟨?_, ?_⟩, ?_⟩
    · refine ((((differentiableOn_const 1).add
        ((differentiableOn_id.fun_mul (hfd_diff.deriv isOpen_ball)).div hfd_diff
          (fun z hz ↦ hf.deriv_ne_zero hz))).sub (differentiableOn_const _)).div_const _)
    · intro z hz
      dsimp [p]
      rw [Complex.div_ofReal_re, Complex.sub_re, Complex.ofReal_re]
      exact div_nonneg (sub_nonneg.mpr (hf.re_one_add_mul_deriv_div_gt hz).le) h1α_pos.le
    · dsimp [p]
      simp only [zero_mul, zero_div, add_zero]
      rw [show (1 : ℂ) - (α : ℂ) = ((1 - α : ℝ) : ℂ) by push_cast; ring, div_self h1αC]
  have hω : IsSchwarzMap ω := isSchwarzMap_cayleySchwarzMap hp_car
  have heq : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      deriv (fun w ↦ w * deriv f w) z = (1 + ((1 - α : ℝ) : ℂ) * (p z - 1)) * deriv f z := by
    intro z hz
    have hdat : HasDerivAt (fun w ↦ w * deriv f w)
        (1 * deriv f z + z * deriv (deriv f) z) z :=
      (hasDerivAt_id' z).fun_mul (hfd_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    rw [hdat.deriv]
    have hne := hf.deriv_ne_zero hz
    dsimp [p]
    field_simp [h1αC, hne]
    push_cast
    ring
  obtain ⟨ha2, ha3, ha4, hS⟩ := coeffs_of_log_deriv_caratheodory hf.isNormalizedAnalytic hp_car heq
  refine ⟨hω, ha2, ?_, ?_, ?_⟩
  · rw [ha3]; push_cast; ring
  · rw [ha4]; push_cast; ring
  · rw [hS, prokhorovSzynalPsi_apply]
    have hrew :
        4 * ((1 - α : ℝ) : ℂ) *
          (taylorCoeffZero ω 3 + (2 - ((1 - α : ℝ) : ℂ)) * taylorCoeffZero ω 1 *
              taylorCoeffZero ω 2 +
            (1 - ((1 - α : ℝ) : ℂ)) * (taylorCoeffZero ω 1) ^ 3) =
        ((4 * (1 - α) : ℝ) : ℂ) *
          (taylorCoeffZero ω 3 + ((α + 1 : ℝ) : ℂ) * taylorCoeffZero ω 1 * taylorCoeffZero ω 2 +
            (α : ℂ) * (taylorCoeffZero ω 1) ^ 3) := by
      push_cast; ring
    rw [hrew, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]

/-- **Theorem 2** (`\label{th2}`, `MONT-2026-3-v1.tex`, lines 248–250):
if $f \in \mathcal{C}(\alpha)$ with $-\frac{1}{2} \le \alpha < 1$, then
$|S'_f(0)| \le 4(1 - \alpha)$. -/
theorem theorem_two_convex {α : ℝ} (hα0 : -1 / 2 ≤ α) (hα1 : α < 1) {f : ℂ → ℂ}
    (hf : IsConvexOfOrder α f) :
    ‖deriv (TauCeti.schwarzian f) 0‖ ≤ 4 * (1 - α) := by
  obtain ⟨hω, _, _, _, hS⟩ := convex_coeffs_and_deriv_schwarzian hα1 hf
  rw [hS]
  have hmem := theorem_two_params_mem_D2 hα0 hα1
  have hle : prokhorovSzynalPsi _ (α + 1) α ≤ 1 := prokhorovSzynalPsi_le_one_of_mem_D2 hω hmem
  nlinarith

/-- Extremal function for Theorem 2 (`MONT-2026-3-v1.tex`, lines 281–283): the normalized
primitive $f(z) = \int_0^z (1 - t^3)^{-\frac{2}{3}(1 - \alpha)}\, dt$ on $\mathbb{D}$. -/
noncomputable def extremalConvex (α : ℝ) : ℂ → ℂ :=
  discPrimitive (fun z ↦ (1 - z ^ 3) ^ (-(((2 / 3 : ℝ) * (1 - α) : ℝ) : ℂ)))

/-- Sharpness of **Theorem 2** (`MONT-2026-3-v1.tex`, lines 281–283): for every
$-\frac{1}{2} \le \alpha < 1$, `extremalConvex α` satisfies
$f'(z) = (1 - z^3)^{-\frac{2}{3}(1 - \alpha)}$ and
$1 + \frac{z f''(z)}{f'(z)} = \alpha + (1 - \alpha)\frac{1 + z^3}{1 - z^3}$ on $\mathbb{D}$,
belongs to $\mathcal{C}(\alpha)$, and attains $|S'_f(0)| = 4(1 - \alpha)$. -/
theorem theorem_two_convex_sharp {α : ℝ} (hα1 : α < 1) :
    IsConvexOfOrder α (extremalConvex α) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        deriv (extremalConvex α) z = (1 - z ^ 3) ^ (-(((2 / 3 : ℝ) * (1 - α) : ℝ) : ℂ))) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        1 + z * deriv (deriv (extremalConvex α)) z / deriv (extremalConvex α) z =
          (α : ℂ) + ((1 - α : ℝ) : ℂ) * ((1 + z ^ 3) / (1 - z ^ 3))) ∧
      ‖deriv (TauCeti.schwarzian (extremalConvex α)) 0‖ = 4 * (1 - α) := by
  let r : ℂ := -(((2 / 3 : ℝ) * (1 - α) : ℝ) : ℂ)
  let g : ℂ → ℂ := fun z ↦ (1 - z ^ 3) ^ r
  have hz3_maps : Set.MapsTo (fun z : ℂ ↦ z ^ 3) (Metric.ball 0 1) (Metric.ball 0 1) := by
    intro z hz
    rw [mem_ball_zero_iff] at hz ⊢
    simpa [norm_pow] using pow_lt_one₀ (norm_nonneg z) hz (by norm_num)
  have hslit : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 - z ^ 3 ∈ Complex.slitPlane := fun z hz ↦
    one_sub_mem_slitPlane_iff.mpr (ball_zero_one_subset_slitPlaneOne (hz3_maps hz))
  have h1m_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 - z ^ 3 ≠ 0 := fun z hz ↦
    Complex.slitPlane_ne_zero (hslit z hz)
  have hg_hasDeriv : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt g (r * (1 - z ^ 3) ^ (r - 1) * (-3 * z ^ 2)) z := by
    intro z hz
    have hbase : HasDerivAt (fun w : ℂ ↦ 1 - w ^ 3) (-3 * z ^ 2) z := by
      have h1 : HasDerivAt (fun w : ℂ ↦ w ^ 3) ((3 : ℕ) * z ^ (3 - 1)) z := hasDerivAt_pow 3 z
      exact ((hasDerivAt_const z (1 : ℂ)).fun_sub h1).congr_deriv (by push_cast; ring)
    exact hbase.cpow_const (hslit z hz)
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) :=
    fun z hz ↦ (hg_hasDeriv z hz).differentiableAt.differentiableWithinAt
  obtain ⟨hf_diff, hf0, hf_deriv⟩ := discPrimitive_spec hg_diff
  have hf_eq : extremalConvex α = discPrimitive g := rfl
  rw [hf_eq]
  have h1α_pos : 0 < 1 - α := by linarith
  have h1αC : ((1 - α : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1α_pos.ne'
  have hnorm : IsNormalizedAnalytic (discPrimitive g) := by
    refine isNormalizedAnalytic_iff.mpr ⟨hf_diff, hf0, ?_⟩
    rw [hf_deriv 0 (mem_ball_self one_pos)]
    simp [g]
  have hderiv_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv (discPrimitive g) z ≠ 0 := by
    intro z hz
    rw [hf_deriv z hz]
    dsimp [g]
    exact Complex.cpow_ne_zero_iff.mpr (Or.inl (h1m_ne z hz))
  have hlog : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      1 + z * deriv (deriv (discPrimitive g)) z / deriv (discPrimitive g) z =
        (α : ℂ) + ((1 - α : ℝ) : ℂ) * ((1 + z ^ 3) / (1 - z ^ 3)) := by
    intro z hz
    have hloc : deriv (discPrimitive g) =ᶠ[𝓝 z] g :=
      Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) hf_deriv
    rw [hloc.deriv_eq, (hg_hasDeriv z hz).deriv, hf_deriv z hz]
    dsimp [g]
    have hne := h1m_ne z hz
    have hpow : (1 - z ^ 3) ^ (r - 1) / (1 - z ^ 3) ^ r = (1 - z ^ 3)⁻¹ := by
      rw [← Complex.cpow_sub _ _ hne]
      have : r - 1 - r = (-1 : ℂ) := by ring
      rw [this, Complex.cpow_neg_one]
    have hstep : z * (r * (1 - z ^ 3) ^ (r - 1) * (-3 * z ^ 2)) / (1 - z ^ 3) ^ r =
        (-3 * r) * z ^ 3 / (1 - z ^ 3) := by
      calc z * (r * (1 - z ^ 3) ^ (r - 1) * (-3 * z ^ 2)) / (1 - z ^ 3) ^ r
          = (-3 * r) * z ^ 3 * ((1 - z ^ 3) ^ (r - 1) / (1 - z ^ 3) ^ r) := by ring
        _ = (-3 * r) * z ^ 3 * (1 - z ^ 3)⁻¹ := by rw [hpow]
        _ = (-3 * r) * z ^ 3 / (1 - z ^ 3) := by rw [div_eq_mul_inv]
    rw [hstep]
    have h3r : -3 * r = 2 * ((1 - α : ℝ) : ℂ) := by
      dsimp [r]; push_cast; ring
    rw [h3r]
    field_simp [hne]
    push_cast
    ring
  have hC : IsConvexOfOrder α (discPrimitive g) := by
    refine isConvexOfOrder_iff.mpr ⟨hnorm, hderiv_ne, fun z hz ↦ ?_⟩
    rw [hlog z hz]
    have hre := isNormalizedCaratheodory_cayleyCaratheodoryKernel.re_pos (hz3_maps hz)
    rw [cayleyCaratheodoryKernel_apply] at hre
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul,
      sub_zero]
    nlinarith
  refine ⟨hC, hf_deriv, hlog, ?_⟩
  have hS := (convex_coeffs_and_deriv_schwarzian hα1 hC).2.2.2.2
  rw [hS]
  let p : ℂ → ℂ := fun z ↦
    (1 + z * deriv (deriv (discPrimitive g)) z / deriv (discPrimitive g) z - (α : ℂ)) /
      ((1 - α : ℝ) : ℂ)
  have hω_eq : Set.EqOn (cayleySchwarzMap p) (fun z : ℂ ↦ z ^ 3) (Metric.ball 0 1) := by
    intro z hz
    have hne := h1m_ne z hz
    have hpz : p z = (1 + z ^ 3) / (1 - z ^ 3) := by
      dsimp [p]
      rw [hlog z hz]
      field_simp [h1αC]
      ring
    rw [cayleySchwarzMap_apply, hpz]
    field_simp [hne]
    ring
  have hpsi : prokhorovSzynalPsi (cayleySchwarzMap p) (α + 1) α = 1 := by
    rw [prokhorovSzynalPsi_apply, taylorCoeffZero_congr_ball hω_eq 1,
      taylorCoeffZero_congr_ball hω_eq 2, taylorCoeffZero_congr_ball hω_eq 3,
      ← prokhorovSzynalPsi_apply]
    exact (prokhorovSzynalPsi_pow_three _ _).2
  change 4 * (1 - α) * prokhorovSzynalPsi (cayleySchwarzMap p) (α + 1) α = 4 * (1 - α)
  rw [hpsi, mul_one]

/-! ### 5. Theorem 3: Ozaki class $\mathcal{G}(\alpha)$ -/

/-- **Equations (8)–(9)** (`\label{eq-8}`, `\label{eq-9}`, `MONT-2026-3-v1.tex`, lines 296–322)
for $f \in \mathcal{G}(\alpha)$ ($0 < \alpha$). -/
theorem ozaki_coeffs_and_deriv_schwarzian {α : ℝ} (hα0 : 0 < α) {f : ℂ → ℂ}
    (hf : IsOzakiClassG α f) :
    let p : ℂ → ℂ := fun z ↦
      ((1 + α / 2 : ℝ) - (1 + z * deriv (deriv f) z / deriv f z)) / ((α / 2 : ℝ) : ℂ)
    let ω := cayleySchwarzMap p
    IsSchwarzMap ω ∧
      taylorCoeffZero f 2 = -((α / 2 : ℝ) : ℂ) * taylorCoeffZero ω 1 ∧
      taylorCoeffZero f 3 =
        -((α / 6 : ℝ) : ℂ) *
          (taylorCoeffZero ω 2 + ((1 - α : ℝ) : ℂ) * (taylorCoeffZero ω 1) ^ 2) ∧
      taylorCoeffZero f 4 =
        -((α / 24 : ℝ) : ℂ) *
          (2 * taylorCoeffZero ω 3 +
            ((4 - 3 * α : ℝ) : ℂ) * taylorCoeffZero ω 1 * taylorCoeffZero ω 2 +
            ((α ^ 2 - 3 * α + 2 : ℝ) : ℂ) * (taylorCoeffZero ω 1) ^ 3) ∧
      ‖deriv (TauCeti.schwarzian f) 0‖ =
        2 * α * prokhorovSzynalPsi ω (2 + α / 2) (1 + α / 2) := by
  dsimp only
  set p : ℂ → ℂ := fun z ↦
    ((1 + α / 2 : ℝ) - (1 + z * deriv (deriv f) z / deriv f z)) / ((α / 2 : ℝ) : ℂ)
  set ω := cayleySchwarzMap p
  have hα2_pos : 0 < α / 2 := by linarith
  have hα2C : ((α / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα2_pos.ne'
  have hfd_diff : DifferentiableOn ℂ (deriv f) (Metric.ball 0 1) :=
    hf.isNormalizedAnalytic.differentiableOn.deriv isOpen_ball
  have hp_car : IsNormalizedCaratheodory p := by
    refine isNormalizedCaratheodory_iff.mpr ⟨isCaratheodoryOnDisc_iff.mpr ⟨?_, ?_⟩, ?_⟩
    · refine ((differentiableOn_const _).sub ((differentiableOn_const 1).add
        ((differentiableOn_id.fun_mul (hfd_diff.deriv isOpen_ball)).div hfd_diff
          (fun z hz ↦ hf.deriv_ne_zero hz)))).div_const _
    · intro z hz
      dsimp [p]
      rw [Complex.div_ofReal_re, Complex.sub_re, Complex.ofReal_re]
      exact div_nonneg (sub_nonneg.mpr (hf.re_one_add_mul_deriv_div_lt hz).le) hα2_pos.le
    · dsimp [p]
      simp only [zero_mul, zero_div, add_zero]
      rw [show ((1 + α / 2 : ℝ) : ℂ) - 1 = ((α / 2 : ℝ) : ℂ) by push_cast; ring, div_self hα2C]
  have hω : IsSchwarzMap ω := isSchwarzMap_cayleySchwarzMap hp_car
  have heq : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      deriv (fun w ↦ w * deriv f w) z = (1 + ((-(α / 2) : ℝ) : ℂ) * (p z - 1)) * deriv f z := by
    intro z hz
    have hdat : HasDerivAt (fun w ↦ w * deriv f w)
        (1 * deriv f z + z * deriv (deriv f) z) z :=
      (hasDerivAt_id' z).fun_mul (hfd_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    rw [hdat.deriv]
    have hne := hf.deriv_ne_zero hz
    dsimp [p]
    field_simp [hα2C, hne]
    push_cast
    ring
  obtain ⟨ha2, ha3, ha4, hS⟩ := coeffs_of_log_deriv_caratheodory hf.isNormalizedAnalytic hp_car heq
  refine ⟨hω, ?_, ?_, ?_, ?_⟩
  · rw [ha2]; push_cast; ring
  · rw [ha3]; push_cast; ring
  · rw [ha4]; push_cast; ring
  · rw [hS, prokhorovSzynalPsi_apply]
    have hrew :
        4 * ((-(α / 2) : ℝ) : ℂ) *
          (taylorCoeffZero ω 3 + (2 - ((-(α / 2) : ℝ) : ℂ)) * taylorCoeffZero ω 1 *
              taylorCoeffZero ω 2 +
            (1 - ((-(α / 2) : ℝ) : ℂ)) * (taylorCoeffZero ω 1) ^ 3) =
        -((2 * α : ℝ) : ℂ) *
          (taylorCoeffZero ω 3 + ((2 + α / 2 : ℝ) : ℂ) * taylorCoeffZero ω 1 *
              taylorCoeffZero ω 2 +
            ((1 + α / 2 : ℝ) : ℂ) * (taylorCoeffZero ω 1) ^ 3) := by
      push_cast; ring
    rw [hrew, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by linarith)]

/-- **Theorem 3** (`\label{th3}`, `MONT-2026-3-v1.tex`, lines 290–293):
if $f \in \mathcal{G}(\alpha)$ with $0 < \alpha \le 1$, then
$|S'_f(0)| \le \alpha^2 + 2\alpha$. -/
theorem theorem_three_ozaki {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {f : ℂ → ℂ}
    (hf : IsOzakiClassG α f) :
    ‖deriv (TauCeti.schwarzian f) 0‖ ≤ α ^ 2 + 2 * α := by
  obtain ⟨hω, _, _, _, hS⟩ := ozaki_coeffs_and_deriv_schwarzian hα0 hf
  rw [hS]
  have hmem := theorem_three_params_mem_D6 hα0 hα1
  have hle : prokhorovSzynalPsi _ (2 + α / 2) (1 + α / 2) ≤ |1 + α / 2| :=
    lemma_one_prokhorov_szynal_D6 hω hmem
  rw [abs_of_nonneg (by linarith)] at hle
  nlinarith

/-- Extremal function $f(z) = \frac{1 - (1 - z)^{\alpha + 1}}{\alpha + 1}$ for Theorem 3
(`MONT-2026-3-v1.tex`, line 328). -/
noncomputable def extremalOzaki (α : ℝ) (z : ℂ) : ℂ :=
  (1 - (1 - z) ^ ((α + 1 : ℝ) : ℂ)) / ((α + 1 : ℝ) : ℂ)

/-- Definitional unfolding of `extremalOzaki`. -/
theorem extremalOzaki_def (α : ℝ) :
    extremalOzaki α = fun z ↦ (1 - (1 - z) ^ ((α + 1 : ℝ) : ℂ)) / ((α + 1 : ℝ) : ℂ) := by
  ext z
  rw [extremalOzaki]

/-- Evaluation formula for `extremalOzaki`. -/
@[simp]
theorem extremalOzaki_apply (α : ℝ) (z : ℂ) :
    extremalOzaki α z = (1 - (1 - z) ^ ((α + 1 : ℝ) : ℂ)) / ((α + 1 : ℝ) : ℂ) := by
  rw [extremalOzaki]

/-- Sharpness of **Theorem 3** (`MONT-2026-3-v1.tex`, lines 324–328): for every $0 < \alpha$,
$f(z) = \frac{1 - (1 - z)^{\alpha + 1}}{\alpha + 1}$ belongs to $\mathcal{G}(\alpha)$, satisfies
$1 + \frac{z f''(z)}{f'(z)} = 1 + \frac{\alpha}{2} - \frac{\alpha}{2}\frac{1 + z}{1 - z}$ on
$\mathbb{D}$, and attains $|S'_f(0)| = \alpha^2 + 2\alpha$. -/
theorem theorem_three_ozaki_sharp {α : ℝ} (hα0 : 0 < α) :
    IsOzakiClassG α (extremalOzaki α) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        1 + z * deriv (deriv (extremalOzaki α)) z / deriv (extremalOzaki α) z =
          ((1 + α / 2 : ℝ) : ℂ) - ((α / 2 : ℝ) : ℂ) * ((1 + z) / (1 - z))) ∧
      ‖deriv (TauCeti.schwarzian (extremalOzaki α)) 0‖ = α ^ 2 + 2 * α := by
  have hα1_pos : 0 < α + 1 := by linarith
  have hα1C : ((α + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα1_pos.ne'
  have hα2C : ((α / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hslit : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 - z ∈ Complex.slitPlane := fun z hz ↦
    one_sub_mem_slitPlane_iff.mpr (ball_zero_one_subset_slitPlaneOne hz)
  have h1m_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 - z ≠ 0 := fun z hz ↦
    Complex.slitPlane_ne_zero (hslit z hz)
  have hf_hasDeriv : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt (extremalOzaki α) ((1 - z) ^ (α : ℂ)) z := by
    intro z hz
    have hbase : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) z := by
      simpa using (hasDerivAt_const z (1 : ℂ)).fun_sub (hasDerivAt_id' z)
    have hcp := hbase.cpow_const (c := ((α + 1 : ℝ) : ℂ)) (hslit z hz)
    have hsub := (hasDerivAt_const z (1 : ℂ)).fun_sub hcp
    have hdiv := hsub.div_const ((α + 1 : ℝ) : ℂ)
    rw [extremalOzaki_def]
    refine hdiv.congr_deriv ?_
    have hexp : ((α + 1 : ℝ) : ℂ) - 1 = (α : ℂ) := by push_cast; ring
    rw [hexp]
    field_simp [hα1C]
    ring
  have hf_deriv : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      deriv (extremalOzaki α) z = (1 - z) ^ (α : ℂ) := fun z hz ↦ (hf_hasDeriv z hz).deriv
  have hg_hasDeriv : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt (fun w : ℂ ↦ (1 - w) ^ (α : ℂ)) (-(α : ℂ) * (1 - z) ^ ((α : ℂ) - 1)) z := by
    intro z hz
    have hbase : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) z := by
      simpa using (hasDerivAt_const z (1 : ℂ)).fun_sub (hasDerivAt_id' z)
    exact (hbase.cpow_const (c := (α : ℂ)) (hslit z hz)).congr_deriv (by ring)
  have hnorm : IsNormalizedAnalytic (extremalOzaki α) := by
    refine isNormalizedAnalytic_iff.mpr ⟨?_, by simp [extremalOzaki_apply], ?_⟩
    · intro z hz
      exact (hf_hasDeriv z hz).differentiableAt.differentiableWithinAt
    · rw [hf_deriv 0 (mem_ball_self one_pos)]
      simp
  have hderiv_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv (extremalOzaki α) z ≠ 0 := by
    intro z hz
    rw [hf_deriv z hz]
    exact Complex.cpow_ne_zero_iff.mpr (Or.inl (h1m_ne z hz))
  have hlog : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      1 + z * deriv (deriv (extremalOzaki α)) z / deriv (extremalOzaki α) z =
        ((1 + α / 2 : ℝ) : ℂ) - ((α / 2 : ℝ) : ℂ) * ((1 + z) / (1 - z)) := by
    intro z hz
    have hloc : deriv (extremalOzaki α) =ᶠ[𝓝 z] fun w ↦ (1 - w) ^ (α : ℂ) :=
      Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) hf_deriv
    rw [hloc.deriv_eq, (hg_hasDeriv z hz).deriv, hf_deriv z hz]
    have hne := h1m_ne z hz
    have hpow : (1 - z) ^ ((α : ℂ) - 1) / (1 - z) ^ (α : ℂ) = (1 - z)⁻¹ := by
      rw [← Complex.cpow_sub _ _ hne]
      have : (α : ℂ) - 1 - (α : ℂ) = (-1 : ℂ) := by ring
      rw [this, Complex.cpow_neg_one]
    have hstep : z * (-(α : ℂ) * (1 - z) ^ ((α : ℂ) - 1)) / (1 - z) ^ (α : ℂ) =
        -(α : ℂ) * z / (1 - z) := by
      calc z * (-(α : ℂ) * (1 - z) ^ ((α : ℂ) - 1)) / (1 - z) ^ (α : ℂ)
          = -(α : ℂ) * z * ((1 - z) ^ ((α : ℂ) - 1) / (1 - z) ^ (α : ℂ)) := by ring
        _ = -(α : ℂ) * z * (1 - z)⁻¹ := by rw [hpow]
        _ = -(α : ℂ) * z / (1 - z) := by rw [div_eq_mul_inv]
    rw [hstep]
    field_simp [hne]
    push_cast
    ring
  have hG : IsOzakiClassG α (extremalOzaki α) := by
    refine isOzakiClassG_iff.mpr ⟨hnorm, hderiv_ne, fun z hz ↦ ?_⟩
    rw [hlog z hz]
    have hre := isNormalizedCaratheodory_cayleyCaratheodoryKernel.re_pos hz
    rw [cayleyCaratheodoryKernel_apply] at hre
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul,
      sub_zero]
    nlinarith
  refine ⟨hG, hlog, ?_⟩
  have hS := (ozaki_coeffs_and_deriv_schwarzian hα0 hG).2.2.2.2
  rw [hS]
  let p : ℂ → ℂ := fun z ↦
    ((1 + α / 2 : ℝ) - (1 + z * deriv (deriv (extremalOzaki α)) z / deriv (extremalOzaki α) z)) /
      ((α / 2 : ℝ) : ℂ)
  have hω_eq : Set.EqOn (cayleySchwarzMap p) id (Metric.ball 0 1) := by
    intro z hz
    have hne := h1m_ne z hz
    have hpz : p z = (1 + z) / (1 - z) := by
      dsimp [p]
      rw [hlog z hz]
      field_simp [hα2C]
      ring
    rw [cayleySchwarzMap_apply, hpz]
    simp only [id_eq]
    field_simp [hne]
    ring
  have hpsi : prokhorovSzynalPsi (cayleySchwarzMap p) (2 + α / 2) (1 + α / 2) = 1 + α / 2 := by
    rw [prokhorovSzynalPsi_apply, taylorCoeffZero_congr_ball hω_eq 1,
      taylorCoeffZero_congr_ball hω_eq 2, taylorCoeffZero_congr_ball hω_eq 3,
      ← prokhorovSzynalPsi_apply, (prokhorovSzynalPsi_id _ _).2, abs_of_nonneg (by linarith)]
  change 2 * α * prokhorovSzynalPsi (cayleySchwarzMap p) (2 + α / 2) (1 + α / 2) = α ^ 2 + 2 * α
  rw [hpsi]
  ring

end Papers.arxiv_2606_03433

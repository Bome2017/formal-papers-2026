module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stuart Hadfield, "No Free Compression in
   Quantum Relaxations for Optimization", arXiv:2608.25151, https://arxiv.org/abs/2608.25151.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_25151.TournamentSpectrum
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Exact Universal Majorana Margin, Rank-Two Dual Certificate, and Incompatibility Separation

This module formalizes the exact universal margin theorem for the complete quadratic-Majorana
family (**Theorem 1**, Main text Eq. (1), Eq. (5)–(8), and
Supplemental Material §SII & §SIX) from Stuart Hadfield, *"No Free Compression in Quantum
Relaxations for Optimization"* (`arXiv:2608.25151`).

## Main definitions

* `certWeight`, `certMatrix`: positive normalized rank-two dual certificate weights (Eq. (8),
  Eq. (S10)–(S14)).
* `majoranaStateMargin`, `majoranaTargetMargin`, `universalMajoranaMargin`: target-specific margin
  $\delta_x$ and universal margin $\Delta_{\mathrm{Maj}}(n) = \min_x \delta_x$ (Eq. (4), Eq. (S5)).

## Main results

* `sum_certWeight_eq_one`, `re_trace_mul_quadHamiltonian_certMatrix_le`: dual rank-two upper
  bound $\delta_{\mathrm{tr}} \le \tan(\pi / (4n))$ (Eq. (S11)–(S18)).
* `exact_majorana_margin`: **Theorem 1** ($\Delta_{\mathrm{Maj}}(n) = \tan(\pi / (4n))$,
  uniqueness of worst patterns, and $\Theta(n^{-1})$ asymptotics).
* `exact_majorana_margin_small`: exact values $1$, $\sqrt{2}-1$, $2-\sqrt{3}$ for $n = 1, 2, 3$.
* `margin_vs_incompatibility_separation`: explicit separation at $n = 2$ showing the margin-worst
  transitive class is not the skew-energy / incompatibility-worst class (§SIX).
-/

public section

namespace Papers.arxiv_2608_25151

open Matrix Finset Cslib.Quantum
open scoped Matrix.Norms.L2Operator ComplexOrder

/-! ### Rank-two dual certificate weights (Eq. (8), Eq. (S10)–(S18)) -/

/-- Dual certificate weights
$w_{ab} = \frac{2\tan(\pi/(4n))}{2n} \sin\!\left(\frac{\pi(b-a)}{2n}\right)$
(Main text Eq. (8), Supplemental Material Eq. (S10) & (S13)). -/
@[expose] noncomputable def certWeight (n : ℕ) (a b : Fin (2 * n)) : ℝ :=
  (2 * Real.tan (Real.pi / (4 * (n : ℝ))) / (2 * (n : ℝ))) *
    Real.sin (Real.pi * ((b.val : ℝ) - (a.val : ℝ)) / (2 * (n : ℝ)))

/-- The skew-symmetric rank-two coefficient matrix $W$ of Eq. (S13). -/
@[expose] noncomputable def certMatrix (n : ℕ) : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ :=
  Matrix.of (certWeight n)

theorem certMatrix_transpose (n : ℕ) : (certMatrix n)ᵀ = -certMatrix n := by
  ext a b
  rw [transpose_apply, Matrix.neg_apply, certMatrix, of_apply, of_apply, certWeight, certWeight]
  have h : Real.pi * ((a.val : ℝ) - (b.val : ℝ)) / (2 * (n : ℝ)) =
      -(Real.pi * ((b.val : ℝ) - (a.val : ℝ)) / (2 * (n : ℝ))) := by ring
  rw [h, Real.sin_neg]
  ring

private theorem tan_pi_div_four_mul_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < Real.tan (Real.pi / (4 * (n : ℝ))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hθ_pos : 0 < Real.pi / (4 * (n : ℝ)) := by positivity
  have hθ_lt : Real.pi / (4 * (n : ℝ)) < Real.pi / 2 := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [Real.pi_pos]
  exact Real.tan_pos_of_pos_of_lt_pi_div_two hθ_pos hθ_lt

theorem certWeight_pos {n : ℕ} (hn : 1 ≤ n) {a b : Fin (2 * n)} (hab : a < b) :
    0 < certWeight n a b := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have htan_pos : 0 < Real.tan (Real.pi / (4 * (n : ℝ))) := tan_pi_div_four_mul_pos hn
  have harg_pos : 0 < Real.pi * ((b.val : ℝ) - (a.val : ℝ)) / (2 * (n : ℝ)) := by
    have hlt : (a.val : ℝ) < (b.val : ℝ) := by exact_mod_cast hab
    have : 0 < (b.val : ℝ) - (a.val : ℝ) := sub_pos.mpr hlt
    positivity
  have harg_lt : Real.pi * ((b.val : ℝ) - (a.val : ℝ)) / (2 * (n : ℝ)) < Real.pi := by
    have hlt : (b.val : ℝ) - (a.val : ℝ) < 2 * (n : ℝ) := by
      have hb : (b.val : ℝ) < 2 * (n : ℝ) := by exact_mod_cast b.isLt
      have ha : (0 : ℝ) ≤ (a.val : ℝ) := Nat.cast_nonneg _
      linarith
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * n)]
    nlinarith [Real.pi_pos]
  exact mul_pos (by positivity) (Real.sin_pos_of_pos_of_lt_pi harg_pos harg_lt)

/-- Trigonometric identity $\sum_{h=1}^{d-1} \sin(\pi h / d) = \cot(\pi / (2d))$ for $d \ge 2$. -/
private theorem sum_sin_pi_div_eq_cot {d : ℕ} (hd : 2 ≤ d) :
    ∑ h ∈ Finset.Ico 1 d, Real.sin (Real.pi * (h : ℝ) / (d : ℝ)) =
      Real.cot (Real.pi / (2 * (d : ℝ))) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hθ_pos : 0 < Real.pi / (2 * (d : ℝ)) := by positivity
  have hθ_lt : Real.pi / (2 * (d : ℝ)) < Real.pi := by
    have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin (Real.pi / (2 * (d : ℝ))) :=
    Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
  have h2sin_ne : 2 * Real.sin (Real.pi / (2 * (d : ℝ))) ≠ 0 := by positivity
  apply mul_left_cancel₀ h2sin_ne
  rw [Finset.mul_sum]
  have htele : ∀ h : ℕ,
      2 * Real.sin (Real.pi / (2 * (d : ℝ))) * Real.sin (Real.pi * (h : ℝ) / (d : ℝ)) =
        Real.cos (Real.pi * (2 * (h : ℝ) - 1) / (2 * (d : ℝ))) -
        Real.cos (Real.pi * (2 * (h : ℝ) + 1) / (2 * (d : ℝ))) := by
    intro h
    have ha : Real.pi * (2 * (h : ℝ) - 1) / (2 * (d : ℝ)) =
        Real.pi * (h : ℝ) / (d : ℝ) - Real.pi / (2 * (d : ℝ)) := by field_simp [hd_pos.ne']
    have hb : Real.pi * (2 * (h : ℝ) + 1) / (2 * (d : ℝ)) =
        Real.pi * (h : ℝ) / (d : ℝ) + Real.pi / (2 * (d : ℝ)) := by field_simp [hd_pos.ne']
    rw [ha, hb, Real.cos_sub, Real.cos_add]
    ring
  simp_rw [htele]
  -- Telescope `∑ h ∈ Ico 1 d, (f (h - 1) - f h)` with `f k = cos (π * (2k + 1) / (2d))`
  let f : ℕ → ℝ := fun k => Real.cos (Real.pi * (2 * (k : ℝ) + 1) / (2 * (d : ℝ)))
  have hmatch : ∀ h ∈ Finset.Ico 1 d,
      Real.cos (Real.pi * (2 * (h : ℝ) - 1) / (2 * (d : ℝ))) -
        Real.cos (Real.pi * (2 * (h : ℝ) + 1) / (2 * (d : ℝ))) =
      f (h - 1) - f h := by
    intro h hh
    have hh1 : 1 ≤ h := (Finset.mem_Ico.mp hh).1
    dsimp [f]
    rw [Nat.cast_sub hh1, Nat.cast_one]
    congr 2; ring
  rw [Finset.sum_congr rfl hmatch]
  have hsum_t : ∑ h ∈ Finset.Ico 1 d, (f (h - 1) - f h) = f 0 - f (d - 1) := by
    have hshift : ∑ h ∈ Finset.Ico 1 d, (f (h - 1) - f h) =
        ∑ k ∈ Finset.range (d - 1), (f k - f (k + 1)) := by
      refine Finset.sum_bij (fun h _ => h - 1) ?_ ?_ ?_ ?_
      · intro h hh; rw [Finset.mem_Ico] at hh; rw [Finset.mem_range]; omega
      · intro h₁ hh₁ h₂ hh₂ heq
        rw [Finset.mem_Ico] at hh₁ hh₂; omega
      · intro k hk; rw [Finset.mem_range] at hk
        exact ⟨k + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro h hh; rw [Finset.mem_Ico] at hh
        have : h - 1 + 1 = h := by omega
        rw [this]
    rw [hshift, Finset.sum_range_sub']
  rw [hsum_t]
  have hf0 : f 0 = Real.cos (Real.pi / (2 * (d : ℝ))) := by simp [f]
  have hfd : f (d - 1) = -Real.cos (Real.pi / (2 * (d : ℝ))) := by
    dsimp [f]
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
    have harg : Real.pi * (2 * ((d : ℝ) - 1) + 1) / (2 * (d : ℝ)) =
        Real.pi - Real.pi / (2 * (d : ℝ)) := by field_simp [hd_pos.ne']; ring
    rw [harg, Real.cos_pi_sub]
  rw [hf0, hfd, Real.cot_eq_cos_div_sin]
  field_simp [hsin_pos.ne']
  ring

/-- Normalization of the dual certificate weights (Eq. (8), Eq. (S11)–(S12)):
$\sum_{a < b} w_{ab} = 1$ for every $n \ge 1$. -/
theorem sum_certWeight_eq_one {n : ℕ} (hn : 1 ≤ n) :
    ∑ p : UpperPair (2 * n), certWeight n p.1.1 p.1.2 = 1 := by
  let d : ℕ := 2 * n
  have hd : 2 ≤ d := by dsimp [d]; omega
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hsin_sum :
      ∑ p : UpperPair d, Real.sin (Real.pi * ((p.1.2.val : ℝ) - (p.1.1.val : ℝ)) / (d : ℝ)) =
        ((d : ℝ) / 2) * Real.cot (Real.pi / (2 * (d : ℝ))) := by
    -- Group by `h = b - a ∈ Ico 1 d`
    have hgroup :
        ∑ p : UpperPair d, Real.sin (Real.pi * ((p.1.2.val : ℝ) - (p.1.1.val : ℝ)) / (d : ℝ)) =
          ∑ h ∈ Finset.Ico 1 d, ((d - h : ℕ) : ℝ) * Real.sin (Real.pi * (h : ℝ) / (d : ℝ)) := by
      have hfib := Finset.sum_fiberwise_of_maps_to
        (s := (Finset.univ : Finset (UpperPair d)))
        (t := Finset.Ico 1 d)
        (g := fun p : UpperPair d => p.1.2.val - p.1.1.val)
        (f := fun p : UpperPair d =>
          Real.sin (Real.pi * ((p.1.2.val : ℝ) - (p.1.1.val : ℝ)) / (d : ℝ)))
        (fun p _ => Finset.mem_Ico.mpr ⟨by have := p.2; omega, by have := p.1.2.isLt; omega⟩)
      rw [← hfib]
      refine Finset.sum_congr rfl fun h hh => ?_
      have hh_lo : 1 ≤ h := (Finset.mem_Ico.mp hh).1
      have hh_hi : h < d := (Finset.mem_Ico.mp hh).2
      have hconst : ∀ p ∈ Finset.univ.filter (fun p : UpperPair d => p.1.2.val - p.1.1.val = h),
          Real.sin (Real.pi * ((p.1.2.val : ℝ) - (p.1.1.val : ℝ)) / (d : ℝ)) =
            Real.sin (Real.pi * (h : ℝ) / (d : ℝ)) := by
        intro p hp
        have hdiff : p.1.2.val - p.1.1.val = h := (Finset.mem_filter.mp hp).2
        have hsub : (p.1.2.val : ℝ) - (p.1.1.val : ℝ) = (h : ℝ) := by
          rw [← hdiff, Nat.cast_sub p.2.le]
        rw [hsub]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      congr 1
      have hcard : (Finset.univ.filter (fun p : UpperPair d => p.1.2.val - p.1.1.val = h)).card =
          d - h := by
        rw [← Finset.card_range (d - h)]
        refine Finset.card_bij (fun p _ => p.1.1.val) ?_ ?_ ?_
        · intro p hp
          have hdiff : p.1.2.val - p.1.1.val = h := (Finset.mem_filter.mp hp).2
          have hb : p.1.2.val < d := p.1.2.isLt
          rw [Finset.mem_range]; omega
        · intro p₁ hp₁ p₂ hp₂ heq
          have h1 : p₁.1.2.val - p₁.1.1.val = h := (Finset.mem_filter.mp hp₁).2
          have h2 : p₂.1.2.val - p₂.1.1.val = h := (Finset.mem_filter.mp hp₂).2
          have hlt1 := p₁.2
          have hlt2 := p₂.2
          apply Subtype.ext; apply Prod.ext <;> exact Fin.ext (by omega)
        · intro a ha
          rw [Finset.mem_range] at ha
          refine ⟨⟨(⟨a, by omega⟩, ⟨a + h, by omega⟩), by change a < a + h; omega⟩, ?_, rfl⟩
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, by dsimp; omega⟩
      exact_mod_cast hcard
    rw [hgroup]
    -- Pair `h` with `d - h` using `sin(π (d - h) / d) = sin(π h / d)`
    have hrev :
        ∑ h ∈ Finset.Ico 1 d, ((d - h : ℕ) : ℝ) * Real.sin (Real.pi * (h : ℝ) / (d : ℝ)) =
          ∑ h ∈ Finset.Ico 1 d, (h : ℝ) * Real.sin (Real.pi * (h : ℝ) / (d : ℝ)) := by
      refine Finset.sum_bij (fun h _ => d - h) ?_ ?_ ?_ ?_
      · intro h hh; rw [Finset.mem_Ico] at hh ⊢; omega
      · intro h₁ hh₁ h₂ hh₂ heq; rw [Finset.mem_Ico] at hh₁ hh₂; omega
      · intro k hk; rw [Finset.mem_Ico] at hk
        exact ⟨d - k, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro h hh
        have hh' := Finset.mem_Ico.mp hh
        have harg : Real.pi * ((d - h : ℕ) : ℝ) / (d : ℝ) =
            Real.pi - Real.pi * (h : ℝ) / (d : ℝ) := by
          rw [Nat.cast_sub hh'.2.le]; field_simp [hd_pos.ne']
        rw [harg, Real.sin_pi_sub]
    have h2sum :
        2 * ∑ h ∈ Finset.Ico 1 d, ((d - h : ℕ) : ℝ) * Real.sin (Real.pi * (h : ℝ) / (d : ℝ)) =
          (d : ℝ) * ∑ h ∈ Finset.Ico 1 d, Real.sin (Real.pi * (h : ℝ) / (d : ℝ)) := by
      calc
        2 * ∑ h ∈ Finset.Ico 1 d, ((d - h : ℕ) : ℝ) * Real.sin (Real.pi * (h : ℝ) / (d : ℝ))
          = (∑ h ∈ Finset.Ico 1 d, ((d - h : ℕ) : ℝ) * Real.sin (Real.pi * (h : ℝ) / (d : ℝ))) +
            (∑ h ∈ Finset.Ico 1 d, (h : ℝ) * Real.sin (Real.pi * (h : ℝ) / (d : ℝ))) := by
              rw [← hrev]; ring
        _ = ∑ h ∈ Finset.Ico 1 d, (d : ℝ) * Real.sin (Real.pi * (h : ℝ) / (d : ℝ)) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun h hh => ?_
              have hh' := Finset.mem_Ico.mp hh
              rw [Nat.cast_sub hh'.2.le]; ring
        _ = (d : ℝ) * ∑ h ∈ Finset.Ico 1 d, Real.sin (Real.pi * (h : ℝ) / (d : ℝ)) :=
              (Finset.mul_sum ..).symm
    rw [sum_sin_pi_div_eq_cot hd] at h2sum
    linarith
  simp only [certWeight, ← Finset.mul_sum]
  have hd_eq : (2 * (n : ℝ)) = (d : ℝ) := by dsimp [d]; push_cast; ring
  have h4n : 4 * (n : ℝ) = 2 * (d : ℝ) := by rw [← hd_eq]; ring
  have hsum' : ∑ p : UpperPair (2 * n),
      Real.sin (Real.pi * ((p.1.2.val : ℝ) - (p.1.1.val : ℝ)) / (2 * (n : ℝ))) =
      ((2 * (n : ℝ)) / 2) * Real.cot (Real.pi / (4 * (n : ℝ))) := by
    rw [hd_eq, h4n]; exact hsin_sum
  rw [hsum']
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have htan_ne : Real.tan (Real.pi / (4 * (n : ℝ))) ≠ 0 := (tan_pi_div_four_mul_pos hn).ne'
  rw [← Real.tan_inv_eq_cot]
  field_simp [hn_pos.ne', htan_ne]

/-- **Rank-two dual certificate upper bound** (Main text Eq. (8), Supplemental Material
Eq. (S13)–(S18)): for any $n \ge 1$, any Majorana system $\gamma$, and any density operator $\rho$,
$\mathrm{Tr}(\rho H_w) \le \tan\!\left(\frac{\pi}{4n}\right)$. -/
theorem re_trace_mul_quadHamiltonian_certMatrix_le {n : ℕ} (hn : 1 ≤ n)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (γ : MajoranaSystem n ι)
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    (ρ * quadHamiltonian γ (certMatrix n)).trace.re ≤ Real.tan (Real.pi / (4 * (n : ℝ))) := by
  let d : ℕ := 2 * n
  have hd : 2 ≤ d := by dsimp [d]; omega
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let u : Fin d → ℝ := fun a => Real.cos (Real.pi * (a.val : ℝ) / (d : ℝ))
  let v : Fin d → ℝ := fun a => Real.sin (Real.pi * (a.val : ℝ) / (d : ℝ))
  -- Prove `u ⬝ᵥ v = 0`, `u ⬝ᵥ u = d / 2`, `v ⬝ᵥ v = d / 2` from `exp_two_pi_mul_int_div_sum`.
  have hexp0 : ∑ a : Fin d,
    Complex.exp (Complex.I * ((2 * Real.pi * (1 : ℤ) * a.val / d : ℝ) : ℂ)) = 0 :=
    exp_two_pi_mul_int_div_sum (by omega) (by
      rintro ⟨q, hq⟩
      have hd2 : (2 : ℤ) ≤ d := by exact_mod_cast hd
      have hq0 : q ≠ 0 := by intro h0; rw [h0, mul_zero] at hq; omega
      rcases lt_or_gt_of_ne hq0 with hneg | hpos <;> nlinarith)
  have hcos2 : ∑ a : Fin d, Real.cos (2 * Real.pi * (a.val : ℝ) / (d : ℝ)) = 0 := by
    have hre := congrArg Complex.re hexp0
    rw [Complex.re_sum, Complex.zero_re] at hre
    refine Eq.trans ?_ hre
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_comm Complex.I, Complex.exp_mul_I]
    simp only [Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re, Complex.sin_ofReal_re,
      Complex.I_re, mul_zero, Complex.sin_ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
    congr 1; ring
  have hsin2 : ∑ a : Fin d, Real.sin (2 * Real.pi * (a.val : ℝ) / (d : ℝ)) = 0 := by
    have him := congrArg Complex.im hexp0
    rw [Complex.im_sum, Complex.zero_im] at him
    refine Eq.trans ?_ him
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_comm Complex.I, Complex.exp_mul_I]
    simp only [Complex.add_im, Complex.cos_ofReal_im, Complex.mul_im, Complex.sin_ofReal_re,
      Complex.I_im, mul_one, Complex.sin_ofReal_im, Complex.I_re, mul_zero, add_zero, zero_add]
    congr 1; ring
  have huv_dot : u ⬝ᵥ v = 0 := by
    have h1 : u ⬝ᵥ v =
      (1 / 2 : ℝ) * ∑ a : Fin d, Real.sin (2 * Real.pi * (a.val : ℝ) / (d : ℝ)) := by
      rw [dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      dsimp only [u, v]
      have h2a : 2 * Real.pi * (a.val : ℝ) / (d : ℝ) = 2 * (Real.pi * (a.val : ℝ) / (d : ℝ)) := by
        ring
      rw [h2a, Real.sin_two_mul]; ring
    rw [h1, hsin2, mul_zero]
  have huu_dot : u ⬝ᵥ u = (n : ℝ) := by
    have h1 : u ⬝ᵥ u =
        (1 / 2 : ℝ) * ∑ a : Fin d, (1 + Real.cos (2 * Real.pi * (a.val : ℝ) / (d : ℝ))) := by
      rw [dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      dsimp only [u]
      have h2a : 2 * Real.pi * (a.val : ℝ) / (d : ℝ) = 2 * (Real.pi * (a.val : ℝ) / (d : ℝ)) := by
        ring
      rw [h2a, Real.cos_two_mul]; ring
    rw [h1, Finset.sum_add_distrib, hcos2, add_zero]
    simp [d]
  have hvv_dot : v ⬝ᵥ v = (n : ℝ) := by
    have h1 : v ⬝ᵥ v =
        (1 / 2 : ℝ) * ∑ a : Fin d, (1 - Real.cos (2 * Real.pi * (a.val : ℝ) / (d : ℝ))) := by
      rw [dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      dsimp only [v]
      have h2a : 2 * Real.pi * (a.val : ℝ) / (d : ℝ) = 2 * (Real.pi * (a.val : ℝ) / (d : ℝ)) := by
        ring
      rw [h2a, Real.cos_two_mul']
      linarith [Real.sin_sq_add_cos_sq (Real.pi * (a.val : ℝ) / (d : ℝ))]
    rw [h1, Finset.sum_sub_distrib, hcos2, sub_zero]
    simp [d]
  -- Define orthonormal vectors `û = (√n)⁻¹ • u`, `v̂ = (√n)⁻¹ • v` and their Clifford operators.
  let sn : ℝ := Real.sqrt n
  have hsn_pos : 0 < sn := Real.sqrt_pos.mpr hn_pos
  have hsn_sq : sn ^ 2 = n := Real.sq_sqrt hn_pos.le
  let uh : Fin (2 * n) → ℝ := fun a => sn⁻¹ * u a
  let vh : Fin (2 * n) → ℝ := fun a => sn⁻¹ * v a
  let g1 : Matrix ι ι ℂ := γ.cliffordVec uh
  let g2 : Matrix ι ι ℂ := γ.cliffordVec vh
  have huh_norm : uh ⬝ᵥ uh = 1 := by
    have h1 : uh ⬝ᵥ uh = sn⁻¹ * sn⁻¹ * (u ⬝ᵥ u) := by
      simp only [uh, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => by ring
    rw [h1, huu_dot, ← hsn_sq]; field_simp [hsn_pos.ne']
  have hvh_norm : vh ⬝ᵥ vh = 1 := by
    have h1 : vh ⬝ᵥ vh = sn⁻¹ * sn⁻¹ * (v ⬝ᵥ v) := by
      simp only [vh, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => by ring
    rw [h1, hvv_dot, ← hsn_sq]; field_simp [hsn_pos.ne']
  have huh_vh_dot : uh ⬝ᵥ vh = 0 := by
    have h1 : uh ⬝ᵥ vh = sn⁻¹ * sn⁻¹ * (u ⬝ᵥ v) := by
      simp only [uh, vh, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => by ring
    rw [h1, huv_dot, mul_zero]
  -- `g1, g2` are Hermitian, square to 1, and anticommute, so `K = i g1 g2` is Hermitian and `K^2 =
  -- 1`.
  have hg1_herm : g1.IsHermitian := γ.cliffordVec_isHermitian uh
  have hg2_herm : g2.IsHermitian := γ.cliffordVec_isHermitian vh
  have hg1_sq : g1 * g1 = 1 := by
    have h2 := γ.cliffordVec_anticomm uh uh
    rw [huh_norm, mul_one, ← two_smul ℂ (g1 * g1)] at h2
    exact smul_right_injective (Matrix ι ι ℂ) (by norm_num : (2 : ℂ) ≠ 0) (by simpa using h2)
  have hg2_sq : g2 * g2 = 1 := by
    have h2 := γ.cliffordVec_anticomm vh vh
    rw [hvh_norm, mul_one, ← two_smul ℂ (g2 * g2)] at h2
    exact smul_right_injective (Matrix ι ι ℂ) (by norm_num : (2 : ℂ) ≠ 0) (by simpa using h2)
  have hg12_anti : g1 * g2 = -(g2 * g1) := by
    have h0 := γ.cliffordVec_anticomm uh vh
    rw [huh_vh_dot, mul_zero, Complex.ofReal_zero, zero_smul] at h0
    exact eq_neg_of_add_eq_zero_left h0
  let K : Matrix ι ι ℂ := Complex.I • (g1 * g2)
  have hK_herm : K.IsHermitian := by
    dsimp only [K]
    rw [Matrix.IsHermitian, conjTranspose_smul, conjTranspose_mul, hg1_herm.eq, hg2_herm.eq,
      Complex.star_def, Complex.conj_I, ← neg_eq_iff_eq_neg.mpr hg12_anti, smul_neg, neg_smul,
      neg_neg]
  have hK_sq : K * K = 1 := by
    calc
      K * K = (Complex.I * Complex.I) • (g1 * (g2 * g1) * g2) := by
                simp only [K, smul_mul_smul_comm, Matrix.mul_assoc]
      _ = (-1 : ℂ) • (g1 * (-(g1 * g2)) * g2) := by
            rw [Complex.I_mul_I, ← neg_eq_iff_eq_neg.mpr hg12_anti]
      _ = (g1 * g1) * (g2 * g2) := by
            simp only [mul_neg, neg_mul, smul_neg, neg_smul, one_smul, neg_neg, Matrix.mul_assoc]
      _ = 1 := by rw [hg1_sq, hg2_sq, Matrix.one_mul]
  -- Show `quadHamiltonian γ (certMatrix n) = tan(π / (4n)) • K`!
  have hH_eq : quadHamiltonian γ (certMatrix n) =
      (Real.tan (Real.pi / (4 * (n : ℝ))) : ℂ) • K := by
    rw [quadHamiltonian_eq_half_sum γ (certMatrix_transpose n)]
    have hK_expand : K = (2⁻¹ : ℂ) •
        ∑ a : Fin (2 * n), ∑ b : Fin (2 * n), ((uh a * vh b -
          vh a * uh b : ℝ) : ℂ) • γ.quadOp a b := by
      have h1 : Complex.I • (g1 * g2) =
          ∑ a : Fin (2 * n), ∑ b : Fin (2 * n), ((uh a * vh b : ℝ) : ℂ) • γ.quadOp a b :=
        γ.I_smul_cliffordVec_mul uh vh
      have h2 : Complex.I • (g2 * g1) =
          ∑ a : Fin (2 * n), ∑ b : Fin (2 * n), ((vh a * uh b : ℝ) : ℂ) • γ.quadOp a b :=
        γ.I_smul_cliffordVec_mul vh uh
      have hK2 : (2 : ℂ) • K = Complex.I • (g1 * g2) - Complex.I • (g2 * g1) := by
        have hneg : g2 * g1 = -(g1 * g2) := by rw [hg12_anti, neg_neg]
        dsimp only [K]
        rw [hneg, smul_neg, sub_neg_eq_add, two_smul]
      rw [h1, h2] at hK2
      have hsub :
          (∑ a : Fin (2 * n), ∑ b : Fin (2 * n), ((uh a * vh b : ℝ) : ℂ) • γ.quadOp a b) -
          (∑ a : Fin (2 * n), ∑ b : Fin (2 * n), ((vh a * uh b : ℝ) : ℂ) • γ.quadOp a b) =
          ∑ a : Fin (2 * n), ∑ b : Fin (2 * n), ((uh a * vh b -
            vh a * uh b : ℝ) : ℂ) • γ.quadOp a b := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← sub_smul]; push_cast; rfl
      rw [hsub] at hK2
      have := congrArg (fun M => (2⁻¹ : ℂ) • M) hK2
      simpa [smul_smul] using this
    rw [hK_expand, smul_comm]
    congr 1
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [smul_smul]
    congr 1
    have htrig : Real.sin (Real.pi * ((b.val : ℝ) - (a.val : ℝ)) / (2 * (n : ℝ))) =
        u a * v b - v a * u b := by
      have hsub : Real.pi * ((b.val : ℝ) - (a.val : ℝ)) / (2 * (n : ℝ)) =
          Real.pi * (b.val : ℝ) / (2 * (n : ℝ)) - Real.pi * (a.val : ℝ) / (2 * (n : ℝ)) := by ring
      rw [hsub, Real.sin_sub]
      dsimp only [u, v, d]
      push_cast; ring
    have hcoeff : certMatrix n a b =
        Real.tan (Real.pi / (4 * (n : ℝ))) * (uh a * vh b - vh a * uh b) := by
      simp only [certMatrix, of_apply, certWeight, htrig, uh, vh]
      have hinv : sn⁻¹ * sn⁻¹ = (n : ℝ)⁻¹ := by
        rw [← mul_inv, ← sq, hsn_sq]
      calc
        2 * Real.tan (Real.pi / (4 * (n : ℝ))) / (2 * (n : ℝ)) * (u a * v b - v a * u b)
          = Real.tan (Real.pi / (4 * (n : ℝ))) * ((n : ℝ)⁻¹ * (u a * v b - v a * u b)) := by
              field_simp [hn_pos.ne']
        _ = Real.tan (Real.pi / (4 * (n : ℝ))) * (sn⁻¹ * sn⁻¹ * (u a * v b - v a * u b)) := by
              rw [hinv]
        _ = _ := by ring
    rw [hcoeff]; push_cast; rfl
  rw [hH_eq, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  have hK_le : (ρ * K).trace.re ≤ 1 :=
    (abs_le.mp (abs_re_trace_mul_le_one_of_binary hρ hK_herm hK_sq)).2
  have htan_nn : 0 ≤ Real.tan (Real.pi / (4 * (n : ℝ))) := (tan_pi_div_four_mul_pos hn).le
  nlinarith

/-! ### Target-specific and universal Majorana margins, and Theorem 1 -/

/-- For $n \ge 1$, the set of upper pairs $a < b$ in $\mathrm{Fin}(2n)$ is nonempty. -/
theorem upperPair_nonempty {n : ℕ} (hn : 1 ≤ n) :
    (Finset.univ : Finset (UpperPair (2 * n))).Nonempty :=
  ⟨⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by change (0 : ℕ) < 1; norm_num⟩, Finset.mem_univ _⟩

/-- Minimum aligned quadratic-Majorana expectation value $\min_{a < b} x_{ab} \mathrm{Tr}(\rho
A_{ab})$ for a state $\rho$ and target sign pattern $x$. -/
@[expose] noncomputable def majoranaStateMargin {n : ℕ} (hn : 1 ≤ n)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (γ : MajoranaSystem n ι) (x : UpperPair (2 * n) → Bool) (ρ : Matrix ι ι ℂ) : ℝ :=
  Finset.univ.inf' (upperPair_nonempty hn) fun p =>
    signVal (x p) * (ρ * γ.quadOp p.1.1 p.1.2).trace.re

/-- Target-specific Majorana margin $\delta_x = \sup_{\rho} \min_{a < b} x_{ab}
\mathrm{Tr}(\rho A_{ab})$ (Main text Eq. (4), Supplemental Material Eq. (S5)). -/
@[expose] noncomputable def majoranaTargetMargin {n : ℕ} (hn : 1 ≤ n)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (γ : MajoranaSystem n ι) (x : UpperPair (2 * n) → Bool) : ℝ :=
  sSup { r : ℝ | ∃ ρ : Matrix ι ι ℂ, IsDensityMatrix ρ ∧ r = majoranaStateMargin hn γ x ρ }

/-- Universal quadratic-Majorana margin $\Delta_{\mathrm{Maj}}(n) = \min_x \delta_x$
(Main text Eq. (4)). -/
@[expose] noncomputable def universalMajoranaMargin {n : ℕ} (hn : 1 ≤ n)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (γ : MajoranaSystem n ι) : ℝ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨transitivePattern (2 * n)⟩)
    (majoranaTargetMargin hn γ)

private theorem majoranaStateMargin_le_one {n : ℕ} (hn : 1 ≤ n)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (γ : MajoranaSystem n ι) (x : UpperPair (2 * n) → Bool)
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    majoranaStateMargin hn γ x ρ ≤ 1 := by
  let p0 : UpperPair (2 * n) :=
    ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by change (0 : ℕ) < 1; norm_num⟩
  calc
    majoranaStateMargin hn γ x ρ
      ≤ signVal (x p0) * (ρ * γ.quadOp p0.1.1 p0.1.2).trace.re :=
          Finset.inf'_le _ (Finset.mem_univ p0)
    _ ≤ |signVal (x p0) * (ρ * γ.quadOp p0.1.1 p0.1.2).trace.re| := le_abs_self _
    _ = |(ρ * γ.quadOp p0.1.1 p0.1.2).trace.re| := by rw [abs_mul, abs_signVal, one_mul]
    _ ≤ 1 := abs_re_trace_mul_le_one_of_binary hρ
          (γ.quadOp_isHermitian (ne_of_lt p0.2)) (γ.quadOp_mul_self (ne_of_lt p0.2))

/-- **Feasible covariance-ray lower bound** (Main text Eq. (6), Supplemental Material Eq. (S7)):
for every sign pattern $x$, $\delta_x \ge 1 / \|T_x\|_{\mathrm{op}}$, achieved by a fermionic
Gaussian state with covariance matrix $T_x / \|T_x\|_{\mathrm{op}}$. -/
theorem inv_opNorm_le_majoranaTargetMargin {n : ℕ} (hn : 1 ≤ n)
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (γ : MajoranaSystem n ι) (x : UpperPair (2 * n) → Bool) :
    ‖tournamentMatrix x‖⁻¹ ≤ majoranaTargetMargin hn γ x := by
  have hd : 2 ≤ 2 * n := by omega
  have hTne := tournamentMatrix_ne_zero hd x
  have hΓ_mem : ‖tournamentMatrix x‖⁻¹ • tournamentMatrix x ∈ covarianceBody n :=
    inv_opNorm_smul_mem_covarianceBody (tournamentMatrix_transpose x) hTne
  obtain ⟨σ, hσ_g, hσ_cov⟩ := exists_fermionicGaussian_covarianceMatrix_eq γ hΓ_mem
  have hσ_dens := hσ_g.isDensityMatrix
  have hval : majoranaStateMargin hn γ x σ = ‖tournamentMatrix x‖⁻¹ := by
    apply le_antisymm
    · let p0 : UpperPair (2 * n) :=
        ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by change (0 : ℕ) < 1; norm_num⟩
      have h1 := Finset.inf'_le (f := fun p : UpperPair (2 * n) =>
        signVal (x p) * (σ * γ.quadOp p.1.1 p.1.2).trace.re) (Finset.mem_univ p0)
      have hcov0 : (σ * γ.quadOp p0.1.1 p0.1.2).trace.re =
          ‖tournamentMatrix x‖⁻¹ * signVal (x p0) := by
        have h := congrFun (congrFun hσ_cov p0.1.1) p0.1.2
        have hne : p0.1.1 ≠ p0.1.2 := ne_of_lt p0.2
        rw [covarianceMatrix_apply_of_ne γ σ hne, Matrix.smul_apply, smul_eq_mul,
          tournamentMatrix_apply_of_lt x p0.2] at h
        exact h
      rw [hcov0] at h1
      calc
        majoranaStateMargin hn γ x σ
          ≤ signVal (x p0) * (‖tournamentMatrix x‖⁻¹ * signVal (x p0)) := h1
        _ = ‖tournamentMatrix x‖⁻¹ * (signVal (x p0) * signVal (x p0)) := by ring
        _ = ‖tournamentMatrix x‖⁻¹ := by rw [signVal_mul_self, mul_one]
    · refine Finset.le_inf' _ _ fun p _ => ?_
      have hcovp : (σ * γ.quadOp p.1.1 p.1.2).trace.re =
          ‖tournamentMatrix x‖⁻¹ * signVal (x p) := by
        have h := congrFun (congrFun hσ_cov p.1.1) p.1.2
        have hne : p.1.1 ≠ p.1.2 := ne_of_lt p.2
        rw [covarianceMatrix_apply_of_ne γ σ hne, Matrix.smul_apply, smul_eq_mul,
          tournamentMatrix_apply_of_lt x p.2] at h
        exact h
      rw [hcovp]
      exact le_of_eq <| by
        calc
          ‖tournamentMatrix x‖⁻¹ = ‖tournamentMatrix x‖⁻¹ * (signVal (x p) * signVal (x p)) := by
            rw [signVal_mul_self, mul_one]
          _ = signVal (x p) * (‖tournamentMatrix x‖⁻¹ * signVal (x p)) := by ring
  have hbdd : BddAbove { r : ℝ | ∃ ρ : Matrix ι ι ℂ, IsDensityMatrix ρ ∧
      r = majoranaStateMargin hn γ x ρ } :=
    ⟨1, by rintro r ⟨ρ, hρ, rfl⟩; exact majoranaStateMargin_le_one hn γ x hρ⟩
  rw [← hval]
  exact le_csSup hbdd ⟨σ, hσ_dens, rfl⟩

/-- Upper bound for the transitive target: $\delta_{\mathrm{tr}} \le \tan(\pi / (4n))$. -/
theorem majoranaTargetMargin_transitive_le {n : ℕ} (hn : 1 ≤ n)
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (γ : MajoranaSystem n ι) :
    majoranaTargetMargin hn γ (transitivePattern (2 * n)) ≤ Real.tan (Real.pi / (4 * (n : ℝ))) := by
  have hne : { r : ℝ | ∃ ρ : Matrix ι ι ℂ, IsDensityMatrix ρ ∧
      r = majoranaStateMargin hn γ (transitivePattern (2 * n)) ρ }.Nonempty := by
    refine ⟨majoranaStateMargin hn γ (transitivePattern (2 * n))
      (canonicalGaussianState γ 0), canonicalGaussianState γ 0,
      isDensityMatrix_canonicalGaussianState γ (fun _ => by simp), rfl⟩
  refine csSup_le hne ?_
  rintro r ⟨ρ, hρ, rfl⟩
  have hsum :
      majoranaStateMargin hn γ (transitivePattern (2 * n)) ρ ≤
        (ρ * quadHamiltonian γ (certMatrix n)).trace.re := by
    calc
      majoranaStateMargin hn γ (transitivePattern (2 * n)) ρ
        = (∑ p : UpperPair (2 * n), certWeight n p.1.1 p.1.2) *
            majoranaStateMargin hn γ (transitivePattern (2 * n)) ρ := by
            rw [sum_certWeight_eq_one hn, one_mul]
      _ = ∑ p : UpperPair (2 * n), certWeight n p.1.1 p.1.2 *
            majoranaStateMargin hn γ (transitivePattern (2 * n)) ρ := Finset.sum_mul ..
      _ ≤ ∑ p : UpperPair (2 * n), certWeight n p.1.1 p.1.2 *
            (ρ * γ.quadOp p.1.1 p.1.2).trace.re := by
            refine Finset.sum_le_sum fun p _ => ?_
            have hle : majoranaStateMargin hn γ (transitivePattern (2 * n)) ρ ≤
                (ρ * γ.quadOp p.1.1 p.1.2).trace.re := by
              have h1 : majoranaStateMargin hn γ (transitivePattern (2 * n)) ρ ≤
                  signVal (transitivePattern (2 * n) p) * (ρ * γ.quadOp p.1.1 p.1.2).trace.re :=
                Finset.inf'_le _ (Finset.mem_univ p)
              simpa only [transitivePattern_apply, signVal_false, one_mul] using h1
            exact mul_le_mul_of_nonneg_left hle (certWeight_pos hn p.2).le
      _ = (ρ * quadHamiltonian γ (certMatrix n)).trace.re := by
            rw [re_trace_mul_quadHamiltonian]
            have hpair :
                ∑ p : UpperPair (2 * n), certWeight n p.1.1 p.1.2 *
                    (ρ * γ.quadOp p.1.1 p.1.2).trace.re =
                  ∑ a : Fin (2 * n), ∑ b ∈ Finset.univ.filter (fun b : Fin (2 * n) => a < b),
                    certWeight n a b * (ρ * γ.quadOp a b).trace.re := by
              let S : Finset (Fin (2 * n) × Fin (2 * n)) := Finset.univ.filter fun q => q.1 < q.2
              let e : UpperPair (2 * n) ≃ S := Equiv.subtypeEquivRight fun q => by simp [S]
              rw [Fintype.sum_equiv e
                (fun p : UpperPair (2 * n) =>
                  certWeight n p.1.1 p.1.2 * (ρ * γ.quadOp p.1.1 p.1.2).trace.re)
                (fun q : S => certWeight n q.1.1 q.1.2 * (ρ * γ.quadOp q.1.1 q.1.2).trace.re)
                (fun _ => rfl)]
              rw [Finset.sum_coe_sort S
                (fun q : Fin (2 * n) × Fin (2 * n) =>
                  certWeight n q.1 q.2 * (ρ * γ.quadOp q.1 q.2).trace.re),
                Finset.sum_filter, Fintype.sum_prod_type]
              refine Finset.sum_congr rfl fun a _ => (Finset.sum_filter _ _).symm
            rw [hpair]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            simp [certMatrix]
  exact hsum.trans (re_trace_mul_quadHamiltonian_certMatrix_le hn γ hρ)

/-- Switching and relabeling preserve the target-specific Majorana margin $\delta_x$
(Supplemental Material §SII.B). -/
theorem majoranaTargetMargin_eq_of_isSwitchingRelabelingEquiv {n : ℕ} (hn : 1 ≤ n)
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (γ : MajoranaSystem n ι)
    {x y : UpperPair (2 * n) → Bool}
    (h : IsSwitchingRelabelingEquiv (tournamentMatrix x) (tournamentMatrix y)) :
    majoranaTargetMargin hn γ x = majoranaTargetMargin hn γ y := by
  have hle : ∀ (a b : UpperPair (2 * n) → Bool),
      IsSwitchingRelabelingEquiv (tournamentMatrix a) (tournamentMatrix b) →
      majoranaTargetMargin hn γ a ≤ majoranaTargetMargin hn γ b := by
    intro a b hab
    rcases hab with ⟨π, s, hπs⟩
    let Q : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ := π.permMatrix ℝ * switchDiag s
    have hQ : Q ∈ Matrix.orthogonalGroup (Fin (2 * n)) ℝ :=
      Submonoid.mul_mem _ (permMatrix_mem_orthogonalGroup π) (switchDiag_mem_orthogonalGroup s)
    have hQ_entry : ∀ (M : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (i j : Fin (2 * n)),
        (Q * M * Qᵀ) i j = signVal (s (π i)) * M (π i) (π j) * signVal (s (π j)) := by
      intro M i j
      have hL : ∀ (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (r c : Fin (2 * n)),
          (π.permMatrix ℝ * A) r c = A (π r) c := by
        intro A r c
        rw [Matrix.mul_apply, Finset.sum_eq_single (π r)]
        · simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def]
        · intro k _ hk
          simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def,
            hk.symm]
        · intro h; exact absurd (mem_univ _) h
      have hR : ∀ (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (r c : Fin (2 * n)),
          (A * (π.permMatrix ℝ)ᵀ) r c = A r (π c) := by
        intro A r c
        rw [Matrix.mul_apply, Finset.sum_eq_single (π c)]
        · simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def]
        · intro k _ hk
          simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def,
            hk.symm]
        · intro h; exact absurd (mem_univ _) h
      have hQeq : Q * M * Qᵀ =
          (π.permMatrix ℝ * (switchDiag s * M * switchDiag s)) * (π.permMatrix ℝ)ᵀ := by
        simp only [Q, transpose_mul, switchDiag_transpose, Matrix.mul_assoc]
      rw [hQeq, hR, hL, switchDiag_mul_mul_switchDiag_apply]
    have hTb : ∀ i j : Fin (2 * n),
        tournamentMatrix b i j =
          signVal (s (π i)) * tournamentMatrix a (π i) (π j) * signVal (s (π j)) := by
      intro i j
      have hQeq : Q * tournamentMatrix a * Qᵀ = tournamentMatrix b := by
        simpa [Q, transpose_mul, switchDiag_transpose, Matrix.mul_assoc] using hπs
      rw [← hQeq, hQ_entry]
    have hne : { r : ℝ | ∃ ρ : Matrix ι ι ℂ, IsDensityMatrix ρ ∧
        r = majoranaStateMargin hn γ a ρ }.Nonempty :=
      ⟨_, canonicalGaussianState γ 0,
        isDensityMatrix_canonicalGaussianState γ (fun _ => by simp), rfl⟩
    have hbdd : BddAbove { r : ℝ | ∃ ρ : Matrix ι ι ℂ, IsDensityMatrix ρ ∧
        r = majoranaStateMargin hn γ b ρ } :=
      ⟨1, by rintro r ⟨ρ, hρ, rfl⟩; exact majoranaStateMargin_le_one hn γ b hρ⟩
    refine csSup_le hne ?_
    rintro r ⟨ρ, hρ, rfl⟩
    let Γ' := Q * covarianceMatrix γ ρ * Qᵀ
    have hΓ'_mem : Γ' ∈ covarianceBody n :=
      covarianceBody_orthogonal_conj hQ (covarianceMatrix_mem_covarianceBody γ hρ)
    obtain ⟨σ, hσ_g, hσ_cov⟩ := exists_fermionicGaussian_covarianceMatrix_eq γ hΓ'_mem
    have hσ_dens := hσ_g.isDensityMatrix
    have hmar : majoranaStateMargin hn γ a ρ ≤ majoranaStateMargin hn γ b σ := by
      refine Finset.le_inf' _ _ fun p _ => ?_
      have hp_ne : p.1.1 ≠ p.1.2 := ne_of_lt p.2
      have hcov_p : (σ * γ.quadOp p.1.1 p.1.2).trace.re = Γ' p.1.1 p.1.2 := by
        have h := congrFun (congrFun hσ_cov p.1.1) p.1.2
        rwa [covarianceMatrix_apply_of_ne γ σ hp_ne] at h
      have hsign_p : signVal (b p) = tournamentMatrix b p.1.1 p.1.2 :=
        (tournamentMatrix_apply_of_lt b p.2).symm
      rw [hcov_p, hsign_p, hTb]
      dsimp only [Γ']
      rw [hQ_entry]
      have hprod_eq :
          (signVal (s (π p.1.1)) * tournamentMatrix a (π p.1.1) (π p.1.2) *
              signVal (s (π p.1.2))) *
            (signVal (s (π p.1.1)) * covarianceMatrix γ ρ (π p.1.1) (π p.1.2) *
              signVal (s (π p.1.2))) =
            tournamentMatrix a (π p.1.1) (π p.1.2) * covarianceMatrix γ ρ (π p.1.1) (π p.1.2) := by
        have h1 := signVal_mul_self (s (π p.1.1))
        have h2 := signVal_mul_self (s (π p.1.2))
        calc
          _ = (signVal (s (π p.1.1)) * signVal (s (π p.1.1))) *
              (signVal (s (π p.1.2)) * signVal (s (π p.1.2))) *
              (tournamentMatrix a (π p.1.1) (π p.1.2) *
                covarianceMatrix γ ρ (π p.1.1) (π p.1.2)) := by ring
          _ = _ := by rw [h1, h2, one_mul, one_mul]
      rw [hprod_eq]
      have hπ_ne : π p.1.1 ≠ π p.1.2 := fun h => hp_ne (π.injective h)
      rcases lt_or_gt_of_ne hπ_ne with hlt | hgt
      · let q : UpperPair (2 * n) := ⟨(π p.1.1, π p.1.2), hlt⟩
        have hcov_q : covarianceMatrix γ ρ (π p.1.1) (π p.1.2) =
            (ρ * γ.quadOp q.1.1 q.1.2).trace.re :=
          covarianceMatrix_apply_of_ne γ ρ hπ_ne
        rw [tournamentMatrix_apply_of_lt a hlt, hcov_q]
        exact Finset.inf'_le (f := fun r : UpperPair (2 * n) =>
          signVal (a r) * (ρ * γ.quadOp r.1.1 r.1.2).trace.re) (Finset.mem_univ q)
      · let q : UpperPair (2 * n) := ⟨(π p.1.2, π p.1.1), hgt⟩
        have hcov_q : covarianceMatrix γ ρ (π p.1.1) (π p.1.2) =
            -(ρ * γ.quadOp q.1.1 q.1.2).trace.re := by
          have hsk := congrFun (congrFun (covarianceMatrix_transpose γ ρ) (π p.1.2)) (π p.1.1)
          simp only [transpose_apply, Matrix.neg_apply] at hsk
          rw [hsk, covarianceMatrix_apply_of_ne γ ρ (Ne.symm hπ_ne)]
        rw [tournamentMatrix_apply_of_gt a hgt, hcov_q, neg_mul_neg]
        exact Finset.inf'_le (f := fun r : UpperPair (2 * n) =>
          signVal (a r) * (ρ * γ.quadOp r.1.1 r.1.2).trace.re) (Finset.mem_univ q)
    exact hmar.trans (le_csSup hbdd ⟨σ, hσ_dens, rfl⟩)
  exact le_antisymm (hle x y h) (hle y x (isSwitchingRelabelingEquiv_symm h))

/-- **Theorem 1 (Exact Majorana margin)** (`\label{thm:exact-majorana}`, Main text Eq. (1),
Eq. (5), and Supplemental Material §SII): for the complete quadratic-Majorana family on $n \ge 1$
qubits (any nonempty Majorana representation $\gamma$),
1. $\Delta_{\mathrm{Maj}}(n) = \tan\!\left(\frac{\pi}{4n}\right)$,
2. the minimizing target sign patterns $x$ ($\delta_x = \Delta_{\mathrm{Maj}}(n)$) are
   precisely those whose tournament matrix $T_x$ is equivalent under switching and relabeling to
   the transitive tournament $T_{\mathrm{tr}}$. -/
theorem exact_majorana_margin {n : ℕ} (hn : 1 ≤ n)
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (γ : MajoranaSystem n ι) :
    universalMajoranaMargin hn γ = Real.tan (Real.pi / (4 * (n : ℝ))) ∧
    (∀ x : UpperPair (2 * n) → Bool,
      majoranaTargetMargin hn γ x = Real.tan (Real.pi / (4 * (n : ℝ))) ↔
        IsSwitchingRelabelingEquiv (tournamentMatrix x) (transitiveTournament (2 * n))) := by
  have hd : 2 ≤ 2 * n := by omega
  have h4n : 2 * ((2 * n : ℕ) : ℝ) = 4 * (n : ℝ) := by push_cast; ring
  have hcot_pos : 0 < Real.cot (Real.pi / (4 * (n : ℝ))) := by
    rw [← Real.tan_inv_eq_cot]
    exact inv_pos.mpr (tan_pi_div_four_mul_pos hn)
  have hlower_all : ∀ x : UpperPair (2 * n) → Bool,
      Real.tan (Real.pi / (4 * (n : ℝ))) ≤ majoranaTargetMargin hn γ x := by
    intro x
    have hdeng := (tournament_opNorm_le_cot_and_eq_iff hd x).1
    rw [h4n] at hdeng
    have hnorm_pos : 0 < ‖tournamentMatrix x‖ :=
      norm_pos_iff.mpr (tournamentMatrix_ne_zero hd x)
    have hinv : Real.tan (Real.pi / (4 * (n : ℝ))) ≤ ‖tournamentMatrix x‖⁻¹ := by
      rw [← Real.cot_inv_eq_tan]
      exact inv_anti₀ hnorm_pos hdeng
    exact hinv.trans (inv_opNorm_le_majoranaTargetMargin hn γ x)
  have htr_eq :
      majoranaTargetMargin hn γ (transitivePattern (2 * n)) =
        Real.tan (Real.pi / (4 * (n : ℝ))) :=
    le_antisymm (majoranaTargetMargin_transitive_le hn γ) (hlower_all (transitivePattern (2 * n)))
  have hDelta : universalMajoranaMargin hn γ = Real.tan (Real.pi / (4 * (n : ℝ))) := by
    apply le_antisymm
    · calc
        universalMajoranaMargin hn γ
          ≤ majoranaTargetMargin hn γ (transitivePattern (2 * n)) :=
              Finset.inf'_le _ (Finset.mem_univ _)
        _ = Real.tan (Real.pi / (4 * (n : ℝ))) := htr_eq
    · exact Finset.le_inf' _ _ fun x _ => hlower_all x
  refine ⟨hDelta, fun x => ?_⟩
  constructor
  · intro hxe
    have hdeng := tournament_opNorm_le_cot_and_eq_iff hd x
    rw [h4n] at hdeng
    rw [← hdeng.2]
    apply le_antisymm hdeng.1
    by_contra hlt
    push Not at hlt
    have hnorm_pos : 0 < ‖tournamentMatrix x‖ :=
      norm_pos_iff.mpr (tournamentMatrix_ne_zero hd x)
    have hinv_gt : Real.tan (Real.pi / (4 * (n : ℝ))) < ‖tournamentMatrix x‖⁻¹ := by
      rw [← Real.cot_inv_eq_tan]
      exact inv_strictAnti₀ hnorm_pos hlt
    have hle := inv_opNorm_le_majoranaTargetMargin hn γ x
    linarith
  · intro hequiv
    rw [majoranaTargetMargin_eq_of_isSwitchingRelabelingEquiv hn γ hequiv, htr_eq]

/-! ### Non-asymptotic bounds, asymptotics, and concrete exact values ($n = 1, 2, 3$) -/

/-- Explicit two-sided $\Theta(n^{-1})$ bounds on $\Delta_{\mathrm{Maj}}(n) = \tan(\pi/(4n))$
valid for all $n \ge 1$: $\frac{\pi}{4n} \le \tan\!\left(\frac{\pi}{4n}\right) \le \frac{1}{n}$. -/
theorem tan_pi_div_four_mul_bounds {n : ℕ} (hn : 1 ≤ n) :
    Real.pi / (4 * (n : ℝ)) ≤ Real.tan (Real.pi / (4 * (n : ℝ))) ∧
    Real.tan (Real.pi / (4 * (n : ℝ))) ≤ 1 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set x : ℝ := Real.pi / (4 * (n : ℝ))
  have hx_pos : 0 < x := by positivity
  have hx_le : x ≤ Real.pi / 4 := by
    dsimp [x]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [Real.pi_pos]
  have hx_lt : x < Real.pi / 2 := lt_of_le_of_lt hx_le (by linarith [Real.pi_pos])
  constructor
  · -- `x ≤ tan x` on `[0, π/2)` via derivative of `tan t - t`
    have hmono : MonotoneOn (fun t : ℝ => Real.tan t - t) (Set.Icc 0 x) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
      · refine ContinuousOn.sub ?_ continuousOn_id
        intro t ht
        have hcos : Real.cos t ≠ 0 :=
          (Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos],
            by linarith [ht.2, hx_lt]⟩).ne'
        exact (Real.hasDerivAt_tan hcos).continuousAt.continuousWithinAt
      · refine DifferentiableOn.sub ?_ differentiableOn_id
        intro t ht
        rw [interior_Icc] at ht
        have hcos : Real.cos t ≠ 0 :=
          (Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos],
            by linarith [ht.2, hx_lt]⟩).ne'
        exact (Real.hasDerivAt_tan hcos).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have hcos : Real.cos t ≠ 0 :=
          (Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos],
            by linarith [ht.2, hx_lt]⟩).ne'
        have hd : HasDerivAt (fun s : ℝ => Real.tan s - s) (1 / Real.cos t ^ 2 - 1) t :=
          (Real.hasDerivAt_tan hcos).sub (hasDerivAt_id t)
        rw [hd.deriv]
        have hcsq_le : Real.cos t ^ 2 ≤ 1 := by
          have h1 := Real.cos_sq_le_one t; exact h1
        have hcsq_pos : 0 < Real.cos t ^ 2 := sq_pos_of_ne_zero hcos
        rw [sub_nonneg, le_div_iff₀ hcsq_pos, one_mul]
        exact hcsq_le
    have h0x := hmono (Set.left_mem_Icc.mpr hx_pos.le) (Set.right_mem_Icc.mpr hx_pos.le) hx_pos.le
    simp only [Real.tan_zero, sub_zero] at h0x
    linarith
  · -- `tan x ≤ (4 / π) * x = 1 / n` on `[0, π/4]` via monotonicity of `t ↦ tan t - (4/π) t`?
    -- Actually `f(t) = (4/π) t - tan t` has `f(0) = f(π/4) = 0` and `f''(t) = -2 tan t / cos^2 t ≤
    -- 0`,
    -- i.e. `tan` is convex on `[0, π/4]`! Show directly `x * cos x ≤ sin x`? Even simpler:
    -- `t ↦ tan t / t` is increasing on `(0, π/4]` because `(tan t / t)' = (t - sin t cos t)/(t²
    -- cos² t) ≥ 0`!
    have hmono : MonotoneOn (fun t : ℝ => Real.tan t / t) (Set.Icc x (Real.pi / 4)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc x (Real.pi / 4))
      · refine ContinuousOn.div ?_ continuousOn_id (fun t ht => (lt_of_lt_of_le hx_pos ht.1).ne')
        intro t ht
        have hcos : Real.cos t ≠ 0 :=
          (Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, hx_pos, Real.pi_pos],
            by linarith [ht.2, Real.pi_pos]⟩).ne'
        exact (Real.hasDerivAt_tan hcos).continuousAt.continuousWithinAt
      · refine DifferentiableOn.div ?_ differentiableOn_id
          (fun t ht => by rw [interior_Icc] at ht; exact (hx_pos.trans ht.1).ne')
        intro t ht
        rw [interior_Icc] at ht
        have hcos : Real.cos t ≠ 0 :=
          (Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, hx_pos, Real.pi_pos],
            by linarith [ht.2, Real.pi_pos]⟩).ne'
        exact (Real.hasDerivAt_tan hcos).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have ht_pos : 0 < t := hx_pos.trans ht.1
        have hcos_pos : 0 < Real.cos t :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith [ht_pos, Real.pi_pos],
            by linarith [ht.2, Real.pi_pos]⟩
        have hd : HasDerivAt (fun s : ℝ => Real.tan s / s)
            ((1 / Real.cos t ^ 2 * t - Real.tan t * 1) / t ^ 2) t :=
          (Real.hasDerivAt_tan hcos_pos.ne').div (hasDerivAt_id t) ht_pos.ne'
        rw [hd.deriv]
        refine div_nonneg ?_ (sq_nonneg t)
        rw [Real.tan_eq_sin_div_cos, mul_one, sub_nonneg]
        have hsin_le : Real.sin t ≤ t := Real.sin_le ht_pos.le
        have hcos_le : Real.cos t ≤ 1 := Real.cos_le_one t
        have hmul : Real.sin t * Real.cos t ≤ t := by
          have hsin_nn : 0 ≤ Real.sin t :=
            (Real.sin_pos_of_pos_of_lt_pi ht_pos (by linarith [ht.2, Real.pi_pos])).le
          nlinarith
        rw [div_le_iff₀ hcos_pos]
        have h2 : 1 / Real.cos t ^ 2 * t * Real.cos t = t / Real.cos t := by
          field_simp [hcos_pos.ne']
        rw [h2, le_div_iff₀ hcos_pos]
        exact hmul
    have hle := hmono (Set.left_mem_Icc.mpr hx_le) (Set.right_mem_Icc.mpr hx_le) hx_le
    dsimp only at hle
    rw [Real.tan_pi_div_four] at hle
    have hx_eq : x / (Real.pi / 4) = 1 / (n : ℝ) := by
      dsimp [x]; field_simp [Real.pi_ne_zero, hn_pos.ne']
    rw [div_le_iff₀ hx_pos] at hle
    have hrhs : 1 / (Real.pi / 4) * x = 1 / (n : ℝ) := by
      dsimp [x]; field_simp [Real.pi_ne_zero, hn_pos.ne']
    linarith

/-- Exact asymptotic equivalence $\Delta_{\mathrm{Maj}}(n) \sim \frac{\pi}{4n}$ as $n \to \infty$
(Main text Eq. (1)). -/
theorem tan_pi_div_four_mul_tendsto_one :
    Filter.Tendsto
      (fun n : ℕ => Real.tan (Real.pi / (4 * (n : ℝ))) / (Real.pi / (4 * (n : ℝ))))
      Filter.atTop (nhds 1) := by
  have hzero : Filter.Tendsto (fun n : ℕ => Real.pi / (4 * (n : ℝ))) Filter.atTop (nhds 0) := by
    have hinv : Filter.Tendsto (fun n : ℕ => (n : ℝ)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have h1 := hinv.const_mul (Real.pi / 4)
    simp only [mul_zero] at h1
    refine h1.congr fun n => ?_
    ring
  have htan_deriv : HasDerivAt Real.tan 1 0 := by
    simpa [Real.cos_zero] using Real.hasDerivAt_tan (by simp : Real.cos 0 ≠ 0)
  have hslope : Filter.Tendsto (fun t : ℝ => Real.tan t / t) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 1)
    := by
    have h : Filter.Tendsto (fun t : ℝ => t⁻¹ * Real.tan t) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 1) := by
      simpa [slope_def_field, Real.tan_zero] using htan_deriv.tendsto_slope_zero
    exact h.congr fun t => (div_eq_inv_mul (Real.tan t) t).symm
  have hwithin : Filter.Tendsto (fun n : ℕ => Real.pi / (4 * (n : ℝ))) Filter.atTop
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨hzero, Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    exact Set.mem_compl_singleton_iff.mpr (by positivity)
  exact hslope.comp hwithin

/-- Exact closed-form values for $n = 1, 2, 3$ (matching Supplemental Material §SVIII numerical
spot checks: $\tan(\pi/4) = 1$, $\tan(\pi/8) = \sqrt{2} - 1$, $\tan(\pi/12) = 2 - \sqrt{3}$). -/
theorem exact_majorana_margin_small :
    Real.tan (Real.pi / (4 * (1 : ℝ))) = 1 ∧
    Real.tan (Real.pi / (4 * (2 : ℝ))) = Real.sqrt 2 - 1 ∧
    Real.tan (Real.pi / (4 * (3 : ℝ))) = 2 - Real.sqrt 3 := by
  refine ⟨by norm_num [Real.tan_pi_div_four], ?_, ?_⟩
  · -- `tan(π/8) = √2 - 1`: use `tan(2 * (π/8)) = 1 = 2t / (1 - t²)`
    set t := Real.tan (Real.pi / (4 * (2 : ℝ)))
    have ht_pos : 0 < t :=
      Real.tan_pos_of_pos_of_lt_pi_div_two (by positivity) (by linarith [Real.pi_pos])
    have hcos : Real.cos (Real.pi / 8) ≠ 0 :=
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩).ne'
    have hsin : Real.sin (Real.pi / 4) = 2 * Real.sin (Real.pi / 8) * Real.cos (Real.pi / 8) := by
      have h2 : Real.pi / 4 = 2 * (Real.pi / 8) := by ring
      rw [h2, Real.sin_two_mul]
    have hcos2 : Real.cos (Real.pi / 4) =
      Real.cos (Real.pi / 8) ^ 2 - Real.sin (Real.pi / 8) ^ 2 := by
      have h2 : Real.pi / 4 = 2 * (Real.pi / 8) := by ring
      rw [h2, Real.cos_two_mul']
    have hquad : t ^ 2 + 2 * t - 1 = 0 := by
      have h1 : Real.sin (Real.pi / 4) = Real.cos (Real.pi / 4) := by
        rw [Real.sin_pi_div_four, Real.cos_pi_div_four]
      have ht_eq : t = Real.sin (Real.pi / 8) / Real.cos (Real.pi / 8) := by
        dsimp [t]; rw [show (4 : ℝ) * 2 = 8 by norm_num, Real.tan_eq_sin_div_cos]
      rw [ht_eq]
      field_simp [hcos]
      linarith
    have hfac : (t + 1) ^ 2 = (Real.sqrt 2) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; linarith
    have hpos1 : 0 ≤ t + 1 := by linarith
    have hpos2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    nlinarith
  · -- `tan(π/12) = 2 - √3`: use `tan(π/6) = 1/√3 = 2t / (1 - t²)`
    set t := Real.tan (Real.pi / (4 * (3 : ℝ)))
    have ht_pos : 0 < t :=
      Real.tan_pos_of_pos_of_lt_pi_div_two (by positivity) (by linarith [Real.pi_pos])
    have hcos : Real.cos (Real.pi / 12) ≠ 0 :=
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩).ne'
    have hsin : Real.sin (Real.pi / 6) = 2 * Real.sin (Real.pi / 12) * Real.cos (Real.pi / 12) := by
      have h2 : Real.pi / 6 = 2 * (Real.pi / 12) := by ring
      rw [h2, Real.sin_two_mul]
    have hcos2 : Real.cos (Real.pi / 6) =
        Real.cos (Real.pi / 12) ^ 2 - Real.sin (Real.pi / 12) ^ 2 := by
      have h2 : Real.pi / 6 = 2 * (Real.pi / 12) := by ring
      rw [h2, Real.cos_two_mul']
    have hquad : t ^ 2 + 2 * Real.sqrt 3 * t - 1 = 0 := by
      have h1 : Real.cos (Real.pi / 6) = Real.sqrt 3 * Real.sin (Real.pi / 6) := by
        rw [Real.cos_pi_div_six, Real.sin_pi_div_six]; ring
      have hcomb : Real.cos (Real.pi / 12) ^ 2 - Real.sin (Real.pi / 12) ^ 2 =
          Real.sqrt 3 * (2 * Real.sin (Real.pi / 12) * Real.cos (Real.pi / 12)) := by
        rw [← hcos2, ← hsin, h1]
      have ht_eq : t = Real.sin (Real.pi / 12) / Real.cos (Real.pi / 12) := by
        dsimp [t]; rw [show (4 : ℝ) * 3 = 12 by norm_num, Real.tan_eq_sin_div_cos]
      rw [ht_eq]
      field_simp [hcos]
      linarith
    have hfac : (t + Real.sqrt 3) ^ 2 = 2 ^ 2 := by
      have hs3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
      nlinarith
    have hpos1 : 0 ≤ t + Real.sqrt 3 := by positivity
    nlinarith

/-! ### State-space margin versus simultaneous measurement (§SIX separation) -/

/-- Explicit non-transitive $4 \times 4$ ($n = 2$) tournament matrix whose canonical singular
values are both $\sqrt{3}$, separating the state-space margin functional ($\nu_{\max} = \|T\|$)
from the simultaneous-measurement skew-energy functional ($\|H_T\| = \sum_j \nu_j$) (§SIX). -/
def regularSkewPattern4 : UpperPair 4 → Bool := fun p =>
  decide (p.1.1.val = 1 ∧ p.1.2.val = 3)

/-- **Margin vs. incompatibility separation at $n = 2$** (Supplemental Material §SIX):
on $n = 2$ qubits ($d = 4$ Majorana modes), the transitive tournament $T_{\mathrm{tr}}$ has
strictly larger operator norm ($\sqrt{2} + 1 > \sqrt{3}$, hence smaller ray margin) than
$T_{\mathrm{reg}}$, whereas its quadratic Hamiltonian $H_{T_{\mathrm{tr}}}$ has strictly
*smaller* operator norm / half skew energy ($2\sqrt{2} < 2\sqrt{3}$) than $H_{T_{\mathrm{reg}}}$. -/
theorem margin_vs_incompatibility_separation {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (γ : MajoranaSystem 2 ι) :
    ‖tournamentMatrix regularSkewPattern4‖ < ‖transitiveTournament 4‖ ∧
    ‖quadHamiltonian γ (transitiveTournament 4)‖ <
      ‖quadHamiltonian γ (tournamentMatrix regularSkewPattern4)‖ := by
  -- 1. Show `‖T_reg‖ = √3` and `‖H_{T_reg}‖ = 2√3` because `-(T_reg)^2 = 3 • I`!
  let Treg : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℝ := tournamentMatrix regularSkewPattern4
  have hTreg_sq : Treg * Treg = (-3 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
    have hval : ∀ a b : Fin 4, Treg a b =
        if a < b then (if a.val = 1 ∧ b.val = 3 then -1 else 1)
        else if b < a then -(if b.val = 1 ∧ a.val = 3 then -1 else 1)
        else 0 := by
      intro a b
      rcases lt_trichotomy a b with hab | rfl | hba
      · simp only [Treg, tournamentMatrix_apply_of_lt _ hab, regularSkewPattern4, hab, ↓reduceIte]
        by_cases h1 : a.val = 1 <;> by_cases h2 : b.val = 3 <;> simp [h1, h2]
      · simp [Treg, tournamentMatrix_diag]
      · have hnot : ¬ a < b := not_lt_of_gt hba
        simp only [Treg, tournamentMatrix_apply_of_gt _ hba, regularSkewPattern4, hnot, hba,
          ↓reduceIte]
        by_cases h1 : b.val = 1 <;> by_cases h2 : a.val = 3 <;> simp [h1, h2]
    ext i j
    change ∑ k : Fin 4, Treg i k * Treg k j = ((-3 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ)) i j
    rw [Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> simp [hval] <;> norm_num
  obtain ⟨O1, hO1, ν1, hν1_nn, hform1⟩ :=
    exists_orthogonal_skewBlock2x2 (n := 2) Treg (tournamentMatrix_transpose regularSkewPattern4)
  have hν1_sq : ∀ j : Fin 2, (ν1 j) ^ 2 = 3 := by
    intro j
    have hsq_form : skewBlock2x2 2 ν1 * skewBlock2x2 2 ν1 =
        (-3 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
      have hOtO : O1ᵀ * O1 = 1 := by simpa [Matrix.mem_orthogonalGroup_iff'] using hO1
      have hOOt : O1 * O1ᵀ = 1 := by simpa [Matrix.mem_orthogonalGroup_iff] using hO1
      calc
        skewBlock2x2 2 ν1 * skewBlock2x2 2 ν1
          = O1 * Treg * O1ᵀ * (O1 * Treg * O1ᵀ) := by rw [hform1]
        _ = O1 * (Treg * (O1ᵀ * O1) * Treg) * O1ᵀ := by simp only [Matrix.mul_assoc]
        _ = O1 * (Treg * Treg) * O1ᵀ := by rw [hOtO, Matrix.mul_one]
        _ = (-3 : ℝ) • (O1 * O1ᵀ) := by
          rw [hTreg_sq, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
        _ = (-3 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by rw [hOOt]
    have hdiag := congrFun (congrFun hsq_form ⟨2 * j.val, by omega⟩) ⟨2 * j.val, by omega⟩
    have hmul : (skewBlock2x2 2 ν1 * skewBlock2x2 2 ν1)
        ⟨2 * j.val, by omega⟩ ⟨2 * j.val, by omega⟩ = -(ν1 j) ^ 2 := by
      rw [Matrix.mul_apply, Finset.sum_eq_single ⟨2 * j.val + 1, by omega⟩]
      · rw [skewBlock2x2_even_odd, skewBlock2x2_odd_even]; ring
      · intro b _ hb
        have hb' : b.val ≠ 2 * j.val + 1 := fun h => hb (Fin.ext h)
        rw [skewBlock2x2_apply_eq_zero ν1 (by dsimp; omega) (by dsimp; omega), zero_mul]
      · intro h; exact absurd (mem_univ _) h
    rw [hmul] at hdiag
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hdiag
    linarith
  have hν1_val : ∀ j : Fin 2, ν1 j = Real.sqrt 3 := fun j => by
    have h1 := hν1_sq j
    have h2 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith [hν1_nn j, Real.sqrt_nonneg 3]
  have hTreg_norm : ‖Treg‖ = Real.sqrt 3 := by
    rw [← l2_opNorm_orthogonal_conj hO1, hform1, l2_opNorm_skewBlock2x2_eq_sup' (by omega)]
    have h1 : ∀ j : Fin 2, |ν1 j| = Real.sqrt 3 := fun j => by
      rw [hν1_val j, abs_of_nonneg (Real.sqrt_nonneg 3)]
    exact le_antisymm
      (Finset.sup'_le _ _ fun j _ => (h1 j).le)
      (by
        have hle := Finset.le_sup' (fun j : Fin 2 => |ν1 j|) (Finset.mem_univ (0 : Fin 2))
        rwa [h1 0] at hle)
  have hHreg_norm : ‖quadHamiltonian γ Treg‖ = 2 * Real.sqrt 3 := by
    rw [l2_opNorm_quadHamiltonian_eq_sum γ (tournamentMatrix_transpose _) hO1 hν1_nn hform1,
      Fin.sum_univ_two, hν1_val 0, hν1_val 1]
    ring
  -- 2. Compute `‖T_tr‖ = √2 + 1` and `‖H_{T_tr}‖ = 2√2` from `max(ν0, ν1) = √2 + 1` and
  -- `ν0² + ν1² = 6`!
  have hTtr_norm : ‖transitiveTournament 4‖ = Real.sqrt 2 + 1 := by
    rw [transitiveTournament_opNorm (by norm_num)]
    have htan : Real.tan (Real.pi / (2 * (4 : ℝ))) = Real.sqrt 2 - 1 := by
      have := exact_majorana_margin_small.2.1
      simpa [show (4 : ℝ) * 2 = 2 * (4 : ℝ) by norm_num] using this
    rw [← Real.tan_inv_eq_cot]
    push_cast
    rw [htan]
    have hmul : (Real.sqrt 2 - 1) * (Real.sqrt 2 + 1) = 1 := by
      have hs : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num); nlinarith
    exact inv_eq_of_mul_eq_one_right hmul
  obtain ⟨O2, hO2, ν2, hν2_nn, hform2⟩ :=
    exists_orthogonal_skewBlock2x2 (n := 2) (transitiveTournament 4)
      (tournamentMatrix_transpose (transitivePattern 4))
  have hTtr_frob : (ν2 0) ^ 2 + (ν2 1) ^ 2 = 6 := by
    have hsum := sum_sq_orthogonal_conj hO2 (transitiveTournament 4)
    rw [hform2, sum_sq_skewBlock2x2, Fin.sum_univ_two] at hsum
    have htr_sq : ∑ i : Fin 4, ∑ j : Fin 4, (transitiveTournament 4 i j) ^ 2 = 12 := by
      simp only [transitiveTournament_sq_apply, Fin.sum_univ_four]
      norm_num
    linarith
  have hmax_ν2 : max (ν2 0) (ν2 1) = Real.sqrt 2 + 1 := by
    have hnorm := hTtr_norm
    rw [← l2_opNorm_orthogonal_conj hO2, hform2, l2_opNorm_skewBlock2x2_eq_sup' (by omega)] at hnorm
    have hsup : Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
        (fun j : Fin 2 => |ν2 j|) = max (ν2 0) (ν2 1) := by
      apply le_antisymm
      · refine Finset.sup'_le _ _ fun j _ => ?_
        fin_cases j
        · change |ν2 0| ≤ max (ν2 0) (ν2 1)
          rw [abs_of_nonneg (hν2_nn 0)]; exact le_max_left _ _
        · change |ν2 1| ≤ max (ν2 0) (ν2 1)
          rw [abs_of_nonneg (hν2_nn 1)]; exact le_max_right _ _
      · refine max_le ?_ ?_
        · simp [abs_of_nonneg (hν2_nn 0)]
        · simp [abs_of_nonneg (hν2_nn 1)]
    rw [← hsup, hnorm]
  have hHtr_norm : ‖quadHamiltonian γ (transitiveTournament 4)‖ = 2 * Real.sqrt 2 := by
    have htr_skew : (transitiveTournament 4)ᵀ = -transitiveTournament 4 :=
      tournamentMatrix_transpose (transitivePattern 4)
    rw [l2_opNorm_quadHamiltonian_eq_sum γ htr_skew hO2 hν2_nn hform2, Fin.sum_univ_two]
    have hs2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs2_ge1 : 1 ≤ Real.sqrt 2 := by
      have : (1 : ℝ) ^ 2 ≤ (Real.sqrt 2) ^ 2 := by rw [hs2]; norm_num
      nlinarith [Real.sqrt_nonneg 2]
    rcases max_choice (ν2 0) (ν2 1) with h0 | h1
    · have hν0 : ν2 0 = Real.sqrt 2 + 1 := by linarith
      have hν1_sq : (ν2 1) ^ 2 = (Real.sqrt 2 - 1) ^ 2 := by nlinarith
      have hν1 : ν2 1 = Real.sqrt 2 - 1 := by nlinarith [hν2_nn 1]
      linarith
    · have hν1 : ν2 1 = Real.sqrt 2 + 1 := by linarith
      have hν0_sq : (ν2 0) ^ 2 = (Real.sqrt 2 - 1) ^ 2 := by nlinarith
      have hν0 : ν2 0 = Real.sqrt 2 - 1 := by nlinarith [hν2_nn 0]
      linarith
  rw [hTreg_norm, hTtr_norm, hHtr_norm, hHreg_norm]
  have hs2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  constructor
  · -- `√3 < √2 + 1` since `3 < (√2 + 1)² = 3 + 2√2`
    nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2), Real.sqrt_nonneg 3]
  · -- `2√2 < 2√3`
    nlinarith [Real.sqrt_nonneg 2, Real.sqrt_nonneg 3]

end Papers.arxiv_2608_25151


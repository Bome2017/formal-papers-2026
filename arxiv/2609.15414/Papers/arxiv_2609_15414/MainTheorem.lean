module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengli Li, Leyou Xu, Bo Zhou, "Large
   Complete Minors from a Cheeger Condition", arXiv:2609.15414,
   https://arxiv.org/abs/2609.15414. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Spectrum
public import Papers.arxiv_2609_15414.ScaleMinor

import PaperLib.Combinatorics.SpectralGraph.SpectralCutBounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-!
# Main Cheeger and Spectral Complete Minor Theorems

Formalization of the main theorem, spectral corollary, Krivelevich–Nenadov strong Cheeger minor
theorem, and affirmative resolution of Krivelevich–Nenadov's question from Sections 1 and 4 of:
Chengli Li, Leyou Xu, and Bo Zhou, *"Large Complete Minors from a Cheeger Condition"*,
`arXiv:2609.15414v1` (`large-complete-minors.tex`).

## Main declarations

- `Papers.arxiv_2609_15414.large_complete_minor_of_cheeger`: main theorem
  showing `ccl(G) ≥ β * sqrt(n * d / log d)` for graphs of maximum degree at most `d ≥ 3` and
  edge-isoperimetric constant at least `ε * d`.
- `Papers.arxiv_2609_15414.spectral_complete_minor`: spectral corollary
  showing `ccl(G) ≥ β * sqrt(n * d / log d)` for `d`-regular graphs (`d ≥ 3`) with
  `λ₂(G) ≤ (1 - ε) * d`.
- `Papers.arxiv_2609_15414.krivelevichNenadov_strong_cheeger_minor`:
  Krivelevich–Nenadov strong Cheeger minor theorem deduced directly from `thm:main`.
- `Papers.arxiv_2609_15414.krivelevichNenadov_question` and
  `Papers.arxiv_2609_15414.krivelevichNenadov_question_affirmative`:
  statement and affirmative resolution of Krivelevich–Nenadov's open question.
- Intended-domain non-vacuity witnesses on `completeBipartiteGraph (Fin m) (Fin m)` (`m ≥ 3`)
  and `completeBipartiteGraph (Fin 3) (Fin 3)`.

## Source correspondence

- `\label{thm:KN-strong}`: `Papers.arxiv_2609_15414.krivelevichNenadov_strong_cheeger_minor`
- `\label{ques:KN}`: `Papers.arxiv_2609_15414.krivelevichNenadov_question`,
  `Papers.arxiv_2609_15414.krivelevichNenadov_question_affirmative`
- `\label{thm:main}`: `Papers.arxiv_2609_15414.large_complete_minor_of_cheeger`
- `\label{cor:spectral}`: `Papers.arxiv_2609_15414.spectral_complete_minor`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_15414

open Finset
open scoped InnerProductSpace Matrix

universe u

/-! ### 1. Main Cheeger Complete Minor Theorem -/

private lemma div_log_le_div_log {x y : ℝ} (hx : 3 ≤ x) (hxy : x ≤ y) :
    x / Real.log x ≤ y / Real.log y := by
  have hexp_lt : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hlog3_gt : 1 < Real.log 3 := by simpa using Real.log_lt_log (Real.exp_pos 1) hexp_lt
  have hlogx_gt : 1 < Real.log x := lt_of_lt_of_le hlog3_gt (Real.log_le_log (by norm_num) hx)
  have hlogx_pos : 0 < Real.log x := by linarith
  have hlogy_pos : 0 < Real.log y := lt_of_lt_of_le hlogx_pos (Real.log_le_log (by linarith) hxy)
  have hx_pos : 0 < x := by linarith
  have hyx_pos : 0 < y / x := div_pos (by linarith) hx_pos
  have hlogy_eq : Real.log y = Real.log x + Real.log (y / x) := by
    rw [← Real.log_mul hx_pos.ne' hyx_pos.ne', mul_div_cancel₀ y hx_pos.ne']
  have hlog_sub : Real.log (y / x) ≤ y / x - 1 := Real.log_le_sub_one_of_pos hyx_pos
  have hx_mul : x * Real.log (y / x) ≤ y - x := by
    have h1 := mul_le_mul_of_nonneg_left hlog_sub hx_pos.le
    have h2 : x * (y / x - 1) = y - x := by field_simp [hx_pos.ne']
    linarith
  have hyx_mul : y - x ≤ (y - x) * Real.log x := by nlinarith
  have hcross : x * Real.log y ≤ y * Real.log x := by rw [hlogy_eq]; linarith
  exact (div_le_div_iff₀ hlogx_pos hlogy_pos).mpr hcross

private lemma sixteen_mul_log_lt_pow_four {d : ℕ} (hd : 3 ≤ d) :
    16 * Real.log (d : ℝ) < (d : ℝ) ^ 4 := by
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hexp2 : (3 : ℝ) < Real.exp 2 := by
    have h1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith
  have hlog3 : Real.log 3 < 2 := by simpa using Real.log_lt_log (by norm_num) hexp2
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hlogd_eq : Real.log (d : ℝ) = Real.log 3 + Real.log ((d : ℝ) / 3) := by
    rw [← Real.log_mul (by norm_num) (by positivity), mul_div_cancel₀ _ (by norm_num)]
  have hlog_sub : Real.log ((d : ℝ) / 3) ≤ (d : ℝ) / 3 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have h16log : 16 * Real.log (d : ℝ) < 16 * ((d : ℝ) / 3 + 1) := by linarith
  have hsq : (9 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
  have hcube : (27 : ℝ) ≤ (d : ℝ) ^ 3 := by nlinarith
  have hpoly : 16 * ((d : ℝ) / 3 + 1) ≤ (d : ℝ) ^ 4 := by nlinarith
  exact lt_of_lt_of_le h16log hpoly

private lemma one_lt_log_of_three_le {d : ℕ} (hd : 3 ≤ d) : 1 < Real.log (d : ℝ) := by
  have hexp_lt : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hlog3 : 1 < Real.log 3 := by simpa using Real.log_lt_log (Real.exp_pos 1) hexp_lt
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  exact lt_of_lt_of_le hlog3 (Real.log_le_log (by norm_num) hd3)

private lemma div_lt_of_lt_max_two_ceil {y L : ℝ} (hy : 4 ≤ y) (hL : 1 ≤ L)
    (hlt : y / 2 < (max (2 : ℕ) (Nat.ceil (Real.sqrt (y * L))) : ℝ)) :
    y < 16 * L := by
  let x : ℝ := Real.sqrt (y * L)
  have hx_nonneg : 0 ≤ x := Real.sqrt_nonneg _
  have hx_sq : x ^ 2 = y * L := Real.sq_sqrt (by positivity)
  have hx_ge2 : 2 ≤ x := by
    have h1 : (2 : ℝ) ^ 2 ≤ x ^ 2 := by rw [hx_sq]; nlinarith
    nlinarith
  have hceil_ge2 : 2 ≤ Nat.ceil x := by
    have h2 : Nat.ceil (2 : ℝ) = 2 := Nat.ceil_natCast 2
    rw [← h2]; exact Nat.ceil_mono hx_ge2
  have hmax_eq : (max (2 : ℕ) (Nat.ceil x) : ℝ) = (Nat.ceil x : ℝ) := by
    exact_mod_cast max_eq_right hceil_ge2
  have hlt' : y / 2 < (Nat.ceil x : ℝ) := hlt.trans_eq hmax_eq
  have hceil_lt : (Nat.ceil x : ℝ) < x + 1 := Nat.ceil_lt_add_one hx_nonneg
  have hy4_lt : y / 4 < x := by linarith
  have hy4_pos : 0 < y / 4 := by linarith
  have hsq : (y / 4) ^ 2 < x ^ 2 := by nlinarith
  rw [hx_sq] at hsq
  have hy_pos : 0 < y := by linarith
  nlinarith

/-- **Main Cheeger Complete Minor Theorem**: for every `ε > 0`, there exist
constants `β > 0` and `n₀ ∈ ℕ` such that every `n`-vertex finite simple graph `G` (`n ≥ n₀`) with
maximum degree at most `d ≥ 3` and edge-isoperimetric constant at least `ε * d` satisfies
`β * Real.sqrt (n * d / Real.log d) ≤ G.hadwigerNumber`. -/
theorem large_complete_minor_of_cheeger {ε : ℝ} (hε : 0 < ε) :
    ∃ β : ℝ, 0 < β ∧ ∃ n₀ : ℕ,
      ∀ {V : Type u} [Fintype V], n₀ ≤ Fintype.card V →
        ∀ (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ},
          3 ≤ d → G.maxDegree ≤ d → ε * (d : ℝ) ≤ G.edgeIsoperimetric →
          β * Real.sqrt ((Fintype.card V : ℝ) * (d : ℝ) / Real.log (d : ℝ)) ≤
            (G.hadwigerNumber : ℝ) := by
  by_cases hε1 : ε ≤ 1
  · obtain ⟨b₀, hb₀, d₀', hd₀'3, hscale⟩ := minor_at_scale hε hε1
    obtain ⟨b_KN, hb_KN, n_KN, hn_KN2, hKN⟩ := kn_sqrt_minor hε
    obtain ⟨c_KT₀, hc_KT₀, hKT₀⟩ := kostochka_thomason.{0}
    obtain ⟨c_KT₁, hc_KT₁, hKT₁⟩ := kostochka_thomason.{u}
    let c_KT : ℝ := min c_KT₀ c_KT₁
    have hc_KT : 0 < c_KT := lt_min hc_KT₀ hc_KT₁
    have hc_KT_0 : c_KT ≤ c_KT₀ := min_le_left _ _
    have hc_KT_1 : c_KT ≤ c_KT₁ := min_le_right _ _
    let b : ℝ := min b₀ 1
    have hb : 0 < b := lt_min hb₀ zero_lt_one
    have hb_b₀ : b ≤ b₀ := min_le_left _ _
    have hb_1 : b ≤ 1 := min_le_right _ _
    obtain ⟨m₁, hm₁⟩ := exists_nat_ge (3 / ε)
    obtain ⟨m₂, hm₂⟩ := exists_nat_ge (3 / b)
    let d₀ : ℕ := max (max d₀' 3) (max m₁ m₂)
    have hd₀_d₀' : d₀' ≤ d₀ := le_trans (le_max_left d₀' 3) (le_max_left _ _)
    have hd₀3 : 3 ≤ d₀ := le_trans (le_max_right d₀' 3) (le_max_left _ _)
    have hεd₀ : 3 ≤ ε * (d₀ : ℝ) :=
      (div_le_iff₀ hε).mp (hm₁.trans (Nat.cast_le.mpr
        (le_trans (le_max_left m₁ m₂) (le_max_right _ _)))) |>.trans_eq (mul_comm _ _)
    have hbd₀ : 3 ≤ b * (d₀ : ℝ) :=
      (div_le_iff₀ hb).mp (hm₂.trans (Nat.cast_le.mpr
        (le_trans (le_max_right m₁ m₂) (le_max_right _ _)))) |>.trans_eq (mul_comm _ _)
    let n₀ : ℕ := max n_KN d₀
    have hn₀_KN : n_KN ≤ n₀ := le_max_left _ _
    have hlogd₀_pos : 0 < Real.log (d₀ : ℝ) := by linarith [one_lt_log_of_three_le hd₀3]
    let β : ℝ :=
      min (b_KN * Real.sqrt (Real.log (d₀ : ℝ) / (d₀ : ℝ)))
        (min (b / 2) (min (c_KT * b / (2 * Real.sqrt 3)) (c_KT * ε / 4)))
    have hβ_pos : 0 < β := by
      have hd₀_pos : (0 : ℝ) < (d₀ : ℝ) := by exact_mod_cast (by omega : 0 < d₀)
      have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      positivity
    refine ⟨β, hβ_pos, n₀, ?_⟩
    intro V _ hn G _ d hd hmax hcheeg
    classical
    let n : ℕ := Fintype.card V
    have hn_KN : n_KN ≤ n := hn₀_KN.trans hn
    have hV2 : 2 ≤ Fintype.card V := hn_KN2.trans hn_KN
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlogd_gt1 : 1 < Real.log (d : ℝ) := one_lt_log_of_three_le hd
    have hlogd_pos : 0 < Real.log (d : ℝ) := by linarith
    have hS_nonneg : 0 ≤ Real.sqrt ((n : ℝ) * (d : ℝ) / Real.log (d : ℝ)) := Real.sqrt_nonneg _
    have hS_eq : Real.sqrt ((n : ℝ) * (d : ℝ)) / Real.sqrt (Real.log (d : ℝ)) =
        Real.sqrt ((n : ℝ) * (d : ℝ) / Real.log (d : ℝ)) :=
      (Real.sqrt_div (by positivity) (Real.log (d : ℝ))).symm
    by_cases hdd₀ : d < d₀
    · have hβ_le : β ≤ b_KN * Real.sqrt (Real.log (d₀ : ℝ) / (d₀ : ℝ)) := min_le_left _ _
      have hKN_bound : b_KN * Real.sqrt (n : ℝ) ≤ (G.hadwigerNumber : ℝ) :=
        hKN hn_KN G hd hmax hcheeg
      have hdiv_log : (d : ℝ) / Real.log (d : ℝ) ≤ (d₀ : ℝ) / Real.log (d₀ : ℝ) :=
        div_log_le_div_log (Nat.cast_le.mpr hd) (Nat.cast_le.mpr hdd₀.le)
      have hsqrt_le : Real.sqrt (Real.log (d₀ : ℝ) / (d₀ : ℝ)) *
          Real.sqrt ((n : ℝ) * (d : ℝ) / Real.log (d : ℝ)) ≤ Real.sqrt (n : ℝ) := by
        have hd₀_pos : (0 : ℝ) < (d₀ : ℝ) := by exact_mod_cast (by omega : 0 < d₀)
        rw [← Real.sqrt_mul (by positivity)]
        refine Real.sqrt_le_sqrt ?_
        calc
          (Real.log (d₀ : ℝ) / (d₀ : ℝ)) * ((n : ℝ) * (d : ℝ) / Real.log (d : ℝ))
              = (n : ℝ) * ((Real.log (d₀ : ℝ) / (d₀ : ℝ)) * ((d : ℝ) / Real.log (d : ℝ))) := by ring
          _ ≤ (n : ℝ) * ((Real.log (d₀ : ℝ) / (d₀ : ℝ)) * ((d₀ : ℝ) / Real.log (d₀ : ℝ))) := by
            gcongr
          _ = (n : ℝ) := by field_simp [hd₀_pos.ne', hlogd₀_pos.ne']
      calc
        β * Real.sqrt ((n : ℝ) * (d : ℝ) / Real.log (d : ℝ))
            ≤ (b_KN * Real.sqrt (Real.log (d₀ : ℝ) / (d₀ : ℝ))) *
                Real.sqrt ((n : ℝ) * (d : ℝ) / Real.log (d : ℝ)) := by gcongr
        _ = b_KN * (Real.sqrt (Real.log (d₀ : ℝ) / (d₀ : ℝ)) *
              Real.sqrt ((n : ℝ) * (d : ℝ) / Real.log (d : ℝ))) := by ring
        _ ≤ b_KN * Real.sqrt (n : ℝ) := by gcongr
        _ ≤ (G.hadwigerNumber : ℝ) := hKN_bound
    · push Not at hdd₀
      have hd_d₀' : d₀' ≤ d := hd₀_d₀'.trans hdd₀
      have hd0_real : (d₀ : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hdd₀
      have hεd : 3 ≤ ε * (d : ℝ) := hεd₀.trans (mul_le_mul_of_nonneg_left hd0_real hε.le)
      have hbd : 3 ≤ b * (d : ℝ) := hbd₀.trans (mul_le_mul_of_nonneg_left hd0_real hb.le)
      let x₁ : ℝ := Real.sqrt ((n : ℝ) * Real.log (d : ℝ) / (d : ℝ))
      let x₂ : ℝ := Real.sqrt ((n : ℝ) / (d : ℝ))
      let ℓ₁ : ℕ := max 2 (Nat.ceil x₁)
      let ℓ₂ : ℕ := max 2 (Nat.ceil x₂)
      have hx₁_sq : x₁ ^ 2 = (n : ℝ) * Real.log (d : ℝ) / (d : ℝ) := Real.sq_sqrt (by positivity)
      have hx₂_sq : x₂ ^ 2 = (n : ℝ) / (d : ℝ) := Real.sq_sqrt (by positivity)
      have h4_of : ∀ ℓ : ℕ, 2 ≤ ℓ → (ℓ : ℝ) ≤ (n : ℝ) / (2 * (d : ℝ)) →
          4 ≤ (n : ℝ) / (d : ℝ) := fun ℓ hℓ2 hℓn ↦ by
        have h1 : (2 : ℝ) ≤ (n : ℝ) / (2 * (d : ℝ)) :=
          (by exact_mod_cast hℓ2 : (2 : ℝ) ≤ (ℓ : ℝ)).trans hℓn
        rw [le_div_iff₀ hd_pos]
        linarith [(le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (d : ℝ))).mp h1]
      by_cases hcase1 : (ℓ₁ : ℝ) ≤ (n : ℝ) / (2 * (d : ℝ))
      · have hℓ₁_2 : 2 ≤ ℓ₁ := le_max_left 2 _
        have hx₁_le : x₁ ≤ (ℓ₁ : ℝ) :=
          (Nat.le_ceil x₁).trans (Nat.cast_le.mpr (le_max_right 2 _))
        have hlog_cond : (n : ℝ) * Real.log (d : ℝ) ≤ (d : ℝ) * (ℓ₁ : ℝ) ^ 2 := by
          have hsq : x₁ ^ 2 ≤ (ℓ₁ : ℝ) ^ 2 :=
            sq_le_sq' (by linarith [Real.sqrt_nonneg ((n : ℝ) * Real.log (d : ℝ) / (d : ℝ))]) hx₁_le
          rw [hx₁_sq] at hsq
          exact (div_le_iff₀ hd_pos).mp hsq |>.trans_eq (mul_comm _ _)
        obtain ⟨hpart1, _⟩ := hscale G hd_d₀' hmax hcheeg hℓ₁_2 hcase1
        have hminor1 : b₀ * (n : ℝ) / (ℓ₁ : ℝ) ≤ (G.hadwigerNumber : ℝ) := hpart1 hlog_cond
        have h4_nd : 4 ≤ (n : ℝ) / (d : ℝ) := h4_of ℓ₁ hℓ₁_2 hcase1
        have hx₁_gt2 : 2 < x₁ := by
          have h4d : 4 * (d : ℝ) ≤ (n : ℝ) := (le_div_iff₀ hd_pos).mp h4_nd
          have hnum : 4 * (d : ℝ) < (n : ℝ) * Real.log (d : ℝ) :=
            (show 4 * (d : ℝ) = (4 * (d : ℝ)) * 1 by ring).trans_lt
              (mul_lt_mul' h4d hlogd_gt1 (by norm_num) hn_pos)
          have h1 : (2 : ℝ) ^ 2 < (n : ℝ) * Real.log (d : ℝ) / (d : ℝ) := by
            rw [lt_div_iff₀ hd_pos]; linarith
          exact Real.lt_sqrt_of_sq_lt h1
        have hℓ₁_upper : (ℓ₁ : ℝ) ≤ 2 * x₁ := by
          have hceil_lt : (Nat.ceil x₁ : ℝ) < x₁ + 1 :=
            Nat.ceil_lt_add_one (Real.sqrt_nonneg ((n : ℝ) * Real.log (d : ℝ) / (d : ℝ)))
          dsimp [ℓ₁]; push_cast; exact max_le (by linarith) (by linarith)
        have hn_div_x₁ : (n : ℝ) / (2 * x₁) =
            (1 / 2) * Real.sqrt ((n : ℝ) * (d : ℝ) / Real.log (d : ℝ)) := by
          have hsq : ((n : ℝ) / (2 * x₁)) ^ 2 =
              ((1 / 2) * Real.sqrt ((n : ℝ) * (d : ℝ) / Real.log (d : ℝ))) ^ 2 := by
            rw [div_pow, mul_pow, hx₁_sq, mul_pow, Real.sq_sqrt (by positivity)]
            field_simp [hd_pos.ne', hlogd_pos.ne']
          exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq
        have hβ_le : β ≤ b / 2 := (min_le_right _ _).trans (min_le_left _ _)
        calc
          β * Real.sqrt ((n : ℝ) * (d : ℝ) / Real.log (d : ℝ))
              ≤ (b / 2) * Real.sqrt ((n : ℝ) * (d : ℝ) / Real.log (d : ℝ)) := by gcongr
          _ = b * ((1 / 2) * Real.sqrt ((n : ℝ) * (d : ℝ) / Real.log (d : ℝ))) := by ring
          _ = b * ((n : ℝ) / (2 * x₁)) := by rw [hn_div_x₁]
          _ ≤ b * ((n : ℝ) / (ℓ₁ : ℝ)) := by gcongr
          _ = b * (n : ℝ) / (ℓ₁ : ℝ) := by ring
          _ ≤ b₀ * (n : ℝ) / (ℓ₁ : ℝ) := by gcongr
          _ ≤ (G.hadwigerNumber : ℝ) := hminor1
      · push Not at hcase1
        by_cases hcase2 : (ℓ₂ : ℝ) ≤ (n : ℝ) / (2 * (d : ℝ))
        · have hℓ₂_2 : 2 ≤ ℓ₂ := le_max_left 2 _
          have hx₂_le : x₂ ≤ (ℓ₂ : ℝ) :=
            (Nat.le_ceil x₂).trans (Nat.cast_le.mpr (le_max_right 2 _))
          have hlin_cond : (n : ℝ) ≤ (d : ℝ) * (ℓ₂ : ℝ) ^ 2 := by
            have hsq : x₂ ^ 2 ≤ (ℓ₂ : ℝ) ^ 2 :=
              sq_le_sq' (by linarith [Real.sqrt_nonneg ((n : ℝ) / (d : ℝ))]) hx₂_le
            rw [hx₂_sq] at hsq
            exact (div_le_iff₀ hd_pos).mp hsq |>.trans_eq (mul_comm _ _)
          have h4_nd : 4 ≤ (n : ℝ) / (d : ℝ) := h4_of ℓ₂ hℓ₂_2 hcase2
          have hnd_lt : (n : ℝ) / (d : ℝ) < 16 * Real.log (d : ℝ) := by
            refine div_lt_of_lt_max_two_ceil h4_nd hlogd_gt1.le ?_
            have hcase1' : (n : ℝ) / (2 * (d : ℝ)) < (max (2 : ℕ)
                (Nat.ceil (Real.sqrt (((n : ℝ) / (d : ℝ)) * Real.log (d : ℝ)))) : ℝ) := by
              simpa [ℓ₁, x₁, show ((n : ℝ) / (d : ℝ)) * Real.log (d : ℝ) =
                (n : ℝ) * Real.log (d : ℝ) / (d : ℝ) by ring] using hcase1
            simpa [show ((n : ℝ) / (d : ℝ)) / 2 = (n : ℝ) / (2 * (d : ℝ)) by ring] using hcase1'
          obtain ⟨_, hpart2⟩ := hscale G hd_d₀' hmax hcheeg hℓ₂_2 hcase2
          obtain ⟨W, _, _, H, _, _, hminor_HG, hH_avg⟩ := hpart2 hlin_cond
          let r₀ : ℝ := b * (n : ℝ) / (ℓ₂ : ℝ)
          have hℓ₂_pos : (0 : ℝ) < (ℓ₂ : ℝ) := by exact_mod_cast (by omega : 0 < ℓ₂)
          have hr₀_pos : 0 < r₀ := by positivity
          have hr₀_avg : r₀ ≤ 2 * (H.edgeFinset.card : ℝ) / (Fintype.card W : ℝ) :=
            (by gcongr : b * (n : ℝ) / (ℓ₂ : ℝ) ≤ b₀ * (n : ℝ) / (ℓ₂ : ℝ)).trans hH_avg
          have hminor_ccl : (H.hadwigerNumber : ℝ) ≤ (G.hadwigerNumber : ℝ) :=
            Nat.cast_le.mpr hminor_HG.hadwigerNumber_le
          have hx₂_ge2 : 2 ≤ x₂ :=
            Real.le_sqrt_of_sq_le (by linarith : (2 : ℝ) ^ 2 ≤ (n : ℝ) / (d : ℝ))
          have hr₀_upper : r₀ ≤ Real.sqrt ((n : ℝ) * (d : ℝ)) := by
            have hn_div_x₂' : (n : ℝ) / x₂ = Real.sqrt ((n : ℝ) * (d : ℝ)) := by
              have hsq : ((n : ℝ) / x₂) ^ 2 = (Real.sqrt ((n : ℝ) * (d : ℝ))) ^ 2 := by
                rw [div_pow, hx₂_sq, Real.sq_sqrt (by positivity)]; field_simp [hd_pos.ne']
              exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq
            calc
              r₀ = b * ((n : ℝ) / (ℓ₂ : ℝ)) := by dsimp [r₀]; ring
              _ ≤ 1 * ((n : ℝ) / x₂) := by gcongr
              _ = Real.sqrt ((n : ℝ) * (d : ℝ)) := by rw [one_mul, hn_div_x₂']
          have hlog_r₀_lt : Real.log r₀ < 3 * Real.log (d : ℝ) := by
            have h1 : Real.log r₀ ≤ (1 / 2) * Real.log ((n : ℝ) * (d : ℝ)) := by
              calc
                Real.log r₀ ≤ Real.log (Real.sqrt ((n : ℝ) * (d : ℝ))) :=
                  Real.log_le_log hr₀_pos hr₀_upper
                _ = (1 / 2) * Real.log ((n : ℝ) * (d : ℝ)) := by
                  rw [Real.log_sqrt (by positivity)]; ring
            have hnd_eq : (n : ℝ) * (d : ℝ) = (d : ℝ) ^ 2 * ((n : ℝ) / (d : ℝ)) := by
              field_simp [hd_pos.ne']
            have h2 : Real.log ((n : ℝ) * (d : ℝ)) < 6 * Real.log (d : ℝ) := by
              rw [hnd_eq, Real.log_mul (by positivity) (by positivity), Real.log_pow,
                Nat.cast_ofNat]
              have hlog4 := Real.log_lt_log (by positivity : 0 < (n : ℝ) / (d : ℝ))
                (hnd_lt.trans (sixteen_mul_log_lt_pow_four hd))
              rw [Real.log_pow, Nat.cast_ofNat] at hlog4
              exact add_lt_add_of_le_of_lt le_rfl hlog4 |>.trans_eq (by ring)
            exact h1.trans_lt (by linarith [h2])
          have hℓ₂_upper : (ℓ₂ : ℝ) ≤ 2 * x₂ := by
            have hceil_lt : (Nat.ceil x₂ : ℝ) < x₂ + 1 :=
              Nat.ceil_lt_add_one (Real.sqrt_nonneg ((n : ℝ) / (d : ℝ)))
            dsimp [ℓ₂]; push_cast; exact max_le (by linarith) (by linarith)
          have hn_div_x₂ : (n : ℝ) / (2 * x₂) = Real.sqrt ((n : ℝ) * (d : ℝ)) / 2 := by
            have hsq : ((n : ℝ) / (2 * x₂)) ^ 2 = (Real.sqrt ((n : ℝ) * (d : ℝ)) / 2) ^ 2 := by
              rw [div_pow, mul_pow, hx₂_sq, div_pow, Real.sq_sqrt (by positivity)]
              field_simp [hd_pos.ne']
            exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq
          have hr₀_lower : b * (Real.sqrt ((n : ℝ) * (d : ℝ)) / 2) ≤ r₀ := by
            dsimp [r₀]; rw [← hn_div_x₂]
            have h1 : b * ((n : ℝ) / (2 * x₂)) ≤ b * ((n : ℝ) / (ℓ₂ : ℝ)) := by gcongr
            linarith [show b * ((n : ℝ) / (ℓ₂ : ℝ)) = b * (n : ℝ) / (ℓ₂ : ℝ) by ring]
          have hr₀_3 : 3 ≤ r₀ := by
            have h4d : 4 * (d : ℝ) ≤ (n : ℝ) := (le_div_iff₀ hd_pos).mp h4_nd
            have h2d_sqrt : 2 * (d : ℝ) ≤ Real.sqrt ((n : ℝ) * (d : ℝ)) := by
              refine Real.le_sqrt_of_sq_le ?_
              exact (show (2 * (d : ℝ)) ^ 2 = (4 * (d : ℝ)) * (d : ℝ) by ring).trans_le
                (mul_le_mul_of_nonneg_right h4d hd_pos.le)
            have h1 : b * (d : ℝ) ≤ b * (Real.sqrt ((n : ℝ) * (d : ℝ)) / 2) := by gcongr; linarith
            linarith
          have hsqrt_log_r₀ :
              Real.sqrt (Real.log r₀) ≤ Real.sqrt 3 * Real.sqrt (Real.log (d : ℝ)) := by
            rw [← Real.sqrt_mul (by norm_num)]; exact Real.sqrt_le_sqrt hlog_r₀_lt.le
          have hsqrt_r₀_pos : 0 < Real.sqrt (Real.log r₀) :=
            Real.sqrt_pos.mpr (Real.log_pos (by linarith))
          have hKT_H : c_KT * r₀ / Real.sqrt (Real.log r₀) ≤ (H.hadwigerNumber : ℝ) := by
            have h1 : c_KT * r₀ / Real.sqrt (Real.log r₀) ≤
                c_KT₀ * r₀ / Real.sqrt (Real.log r₀) :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_right hc_KT_0 hr₀_pos.le) hsqrt_r₀_pos.le
            exact h1.trans (hKT₀ H r₀ hr₀_3 hr₀_avg)
          have hβ_le : β ≤ c_KT * b / (2 * Real.sqrt 3) :=
            (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
          have hstep1 : β * Real.sqrt ((n : ℝ) * (d : ℝ) / Real.log (d : ℝ)) ≤
              c_KT * (b * (Real.sqrt ((n : ℝ) * (d : ℝ)) / 2)) /
                (Real.sqrt 3 * Real.sqrt (Real.log (d : ℝ))) := by
            calc
              β * Real.sqrt ((n : ℝ) * (d : ℝ) / Real.log (d : ℝ))
                  ≤ (c_KT * b / (2 * Real.sqrt 3)) *
                      Real.sqrt ((n : ℝ) * (d : ℝ) / Real.log (d : ℝ)) :=
                    mul_le_mul_of_nonneg_right hβ_le hS_nonneg
              _ = c_KT * (b * (Real.sqrt ((n : ℝ) * (d : ℝ)) / 2)) /
                    (Real.sqrt 3 * Real.sqrt (Real.log (d : ℝ))) := by
                  rw [← hS_eq]; ring
          have hstep2a : c_KT * (b * (Real.sqrt ((n : ℝ) * (d : ℝ)) / 2)) /
              (Real.sqrt 3 * Real.sqrt (Real.log (d : ℝ))) ≤
              c_KT * r₀ / (Real.sqrt 3 * Real.sqrt (Real.log (d : ℝ))) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hr₀_lower hc_KT.le) (by positivity)
          have hstep2b : c_KT * r₀ / (Real.sqrt 3 * Real.sqrt (Real.log (d : ℝ))) ≤
              c_KT * r₀ / Real.sqrt (Real.log r₀) :=
            div_le_div_of_nonneg_left (mul_nonneg hc_KT.le hr₀_pos.le) hsqrt_r₀_pos hsqrt_log_r₀
          exact hstep1.trans (hstep2a.trans (hstep2b.trans (hKT_H.trans hminor_ccl)))
        · push Not at hcase2
          have hnd_lt16 : (n : ℝ) / (d : ℝ) < 16 := by
            rcases lt_or_ge ((n : ℝ) / (d : ℝ)) 4 with hlt4 | hge4
            · linarith
            · have hcase2' : (n : ℝ) / (2 * (d : ℝ)) <
                  (max (2 : ℕ) (Nat.ceil (Real.sqrt (((n : ℝ) / (d : ℝ)) * 1))) : ℝ) := by
                simpa [ℓ₂, x₂] using hcase2
              have h1 := div_lt_of_lt_max_two_ceil hge4 le_rfl (by
                simpa [show ((n : ℝ) / (d : ℝ)) / 2 = (n : ℝ) / (2 * (d : ℝ)) by ring] using
                  hcase2')
              linarith
          have hsqrt_lt_4d : Real.sqrt ((n : ℝ) * (d : ℝ)) < 4 * (d : ℝ) := by
            have h1 : (n : ℝ) * (d : ℝ) < (4 * (d : ℝ)) ^ 2 := by
              rw [div_lt_iff₀ hd_pos] at hnd_lt16; nlinarith
            exact (Real.sqrt_lt' (by positivity)).mpr h1
          have hG_avg : ε * (d : ℝ) ≤ 2 * (G.edgeFinset.card : ℝ) / (n : ℝ) := by
            rw [le_div_iff₀ hn_pos]
            have hdeg_sum : (n : ℝ) * (ε * (d : ℝ)) ≤ ∑ v : V, (G.degree v : ℝ) := by
              calc
                (n : ℝ) * (ε * (d : ℝ)) = ∑ _v : V, ε * (d : ℝ) := by
                  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
                _ ≤ ∑ v : V, (G.degree v : ℝ) :=
                  Finset.sum_le_sum fun v _ ↦ hcheeg.trans (G.edgeIsoperimetric_le_degree hV2 v)
            have htwice : (∑ v : V, (G.degree v : ℝ)) = 2 * (G.edgeFinset.card : ℝ) := by
              exact_mod_cast G.sum_degrees_eq_twice_card_edges
            linarith
          let r : ℝ := ε * (d : ℝ)
          have hr_pos : 0 < r := by positivity
          have hr_le_d : r ≤ (d : ℝ) := by
            have h1 : ε * (d : ℝ) ≤ 1 * (d : ℝ) := by gcongr
            linarith
          have hlog_r_pos : 0 < Real.log r := Real.log_pos (by linarith)
          have hsqrt_r_pos : 0 < Real.sqrt (Real.log r) := Real.sqrt_pos.mpr hlog_r_pos
          have hsqrt_r_le : Real.sqrt (Real.log r) ≤ Real.sqrt (Real.log (d : ℝ)) :=
            Real.sqrt_le_sqrt (Real.log_le_log (by linarith) hr_le_d)
          have hKT_G : c_KT * r / Real.sqrt (Real.log r) ≤ (G.hadwigerNumber : ℝ) := by
            have h1 : c_KT * r / Real.sqrt (Real.log r) ≤
                c_KT₁ * r / Real.sqrt (Real.log r) :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_right hc_KT_1 hr_pos.le) hsqrt_r_pos.le
            exact h1.trans (hKT₁ G r hεd hG_avg)
          have hβ_le : β ≤ c_KT * ε / 4 :=
            (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
          have hd_gt : Real.sqrt ((n : ℝ) * (d : ℝ)) / 4 < (d : ℝ) := by linarith
          calc
            β * Real.sqrt ((n : ℝ) * (d : ℝ) / Real.log (d : ℝ))
                ≤ (c_KT * ε / 4) * Real.sqrt ((n : ℝ) * (d : ℝ) / Real.log (d : ℝ)) := by gcongr
            _ = (c_KT * ε / 4) *
                (Real.sqrt ((n : ℝ) * (d : ℝ)) / Real.sqrt (Real.log (d : ℝ))) := by rw [hS_eq]
            _ = c_KT * (ε * (Real.sqrt ((n : ℝ) * (d : ℝ)) / 4)) /
                Real.sqrt (Real.log (d : ℝ)) := by ring
            _ ≤ c_KT * (ε * (d : ℝ)) / Real.sqrt (Real.log r) := by gcongr
            _ ≤ (G.hadwigerNumber : ℝ) := hKT_G
  · push Not at hε1
    refine ⟨1, zero_lt_one, 3, fun {V} _ hn G _ {d} hd hmax hcheeg ↦ False.elim ?_⟩
    have hV2 : 2 ≤ Fintype.card V := by omega
    obtain ⟨v⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
    have hdeg1 : G.edgeIsoperimetric ≤ (G.degree v : ℝ) := G.edgeIsoperimetric_le_degree hV2 v
    have hdeg2 : (G.degree v : ℝ) ≤ (G.maxDegree : ℝ) := Nat.cast_le.mpr (G.degree_le_maxDegree v)
    have hdeg3 : (G.maxDegree : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hmax
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have hlt : (d : ℝ) < ε * (d : ℝ) := by nlinarith
    linarith

/-! ### 2. Spectral Corollary and Krivelevich–Nenadov Theorems -/

private lemma adjMatrix_mulVec_indicator_of_adj_closed {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (S : Finset V) (hS : ∀ {u w : V}, G.Adj u w → (u ∈ S ↔ w ∈ S)) :
    G.adjMatrix ℝ *ᵥ (fun v ↦ if v ∈ S then (1 : ℝ) else 0) =
      (d : ℝ) • (fun v ↦ if v ∈ S then (1 : ℝ) else 0) := by
  ext u
  rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  split_ifs with hu
  · have hsum : ∑ w : V, G.adjMatrix ℝ u w * (if w ∈ S then (1 : ℝ) else 0) =
        ∑ w : V, G.adjMatrix ℝ u w := by
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      by_cases hadj : G.Adj u w
      · simp [(hS hadj).mp hu]
      · simp [SimpleGraph.adjMatrix_apply, hadj]
    rw [hsum]
    have hrow : ∑ w : V, G.adjMatrix ℝ u w = (G.degree u : ℝ) := by
      simp_rw [SimpleGraph.adjMatrix_apply, ← G.mem_neighborFinset]
      rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter,
        G.card_neighborFinset_eq_degree]
    rw [hrow, hreg.degree_eq u, mul_one]
  · have hsum : ∑ w : V, G.adjMatrix ℝ u w * (if w ∈ S then (1 : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun w _ ↦ ?_
      by_cases hadj : G.Adj u w
      · have hw : w ∉ S := fun hw ↦ hu ((hS hadj).mpr hw)
        simp [hw]
      · simp [SimpleGraph.adjMatrix_apply, hadj]
    rw [hsum, mul_zero]

private lemma not_connected_second_eigenvalue_ge_degree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (h2 : 2 ≤ Fintype.card V) (hnconn : ¬ G.Connected) :
    (d : ℝ) ≤ G.adjEigenvalues ⟨1, h2⟩ := by
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hnpre : ¬ G.Preconnected := fun hpre ↦ hnconn ⟨hpre⟩
  simp only [SimpleGraph.Preconnected, not_forall] at hnpre
  obtain ⟨v₁, v₂, hnreach⟩ := hnpre
  let S₁ : Finset V := Finset.univ.filter fun v ↦ G.Reachable v₁ v
  let S₂ : Finset V := S₁ᶜ
  have hv₁ : v₁ ∈ S₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ v₁, SimpleGraph.Reachable.refl v₁⟩
  have hv₂ : v₂ ∈ S₂ := Finset.mem_compl.mpr (by simp [S₁, hnreach])
  have hadj_S₁ : ∀ {u w : V}, G.Adj u w → (u ∈ S₁ ↔ w ∈ S₁) := fun {u w} hadj ↦ by
    simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ h.trans hadj.reachable, fun h ↦ h.trans hadj.symm.reachable⟩
  have hadj_S₂ : ∀ {u w : V}, G.Adj u w → (u ∈ S₂ ↔ w ∈ S₂) := fun {u w} hadj ↦ by
    simp only [S₂, Finset.mem_compl, not_iff_not]; exact hadj_S₁ hadj
  let f₁ : EuclideanSpace ℝ V := WithLp.toLp 2 fun v ↦ if v ∈ S₁ then (1 : ℝ) else 0
  let f₂ : EuclideanSpace ℝ V := WithLp.toLp 2 fun v ↦ if v ∈ S₂ then (1 : ℝ) else 0
  have hf₁_eig : G.adjMatrix ℝ *ᵥ ⇑f₁ = (d : ℝ) • ⇑f₁ :=
    adjMatrix_mulVec_indicator_of_adj_closed G hreg S₁ hadj_S₁
  have hf₂_eig : G.adjMatrix ℝ *ᵥ ⇑f₂ = (d : ℝ) • ⇑f₂ :=
    adjMatrix_mulVec_indicator_of_adj_closed G hreg S₂ hadj_S₂
  let hA := G.isHermitian_adjMatrix_real
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let b := hA.eigenvectorBasis.reindex e.symm
  let j₀ : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
  let j₁ : Fin (Fintype.card V) := ⟨1, h2⟩
  let b₀ := b j₀
  let u : EuclideanSpace ℝ V :=
    if ⟪f₁, b₀⟫_ℝ = 0 then f₁ else ⟪f₂, b₀⟫_ℝ • f₁ - ⟪f₁, b₀⟫_ℝ • f₂
  have hu_ne : u ≠ 0 := by
    dsimp only [u]
    split_ifs with h10
    · intro h0
      have hv := congrArg (fun z : EuclideanSpace ℝ V ↦ z v₁) h0
      simp [f₁, hv₁] at hv
    · intro h0
      have hv := congrArg (fun z : EuclideanSpace ℝ V ↦ z v₂) h0
      have hv₂₁ : v₂ ∉ S₁ := Finset.mem_compl.mp hv₂
      have hv' : ⟪f₁, b₀⟫_ℝ = 0 := by simpa [f₁, f₂, hv₂, hv₂₁] using hv
      exact h10 hv'
  have hu_inner : ⟪u, b₀⟫_ℝ = 0 := by
    dsimp only [u]
    split_ifs with h
    · exact h
    · rw [inner_sub_left, inner_smul_left, inner_smul_left]
      simp only [starRingEnd_apply, star_trivial]; ring
  have hu_eig : G.adjMatrix ℝ *ᵥ ⇑u = (d : ℝ) • ⇑u := by
    dsimp only [u]
    split_ifs
    · exact hf₁_eig
    · change G.adjMatrix ℝ *ᵥ (⟪f₂, b₀⟫_ℝ • ⇑f₁ - ⟪f₁, b₀⟫_ℝ • ⇑f₂) =
        (d : ℝ) • (⟪f₂, b₀⟫_ℝ • ⇑f₁ - ⟪f₁, b₀⟫_ℝ • ⇑f₂)
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, hf₁_eig, hf₂_eig,
        smul_comm ⟪f₂, b₀⟫_ℝ, smul_comm ⟪f₁, b₀⟫_ℝ, smul_sub]
  let T := Matrix.toEuclideanLin (G.adjMatrix ℝ)
  have hTu : T u = (d : ℝ) • u := by
    ext v; have hv := congrFun hu_eig v; simpa [T, Matrix.toLpLin_apply] using hv
  have hlhs : ⟪u, T u⟫_ℝ = (d : ℝ) * ‖u‖ ^ 2 := by
    rw [hTu, inner_smul_right, real_inner_self_eq_norm_sq]
  have hrepr_j : ∀ j : Fin (Fintype.card V), b.repr (T u) j = G.adjEigenvalues j * b.repr u j := by
    intro j
    rw [b.repr_apply_apply, b.repr_apply_apply]
    have hsym : T.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
    rw [← hsym (b j) u]
    have hbj : T (b j) = G.adjEigenvalues j • b j := by
      ext v
      have hev := congrFun (hA.mulVec_eigenvectorBasis (e j)) v
      have heig : hA.eigenvalues (e j) = G.adjEigenvalues j := by
        simp [G.adjEigenvalues_def, Matrix.IsHermitian.eigenvalues, e]
      simpa [b, T, Matrix.toLpLin_apply, heig] using hev
    rw [hbj, inner_smul_left, starRingEnd_apply, star_trivial]
  have hquad : ⟪u, T u⟫_ℝ =
      ∑ j : Fin (Fintype.card V), G.adjEigenvalues j * (b.repr u j) ^ 2 := by
    rw [← b.repr.inner_map_map u (T u), PiLp.inner_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hrepr_j j, RCLike.inner_apply, conj_trivial]; ring
  have hnorm_sq : ‖u‖ ^ 2 = ∑ j : Fin (Fintype.card V), (b.repr u j) ^ 2 := by
    rw [← b.repr.norm_map u, EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
  have hrepr_j₀ : b.repr u j₀ = 0 := by rw [b.repr_apply_apply, real_inner_comm]; exact hu_inner
  have hquad_erase : ⟪u, T u⟫_ℝ =
      ∑ j ∈ Finset.univ.erase j₀, G.adjEigenvalues j * (b.repr u j) ^ 2 := by
    rw [hquad, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀), hrepr_j₀]; simp
  have hnorm_erase : ‖u‖ ^ 2 = ∑ j ∈ Finset.univ.erase j₀, (b.repr u j) ^ 2 := by
    rw [hnorm_sq, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀), hrepr_j₀]; simp
  have hrhs : ⟪u, T u⟫_ℝ ≤ G.adjEigenvalues j₁ * ‖u‖ ^ 2 := by
    rw [hquad_erase, hnorm_erase, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hjne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
    have hj₁_le : j₁ ≤ j := by
      change 1 ≤ j.val; have hj0 : j.val ≠ 0 := fun h0 ↦ hjne (Fin.ext h0); omega
    exact mul_le_mul_of_nonneg_right (G.adjEigenvalues_antitone hj₁_le) (sq_nonneg _)
  exact le_of_mul_le_mul_right (hlhs ▸ hrhs) (sq_pos_of_pos (norm_pos_iff.mpr hu_ne))

/-- **Spectral Complete Minor Corollary**: for every `ε > 0` (in
particular every `ε ∈ (0, 1]` as stated in the paper), there exist constants `β > 0` and `n₀ ≥ 2`
such that every `n`-vertex `d`-regular finite simple graph `G` (`n ≥ n₀`, `d ≥ 3`) whose second
largest adjacency eigenvalue satisfies `λ₂(G) ≤ (1 - ε) * d` has Hadwiger number at least
`β * Real.sqrt (n * d / Real.log d)`. -/
theorem spectral_complete_minor {ε : ℝ} (hε0 : 0 < ε) :
    ∃ β : ℝ, 0 < β ∧ ∃ n₀ : ℕ, ∃ hn₀ : 2 ≤ n₀,
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (hn : n₀ ≤ Fintype.card V)
        (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ},
        3 ≤ d → G.IsRegularOfDegree d →
        G.adjEigenvalues ⟨1, lt_of_lt_of_le Nat.one_lt_two (hn₀.trans hn)⟩ ≤ (1 - ε) * (d : ℝ) →
        β * Real.sqrt ((Fintype.card V : ℝ) * (d : ℝ) / Real.log (d : ℝ)) ≤
          (G.hadwigerNumber : ℝ) := by
  obtain ⟨β, hβ, n₁, hmain⟩ := large_complete_minor_of_cheeger (by positivity : 0 < ε / 2)
  let n₀ : ℕ := max n₁ 2
  have hn₀ : 2 ≤ n₀ := le_max_right n₁ 2
  refine ⟨β, hβ, n₀, hn₀, ?_⟩
  intro V _ _ hn G _ d hd hreg heig
  have hn₁ : n₁ ≤ Fintype.card V := (le_max_left n₁ 2).trans hn
  have h2 : 2 ≤ Fintype.card V := hn₀.trans hn
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hconn : G.Connected := by
    by_contra hnconn
    have hge := not_connected_second_eigenvalue_ge_degree G hreg h2 hnconn
    have hlt : (1 - ε) * (d : ℝ) < (d : ℝ) := by nlinarith
    linarith
  have hcheeg : (ε / 2) * (d : ℝ) ≤ G.edgeIsoperimetric := by
    obtain ⟨S, hSpos, hShalf, hSeq⟩ := G.exists_finset_edgeIsoperimetric_eq h2
    rw [hSeq, ← G.cutEdgeCount_compl_eq_outCutArcCount_toDigraph S,
      G.cutEdgeCount_compl_eq_edgeCutCount S]
    have hcut := G.one_sub_second_eig_mul_le_edgeCutCount hconn hreg (by omega : 1 ≤ d) h2 S
    let hnorm := G.isHermitian_normAdjMatrix d
    let θ₁ := hnorm.eigenvalues₀ ⟨1, h2⟩
    have hθ₁_eq : θ₁ = G.adjEigenvalues ⟨1, h2⟩ / (d : ℝ) := by
      have h1 := G.eigenvalues₀_normAdjMatrix_eq hd_pos ⟨1, h2⟩
      simpa [θ₁, G.adjEigenvalues_def] using h1
    have h1_sub_θ₁ : ε ≤ 1 - θ₁ := by
      rw [hθ₁_eq]
      have hdiv : G.adjEigenvalues ⟨1, h2⟩ / (d : ℝ) ≤ 1 - ε := (div_le_iff₀ hd_pos).mpr heig
      linarith
    have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
      exact_mod_cast (by omega : 0 < Fintype.card V)
    have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hSpos
    have hn_sub_S : (Fintype.card V : ℝ) / 2 ≤ (Fintype.card V : ℝ) - (S.card : ℝ) := by
      have h1 : (2 : ℝ) * (S.card : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hShalf
      linarith
    have hmul_le : ε * ((d : ℝ) * (S.card : ℝ) * ((Fintype.card V : ℝ) / 2)) ≤
        (1 - θ₁) * ((d : ℝ) * (S.card : ℝ) * ((Fintype.card V : ℝ) - (S.card : ℝ))) := by
      calc
        ε * ((d : ℝ) * (S.card : ℝ) * ((Fintype.card V : ℝ) / 2))
            ≤ ε * ((d : ℝ) * (S.card : ℝ) * ((Fintype.card V : ℝ) - (S.card : ℝ))) := by gcongr
        _ ≤ (1 - θ₁) * ((d : ℝ) * (S.card : ℝ) * ((Fintype.card V : ℝ) - (S.card : ℝ))) :=
          mul_le_mul_of_nonneg_right h1_sub_θ₁ (mul_nonneg (by positivity) (by linarith))
    have hprod_le : ((ε / 2) * (d : ℝ) * (S.card : ℝ)) * (Fintype.card V : ℝ) ≤
        (G.edgeCutCount S : ℝ) * (Fintype.card V : ℝ) := by
      have h1 : ε * ((d : ℝ) * (S.card : ℝ) * ((Fintype.card V : ℝ) / 2)) =
          ((ε / 2) * (d : ℝ) * (S.card : ℝ)) * (Fintype.card V : ℝ) := by ring
      have h2' : (Fintype.card V : ℝ) * (G.edgeCutCount S : ℝ) =
          (G.edgeCutCount S : ℝ) * (Fintype.card V : ℝ) := by ring
      linarith
    exact (le_div_iff₀ hS_pos).mpr (le_of_mul_le_mul_right hprod_le hn_pos)
  have hmax : G.maxDegree ≤ d :=
    G.maxDegree_le_of_forall_degree_le d fun v ↦ (hreg.degree_eq v).le
  exact hmain hn₁ G hd hmax hcheeg

/-- **Krivelevich–Nenadov Strong Cheeger Complete Minor Theorem** (`\label{thm:KN-strong}`,
Krivelevich and Nenadov, *Complete minors in graphs without sparse cuts*, Int. Math. Res. Not.
IMRN 12, 2021): for every `ε > 0`, there exist constants `β > 0` and `n₀, d₀ ∈ ℕ` such that every
`n`-vertex finite simple graph `G` (`n ≥ n₀`) with maximum degree at most `d ≥ d₀`,
edge-isoperimetric constant at least `ε * d`, and restricted edge-isoperimetric constant
`h_{ε n}(G) ≥ (1 / 2 + ε) * d` satisfies
`β * Real.sqrt (n * d / Real.log d) ≤ G.hadwigerNumber`. -/
theorem krivelevichNenadov_strong_cheeger_minor {ε : ℝ} (hε : 0 < ε) :
    ∃ β : ℝ, 0 < β ∧ ∃ n₀ d₀ : ℕ,
      ∀ {V : Type u} [Fintype V], n₀ ≤ Fintype.card V →
        ∀ (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ},
          d₀ ≤ d → G.maxDegree ≤ d → ε * (d : ℝ) ≤ G.edgeIsoperimetric →
          (1 / 2 + ε) * (d : ℝ) ≤ G.restrictedEdgeIsoperimetric (ε * (Fintype.card V : ℝ)) →
          β * Real.sqrt ((Fintype.card V : ℝ) * (d : ℝ) / Real.log (d : ℝ)) ≤
            (G.hadwigerNumber : ℝ) := by
  obtain ⟨β, hβ, n₀, hmain⟩ := large_complete_minor_of_cheeger hε
  refine ⟨β, hβ, n₀, 3, ?_⟩
  intro V _ hn G _ d hd hmax hcheeg _
  exact hmain hn G hd hmax hcheeg

/-- **Krivelevich–Nenadov Question** (`\label{ques:KN}`, Krivelevich and Nenadov, *Complete
minors in graphs without sparse cuts*, Int. Math. Res. Not. IMRN 12, 2021): for every `ε > 0`,
do there exist constants `β > 0` and `n₀ ∈ ℕ` such that every `n`-vertex finite simple graph `G`
(`n ≥ n₀`) with maximum degree at most `d ≥ 3` and edge-isoperimetric constant at least `ε * d`
satisfies `β * Real.sqrt (n * d / Real.log d) ≤ G.hadwigerNumber`? -/
def krivelevichNenadov_question : Prop :=
  ∀ {ε : ℝ}, 0 < ε →
    ∃ β : ℝ, 0 < β ∧ ∃ n₀ : ℕ,
      ∀ {V : Type u} [Fintype V], n₀ ≤ Fintype.card V →
        ∀ (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ},
          3 ≤ d → G.maxDegree ≤ d → ε * (d : ℝ) ≤ G.edgeIsoperimetric →
          β * Real.sqrt ((Fintype.card V : ℝ) * (d : ℝ) / Real.log (d : ℝ)) ≤
            (G.hadwigerNumber : ℝ)

/-- Definitional expansion of `Papers.arxiv_2609_15414.krivelevichNenadov_question`. -/
lemma krivelevichNenadov_question_def :
    krivelevichNenadov_question.{u} =
      (∀ {ε : ℝ}, 0 < ε →
        ∃ β : ℝ, 0 < β ∧ ∃ n₀ : ℕ,
          ∀ {V : Type u} [Fintype V], n₀ ≤ Fintype.card V →
            ∀ (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ},
              3 ≤ d → G.maxDegree ≤ d → ε * (d : ℝ) ≤ G.edgeIsoperimetric →
              β * Real.sqrt ((Fintype.card V : ℝ) * (d : ℝ) / Real.log (d : ℝ)) ≤
                (G.hadwigerNumber : ℝ)) :=
  rfl

/-- Unfolding equivalence for `Papers.arxiv_2609_15414.krivelevichNenadov_question`. -/
@[simp, grind =]
theorem krivelevichNenadov_question_iff :
    krivelevichNenadov_question.{u} ↔
      ∀ {ε : ℝ}, 0 < ε →
        ∃ β : ℝ, 0 < β ∧ ∃ n₀ : ℕ,
          ∀ {V : Type u} [Fintype V], n₀ ≤ Fintype.card V →
            ∀ (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ},
              3 ≤ d → G.maxDegree ≤ d → ε * (d : ℝ) ≤ G.edgeIsoperimetric →
              β * Real.sqrt ((Fintype.card V : ℝ) * (d : ℝ) / Real.log (d : ℝ)) ≤
                (G.hadwigerNumber : ℝ) :=
  Iff.rfl

/-- Affirmative resolution of the Krivelevich–Nenadov question via
`Papers.arxiv_2609_15414.large_complete_minor_of_cheeger`. -/
theorem krivelevichNenadov_question_affirmative : krivelevichNenadov_question.{u} :=
  fun hε ↦ large_complete_minor_of_cheeger hε

/-! ### 3. Intended-Domain Non-Vacuity Witnesses -/

section Witnesses

/-- For `m ≥ 3`, `completeBipartiteGraph (Fin m) (Fin m)` is neither complete nor edgeless. -/
theorem completeBipartiteGraph_fin_ne_top_and_ne_bot {m : ℕ} (hm : 3 ≤ m) :
    completeBipartiteGraph (Fin m) (Fin m) ≠ ⊤ ∧
      completeBipartiteGraph (Fin m) (Fin m) ≠ ⊥ := by
  refine ⟨fun htop ↦ ?_, fun hbot ↦ ?_⟩
  · let u : Fin m ⊕ Fin m := Sum.inl ⟨0, by omega⟩
    let v : Fin m ⊕ Fin m := Sum.inl ⟨1, by omega⟩
    have huv : u ≠ v := fun h ↦ by
      have h01 : (0 : ℕ) = 1 := congrArg Fin.val (Sum.inl.inj h)
      omega
    have hadj : (completeBipartiteGraph (Fin m) (Fin m)).Adj u v := htop ▸ huv
    simp [u, v] at hadj
  · have hadj : (completeBipartiteGraph (Fin m) (Fin m)).Adj
        (Sum.inl ⟨0, by omega⟩) (Sum.inr ⟨0, by omega⟩) := by simp
    rw [hbot] at hadj
    exact hadj

/-- For every `m : ℕ`, `completeBipartiteGraph (Fin m) (Fin m)` is `m`-regular. -/
theorem completeBipartiteGraph_fin_isRegularOfDegree (m : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin m) (Fin m)).Adj] :
    (completeBipartiteGraph (Fin m) (Fin m)).IsRegularOfDegree m := by
  intro v
  rw [← (completeBipartiteGraph (Fin m) (Fin m)).card_neighborFinset_eq_degree]
  rcases v with i | j
  · have hset : (completeBipartiteGraph (Fin m) (Fin m)).neighborFinset (Sum.inl i) =
        (Finset.univ : Finset (Fin m)).map ⟨Sum.inr, Sum.inr_injective⟩ := by
      ext w
      rcases w with i' | j' <;> simp [(completeBipartiteGraph (Fin m) (Fin m)).mem_neighborFinset]
    rw [hset, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  · have hset : (completeBipartiteGraph (Fin m) (Fin m)).neighborFinset (Sum.inr j) =
        (Finset.univ : Finset (Fin m)).map ⟨Sum.inl, Sum.inl_injective⟩ := by
      ext w
      rcases w with i' | j' <;> simp [(completeBipartiteGraph (Fin m) (Fin m)).mem_neighborFinset]
    rw [hset, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- For `m ≥ 3`, `completeBipartiteGraph (Fin m) (Fin m)` is connected. -/
theorem completeBipartiteGraph_fin_connected {m : ℕ} (hm : 3 ≤ m) :
    (completeBipartiteGraph (Fin m) (Fin m)).Connected := by
  let a₀ : Fin m := ⟨0, by omega⟩
  let b₀ : Fin m := ⟨0, by omega⟩
  refine { preconnected := fun u v ↦ ?_, nonempty := ⟨Sum.inl a₀⟩ }
  rcases u with a | b <;> rcases v with a' | b'
  · exact (show (completeBipartiteGraph (Fin m) (Fin m)).Adj (.inl a) (.inr b₀)
        by simp).reachable.trans
      (show (completeBipartiteGraph (Fin m) (Fin m)).Adj (.inr b₀) (.inl a') by simp).reachable
  · exact (show (completeBipartiteGraph (Fin m) (Fin m)).Adj (.inl a) (.inr b') by simp).reachable
  · exact (show (completeBipartiteGraph (Fin m) (Fin m)).Adj (.inr b) (.inl a') by simp).reachable
  · exact (show (completeBipartiteGraph (Fin m) (Fin m)).Adj (.inr b) (.inl a₀)
        by simp).reachable.trans
      (show (completeBipartiteGraph (Fin m) (Fin m)).Adj (.inl a₀) (.inr b') by simp).reachable

/-- For every `m ≥ 3`, `completeBipartiteGraph (Fin m) (Fin m)` has edge-isoperimetric constant
at least `(1 / 2) * m`. -/
theorem half_mul_le_edgeIsoperimetric_completeBipartiteGraph_fin {m : ℕ} (hm : 3 ≤ m) :
    (1 / 2 : ℝ) * (m : ℝ) ≤ (completeBipartiteGraph (Fin m) (Fin m)).edgeIsoperimetric := by
  classical
  let G := completeBipartiteGraph (Fin m) (Fin m)
  have hcard2 : 2 ≤ Fintype.card (Fin m ⊕ Fin m) := by
    simp only [Fintype.card_sum, Fintype.card_fin]; omega
  obtain ⟨S, hSpos, hShalf, hSeq⟩ := G.exists_finset_edgeIsoperimetric_eq hcard2
  rw [hSeq, ← G.cutEdgeCount_compl_eq_outCutArcCount_toDigraph S, G.cutEdgeCount_def]
  let A : Finset (Fin m) := Finset.univ.filter fun i ↦ Sum.inl i ∈ S
  let B : Finset (Fin m) := Finset.univ.filter fun j ↦ Sum.inr j ∈ S
  have hS_eq : S =
      A.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ B.map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext v; rcases v with i | j <;> simp [A, B]
  have hAB_disj : Disjoint (A.map ⟨Sum.inl, Sum.inl_injective⟩)
      (B.map ⟨Sum.inr, Sum.inr_injective⟩) := by
    rw [Finset.disjoint_left]
    intro v hvA hvB
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hvA
    obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hvB
    cases hj
  have hScard : S.card = A.card + B.card := by
    rw [hS_eq, Finset.card_union_of_disjoint hAB_disj, Finset.card_map, Finset.card_map]
  let f₁ : Fin m × Fin m → (Fin m ⊕ Fin m) × (Fin m ⊕ Fin m) :=
    fun p ↦ (Sum.inl p.1, Sum.inr p.2)
  let f₂ : Fin m × Fin m → (Fin m ⊕ Fin m) × (Fin m ⊕ Fin m) :=
    fun p ↦ (Sum.inr p.2, Sum.inl p.1)
  have hf₁_inj : Function.Injective f₁ := fun p₁ p₂ h ↦
    Prod.ext (Sum.inl.inj (Prod.mk.inj h).1) (Sum.inr.inj (Prod.mk.inj h).2)
  have hf₂_inj : Function.Injective f₂ := fun p₁ p₂ h ↦
    Prod.ext (Sum.inl.inj (Prod.mk.inj h).2) (Sum.inr.inj (Prod.mk.inj h).1)
  let E₁ := (A ×ˢ (Finset.univ \ B)).image f₁
  let E₂ := ((Finset.univ \ A) ×ˢ B).image f₂
  have hE_disj : Disjoint E₁ E₂ := by
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    obtain ⟨p₁, _, rfl⟩ := Finset.mem_image.mp he₁
    obtain ⟨p₂, _, hp⟩ := Finset.mem_image.mp he₂
    cases (Prod.mk.inj hp).1
  have hE_eq : G.interedges S Sᶜ = E₁ ∪ E₂ := by
    ext ⟨u, v⟩
    simp only [SimpleGraph.mem_interedges_iff, Finset.mem_compl, Finset.mem_union]
    rcases u with i | j <;> rcases v with i' | j'
    · have hnadj : ¬ G.Adj (Sum.inl i) (Sum.inl i') := by simp [G]
      simp [hnadj, E₁, E₂, f₁, f₂]
    · have hadj : G.Adj (Sum.inl i) (Sum.inr j') := by simp [G]
      simp only [E₁, E₂, f₁, f₂, Finset.mem_image, Finset.mem_product, Finset.mem_sdiff,
        Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq, Sum.inl.injEq,
        Sum.inr.injEq, A, B]
      constructor
      · rintro ⟨hi, hj, _⟩
        exact Or.inl ⟨(i, j'), ⟨hi, hj⟩, rfl, rfl⟩
      · rintro (⟨⟨a, b⟩, ⟨ha, hb⟩, rfl, rfl⟩ | ⟨⟨a, b⟩, _, h, _⟩)
        · exact ⟨ha, hb, hadj⟩
        · cases h
    · have hadj : G.Adj (Sum.inr j) (Sum.inl i') := by simp [G]
      simp only [E₁, E₂, f₁, f₂, Finset.mem_image, Finset.mem_product, Finset.mem_sdiff,
        Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq, Sum.inl.injEq,
        Sum.inr.injEq, A, B]
      constructor
      · rintro ⟨hj, hi, _⟩
        exact Or.inr ⟨(i', j), ⟨hi, hj⟩, rfl, rfl⟩
      · rintro (⟨⟨a, b⟩, _, h, _⟩ | ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl, rfl⟩)
        · cases h
        · exact ⟨hb, ha, hadj⟩
    · have hnadj : ¬ G.Adj (Sum.inr j) (Sum.inr j') := by simp [G]
      simp [hnadj, E₁, E₂, f₁, f₂]
  have hA_compl : (Finset.univ \ A : Finset (Fin m)).card = m - A.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, Fintype.card_fin]
  have hB_compl : (Finset.univ \ B : Finset (Fin m)).card = m - B.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ B), Finset.card_univ, Fintype.card_fin]
  have hcut_eq : (G.interedges S Sᶜ).card =
      A.card * (m - B.card) + (m - A.card) * B.card := by
    rw [hE_eq, Finset.card_union_of_disjoint hE_disj, Finset.card_image_of_injective _ hf₁_inj,
      Finset.card_image_of_injective _ hf₂_inj, Finset.card_product, Finset.card_product,
      hA_compl, hB_compl]
  have hA_le : A.card ≤ m := (Finset.card_le_univ A).trans_eq (Fintype.card_fin m)
  have hB_le : B.card ≤ m := (Finset.card_le_univ B).trans_eq (Fintype.card_fin m)
  have hShalf' : A.card + B.card ≤ m := by
    simp only [Fintype.card_sum, Fintype.card_fin] at hShalf; omega
  have hcut_real : ((G.interedges S Sᶜ).card : ℝ) =
      (A.card : ℝ) * ((m : ℝ) - (B.card : ℝ)) + ((m : ℝ) - (A.card : ℝ)) * (B.card : ℝ) := by
    rw [hcut_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hB_le, Nat.cast_sub hA_le]
  have hineq : (m : ℝ) * (S.card : ℝ) ≤ 2 * ((G.interedges S Sᶜ).card : ℝ) := by
    have h1 : (A.card : ℝ) + (B.card : ℝ) ≤ (m : ℝ) := by exact_mod_cast hShalf'
    have h2 : 0 ≤ ((m : ℝ) - ((A.card : ℝ) + (B.card : ℝ))) * ((A.card : ℝ) + (B.card : ℝ)) :=
      mul_nonneg (sub_nonneg.mpr h1) (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    have h3 : 0 ≤ ((A.card : ℝ) - (B.card : ℝ)) ^ 2 := sq_nonneg _
    have hScast : (S.card : ℝ) = (A.card : ℝ) + (B.card : ℝ) := by exact_mod_cast hScard
    rw [hcut_real, hScast]
    linarith
  have hSpos_real : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hSpos
  rw [le_div_iff₀ hSpos_real]
  linarith

/-- For every `m ≥ 3`, the second largest adjacency eigenvalue of
`completeBipartiteGraph (Fin m) (Fin m)` is nonpositive. -/
theorem adjEigenvalues_one_completeBipartiteGraph_fin_le_zero {m : ℕ} (hm : 3 ≤ m)
    [DecidableRel (completeBipartiteGraph (Fin m) (Fin m)).Adj] :
    (completeBipartiteGraph (Fin m) (Fin m)).adjEigenvalues
      ⟨1, by simp [Fintype.card_sum]; omega⟩ ≤ 0 := by
  let G := completeBipartiteGraph (Fin m) (Fin m)
  have hne : Nonempty (Fin m ⊕ Fin m) := ⟨Sum.inl ⟨0, by omega⟩⟩
  have h2 : 2 ≤ Fintype.card (Fin m ⊕ Fin m) := by
    simp only [Fintype.card_sum, Fintype.card_fin]; omega
  have hconn : G.Connected := completeBipartiteGraph_fin_connected hm
  have hreg : G.IsRegularOfDegree m := completeBipartiteGraph_fin_isRegularOfDegree m
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  let hA := G.isHermitian_adjMatrix_real
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m ⊕ Fin m)))
  let b := hA.eigenvectorBasis.reindex e.symm
  let j₀ : Fin (Fintype.card (Fin m ⊕ Fin m)) := ⟨0, Fintype.card_pos⟩
  let j₁ : Fin (Fintype.card (Fin m ⊕ Fin m)) := ⟨1, h2⟩
  have h0_norm : (G.isHermitian_normAdjMatrix m).eigenvalues₀ j₀ = 1 :=
    G.eigenvalues₀_zero_normAdjMatrix_eq_one hreg (by omega : 1 ≤ m)
  have h0_adj : G.adjEigenvalues j₀ = (m : ℝ) := by
    have h1 := G.eigenvalues₀_normAdjMatrix_eq hm_pos j₀
    rw [h0_norm, eq_div_iff hm_pos.ne', one_mul] at h1
    simpa [G.adjEigenvalues_def] using h1.symm
  have hb0_mem : b j₀ ∈ G.adjEuclideanEigenspace (m : ℝ) := by
    rw [G.mem_adjEuclideanEigenspace_iff]
    ext v
    have hev := congrFun (hA.mulVec_eigenvectorBasis (e j₀)) v
    have heig : hA.eigenvalues (e j₀) = (m : ℝ) := by
      simpa [G.adjEigenvalues_def, Matrix.IsHermitian.eigenvalues, e] using h0_adj
    simpa [b, heig] using hev
  have hspan := hconn.adjEuclideanEigenspace_degree_eq_span_one hreg
  rw [hspan, Submodule.mem_span_singleton] at hb0_mem
  obtain ⟨c, hc⟩ := hb0_mem
  have hc_ne : c ≠ 0 := by
    rintro rfl; rw [zero_smul] at hc; exact b.orthonormal.ne_zero j₀ hc.symm
  have hb01 : ⟪b j₀, b j₁⟫_ℝ = 0 :=
    b.orthonormal.inner_eq_zero (by simp [j₀, j₁, Fin.ext_iff])
  rw [← hc, inner_smul_left, starRingEnd_apply, star_trivial, mul_eq_zero] at hb01
  have hones_inner : ⟪WithLp.toLp 2 (fun _ : Fin m ⊕ Fin m ↦ (1 : ℝ)), b j₁⟫_ℝ = 0 :=
    hb01.resolve_left hc_ne
  have hsum_inr : (∑ j : Fin m, b j₁ (Sum.inr j)) = -(∑ i : Fin m, b j₁ (Sum.inl i)) := by
    rw [PiLp.inner_apply, Fintype.sum_sum_type] at hones_inner
    simp only [RCLike.inner_apply, conj_trivial, mul_one] at hones_inner
    linarith
  have hb1_eig : G.adjMatrix ℝ *ᵥ ⇑(b j₁) = G.adjEigenvalues j₁ • ⇑(b j₁) := by
    ext v
    have hev := congrFun (hA.mulVec_eigenvectorBasis (e j₁)) v
    have heig : hA.eigenvalues (e j₁) = G.adjEigenvalues j₁ := by
      simp [G.adjEigenvalues_def, Matrix.IsHermitian.eigenvalues, e]
    simpa [b, heig] using hev
  have hlhs : (⇑(b j₁)) ⬝ᵥ (G.adjMatrix ℝ *ᵥ ⇑(b j₁)) = G.adjEigenvalues j₁ := by
    rw [hb1_eig, dotProduct_smul, smul_eq_mul]
    have hnorm1 : (⇑(b j₁)) ⬝ᵥ (⇑(b j₁)) = 1 := by
      have h1 : ‖b j₁‖ ^ 2 = 1 := by simp [b.orthonormal.norm_eq_one j₁]
      rw [EuclideanSpace.norm_sq_eq] at h1
      simpa [dotProduct, Real.norm_eq_abs, sq] using h1
    rw [hnorm1, mul_one]
  have hrhs : (⇑(b j₁)) ⬝ᵥ (G.adjMatrix ℝ *ᵥ ⇑(b j₁)) =
      -2 * (∑ i : Fin m, b j₁ (Sum.inl i)) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type]
    have hrow_inl : ∀ i : Fin m,
        (∑ x : Fin m, G.adjMatrix ℝ (Sum.inl i) (Sum.inl x) * b j₁ (Sum.inl x)) +
        (∑ y : Fin m, G.adjMatrix ℝ (Sum.inl i) (Sum.inr y) * b j₁ (Sum.inr y)) =
          ∑ y : Fin m, b j₁ (Sum.inr y) := fun i ↦ by
      have h1 : (∑ x : Fin m, G.adjMatrix ℝ (Sum.inl i) (Sum.inl x) * b j₁ (Sum.inl x)) = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by
          simp only [SimpleGraph.adjMatrix_apply]
          split_ifs with h <;> [simp [G] at h; exact zero_mul _]
      have h2 : (∑ y : Fin m, G.adjMatrix ℝ (Sum.inl i) (Sum.inr y) * b j₁ (Sum.inr y)) =
          ∑ y : Fin m, b j₁ (Sum.inr y) :=
        Finset.sum_congr rfl fun y _ ↦ by
          simp only [SimpleGraph.adjMatrix_apply]
          split_ifs with h <;> [exact one_mul _; simp [G] at h]
      rw [h1, zero_add, h2]
    have hrow_inr : ∀ j : Fin m,
        (∑ x : Fin m, G.adjMatrix ℝ (Sum.inr j) (Sum.inl x) * b j₁ (Sum.inl x)) +
        (∑ y : Fin m, G.adjMatrix ℝ (Sum.inr j) (Sum.inr y) * b j₁ (Sum.inr y)) =
          ∑ x : Fin m, b j₁ (Sum.inl x) := fun j ↦ by
      have h1 : (∑ x : Fin m, G.adjMatrix ℝ (Sum.inr j) (Sum.inl x) * b j₁ (Sum.inl x)) =
          ∑ x : Fin m, b j₁ (Sum.inl x) :=
        Finset.sum_congr rfl fun x _ ↦ by
          simp only [SimpleGraph.adjMatrix_apply]
          split_ifs with h <;> [exact one_mul _; simp [G] at h]
      have h2 : (∑ y : Fin m, G.adjMatrix ℝ (Sum.inr j) (Sum.inr y) * b j₁ (Sum.inr y)) = 0 :=
        Finset.sum_eq_zero fun y _ ↦ by
          simp only [SimpleGraph.adjMatrix_apply]
          split_ifs with h <;> [simp [G] at h; exact zero_mul _]
      rw [h1, h2, add_zero]
    simp_rw [hrow_inl, hrow_inr, ← Finset.sum_mul, hsum_inr]
    ring
  have hsq_nonneg : 0 ≤ (∑ i : Fin m, b j₁ (Sum.inl i)) ^ 2 := sq_nonneg _
  linarith

/-- Intended-domain non-vacuity witness for `large_complete_minor_of_cheeger`: for every `n₀ : ℕ`,
`completeBipartiteGraph (Fin (max n₀ 3)) (Fin (max n₀ 3))` is a non-complete, non-edgeless
`d`-regular expander on `2 * max n₀ 3 ≥ n₀` vertices with `d = max n₀ 3 ≥ 3` and Cheeger constant
at least `(1 / 2) * d`, jointly inhabiting all hypotheses of `large_complete_minor_of_cheeger`
at `ε = 1 / 2`. -/
theorem cheeger_minor_witness_completeBipartiteGraph (n₀ : ℕ) :
    let m : ℕ := max n₀ 3
    let G : SimpleGraph (Fin m ⊕ Fin m) := completeBipartiteGraph (Fin m) (Fin m)
    ∃ (_ : DecidableRel G.Adj),
      n₀ ≤ Fintype.card (Fin m ⊕ Fin m) ∧
      3 ≤ m ∧
      G ≠ ⊤ ∧
      G ≠ ⊥ ∧
      G.maxDegree ≤ m ∧
      (1 / 2 : ℝ) * (m : ℝ) ≤ G.edgeIsoperimetric := by
  intro m G
  let instDec : DecidableRel G.Adj :=
    fun u v ↦ inferInstanceAs (Decidable (u.isLeft ∧ v.isRight ∨ u.isRight ∧ v.isLeft))
  refine ⟨instDec, ?_⟩
  have hm3 : 3 ≤ m := le_max_right n₀ 3
  have hn : n₀ ≤ Fintype.card (Fin m ⊕ Fin m) := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    have hm_n0 : n₀ ≤ m := le_max_left n₀ 3
    omega
  have hreg : G.IsRegularOfDegree m := completeBipartiteGraph_fin_isRegularOfDegree m
  have hmax : G.maxDegree ≤ m :=
    G.maxDegree_le_of_forall_degree_le m fun v ↦ (hreg.degree_eq v).le
  obtain ⟨hne_top, hne_bot⟩ := completeBipartiteGraph_fin_ne_top_and_ne_bot hm3
  exact ⟨hn, hm3, hne_top, hne_bot, hmax,
    half_mul_le_edgeIsoperimetric_completeBipartiteGraph_fin hm3⟩

/-- Intended-domain non-vacuity witness for `spectral_complete_minor` on `K_{3,3}`
(`completeBipartiteGraph (Fin 3) (Fin 3)`): a non-complete, non-edgeless `3`-regular connected
graph on `6` vertices with `λ₂(G) ≤ (1 - 1) * 3` and `h(G) ≥ (1 / 2) * 3`. -/
theorem spectral_minor_witness_completeBipartiteGraph_fin_three :
    let G : SimpleGraph (Fin 3 ⊕ Fin 3) := completeBipartiteGraph (Fin 3) (Fin 3)
    ∃ (_ : DecidableRel G.Adj),
      G ≠ ⊤ ∧
      G ≠ ⊥ ∧
      G.IsRegularOfDegree 3 ∧
      (1 / 2 : ℝ) * (3 : ℝ) ≤ G.edgeIsoperimetric ∧
      G.adjEigenvalues ⟨1, by decide⟩ ≤ (1 - 1) * (3 : ℝ) := by
  intro G
  let instDec : DecidableRel G.Adj :=
    fun u v ↦ inferInstanceAs (Decidable (u.isLeft ∧ v.isRight ∨ u.isRight ∧ v.isLeft))
  refine ⟨instDec, ?_⟩
  have hm3 : 3 ≤ 3 := le_rfl
  obtain ⟨hne_top, hne_bot⟩ := completeBipartiteGraph_fin_ne_top_and_ne_bot hm3
  have heig : G.adjEigenvalues ⟨1, by decide⟩ ≤ (1 - 1) * (3 : ℝ) := by
    simpa [G] using adjEigenvalues_one_completeBipartiteGraph_fin_le_zero hm3
  exact ⟨hne_top, hne_bot, completeBipartiteGraph_fin_isRegularOfDegree 3,
    half_mul_le_edgeIsoperimetric_completeBipartiteGraph_fin hm3, heig⟩

/-- Arbitrary-order intended-domain non-vacuity witness for `spectral_complete_minor`: for every
`n₀ : ℕ`, `completeBipartiteGraph (Fin (max n₀ 3)) (Fin (max n₀ 3))` jointly inhabits all
hypotheses of `spectral_complete_minor` at `ε = 1`, `d = max n₀ 3 ≥ 3` on `2 * max n₀ 3 ≥ n₀`
vertices while being neither complete nor edgeless. -/
theorem spectral_minor_witness_completeBipartiteGraph (n₀ : ℕ) :
    let m : ℕ := max n₀ 3
    let G : SimpleGraph (Fin m ⊕ Fin m) := completeBipartiteGraph (Fin m) (Fin m)
    ∃ (_ : DecidableRel G.Adj),
      n₀ ≤ Fintype.card (Fin m ⊕ Fin m) ∧
      3 ≤ m ∧
      G ≠ ⊤ ∧
      G ≠ ⊥ ∧
      G.IsRegularOfDegree m ∧
      G.adjEigenvalues ⟨1, by simp [Fintype.card_sum]; omega⟩ ≤ (1 - 1) * (m : ℝ) := by
  intro m G
  let instDec : DecidableRel G.Adj :=
    fun u v ↦ inferInstanceAs (Decidable (u.isLeft ∧ v.isRight ∨ u.isRight ∧ v.isLeft))
  refine ⟨instDec, ?_⟩
  have hm3 : 3 ≤ m := le_max_right n₀ 3
  have hn : n₀ ≤ Fintype.card (Fin m ⊕ Fin m) := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    have hm_n0 : n₀ ≤ m := le_max_left n₀ 3
    omega
  obtain ⟨hne_top, hne_bot⟩ := completeBipartiteGraph_fin_ne_top_and_ne_bot hm3
  have heig : G.adjEigenvalues ⟨1, by simp [Fintype.card_sum]; omega⟩ ≤ (1 - 1) * (m : ℝ) := by
    simpa [G] using adjEigenvalues_one_completeBipartiteGraph_fin_le_zero hm3
  exact ⟨hn, hm3, hne_top, hne_bot, completeBipartiteGraph_fin_isRegularOfDegree m, heig⟩

end Witnesses

end Papers.arxiv_2609_15414

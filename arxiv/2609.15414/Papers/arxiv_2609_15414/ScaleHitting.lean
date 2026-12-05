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

public import Papers.arxiv_2609_15414.Preliminaries

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Scale Connected Hitting Sets in Bounded-Degree Expanders

Formalization of the scale-dependent connected hitting-set lemma from Section 3 of:
Chengli Li, Leyou Xu, and Bo Zhou, *"Large Complete Minors from a Cheeger Condition"*,
`arXiv:2609.15414v1` (`large-complete-minors.tex`).

## Main declarations

- `Papers.arxiv_2609_15414.exists_connected_hitting_at_scale`:
  existence of a logarithmic-size connected hitting set meeting every target set `W_i` and a
  linear-size connected set meeting at least three-quarters of the target sets `W_i` at scale
  `(d, ℓ)` in a bounded-degree edge expander.

## Source correspondence

- `\label{lem:scale-hitting}`: `Papers.arxiv_2609_15414.exists_connected_hitting_at_scale`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_15414

/-- **Scale Connected Hitting-Set Lemma**: for every
`α ∈ (0, 1 / 2)` and `c ∈ (0, 1 / 32]`, there exists `C > 0` depending only on `(α, c)` such
that for every `ξ ∈ (0, 1 / 2048]`, there exists `d₃ ≥ 3` depending on `(α, c, ξ)` such that
for every `N`-vertex simple graph `H` (`n / 2 ≤ N ≤ n`) with `H.maxDegree ≤ d` (`d ≥ d₃`) and
`H.edgeIsoperimetric ≥ α * d`, any scale `2 ≤ ℓ ≤ n / (2 * d)`, and any family `W₁, ..., W_q`
(`1 ≤ q`, `15 * ξ * n / (16 * ℓ) ≤ q ≤ 4 * ξ * n / ℓ`) of vertex subsets of size at least
`c * d * ℓ`:
(a) there is a nonempty connected set `T` meeting every `W_i` with
    `T.card ≤ C * n * Real.log d / (d * ℓ)`; and
(b) there is a nonempty connected set `T` meeting at least `(3 / 4) * q` of the sets `W_i` with
    `T.card ≤ C * n / (d * ℓ)`. -/
theorem exists_connected_hitting_at_scale {α c : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2)
    (hc0 : 0 < c) (hc1 : c ≤ 1 / 32) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {ξ : ℝ}, 0 < ξ → ξ ≤ 1 / 2048 →
        ∃ d₃ : ℕ, 3 ≤ d₃ ∧
          ∀ {V : Type*} [Fintype V] [DecidableEq V]
            (H : SimpleGraph V) [DecidableRel H.Adj] {n d ℓ : ℕ},
            d₃ ≤ d → 2 ≤ ℓ → (ℓ : ℝ) ≤ (n : ℝ) / (2 * (d : ℝ)) →
            (n : ℝ) / 2 ≤ (Fintype.card V : ℝ) → Fintype.card V ≤ n →
            H.maxDegree ≤ d → α * (d : ℝ) ≤ H.edgeIsoperimetric →
            ∀ {q : ℕ}, 1 ≤ q →
            15 * ξ * (n : ℝ) / (16 * (ℓ : ℝ)) ≤ (q : ℝ) →
            (q : ℝ) ≤ 4 * ξ * (n : ℝ) / (ℓ : ℝ) →
            ∀ (W : Fin q → Finset V),
            (∀ i, c * (d : ℝ) * (ℓ : ℝ) ≤ ((W i).card : ℝ)) →
              (∃ T : Finset V, T.Nonempty ∧ (H.induce (T : Set V)).Connected ∧
                (∀ i, ¬ Disjoint T (W i)) ∧
                (T.card : ℝ) ≤ C * (n : ℝ) * Real.log (d : ℝ) / ((d : ℝ) * (ℓ : ℝ))) ∧
              (∃ T : Finset V, T.Nonempty ∧ (H.induce (T : Set V)).Connected ∧
                (3 : ℝ) / 4 * (q : ℝ) ≤
                  (((Finset.univ : Finset (Fin q)).filter fun i ↦
                    ¬ Disjoint T (W i)).card : ℝ) ∧
                (T.card : ℝ) ≤ C * (n : ℝ) / ((d : ℝ) * (ℓ : ℝ))) := by
  obtain ⟨_, -, hKN_gen⟩ := kn_connected_hitting
  obtain ⟨K, hK0, -, N₀, hN₀, hKN⟩ := hKN_gen hα0 hα1
  let C : ℝ := max (K / c) (8 * Real.log 4 / (α ^ 3 * c) + 1)
  have hC_kc : K / c ≤ C := le_max_left _ _
  have hC_log : 8 * Real.log 4 / (α ^ 3 * c) + 1 ≤ C := le_max_right _ _
  have hC0 : 0 < C := lt_of_lt_of_le (div_pos hK0 hc0) hC_kc
  refine ⟨C, hC0, fun {ξ} hξ0 hξ1 ↦ ?_⟩
  have hξc0 : 0 < 15 * ξ * c := by positivity
  obtain ⟨m, hm⟩ := exists_nat_ge (32 / (15 * ξ * c))
  let d₃ : ℕ := max (max 3 N₀) m
  have hd₃_3 : 3 ≤ d₃ := le_trans (le_max_left 3 N₀) (le_max_left _ m)
  have hd₃_N₀ : N₀ ≤ d₃ := le_trans (le_max_right 3 N₀) (le_max_left _ m)
  have hd₃_bound : 32 ≤ 15 * ξ * c * (d₃ : ℝ) := by
    have h1 : 32 / (15 * ξ * c) ≤ (d₃ : ℝ) :=
      le_trans hm (Nat.cast_le.mpr (le_max_right _ m))
    have h2 := (div_le_iff₀ hξc0).mp h1
    linarith
  refine ⟨d₃, hd₃_3, ?_⟩
  intro V _ _ H _ n d ℓ hd3 hℓ2 hℓn hnN hNn hΔ hiso q hq_pos hq_low hq_high W hW
  let N : ℕ := Fintype.card V
  have hd_ge_3 : 3 ≤ d := le_trans hd₃_3 hd3
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
  have hd0 : (0 : ℝ) < (d : ℝ) := by positivity
  have hℓ_real : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ2
  have hℓ0 : (0 : ℝ) < (ℓ : ℝ) := by positivity
  have h2dℓ_le_n : 2 * (d : ℝ) * (ℓ : ℝ) ≤ (n : ℝ) := by
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (d : ℝ))).mp hℓn
    linarith
  have hn0 : (0 : ℝ) < (n : ℝ) := by
    have h4d : 4 * (d : ℝ) ≤ 2 * (d : ℝ) * (ℓ : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hℓ_real (by positivity : 0 ≤ 2 * (d : ℝ))
      linarith
    linarith
  have h2_le_n_div_dℓ : 2 ≤ (n : ℝ) / ((d : ℝ) * (ℓ : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hd_le_N : d ≤ N := by
    have h1 : 2 * (d : ℝ) ≤ (d : ℝ) * (ℓ : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hℓ_real hd0.le
      linarith
    have h2 : ((2 * d : ℕ) : ℝ) ≤ (N : ℝ) := by
      push_cast
      linarith
    have h3 : 2 * d ≤ N := Nat.cast_le.mp h2
    omega
  have hN₀_le_N : N₀ ≤ N := le_trans (le_trans hd₃_N₀ hd3) hd_le_N
  have h2_le_N : 2 ≤ N := le_trans hN₀ hN₀_le_N
  have hN0 : (0 : ℝ) < (N : ℝ) := by positivity
  have hNn_real : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hNn
  have hq_real_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
  let s : ℝ := c * (d : ℝ) * (ℓ : ℝ)
  have hs0 : 0 < s := by positivity
  have hqN_real : (q : ℝ) ≤ (N : ℝ) := by
    have h1 : 4 * ξ * (n : ℝ) / (ℓ : ℝ) ≤ (n : ℝ) / 1024 := by
      rw [div_le_div_iff₀ hℓ0 (by norm_num)]
      have h2 : 4 * ξ * 1024 ≤ 2 := by linarith
      have h3 : 4 * ξ * 1024 * (n : ℝ) ≤ 2 * (n : ℝ) :=
        mul_le_mul_of_nonneg_right h2 hn0.le
      have h4 : 2 * (n : ℝ) ≤ (ℓ : ℝ) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right hℓ_real hn0.le
      linarith
    linarith
  have hqN : q ≤ N := Nat.cast_le.mp hqN_real
  have h2N_sq : 2 * (N : ℝ) ≤ s * (q : ℝ) := by
    have h15_d : 32 ≤ 15 * ξ * c * (d : ℝ) := by
      have hd3_real : (d₃ : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd3
      have hmul := mul_le_mul_of_nonneg_left hd3_real hξc0.le
      linarith
    have hq_mul : 15 * ξ * (n : ℝ) ≤ (q : ℝ) * (16 * (ℓ : ℝ)) :=
      (div_le_iff₀ (by positivity)).mp hq_low
    have h2 : c * (d : ℝ) * (15 * ξ * (n : ℝ)) ≤ c * (d : ℝ) * ((q : ℝ) * (16 * (ℓ : ℝ))) :=
      mul_le_mul_of_nonneg_left hq_mul (by positivity)
    have h3 : 32 * (n : ℝ) ≤ 15 * ξ * c * (d : ℝ) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right h15_d hn0.le
    have h4 : c * (d : ℝ) * ((q : ℝ) * (16 * (ℓ : ℝ))) = 16 * (s * (q : ℝ)) := by
      dsimp [s]
      ring
    linarith
  have hΔ_real : (H.maxDegree : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hΔ
  obtain ⟨T₁, hT₁_ne, hT₁_conn, hT₁_hit, hT₁_card⟩ :=
    hKN hN₀_le_N H hd0 hΔ_real hiso hs0 hq_pos hqN h2N_sq W hW
  have hT₁_bound :
      (T₁.card : ℝ) ≤ C * (n : ℝ) * Real.log (d : ℝ) / ((d : ℝ) * (ℓ : ℝ)) := by
    have hqsN_pos : 0 < (q : ℝ) * s / (N : ℝ) := by positivity
    have hqsN_le_d : (q : ℝ) * s / (N : ℝ) ≤ (d : ℝ) := by
      rw [div_le_iff₀ hN0]
      have hqℓ : (q : ℝ) * (ℓ : ℝ) ≤ 4 * ξ * (n : ℝ) := (le_div_iff₀ hℓ0).mp hq_high
      have h1 : (q : ℝ) * s ≤ 4 * ξ * c * (d : ℝ) * (n : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hqℓ (by positivity : 0 ≤ c * (d : ℝ))
        have eq1 : c * (d : ℝ) * ((q : ℝ) * (ℓ : ℝ)) = (q : ℝ) * s := by dsimp [s]; ring
        have eq2 : c * (d : ℝ) * (4 * ξ * (n : ℝ)) = 4 * ξ * c * (d : ℝ) * (n : ℝ) := by ring
        linarith
      have h8ξc : 8 * ξ * c ≤ 1 := by
        have ha : 8 * ξ ≤ 1 / 256 := by linarith
        have hb : (8 * ξ) * c ≤ (1 / 256) * (1 / 32) :=
          mul_le_mul ha hc1 hc0.le (by norm_num)
        linarith
      have hdnN : (d : ℝ) * (n : ℝ) ≤ 2 * (d : ℝ) * (N : ℝ) := by
        have ha : (n : ℝ) ≤ 2 * (N : ℝ) := by linarith
        have hb := mul_le_mul_of_nonneg_left ha hd0.le
        linarith
      have h2 : 8 * ξ * c * ((d : ℝ) * (N : ℝ)) ≤ 1 * ((d : ℝ) * (N : ℝ)) :=
        mul_le_mul_of_nonneg_right h8ξc (by positivity)
      have h3 : 4 * ξ * c * (d : ℝ) * (n : ℝ) ≤ 4 * ξ * c * (2 * (d : ℝ) * (N : ℝ)) := by
        have hmul := mul_le_mul_of_nonneg_left hdnN (by positivity : 0 ≤ 4 * ξ * c)
        linarith
      linarith
    have hlog_le : Real.log ((q : ℝ) * s / (N : ℝ)) ≤ Real.log (d : ℝ) :=
      Real.log_le_log hqsN_pos hqsN_le_d
    have hlog_d_nonneg : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg hd1
    have hKNs_le : K * ((N : ℝ) / s) ≤ C * (n : ℝ) / ((d : ℝ) * (ℓ : ℝ)) := by
      have h1 : K * ((N : ℝ) / s) = (K / c) * ((N : ℝ) / ((d : ℝ) * (ℓ : ℝ))) := by
        dsimp [s]
        ring
      have h2 : (K / c) * ((N : ℝ) / ((d : ℝ) * (ℓ : ℝ))) ≤
          C * ((N : ℝ) / ((d : ℝ) * (ℓ : ℝ))) :=
        mul_le_mul_of_nonneg_right hC_kc (by positivity)
      have h3 : C * ((N : ℝ) / ((d : ℝ) * (ℓ : ℝ))) ≤
          C * ((n : ℝ) / ((d : ℝ) * (ℓ : ℝ))) := by
        gcongr
      have h4 : C * ((n : ℝ) / ((d : ℝ) * (ℓ : ℝ))) = C * (n : ℝ) / ((d : ℝ) * (ℓ : ℝ)) := by
        ring
      linarith
    have h1 : K * ((N : ℝ) / s) * Real.log ((q : ℝ) * s / (N : ℝ)) ≤
        K * ((N : ℝ) / s) * Real.log (d : ℝ) :=
      mul_le_mul_of_nonneg_left hlog_le (by positivity)
    have h2 : K * ((N : ℝ) / s) * Real.log (d : ℝ) ≤
        (C * (n : ℝ) / ((d : ℝ) * (ℓ : ℝ))) * Real.log (d : ℝ) :=
      mul_le_mul_of_nonneg_right hKNs_le hlog_d_nonneg
    have h3 : (C * (n : ℝ) / ((d : ℝ) * (ℓ : ℝ))) * Real.log (d : ℝ) =
        C * (n : ℝ) * Real.log (d : ℝ) / ((d : ℝ) * (ℓ : ℝ)) := by
      ring
    linarith
  have hs1 : 1 ≤ s := by
    have hsqN : s * (q : ℝ) ≤ s * (N : ℝ) := mul_le_mul_of_nonneg_left hqN_real hs0.le
    have h2N_sN : 2 * (N : ℝ) ≤ s * (N : ℝ) := le_trans h2N_sq hsqN
    have h2_le_s : 2 ≤ s := le_of_mul_le_mul_right h2N_sN hN0
    linarith
  let x : ℝ := 8 * (N : ℝ) * Real.log 4 / (α ^ 3 * c * (d : ℝ) * (ℓ : ℝ))
  let t : ℕ := Nat.ceil x
  obtain ⟨T₂, hT₂_ne, hT₂_conn, hT₂_card, hT₂_meet⟩ :=
    partial_connected_hitting H h2_le_N hd1 hΔ_real hα0 hiso W hs1 hW t
  have hT₂_hit : (3 : ℝ) / 4 * (q : ℝ) ≤
      (((Finset.univ : Finset (Fin q)).filter fun i ↦ ¬ Disjoint T₂ (W i)).card : ℝ) := by
    have hexp_le : Real.exp (-(α ^ 3 * s * (t : ℝ)) / (8 * (N : ℝ))) ≤ 1 / 4 := by
      have hxt : x ≤ (t : ℝ) := Nat.le_ceil x
      have hden_pos : 0 < α ^ 3 * s := by positivity
      have h8N_pos : 0 < 8 * (N : ℝ) := by positivity
      have hlog4_le : Real.log 4 ≤ α ^ 3 * s * (t : ℝ) / (8 * (N : ℝ)) := by
        rw [le_div_iff₀ h8N_pos]
        have hx_eq : x * (α ^ 3 * s) = 8 * (N : ℝ) * Real.log 4 := by
          dsimp [x, s]
          field_simp
        have hmul : x * (α ^ 3 * s) ≤ (t : ℝ) * (α ^ 3 * s) :=
          mul_le_mul_of_nonneg_right hxt hden_pos.le
        linarith
      have hneg_le : -(α ^ 3 * s * (t : ℝ)) / (8 * (N : ℝ)) ≤ -Real.log 4 := by
        rw [neg_div]
        linarith
      have hexp4 : Real.exp (-Real.log 4) = 1 / 4 := by
        rw [Real.exp_neg, Real.exp_log (by norm_num)]
        norm_num
      exact (Real.exp_le_exp.mpr hneg_le).trans_eq hexp4
    have h1 : (3 : ℝ) / 4 * (q : ℝ) ≤
        (q : ℝ) * (1 - Real.exp (-(α ^ 3 * s * (t : ℝ)) / (8 * (N : ℝ)))) := by
      have hsub : (3 : ℝ) / 4 ≤ 1 - Real.exp (-(α ^ 3 * s * (t : ℝ)) / (8 * (N : ℝ))) := by
        linarith
      have hmul := mul_le_mul_of_nonneg_left hsub hq_real_pos.le
      linarith
    exact le_trans h1 hT₂_meet
  have hT₂_bound : (T₂.card : ℝ) ≤ C * (n : ℝ) / ((d : ℝ) * (ℓ : ℝ)) := by
    have hlog4_nonneg : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have hx_nonneg : 0 ≤ x := by positivity
    have ht_lt : (t : ℝ) < x + 1 := Nat.ceil_lt_add_one hx_nonneg
    have hT₂_real : (T₂.card : ℝ) ≤ (t : ℝ) + 1 := by exact_mod_cast hT₂_card
    have hx_le : x ≤ (8 * Real.log 4 / (α ^ 3 * c)) * ((n : ℝ) / ((d : ℝ) * (ℓ : ℝ))) := by
      have h1 : x = (8 * Real.log 4 / (α ^ 3 * c)) * ((N : ℝ) / ((d : ℝ) * (ℓ : ℝ))) := by
        dsimp [x]
        ring
      rw [h1]
      have hcoeff : 0 ≤ 8 * Real.log 4 / (α ^ 3 * c) := by positivity
      gcongr
    have h_sum :
        (8 * Real.log 4 / (α ^ 3 * c)) * ((n : ℝ) / ((d : ℝ) * (ℓ : ℝ))) +
            (n : ℝ) / ((d : ℝ) * (ℓ : ℝ)) =
          (8 * Real.log 4 / (α ^ 3 * c) + 1) * ((n : ℝ) / ((d : ℝ) * (ℓ : ℝ))) := by
      ring
    have hC_mul : (8 * Real.log 4 / (α ^ 3 * c) + 1) * ((n : ℝ) / ((d : ℝ) * (ℓ : ℝ))) ≤
        C * (n : ℝ) / ((d : ℝ) * (ℓ : ℝ)) := by
      have h1 : (8 * Real.log 4 / (α ^ 3 * c) + 1) * ((n : ℝ) / ((d : ℝ) * (ℓ : ℝ))) ≤
          C * ((n : ℝ) / ((d : ℝ) * (ℓ : ℝ))) :=
        mul_le_mul_of_nonneg_right hC_log (by positivity)
      have h2 : C * ((n : ℝ) / ((d : ℝ) * (ℓ : ℝ))) = C * (n : ℝ) / ((d : ℝ) * (ℓ : ℝ)) := by
        ring
      linarith
    linarith
  exact ⟨⟨T₁, hT₁_ne, hT₁_conn, hT₁_hit, hT₁_bound⟩,
    ⟨T₂, hT₂_ne, hT₂_conn, hT₂_hit, hT₂_bound⟩⟩

end Papers.arxiv_2609_15414

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dakang Cen, Caixia Ou, Seakweng Vong, Zhibo
   Wang, "Some new numerical schemes for delay sub-diffusion equations via the idea of
   symmetry", arXiv:2609.33406, https://arxiv.org/abs/2609.33406. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_33406.TruncationError

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Papers.arxiv_2609_33406.SingularQuadrature

/-!
# Right-Half and Previous-Block L1 Caputo Truncation Error Bounds

Proves the active-block right-half (`active_right_half_close_sum_le_of_le_two`,
`active_right_half_far_sum_le_of_le_two`) and previous-block right-half
(`prev_block_end_step_le_of_le_two`, `prev_block_right_half_interior_sum_le_of_le_two`)
truncation error bounds on `symGradedNode τ γ N` for $\sigma \le 2$, together with the
step-ratio conversion lemmas `rpow_tau_to_active_block_le` and `rpow_tau_to_prev_block_le`.

## Source correspondence

- `2026_SFRD_Eqs.tex` (Section 3.1, Lemma `lem-r`).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2609_33406

/-! ### 1. Auxiliary Conversion and Right-Half Geometry Helpers -/

section Helpers

/-- Converts the uniform mesh-ratio bound `(ρ / τ) ^ ((2 - β) / γ)` on the active block
`2 * ℓ * N + N ≤ n ≤ 2 * (ℓ + 1) * N` to the active-block local time scale `t_n - (ℓ - 1) * τ`. -/
lemma rpow_tau_to_active_block_le {τ γ β : ℝ} (σ : ℝ) (hτ : 0 < τ) (hγ : 1 ≤ γ)
    (_hβ0 : 0 < β) (_hβ1 : β < 1) :
    ∃ C_conv > 0, ∀ {N ℓ n : ℕ}, 1 ≤ N → 1 ≤ ℓ →
      2 * ℓ * N + N ≤ n → n ≤ 2 * (ℓ + 1) * N →
      (symGradedRho τ γ N / τ) ^ ((2 - β) / γ) ≤
        C_conv * (symGradedNode τ γ N n - ((ℓ : ℝ) - 1) * τ) ^ (σ - β) *
          (symGradedRho τ γ N / (symGradedNode τ γ N n - ((ℓ : ℝ) - 1) * τ)) ^
            min (σ + 1) ((2 - β) / γ) := by
  have hγ0 : 0 < γ := by linarith
  let η := min (σ + 1) ((2 - β) / γ)
  have hη_le : η ≤ (2 - β) / γ := min_le_right _ _
  let C_conv := max ((τ / 2) ^ (β - σ)) (τ ^ (β - σ)) + 1
  refine ⟨C_conv, by positivity, fun {N ℓ n} hN _hℓ hmid hn2 ↦ ?_⟩
  let t := symGradedNode τ γ N; let ρ := symGradedRho τ γ N
  let a := ((ℓ : ℝ) - 1) * τ; let T := t n - a
  have hρ_pos : 0 < ρ := symGradedRho_pos hτ hN
  have hT_ge_ρ : ρ ≤ T := symGradedRho_le_node_sub_block hτ hγ hN (by nlinarith)
  have hT_pos : 0 < T := hρ_pos.trans_le hT_ge_ρ
  have hT_ge_half : τ / 2 ≤ T := by
    have hm := (strictMono_symGradedNode hτ hγ0 hN).monotone hmid
    rw [symGradedNode_midpoint_eq hN hγ0.ne' ℓ] at hm; dsimp [T, a]; linarith
  have hT_le_τ : T ≤ τ := node_sub_block_le_tau hτ hγ hN hn2
  have hrpow1 : (ρ / τ) ^ ((2 - β) / γ) ≤ (ρ / T) ^ ((2 - β) / γ) :=
    Real.rpow_le_rpow (div_pos hρ_pos hτ).le
      (div_le_div_of_nonneg_left hρ_pos.le hT_pos hT_le_τ) (div_nonneg (by linarith) hγ0.le)
  have hrpow2 : (ρ / T) ^ ((2 - β) / γ) ≤ (ρ / T) ^ η :=
    Real.rpow_le_rpow_of_exponent_ge (div_pos hρ_pos hT_pos)
      ((div_le_one hT_pos).mpr hT_ge_ρ) hη_le
  have hT_pow_bd : T ^ (β - σ) ≤ max ((τ / 2) ^ (β - σ)) (τ ^ (β - σ)) := by
    rcases le_or_gt (β - σ) 0 with hle | hgt
    · exact (Real.rpow_le_rpow_of_nonpos (half_pos hτ) hT_ge_half hle).trans (le_max_left _ _)
    · exact (Real.rpow_le_rpow hT_pos.le hT_le_τ hgt.le).trans (le_max_right _ _)
  have h1_le_T : 1 ≤ C_conv * T ^ (σ - β) := by
    have hC1 : max ((τ / 2) ^ (β - σ)) (τ ^ (β - σ)) ≤ C_conv := by dsimp [C_conv]; linarith
    calc (1 : ℝ) = T ^ (β - σ) * T ^ (σ - β) := by
          rw [← Real.rpow_add hT_pos, show (β - σ) + (σ - β) = 0 by ring, Real.rpow_zero]
      _ ≤ C_conv * T ^ (σ - β) := by gcongr; exact hT_pow_bd.trans hC1
  refine (hrpow1.trans hrpow2).trans ?_
  calc (ρ / T) ^ η = 1 * (ρ / T) ^ η := by ring
    _ ≤ C_conv * T ^ (σ - β) * (ρ / T) ^ η := by gcongr

/-- Converts the uniform mesh-ratio bound `(ρ / τ) ^ ((2 - β) / γ)` to a strictly earlier
block `p < ℓ` with polynomial `max 1 K_blk` growth factor. -/
lemma rpow_tau_to_prev_block_le {τ γ β σ : ℝ} (hτ : 0 < τ) (hγ : 1 ≤ γ)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hσ0 : 0 < σ) :
    ∃ C_conv > 0, ∀ {K_blk N p ℓ n : ℕ}, 1 ≤ N → 1 ≤ p → p < ℓ → ℓ ≤ K_blk →
      2 * ℓ * N + 1 ≤ n → n ≤ 2 * (ℓ + 1) * N →
      (symGradedRho τ γ N / τ) ^ ((2 - β) / γ) ≤
        C_conv * (max 1 (K_blk : ℝ)) ^
            (max 0 (min (σ + 1) ((2 - β) / γ) + β - σ) + min (σ + 1) ((2 - β) / γ)) *
          (symGradedNode τ γ N n - ((p : ℝ) - 1) * τ) ^ (σ - β) *
          (symGradedRho τ γ N / (symGradedNode τ γ N n - ((p : ℝ) - 1) * τ)) ^
            min (σ + 1) ((2 - β) / γ) := by
  have hγ0 : 0 < γ := by linarith
  let η := min (σ + 1) ((2 - β) / γ)
  have hη_nn : 0 ≤ η := le_min (by linarith) (div_nonneg (by linarith) hγ0.le)
  have hη_le : η ≤ (2 - β) / γ := min_le_right _ _
  let C_conv := τ ^ (β - σ) * (max 1 τ) ^ max 0 (η + β - σ) + 1
  refine ⟨C_conv, by positivity, fun {K_blk N p ℓ n} hN hp hpℓ hℓK _hn1 hn2 ↦ ?_⟩
  let t := symGradedNode τ γ N; let ρ := symGradedRho τ γ N
  let a := ((p : ℝ) - 1) * τ; let T := t n - a
  have hρ_pos : 0 < ρ := symGradedRho_pos hτ hN
  have hρ_le_τ : ρ ≤ τ := by linarith [symGradedRho_le_half_tau hτ hγ hN]
  have hT_ge_ρ : ρ ≤ T := symGradedRho_le_node_sub_block hτ hγ hN (by nlinarith)
  have hT_pos : 0 < T := hρ_pos.trans_le hT_ge_ρ
  have hp1 : 2 * (p + 1) * N ≤ n := by have : p + 1 ≤ ℓ := hpℓ; nlinarith
  have hT_ge_τ : τ ≤ T := by
    have hm := (strictMono_symGradedNode hτ hγ0 hN).monotone hp1
    rw [symGradedNode_two_mul_mul τ hN hγ0.ne' (p + 1)] at hm
    dsimp [T, a]; push_cast at hm; linarith
  have hT_le_Kτ : T ≤ max 1 (K_blk : ℝ) * τ := by
    have hm := (strictMono_symGradedNode hτ hγ0 hN).monotone hn2
    rw [symGradedNode_two_mul_mul τ hN hγ0.ne' (ℓ + 1)] at hm
    have hℓ1 : ((ℓ + 1 : ℕ) : ℝ) - 1 ≤ max 1 (K_blk : ℝ) := by
      push_cast
      linarith [show (ℓ : ℝ) ≤ (K_blk : ℝ) by exact_mod_cast hℓK,
        le_max_right (1 : ℝ) (K_blk : ℝ)]
    have hp_nn : (0 : ℝ) ≤ ((p : ℝ) - 1) * τ :=
      mul_nonneg (by linarith [show (1 : ℝ) ≤ p by exact_mod_cast hp]) hτ.le
    dsimp [T, a]; nlinarith
  have hρτ_le : (ρ / τ) ^ ((2 - β) / γ) ≤ (ρ / τ) ^ η :=
    Real.rpow_le_rpow_of_exponent_ge (div_pos hρ_pos hτ) ((div_le_one hτ).mpr hρ_le_τ) hη_le
  have hρτ_eq : (ρ / τ) ^ η = τ ^ (β - σ) * (ρ ^ η * τ ^ (σ - β - η)) := by
    have hτ_eq : τ ^ (-η) = τ ^ (β - σ) * τ ^ (σ - β - η) := by
      rw [← Real.rpow_add hτ]; congr 1; ring
    rw [Real.div_rpow hρ_pos.le hτ.le, div_eq_mul_inv, ← Real.rpow_neg hτ.le, hτ_eq]; ring
  have hT_eq : ρ ^ η * T ^ (σ - β - η) = T ^ (σ - β) * (ρ / T) ^ η := by
    rw [Real.div_rpow hρ_pos.le hT_pos.le, div_eq_mul_inv, ← Real.rpow_neg hT_pos.le,
      mul_left_comm, ← Real.rpow_add hT_pos]
    exact congrArg (ρ ^ η * ·) (congrArg (T ^ ·) (by ring))
  have hτT := tau_to_T_rpow_le (β := β) (σ := σ) hτ hT_ge_τ hT_le_Kτ hη_nn
  have hC_le : τ ^ (β - σ) * (max 1 τ) ^ max 0 (η + β - σ) ≤ C_conv := by dsimp [C_conv]; linarith
  calc (ρ / τ) ^ ((2 - β) / γ)
      ≤ (ρ / τ) ^ η := hρτ_le
    _ = τ ^ (β - σ) * (ρ ^ η * τ ^ (σ - β - η)) := hρτ_eq
    _ ≤ τ ^ (β - σ) * (ρ ^ η * ((max 1 τ) ^ max 0 (η + β - σ) *
          (max 1 (K_blk : ℝ)) ^ (max 0 (η + β - σ) + η) * T ^ (σ - β - η))) := by gcongr
    _ = (τ ^ (β - σ) * (max 1 τ) ^ max 0 (η + β - σ)) *
          (max 1 (K_blk : ℝ)) ^ (max 0 (η + β - σ) + η) * (T ^ (σ - β) * (ρ / T) ^ η) := by
        rw [← hT_eq]; ring
    _ ≤ C_conv * (max 1 (K_blk : ℝ)) ^ (max 0 (η + β - σ) + η) * T ^ (σ - β) *
          (ρ / T) ^ η := by
        rw [mul_assoc (C_conv * _)]; gcongr

private lemma symGradedRho_le_right_step {τ γ : ℝ} {N l m : ℕ}
    (hτ : 0 < τ) (hγ : 1 ≤ γ) (hN : 1 ≤ N)
    (hm1 : 2 * l * N + N + 1 ≤ m) (hm2 : m ≤ 2 * (l + 1) * N) :
    symGradedRho τ γ N ≤ symGradedNode τ γ N m - symGradedNode τ γ N (m - 1) := by
  have hγ0 : 0 < γ := by linarith
  have hρ_pos : 0 < symGradedRho τ γ N := symGradedRho_pos hτ hN
  rcases eq_or_lt_of_le hm2 with rfl | hm_lt
  · rw [symGradedNode_block_end_step hN hγ0.ne' l]
  · obtain ⟨_, hge, _⟩ := right_half_geom hτ hγ hN hm1 hm_lt
    let k := 2 * (l + 1) * N - m
    have hk1 : 1 ≤ k := by omega
    have h2l : (2 * l + 1) * N = 2 * l * N + N ∧ (2 + 2 * l) * N = 2 * l * N + 2 * N ∧
        2 * (l + 1) * N = 2 * l * N + 2 * N := by refine ⟨?_, ?_, ?_⟩ <;> ring
    have hdiff : (l : ℝ) * τ - symGradedNode τ γ N m = symGradedRho τ γ N * (k : ℝ) ^ γ := by
      have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
      rw [symGradedNode_eq_right_half τ γ hN (m := l) (p := 2 * l) rfl (by omega) (by omega),
        show (2 + 2 * l) * N - m = k by omega, symGradedRho_def,
        Real.div_rpow (Nat.cast_nonneg _) hN_pos.le, Real.rpow_neg hN_pos.le]
      push_cast; ring
    have hρ_le_diff : symGradedRho τ γ N ≤ (l : ℝ) * τ - symGradedNode τ γ N m := by
      have h1k : (1 : ℝ) ≤ (k : ℝ) ^ γ := Real.one_le_rpow (by exact_mod_cast hk1) hγ0.le
      rw [hdiff]; nlinarith
    have hrpow_ge : symGradedRho τ γ N ^ (1 - 1 / γ) ≤
        ((l : ℝ) * τ - symGradedNode τ γ N m) ^ (1 - 1 / γ) :=
      Real.rpow_le_rpow hρ_pos.le hρ_le_diff (sub_nonneg.mpr ((div_le_one hγ0).mpr hγ))
    have hmul : symGradedRho τ γ N ^ (1 / γ) * symGradedRho τ γ N ^ (1 - 1 / γ) =
        symGradedRho τ γ N := by
      rw [← Real.rpow_add hρ_pos, show 1 / γ + (1 - 1 / γ) = 1 by ring, Real.rpow_one]
    calc symGradedRho τ γ N ≤ γ * symGradedRho τ γ N := le_mul_of_one_le_left hρ_pos.le hγ
      _ = γ * symGradedRho τ γ N ^ (1 / γ) * symGradedRho τ γ N ^ (1 - 1 / γ) := by
          rw [mul_assoc, hmul]
      _ ≤ γ * symGradedRho τ γ N ^ (1 / γ) *
            ((l : ℝ) * τ - symGradedNode τ γ N m) ^ (1 - 1 / γ) := by gcongr
      _ ≤ symGradedNode τ γ N m - symGradedNode τ γ N (m - 1) := hge

private lemma right_half_diff_eq (τ γ : ℝ) {N l k : ℕ} (hN : 1 ≤ N)
    (hlo : 2 * l * N + N ≤ k) (hhi : k ≤ 2 * (l + 1) * N) :
    (l : ℝ) * τ - symGradedNode τ γ N k =
      symGradedRho τ γ N * ((2 * (l + 1) * N - k : ℕ) : ℝ) ^ γ := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have h2l : (2 * l + 1) * N = 2 * l * N + N ∧ (2 * l + 2) * N = 2 * l * N + 2 * N ∧
      (2 + 2 * l) * N = 2 * l * N + 2 * N ∧ 2 * (l + 1) * N = 2 * l * N + 2 * N := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  rw [symGradedNode_eq_right_half τ γ hN (m := l) (p := 2 * l) rfl (by omega) (by omega),
    show (2 + 2 * l) * N - k = 2 * (l + 1) * N - k by omega, symGradedRho_def,
    Real.div_rpow (Nat.cast_nonneg _) hN_pos.le, Real.rpow_neg hN_pos.le]
  push_cast; ring

private lemma right_half_step_bounds {τ γ : ℝ} {N l j : ℕ} (hτ : 0 < τ) (hγ : 1 ≤ γ)
    (hN : 1 ≤ N) (hj1 : 2 * l * N + N + 1 ≤ j) (hj2 : j ≤ 2 * (l + 1) * N) :
    ((l : ℝ) - 1) * τ + τ / 2 ≤ symGradedNode τ γ N (j - 1) ∧
      symGradedNode τ γ N (j - 1) < symGradedNode τ γ N j ∧
      symGradedNode τ γ N j ≤ ((l : ℝ) - 1) * τ + τ := by
  have hγ0 : 0 < γ := by linarith
  refine ⟨?_, strictMono_symGradedNode hτ hγ0 hN (by omega), ?_⟩
  · rw [← symGradedNode_midpoint_eq (τ := τ) hN hγ0.ne' l]
    exact (strictMono_symGradedNode hτ hγ0 hN).monotone (by omega)
  · have h := node_sub_block_le_tau hτ hγ hN (l := l) (j := j) (by omega); linarith

private lemma right_half_deriv_bounds_of_le_two {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {τ C σ : ℝ} (hτ : 0 < τ) (hC : 0 ≤ C) (hσ2 : σ ≤ 2) :
    ∃ C_M > 0, ∀ {a c d : ℝ} {w : ℝ → E}, a + τ / 2 ≤ c → c < d → d ≤ a + τ →
      BlockReg C σ a (a + τ) w →
      let M := C * C_M * (τ / 2) ^ (σ - 2)
      (∀ r ∈ Ioo c d, ‖iteratedDeriv 2 w r‖ ≤ M) ∧
        (∀ r ∈ Ioo ((a + c) / 2) (a + τ),
          ‖deriv w r‖ ≤ M * (1 + (r - (a + c) / 2) ^ ((1 : ℝ) - 1))) := by
  obtain ⟨C_M, hCM, hbd⟩ := interior_deriv_bounds_of_le_two (E := E) hτ hC hσ2
  refine ⟨C_M, hCM, fun {a c d w} hac hcd hdτ hw ↦ ?_⟩
  have hca_ge : τ / 2 ≤ c - a := by linarith
  have hM_le : C * C_M * (c - a) ^ (σ - 2) ≤ C * C_M * (τ / 2) ^ (σ - 2) := by
    have hp := Real.rpow_le_rpow_of_nonpos (half_pos hτ) hca_ge (by linarith : σ - 2 ≤ 0)
    gcongr
  obtain ⟨h2, h1⟩ := hbd (by linarith : a < c) hcd hdτ hw
  refine ⟨fun r hr ↦ (h2 r hr).trans hM_le, fun r hr ↦ (h1 r hr).trans ?_⟩
  exact mul_le_mul_of_nonneg_right hM_le
    (add_nonneg zero_le_one (Real.rpow_nonneg (sub_nonneg.mpr hr.1.le) _))

private lemma intervalIntegrable_sub_rpow_of_lt {c d T r : ℝ} (hcd : c ≤ d) (hdT : d < T) :
    IntervalIntegrable (fun s : ℝ ↦ (T - s) ^ r) volume c d := by
  have hne : ∀ s ∈ Icc c d, T - s ≠ 0 := fun s hs ↦ by linarith [hs.2, hdT]
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le hcd]
  exact (continuousOn_const.sub continuousOn_id).rpow_const fun s hs ↦ Or.inl (hne s hs)

private lemma intervalIntegrable_rpow_of_pos {a b r : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun u : ℝ ↦ u ^ r) volume a b := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le hab]
  exact continuousOn_id.rpow_const fun u hu ↦ Or.inl (ha.trans_le hu.1).ne'

private lemma sq_mul_rpow_step_const {k γ ρ X : ℝ} (hρ : 0 ≤ ρ) (hX : 0 ≤ X) :
    (k * ρ ^ (1 / γ) * X ^ (1 - 1 / γ)) ^ 2 = k ^ 2 * ρ ^ (2 / γ) * X ^ (2 - 2 / γ) := by
  rw [mul_pow, mul_pow, ← Real.rpow_natCast (ρ ^ _), ← Real.rpow_natCast (X ^ _),
    ← Real.rpow_mul hρ, ← Real.rpow_mul hX]; push_cast
  exact congrArg₂ (· * ·) (congrArg (k ^ 2 * ·) (congrArg (ρ ^ ·) (by ring)))
    (congrArg (X ^ ·) (by ring))

private lemma right_half_far_integrand_le {γ β ρ M_r k X Y : ℝ}
    (hρ : 0 < ρ) (hX : 0 < X) (hM : 0 ≤ M_r) (hstep0 : 0 ≤ Y)
    (hstep : Y ≤ k * ρ ^ (1 / γ) * X ^ (1 - 1 / γ)) :
    Y ^ 2 * M_r * X ^ (-β - 1) ≤ k ^ 2 * M_r * ρ ^ (2 / γ) * X ^ (1 - β - 2 / γ) := by
  have hstep_sq := (pow_le_pow_left₀ hstep0 hstep 2).trans_eq
    (sq_mul_rpow_step_const hρ.le hX.le)
  have hpow : X ^ (2 - 2 / γ) * X ^ (-β - 1) = X ^ (1 - β - 2 / γ) := by
    rw [← Real.rpow_add hX]; congr 1; ring
  have hX_nn : 0 ≤ X ^ (-β - 1) := Real.rpow_nonneg hX.le _
  calc Y ^ 2 * M_r * X ^ (-β - 1)
      ≤ (k ^ 2 * ρ ^ (2 / γ) * X ^ (2 - 2 / γ)) * M_r * X ^ (-β - 1) := by gcongr
    _ = k ^ 2 * M_r * ρ ^ (2 / γ) * (X ^ (2 - 2 / γ) * X ^ (-β - 1)) := by ring
    _ = _ := by rw [hpow]

private lemma rpow_le_tau_mul_ratio {τ ρ r R : ℝ}
    (hτ : 0 < τ) (hρ : 0 < ρ) (hρτ : ρ ≤ τ) (hRr : R ≤ r) :
    ρ ^ r ≤ τ ^ r * (ρ / τ) ^ R := by
  have hpow_eq : ρ ^ r = τ ^ r * (ρ / τ) ^ r := by
    rw [Real.div_rpow hρ.le hτ.le]; field_simp [(Real.rpow_pos_of_pos hτ _).ne']
  have hrpow := Real.rpow_le_rpow_of_exponent_ge (div_pos hρ hτ) ((div_le_one hτ).mpr hρτ) hRr
  rw [hpow_eq]; gcongr

private lemma prev_block_scale_finish {K₀ C_conv K τ T ρ σ β γ : ℝ} {K_blk : ℕ}
    (hK0 : 0 ≤ K₀) (hKle : K₀ * C_conv ≤ K) (hT : 0 < T) (hρ : 0 < ρ)
    (hconv : (ρ / τ) ^ ((2 - β) / γ) ≤ C_conv * (max 1 (K_blk : ℝ)) ^
        (max 0 (min (σ + 1) ((2 - β) / γ) + β - σ) + min (σ + 1) ((2 - β) / γ)) *
        T ^ (σ - β) * (ρ / T) ^ min (σ + 1) ((2 - β) / γ)) :
    K₀ * (ρ / τ) ^ ((2 - β) / γ) ≤ K * (max 1 (K_blk : ℝ)) ^
        (max 0 (min (σ + 1) ((2 - β) / γ) + β - σ) + min (σ + 1) ((2 - β) / γ)) *
        T ^ (σ - β) * (ρ / T) ^ min (σ + 1) ((2 - β) / γ) := by
  have hnn : 0 ≤ (max 1 (K_blk : ℝ)) ^ (max 0 (min (σ + 1) ((2 - β) / γ) + β - σ) +
      min (σ + 1) ((2 - β) / γ)) * T ^ (σ - β) * (ρ / T) ^ min (σ + 1) ((2 - β) / γ) := by
    positivity
  calc K₀ * (ρ / τ) ^ ((2 - β) / γ)
      ≤ (K₀ * C_conv) * ((max 1 (K_blk : ℝ)) ^ (max 0 (min (σ + 1) ((2 - β) / γ) + β - σ) +
          min (σ + 1) ((2 - β) / γ)) * T ^ (σ - β) * (ρ / T) ^ min (σ + 1) ((2 - β) / γ)) :=
        (mul_le_mul_of_nonneg_left hconv hK0).trans_eq (by ring)
    _ ≤ K * (max 1 (K_blk : ℝ)) ^ (max 0 (min (σ + 1) ((2 - β) / γ) + β - σ) +
          min (σ + 1) ((2 - β) / γ)) * T ^ (σ - β) * (ρ / T) ^ min (σ + 1) ((2 - β) / γ) :=
        (mul_le_mul_of_nonneg_right hKle hnn).trans_eq (by ring)

private lemma right_half_stepErrInt_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {τ β C σ C_M : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hC : 0 ≤ C) (hCM : 0 < C_M)
    {t : ℕ → ℝ} {a : ℝ} {n j : ℕ} {w : ℝ → E}
    (hac : a + τ / 2 ≤ t (j - 1)) (hcd : t (j - 1) < t j) (hdb : t j ≤ a + τ) (hjn : t j < t n)
    (hw : BlockReg C σ a (a + τ) w)
    (hderiv : ∀ {a c d : ℝ} {w : ℝ → E}, a + τ / 2 ≤ c → c < d → d ≤ a + τ →
      BlockReg C σ a (a + τ) w → let M := C * C_M * (τ / 2) ^ (σ - 2)
      (∀ r ∈ Ioo c d, ‖iteratedDeriv 2 w r‖ ≤ M) ∧ ∀ r ∈ Ioo ((a + c) / 2) (a + τ),
        ‖deriv w r‖ ≤ M * (1 + (r - (a + c) / 2) ^ ((1 : ℝ) - 1)))
    (hτ : 0 < τ) :
    stepErrInt t β n j w ≤ β * ((t j - t (j - 1)) ^ 2 * (C * C_M * (τ / 2) ^ (σ - 2))) *
        ∫ s in t (j - 1)..t j, (t n - s) ^ (-β - 1) := by
  obtain ⟨hd2, hd1⟩ := hderiv hac hcd hdb hw
  exact norm_integral_interior_lt_end_const (a := (a + t (j - 1)) / 2) (b := a + τ)
    (hac := by linarith) hcd hdb hjn hβ0 hβ1 (by positivity)
    (hw.1.mono (Icc_subset_Icc (by linarith) hdb))
    (hw.2.1.mono (Ioo_subset_Ioo_left (by linarith))) hd2 hd1

private lemma right_half_stepErrInt_mono {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {τ β C σ C_M : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hC : 0 ≤ C) (hCM : 0 < C_M)
    {t : ℕ → ℝ} {a : ℝ} {n j : ℕ} {w : ℝ → E} {F : ℝ → ℝ}
    (hac : a + τ / 2 ≤ t (j - 1)) (hcd : t (j - 1) < t j) (hdb : t j ≤ a + τ) (hjn : t j < t n)
    (hw : BlockReg C σ a (a + τ) w)
    (hderiv : ∀ {a c d : ℝ} {w : ℝ → E}, a + τ / 2 ≤ c → c < d → d ≤ a + τ →
      BlockReg C σ a (a + τ) w → let M := C * C_M * (τ / 2) ^ (σ - 2)
      (∀ r ∈ Ioo c d, ‖iteratedDeriv 2 w r‖ ≤ M) ∧ ∀ r ∈ Ioo ((a + c) / 2) (a + τ),
        ‖deriv w r‖ ≤ M * (1 + (r - (a + c) / 2) ^ ((1 : ℝ) - 1)))
    (hτ : 0 < τ) (hF_int : IntervalIntegrable F volume (t (j - 1)) (t j))
    (hF_dom : ∀ s ∈ Ioo (t (j - 1)) (t j),
      (t j - t (j - 1)) ^ 2 * (C * C_M * (τ / 2) ^ (σ - 2)) * (t n - s) ^ (-β - 1) ≤ F s) :
    stepErrInt t β n j w ≤ β * ∫ s in t (j - 1)..t j, F s := by
  obtain ⟨hd2, hd1⟩ := hderiv hac hcd hdb hw
  exact norm_integral_interior_lt_end_mono (a := (a + t (j - 1)) / 2) (b := a + τ)
    (hac := by linarith) hcd hdb hjn hβ0 hβ1 (by positivity)
    (hw.1.mono (Icc_subset_Icc (by linarith) hdb))
    (hw.2.1.mono (Ioo_subset_Ioo_left (by linarith))) hd2 hd1 hF_int hF_dom

end Helpers

/-! ### 2. Right-Half and Previous-Block Truncation Error Bounds -/

section RightHalfAndBlock

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Active-block right-half close-step truncation error sum bound for `σ ≤ 2`. -/
lemma active_right_half_close_sum_le_of_le_two {τ γ β C σ : ℝ} (hτ : 0 < τ) (hγ : 1 ≤ γ)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hC : 0 ≤ C) (_hσ0 : 0 < σ) (hσ2 : σ ≤ 2) :
    ∃ K > 0, ∀ {N ℓ n : ℕ} {w : ℝ → E}, 1 ≤ N → 1 ≤ ℓ →
      2 * ℓ * N + 1 ≤ n → n ≤ 2 * (ℓ + 1) * N →
      BlockReg C σ (((ℓ : ℝ) - 1) * τ) ((ℓ : ℝ) * τ) w →
      ∑ j ∈ (Finset.Icc (2 * ℓ * N + N + 1) (n - 1)).filter
          (fun j ↦ 2 * (ℓ + 1) * N - j < 2 * (2 * (ℓ + 1) * N - n + 1)),
        stepErrInt (symGradedNode τ γ N) β n j w ≤
        K * (symGradedNode τ γ N n - ((ℓ : ℝ) - 1) * τ) ^ (σ - β) *
          (symGradedRho τ γ N / (symGradedNode τ γ N n - ((ℓ : ℝ) - 1) * τ)) ^
            min (σ + 1) ((2 - β) / γ) := by
  have hγ0 : 0 < γ := by linarith
  obtain ⟨C_M, hCM, hderiv_int⟩ := right_half_deriv_bounds_of_le_two (E := E) hτ hC hσ2
  obtain ⟨C_conv, hCconv, hconv⟩ := rpow_tau_to_active_block_le σ hτ hγ hβ0 hβ1
  let M_r := C * C_M * (τ / 2) ^ (σ - 2)
  have hMr_nn : 0 ≤ M_r := by dsimp [M_r]; positivity
  let K₀ := M_r * 4 ^ (2 * γ) * (γ * τ) ^ (2 - β)
  have hK0_nn : 0 ≤ K₀ := by dsimp [K₀]; positivity
  let K := K₀ * C_conv + 1
  refine ⟨K, by dsimp [K]; linarith [mul_nonneg hK0_nn hCconv.le],
    fun {N ℓ n w} hN hℓ hn1 hn2 hw ↦ ?_⟩
  let t := symGradedNode τ γ N; let ρ := symGradedRho τ γ N
  let a := ((ℓ : ℝ) - 1) * τ; let b := (ℓ : ℝ) * τ
  have h_ab : a + τ = b := by dsimp [a, b]; ring
  have hw' : BlockReg C σ a (a + τ) w := by rwa [h_ab]
  have hρ_pos : 0 < ρ := symGradedRho_pos hτ hN
  have hT_ge : ρ ≤ t n - a := symGradedRho_le_node_sub_block hτ hγ hN hn1
  have hT_pos : 0 < t n - a := hρ_pos.trans_le hT_ge
  let S := (Finset.Icc (2 * ℓ * N + N + 1) (n - 1)).filter
    (fun j ↦ 2 * (ℓ + 1) * N - j < 2 * (2 * (ℓ + 1) * N - n + 1))
  change ∑ j ∈ S, stepErrInt t β n j w ≤ _
  rcases S.eq_empty_or_nonempty with hS | ⟨j₀, hj₀⟩
  · rw [hS, Finset.sum_empty]; positivity
  · have hj₀m := Finset.mem_Icc.mp (Finset.mem_filter.mp hj₀).1
    have hn_mid1 : 2 * ℓ * N + N + 2 ≤ n := by omega
    have hmid_eq : t (2 * ℓ * N + N) = a + τ / 2 := symGradedNode_midpoint_eq hN hγ0.ne' ℓ
    have htn1_lt : t (n - 1) < t n := strictMono_symGradedNode hτ hγ0 hN (by omega)
    have hmid_le_tn1 : a + τ / 2 ≤ t (n - 1) := by
      rw [← hmid_eq]; exact (strictMono_symGradedNode hτ hγ0 hN).monotone (by omega)
    let m_n := 2 * (ℓ + 1) * N - n
    have hstep_ratio : ∀ j ∈ S, t j - t (j - 1) ≤ 4 ^ γ * (t n - t (n - 1)) := fun j hj ↦ by
      obtain ⟨hjI, hj_close⟩ := Finset.mem_filter.mp hj
      have hjm := Finset.mem_Icc.mp hjI
      let m_j := 2 * (ℓ + 1) * N - j
      have hm_j1 : 1 ≤ m_j := by omega
      have hdiff_j : b - t j = ρ * (m_j : ℝ) ^ γ :=
        right_half_diff_eq τ γ hN (by omega) (by omega)
      have hdiff_j1 : b - t (j - 1) = ρ * ((m_j + 1 : ℕ) : ℝ) ^ γ := by
        simpa [show 2 * (ℓ + 1) * N - (j - 1) = m_j + 1 by omega] using
          right_half_diff_eq τ γ (l := ℓ) (k := j - 1) hN (by omega) (by omega)
      have hstep_j : t j - t (j - 1) = ρ * (((m_j + 1 : ℕ) : ℝ) ^ γ - (m_j : ℝ) ^ γ) := by
        linarith
      rcases eq_or_ne m_n 0 with hm_n0 | hm_n_ne
      · have hmn_eq : n = 2 * (ℓ + 1) * N := by dsimp [m_n] at hm_n0; omega
        have hm_j_eq1 : m_j = 1 := by dsimp [m_j, m_n] at *; omega
        have hstep_n : t n - t (n - 1) = ρ := hmn_eq ▸ symGradedNode_block_end_step hN hγ0.ne' ℓ
        rw [hstep_j, hstep_n, hm_j_eq1]
        simp only [Nat.reduceAdd, Nat.cast_ofNat, Nat.cast_one, Real.one_rpow]
        have h2le4 : (2 : ℝ) ^ γ - 1 ≤ 4 ^ γ := by
          have := Real.rpow_le_rpow zero_le_two (by norm_num : (2 : ℝ) ≤ 4) hγ0.le; linarith
        exact (mul_le_mul_of_nonneg_left h2le4 hρ_pos.le).trans_eq (mul_comm _ _)
      · have hm_n1 : 1 ≤ m_n := Nat.pos_of_ne_zero hm_n_ne
        have hdiff_n : b - t n = ρ * (m_n : ℝ) ^ γ := right_half_diff_eq τ γ hN (by omega) hn2
        have hdiff_n1 : b - t (n - 1) = ρ * ((m_n + 1 : ℕ) : ℝ) ^ γ := by
          simpa [show 2 * (ℓ + 1) * N - (n - 1) = m_n + 1 by omega] using
            right_half_diff_eq τ γ (l := ℓ) (k := n - 1) hN (by omega) (by omega)
        have hstep_n_ge : ρ * (γ * (m_n : ℝ) ^ (γ - 1)) ≤ t n - t (n - 1) := by
          rw [show t n - t (n - 1) = ρ * (((m_n + 1 : ℕ) : ℝ) ^ γ - (m_n : ℝ) ^ γ) by linarith]
          exact mul_le_mul_of_nonneg_left ((rpow_succ_sub_bounds hγ m_n).2 hm_n1) hρ_pos.le
        have hm_j1_le : ((m_j + 1 : ℕ) : ℝ) ≤ 4 * (m_n : ℝ) := by
          exact_mod_cast show m_j + 1 ≤ 4 * m_n by dsimp [m_j, m_n] at *; omega
        have hpow_le : ((m_j + 1 : ℕ) : ℝ) ^ (γ - 1) ≤ 4 ^ γ * (m_n : ℝ) ^ (γ - 1) := by
          have hm_n_pos : (0 : ℝ) < m_n := by exact_mod_cast hm_n1
          calc ((m_j + 1 : ℕ) : ℝ) ^ (γ - 1)
              ≤ (4 * (m_n : ℝ)) ^ (γ - 1) :=
                Real.rpow_le_rpow (Nat.cast_nonneg _) hm_j1_le (by linarith)
            _ = 4 ^ (γ - 1) * (m_n : ℝ) ^ (γ - 1) := Real.mul_rpow (by norm_num) hm_n_pos.le
            _ ≤ 4 ^ γ * (m_n : ℝ) ^ (γ - 1) :=
                mul_le_mul_of_nonneg_right
                  (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
                  (Real.rpow_nonneg hm_n_pos.le _)
        calc t j - t (j - 1)
            ≤ ρ * (γ * ((m_j + 1 : ℕ) : ℝ) ^ (γ - 1)) := by
              rw [hstep_j]
              exact mul_le_mul_of_nonneg_left (rpow_succ_sub_bounds hγ m_j).1 hρ_pos.le
          _ ≤ ρ * (γ * (4 ^ γ * (m_n : ℝ) ^ (γ - 1))) := by gcongr
          _ = 4 ^ γ * (ρ * (γ * (m_n : ℝ) ^ (γ - 1))) := by ring
          _ ≤ 4 ^ γ * (t n - t (n - 1)) := by gcongr
    have hstep_j_bd : ∀ j ∈ S, stepErrInt t β n j w ≤
        β * (4 ^ (2 * γ) * (t n - t (n - 1)) ^ 2 * M_r) *
          ∫ s in t (j - 1)..t j, (t n - s) ^ (-β - 1) := fun j hj ↦ by
      have hjm := Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1
      obtain ⟨hac, hcd, hdb⟩ := right_half_step_bounds hτ hγ hN hjm.1 (by omega)
      have hjn : t j < t n := strictMono_symGradedNode hτ hγ0 hN (by omega)
      have hint := right_half_stepErrInt_const hβ0 hβ1 hC hCM hac hcd hdb hjn hw' hderiv_int hτ
      have hsq : (t j - t (j - 1)) ^ 2 ≤ 4 ^ (2 * γ) * (t n - t (n - 1)) ^ 2 := by
        have h4eq : (4 ^ γ) ^ 2 = (4 : ℝ) ^ (2 * γ) := by
          rw [← Real.rpow_natCast (4 ^ γ), ← Real.rpow_mul (by norm_num)]; push_cast; ring_nf
        calc (t j - t (j - 1)) ^ 2 ≤ (4 ^ γ * (t n - t (n - 1))) ^ 2 :=
              pow_le_pow_left₀ (sub_nonneg.mpr hcd.le) (hstep_ratio j hj) 2
          _ = 4 ^ (2 * γ) * (t n - t (n - 1)) ^ 2 := by rw [mul_pow, h4eq]
      have hint_nn : 0 ≤ ∫ s in t (j - 1)..t j, (t n - s) ^ (-β - 1) := by
        rw [intervalIntegral.integral_of_le hcd.le]
        exact setIntegral_nonneg measurableSet_Ioc fun s hs ↦
          Real.rpow_nonneg (by linarith [hs.2, hjn]) _
      refine hint.trans ?_
      have hbm : 0 ≤ β * M_r := mul_nonneg hβ0.le hMr_nn
      nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hbm) hint_nn]
    have hF_int :
        IntervalIntegrable (fun s ↦ (t n - s) ^ (-β - 1)) volume (a + τ / 2) (t (n - 1)) :=
      intervalIntegrable_sub_rpow_of_lt hmid_le_tn1 htn1_lt
    have hsum_int := sum_step_integral_le_of_subset (t := t)
      (F := fun s ↦ (t n - s) ^ (-β - 1)) (S := S)
      (a := 2 * ℓ * N + N + 1) (m := n - 1) (c₀ := a + τ / 2) (d₀ := t (n - 1))
      (by omega) (fun j hj ↦ (Finset.mem_filter.mp hj).1) (strictMono_symGradedNode hτ hγ0 hN)
      hmid_le_tn1 (by simp [hmid_eq]) le_rfl hF_int
      (fun s hs ↦ Real.rpow_nonneg (by linarith [hs.2, htn1_lt]) _)
    have hint_eq := integral_sub_rpow_neg_sub_one_eq
      (c := a + τ / 2) (d := t (n - 1)) (T := t n) hβ0.ne' hmid_le_tn1 htn1_lt
    have hstep_n_pos : 0 < t n - t (n - 1) := sub_pos.mpr htn1_lt
    have hstep_n_bd : t n - t (n - 1) ≤ γ * τ * (ρ / τ) ^ (1 / γ) := by
      have h1 := symGradedStep_le hτ hγ hN hℓ hn1 hn2
      rw [NumericalAnalysis.l1Step_def] at h1
      have h2 : (t n - a) ^ (1 - 1 / γ) ≤ τ ^ (1 - 1 / γ) :=
        Real.rpow_le_rpow hT_pos.le (node_sub_block_le_tau hτ hγ hN hn2)
          (sub_nonneg.mpr ((div_le_one hγ0).mpr hγ))
      have h3 : ρ ^ (1 / γ) * τ ^ (1 - 1 / γ) = τ * (ρ / τ) ^ (1 / γ) := by
        have hτ1 : τ ^ (1 - 1 / γ) = τ * τ ^ (-(1 / γ)) := by
          rw [sub_eq_add_neg, Real.rpow_add hτ, Real.rpow_one]
        rw [Real.div_rpow hρ_pos.le hτ.le, hτ1, Real.rpow_neg hτ.le]; ring
      have h12 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ γ * ρ ^ (1 / γ))
      calc t n - t (n - 1) ≤ γ * ρ ^ (1 / γ) * τ ^ (1 - 1 / γ) := by linarith
        _ = γ * τ * (ρ / τ) ^ (1 / γ) := by rw [mul_assoc, h3]; ring
    have hstep_pow : (t n - t (n - 1)) ^ (2 - β) ≤
        (γ * τ) ^ (2 - β) * (ρ / τ) ^ ((2 - β) / γ) := by
      refine (Real.rpow_le_rpow hstep_n_pos.le hstep_n_bd (by linarith)).trans_eq ?_
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (div_pos hρ_pos hτ).le]
      congr 2; ring
    have hpow2b : (t n - t (n - 1)) ^ 2 * (t n - t (n - 1)) ^ (-β) =
        (t n - t (n - 1)) ^ (2 - β) := by
      rw [← Real.rpow_natCast (t n - t (n - 1)) 2, ← Real.rpow_add hstep_n_pos]; push_cast; rfl
    have hconv_bd := hconv hN hℓ (by omega) hn2
    have hint_bd : β * ∑ j ∈ S, ∫ s in t (j - 1)..t j, (t n - s) ^ (-β - 1) ≤
        (t n - t (n - 1)) ^ (-β) := by
      calc β * ∑ j ∈ S, ∫ s in t (j - 1)..t j, (t n - s) ^ (-β - 1)
          ≤ β * ∫ s in (a + τ / 2)..(t (n - 1)), (t n - s) ^ (-β - 1) := by gcongr
        _ = (t n - t (n - 1)) ^ (-β) - (t n - (a + τ / 2)) ^ (-β) := by
            rw [hint_eq]; field_simp [hβ0.ne']
        _ ≤ (t n - t (n - 1)) ^ (-β) := sub_le_self _ (Real.rpow_nonneg (by linarith) _)
    have hK_le : K₀ * C_conv ≤ K := by dsimp [K]; linarith
    calc ∑ j ∈ S, stepErrInt t β n j w
        ≤ (4 ^ (2 * γ) * (t n - t (n - 1)) ^ 2 * M_r) *
            (β * ∑ j ∈ S, ∫ s in t (j - 1)..t j, (t n - s) ^ (-β - 1)) :=
          (Finset.sum_le_sum hstep_j_bd).trans_eq (by rw [← Finset.mul_sum]; dsimp [M_r]; ring)
      _ ≤ (4 ^ (2 * γ) * (t n - t (n - 1)) ^ 2 * M_r) * (t n - t (n - 1)) ^ (-β) :=
          mul_le_mul_of_nonneg_left hint_bd (by positivity)
      _ = M_r * 4 ^ (2 * γ) * (t n - t (n - 1)) ^ (2 - β) := by rw [← hpow2b]; ring
      _ ≤ M_r * 4 ^ (2 * γ) * ((γ * τ) ^ (2 - β) * (ρ / τ) ^ ((2 - β) / γ)) := by gcongr
      _ = K₀ * (ρ / τ) ^ ((2 - β) / γ) := by dsimp [K₀]; ring
      _ ≤ (K₀ * C_conv) *
            ((t n - a) ^ (σ - β) * (ρ / (t n - a)) ^ min (σ + 1) ((2 - β) / γ)) :=
          (mul_le_mul_of_nonneg_left hconv_bd hK0_nn).trans_eq (by ring)
      _ ≤ K * (t n - a) ^ (σ - β) * (ρ / (t n - a)) ^ min (σ + 1) ((2 - β) / γ) :=
          (mul_le_mul_of_nonneg_right hK_le (by positivity)).trans_eq (by ring)

/-- Active-block right-half far-step truncation error sum bound for `σ ≤ 2`. -/
lemma active_right_half_far_sum_le_of_le_two {τ γ β C σ : ℝ} (hτ : 0 < τ) (hγ : 1 ≤ γ)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hC : 0 ≤ C) (_hσ0 : 0 < σ) (hσ2 : σ ≤ 2) :
    ∃ K > 0, ∀ {N ℓ n : ℕ} {w : ℝ → E}, 1 ≤ N → 1 ≤ ℓ →
      2 * ℓ * N + 1 ≤ n → n ≤ 2 * (ℓ + 1) * N →
      BlockReg C σ (((ℓ : ℝ) - 1) * τ) ((ℓ : ℝ) * τ) w →
      ∑ j ∈ (Finset.Icc (2 * ℓ * N + N + 1) (n - 1)).filter
          (fun j ↦ ¬(2 * (ℓ + 1) * N - j < 2 * (2 * (ℓ + 1) * N - n + 1))),
        stepErrInt (symGradedNode τ γ N) β n j w ≤
        K * (symGradedNode τ γ N n - ((ℓ : ℝ) - 1) * τ) ^ (σ - β) *
          (symGradedRho τ γ N / (symGradedNode τ γ N n - ((ℓ : ℝ) - 1) * τ)) ^
            min (σ + 1) ((2 - β) / γ) := by
  have hγ0 : 0 < γ := by linarith
  obtain ⟨C_M, hCM, hderiv_int⟩ := right_half_deriv_bounds_of_le_two (E := E) hτ hC hσ2
  obtain ⟨K_sh, hKsh, hsh⟩ := rpow_integral_second_half_bound hτ hγ hβ0 hβ1
  obtain ⟨C_conv, hCconv, hconv⟩ := rpow_tau_to_active_block_le σ hτ hγ hβ0 hβ1
  let M_r := C * C_M * (τ / 2) ^ (σ - 2)
  have hMr_nn : 0 ≤ M_r := by dsimp [M_r]; positivity
  let C_F := (γ * 2 ^ (γ - 1) * 2 ^ (1 - 1 / γ)) ^ 2 * M_r
  have hCF_nn : 0 ≤ C_F := by dsimp [C_F]; positivity
  let K := β * C_F * K_sh * C_conv + 1
  refine ⟨K, by dsimp [K]; positivity, fun {N ℓ n w} hN hℓ hn1 hn2 hw ↦ ?_⟩
  let t := symGradedNode τ γ N; let ρ := symGradedRho τ γ N
  let a := ((ℓ : ℝ) - 1) * τ; let b := (ℓ : ℝ) * τ
  have h_ab : a + τ = b := by dsimp [a, b]; ring
  have hw' : BlockReg C σ a (a + τ) w := by rwa [h_ab]
  have hρ_pos : 0 < ρ := symGradedRho_pos hτ hN
  have hρ_le_τ : ρ ≤ τ := by linarith [symGradedRho_le_half_tau hτ hγ hN]
  have hT_ge : ρ ≤ t n - a := symGradedRho_le_node_sub_block hτ hγ hN hn1
  have hT_pos : 0 < t n - a := hρ_pos.trans_le hT_ge
  let S := (Finset.Icc (2 * ℓ * N + N + 1) (n - 1)).filter
    (fun j ↦ ¬(2 * (ℓ + 1) * N - j < 2 * (2 * (ℓ + 1) * N - n + 1)))
  change ∑ j ∈ S, stepErrInt t β n j w ≤ _
  rcases S.eq_empty_or_nonempty with hS | ⟨j₀, hj₀⟩
  · rw [hS, Finset.sum_empty]; positivity
  · have hj₀m := Finset.mem_Icc.mp (Finset.mem_filter.mp hj₀).1
    have hn_mid1 : 2 * ℓ * N + N + 2 ≤ n := by omega
    have hmid_eq : t (2 * ℓ * N + N) = a + τ / 2 := symGradedNode_midpoint_eq hN hγ0.ne' ℓ
    have hrho_n : ρ ≤ t n - t (n - 1) := symGradedRho_le_right_step hτ hγ hN (by omega) hn2
    have hc0_le_tn1 : a + τ / 2 ≤ t (n - 1) := by
      rw [← hmid_eq]; exact (strictMono_symGradedNode hτ hγ0 hN).monotone (by omega)
    have hc0_d0 : a + τ / 2 ≤ t n - ρ := by linarith
    have htn_le_b : t n ≤ b := by
      have := node_sub_block_le_tau hτ hγ hN hn2; dsimp [a, b] at this ⊢; linarith
    let F : ℝ → ℝ := fun s ↦ C_F * ρ ^ (2 / γ) * (t n - s) ^ (1 - β - 2 / γ)
    have hF_int : IntervalIntegrable F volume (a + τ / 2) (t n - ρ) :=
      (intervalIntegrable_sub_rpow_of_lt hc0_d0 (by linarith)).const_mul _
    have hstep_j : ∀ j ∈ S, stepErrInt t β n j w ≤ β * ∫ s in t (j - 1)..t j, F s := fun j hj ↦ by
      obtain ⟨hjI, hj_far⟩ := Finset.mem_filter.mp hj
      have hjm := Finset.mem_Icc.mp hjI
      obtain ⟨hac, hcd, hdb⟩ := right_half_step_bounds hτ hγ hN hjm.1 (by omega)
      have hjn : t j < t n := strictMono_symGradedNode hτ hγ0 hN (by omega)
      have hF_j : IntervalIntegrable F volume (t (j - 1)) (t j) :=
        hF_int.mono_set (by
          rw [uIcc_of_le hcd.le, uIcc_of_le hc0_d0]
          refine Icc_subset_Icc hac ?_
          have := (strictMono_symGradedNode hτ hγ0 hN).monotone (show j ≤ n - 1 by omega)
          linarith)
      refine right_half_stepErrInt_mono hβ0 hβ1 hC hCM hac hcd hdb hjn hw' hderiv_int hτ
        hF_j fun s hs ↦ ?_
      let m_j := 2 * (ℓ + 1) * N - j; let m_n := 2 * (ℓ + 1) * N - n
      have hdiff_j : b - t j = ρ * (m_j : ℝ) ^ γ :=
        right_half_diff_eq τ γ hN (by omega) (by omega)
      have hdiff_n : b - t n = ρ * (m_n : ℝ) ^ γ := right_half_diff_eq τ γ hN (by omega) hn2
      have hm_le : (m_n : ℝ) ≤ (m_j : ℝ) / 2 := by
        have : (2 : ℝ) * m_n ≤ m_j := by exact_mod_cast show 2 * m_n ≤ m_j by omega
        linarith
      have hbtn_le : b - t n ≤ (1 / 2 : ℝ) * (b - t j) := by
        have hpow : (m_n : ℝ) ^ γ ≤ ((m_j : ℝ) / 2) ^ γ :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hm_le hγ0.le
        have h2neg : (2 : ℝ) ^ (-γ) ≤ 1 / 2 := by
          simpa [Real.rpow_neg_one] using
            Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith : -γ ≤ -1)
        have hdiv : ((m_j : ℝ) / 2) ^ γ = (2 : ℝ) ^ (-γ) * (m_j : ℝ) ^ γ := by
          rw [div_eq_mul_inv, Real.mul_rpow (Nat.cast_nonneg _) (by norm_num),
            Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two, mul_comm]
        have hbj_nn : 0 ≤ b - t j := by linarith [hdb, h_ab]
        calc b - t n = ρ * (m_n : ℝ) ^ γ := hdiff_n
          _ ≤ ρ * (((m_j : ℝ) / 2) ^ γ) := by gcongr
          _ = (2 : ℝ) ^ (-γ) * (b - t j) := by rw [hdiv, hdiff_j]; ring
          _ ≤ (1 / 2 : ℝ) * (b - t j) := mul_le_mul_of_nonneg_right h2neg hbj_nn
      have hbj_le : b - t j ≤ 2 * (t n - s) := by linarith [hs.2]
      obtain ⟨_, _, hstep_rh⟩ := right_half_geom hτ hγ hN (l := ℓ) (j := j) hjm.1 (by omega)
      have hts_pos : 0 < t n - s := by linarith [hs.2, hjn]
      have hbj_nn : 0 ≤ b - t j := by linarith [hdb, h_ab]
      have hrpow_le : (b - t j) ^ (1 - 1 / γ) ≤ 2 ^ (1 - 1 / γ) * (t n - s) ^ (1 - 1 / γ) :=
        (Real.rpow_le_rpow hbj_nn hbj_le (sub_nonneg.mpr ((div_le_one hγ0).mpr hγ))).trans_eq
          (Real.mul_rpow zero_le_two hts_pos.le)
      have hstep_le : t j - t (j - 1) ≤
          (γ * 2 ^ (γ - 1) * 2 ^ (1 - 1 / γ)) * ρ ^ (1 / γ) * (t n - s) ^ (1 - 1 / γ) :=
        (hstep_rh.trans (mul_le_mul_of_nonneg_left hrpow_le (by positivity))).trans_eq (by ring)
      dsimp [F, C_F]
      exact right_half_far_integrand_le hρ_pos hts_pos hMr_nn (sub_nonneg.mpr hcd.le) hstep_le
    have hsum_int := sum_step_integral_le_of_subset (t := t) (F := F) (S := S)
      (a := 2 * ℓ * N + N + 1) (m := n - 1) (c₀ := a + τ / 2) (d₀ := t n - ρ)
      (by omega) (fun j hj ↦ (Finset.mem_filter.mp hj).1) (strictMono_symGradedNode hτ hγ0 hN)
      hc0_d0 (by rw [Nat.add_sub_cancel, hmid_eq]) (by linarith [hrho_n]) hF_int
      (fun s hs ↦ by
        dsimp [F]; exact mul_nonneg (by positivity) <|
          Real.rpow_nonneg (by linarith [hs.2, hρ_pos]) _)
    have h_u_int := intervalIntegrable_rpow_of_pos (r := 1 - β - 2 / γ) hρ_pos hρ_le_τ
    have hint_u : ∫ s in (a + τ / 2)..(t n - ρ), F s ≤
        C_F * (ρ ^ (2 / γ) * ∫ u in ρ..τ, u ^ (1 - β - 2 / γ)) := by
      dsimp [F]
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ (1 - β - 2 / γ)) (t n)]
      simp only [sub_sub_cancel]
      have hmono : ∫ u in ρ..(t n - (a + τ / 2)), u ^ (1 - β - 2 / γ) ≤
          ∫ u in ρ..τ, u ^ (1 - β - 2 / γ) := by
        refine intervalIntegral.integral_mono_interval le_rfl (by linarith)
          (by linarith [htn_le_b, h_ab]) ?_ h_u_int
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
        exact Real.rpow_nonneg (hρ_pos.trans hu.1).le _
      exact (mul_le_mul_of_nonneg_left hmono (by positivity)).trans_eq (by ring)
    have hsh_bd := hsh hρ_pos hρ_le_τ
    have hconv_bd := hconv hN hℓ (by omega) hn2
    have hKle : β * C_F * K_sh * C_conv ≤ K := by dsimp [K]; linarith
    calc ∑ j ∈ S, stepErrInt t β n j w
        ≤ β * ∫ s in (a + τ / 2)..(t n - ρ), F s :=
          (Finset.sum_le_sum hstep_j).trans (by rw [← Finset.mul_sum]; gcongr)
      _ ≤ (β * C_F * K_sh) * (ρ / τ) ^ ((2 - β) / γ) :=
          (mul_le_mul_of_nonneg_left (hint_u.trans (mul_le_mul_of_nonneg_left hsh_bd hCF_nn))
            hβ0.le).trans_eq (by ring)
      _ ≤ (β * C_F * K_sh * C_conv) *
            ((t n - a) ^ (σ - β) * (ρ / (t n - a)) ^ min (σ + 1) ((2 - β) / γ)) :=
          (mul_le_mul_of_nonneg_left hconv_bd (by positivity)).trans_eq (by ring)
      _ ≤ K * (t n - a) ^ (σ - β) * (ρ / (t n - a)) ^ min (σ + 1) ((2 - β) / γ) :=
          (mul_le_mul_of_nonneg_right hKle (by positivity)).trans_eq (by ring)

/-- Previous-block right-endpoint step truncation error bound (`j = 2 * (p + 1) * N`) for
`σ ≤ 2`. -/
lemma prev_block_end_step_le_of_le_two {τ γ β C σ : ℝ} (hτ : 0 < τ) (hγ : 1 ≤ γ)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hC : 0 ≤ C) (hσ0 : 0 < σ) (hσ2 : σ ≤ 2) :
    ∃ K > 0, ∀ {K_blk N p ℓ n : ℕ} {w : ℝ → E}, 1 ≤ N → 1 ≤ p → p < ℓ → ℓ ≤ K_blk →
      2 * ℓ * N + 1 ≤ n → n ≤ 2 * (ℓ + 1) * N →
      BlockReg C σ (((p : ℝ) - 1) * τ) ((p : ℝ) * τ) w →
      stepErrInt (symGradedNode τ γ N) β n (2 * (p + 1) * N) w ≤
        K * (max 1 (K_blk : ℝ)) ^ (max 0 (min (σ + 1) ((2 - β) / γ) + β - σ) +
            min (σ + 1) ((2 - β) / γ)) *
          (symGradedNode τ γ N n - ((p : ℝ) - 1) * τ) ^ (σ - β) *
          (symGradedRho τ γ N / (symGradedNode τ γ N n - ((p : ℝ) - 1) * τ)) ^
            min (σ + 1) ((2 - β) / γ) := by
  have hγ0 : 0 < γ := by linarith
  obtain ⟨C_M, hCM, hderiv_int⟩ := right_half_deriv_bounds_of_le_two (E := E) hτ hC hσ2
  obtain ⟨C_conv, hCconv, hconv⟩ := rpow_tau_to_prev_block_le hτ hγ hβ0 hβ1 hσ0
  let M_r := C * C_M * (τ / 2) ^ (σ - 2)
  have hMr_nn : 0 ≤ M_r := by dsimp [M_r]; positivity
  let K₀ := (M_r / (1 - β)) * τ ^ (2 - β)
  let K := K₀ * C_conv + 1
  refine ⟨K, by dsimp [K, K₀]; positivity, fun {K_blk N p ℓ n w} hN hp hpℓ hℓK hn1 hn2 hw ↦ ?_⟩
  let t := symGradedNode τ γ N; let ρ := symGradedRho τ γ N
  let a := ((p : ℝ) - 1) * τ; let b := (p : ℝ) * τ
  have h_ab : a + τ = b := by dsimp [a, b]; ring
  have hw' : BlockReg C σ a (a + τ) w := by rwa [h_ab]
  have hρ_pos : 0 < ρ := symGradedRho_pos hτ hN
  have hρ_le_half : ρ ≤ τ / 2 := symGradedRho_le_half_tau hτ hγ hN
  have hρ_le_τ : ρ ≤ τ := by linarith
  let c := t (2 * (p + 1) * N - 1); let d := t (2 * (p + 1) * N)
  have hd_eq : d = b := by
    dsimp [d, t, b]; rw [symGradedNode_two_mul_mul τ hN hγ0.ne' (p + 1)]; push_cast; ring
  have hdc_eq : d - c = ρ := symGradedNode_block_end_step hN hγ0.ne' p
  have hc_eq : c = b - ρ := by linarith
  have hac_half : a + τ / 2 ≤ c := by linarith
  have hcd : c < d := by linarith
  have hac : a < c := by linarith
  have hbn : b < t n := by
    rw [← hd_eq]; exact strictMono_symGradedNode hτ hγ0 hN (by have : p + 1 ≤ ℓ := hpℓ; nlinarith)
  obtain ⟨hd2_m, _⟩ := hderiv_int hac_half hcd (by linarith) hw'
  have hsec := (norm_sub_secant_deriv_le hac hcd hd_eq.le hMr_nn
    (hw.1.mono (Icc_subset_Icc hac.le hd_eq.le)) hw.2.1 hd2_m).1
  have hf_int : IntervalIntegrable
      (fun s ↦ (t n - s) ^ (-β) • (deriv w s - (d - c)⁻¹ • (w d - w c))) volume c d := by
    have hder_int := intervalIntegrable_rpow_smul_deriv_of_sing_bound hβ1 hC hσ0 hac.le hcd.le
      hd_eq.le (by linarith) hw.2.1 hw.2.2.1
    have hpow_int := intervalIntegrable_sub_rpow_of_lt (r := -β) hcd.le (by linarith)
    have hconst_int : IntervalIntegrable
        (fun s : ℝ ↦ (t n - s) ^ (-β) • ((d - c)⁻¹ • (w d - w c))) volume c d :=
      ⟨hpow_int.1.smul_const _, hpow_int.2.smul_const _⟩
    simpa [smul_sub] using hder_int.sub hconst_int
  have hg_int : IntervalIntegrable (fun s : ℝ ↦ (ρ * M_r) * (b - s) ^ (-β)) volume c d := by
    refine IntervalIntegrable.const_mul ?_ (ρ * M_r)
    rw [hc_eq, hd_eq]
    simpa [sub_sub] using (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := ρ)
      (r := -β) (by linarith)).comp_sub_left b |>.symm
  have hint_b : ∫ s in c..d, (b - s) ^ (-β) = ρ ^ (1 - β) / (1 - β) := by
    rw [hc_eq, hd_eq]
    simpa [sub_add_cancel] using integral_sub_rpow_eq_div (a := b - ρ) hρ_pos hβ1
  have hstep_bd : stepErrInt t β n (2 * (p + 1) * N) w ≤ (M_r / (1 - β)) * ρ ^ (2 - β) := by
    change ‖∫ s in c..d, (t n - s) ^ (-β) • (deriv w s - (d - c)⁻¹ • (w d - w c))‖ ≤ _
    have h1_int := (intervalIntegrable_iff_integrableOn_Ioo_of_le hcd.le).mp hf_int.norm
    have h2_int := (intervalIntegrable_iff_integrableOn_Ioo_of_le hcd.le).mp hg_int
    have hpow : ρ * ρ ^ (1 - β) = ρ ^ (2 - β) := by
      (conv_lhs => lhs; rw [← Real.rpow_one ρ])
      rw [← Real.rpow_add hρ_pos, show (1 : ℝ) + (1 - β) = 2 - β by ring]
    calc ‖∫ s in c..d, (t n - s) ^ (-β) • (deriv w s - (d - c)⁻¹ • (w d - w c))‖
        ≤ ∫ s in c..d, ‖(t n - s) ^ (-β) • (deriv w s - (d - c)⁻¹ • (w d - w c))‖ :=
          intervalIntegral.norm_integral_le_integral_norm hcd.le
      _ = ∫ s in Ioo c d, ‖(t n - s) ^ (-β) • (deriv w s - (d - c)⁻¹ • (w d - w c))‖ := by
          rw [intervalIntegral.integral_of_le hcd.le, integral_Ioc_eq_integral_Ioo]
      _ ≤ ∫ s in Ioo c d, (ρ * M_r) * (b - s) ^ (-β) := by
          refine setIntegral_mono_on h1_int h2_int measurableSet_Ioo fun s hs ↦ ?_
          have hbs : 0 < b - s := by linarith [hs.2, hd_eq]
          have hts : 0 < t n - s := by linarith [hbs, hbn]
          have hrpow : (t n - s) ^ (-β) ≤ (b - s) ^ (-β) :=
            Real.rpow_le_rpow_of_nonpos hbs (by linarith [hbn]) (by linarith)
          rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hts.le _), mul_comm (ρ * M_r)]
          calc (t n - s) ^ (-β) * ‖deriv w s - (d - c)⁻¹ • (w d - w c)‖
              ≤ (b - s) ^ (-β) * ((d - c) * M_r) := by gcongr; exact hsec s hs
            _ = (b - s) ^ (-β) * (ρ * M_r) := by rw [hdc_eq]
      _ = ∫ s in c..d, (ρ * M_r) * (b - s) ^ (-β) := by
          rw [intervalIntegral.integral_of_le hcd.le, integral_Ioc_eq_integral_Ioo]
      _ = (M_r / (1 - β)) * (ρ * ρ ^ (1 - β)) := by
          rw [intervalIntegral.integral_const_mul, hint_b]; ring
      _ = (M_r / (1 - β)) * ρ ^ (2 - β) := by rw [hpow]
  have hρ_pow : ρ ^ (2 - β) ≤ τ ^ (2 - β) * (ρ / τ) ^ ((2 - β) / γ) :=
    rpow_le_tau_mul_ratio hτ hρ_pos hρ_le_τ (div_le_self (by linarith : 0 ≤ 2 - β) hγ)
  have hconv_bd := hconv (K_blk := K_blk) hN hp hpℓ hℓK hn1 hn2
  have hKle : K₀ * C_conv ≤ K := by dsimp [K]; linarith
  have hT_pos : 0 < t n - a := by linarith [hbn, h_ab]
  refine (hstep_bd.trans (mul_le_mul_of_nonneg_left hρ_pow (by positivity))).trans ?_
  rw [← mul_assoc]
  exact prev_block_scale_finish (K₀ := K₀) (by dsimp [K₀]; positivity) hKle hT_pos hρ_pos hconv_bd

/-- Previous-block interior right-half truncation error sum bound
(`2 * p * N + N + 1 ≤ j ≤ 2 * (p + 1) * N - 1`) for `σ ≤ 2`. -/
lemma prev_block_right_half_interior_sum_le_of_le_two {τ γ β C σ : ℝ} (hτ : 0 < τ)
    (hγ : 1 ≤ γ) (hβ0 : 0 < β) (hβ1 : β < 1) (hC : 0 ≤ C) (hσ0 : 0 < σ) (hσ2 : σ ≤ 2) :
    ∃ K > 0, ∀ {K_blk N p ℓ n : ℕ} {w : ℝ → E}, 1 ≤ N → 1 ≤ p → p < ℓ → ℓ ≤ K_blk →
      2 * ℓ * N + 1 ≤ n → n ≤ 2 * (ℓ + 1) * N →
      BlockReg C σ (((p : ℝ) - 1) * τ) ((p : ℝ) * τ) w →
      ∑ j ∈ Finset.Icc (2 * p * N + N + 1) (2 * (p + 1) * N - 1),
        stepErrInt (symGradedNode τ γ N) β n j w ≤
        K * (max 1 (K_blk : ℝ)) ^ (max 0 (min (σ + 1) ((2 - β) / γ) + β - σ) +
            min (σ + 1) ((2 - β) / γ)) *
          (symGradedNode τ γ N n - ((p : ℝ) - 1) * τ) ^ (σ - β) *
          (symGradedRho τ γ N / (symGradedNode τ γ N n - ((p : ℝ) - 1) * τ)) ^
            min (σ + 1) ((2 - β) / γ) := by
  have hγ0 : 0 < γ := by linarith
  obtain ⟨C_M, hCM, hderiv_int⟩ := right_half_deriv_bounds_of_le_two (E := E) hτ hC hσ2
  obtain ⟨K_sh, hKsh, hsh⟩ :=
    rpow_integral_second_half_bound (τ := 2 * τ) (by positivity) hγ hβ0 hβ1
  obtain ⟨C_conv, hCconv, hconv⟩ := rpow_tau_to_prev_block_le hτ hγ hβ0 hβ1 hσ0
  let M_r := C * C_M * (τ / 2) ^ (σ - 2)
  have hMr_nn : 0 ≤ M_r := by dsimp [M_r]; positivity
  let C_F1 := (γ * 2 ^ (γ - 1)) ^ 2 * M_r
  let M₂ := (γ * 2 ^ (γ - 1)) ^ 2 * τ ^ (2 - 2 / γ) * M_r * τ ^ (-β - 1)
  let K₀ := max (β * C_F1 * K_sh) (β * M₂ * (τ / 2) * τ ^ (2 / γ))
  let K := K₀ * C_conv + 1
  refine ⟨K, by dsimp [K, K₀, C_F1, M₂]; positivity,
    fun {K_blk N p ℓ n w} hN hp hpℓ hℓK hn1 hn2 hw ↦ ?_⟩
  let t := symGradedNode τ γ N; let ρ := symGradedRho τ γ N
  let a := ((p : ℝ) - 1) * τ; let b := (p : ℝ) * τ
  have h_ab : a + τ = b := by dsimp [a, b]; ring
  have hw' : BlockReg C σ a (a + τ) w := by rwa [h_ab]
  have hρ_pos : 0 < ρ := symGradedRho_pos hτ hN
  have hρ_le_half : ρ ≤ τ / 2 := symGradedRho_le_half_tau hτ hγ hN
  have hρ_le_τ : ρ ≤ τ := by linarith
  have hT_ge : ρ ≤ t n - a := symGradedRho_le_node_sub_block hτ hγ hN (by nlinarith)
  have hT_pos : 0 < t n - a := hρ_pos.trans_le hT_ge
  let S := Finset.Icc (2 * p * N + N + 1) (2 * (p + 1) * N - 1)
  change ∑ j ∈ S, stepErrInt t β n j w ≤ _
  rcases S.eq_empty_or_nonempty with hS | ⟨j₀, hj₀⟩
  · rw [hS, Finset.sum_empty]; positivity
  · have hj₀m := Finset.mem_Icc.mp hj₀
    have hN2 : 2 * p * N + N ≤ 2 * (p + 1) * N - 1 := by omega
    have hmid_eq : t (2 * p * N + N) = a + τ / 2 := symGradedNode_midpoint_eq hN hγ0.ne' p
    have htb : t (2 * (p + 1) * N) = b := by
      change symGradedNode τ γ N (2 * (p + 1) * N) = b
      rw [symGradedNode_two_mul_mul τ hN hγ0.ne' (p + 1)]; dsimp [b]; push_cast; ring
    have hpenult : t (2 * (p + 1) * N - 1) = b - ρ := by
      have := symGradedNode_block_end_step (τ := τ) (γ := γ) hN hγ0.ne' p
      change t (2 * (p + 1) * N) - t (2 * (p + 1) * N - 1) = ρ at this; linarith
    have hconv_bd := hconv (K_blk := K_blk) hN hp hpℓ hℓK hn1 hn2
    have hKle : K₀ * C_conv ≤ K := by dsimp [K]; linarith
    have h_step_le_K0 : ∑ j ∈ S, stepErrInt t β n j w ≤ K₀ * (ρ / τ) ^ ((2 - β) / γ) := by
      rcases eq_or_lt_of_le (show p + 1 ≤ ℓ from hpℓ) with hpℓ_eq | hp2_le
      · have hb_eq : b = ((ℓ : ℝ) - 1) * τ := by rw [← hpℓ_eq]; dsimp [b]; push_cast; ring
        have hbn_ge : b + ρ ≤ t n := by
          linarith [symGradedRho_le_node_sub_block hτ hγ hN hn1, hb_eq]
        have htn_le : t n ≤ b + τ := by linarith [node_sub_block_le_tau hτ hγ hN hn2, hb_eq]
        have hc0_d0 : a + τ / 2 ≤ b - ρ := by linarith
        let F₁ : ℝ → ℝ := fun s ↦ C_F1 * ρ ^ (2 / γ) * (t n - s) ^ (1 - β - 2 / γ)
        have hF1_int : IntervalIntegrable F₁ volume (a + τ / 2) (b - ρ) :=
          (intervalIntegrable_sub_rpow_of_lt hc0_d0 (by linarith)).const_mul _
        have hstep_j : ∀ j ∈ S, stepErrInt t β n j w ≤ β * ∫ s in t (j - 1)..t j, F₁ s := by
          intro j hj
          have hjm := Finset.mem_Icc.mp hj
          obtain ⟨hac, hcd, _⟩ := right_half_step_bounds hτ hγ hN hjm.1 (by omega)
          have hdb : t j ≤ b - ρ := by
            rw [← hpenult]; exact (strictMono_symGradedNode hτ hγ0 hN).monotone hjm.2
          have hjn : t j < t n := by linarith
          have hF1_j : IntervalIntegrable F₁ volume (t (j - 1)) (t j) :=
            hF1_int.mono_set (by
              rw [uIcc_of_le hcd.le, uIcc_of_le hc0_d0]; exact Icc_subset_Icc hac hdb)
          refine right_half_stepErrInt_mono hβ0 hβ1 hC hCM hac hcd (by linarith) hjn hw'
            hderiv_int hτ hF1_j fun s hs ↦ ?_
          obtain ⟨_, _, hstep_rh⟩ := right_half_geom hτ hγ hN (l := p) (j := j) hjm.1 (by omega)
          have hts_pos : 0 < t n - s := by linarith [hs.2, hjn]
          have hbj_nn : 0 ≤ b - t j := by linarith [hdb, hρ_pos]
          have hbj_le : b - t j ≤ t n - s := by linarith [hs.2, hbn_ge, hρ_pos]
          have hstep_le :
              t j - t (j - 1) ≤ γ * 2 ^ (γ - 1) * ρ ^ (1 / γ) * (t n - s) ^ (1 - 1 / γ) :=
            hstep_rh.trans (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow hbj_nn hbj_le (sub_nonneg.mpr ((div_le_one hγ0).mpr hγ)))
              (by positivity))
          dsimp [F₁, C_F1]
          exact right_half_far_integrand_le hρ_pos hts_pos hMr_nn (sub_nonneg.mpr hcd.le) hstep_le
        have hsum_int := sum_step_integral_le_of_subset (t := t) (F := F₁) (S := S)
          (a := 2 * p * N + N + 1) (m := 2 * (p + 1) * N - 1)
          (c₀ := a + τ / 2) (d₀ := b - ρ) (by omega) (fun _ h ↦ h)
          (strictMono_symGradedNode hτ hγ0 hN) hc0_d0 (by rw [Nat.add_sub_cancel, hmid_eq])
          (by rw [hpenult]) hF1_int (fun s hs ↦ by
            dsimp [F₁]; exact mul_nonneg (by positivity) <|
              Real.rpow_nonneg (by linarith [hs.2, hbn_ge, hρ_pos]) _)
        have h_u_int :=
          intervalIntegrable_rpow_of_pos (b := 2 * τ) (r := 1 - β - 2 / γ) hρ_pos (by linarith)
        have hint_u : ∫ s in (a + τ / 2)..(b - ρ), F₁ s ≤
            C_F1 * (ρ ^ (2 / γ) * ∫ u in ρ..(2 * τ), u ^ (1 - β - 2 / γ)) := by
          dsimp [F₁]
          rw [intervalIntegral.integral_const_mul,
            intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ (1 - β - 2 / γ)) (t n)]
          have hmono : ∫ u in (t n - (b - ρ))..(t n - (a + τ / 2)), u ^ (1 - β - 2 / γ) ≤
              ∫ u in ρ..(2 * τ), u ^ (1 - β - 2 / γ) := by
            refine intervalIntegral.integral_mono_interval (by linarith) (by linarith)
              (by linarith) ?_ h_u_int
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
            exact Real.rpow_nonneg (hρ_pos.trans hu.1).le _
          exact (mul_le_mul_of_nonneg_left hmono (by positivity)).trans_eq (by ring)
        have hsh_bd := hsh hρ_pos (by linarith : ρ ≤ 2 * τ)
        have hratio_2τ : (ρ / (2 * τ)) ^ ((2 - β) / γ) ≤ (ρ / τ) ^ ((2 - β) / γ) :=
          Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_left hρ_pos.le hτ (by linarith))
            (div_nonneg (by linarith) hγ0.le)
        have hK1_le : β * C_F1 * K_sh ≤ K₀ := le_max_left _ _
        calc ∑ j ∈ S, stepErrInt t β n j w
            ≤ β * ∫ s in (a + τ / 2)..(b - ρ), F₁ s :=
              (Finset.sum_le_sum hstep_j).trans (by rw [← Finset.mul_sum]; gcongr)
          _ ≤ (β * C_F1 * K_sh) * (ρ / (2 * τ)) ^ ((2 - β) / γ) :=
              (mul_le_mul_of_nonneg_left (hint_u.trans (mul_le_mul_of_nonneg_left hsh_bd
                (by positivity))) hβ0.le).trans_eq (by ring)
          _ ≤ K₀ * (ρ / τ) ^ ((2 - β) / γ) := mul_le_mul hK1_le hratio_2τ (by positivity)
              (by dsimp [K₀, C_F1]; positivity)
      · have hbn_ge : b + τ ≤ t n := by
          have hm := (strictMono_symGradedNode hτ hγ0 hN).monotone
            (by have : p + 2 ≤ ℓ := hp2_le; nlinarith : 2 * (p + 2) * N ≤ n)
          rw [symGradedNode_two_mul_mul τ hN hγ0.ne' (p + 2)] at hm; dsimp [b]; push_cast at hm
          linarith
        let F₂ : ℝ → ℝ := fun _ ↦ M₂ * ρ ^ (2 / γ)
        have hstep_j : ∀ j ∈ S, stepErrInt t β n j w ≤ β * ∫ s in t (j - 1)..t j, F₂ s := by
          intro j hj
          have hjm := Finset.mem_Icc.mp hj
          obtain ⟨hac, hcd, _⟩ := right_half_step_bounds hτ hγ hN hjm.1 (by omega)
          have hdb : t j ≤ b := by
            rw [← htb]; exact (strictMono_symGradedNode hτ hγ0 hN).monotone (by omega)
          have hjn : t j < t n := by linarith
          refine right_half_stepErrInt_mono hβ0 hβ1 hC hCM hac hcd (by linarith) hjn hw'
            hderiv_int hτ intervalIntegrable_const fun s hs ↦ ?_
          obtain ⟨_, _, hstep_rh⟩ := right_half_geom hτ hγ hN (l := p) (j := j) hjm.1 (by omega)
          have hbj_nn : 0 ≤ b - t j := by linarith
          have hbj_le_τ : b - t j ≤ τ := by
            have hlt := strictMono_symGradedNode hτ hγ0 hN (show 2 * p * N + N < j by omega)
            change t (2 * p * N + N) < t j at hlt; rw [hmid_eq] at hlt; linarith
          have hts_ge_τ : τ ≤ t n - s := by linarith [hs.2, hdb]
          have hpow1 : (b - t j) ^ (1 - 1 / γ) ≤ τ ^ (1 - 1 / γ) :=
            Real.rpow_le_rpow hbj_nn hbj_le_τ (sub_nonneg.mpr ((div_le_one hγ0).mpr hγ))
          have hstep_le :
              t j - t (j - 1) ≤ (γ * 2 ^ (γ - 1)) * ρ ^ (1 / γ) * τ ^ (1 - 1 / γ) :=
            (hstep_rh.trans (mul_le_mul_of_nonneg_left hpow1 (by positivity))).trans_eq (by ring)
          have hstep_sq := (pow_le_pow_left₀ (sub_nonneg.mpr hcd.le) hstep_le 2).trans_eq
            (sq_mul_rpow_step_const (k := γ * 2 ^ (γ - 1)) hρ_pos.le hτ.le)
          have hts_le : (t n - s) ^ (-β - 1) ≤ τ ^ (-β - 1) :=
            Real.rpow_le_rpow_of_nonpos hτ hts_ge_τ (by linarith)
          dsimp [F₂, M₂]
          exact (mul_le_mul (mul_le_mul_of_nonneg_right hstep_sq hMr_nn) hts_le
            (Real.rpow_nonneg (by linarith) _) (by positivity)).trans_eq (by ring)
        have hsum_int := sum_step_integral_le_of_subset (t := t) (F := F₂) (S := S)
          (a := 2 * p * N + N + 1) (m := 2 * (p + 1) * N - 1) (c₀ := a + τ / 2) (d₀ := b)
          (by omega) (fun _ h ↦ h) (strictMono_symGradedNode hτ hγ0 hN) (by linarith)
          (by rw [Nat.add_sub_cancel, hmid_eq]) (by rw [← htb]; exact
            (strictMono_symGradedNode hτ hγ0 hN).monotone (by omega)) intervalIntegrable_const
          (fun _ _ ↦ by dsimp [F₂, M₂]; positivity)
        have hint_eq : ∫ s in (a + τ / 2)..b, F₂ s = (τ / 2) * (M₂ * ρ ^ (2 / γ)) := by
          dsimp [F₂]; rw [intervalIntegral.integral_const, smul_eq_mul]; congr 1; linarith
        have hρ_pow := rpow_le_tau_mul_ratio hτ hρ_pos hρ_le_τ
          (div_le_div_of_nonneg_right (by linarith : 2 - β ≤ 2) hγ0.le)
        have hK2_le : β * M₂ * (τ / 2) * τ ^ (2 / γ) ≤ K₀ := le_max_right _ _
        calc ∑ j ∈ S, stepErrInt t β n j w
            ≤ β * ∫ s in (a + τ / 2)..b, F₂ s :=
              (Finset.sum_le_sum hstep_j).trans (by rw [← Finset.mul_sum]; gcongr)
          _ = (β * M₂ * (τ / 2)) * ρ ^ (2 / γ) := by rw [hint_eq]; ring
          _ ≤ (β * M₂ * (τ / 2) * τ ^ (2 / γ)) * (ρ / τ) ^ ((2 - β) / γ) :=
              (mul_le_mul_of_nonneg_left hρ_pow (by positivity)).trans_eq (by ring)
          _ ≤ K₀ * (ρ / τ) ^ ((2 - β) / γ) := mul_le_mul_of_nonneg_right hK2_le (by positivity)
    exact h_step_le_K0.trans (prev_block_scale_finish (by dsimp [K₀, C_F1, M₂]; positivity)
      hKle hT_pos hρ_pos hconv_bd)

end RightHalfAndBlock

end Papers.arxiv_2609_33406

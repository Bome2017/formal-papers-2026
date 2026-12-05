module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fedor Kiselev, "Randomized separations in
   black-box TFNP", arXiv:2606.04697, https://arxiv.org/abs/2606.04697. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_04697.TPigeonCount
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Randomized Separation Lifting for `t-PPP` (`t-Pigeon`)

This module completes Section 4.3 (`arxiv_1.tex:612-760`):

* `tPigeonG`, `tPigeonG_step_le`, `tPigeonG_tendsto_atTop`, `exists_tPigeon_preimage`: discrete
  intermediate value theorem for `g(M) = ⌊M^{1/(4 t(M))}⌋`.
* `tPigeon_reducible_restrict`: Condition (2b) depth-1 embedding with static dummy padding.
* `tPigeon_ratio_tendsto_zero`, `tPigeon_no_randReducible_of_no_reducible_of_le_sqrt`,
  `tPigeon_reduce_to_sqrt`, `tPigeon_no_randReducible_of_no_reducible`,
  `tPigeon_reducible_iff_randReducible`: full lifting from deterministic to randomized separations
  for `t-Pigeon` for any nondecreasing polylogarithmic `t(N) ≥ 2`.
-/

public section

namespace Papers.arxiv_2606_04697

open Filter Topology

/-! ### Discrete IVT and Condition (2b) for `t-Pigeon` -/

private theorem isPolyLog_pow {f : ℕ → ℕ} (hf : IsPolyLog f) (k : ℕ) :
    IsPolyLog (fun N ↦ (f N) ^ k) := by
  induction k with
  | zero => simpa using isPolyLog_const 1
  | succ k ih =>
    simpa [pow_succ] using ih.mul hf

/-- The target instance size `g(M) = ⌊M^{1/(4 t(M))}⌋` after restricting `t-Pigeon_M`
(`arxiv_1.tex:669, 752`). -/
noncomputable def tPigeonG (t : ℕ → ℕ) (M : ℕ) : ℕ :=
  Nat.floor ((M : ℝ) ^ ((1 : ℝ) / (4 * (t M : ℝ))))

theorem tPigeonG_step_le {t : ℕ → ℕ} (ht2 : ∀ N, 2 ≤ t N) (hmono : Monotone t)
    {M : ℕ} (hM : 1 ≤ M) :
    tPigeonG t (M + 1) ≤ tPigeonG t M + 1 := by
  set u := tPigeonG t M
  have htM_pos : 0 < 4 * t M := by have := ht2 M; omega
  have htM_posR : (0 : ℝ) < 4 * (t M : ℝ) := by exact_mod_cast htM_pos
  have h4cast : ((4 * t M : ℕ) : ℝ) = 4 * (t M : ℝ) := by push_cast; ring
  have hM_lt : (M : ℝ) ^ ((1 : ℝ) / (4 * (t M : ℝ))) < (u : ℝ) + 1 := Nat.lt_floor_add_one _
  have hM_lt_pow : (M : ℝ) < ((u : ℝ) + 1) ^ (4 * t M) := by
    have hpow := Real.rpow_lt_rpow (by positivity) hM_lt htM_posR
    rw [← Real.rpow_mul (Nat.cast_nonneg M), one_div_mul_cancel htM_posR.ne', Real.rpow_one,
      ← h4cast, Real.rpow_natCast] at hpow
    exact hpow
  have hM_lt_nat : M < (u + 1) ^ (4 * t M) := by exact_mod_cast hM_lt_pow
  have hM1_lt_nat : M + 1 < (u + 2) ^ (4 * t M) := by
    have hle : M + 1 ≤ (u + 1) ^ (4 * t M) := hM_lt_nat
    have hlt : (u + 1) ^ (4 * t M) < (u + 2) ^ (4 * t M) :=
      Nat.pow_lt_pow_left (by omega) (by omega)
    exact lt_of_le_of_lt hle hlt
  have hM1_lt_real : ((M + 1 : ℕ) : ℝ) < ((u + 2 : ℕ) : ℝ) ^ (4 * t M) := by
    exact_mod_cast hM1_lt_nat
  have hroot_lt : ((M + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / (4 * (t M : ℝ))) < ((u + 2 : ℕ) : ℝ) := by
    have h := Real.rpow_lt_rpow (by positivity) hM1_lt_real (one_div_pos.mpr htM_posR)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), h4cast,
      mul_one_div_cancel htM_posR.ne', Real.rpow_one] at h
    exact h
  have hexp_le : (1 : ℝ) / (4 * (t (M + 1) : ℝ)) ≤ (1 : ℝ) / (4 * (t M : ℝ)) := by
    refine one_div_le_one_div_of_le htM_posR ?_
    have : t M ≤ t (M + 1) := hmono (Nat.le_succ M)
    exact_mod_cast Nat.mul_le_mul_left 4 this
  have hM1_ge1 : (1 : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ M + 1)
  have hle_root :
      ((M + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / (4 * (t (M + 1) : ℝ))) < ((u + 2 : ℕ) : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hM1_ge1 hexp_le).trans_lt hroot_lt
  have hfl_lt : tPigeonG t (M + 1) < u + 2 := by
    rw [tPigeonG, Nat.floor_lt (by positivity)]
    exact hle_root
  omega

theorem tPigeonG_tendsto_atTop {t : ℕ → ℕ} (ht2 : ∀ N, 2 ≤ t N)
    (hsqrt : ∀ᶠ N : ℕ in atTop, (t N : ℝ) ≤ Real.sqrt (Nat.log 2 N : ℝ)) :
    Tendsto (tPigeonG t) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro B
  rw [Filter.eventually_atTop] at hsqrt
  obtain ⟨N₀, hN₀⟩ := hsqrt
  let K := 4 * (Nat.log 2 (max B 1) + 1)
  refine ⟨max N₀ (2 ^ (K ^ 2)), fun M hM ↦ ?_⟩
  have hMN₀ : N₀ ≤ M := (le_max_left _ _).trans hM
  have hMpow : 2 ^ (K ^ 2) ≤ M := (le_max_right _ _).trans hM
  have hlog_ge : K ^ 2 ≤ Nat.log 2 M := by
    have := Nat.log_mono_right (b := 2) hMpow
    rwa [Nat.log_pow (by omega)] at this
  have hsqrt_le : (K : ℝ) * Real.sqrt (Nat.log 2 M : ℝ) ≤ (Nat.log 2 M : ℝ) := by
    have hK_le : (K : ℝ) ≤ Real.sqrt (Nat.log 2 M : ℝ) := by
      rw [Real.le_sqrt (Nat.cast_nonneg K) (Nat.cast_nonneg _)]
      exact_mod_cast hlog_ge
    calc
      (K : ℝ) * Real.sqrt (Nat.log 2 M : ℝ)
          ≤ Real.sqrt (Nat.log 2 M : ℝ) * Real.sqrt (Nat.log 2 M : ℝ) :=
            mul_le_mul_of_nonneg_right hK_le (Real.sqrt_nonneg _)
      _ = (Nat.log 2 M : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
  have ht_le : (t M : ℝ) ≤ Real.sqrt (Nat.log 2 M : ℝ) := hN₀ M hMN₀
  have hexp_nat : K * t M ≤ Nat.log 2 M := by
    have hR : (K : ℝ) * (t M : ℝ) ≤ (Nat.log 2 M : ℝ) :=
      (mul_le_mul_of_nonneg_left ht_le (Nat.cast_nonneg K)).trans hsqrt_le
    exact_mod_cast hR
  have hMpos : 0 < M := lt_of_lt_of_le (by positivity) hMpow
  have hBpow : B ^ (4 * t M) ≤ M := by
    have hBlt : max B 1 < 2 ^ (Nat.log 2 (max B 1) + 1) :=
      Nat.lt_pow_succ_log_self (by norm_num) (max B 1)
    have hB_le : B ≤ 2 ^ (Nat.log 2 (max B 1) + 1) := (le_max_left B 1).trans hBlt.le
    calc
      B ^ (4 * t M) ≤ (2 ^ (Nat.log 2 (max B 1) + 1)) ^ (4 * t M) :=
        Nat.pow_le_pow_left hB_le _
      _ = 2 ^ (K * t M) := by rw [← pow_mul]; congr 1; simp only [K]; ring
      _ ≤ 2 ^ (Nat.log 2 M) := Nat.pow_le_pow_right (by omega) hexp_nat
      _ ≤ M := Nat.pow_log_le_self 2 (Nat.ne_of_gt hMpos)
  have htM_pos : (0 : ℝ) < 4 * (t M : ℝ) := by have := ht2 M; positivity
  have h4cast : ((4 * t M : ℕ) : ℝ) = 4 * (t M : ℝ) := by push_cast; ring
  have hB_le_root : (B : ℝ) ≤ (M : ℝ) ^ ((1 : ℝ) / (4 * (t M : ℝ))) := by
    have hR : ((B : ℝ) ^ (4 * t M)) ≤ (M : ℝ) := by exact_mod_cast hBpow
    have h := Real.rpow_le_rpow (by positivity) hR (one_div_nonneg.mpr htM_pos.le)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg B), h4cast,
      mul_one_div_cancel htM_pos.ne', Real.rpow_one] at h
    exact h
  exact Nat.le_floor hB_le_root

/-- Discrete IVT for `tPigeonG t` (`arxiv_1.tex:752`): for all `N ≥ tPigeonG t M₀` there exists
`M ≥ M₀` with `tPigeonG t M = N`, `N ≤ M`, and `Nat.log 2 M ≤ 16 * (Nat.log 2 (N + 1) + 1)^2`. -/
theorem exists_tPigeon_preimage {t : ℕ → ℕ} (ht2 : ∀ N, 2 ≤ t N) (hmono : Monotone t)
    {M₀ : ℕ} (hM₀ : 1 ≤ M₀)
    (hsqrt : ∀ M ≥ M₀, (t M : ℝ) ≤ Real.sqrt (Nat.log 2 M : ℝ))
    {N : ℕ} (hN : tPigeonG t M₀ ≤ N) :
    ∃ M ≥ M₀, tPigeonG t M = N ∧ N ≤ M ∧
      Nat.log 2 M ≤ 16 * (Nat.log 2 (N + 1) + 1) ^ 2 := by
  classical
  have htend : Tendsto (tPigeonG t) atTop atTop :=
    tPigeonG_tendsto_atTop ht2 (Filter.eventually_atTop.mpr ⟨M₀, hsqrt⟩)
  have hex : ∃ d : ℕ, N ≤ tPigeonG t (M₀ + d) := by
    obtain ⟨M₁, hM₁⟩ := (Filter.tendsto_atTop_atTop.mp htend) N
    exact ⟨M₁, hM₁ (M₀ + M₁) (Nat.le_add_left M₁ M₀)⟩
  set d := Nat.find hex
  have hd_spec : N ≤ tPigeonG t (M₀ + d) := Nat.find_spec hex
  set M := M₀ + d
  have hMM₀ : M₀ ≤ M := Nat.le_add_right M₀ d
  have hg_eq : tPigeonG t M = N := by
    rcases Nat.eq_zero_or_pos d with hd0 | hdpos
    · have hM0 : M = M₀ := by simp [M, hd0]
      rw [hM0] at hd_spec ⊢
      omega
    · have hprev : tPigeonG t (M₀ + (d - 1)) < N := by
        have hnot : ¬ N ≤ tPigeonG t (M₀ + (d - 1)) :=
          Nat.find_min hex (Nat.sub_lt hdpos Nat.one_pos)
        omega
      have hstep := tPigeonG_step_le ht2 hmono (M := M₀ + (d - 1)) (by omega)
      have hEqM : M₀ + (d - 1) + 1 = M := by omega
      rw [hEqM] at hstep
      omega
  have hNM : N ≤ M := by
    rw [← hg_eq]
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
    have hexp : (1 : ℝ) / (4 * (t M : ℝ)) ≤ 1 := by
      have : (1 : ℝ) ≤ 4 * (t M : ℝ) := by have := ht2 M; exact_mod_cast (by omega : 1 ≤ 4 * t M)
      exact div_le_one_of_le₀ this (by positivity)
    have hle : (M : ℝ) ^ ((1 : ℝ) / (4 * (t M : ℝ))) ≤ (M : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hM1 hexp
    have hfl : ((tPigeonG t M : ℕ) : ℝ) ≤ (M : ℝ) := (Nat.floor_le (by positivity)).trans hle
    exact_mod_cast hfl
  have hlogM : Nat.log 2 M ≤ 16 * (Nat.log 2 (N + 1) + 1) ^ 2 := by
    have htM_pos : (0 : ℝ) < 4 * (t M : ℝ) := by have := ht2 M; positivity
    have h4cast : ((4 * t M : ℕ) : ℝ) = 4 * (t M : ℝ) := by push_cast; ring
    have hroot_lt : (M : ℝ) ^ ((1 : ℝ) / (4 * (t M : ℝ))) < (N : ℝ) + 1 := by
      rw [← hg_eq]
      exact Nat.lt_floor_add_one _
    have hM_lt_R : (M : ℝ) < ((N + 1 : ℕ) : ℝ) ^ (4 * t M) := by
      have h := Real.rpow_lt_rpow (by positivity) hroot_lt htM_pos
      rw [← Real.rpow_mul (Nat.cast_nonneg M), one_div_mul_cancel htM_pos.ne',
        Real.rpow_one, ← h4cast, Real.rpow_natCast] at h
      simpa [Nat.cast_add, Nat.cast_one] using h
    have hM_lt : M < (N + 1) ^ (4 * t M) := by exact_mod_cast hM_lt_R
    have hpow_lt : M < 2 ^ (4 * (Nat.log 2 (N + 1) + 1) * t M) := by
      have h1 : N + 1 < 2 ^ (Nat.log 2 (N + 1) + 1) :=
        Nat.lt_pow_succ_log_self (by omega) (N + 1)
      calc
        M < (N + 1) ^ (4 * t M) := hM_lt
        _ ≤ (2 ^ (Nat.log 2 (N + 1) + 1)) ^ (4 * t M) := Nat.pow_le_pow_left h1.le _
        _ = 2 ^ (4 * (Nat.log 2 (N + 1) + 1) * t M) := by rw [← pow_mul]; congr 1; ring
    have hlog_le : Nat.log 2 M ≤ 4 * (Nat.log 2 (N + 1) + 1) * t M := by
      exact Nat.le_of_lt ((Nat.log_lt_iff_lt_pow (by omega) (by omega)).mpr hpow_lt)
    have hsq : ((Nat.log 2 M : ℕ) : ℝ) ^ 2 ≤
        (16 * (Nat.log 2 (N + 1) + 1) ^ 2 : ℕ) * ((Nat.log 2 M : ℕ) : ℝ) := by
      have h1 : ((Nat.log 2 M : ℕ) : ℝ) ≤
          (4 * (Nat.log 2 (N + 1) + 1) : ℝ) * Real.sqrt (Nat.log 2 M : ℝ) := by
        calc
          ((Nat.log 2 M : ℕ) : ℝ)
              ≤ (4 * (Nat.log 2 (N + 1) + 1) : ℝ) * (t M : ℝ) := by exact_mod_cast hlog_le
          _ ≤ (4 * (Nat.log 2 (N + 1) + 1) : ℝ) * Real.sqrt (Nat.log 2 M : ℝ) :=
                mul_le_mul_of_nonneg_left (hsqrt M hMM₀) (by positivity)
      calc
        ((Nat.log 2 M : ℕ) : ℝ) ^ 2
            ≤ ((4 * (Nat.log 2 (N + 1) + 1) : ℝ) * Real.sqrt (Nat.log 2 M : ℝ)) ^ 2 :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
        _ = (16 * ((Nat.log 2 (N + 1) + 1 : ℕ) : ℝ) ^ 2) *
              (Real.sqrt (Nat.log 2 M : ℝ)) ^ 2 := by push_cast; ring
        _ = (16 * (Nat.log 2 (N + 1) + 1) ^ 2 : ℕ) * ((Nat.log 2 M : ℕ) : ℝ) := by
              rw [Real.sq_sqrt (Nat.cast_nonneg _)]; push_cast; ring
    rcases Nat.eq_zero_or_pos (Nat.log 2 M) with h0 | hpos
    · rw [h0]; exact Nat.zero_le _
    · have hposR : (0 : ℝ) < (Nat.log 2 M : ℝ) := Nat.cast_pos.mpr hpos
      have hleR : ((Nat.log 2 M : ℕ) : ℝ) ≤ (16 * (Nat.log 2 (N + 1) + 1) ^ 2 : ℕ) := by
        nlinarith
      exact_mod_cast hleR
  exact ⟨M, hMM₀, hg_eq, hNM, hlogM⟩

/-- Condition (2b) for `t-Pigeon` (`arxiv_1.tex:750-759`): restricting `(t-Pigeon_M, X_M)` by any
`κ M ∈ tPigeonP M (t M) (M - tPigeonG t M)` receives a depth-1 deterministic reduction from
`(t-Pigeon_N, X_N)` via static dummy padding of `t M - t N` pigeons per free hole. -/
theorem tPigeon_reducible_restrict {t : ℕ → ℕ} (ht2 : ∀ N, 2 ≤ t N) (hmono : Monotone t)
    {M₀ : ℕ} (hM₀ : 1 ≤ M₀)
    (hsqrt : ∀ M ≥ M₀, (t M : ℝ) ≤ Real.sqrt (Nat.log 2 M : ℝ))
    {κ : ∀ M, (tPigeonInst M (t M)).PA}
    (hκ : ∀ M ≥ M₀, κ M ∈ tPigeonP M (t M) (M - tPigeonG t M)) :
    ReducibleOn (tPigeonProblem t) (fun N ↦ tPigeonHard N (t N))
      ((tPigeonProblem t).restrict κ)
      (fun M ↦ SearchProblemInstance.restrictDomain (tPigeonHard M (t M)) (κ M)) := by
  classical
  let N₁ := max (tPigeonG t M₀) 1
  let M : ℕ → ℕ := fun N ↦
    if hN : N₁ ≤ N then
      (exists_tPigeon_preimage ht2 hmono hM₀ hsqrt ((le_max_left _ _).trans hN)).choose
    else M₀
  have hM_spec : ∀ N ≥ N₁,
      M₀ ≤ M N ∧ tPigeonG t (M N) = N ∧ N ≤ M N ∧
        Nat.log 2 (M N) ≤ 16 * (Nat.log 2 (N + 1) + 1) ^ 2 := fun N hN ↦ by
    simp only [M, hN, ↓reduceDIte]
    exact (exists_tPigeon_preimage ht2 hmono hM₀ hsqrt ((le_max_left _ _).trans hN)).choose_spec
  have hYne :
      (SearchProblemInstance.restrictDomain
        (tPigeonHard (M N₁) (t (M N₁))) (κ (M N₁))).Nonempty := by
    have hMM₀ := (hM_spec N₁ le_rfl).1
    have hκp := (mem_tPigeonP_iff.mp (hκ (M N₁) hMM₀)).1
    obtain ⟨x, hxHard, hext⟩ := tPigeon_exists_hard_extends hκp.isValid
    refine ⟨PartialAssignment.unsubst (κ (M N₁)) x, ?_⟩
    change PartialAssignment.subst (κ (M N₁)) (PartialAssignment.unsubst (κ (M N₁)) x) ∈
      tPigeonHard (M N₁) (t (M N₁))
    rw [PartialAssignment.subst_unsubst hext]
    exact hxHard
  have hp_log : IsPolyLog (fun N ↦ max 1 (Nat.log 2 (M N))) := by
    have hlog_succ : IsPolyLog (fun N ↦ Nat.log 2 (N + 1) + 1) := by
      refine ((isPolyLog_log.add (isPolyLog_const 2)).mono fun N ↦ ?_)
      rcases Nat.eq_zero_or_pos N with rfl | hNpos
      · simp
      · have hle : Nat.log 2 (N + 1) ≤ Nat.log 2 N + 1 := by
          have hlt : N + 1 < 2 ^ (Nat.log 2 N + 2) := by
            have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) N
            have : 2 ^ (Nat.log 2 N + 2) = 2 * 2 ^ (Nat.log 2 N + 1) := by ring
            omega
          exact Nat.le_of_lt_succ ((Nat.log_lt_iff_lt_pow (by norm_num) (by omega)).mpr hlt)
        omega
    have hbound : IsPolyLog (fun N ↦ max (Nat.log 2 M₀) (16 * (Nat.log 2 (N + 1) + 1) ^ 2)) :=
      (isPolyLog_const _).max ((isPolyLog_const 16).mul (isPolyLog_pow hlog_succ 2))
    refine (isPolyLog_const 1).max (hbound.mono fun N ↦ ?_)
    by_cases hN : N₁ ≤ N
    · exact ((hM_spec N hN).2.2.2).trans (le_max_right _ _)
    · simp only [M, hN, ↓reduceDIte]
      exact le_max_left _ _
  refine reducibleOn_of_eventually (fun _ ↦ tPigeonInst_isTotal) (N₀ := N₁) (M := M)
    (p := fun N ↦ max 1 (Nat.log 2 (M N))) hp_log hYne fun N hN ↦ ?_
  obtain ⟨hMM₀, hgEq, hNM, _⟩ := hM_spec N hN
  have hmem := hκ (M N) hMM₀
  rw [hgEq] at hmem
  have hκp := (mem_tPigeonP_iff.mp hmem).1
  have hκu := (mem_tPigeonP_iff.mp hmem).2
  have htN : 2 ≤ t N := ht2 N
  have htM : 2 ≤ t (M N) := ht2 (M N)
  have htNM : t N ≤ t (M N) := hmono hNM
  have hκsz : (κ (M N)).size = (t (M N) - 1) * (M N - N) := by
    rw [tPigeonFullGroup_size hκp, hκu]
  have hfree_card :
      ((t (M N) - 1) * M N + 1) - (κ (M N)).size =
        ((t N - 1) * N + 1) + N * (t (M N) - t N) := by
    rw [hκsz]
    have h1 : (t (M N) - 1) * (M N - N) + (t (M N) - 1) * N = (t (M N) - 1) * M N := by
      rw [← mul_add, Nat.sub_add_cancel hNM]
    have h2 : (t N - 1) + (t (M N) - t N) = t (M N) - 1 := by omega
    have h3 : (t N - 1) * N + N * (t (M N) - t N) = (t (M N) - 1) * N := by
      calc
        (t N - 1) * N + N * (t (M N) - t N) = ((t N - 1) + (t (M N) - t N)) * N := by ring
        _ = (t (M N) - 1) * N := by rw [h2]
    omega
  let eFree :
      Fin (((t (M N) - 1) * M N + 1) - (κ (M N)).size) ≃
        Fin ((t N - 1) * N + 1) ⊕ (Fin N × Fin (t (M N) - t N)) :=
    Fintype.equivOfCardEq (by
      simp only [Fintype.card_fin, Fintype.card_sum, Fintype.card_prod]
      exact hfree_card)
  have hcardH :
      Fintype.card (Fin N) = Fintype.card { h : Fin (M N) // h ∉ tPigeonUsedHoles (κ (M N)) } := by
    have hc : (Finset.univ \ tPigeonUsedHoles (κ (M N))).card = N := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        hκu]
      omega
    rw [Fintype.card_fin, Fintype.card_subtype,
      show (Finset.univ.filter fun h : Fin (M N) ↦ h ∉ tPigeonUsedHoles (κ (M N))) =
        Finset.univ \ tPigeonUsedHoles (κ (M N)) by ext h; simp, hc]
  let eHole : Fin N ≃ { h : Fin (M N) // h ∉ tPigeonUsedHoles (κ (M N)) } :=
    Fintype.equivOfCardEq hcardH
  let mapSym : Option (Fin N) → Option (Fin (M N)) := Option.map fun h ↦ (eHole h).val
  have hmapSym_inj : Function.Injective mapSym :=
    Option.map_injective (Subtype.val_injective.comp eHole.injective)
  let fallback : (tPigeonInst N (t N)).Sol := Sum.inl ⟨0, by omega⟩
  -- Locate the `eFree`-image of a free coordinate `i'`.
  let freeTag (i' : Fin ((t (M N) - 1) * M N + 1)) (hfree : κ (M N) i' = none) :
      Fin ((t N - 1) * N + 1) ⊕ (Fin N × Fin (t (M N) - t N)) :=
    eFree ((PartialAssignment.freeCoordEquiv (κ (M N))).symm ⟨i', hfree⟩)
  let pr :
      PseudoReduction (tPigeonInst N (t N)) ((tPigeonInst (M N) (t (M N))).restrict (κ (M N))) :=
    { f := fun j ↦
        match eFree j with
        | .inl i => QueryTree.queryCoord i mapSym
        | .inr ⟨h, _⟩ => .leaf (some (eHole h).val)
      g := fun o ↦ QueryTree.leaf <|
        match o with
        | .inl i' =>
          if hfree : κ (M N) i' = none then
            match freeTag i' hfree with
            | .inl i => Sum.inl i
            | .inr _ => fallback
          else fallback
        | .inr ⟨f, hinj⟩ =>
          let S : Finset (Fin (t (M N))) := Finset.univ.filter fun a ↦
            ∃ (hfree : κ (M N) (f a) = none), (freeTag (f a) hfree).isLeft
          if hS : t N ≤ S.card then
            let T := (Finset.exists_subset_card_eq hS).choose
            have hTsub : T ⊆ S := (Finset.exists_subset_card_eq hS).choose_spec.1
            have hTcard : T.card = t N := (Finset.exists_subset_card_eq hS).choose_spec.2
            let eT : Fin (t N) ≃ T :=
              Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, hTcard])
            let toReal : Fin (t N) → Fin ((t N - 1) * N + 1) := fun c ↦
              have ha := (Finset.mem_filter.mp (hTsub (eT c).property)).2
              match freeTag (f (eT c).val) ha.choose with
              | .inl i => i
              | .inr _ => ⟨0, by omega⟩
            Sum.inr ⟨toReal, fun c₁ c₂ hEq ↦ by
              have ha₁ := (Finset.mem_filter.mp (hTsub (eT c₁).property)).2
              have ha₂ := (Finset.mem_filter.mp (hTsub (eT c₂).property)).2
              dsimp only [toReal] at hEq
              cases h1 : freeTag (f (eT c₁).val) ha₁.choose with
              | inr p =>
                have hl := ha₁.choose_spec
                rw [h1] at hl; simp at hl
              | inl i₁ =>
                cases h2 : freeTag (f (eT c₂).val) ha₂.choose with
                | inr p =>
                  have hl := ha₂.choose_spec
                  rw [h2] at hl; simp at hl
                | inl i₂ =>
                  rw [h1, h2] at hEq
                  dsimp only at hEq
                  subst hEq
                  have htag_eq :
                      freeTag (f (eT c₁).val) ha₁.choose = freeTag (f (eT c₂).val) ha₂.choose :=
                    h1.trans h2.symm
                  have hsub :=
                    (PartialAssignment.freeCoordEquiv (κ (M N))).symm.injective
                      (eFree.injective htag_eq)
                  exact eT.injective (Subtype.ext (hinj (congrArg Subtype.val hsub)))⟩
          else fallback }
  have hy_free : ∀ (x : (tPigeonInst N (t N)).Input) (i' : Fin ((t (M N) - 1) * M N + 1))
      (hfree : κ (M N) i' = none),
      PartialAssignment.subst (κ (M N)) (pr.evalF x) i' =
        match freeTag i' hfree with
        | .inl i => mapSym (x i)
        | .inr ⟨h, _⟩ => some (eHole h).val := by
    intro x i' hfree
    rw [PartialAssignment.subst_of_none (κ (M N)) _ hfree]
    rw [PseudoReduction.evalF_apply]
    dsimp only [pr, freeTag]
    cases eFree ((PartialAssignment.freeCoordEquiv (κ (M N))).symm ⟨i', hfree⟩) with
    | inl i => simp
    | inr p => simp
  refine ⟨pr, ?_, ?_, ?_⟩
  · -- MapsDomain: `tPigeonHard N (t N)` maps into `restrictDomain (tPigeonHard (M N) _) (κ (M N))`.
    intro x hx
    change PartialAssignment.subst (κ (M N)) (pr.evalF x) ∈ tPigeonHard (M N) (t (M N))
    let y := PartialAssignment.subst (κ (M N)) (pr.evalF x)
    constructor
    · obtain ⟨i₀, hi₀, huniq₀⟩ := hx.1
      let i₀' := (PartialAssignment.freeCoordEquiv (κ (M N)) (eFree.symm (Sum.inl i₀))).val
      have hi₀'_free : κ (M N) i₀' = none :=
        (PartialAssignment.freeCoordEquiv (κ (M N)) (eFree.symm (Sum.inl i₀))).property
      have htag₀ : freeTag i₀' hi₀'_free = Sum.inl i₀ := by
        simp [freeTag, i₀']
      refine ⟨i₀', ?_, fun j' hj' ↦ ?_⟩
      · change y i₀' = none
        rw [show y i₀' = PartialAssignment.subst (κ (M N)) (pr.evalF x) i₀' from rfl,
          hy_free x i₀' hi₀'_free, htag₀]
        simp [mapSym, hi₀]
      · cases hfree : κ (M N) j' with
        | some a =>
          change PartialAssignment.subst (κ (M N)) (pr.evalF x) j' = none at hj'
          rw [PartialAssignment.subst_of_some _ _ hfree] at hj'
          exact False.elim (hκp.1 j' (hj' ▸ hfree))
        | none =>
          change PartialAssignment.subst (κ (M N)) (pr.evalF x) j' = none at hj'
          rw [hy_free x j' hfree] at hj'
          cases htag : freeTag j' hfree with
          | inr p => simp [htag] at hj'
          | inl i =>
            simp only [htag] at hj'
            have hxi : x i = none := by
              cases hv : x i
              · rfl
              · simp [mapSym, hv] at hj'
            have hi_eq : i = i₀ := huniq₀ i hxi
            subst hi_eq
            have hsub : (⟨j', hfree⟩ : { i // κ (M N) i = none }) =
                PartialAssignment.freeCoordEquiv (κ (M N)) (eFree.symm (Sum.inl i)) := by
              have := eFree.injective (htag.trans (eFree.apply_symm_apply (Sum.inl i)).symm)
              exact ((PartialAssignment.freeCoordEquiv (κ (M N))).symm.injective
                (this.trans ((PartialAssignment.freeCoordEquiv (κ (M N))).symm_apply_apply _).symm))
            exact congrArg Subtype.val hsub
    · intro h'
      by_cases hh' : h' ∈ tPigeonUsedHoles (κ (M N))
      · have hEq : tPigeonFiberInput y h' = tPigeonFiber (κ (M N)) h' := by
          ext i'
          rw [mem_tPigeonFiberInput_iff, mem_tPigeonFiber_iff]
          cases hκi : κ (M N) i' with
          | some a =>
            change PartialAssignment.subst (κ (M N)) (pr.evalF x) i' = some h' ↔ _
            rw [PartialAssignment.subst_of_some _ _ hκi]
            simp
          | none =>
            change PartialAssignment.subst (κ (M N)) (pr.evalF x) i' = some h' ↔ _
            rw [hy_free x i' hκi]
            simp only [reduceCtorEq, iff_false]
            cases htag : freeTag i' hκi with
            | inr p =>
              intro hEq'
              exact (eHole p.1).property (Option.some.inj hEq' ▸ hh')
            | inl i =>
              cases hv : x i with
              | none => simp [mapSym, hv]
              | some h0 =>
                simp only [mapSym, hv, Option.map_some, Option.some.injEq]
                intro hEq'
                exact (eHole h0).property (hEq' ▸ hh')
        rw [hEq, tPigeonFullGroup_fiber_card hκp hh']
      · let h := eHole.symm ⟨h', hh'⟩
        have hh'_eq : (eHole h).val = h' := congrArg Subtype.val (eHole.apply_symm_apply ⟨h', hh'⟩)
        let toCoord : Fin ((t N - 1) * N + 1) ⊕ (Fin N × Fin (t (M N) - t N)) →
            Fin ((t (M N) - 1) * M N + 1) := fun s ↦
          (PartialAssignment.freeCoordEquiv (κ (M N)) (eFree.symm s)).val
        have htoCoord_inj : Function.Injective toCoord :=
          Subtype.val_injective.comp
            ((PartialAssignment.freeCoordEquiv (κ (M N))).injective.comp eFree.symm.injective)
        let A : Finset (Fin ((t (M N) - 1) * M N + 1)) :=
          (tPigeonFiberInput x h).image fun i ↦ toCoord (Sum.inl i)
        let B : Finset (Fin ((t (M N) - 1) * M N + 1)) :=
          Finset.univ.image fun r : Fin (t (M N) - t N) ↦ toCoord (Sum.inr (h, r))
        have hdisj : Disjoint A B := by
          rw [Finset.disjoint_left]
          intro i' h1 h2
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨r, _, hEq'⟩ := Finset.mem_image.mp h2
          have := htoCoord_inj hEq'
          cases this
        have hEq : tPigeonFiberInput y h' = A ∪ B := by
          ext i'
          simp only [mem_tPigeonFiberInput_iff, Finset.mem_union, A, B, Finset.mem_image,
            Finset.mem_univ, true_and]
          cases hκi : κ (M N) i' with
          | some a =>
            change PartialAssignment.subst (κ (M N)) (pr.evalF x) i' = some h' ↔ _
            rw [PartialAssignment.subst_of_some _ _ hκi]
            constructor
            · intro h1
              exact False.elim (hh' (mem_tPigeonUsedHoles_iff.mpr ⟨i', h1 ▸ hκi⟩))
            · rintro (⟨i, _, hEq'⟩ | ⟨r, hEq'⟩)
              · have := (PartialAssignment.freeCoordEquiv (κ (M N))
                  (eFree.symm (Sum.inl i))).property
                rw [show (PartialAssignment.freeCoordEquiv (κ (M N))
                  (eFree.symm (Sum.inl i))).val = i' from hEq', hκi] at this
                cases this
              · have := (PartialAssignment.freeCoordEquiv (κ (M N))
                  (eFree.symm (Sum.inr (h, r)))).property
                rw [show (PartialAssignment.freeCoordEquiv (κ (M N))
                  (eFree.symm (Sum.inr (h, r)))).val = i' from hEq', hκi] at this
                cases this
          | none =>
            change PartialAssignment.subst (κ (M N)) (pr.evalF x) i' = some h' ↔ _
            rw [hy_free x i' hκi]
            have hback : ∀ s, toCoord s = i' ↔ freeTag i' hκi = s := fun s ↦ by
              constructor
              · intro hs
                have hsub :
                    PartialAssignment.freeCoordEquiv (κ (M N)) (eFree.symm s) = ⟨i', hκi⟩ :=
                  Subtype.ext hs
                simp [freeTag, ← hsub]
              · intro hs
                have hsub :
                    (PartialAssignment.freeCoordEquiv (κ (M N))).symm ⟨i', hκi⟩ = eFree.symm s := by
                  rw [← hs, Equiv.symm_apply_apply]
                have hsub2 := congrArg (PartialAssignment.freeCoordEquiv (κ (M N))) hsub
                rw [Equiv.apply_symm_apply] at hsub2
                exact congrArg Subtype.val hsub2.symm
            simp_rw [hback]
            cases htag : freeTag i' hκi with
            | inl i =>
              simp only [Sum.inl.injEq, reduceCtorEq, exists_false, or_false]
              constructor
              · intro hm
                cases hv : x i with
                | none => simp [mapSym, hv] at hm
                | some h0 =>
                  simp only [mapSym, hv, Option.map_some, Option.some.injEq] at hm
                  have hh0 : h0 = h := eHole.injective (Subtype.ext (hm.trans hh'_eq.symm))
                  exact ⟨i, hh0 ▸ hv, rfl⟩
              · rintro ⟨i₁, hi₁, rfl⟩
                simp [mapSym, hi₁, hh'_eq]
            | inr p =>
              rcases p with ⟨h0, r⟩
              simp only [reduceCtorEq, and_false, exists_false, false_or, Sum.inr.injEq,
                Prod.mk.injEq, Option.some.injEq]
              constructor
              · intro hm
                have hh0 : h0 = h := eHole.injective (Subtype.ext (hm.trans hh'_eq.symm))
                exact ⟨r, hh0, rfl⟩
              · rintro ⟨r₁, rfl, _⟩
                exact hh'_eq
        rw [hEq, Finset.card_union_of_disjoint hdisj]
        dsimp only [A, B]
        rw [Finset.card_image_of_injective _ (fun i₁ i₂ h ↦ Sum.inl.inj (htoCoord_inj h)),
          Finset.card_image_of_injective _
            (fun r₁ r₂ hEq' ↦ (Prod.mk.inj (Sum.inr.inj (htoCoord_inj hEq'))).2),
          hx.2 h, Finset.card_univ, Fintype.card_fin]
        omega
  · -- SucceedsOn
    intro x _ o ho
    let y := PartialAssignment.subst (κ (M N)) (pr.evalF x)
    cases o with
    | inl i' =>
      change y i' = none at ho
      cases hfree : κ (M N) i' with
      | some a =>
        change PartialAssignment.subst (κ (M N)) (pr.evalF x) i' = none at ho
        rw [PartialAssignment.subst_of_some _ _ hfree] at ho
        exact False.elim (hκp.1 i' (ho ▸ hfree))
      | none =>
        change PartialAssignment.subst (κ (M N)) (pr.evalF x) i' = none at ho
        rw [hy_free x i' hfree] at ho
        cases htag : freeTag i' hfree with
        | inr p => simp [htag] at ho
        | inl i =>
          simp only [htag] at ho
          have hxi : x i = none := by
            cases hv : x i
            · rfl
            · simp [mapSym, hv] at ho
          rw [PseudoReduction.evalG_apply]
          dsimp only [pr]
          rw [QueryTree.eval_leaf]
          simp only [hfree, ↓reduceDIte, htag]
          exact hxi
    | inr p =>
      rcases p with ⟨f, hinj⟩
      change ∀ a b : Fin (t (M N)), y (f a) = y (f b) at ho
      let S : Finset (Fin (t (M N))) := Finset.univ.filter fun a ↦
        ∃ (hfree : κ (M N) (f a) = none), (freeTag (f a) hfree).isLeft
      have hS : t N ≤ S.card := by
        have htMpos : 0 < t (M N) := by omega
        cases hv : y (f ⟨0, htMpos⟩) with
        | none =>
          have hSeq : S = Finset.univ := by
            ext a
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            have ha : y (f a) = none := (ho a ⟨0, htMpos⟩).trans hv
            have hfree : κ (M N) (f a) = none := by
              cases hκi : κ (M N) (f a) with
              | none => rfl
              | some v =>
                change PartialAssignment.subst (κ (M N)) (pr.evalF x) (f a) = none at ha
                rw [PartialAssignment.subst_of_some _ _ hκi] at ha
                exact False.elim (hκp.1 (f a) (ha ▸ hκi))
            refine ⟨hfree, ?_⟩
            change PartialAssignment.subst (κ (M N)) (pr.evalF x) (f a) = none at ha
            rw [hy_free x (f a) hfree] at ha
            cases htag : freeTag (f a) hfree with
            | inl _ => simp
            | inr _ => simp [htag] at ha
          rw [hSeq, Finset.card_univ, Fintype.card_fin]
          exact htNM
        | some h' =>
          by_cases hh' : h' ∈ tPigeonUsedHoles (κ (M N))
          · exfalso
            have hsub : (Finset.univ : Finset (Fin (t (M N)))).image f ⊆
                tPigeonFiber (κ (M N)) h' := by
              intro i' hi'
              obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hi'
              have ha : y (f a) = some h' := (ho a ⟨0, htMpos⟩).trans hv
              rw [mem_tPigeonFiber_iff]
              cases hfree : κ (M N) (f a) with
              | some v =>
                change PartialAssignment.subst (κ (M N)) (pr.evalF x) (f a) = some h' at ha
                rw [PartialAssignment.subst_of_some _ _ hfree] at ha
                rw [ha]
              | none =>
                change PartialAssignment.subst (κ (M N)) (pr.evalF x) (f a) = some h' at ha
                rw [hy_free x (f a) hfree] at ha
                cases htag : freeTag (f a) hfree with
                | inr q' =>
                  simp only [htag, Option.some.injEq] at ha
                  exact False.elim ((eHole q'.1).property (ha ▸ hh'))
                | inl i =>
                  simp only [htag] at ha
                  cases hxi : x i with
                  | none => simp [mapSym, hxi] at ha
                  | some h0 =>
                    simp only [mapSym, hxi, Option.map_some, Option.some.injEq] at ha
                    exact False.elim ((eHole h0).property (ha ▸ hh'))
            have hc := Finset.card_le_card hsub
            rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin,
              tPigeonFullGroup_fiber_card hκp hh'] at hc
            omega
          · let h := eHole.symm ⟨h', hh'⟩
            let D : Finset (Fin (t (M N))) := Finset.univ.filter fun a ↦
              ¬ ∃ (hfree : κ (M N) (f a) = none), (freeTag (f a) hfree).isLeft
            have hSD : S.card + D.card = t (M N) := by
              have := Finset.card_filter_add_card_filter_not
                (s := (Finset.univ : Finset (Fin (t (M N)))))
                (p := fun a ↦ ∃ (hfree : κ (M N) (f a) = none), (freeTag (f a) hfree).isLeft)
              simpa [S, D, Fintype.card_fin] using this
            have hD_le : D.card ≤ t (M N) - t N := by
              have hD_ex : ∀ a ∈ D, ∃ (hfree : κ (M N) (f a) = none) (r : Fin (t (M N) - t N)),
                  freeTag (f a) hfree = Sum.inr (h, r) := fun a haD ↦ by
                have ha : y (f a) = some h' := (ho a ⟨0, htMpos⟩).trans hv
                have hfree : κ (M N) (f a) = none := by
                  cases hκi : κ (M N) (f a) with
                  | none => rfl
                  | some v =>
                    change PartialAssignment.subst (κ (M N)) (pr.evalF x) (f a) = some h' at ha
                    rw [PartialAssignment.subst_of_some _ _ hκi] at ha
                    exact False.elim (hh' (mem_tPigeonUsedHoles_iff.mpr ⟨f a, ha ▸ hκi⟩))
                have hnot := (Finset.mem_filter.mp haD).2
                change PartialAssignment.subst (κ (M N)) (pr.evalF x) (f a) = some h' at ha
                rw [hy_free x (f a) hfree] at ha
                cases htag : freeTag (f a) hfree with
                | inl _ => exact False.elim (hnot ⟨hfree, by simp [htag]⟩)
                | inr q' =>
                  rcases q' with ⟨h0, r⟩
                  simp only [htag, Option.some.injEq] at ha
                  have hh0 : h0 = h := eHole.injective (Subtype.ext
                    (ha.trans (congrArg Subtype.val (eHole.apply_symm_apply ⟨h', hh'⟩)).symm))
                  exact ⟨hfree, r, by rw [htag, hh0]⟩
              let gD : D → Fin (t (M N) - t N) :=
                fun a ↦ (hD_ex a.val a.property).choose_spec.choose
              have hgD_inj : Function.Injective gD := fun a₁ a₂ hEq ↦ by
                have h1 := (hD_ex a₁.val a₁.property).choose_spec.choose_spec
                have h2 := (hD_ex a₂.val a₂.property).choose_spec.choose_spec
                dsimp only [gD] at hEq
                rw [hEq] at h1
                have hsub := (PartialAssignment.freeCoordEquiv (κ (M N))).symm.injective
                  (eFree.injective (h1.trans h2.symm))
                exact Subtype.ext (hinj (congrArg Subtype.val hsub))
              have hcard_le := Fintype.card_le_of_injective gD hgD_inj
              simpa [Fintype.card_coe, Fintype.card_fin] using hcard_le
            omega
      rw [PseudoReduction.evalG_apply]
      dsimp only [pr]
      rw [QueryTree.eval_leaf]
      simp only [show (Finset.univ.filter fun a : Fin (t (M N)) ↦
          ∃ (hfree : κ (M N) (f a) = none), (freeTag (f a) hfree).isLeft) = S from rfl,
        hS, ↓reduceDIte]
      intro c₁ c₂
      let T := (Finset.exists_subset_card_eq hS).choose
      have hTsub : T ⊆ S := (Finset.exists_subset_card_eq hS).choose_spec.1
      have hTcard : T.card = t N := (Finset.exists_subset_card_eq hS).choose_spec.2
      let eT : Fin (t N) ≃ T :=
        Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, hTcard])
      have ha₁ := (Finset.mem_filter.mp (hTsub (eT c₁).property)).2
      have ha₂ := (Finset.mem_filter.mp (hTsub (eT c₂).property)).2
      have heq12 : y (f (eT c₁).val) = y (f (eT c₂).val) := ho (eT c₁).val (eT c₂).val
      change PartialAssignment.subst (κ (M N)) (pr.evalF x) (f (eT c₁).val) =
          PartialAssignment.subst (κ (M N)) (pr.evalF x) (f (eT c₂).val) at heq12
      rw [hy_free x (f (eT c₁).val) ha₁.choose, hy_free x (f (eT c₂).val) ha₂.choose] at heq12
      cases h1 : freeTag (f (eT c₁).val) ha₁.choose with
      | inr _ => have hl := ha₁.choose_spec; rw [h1] at hl; simp at hl
      | inl i₁ =>
        cases h2 : freeTag (f (eT c₂).val) ha₂.choose with
        | inr _ => have hl := ha₂.choose_spec; rw [h2] at hl; simp at hl
        | inl i₂ =>
          simp only [h1, h2] at heq12
          exact hmapSym_inj heq12
  · rw [PseudoReduction.complexity_le_iff]
    refine ⟨?_, le_max_right _ _⟩
    refine le_trans ?_ (le_max_left 1 (Nat.log 2 (M N)))
    rw [PseudoReduction.depth_le_iff]
    refine ⟨fun j ↦ ?_, fun _ ↦ by simp [pr]⟩
    dsimp only [pr]
    cases eFree j with
    | inl i => exact QueryTree.depth_queryCoord_le i mapSym
    | inr _ => simp

/-! ### Asymptotics and Headline Theorems for `t-PPP` (`t-Pigeon`) -/

/-- For any `c ≥ 1` and `α > 0`, `c^{√(log₂ N)} / N^α → 0` as `N → ∞`. -/
theorem tendsto_const_rpow_sqrt_log_div_rpow_zero {c α : ℝ} (hc : 1 ≤ c) (hα : 0 < α) :
    Tendsto (fun N : ℕ ↦ c ^ (Real.sqrt (Nat.log 2 N : ℝ)) / (N : ℝ) ^ α) atTop (nhds 0) := by
  have hcpos : 0 < c := by linarith
  have hlogc_nn : 0 ≤ Real.log c := Real.log_nonneg hc
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let K : ℝ := Real.log c / Real.sqrt (Real.log 2)
  have hK_nn : 0 ≤ K := by positivity
  have hbound_exp :
      ∀ᶠ N : ℕ in atTop,
        c ^ (Real.sqrt (Nat.log 2 N : ℝ)) / (N : ℝ) ^ α ≤
          Real.exp (-(α / 2) * Real.log (N : ℝ)) := by
    have hlog_atTop : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hev := hlog_atTop.eventually (Filter.eventually_ge_atTop ((2 * K / α) ^ 2 + 1))
    filter_upwards [eventually_ge_atTop 2, hev] with N hN hlogN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have h2pow : ((2 : ℝ) ^ (Nat.log 2 N)) ≤ (N : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have hlog_le : (Nat.log 2 N : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
      have h := Real.log_le_log (by positivity) h2pow
      rwa [Real.log_pow] at h
    have hsqrt_le :
        Real.sqrt (Nat.log 2 N : ℝ) ≤ Real.sqrt (Real.log (N : ℝ)) / Real.sqrt (Real.log 2) := by
      rw [← Real.sqrt_div hlogN_pos.le]
      exact Real.sqrt_le_sqrt ((le_div_iff₀ hlog2_pos).mpr hlog_le)
    have hKsqrt : K * Real.sqrt (Real.log (N : ℝ)) ≤ (α / 2) * Real.log (N : ℝ) := by
      have h1 : 2 * K / α ≤ Real.sqrt (Real.log (N : ℝ)) := by
        rw [Real.le_sqrt (by positivity) hlogN_pos.le]
        linarith
      have h2 : K ≤ (α / 2) * Real.sqrt (Real.log (N : ℝ)) := by
        have := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ α / 2 by positivity)
        have hEq : (α / 2) * (2 * K / α) = K := by field_simp [hα.ne']
        linarith
      calc
        K * Real.sqrt (Real.log (N : ℝ))
            ≤ ((α / 2) * Real.sqrt (Real.log (N : ℝ))) * Real.sqrt (Real.log (N : ℝ)) :=
              mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)
        _ = (α / 2) * (Real.sqrt (Real.log (N : ℝ)) * Real.sqrt (Real.log (N : ℝ))) := by ring
        _ = (α / 2) * Real.log (N : ℝ) := by rw [Real.mul_self_sqrt hlogN_pos.le]
    have hexp_le :
        Real.log c * Real.sqrt (Nat.log 2 N : ℝ) - α * Real.log (N : ℝ) ≤
          -(α / 2) * Real.log (N : ℝ) := by
      have hmul : Real.log c * Real.sqrt (Nat.log 2 N : ℝ) ≤ K * Real.sqrt (Real.log (N : ℝ)) := by
        calc
          Real.log c * Real.sqrt (Nat.log 2 N : ℝ)
              ≤ Real.log c * (Real.sqrt (Real.log (N : ℝ)) / Real.sqrt (Real.log 2)) :=
                mul_le_mul_of_nonneg_left hsqrt_le hlogc_nn
          _ = K * Real.sqrt (Real.log (N : ℝ)) := by simp only [K]; ring
      linarith
    rw [Real.rpow_def_of_pos hcpos, Real.rpow_def_of_pos hNpos, ← Real.exp_sub]
    have hcomm : Real.log (N : ℝ) * α = α * Real.log (N : ℝ) := mul_comm _ _
    rw [hcomm]
    exact Real.exp_le_exp.mpr hexp_le
  have hlim : Tendsto (fun N : ℕ ↦ Real.exp (-(α / 2) * Real.log (N : ℝ))) atTop (nhds 0) := by
    have hlog_atTop : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hneg : Tendsto (fun N : ℕ ↦ -(α / 2) * Real.log (N : ℝ)) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by linarith) hlog_atTop
    exact Real.tendsto_exp_atBot.comp hneg
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop 1, hbound_exp] with N hN hle
  rw [Real.norm_of_nonneg (by positivity)]
  exact hle

/-- Asymptotic ratio convergence for `t-Pigeon` (`t N ≤ √(log₂ N)` and `δ = 1/3`,
`arxiv_1.tex:903-906`). -/
theorem tPigeon_ratio_tendsto_zero {t r : ℕ → ℕ} (ht2 : ∀ N, 2 ≤ t N) (hr : IsPolyLog r)
    (hsqrt : ∀ᶠ N : ℕ in atTop, (t N : ℝ) ≤ Real.sqrt (Nat.log 2 N : ℝ)) :
    Tendsto (fun N : ℕ ↦
      (((r N : ℝ) * (2 * Real.exp 1) ^ (t N - 1) * (tPigeonG t N : ℝ) ^ (t N)) /
        ((N - tPigeonG t N - r N + 1 : ℕ) : ℝ)) *
        (N : ℝ) ^ ((1 : ℝ) / 3)) atTop (nhds 0) := by
  have h1 : Tendsto (fun N : ℕ ↦ (r N : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 6)) atTop (nhds 0) :=
    hr.div_rpow_tendsto_zero (by norm_num)
  have h2 : Tendsto (fun N : ℕ ↦
      (2 * Real.exp 1) ^ (Real.sqrt (Nat.log 2 N : ℝ)) / (N : ℝ) ^ ((1 : ℝ) / 4)) atTop (nhds 0) :=
    tendsto_const_rpow_sqrt_log_div_rpow_zero
      (by have := Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1); linarith) (by norm_num)
  have hprod :
      Tendsto (fun N : ℕ ↦
        2 * ((r N : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 6)) *
          ((2 * Real.exp 1) ^ (Real.sqrt (Nat.log 2 N : ℝ)) / (N : ℝ) ^ ((1 : ℝ) / 4)))
        atTop (nhds 0) := by
    simpa using ((h1.const_mul (2 : ℝ)).mul h2)
  have hr_small : ∀ᶠ N : ℕ in atTop, (r N : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 6) < 1 / 4 :=
    h1.eventually (gt_mem_nhds (by norm_num))
  have hs_small : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (-((3 : ℝ) / 4)) < 1 / 4 :=
    ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp
      tendsto_natCast_atTop_atTop).eventually (gt_mem_nhds (by norm_num))
  refine squeeze_zero_norm' ?_ hprod
  filter_upwards [eventually_ge_atTop 16, hsqrt, hr_small, hs_small] with N hN htN hrN hsN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have htpos : (0 : ℝ) < (t N : ℝ) := by have := ht2 N; positivity
  set s := tPigeonG t N
  have hs_le : (s : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / (4 * (t N : ℝ))) := Nat.floor_le (by positivity)
  have hst_le : (s : ℝ) ^ (t N) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := by
    calc
      (s : ℝ) ^ (t N) ≤ ((N : ℝ) ^ ((1 : ℝ) / (4 * (t N : ℝ)))) ^ (t N) :=
        pow_le_pow_left₀ (Nat.cast_nonneg s) hs_le (t N)
      _ = (N : ℝ) ^ ((1 : ℝ) / 4) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
        congr 1
        field_simp [htpos.ne']
  have hbase_ge1 : (1 : ℝ) ≤ 2 * Real.exp 1 := by
    have := Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1); linarith
  have hexp_le :
      (2 * Real.exp 1) ^ (t N - 1) ≤ (2 * Real.exp 1) ^ (Real.sqrt (Nat.log 2 N : ℝ)) := by
    rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le hbase_ge1 ?_
    have : ((t N - 1 : ℕ) : ℝ) ≤ (t N : ℝ) := by exact_mod_cast Nat.sub_le (t N) 1
    exact this.trans htN
  have hs_le_quarter : (s : ℝ) ≤ (N : ℝ) / 4 := by
    have hexp : (1 : ℝ) / (4 * (t N : ℝ)) ≤ (1 : ℝ) / 4 := by
      refine one_div_le_one_div_of_le (by norm_num) ?_
      have : (1 : ℝ) ≤ (t N : ℝ) := by have := ht2 N; exact_mod_cast (by omega : 1 ≤ t N)
      linarith
    have h1' : (s : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) :=
      hs_le.trans (Real.rpow_le_rpow_of_exponent_le hNge1 hexp)
    have hmul : (N : ℝ) ^ ((1 : ℝ) / 4) / (N : ℝ) = (N : ℝ) ^ (-((3 : ℝ) / 4)) := by
      rw [Real.rpow_neg hNpos.le, ← one_div]
      have hadd : (N : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((3 : ℝ) / 4) = (N : ℝ) := by
        rw [← Real.rpow_add hNpos]; norm_num
      have h34 : (N : ℝ) ^ ((3 : ℝ) / 4) ≠ 0 := (Real.rpow_pos_of_pos hNpos _).ne'
      field_simp [hNpos.ne', h34]
      linarith
    have hlt : (N : ℝ) ^ ((1 : ℝ) / 4) / (N : ℝ) < 1 / 4 := by rwa [hmul]
    have := (div_lt_iff₀ hNpos).mp hlt
    linarith
  have hr_le_quarter : (r N : ℝ) ≤ (N : ℝ) / 4 := by
    have hpow_pos : 0 < (N : ℝ) ^ ((1 : ℝ) / 6) := by positivity
    have hlt : (r N : ℝ) < (1 / 4) * (N : ℝ) ^ ((1 : ℝ) / 6) := (div_lt_iff₀ hpow_pos).mp hrN
    have hle1 : (N : ℝ) ^ ((1 : ℝ) / 6) ≤ (N : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hNge1 (by norm_num : (1 : ℝ) / 6 ≤ 1)
    linarith
  have hsr_le : s + r N ≤ N := by
    have hR : (s : ℝ) + (r N : ℝ) ≤ (N : ℝ) := by linarith
    exact_mod_cast hR
  have hden_ge : (N : ℝ) / 2 ≤ ((N - s - r N + 1 : ℕ) : ℝ) := by
    have hcast : ((N - s - r N + 1 : ℕ) : ℝ) = (N : ℝ) - (s : ℝ) - (r N : ℝ) + 1 := by
      rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    linarith
  have hden_pos : (0 : ℝ) < ((N - s - r N + 1 : ℕ) : ℝ) := by linarith
  have hN2_pos : (0 : ℝ) < (N : ℝ) / 2 := by positivity
  rw [Real.norm_of_nonneg (by positivity)]
  calc
    (((r N : ℝ) * (2 * Real.exp 1) ^ (t N - 1) * (s : ℝ) ^ (t N)) /
        ((N - s - r N + 1 : ℕ) : ℝ)) * (N : ℝ) ^ ((1 : ℝ) / 3)
        ≤ (((r N : ℝ) * (2 * Real.exp 1) ^ (Real.sqrt (Nat.log 2 N : ℝ)) *
            (N : ℝ) ^ ((1 : ℝ) / 4)) / ((N : ℝ) / 2)) * (N : ℝ) ^ ((1 : ℝ) / 3) := by
          gcongr
    _ = 2 * ((r N : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 6)) *
          ((2 * Real.exp 1) ^ (Real.sqrt (Nat.log 2 N : ℝ)) / (N : ℝ) ^ ((1 : ℝ) / 4)) := by
          have hexp :
              (N : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 3) *
                (N : ℝ) ^ ((1 : ℝ) / 6) * (N : ℝ) ^ ((1 : ℝ) / 4) = (N : ℝ) := by
            rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
            norm_num
          have h16 : (N : ℝ) ^ ((1 : ℝ) / 6) ≠ 0 := (Real.rpow_pos_of_pos hNpos _).ne'
          have h14 : (N : ℝ) ^ ((1 : ℝ) / 4) ≠ 0 := (Real.rpow_pos_of_pos hNpos _).ne'
          field_simp [hNpos.ne', h16, h14]
          calc
            (r N : ℝ) * ((N : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 * (N : ℝ) ^ ((1 : ℝ) / 3) *
                (N : ℝ) ^ ((1 : ℝ) / 6)
                = (r N : ℝ) * ((N : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 3) *
                    (N : ℝ) ^ ((1 : ℝ) / 6) * (N : ℝ) ^ ((1 : ℝ) / 4)) := by ring
            _ = (r N : ℝ) * (N : ℝ) := by rw [hexp]

/-- Lifting for `t-Pigeon` under the assumption `t(N) ≤ √(log₂ N)` (`arxiv_1.tex:620-760`). -/
theorem tPigeon_no_randReducible_of_no_reducible_of_le_sqrt {t : ℕ → ℕ} {S : SearchProblem}
    (ht2 : ∀ N, 2 ≤ t N) (hmono : Monotone t) (htpoly : IsPolyLog t)
    (hsqrt : ∀ᶠ N : ℕ in atTop, (t N : ℝ) ≤ Real.sqrt (Nat.log 2 N : ℝ))
    (hS : S.InTFNP) (hNoRed : ¬ Reducible (tPigeonProblem t) S) :
    ¬ RandReducible (tPigeonProblem t) S := by
  have hT_tfnp : (tPigeonProblem t).InTFNP := tPigeonProblem_inTFNP ht2 htpoly
  have hNoHard : ¬ ReducibleFrom (tPigeonProblem t) (fun N ↦ tPigeonHard N (t N)) S := by
    intro hred
    apply hNoRed
    refine (reducibleFrom_iff_of_dense_subset hT_tfnp hS
      (fun _ _ _ ↦ Set.mem_univ _) fun p _ ↦ ?_).mp hred
    refine ⟨1, fun N hN ρ hnw _ _ ↦ ?_⟩
    exact tPigeon_exists_hard_extends ((tPigeon_not_isWitnessing_iff hN (ht2 N) ρ).mp hnw)
  have hNoRandHard :
      ¬ RandReducibleFrom (tPigeonProblem t) (fun N ↦ tPigeonHard N (t N)) S := by
    refine no_randReducible_of_no_reducible hT_tfnp hS hNoHard fun p hp ↦ ?_
    let r : ℕ → ℕ := fun N ↦ max (p N) 1
    have hr : IsPolyLog r := hp.max (isPolyLog_const 1)
    let η : ℕ → ℝ := fun N ↦
      ((r N : ℝ) * (2 * Real.exp 1) ^ (t N - 1) * (tPigeonG t N : ℝ) ^ (t N)) /
        ((N - tPigeonG t N - r N + 1 : ℕ) : ℝ)
    have hη_lim : Tendsto (fun N : ℕ ↦ η N * (N : ℝ) ^ ((1 : ℝ) / 3)) atTop (nhds 0) :=
      tPigeon_ratio_tendsto_zero ht2 hr hsqrt
    have hη_lt1 : ∀ᶠ N : ℕ in atTop, η N < 1 := by
      have hev := hη_lim.eventually (gt_mem_nhds zero_lt_one)
      filter_upwards [eventually_ge_atTop 1, hev] with N hN hlt
      have hge1 : (1 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 3) :=
        Real.one_le_rpow (by exact_mod_cast hN) (by norm_num)
      have hη_nn : 0 ≤ η N := by positivity
      nlinarith
    -- Show `r N + 1 ≤ tPigeonG t N` eventually: `(r N + 2)^{4 t N} ≤ N` via `log₂`.
    have hrs_ev : ∀ᶠ N : ℕ in atTop, r N + 1 ≤ tPigeonG t N := by
      obtain ⟨C, c, hrC⟩ := hr
      have hlog_div :
          Tendsto (fun N : ℕ ↦
            ((4 * (Nat.log 2 (r N + 2) + 1) : ℕ) : ℝ) * Real.sqrt (Nat.log 2 N : ℝ) /
              (Nat.log 2 N : ℝ)) atTop (nhds 0) := by
        -- `Nat.log 2 (r N + 2) + 1 ≤ C' * (Nat.log 2 (Nat.log 2 N + 1) + 1)` — even simpler:
        -- `(r N + 2 : ℝ) ≤ (N : ℝ)^(1 / (8 * √(log₂ N)))` because `r N + 2 = O((log N)^c)`
        -- and `log₂ (r N + 2) ≤ (c + 1) * log₂ (log₂ N + 2) + log₂ (C + 2) = o(√(log₂ N))`!
        have hloglog :
            Tendsto (fun N : ℕ ↦
              (Real.log ((Nat.log 2 N : ℝ) + 2)) / Real.sqrt (Nat.log 2 N : ℝ)) atTop (nhds 0) := by
          have hlog_div_rpow :
              Tendsto (fun x : ℝ ↦ Real.log x / x ^ ((1 : ℝ) / 2)) atTop (nhds 0) := by
            have := isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)
            exact this.tendsto_div_nhds_zero
          have hNlog : Tendsto (fun N : ℕ ↦ (Nat.log 2 N : ℝ) + 2) atTop atTop :=
            (tendsto_natCast_atTop_atTop.comp
              (Filter.tendsto_atTop_atTop.mpr fun b ↦
                ⟨2 ^ b, fun n hn ↦ by
                  have := Nat.log_mono_right (b := 2) hn
                  rwa [Nat.log_pow (by omega)] at this⟩)).atTop_add tendsto_const_nhds
          have hcomp := hlog_div_rpow.comp hNlog
          refine squeeze_zero_norm' (a := fun N : ℕ ↦
              2 * (Real.log ((Nat.log 2 N : ℝ) + 2) / ((Nat.log 2 N : ℝ) + 2) ^ ((1 : ℝ) / 2)))
            ?_ (by simpa [mul_zero] using hcomp.const_mul (2 : ℝ))
          filter_upwards [eventually_ge_atTop 16] with N hN
          have hlog4 : 4 ≤ Nat.log 2 N := by
            have h1 : 4 = Nat.log 2 16 := by decide
            rw [h1]
            exact Nat.log_mono_right hN
          have hxpos : (0 : ℝ) < (Nat.log 2 N : ℝ) := by exact_mod_cast (by omega : 0 < Nat.log 2 N)
          have hle2 : ((Nat.log 2 N : ℝ) + 2) ≤ 4 * (Nat.log 2 N : ℝ) := by
            have : (4 : ℝ) ≤ (Nat.log 2 N : ℝ) := by exact_mod_cast hlog4
            linarith
          have hsqrt2 : ((Nat.log 2 N : ℝ) + 2) ^ ((1 : ℝ) / 2) ≤
              2 * Real.sqrt (Nat.log 2 N : ℝ) := by
            rw [← Real.sqrt_eq_rpow]
            have hsq4 : Real.sqrt 4 = 2 := by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
            calc
              Real.sqrt ((Nat.log 2 N : ℝ) + 2) ≤ Real.sqrt (4 * (Nat.log 2 N : ℝ)) :=
                Real.sqrt_le_sqrt hle2
              _ = 2 * Real.sqrt (Nat.log 2 N : ℝ) := by
                rw [Real.sqrt_mul (by norm_num), hsq4]
          have hlog_nn : 0 ≤ Real.log ((Nat.log 2 N : ℝ) + 2) :=
            Real.log_nonneg (by linarith)
          rw [Real.norm_of_nonneg (by positivity)]
          have hsqpos : 0 < Real.sqrt (Nat.log 2 N : ℝ) := Real.sqrt_pos.mpr hxpos
          have hden2 : 0 < ((Nat.log 2 N : ℝ) + 2) ^ ((1 : ℝ) / 2) := by positivity
          rw [div_le_iff₀ hsqpos,
            show 2 * (Real.log ((Nat.log 2 N : ℝ) + 2) /
                ((Nat.log 2 N : ℝ) + 2) ^ ((1 : ℝ) / 2)) * Real.sqrt (Nat.log 2 N : ℝ) =
              (Real.log ((Nat.log 2 N : ℝ) + 2) * (2 * Real.sqrt (Nat.log 2 N : ℝ))) /
                ((Nat.log 2 N : ℝ) + 2) ^ ((1 : ℝ) / 2) by ring,
            le_div_iff₀ hden2]
          nlinarith
        have hconst :
            Tendsto (fun N : ℕ ↦ (1 : ℝ) / Real.sqrt (Nat.log 2 N : ℝ)) atTop (nhds 0) := by
          have hNlog : Tendsto (fun N : ℕ ↦ Real.sqrt (Nat.log 2 N : ℝ)) atTop atTop :=
            (Filter.tendsto_atTop_atTop.mpr fun b ↦
              ⟨b ^ 2, fun x hx ↦ by
                have hb : b ≤ Real.sqrt (max b 0 ^ 2) := by
                  rw [Real.sqrt_sq (le_max_right b 0)]; exact le_max_left b 0
                have hx' : max b 0 ^ 2 ≤ x := by
                  rcases le_or_gt 0 b with h0 | h0
                  · simpa [max_eq_left h0] using hx
                  · simp only [max_eq_right h0.le, sq, mul_zero]; exact le_trans (by positivity) hx
                exact hb.trans (Real.sqrt_le_sqrt hx')⟩).comp
              (tendsto_natCast_atTop_atTop.comp
                (Filter.tendsto_atTop_atTop.mpr fun b ↦
                  ⟨2 ^ b, fun n hn ↦ by
                    have := Nat.log_mono_right (b := 2) hn
                    rwa [Nat.log_pow (by omega)] at this⟩))
          exact tendsto_const_nhds.div_atTop hNlog
        let A : ℝ := 4 * ((c : ℝ) / Real.log 2)
        let B : ℝ := 4 * (Real.log ((C : ℝ) + 2) / Real.log 2 + 1)
        have hcomb :
            Tendsto (fun N : ℕ ↦
              A * (Real.log ((Nat.log 2 N : ℝ) + 2) / Real.sqrt (Nat.log 2 N : ℝ)) +
              B * ((1 : ℝ) / Real.sqrt (Nat.log 2 N : ℝ))) atTop (nhds 0) := by
          simpa using (hloglog.const_mul A).add (hconst.const_mul B)
        refine squeeze_zero_norm' ?_ hcomb
        filter_upwards [eventually_ge_atTop 4] with N hN
        have hlog2N : 2 ≤ Nat.log 2 N := by
          have h1 : 2 = Nat.log 2 4 := by decide
          rw [h1]
          exact Nat.log_mono_right hN
        have hlogN_pos : (0 : ℝ) < (Nat.log 2 N : ℝ) := by
          exact_mod_cast (by omega : 0 < Nat.log 2 N)
        have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
        have hr_le : ((r N + 2 : ℕ) : ℝ) ≤ ((C : ℝ) + 2) * ((Nat.log 2 N : ℝ) + 2) ^ c := by
          have h1 : (r N : ℝ) ≤ (C : ℝ) * ((Nat.log 2 N : ℝ) + 1) ^ c := by exact_mod_cast hrC N
          have h2 : (1 : ℝ) ≤ ((Nat.log 2 N : ℝ) + 2) ^ c :=
            one_le_pow₀ (by linarith)
          have h3 : ((Nat.log 2 N : ℝ) + 1) ^ c ≤ ((Nat.log 2 N : ℝ) + 2) ^ c :=
            pow_le_pow_left₀ (by positivity) (by linarith) c
          push_cast
          nlinarith
        have h2pow : ((2 : ℝ) ^ (Nat.log 2 (r N + 2))) ≤ ((r N + 2 : ℕ) : ℝ) := by
          exact_mod_cast Nat.pow_log_le_self 2 (by omega)
        have hlog_r :
            (Nat.log 2 (r N + 2) : ℝ) ≤
              (Real.log ((C : ℝ) + 2) + (c : ℝ) * Real.log ((Nat.log 2 N : ℝ) + 2)) /
                Real.log 2 := by
          rw [le_div_iff₀ hlog2_pos]
          have h1 := Real.log_le_log (by positivity) (h2pow.trans hr_le)
          rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow] at h1
          exact h1
        rw [Real.norm_of_nonneg (by positivity)]
        have hsqrt_pos : 0 < Real.sqrt (Nat.log 2 N : ℝ) := Real.sqrt_pos.mpr hlogN_pos
        have hdiv_eq :
            Real.sqrt (Nat.log 2 N : ℝ) / (Nat.log 2 N : ℝ) =
              1 / Real.sqrt (Nat.log 2 N : ℝ) := by
          rw [div_eq_div_iff hlogN_pos.ne' hsqrt_pos.ne', one_mul,
            Real.mul_self_sqrt hlogN_pos.le]
        rw [mul_div_assoc, hdiv_eq]
        have h4 :
            ((4 * (Nat.log 2 (r N + 2) + 1) : ℕ) : ℝ) ≤
              A * Real.log ((Nat.log 2 N : ℝ) + 2) + B := by
          push_cast
          simp only [A, B]
          have : 4 * (Nat.log 2 (r N + 2) : ℝ) ≤
              4 * ((Real.log ((C : ℝ) + 2) + (c : ℝ) * Real.log ((Nat.log 2 N : ℝ) + 2)) /
                Real.log 2) := by linarith
          have hlin :
              4 * ((Real.log ((C : ℝ) + 2) + (c : ℝ) * Real.log ((Nat.log 2 N : ℝ) + 2)) /
                  Real.log 2) + 4 =
                4 * ((c : ℝ) / Real.log 2) * Real.log ((Nat.log 2 N : ℝ) + 2) +
                  4 * (Real.log ((C : ℝ) + 2) / Real.log 2 + 1) := by ring
          linarith
        calc
          ((4 * (Nat.log 2 (r N + 2) + 1) : ℕ) : ℝ) * (1 / Real.sqrt (Nat.log 2 N : ℝ))
              ≤ (A * Real.log ((Nat.log 2 N : ℝ) + 2) + B) * (1 / Real.sqrt (Nat.log 2 N : ℝ)) :=
                mul_le_mul_of_nonneg_right h4 (by positivity)
          _ = A * (Real.log ((Nat.log 2 N : ℝ) + 2) / Real.sqrt (Nat.log 2 N : ℝ)) +
                B * ((1 : ℝ) / Real.sqrt (Nat.log 2 N : ℝ)) := by ring
      have hsmall := hlog_div.eventually (gt_mem_nhds zero_lt_one)
      filter_upwards [eventually_ge_atTop 4, hsqrt, hsmall] with N hN htN hlt
      have hlogN_pos : (0 : ℝ) < (Nat.log 2 N : ℝ) := by
        have h2 : 2 ≤ Nat.log 2 N := by
          have h1 : 2 = Nat.log 2 4 := by decide
          rw [h1]
          exact Nat.log_mono_right hN
        exact_mod_cast (by omega : 0 < Nat.log 2 N)
      have hmul :
          ((4 * (Nat.log 2 (r N + 2) + 1) : ℕ) : ℝ) * (t N : ℝ) ≤ (Nat.log 2 N : ℝ) := by
        have h1 : ((4 * (Nat.log 2 (r N + 2) + 1) : ℕ) : ℝ) * Real.sqrt (Nat.log 2 N : ℝ) <
            (Nat.log 2 N : ℝ) := (div_lt_one hlogN_pos).mp hlt
        exact (mul_le_mul_of_nonneg_left htN (by positivity)).trans h1.le
      have hexp_nat : 4 * (Nat.log 2 (r N + 2) + 1) * t N ≤ Nat.log 2 N := by exact_mod_cast hmul
      have hpow : (r N + 1) ^ (4 * t N) ≤ N := by
        have h1 : r N + 1 ≤ 2 ^ (Nat.log 2 (r N + 2) + 1) := by
          have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (r N + 2)
          omega
        calc
          (r N + 1) ^ (4 * t N) ≤ (2 ^ (Nat.log 2 (r N + 2) + 1)) ^ (4 * t N) :=
            Nat.pow_le_pow_left h1 _
          _ = 2 ^ (4 * (Nat.log 2 (r N + 2) + 1) * t N) := by rw [← pow_mul]; congr 1; ring
          _ ≤ 2 ^ (Nat.log 2 N) := Nat.pow_le_pow_right (by omega) hexp_nat
          _ ≤ N := Nat.pow_log_le_self 2 (by omega)
      have htpos : (0 : ℝ) < 4 * (t N : ℝ) := by have := ht2 N; positivity
      have h4cast : ((4 * t N : ℕ) : ℝ) = 4 * (t N : ℝ) := by push_cast; ring
      have hleR : ((r N + 1 : ℕ) : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / (4 * (t N : ℝ))) := by
        have hR : (((r N + 1 : ℕ) : ℝ) ^ (4 * t N)) ≤ (N : ℝ) := by exact_mod_cast hpow
        have h := Real.rpow_le_rpow (by positivity) hR (one_div_nonneg.mpr htpos.le)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), h4cast,
          mul_one_div_cancel htpos.ne', Real.rpow_one] at h
        exact h
      exact Nat.le_floor hleR
    have hsr_ev : ∀ᶠ N : ℕ in atTop, tPigeonG t N + r N ≤ N := by
      have h1 : Tendsto (fun N : ℕ ↦ (r N : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 4)) atTop (nhds 0) :=
        hr.div_rpow_tendsto_zero (by norm_num)
      have h2 : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-((3 : ℝ) / 4))) atTop (nhds 0) :=
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp tendsto_natCast_atTop_atTop
      filter_upwards [eventually_ge_atTop 16,
        h1.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
        h2.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with N hN hrlt hslt
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
      have hpow_pos : 0 < (N : ℝ) ^ ((1 : ℝ) / 4) := by positivity
      have hr_le : (r N : ℝ) ≤ (N : ℝ) / 4 := by
        have hlt := (div_lt_iff₀ hpow_pos).mp hrlt
        have hle1 : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) := by
          simpa using Real.rpow_le_rpow_of_exponent_le hNge1 (by norm_num : (1 : ℝ) / 4 ≤ 1)
        linarith
      have hs_le : (tPigeonG t N : ℝ) ≤ (N : ℝ) / 4 := by
        have h1' : (tPigeonG t N : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / (4 * (t N : ℝ))) :=
          Nat.floor_le (by positivity)
        have hexp : (1 : ℝ) / (4 * (t N : ℝ)) ≤ (1 : ℝ) / 4 := by
          refine one_div_le_one_div_of_le (by norm_num) ?_
          have : (1 : ℝ) ≤ (t N : ℝ) := by have := ht2 N; exact_mod_cast (by omega : 1 ≤ t N)
          linarith
        have h2' := h1'.trans (Real.rpow_le_rpow_of_exponent_le hNge1 hexp)
        have hmul : (N : ℝ) ^ ((1 : ℝ) / 4) / (N : ℝ) = (N : ℝ) ^ (-((3 : ℝ) / 4)) := by
          rw [Real.rpow_neg hNpos.le, ← one_div]
          have hadd : (N : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((3 : ℝ) / 4) = (N : ℝ) := by
            rw [← Real.rpow_add hNpos]; norm_num
          have h34 : (N : ℝ) ^ ((3 : ℝ) / 4) ≠ 0 := (Real.rpow_pos_of_pos hNpos _).ne'
          field_simp [hNpos.ne', h34]
          linarith
        have hlt : (N : ℝ) ^ ((1 : ℝ) / 4) / (N : ℝ) < 1 / 4 := by rwa [hmul]
        have := (div_lt_iff₀ hNpos).mp hlt
        linarith
      have hR : (tPigeonG t N : ℝ) + (r N : ℝ) ≤ (N : ℝ) := by linarith
      exact_mod_cast hR
    have hev_all : ∀ᶠ N : ℕ in atTop,
        16 ≤ N ∧ (t N : ℝ) ≤ Real.sqrt (Nat.log 2 N : ℝ) ∧
          r N + 1 ≤ tPigeonG t N ∧ tPigeonG t N + r N ≤ N ∧ η N < 1 := by
      filter_upwards [eventually_ge_atTop 16, hsqrt, hrs_ev, hsr_ev, hη_lt1] with N h1 h2 h3 h4 h5
      exact ⟨h1, h2, h3, h4, h5⟩
    rw [Filter.eventually_atTop] at hev_all
    obtain ⟨M₀, hM₀⟩ := hev_all
    have hM₀ge1 : 1 ≤ M₀ := by have := (hM₀ M₀ le_rfl).1; omega
    let P₁ : ∀ N, Finset (tPigeonInst N (t N)).PA := fun N ↦ tPigeonP N (t N) (r N)
    let P₂ : ∀ N, Finset (tPigeonInst N (t N)).PA :=
      fun N ↦ tPigeonP N (t N) (N - tPigeonG t N)
    refine ⟨M₀, P₁, P₂, ?_, ?_, ?_, (1 : ℝ) / 3, η, by norm_num, hη_lim, ?_⟩
    · intro N hN ρ hnw hsz _
      obtain ⟨hN16, _, hrs, hsr, _⟩ := hM₀ N hN
      have hρv : IsTPigeonValid N (t N) ρ :=
        (tPigeon_not_isWitnessing_iff (by omega) (ht2 N) ρ).mp hnw
      refine ⟨cfilter (P₁ N) fun τ ↦ PartialAssignment.ExtendsPA τ ρ, cfilter_subset _ _,
        fun x hx ↦ ?_⟩
      constructor
      · intro hext
        have hu_le : (tPigeonUsedHoles ρ).card ≤ r N :=
          (tPigeon_usedHoles_card_le_size hρv.1).trans (hsz.trans (le_max_left (p N) 1))
        obtain ⟨τ, hτ, hτρ, hxτ⟩ :=
          tPigeon_exists_refine (m := r N) (ht2 N) hx hρv hu_le (by omega) hext
        exact ⟨τ, mem_cfilter.mpr ⟨hτ, hτρ⟩, hxτ⟩
      · rintro ⟨τ, hτ, hxτ⟩
        exact PartialAssignment.extends_of_extendsPA hxτ (mem_cfilter.mp hτ).2
    · intro κ hκ
      exact tPigeon_reducible_restrict ht2 hmono hM₀ge1 (fun M hM ↦ (hM₀ M hM).2.1) hκ
    · intro N hN
      exact tPigeon_uniformExtension (ht2 N) (Nat.sub_le N _)
    · intro N hN T hT
      obtain ⟨_, _, hrs, hsr, hηlt⟩ := hM₀ N hN
      have hr1 : 1 ≤ r N := le_max_right (p N) 1
      exact tPigeon_tiling_bound (ht2 N) hr1 hrs hsr hηlt hT
  intro hRand
  exact hNoRandHard (randReducibleOn_of_subset (fun _ _ _ ↦ Set.mem_univ _) hRand)

/-- Parameter reduction (`arxiv_1.tex:620`): for any nondecreasing polylogarithmic `t(N) ≥ 2`,
there exists a nondecreasing polylogarithmic `tHat(N) ≥ 2` with `tHat(N) ≤ √(log₂ N)` eventually
such that `t-Pigeon` and `tHat-Pigeon` are mutually deterministically reducible. -/
theorem tPigeon_reduce_to_sqrt {t : ℕ → ℕ} (ht2 : ∀ N, 2 ≤ t N) (hmono : Monotone t)
    (htpoly : IsPolyLog t) :
    ∃ tHat : ℕ → ℕ,
      (∀ N, 2 ≤ tHat N) ∧ Monotone tHat ∧ IsPolyLog tHat ∧
      (∀ᶠ N : ℕ in atTop, (tHat N : ℝ) ≤ Real.sqrt (Nat.log 2 N : ℝ)) ∧
      Reducible (tPigeonProblem t) (tPigeonProblem tHat) ∧
      Reducible (tPigeonProblem tHat) (tPigeonProblem t) := by
  obtain ⟨C, c, htC⟩ := htpoly
  let k : ℕ := 2 * c + 3
  have hk_pos : 0 < k := by omega
  let tHat : ℕ → ℕ := fun N ↦
    min (t N) (t (2 ^ Nat.floor ((Nat.log 2 N : ℝ) ^ ((1 : ℝ) / (k : ℝ)))))
  have htHat2 : ∀ N, 2 ≤ tHat N := fun N ↦ le_min (ht2 N) (ht2 _)
  have htHat_mono : Monotone tHat := by
    intro a b hab
    refine le_min ((min_le_left _ _).trans (hmono hab)) ?_
    refine (min_le_right _ _).trans (hmono (Nat.pow_le_pow_right (by omega) ?_))
    refine Nat.floor_mono (Real.rpow_le_rpow (Nat.cast_nonneg _)
      (Nat.cast_le.mpr (Nat.log_mono_right hab)) (by positivity))
  have htHat_le : ∀ N, tHat N ≤ t N := fun N ↦ min_le_left _ _
  have htHat_poly : IsPolyLog tHat := ⟨C, c, fun N ↦ (htHat_le N).trans (htC N)⟩
  have htHat_sqrt : ∀ᶠ N : ℕ in atTop, (tHat N : ℝ) ≤ Real.sqrt (Nat.log 2 N : ℝ) := by
    -- `tHat N ≤ t (2 ^ u) ≤ C * (u + 1)^c`, where `u ≤ (log₂ N)^(1/k)`, and `c/k < 1/2`.
    let α : ℝ := (1 : ℝ) / 2 - (c : ℝ) / (k : ℝ)
    have hα_pos : 0 < α := by
      simp only [α, k]
      have hkR : (0 : ℝ) < (2 * c + 3 : ℕ) := by positivity
      rw [sub_pos, div_lt_div_iff₀ (by positivity) (by norm_num)]
      push_cast
      linarith
    have htend : Tendsto (fun N : ℕ ↦ (C : ℝ) * 2 ^ c / (Nat.log 2 N : ℝ) ^ α) atTop (nhds 0) := by
      have hlog_atTop : Tendsto (fun N : ℕ ↦ (Nat.log 2 N : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp
          (Filter.tendsto_atTop_atTop.mpr fun b ↦
            ⟨2 ^ b, fun n hn ↦ by
              have := Nat.log_mono_right (b := 2) hn
              rwa [Nat.log_pow (by omega)] at this⟩)
      exact tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop hα_pos).comp hlog_atTop)
    filter_upwards [eventually_ge_atTop 2, htend.eventually (gt_mem_nhds zero_lt_one)] with N hN hlt
    have hlog1 : 1 ≤ Nat.log 2 N := by
      have h1 : 1 = Nat.log 2 2 := by decide
      rw [h1]
      exact Nat.log_mono_right hN
    have hxpos : (0 : ℝ) < (Nat.log 2 N : ℝ) := by exact_mod_cast (by omega : 0 < Nat.log 2 N)
    have hxge1 : (1 : ℝ) ≤ (Nat.log 2 N : ℝ) := by exact_mod_cast hlog1
    set u := Nat.floor ((Nat.log 2 N : ℝ) ^ ((1 : ℝ) / (k : ℝ)))
    have hu_le : (u : ℝ) ≤ (Nat.log 2 N : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := Nat.floor_le (by positivity)
    have hu1_le : (u : ℝ) + 1 ≤ 2 * (Nat.log 2 N : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by
      have hge1 : (1 : ℝ) ≤ (Nat.log 2 N : ℝ) ^ ((1 : ℝ) / (k : ℝ)) :=
        Real.one_le_rpow hxge1 (by positivity)
      linarith
    have h1 : tHat N ≤ t (2 ^ u) := min_le_right _ _
    have h2 : t (2 ^ u) ≤ C * (u + 1) ^ c := by
      simpa [Nat.log_pow (by omega : 1 < 2)] using htC (2 ^ u)
    have h3 : (tHat N : ℝ) ≤ (C : ℝ) * ((u : ℝ) + 1) ^ c := by exact_mod_cast h1.trans h2
    have h4 : ((u : ℝ) + 1) ^ c ≤ 2 ^ c * (Nat.log 2 N : ℝ) ^ ((c : ℝ) / (k : ℝ)) := by
      calc
        ((u : ℝ) + 1) ^ c ≤ (2 * (Nat.log 2 N : ℝ) ^ ((1 : ℝ) / (k : ℝ))) ^ c :=
          pow_le_pow_left₀ (by positivity) hu1_le c
        _ = 2 ^ c * ((Nat.log 2 N : ℝ) ^ ((1 : ℝ) / (k : ℝ))) ^ c := by rw [mul_pow]
        _ = 2 ^ c * (Nat.log 2 N : ℝ) ^ ((c : ℝ) / (k : ℝ)) := by
          rw [← Real.rpow_natCast ((Nat.log 2 N : ℝ) ^ _), ← Real.rpow_mul hxpos.le]
          congr 2
          ring
    have hC_lt : (C : ℝ) * 2 ^ c < (Nat.log 2 N : ℝ) ^ α :=
      (div_lt_one (Real.rpow_pos_of_pos hxpos α)).mp hlt
    calc
      (tHat N : ℝ) ≤ (C : ℝ) * (2 ^ c * (Nat.log 2 N : ℝ) ^ ((c : ℝ) / (k : ℝ))) :=
        h3.trans (mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg C))
      _ = ((C : ℝ) * 2 ^ c) * (Nat.log 2 N : ℝ) ^ ((c : ℝ) / (k : ℝ)) := by ring
      _ ≤ (Nat.log 2 N : ℝ) ^ α * (Nat.log 2 N : ℝ) ^ ((c : ℝ) / (k : ℝ)) :=
        mul_le_mul_of_nonneg_right hC_lt.le (by positivity)
      _ = (Nat.log 2 N : ℝ) ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_add hxpos]
        congr 1
        simp only [α]
        ring
      _ = Real.sqrt (Nat.log 2 N : ℝ) := (Real.sqrt_eq_rpow _).symm
  -- Reduction `tHat-Pigeon ≤ t-Pigeon` via `M = id`.
  have hRed_back : Reducible (tPigeonProblem tHat) (tPigeonProblem t) :=
    tPigeon_reducible_of_le htHat2 (fun _ ↦ le_rfl) htHat_le isPolyLog_log
  -- Reduction `t-Pigeon ≤ tHat-Pigeon` via `M N = max N (2 ^ ((Nat.log 2 N + 2) ^ k))`.
  let M : ℕ → ℕ := fun N ↦ max N (2 ^ ((Nat.log 2 N + 2) ^ k))
  have hNM : ∀ N, N ≤ M N := fun N ↦ le_max_left _ _
  have ht_le_hat : ∀ N, t N ≤ tHat (M N) := fun N ↦ by
    refine le_min (hmono (hNM N)) (hmono ?_)
    have hlogM_ge : (Nat.log 2 N + 2) ^ k ≤ Nat.log 2 (M N) := by
      have hpow_le : 2 ^ ((Nat.log 2 N + 2) ^ k) ≤ M N := le_max_right _ _
      have := Nat.log_mono_right (b := 2) hpow_le
      rwa [Nat.log_pow (by omega)] at this
    have hfl_ge : Nat.log 2 N + 2 ≤ Nat.floor ((Nat.log 2 (M N) : ℝ) ^ ((1 : ℝ) / (k : ℝ))) := by
      refine Nat.le_floor ?_
      have hR : (((Nat.log 2 N + 2 : ℕ) : ℝ) ^ k) ≤ (Nat.log 2 (M N) : ℝ) := by
        exact_mod_cast hlogM_ge
      have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
      have h := Real.rpow_le_rpow (by positivity) hR (one_div_nonneg.mpr hkR.le)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
        mul_one_div_cancel hkR.ne', Real.rpow_one] at h
      exact h
    have hlt : N < 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self (by omega) N
    have hle1 : 2 ^ (Nat.log 2 N + 1) ≤ 2 ^ (Nat.log 2 N + 2) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    exact hlt.le.trans (hle1.trans (Nat.pow_le_pow_right (by omega) hfl_ge))
  have hlogM_poly : IsPolyLog (fun N ↦ Nat.log 2 (M N)) := by
    refine (isPolyLog_log.max (isPolyLog_pow (isPolyLog_log.add (isPolyLog_const 2)) k)).mono
      fun N ↦ ?_
    rcases le_total N (2 ^ ((Nat.log 2 N + 2) ^ k)) with hle | hge
    · rw [show M N = 2 ^ ((Nat.log 2 N + 2) ^ k) from max_eq_right hle, Nat.log_pow (by omega)]
      exact le_max_right _ _
    · rw [show M N = N from max_eq_left hge]
      exact le_max_left _ _
  have hRed_fwd : Reducible (tPigeonProblem t) (tPigeonProblem tHat) :=
    tPigeon_reducible_of_le ht2 hNM ht_le_hat hlogM_poly
  exact ⟨tHat, htHat2, htHat_mono, htHat_poly, htHat_sqrt, hRed_fwd, hRed_back⟩

/-- Main `t-PPP` theorem (Section 4.3, `arxiv_1.tex:612-760`): for any nondecreasing polylogarithmic
`t(N) ≥ 2` and any `S ∈ TFNP`, if `t-Pigeon` is not deterministically reducible to `S`, then
`t-Pigeon` is not randomized-reducible to `S`. -/
theorem tPigeon_no_randReducible_of_no_reducible {t : ℕ → ℕ} {S : SearchProblem}
    (ht2 : ∀ N, 2 ≤ t N) (hmono : Monotone t) (htpoly : IsPolyLog t)
    (hS : S.InTFNP) (hNoRed : ¬ Reducible (tPigeonProblem t) S) :
    ¬ RandReducible (tPigeonProblem t) S := by
  obtain ⟨tHat, htHat2, htHat_mono, htHat_poly, htHat_sqrt, hRed_fwd, hRed_back⟩ :=
    tPigeon_reduce_to_sqrt ht2 hmono htpoly
  have hNoHat : ¬ Reducible (tPigeonProblem tHat) S := fun hhat ↦
    hNoRed (reducibleOn_trans hRed_fwd hhat)
  have hNoRandHat : ¬ RandReducible (tPigeonProblem tHat) S :=
    tPigeon_no_randReducible_of_no_reducible_of_le_sqrt htHat2 htHat_mono htHat_poly
      htHat_sqrt hS hNoHat
  intro hRand
  exact hNoRandHat (randReducibleOn_of_reducibleOn_comp hRed_back hRand)

/-- Equivalence of deterministic and randomized reducibility from `t-Pigeon` to any `S ∈ TFNP`. -/
theorem tPigeon_reducible_iff_randReducible {t : ℕ → ℕ} {S : SearchProblem}
    (ht2 : ∀ N, 2 ≤ t N) (hmono : Monotone t) (htpoly : IsPolyLog t) (hS : S.InTFNP) :
    Reducible (tPigeonProblem t) S ↔ RandReducible (tPigeonProblem t) S :=
  ⟨randReducibleOn_of_reducibleOn, fun h ↦ by
    by_contra hno
    exact tPigeon_no_randReducible_of_no_reducible ht2 hmono htpoly hS hno h⟩

end Papers.arxiv_2606_04697

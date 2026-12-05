module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Korsky, "Long Lattice Paths with No
   Three Collinear Vertices", arXiv:2608.07906, https://arxiv.org/abs/2608.07906. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.EReal.Basic
public import Papers.arxiv_2608_07906.Words

import Mathlib.Data.Finset.Card
import Mathlib.Tactic
import Papers.arxiv_2608_07906.Amplification

/-!
# Iteration and the Main Lower Bound

This module formalizes Section 5 and the main theorem (`\label{thm:main}`
in Section 1) of Samuel Korsky's *Long Lattice Paths with No Three Collinear Vertices*
(`arXiv:2608.07906`) under standard Lean axioms.

## Main declarations

- `generalRate_lower_bound`: for every integer $p \ge 3$,
  $\log_2 \log_2 L(d) \ge \frac{\log_2 p}{p + 1} d - O_p(1)$ for all sufficiently large $d$.
- `rate_four_eq`, `rate_lt_two_fifths`: exact computation $\frac{\log_2 4}{4 + 1} = \frac{2}{5}$
  and proof that $p = 4$ uniquely maximizes $\frac{\log_2 p}{p + 1}$ among integers $p \ge 3$.
- `main_lower_bound`: the main theorem $\log_2 \log_2 L(d) \ge \frac{2}{5} d - C_0$ for all
  sufficiently large $d$.

## Source correspondence

- Section 5 (`Lattice.tex`, lines 573–659):
  - Proposition (`prop:general-rate`, `Lattice.tex`, lines 577–644): `generalRate_lower_bound`.
  - Unique maximization at $p = 4$ (`Lattice.tex`, lines 646–650): `rate_four_eq`,
    `rate_lt_two_fifths`.
- Section 1 & Section 5 (`Lattice.tex`, lines 79–84, 652–658):
  - Theorem (`thm:main`): `main_lower_bound`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_07906

/-! ### Elementary logarithm and geometric sum helpers -/

private lemma nat_add_one_le_two_pow (j : ℕ) : (j : ℝ) + 1 ≤ (2 : ℝ) ^ j := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    push_cast
    rw [pow_succ]
    linarith

private lemma geom_two_thirds_sum (t : ℕ) :
    ∑ j ∈ Finset.range t, (1 / 3 : ℝ) * (2 / 3 : ℝ) ^ j = 1 - (2 / 3 : ℝ) ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

private lemma geom_weighted_sum_lt_one {p : ℕ} (hp : 3 ≤ p) (t : ℕ) :
    ∑ j ∈ Finset.range t, ((j : ℝ) + 1) / (p : ℝ) ^ (j + 1) < 1 := by
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hterm : ∀ j : ℕ, ((j : ℝ) + 1) / (p : ℝ) ^ (j + 1) ≤ (1 / 3 : ℝ) * (2 / 3 : ℝ) ^ j := by
    intro j
    have hpow : (3 : ℝ) ^ (j + 1) ≤ (p : ℝ) ^ (j + 1) := pow_le_pow_left₀ (by norm_num) hp3 (j + 1)
    have hnum : (j : ℝ) + 1 ≤ (2 : ℝ) ^ j := nat_add_one_le_two_pow j
    calc
      ((j : ℝ) + 1) / (p : ℝ) ^ (j + 1)
          ≤ (2 : ℝ) ^ j / (3 : ℝ) ^ (j + 1) := by gcongr
      _ = (1 / 3 : ℝ) * (2 / 3 : ℝ) ^ j := by
          rw [pow_succ', div_pow]
          ring
  calc
    ∑ j ∈ Finset.range t, ((j : ℝ) + 1) / (p : ℝ) ^ (j + 1)
        ≤ ∑ j ∈ Finset.range t, (1 / 3 : ℝ) * (2 / 3 : ℝ) ^ j :=
          Finset.sum_le_sum fun j _ => hterm j
    _ = 1 - (2 / 3 : ℝ) ^ t := geom_two_thirds_sum t
    _ < 1 := by linarith [pow_pos (by norm_num : (0 : ℝ) < 2 / 3) t]

private lemma logb_two_ge_one_nat_ge_two {n : ℕ} (h : 1 ≤ Real.logb 2 (n : ℝ)) : 2 ≤ n := by
  by_contra hlt
  have hn : n = 0 ∨ n = 1 := by omega
  rcases hn with rfl | rfl <;> simp at h <;> linarith

private lemma logb_two_ge_two_nat_ge_four {n : ℕ} (h : 2 ≤ Real.logb 2 (n : ℝ)) : 4 ≤ n := by
  have hn2 : 2 ≤ n := logb_two_ge_one_nat_ge_two (by linarith)
  have hlog4 : Real.logb 2 (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)]
    norm_num
  have hle : Real.logb 2 (4 : ℝ) ≤ Real.logb 2 (n : ℝ) := by linarith
  have h4n : (4 : ℝ) ≤ (n : ℝ) :=
    (Real.logb_le_logb (by norm_num) (by norm_num) (by positivity)).mp hle
  exact Nat.cast_le.mp h4n

private lemma logb_two_half : Real.logb 2 (1 / 2 : ℝ) = -1 := by
  rw [one_div, Real.logb_inv, Real.logb_self_eq_one (by norm_num)]

private lemma logb_step_factor_lb {p : ℕ} (hp : 3 ≤ p) {c_p : ℝ} (hc_pos : 0 < c_p)
    (hc_le1 : c_p ≤ 1) (t : ℕ) :
    -(max 1 ((p : ℝ) + (p : ℝ) * (-Real.logb 2 c_p))) * ((t : ℝ) + 1) ≤
      Real.logb 2 (c_p * ((1 / 2 : ℝ) * c_p ^ t) ^ p) := by
  have h_rho_pos : 0 < (1 / 2 : ℝ) * c_p ^ t := by positivity
  have h_pow_pos : 0 < ((1 / 2 : ℝ) * c_p ^ t) ^ p := by positivity
  have hlog_eq :
      Real.logb 2 (c_p * ((1 / 2 : ℝ) * c_p ^ t) ^ p) =
        Real.logb 2 c_p + (p : ℝ) * (-1 + (t : ℝ) * Real.logb 2 c_p) := by
    rw [Real.logb_mul hc_pos.ne' h_pow_pos.ne', Real.logb_pow,
      Real.logb_mul (by norm_num) (pow_pos hc_pos t).ne', logb_two_half, Real.logb_pow]
  rw [hlog_eq]
  have hlog_nonpos : Real.logb 2 c_p ≤ 0 := by
    rw [← Real.logb_one (b := 2)]
    exact (Real.logb_le_logb (by norm_num) hc_pos zero_lt_one).mpr hc_le1
  set L : ℝ := -Real.logb 2 c_p
  have hL_nonneg : 0 ≤ L := by dsimp [L]; linarith
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
  have ht_nonneg : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
  have hpt1 : (p : ℝ) * (t : ℝ) + 1 ≤ (p : ℝ) * ((t : ℝ) + 1) := by nlinarith
  have hp_le : (p : ℝ) ≤ (p : ℝ) * ((t : ℝ) + 1) := by nlinarith
  have hL_mul : ((p : ℝ) * (t : ℝ) + 1) * L ≤ (p : ℝ) * ((t : ℝ) + 1) * L :=
    mul_le_mul_of_nonneg_right hpt1 hL_nonneg
  have hB : (p : ℝ) + (p : ℝ) * L ≤ max 1 ((p : ℝ) + (p : ℝ) * L) := le_max_right _ _
  have hB_mul :
      ((p : ℝ) + (p : ℝ) * L) * ((t : ℝ) + 1) ≤
        max 1 ((p : ℝ) + (p : ℝ) * L) * ((t : ℝ) + 1) :=
    mul_le_mul_of_nonneg_right hB (by linarith)
  have h_id :
      Real.logb 2 c_p + (p : ℝ) * (-1 + (t : ℝ) * Real.logb 2 c_p) =
        -((p : ℝ) + ((p : ℝ) * (t : ℝ) + 1) * L) := by
    dsimp [L]
    ring
  rw [h_id]
  nlinarith

private lemma logb_amp_threshold_eq {C_amp c_p : ℝ} (hCamp : 0 < C_amp) (hc_pos : 0 < c_p)
    (t : ℕ) :
    Real.logb 2 (C_amp * ((1 / 2 : ℝ) * c_p ^ t)⁻¹ ^ 2) =
      (-2 * Real.logb 2 c_p) * (t : ℝ) + (Real.logb 2 C_amp + 2) := by
  have h_inv_pos : 0 < ((1 / 2 : ℝ) * c_p ^ t)⁻¹ ^ 2 := by positivity
  rw [Real.logb_mul hCamp.ne' h_inv_pos.ne', Real.logb_pow, Real.logb_inv,
    Real.logb_mul (by norm_num) (pow_pos hc_pos t).ne', logb_two_half, Real.logb_pow]
  push_cast
  ring

/-! ### Coherent iteration state -/

private structure IterState (p : ℕ) (c_p H_p : ℝ) (r₀ t : ℕ) where
  Sym : Type
  dec : DecidableEq Sym
  fin : Fintype Sym
  Xt : List Sym
  σt : Sym
  hmarked : @IsMarkedThreeFree Sym dec Xt σt ((1 / 2 : ℝ) * c_p ^ t)
  halpha : (@List.toFinset Sym dec Xt).card ≤ r₀ + (p + 1) * t
  hlog : H_p * ((t : ℝ) + 1) ≤ Real.logb 2 (Xt.length : ℝ)

private lemma relabel_list_le_maxThreeFreePathLength {α : Type} [DecidableEq α]
    {X : List α} (hX : IsThreeFree X) {d : ℕ}
    (hcard : X.toFinset.card ≤ d) :
    (X.length : ENat) ≤ maxThreeFreePathLength d := by
  let S : Finset α := X.toFinset
  let X_sub : List ↥S := X.attach.map fun x => ⟨x.1, List.mem_toFinset.mpr x.2⟩
  have hmap_val : X_sub.map Subtype.val = X := by
    refine List.ext_getElem (by simp [X_sub]) fun k hk1 hk2 => by
      simp [X_sub]
  have hX_sub_free : IsThreeFree X_sub := by
    intro i j k hbad
    apply hX i j k
    rw [← hmap_val]
    exact hbad.map Subtype.val
  let e : ↥S ≃ Fin S.card := S.equivFin
  have hS_card : S.card ≤ d := hcard
  let f : ↥S → Fin d := fun x => Fin.castLE hS_card (e x)
  have hf_inj : Function.Injective f := (Fin.castLE_injective hS_card).comp e.injective
  let Y_fin : List (Fin d) := X_sub.map f
  have hY_free : IsThreeFree Y_fin := isThreeFree_map_of_injective hX_sub_free hf_inj
  have hY_len : Y_fin.length = X.length := by
    simp [Y_fin, X_sub]
  exact natCast_le_maxThreeFreePathLength_of_exists_threeFree ⟨Y_fin, hY_len, hY_free⟩

/-! ### General rate lower bound -/

/-- For every integer $p \ge 3$, there exist constants $C_p > 0$ and $D_p \in \mathbb{N}$ such that
for all $d \ge D_p$,
$\frac{\log_2 p}{p + 1} d - C_p \le \log_2 \log_2 L(d)$. -/
theorem generalRate_lower_bound {p : ℕ} (hp : 3 ≤ p) :
    ∃ C_p : ℝ, 0 < C_p ∧ ∃ D_p : ℕ, ∀ d ≥ D_p,
      ((Real.logb 2 p / ((p : ℝ) + 1) * (d : ℝ) - C_p : ℝ) : EReal) ≤
        log2Log2ENat (maxThreeFreePathLength d) := by
  obtain ⟨c_p, C_amp, hc_pos, hc_le1, hCamp_pos, hamp⟩ := amplification hp
  let B_p : ℝ := max 1 ((p : ℝ) + (p : ℝ) * (-Real.logb 2 c_p))
  let α_p : ℝ := -2 * Real.logb 2 c_p
  let β_p : ℝ := Real.logb 2 C_amp + 2
  let H_p : ℝ := max 1 (max α_p (max β_p (2 * B_p)))
  have hBp_ge1 : 1 ≤ B_p := le_max_left _ _
  have hBp_pos : 0 < B_p := lt_of_lt_of_le zero_lt_one hBp_ge1
  have hHp_ge1 : 1 ≤ H_p := le_max_left _ _
  have hHp_ge_α : α_p ≤ H_p := (le_max_left _ _).trans (le_max_right _ _)
  have hHp_ge_β : β_p ≤ H_p :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hHp_ge_2B : 2 * B_p ≤ H_p :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hα_nonneg : 0 ≤ α_p := by
    have hlog_nonpos : Real.logb 2 c_p ≤ 0 := by
      rw [← Real.logb_one (b := 2)]
      exact (Real.logb_le_logb (by norm_num) hc_pos zero_lt_one).mpr hc_le1
    dsimp [α_p]
    linarith
  let Q : ℕ := max 2 (2 ^ Nat.ceil H_p)
  have hQ_ge1 : 1 ≤ Q := le_trans (by decide : 1 ≤ 2) (le_max_left 2 _)
  obtain ⟨Sym₀, dec₀, fin₀, X₀, σ₀, hX₀, hlen₀⟩ := exists_markedThreeFree_half Q hQ_ge1
  let r₀ : ℕ := (@List.toFinset Sym₀ dec₀ X₀).card
  have hX₀_log : H_p * ((0 : ℕ) + 1 : ℝ) ≤ Real.logb 2 (X₀.length : ℝ) := by
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ Nat.ceil H_p := by positivity
    have hpow_le_Q : (2 : ℝ) ^ Nat.ceil H_p ≤ (Q : ℝ) := by
      exact_mod_cast le_max_right 2 (2 ^ Nat.ceil H_p)
    have hQ_le_len : (Q : ℝ) ≤ (X₀.length : ℝ) := by exact_mod_cast hlen₀
    have hlog_pow : H_p ≤ Real.logb 2 ((2 : ℝ) ^ Nat.ceil H_p) := by
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
      exact Nat.le_ceil H_p
    have hlog_mono : Real.logb 2 ((2 : ℝ) ^ Nat.ceil H_p) ≤ Real.logb 2 (X₀.length : ℝ) :=
      (Real.logb_le_logb (by norm_num) hpow_pos (by linarith)).mpr (hpow_le_Q.trans hQ_le_len)
    simpa using hlog_pow.trans hlog_mono
  let st₀ : IterState p c_p H_p r₀ 0 :=
    { Sym := Sym₀
      dec := dec₀
      fin := fin₀
      Xt := X₀
      σt := σ₀
      hmarked := by simpa using hX₀
      halpha := by simp [r₀]
      hlog := hX₀_log }
  have step_exists :
      ∀ (t : ℕ) (st : IterState p c_p H_p r₀ t),
        ∃ st' : IterState p c_p H_p r₀ (t + 1),
          c_p * ((1 / 2 : ℝ) * c_p ^ t) ^ p * (st.Xt.length : ℝ) ^ p ≤ (st'.Xt.length : ℝ) := by
    intro t st
    let decInst : DecidableEq st.Sym := st.dec
    have hlog1 : 1 ≤ Real.logb 2 (st.Xt.length : ℝ) := by
      have ht0 : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
      have h1 : 1 ≤ H_p * ((t : ℝ) + 1) := by nlinarith
      exact h1.trans st.hlog
    have hlen_ge2 : 2 ≤ st.Xt.length := logb_two_ge_one_nat_ge_two hlog1
    have hlen_pos : (0 : ℝ) < (st.Xt.length : ℝ) := by exact_mod_cast (by omega : 0 < st.Xt.length)
    have h_amp_size : C_amp * ((1 / 2 : ℝ) * c_p ^ t)⁻¹ ^ 2 ≤ (st.Xt.length : ℝ) := by
      have h_thresh_pos : 0 < C_amp * ((1 / 2 : ℝ) * c_p ^ t)⁻¹ ^ 2 := by positivity
      have h_log_le :
          Real.logb 2 (C_amp * ((1 / 2 : ℝ) * c_p ^ t)⁻¹ ^ 2) ≤
            Real.logb 2 (st.Xt.length : ℝ) := by
        rw [logb_amp_threshold_eq hCamp_pos hc_pos t]
        have ht_nonneg : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
        have hlin : α_p * (t : ℝ) + β_p ≤ H_p * ((t : ℝ) + 1) := by
          have h1 : α_p * (t : ℝ) ≤ H_p * (t : ℝ) := mul_le_mul_of_nonneg_right hHp_ge_α ht_nonneg
          linarith
        exact hlin.trans st.hlog
      exact (Real.logb_le_logb (by norm_num) h_thresh_pos hlen_pos).mp h_log_le
    obtain ⟨Sym', dec', fin', Y, τ, hY_marked, hY_alpha, _, hY_lb, _⟩ :=
      hamp st.hmarked (r₀ + (p + 1) * t) st.halpha h_amp_size
    have hY_marked' : @IsMarkedThreeFree Sym' dec' Y τ ((1 / 2 : ℝ) * c_p ^ (t + 1)) := by
      have hrho : c_p * ((1 / 2 : ℝ) * c_p ^ t) = (1 / 2 : ℝ) * c_p ^ (t + 1) := by ring
      rwa [← hrho]
    have hY_alpha' : (@List.toFinset Sym' dec' Y).card ≤ r₀ + (p + 1) * (t + 1) := by
      have h_eq : r₀ + (p + 1) * t + p + 1 = r₀ + (p + 1) * (t + 1) := by ring
      omega
    have hY_log : H_p * (((t + 1 : ℕ) : ℝ) + 1) ≤ Real.logb 2 (Y.length : ℝ) := by
      have h_prod_pos : 0 < c_p * ((1 / 2 : ℝ) * c_p ^ t) ^ p * (st.Xt.length : ℝ) ^ p := by
        positivity
      have hY_pos : (0 : ℝ) < (Y.length : ℝ) := lt_of_lt_of_le h_prod_pos hY_lb
      have hlog_le :
          Real.logb 2 (c_p * ((1 / 2 : ℝ) * c_p ^ t) ^ p * (st.Xt.length : ℝ) ^ p) ≤
            Real.logb 2 (Y.length : ℝ) :=
        (Real.logb_le_logb (by norm_num) h_prod_pos hY_pos).mpr hY_lb
      have hlog_split :
          Real.logb 2 (c_p * ((1 / 2 : ℝ) * c_p ^ t) ^ p * (st.Xt.length : ℝ) ^ p) =
            Real.logb 2 (c_p * ((1 / 2 : ℝ) * c_p ^ t) ^ p) +
              (p : ℝ) * Real.logb 2 (st.Xt.length : ℝ) := by
        have h1 : (c_p * ((1 / 2 : ℝ) * c_p ^ t) ^ p) ≠ 0 := by positivity
        have h2 : ((st.Xt.length : ℝ) ^ p) ≠ 0 := by positivity
        rw [Real.logb_mul h1 h2, Real.logb_pow]
      have hfac := logb_step_factor_lb hp hc_pos hc_le1 t
      have hp_real : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
      have ht_nonneg : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
      have hstep_comb :
          H_p * (((t + 1 : ℕ) : ℝ) + 1) ≤
            Real.logb 2 (c_p * ((1 / 2 : ℝ) * c_p ^ t) ^ p) +
              (p : ℝ) * Real.logb 2 (st.Xt.length : ℝ) := by
        have hp_mul : (p : ℝ) * (H_p * ((t : ℝ) + 1)) ≤
            (p : ℝ) * Real.logb 2 (st.Xt.length : ℝ) :=
          mul_le_mul_of_nonneg_left st.hlog (by positivity)
        have h2H : 2 * H_p ≤ (p : ℝ) * H_p - B_p := by nlinarith
        have h2t : H_p * ((t : ℝ) + 2) ≤ 2 * H_p * ((t : ℝ) + 1) := by nlinarith
        have hlin : H_p * (((t + 1 : ℕ) : ℝ) + 1) ≤
            -B_p * ((t : ℝ) + 1) + (p : ℝ) * (H_p * ((t : ℝ) + 1)) := by
          calc
            H_p * (((t + 1 : ℕ) : ℝ) + 1) = H_p * ((t : ℝ) + 2) := by push_cast; ring
            _ ≤ 2 * H_p * ((t : ℝ) + 1) := h2t
            _ ≤ ((p : ℝ) * H_p - B_p) * ((t : ℝ) + 1) :=
                mul_le_mul_of_nonneg_right h2H (by linarith)
            _ = -B_p * ((t : ℝ) + 1) + (p : ℝ) * (H_p * ((t : ℝ) + 1)) := by ring
        have hfac' : -B_p * ((t : ℝ) + 1) ≤ Real.logb 2 (c_p * ((1 / 2 : ℝ) * c_p ^ t) ^ p) :=
          hfac
        linarith
      linarith
    exact
      ⟨{ Sym := Sym'
         dec := dec'
         fin := fin'
         Xt := Y
         σt := τ
         hmarked := hY_marked'
         halpha := hY_alpha'
         hlog := hY_log }, hY_lb⟩
  let iterSeq : (t : ℕ) → IterState p c_p H_p r₀ t :=
    Nat.rec st₀ (fun t ih => Classical.choose (step_exists t ih))
  have hstep : ∀ t : ℕ,
      c_p * ((1 / 2 : ℝ) * c_p ^ t) ^ p * ((iterSeq t).Xt.length : ℝ) ^ p ≤
        ((iterSeq (t + 1)).Xt.length : ℝ) :=
    fun t => Classical.choose_spec (step_exists t (iterSeq t))
  let A : ℕ → ℝ := fun t => Real.logb 2 ((iterSeq t).Xt.length : ℝ)
  have hA_step : ∀ t : ℕ, (p : ℝ) * A t - B_p * ((t : ℝ) + 1) ≤ A (t + 1) := by
    intro t
    have hlog1 : 1 ≤ A t := by
      have ht_nonneg : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
      have h1 : 1 ≤ H_p * ((t : ℝ) + 1) := by nlinarith
      exact h1.trans (iterSeq t).hlog
    have hlen_ge2 : 2 ≤ (iterSeq t).Xt.length := logb_two_ge_one_nat_ge_two hlog1
    have hlen_pos : (0 : ℝ) < ((iterSeq t).Xt.length : ℝ) := by
      exact_mod_cast (by omega : 0 < (iterSeq t).Xt.length)
    have h_prod_pos :
        0 < c_p * ((1 / 2 : ℝ) * c_p ^ t) ^ p * ((iterSeq t).Xt.length : ℝ) ^ p := by
      positivity
    have hnext_pos : 0 < ((iterSeq (t + 1)).Xt.length : ℝ) := lt_of_lt_of_le h_prod_pos (hstep t)
    have hlog_le :
        Real.logb 2 (c_p * ((1 / 2 : ℝ) * c_p ^ t) ^ p * ((iterSeq t).Xt.length : ℝ) ^ p) ≤
          A (t + 1) :=
      (Real.logb_le_logb (by norm_num) h_prod_pos hnext_pos).mpr (hstep t)
    have hlog_split :
        Real.logb 2 (c_p * ((1 / 2 : ℝ) * c_p ^ t) ^ p * ((iterSeq t).Xt.length : ℝ) ^ p) =
          Real.logb 2 (c_p * ((1 / 2 : ℝ) * c_p ^ t) ^ p) + (p : ℝ) * A t := by
      have h1 : (c_p * ((1 / 2 : ℝ) * c_p ^ t) ^ p) ≠ 0 := by positivity
      have h2 : (((iterSeq t).Xt.length : ℝ) ^ p) ≠ 0 := by positivity
      rw [Real.logb_mul h1 h2, Real.logb_pow]
    have hfac := logb_step_factor_lb hp hc_pos hc_le1 t
    linarith
  have hp_pos_real : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hA_div : ∀ t : ℕ,
      A 0 - B_p * ∑ j ∈ Finset.range t, ((j : ℝ) + 1) / (p : ℝ) ^ (j + 1) ≤
        A t / (p : ℝ) ^ t := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have hp_pow_pos : (0 : ℝ) < (p : ℝ) ^ (t + 1) := by positivity
      have hdiv_step :
          ((p : ℝ) * A t - B_p * ((t : ℝ) + 1)) / (p : ℝ) ^ (t + 1) ≤
            A (t + 1) / (p : ℝ) ^ (t + 1) :=
        div_le_div_of_nonneg_right (hA_step t) hp_pow_pos.le
      have h_lhs_eq :
          ((p : ℝ) * A t - B_p * ((t : ℝ) + 1)) / (p : ℝ) ^ (t + 1) =
            A t / (p : ℝ) ^ t - B_p * (((t : ℝ) + 1) / (p : ℝ) ^ (t + 1)) := by
        rw [pow_succ']
        field_simp
      rw [Finset.sum_range_succ, mul_add, ← sub_sub]
      linarith
  have hA_lb : ∀ t : ℕ, (p : ℝ) ^ t ≤ A t := by
    intro t
    have hsum_lt : ∑ j ∈ Finset.range t, ((j : ℝ) + 1) / (p : ℝ) ^ (j + 1) < 1 :=
      geom_weighted_sum_lt_one hp t
    have hA0_ge : 2 * B_p ≤ A 0 := by
      have h0 := (iterSeq 0).hlog
      simp only [Nat.cast_zero, zero_add, mul_one] at h0
      exact hHp_ge_2B.trans h0
    have hdiv_lb : B_p ≤ A t / (p : ℝ) ^ t := by
      have h1 : B_p * ∑ j ∈ Finset.range t, ((j : ℝ) + 1) / (p : ℝ) ^ (j + 1) ≤ B_p := by
        nlinarith
      linarith [hA_div t]
    have hp_pow_pos : (0 : ℝ) < (p : ℝ) ^ t := by positivity
    have hBp_mul : B_p * (p : ℝ) ^ t ≤ A t := (le_div_iff₀ hp_pow_pos).mp hdiv_lb
    have h1_mul : (p : ℝ) ^ t ≤ B_p * (p : ℝ) ^ t := by nlinarith
    exact h1_mul.trans hBp_mul
  have hA_ge2 : ∀ t : ℕ, 2 ≤ A t := by
    intro t
    cases t with
    | zero =>
      have h0 := (iterSeq 0).hlog
      simp only [Nat.cast_zero, zero_add, mul_one] at h0
      linarith
    | succ k =>
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
      have hk1 : (3 : ℝ) ≤ (p : ℝ) ^ (k + 1) := by
        calc
          (3 : ℝ) = (3 : ℝ) ^ 1 := by ring
          _ ≤ (3 : ℝ) ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
          _ ≤ (p : ℝ) ^ (k + 1) := pow_le_pow_left₀ (by norm_num) hp3 (k + 1)
      linarith [hA_lb (k + 1)]
  let C_out : ℝ := (Real.logb 2 (p : ℝ) / ((p : ℝ) + 1)) * (r₀ : ℝ) + Real.logb 2 (p : ℝ)
  have hlogp_pos : 0 < Real.logb 2 (p : ℝ) := by
    apply Real.logb_pos (by norm_num)
    exact_mod_cast (by omega : 1 < p)
  have hCout_pos : 0 < C_out := by
    dsimp [C_out]
    positivity
  refine ⟨C_out, hCout_pos, r₀, fun d hd => ?_⟩
  let t : ℕ := (d - r₀) / (p + 1)
  let st := iterSeq t
  have hm : (st.Xt.length : ENat) ≤ maxThreeFreePathLength d := by
    have hcard_le : (@List.toFinset st.Sym st.dec st.Xt).card ≤ d := by
      have hmul : (p + 1) * t ≤ d - r₀ := by
        rw [Nat.mul_comm]
        exact Nat.div_mul_le_self (d - r₀) (p + 1)
      have hle := st.halpha
      omega
    exact @relabel_list_le_maxThreeFreePathLength st.Sym st.dec st.Xt st.hmarked.2.2.1 d hcard_le
  have hlen_ge4 : 4 ≤ st.Xt.length := logb_two_ge_two_nat_ge_four (hA_ge2 t)
  have hlen_ge2 : 2 ≤ st.Xt.length := by omega
  refine le_log2Log2ENat_of_le hlen_ge2 hm ?_
  have hA_log : (t : ℝ) * Real.logb 2 (p : ℝ) ≤ Real.logb 2 (Real.logb 2 (st.Xt.length : ℝ)) := by
    have hp_pow_pos : (0 : ℝ) < (p : ℝ) ^ t := by positivity
    have hAt_pos : 0 < A t := by linarith [hA_ge2 t]
    have hlog_pow : Real.logb 2 ((p : ℝ) ^ t) ≤ Real.logb 2 (A t) :=
      (Real.logb_le_logb (by norm_num) hp_pow_pos hAt_pos).mpr (hA_lb t)
    simpa [A, Real.logb_pow] using hlog_pow
  have ht_lb : ((d : ℝ) - (r₀ : ℝ)) / ((p : ℝ) + 1) - 1 ≤ (t : ℝ) := by
    have hlt : d - r₀ < (t + 1) * (p + 1) := by
      have h := Nat.lt_div_mul_add (a := d - r₀) (Nat.succ_pos p)
      dsimp only [t]
      linarith
    have hlt_real : (d : ℝ) - (r₀ : ℝ) < ((t : ℝ) + 1) * ((p : ℝ) + 1) := by
      have hcast : ((d - r₀ : ℕ) : ℝ) < (((t + 1) * (p + 1) : ℕ) : ℝ) := by exact_mod_cast hlt
      push_cast [hd] at hcast
      exact hcast
    have hp1_pos : (0 : ℝ) < (p : ℝ) + 1 := by positivity
    have hdiv : ((d : ℝ) - (r₀ : ℝ)) / ((p : ℝ) + 1) < (t : ℝ) + 1 :=
      (div_lt_iff₀ hp1_pos).mpr hlt_real
    linarith
  have hmul_log :
      Real.logb 2 (p : ℝ) / ((p : ℝ) + 1) * (d : ℝ) - C_out ≤ (t : ℝ) * Real.logb 2 (p : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right ht_lb hlogp_pos.le
    have h_eq :
        (((d : ℝ) - (r₀ : ℝ)) / ((p : ℝ) + 1) - 1) * Real.logb 2 (p : ℝ) =
          Real.logb 2 (p : ℝ) / ((p : ℝ) + 1) * (d : ℝ) - C_out := by
      dsimp [C_out]
      ring
    linarith
  exact hmul_log.trans hA_log

/-! ### Unique maximization at `p = 4` and main theorem -/

/-- Exact rate at $p = 4$: $\frac{\log_2 4}{4 + 1} = \frac{2}{5}$. -/
theorem rate_four_eq : Real.logb 2 (4 : ℝ) / ((4 : ℝ) + 1) = 2 / 5 := by
  have h4 : Real.logb 2 (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)]
    norm_num
  rw [h4]
  norm_num

private lemma pow_five_lt_four_pow_succ {p : ℕ} (hp : 5 ≤ p) : p ^ 5 < 4 ^ (p + 1) := by
  induction p, hp using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h5k : 5 * (k + 1) ≤ 6 * k := by omega
    have hpow : (5 * (k + 1)) ^ 5 ≤ (6 * k) ^ 5 := Nat.pow_le_pow_left h5k 5
    have hk_pos : 0 < k ^ 5 := pow_pos (by omega) 5
    have hlt_mul : 3125 * (k + 1) ^ 5 < 3125 * (4 * k ^ 5) := by
      calc
        3125 * (k + 1) ^ 5 = (5 * (k + 1)) ^ 5 := by ring
        _ ≤ (6 * k) ^ 5 := hpow
        _ = 7776 * k ^ 5 := by ring
        _ < 12500 * k ^ 5 := by nlinarith
        _ = 3125 * (4 * k ^ 5) := by ring
    have hstep : (k + 1) ^ 5 < 4 * k ^ 5 := by omega
    calc
      (k + 1) ^ 5 < 4 * k ^ 5 := hstep
      _ < 4 * 4 ^ (k + 1) := by gcongr
      _ = 4 ^ (k + 2) := by ring

/-- Among integers $p \ge 3$, $p = 4$ uniquely maximizes $\frac{\log_2 p}{p + 1}$. -/
theorem rate_lt_two_fifths {p : ℕ} (hp : 3 ≤ p) (hp4 : p ≠ 4) :
    Real.logb 2 p / ((p : ℝ) + 1) < 2 / 5 := by
  have hp1_pos : (0 : ℝ) < (p : ℝ) + 1 := by positivity
  rw [div_lt_div_iff₀ hp1_pos (by norm_num)]
  rcases eq_or_lt_of_le hp with rfl | hp4_lt
  · have hpow : ((3 : ℝ) ^ (5 : ℕ)) < (2 : ℝ) ^ (8 : ℕ) := by norm_num
    have hlog : Real.logb 2 ((3 : ℝ) ^ (5 : ℕ)) < Real.logb 2 ((2 : ℝ) ^ (8 : ℕ)) :=
      Real.logb_lt_logb (by norm_num) (by positivity) hpow
    rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog
    push_cast at hlog ⊢
    linarith
  · have hp5 : 5 ≤ p := by omega
    have hnat := pow_five_lt_four_pow_succ hp5
    have hpow : ((p : ℝ) ^ (5 : ℕ)) < (4 : ℝ) ^ (p + 1) := by exact_mod_cast hnat
    have hp_pow_pos : (0 : ℝ) < (p : ℝ) ^ 5 := by positivity
    have hlog : Real.logb 2 ((p : ℝ) ^ (5 : ℕ)) < Real.logb 2 ((4 : ℝ) ^ (p + 1)) :=
      Real.logb_lt_logb (by norm_num) hp_pow_pos hpow
    have h4 : Real.logb 2 (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num)]
      norm_num
    rw [Real.logb_pow, Real.logb_pow, h4] at hlog
    push_cast at hlog ⊢
    linarith

/-- Main lower bound: there exist $C_0 > 0$ and $D_0 \in \mathbb{N}$ such that
$\frac{2}{5} d - C_0 \le \log_2 \log_2 L(d)$ for all $d \ge D_0$. -/
theorem main_lower_bound :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ D₀ : ℕ, ∀ d ≥ D₀,
      (((2 / 5 : ℝ) * (d : ℝ) - C₀ : ℝ) : EReal) ≤
        log2Log2ENat (maxThreeFreePathLength d) := by
  obtain ⟨C₀, hC₀, D₀, hbound⟩ := generalRate_lower_bound (p := 4) (by decide)
  refine ⟨C₀, hC₀, D₀, fun d hd => ?_⟩
  have h := hbound d hd
  push_cast at h
  rwa [rate_four_eq] at h

end Papers.arxiv_2608_07906

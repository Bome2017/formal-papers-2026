module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junhong Nie, Wei Zi, "Nearly optimal
   quantum circuits for Boolean oracles", arXiv:2607.28402, https://arxiv.org/abs/2607.28402.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_28402.GeneralTradeoff
public import Papers.arxiv_2607_28402.LowWeightHash
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parallel Sparse Membership Oracles (`arXiv:2607.28402`, §6.1–§6.2)

This module formalizes the parallel batched hash-membership lemmas of Section 6 of
`arXiv:2607.28402`:

* `lem_sparse_membership_rich_anc` (`lem:sparse_membership_rich_anc`, `main.tex:470-483`)
* `lem_sparse_membership_rich_anc_improved` (`lem:sparse_membership_rich_anc_improved`,
  `main.tex:528-535`)
-/

public section

namespace Papers.arxiv_2607_28402

open Cslib.Quantum Finset

private lemma fin_ne_sp {N : ℕ} {a b : Fin N} (h : a.val ≠ b.val) : a ≠ b :=
  fun heq => h (congrArg Fin.val heq)

private lemma nat_clog_le_logb_add_one_sp {k : ℕ} (hk : 2 ≤ k) :
    (Nat.clog 2 k : ℝ) ≤ Real.logb 2 (k : ℝ) + 1 := by
  have hgt : 0 < Nat.clog 2 k := Nat.clog_pos (by omega) (by omega)
  have hlt : 2 ^ (Nat.clog 2 k - 1) < k := by
    have hnot : ¬ Nat.clog 2 k ≤ Nat.clog 2 k - 1 := by omega
    have := (Nat.clog_le_iff_le_pow (by omega : 1 < 2)).not.mp hnot; omega
  have hlog : ((Nat.clog 2 k - 1 : ℕ) : ℝ) ≤ Real.logb 2 (k : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by exact_mod_cast (by omega : 0 < k))]
    exact_mod_cast le_of_lt hlt
  rw [Nat.cast_sub hgt, Nat.cast_one] at hlog; linarith

private lemma nat_cube_le_four_mul_two_pow_sp (r : ℕ) : r ^ 3 ≤ 4 * 2 ^ r := by
  induction r with
  | zero => norm_num
  | succ r ih =>
    by_cases hr : r ≤ 5
    · interval_cases r <;> norm_num
    · have h1 : (r + 1) ^ 3 ≤ 2 * r ^ 3 := by
        have : 3 * r ^ 2 + 3 * r + 1 ≤ r ^ 3 := by nlinarith
        nlinarith
      calc (r + 1) ^ 3 ≤ 2 * r ^ 3 := h1
        _ ≤ 2 * (4 * 2 ^ r) := Nat.mul_le_mul_left 2 ih
        _ = 4 * 2 ^ (r + 1) := by ring

private lemma r_mul_logb_two_r_le_sp {r : ℕ} (hr : 2 ≤ r) :
    (r : ℝ) * Real.logb 2 (2 * (r : ℝ)) ≤ 8 * ((2 : ℝ) ^ r / (2 * (r : ℝ))) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hlog_le : Real.logb 2 (2 * (r : ℝ)) ≤ (r : ℝ) := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity)]
    have hnat : ∀ m : ℕ, 2 ≤ m → 2 * m ≤ 2 ^ m := fun m => by
      induction m with
      | zero => omega
      | succ k ih =>
        intro hk
        by_cases h1 : k = 1
        · subst h1; norm_num
        · have := ih (by omega)
          have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
          omega
    exact_mod_cast hnat r hr
  rw [mul_div_assoc', le_div_iff₀ (by positivity)]
  have hcube : ((r : ℝ) ^ 3) ≤ 4 * (2 : ℝ) ^ r := by
    exact_mod_cast nat_cube_le_four_mul_two_pow_sp r
  have hmul : (r : ℝ) * Real.logb 2 (2 * (r : ℝ)) * (2 * (r : ℝ)) ≤ 2 * (r : ℝ) ^ 3 := by
    calc _ ≤ (r : ℝ) * (r : ℝ) * (2 * (r : ℝ)) := by nlinarith
      _ = 2 * (r : ℝ) ^ 3 := by ring
  linarith

/-! ### Shared 2-Half Parallel Membership Builder -/

private theorem mul_add_lt_mul {j cnt r p : ℕ} (hj : j < cnt) (hp : p < r) :
    j * r + p < cnt * r := by
  have h1 : (j + 1) * r ≤ cnt * r := Nat.mul_le_mul_right r hj
  have h2 : j * r + r = (j + 1) * r := by ring
  omega

/-- Flattens `μ` matrices `H : Fin μ → Fin r → Fin n → Bool` into a single `(μ * r) × n` matrix. -/
def stackHashMatrices {μ r n : ℕ} (H : Fin μ → Fin r → Fin n → Bool) :
    Fin (μ * r) → Fin n → Bool :=
  fun i =>
    if h : 0 < r then
      H ⟨i.val / r, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq i.isLt (mul_comm μ r))⟩
        ⟨i.val % r, Nat.mod_lt _ h⟩
    else fun _ => false

theorem rowWeight_stackHashMatrices {μ r n w : ℕ}
    (H : Fin μ → Fin r → Fin n → Bool)
    (hrow : ∀ j p, rowWeight (H j p) ≤ w) :
    ∀ i : Fin (μ * r), rowWeight (stackHashMatrices H i) ≤ w := by
  intro i
  dsimp only [stackHashMatrices]
  split_ifs with h
  · exact hrow _ _
  · rw [rowWeight_eq]; simp

private theorem linearHash_stackHashMatrices {μ r n : ℕ} (hr : 0 < r)
    (H : Fin μ → Fin r → Fin n → Bool) (x : Fin n → Bool) (j : Fin μ) (p : Fin r) :
    linearHash (stackHashMatrices H) x ⟨j.val * r + p.val, mul_add_lt_mul j.isLt p.isLt⟩ =
      linearHash (H j) x p := by
  rw [linearHash_apply, linearHash_apply]
  congr 1; funext q; congr 1
  dsimp only [stackHashMatrices]
  rw [dite_eq_left hr]
  have hdiv : (j.val * r + p.val) / r = j.val := by
    rw [mul_comm, Nat.mul_add_div hr, Nat.div_eq_of_lt p.isLt, add_zero]
  have hmod : (j.val * r + p.val) % r = p.val := by
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt p.isLt]
  exact congrFun (congrArg₂ H (Fin.ext hdiv) (Fin.ext hmod)) q

/-- Factored half-batch builder writing flags `[flagOff, flagOff + cnt)`. -/
private theorem exists_sparse_membership_half {μ n r m cnt mRem a : ℕ} (flagOff : ℕ)
    (hr : 2 ≤ r) (hflag : flagOff + cnt ≤ μ) (hm_eq : μ + cnt * r + mRem = m)
    (ha_mul : cnt * a ≤ mRem)
    (Hk : Fin cnt → Fin r → Fin n → Bool) (Yk : Fin cnt → Finset (Fin r → Bool))
    (Ch : Circuit (n + cnt * r + mRem)) (hOverH : Circuit.IsOver nctGateSet Ch)
    (hImplH : ImplementsBooleanOracle (linearHash (stackHashMatrices Hk)) Ch)
    (Cmems : Fin cnt → Circuit (r + 1 + a)) (hOverM : ∀ j, Circuit.IsOver nctGateSet (Cmems j))
    (hImplM : ∀ j, ImplementsBooleanOracle (fun v (_ : Fin 1) => decide (v ∈ Yk j)) (Cmems j))
    (Dm : ℕ) (hDepM : ∀ j, circuitDepth (Cmems j) ≤ Dm) :
    ∃ Half : Circuit (n + 1 + m),
      Circuit.IsOver nctGateSet Half ∧
      (∀ (w : Fin (n + 1 + m) → Bool),
        (∀ u : Fin (m - μ), w ⟨n + 1 + μ + u.val, by have := u.isLt; omega⟩ = false) →
        Circuit.eval Half (ket w) =
          ket (fun i =>
            if h : n + 1 + flagOff ≤ i.val ∧ i.val < n + 1 + flagOff + cnt then
              xor (w i) (decide (linearHash (Hk ⟨i.val - (n + 1 + flagOff), by omega⟩)
                (fun p => w ⟨p.val, by omega⟩) ∈ Yk ⟨i.val - (n + 1 + flagOff), by omega⟩))
            else w i)) ∧
      Half.length ≤ 2 * Ch.length + ∑ j : Fin cnt, (Cmems j).length ∧
      circuitDepth Half ≤ 2 * circuitDepth Ch + Dm := by
  let N := n + 1 + m
  let eH : Fin (n + cnt * r + mRem) ↪ Fin N :=
    finEmb (fun i =>
      if h : i.val < n then ⟨i.val, by omega⟩
      else ⟨n + 1 + μ + (i.val - n), by have := i.isLt; omega⟩) (by
      intro u v huv
      split_ifs at huv <;>
        (have hv := congrArg (Fin.val (n := N)) huv; dsimp at hv; exact Fin.ext (by omega)))
  let ChEmb : Circuit N := Circuit.mapWires eH Ch
  let eM : Fin cnt → Fin (r + 1 + a) ↪ Fin N := fun j =>
    finEmb (fun i =>
      if h1 : i.val < r then
        ⟨n + 1 + μ + j.val * r + i.val, by have := mul_add_lt_mul j.isLt h1; omega⟩
      else if h2 : i.val = r then
        ⟨n + 1 + flagOff + j.val, by have := j.isLt; omega⟩
      else
        ⟨n + 1 + μ + cnt * r + j.val * a + (i.val - (r + 1)), by
          have := mul_add_lt_mul j.isLt (show i.val - (r + 1) < a by have := i.isLt; omega)
          omega⟩) (by
      intro u v huv
      have hv := congrArg (Fin.val (n := N)) huv
      by_cases hu1 : u.val < r <;> by_cases hv1 : v.val < r
      · rw [dite_eq_left hu1, dite_eq_left hv1] at hv; dsimp only at hv; exact Fin.ext (by omega)
      · have hlt := mul_add_lt_mul j.isLt hu1
        by_cases hv2 : v.val = r
        · rw [dite_eq_left hu1, dite_eq_right hv1, dite_eq_left hv2] at hv; dsimp only at hv; omega
        · rw [dite_eq_left hu1, dite_eq_right hv1, dite_eq_right hv2] at hv; dsimp only at hv; omega
      · have hlt := mul_add_lt_mul j.isLt hv1
        by_cases hu2 : u.val = r
        · rw [dite_eq_right hu1, dite_eq_left hu2, dite_eq_left hv1] at hv; dsimp only at hv; omega
        · rw [dite_eq_right hu1, dite_eq_right hu2, dite_eq_left hv1] at hv; dsimp only at hv; omega
      · by_cases hu2 : u.val = r <;> by_cases hv2 : v.val = r
        · exact Fin.ext (by omega)
        · rw [dite_eq_right hu1, dite_eq_left hu2, dite_eq_right hv1, dite_eq_right hv2] at hv
          dsimp only at hv; omega
        · rw [dite_eq_right hu1, dite_eq_right hu2, dite_eq_right hv1, dite_eq_left hv2] at hv
          dsimp only at hv; omega
        · rw [dite_eq_right hu1, dite_eq_right hu2, dite_eq_right hv1, dite_eq_right hv2] at hv
          dsimp only at hv; exact Fin.ext (by omega))
  let CmEmb : Fin cnt → Circuit N := fun j => Circuit.mapWires (eM j) (Cmems j)
  let Cpar : Circuit N := (List.finRange cnt).flatMap CmEmb
  let Half : Circuit N := ChEmb ++ Cpar ++ ChEmb.reverse
  have hOverChE : Circuit.IsOver nctGateSet ChEmb := isOver_mapWires eH hOverH
  have hOverPar : Circuit.IsOver nctGateSet Cpar :=
    isOver_flatMap _ _ fun j _ => isOver_mapWires (eM j) (hOverM j)
  have hOverHalf : Circuit.IsOver nctGateSet Half :=
    isOver_append (isOver_append hOverChE hOverPar) (isOver_reverse hOverChE)
  -- Action of `ChEmb`.
  have hActH : ∀ (w : Fin N → Bool),
      (∀ u : Fin (m - μ), w ⟨n + 1 + μ + u.val, by have := u.isLt; omega⟩ = false) →
      Circuit.eval ChEmb (ket w) =
        ket (fun i =>
          if h : n + 1 + μ ≤ i.val ∧ i.val < n + 1 + μ + cnt * r then
            linearHash (stackHashMatrices Hk) (fun p => w ⟨p.val, by omega⟩)
              ⟨i.val - (n + 1 + μ), by omega⟩
          else w i) := by
    intro w hanc
    let x : Fin n → Bool := fun p => w ⟨p.val, by omega⟩
    let z0 : Fin (cnt * r) → Bool := fun _ => false
    have hcomp : w ∘ eH = padZero (n + cnt * r) mRem (Fin.append x z0) := by
      funext i; rw [Function.comp_apply]; dsimp only [eH]; rw [finEmb_apply]
      by_cases h1 : i.val < n
      · rw [dite_eq_left h1]
        have hi' : i = ⟨i.val, by omega⟩ := rfl
        conv_rhs => rw [hi']; rw [padZero_append_in x z0 ⟨i.val, h1⟩]
      · rw [dite_eq_right h1]
        by_cases h2 : i.val < n + cnt * r
        · have hi' : i = ⟨n + (i.val - n), by omega⟩ := Fin.ext (by dsimp; omega)
          conv_rhs => rw [hi']; rw [padZero_append_out x z0 ⟨i.val - n, by omega⟩]
          exact hanc ⟨i.val - n, by have := i.isLt; omega⟩
        · have hi' : i = ⟨n + cnt * r + (i.val - (n + cnt * r)), by have := i.isLt; omega⟩ :=
            Fin.ext (by dsimp; omega)
          conv_rhs =>
            rw [hi']; rw [padZero_append_anc x z0
              ⟨i.val - (n + cnt * r), by have hiLt := i.isLt; omega⟩]
          exact hanc ⟨i.val - n, by have := i.isLt; omega⟩
    have hsub := ((implementsBooleanOracle_iff _ _).mp hImplH) x z0
    rw [← hcomp] at hsub
    rw [eval_mapWires_ket eH Ch w _ hsub]
    congr 1; funext i
    by_cases h1 : i.val < n
    · have hie : i = eH ⟨i.val, by omega⟩ := by
        ext; dsimp only [eH]; rw [finEmb_apply]; dsimp; rw [dite_eq_left h1]
      conv_lhs => rw [hie]; rw [glue_apply_emb]
      rw [padZero_append_in x _ ⟨i.val, h1⟩]
      simp [show ¬ (n + 1 + μ ≤ i.val ∧ i.val < n + 1 + μ + cnt * r) by omega, x]
    · by_cases h2 : n + 1 + μ ≤ i.val
      · have hie : i = eH ⟨n + (i.val - (n + 1 + μ)), by have := i.isLt; omega⟩ := by
          ext; dsimp only [eH]; rw [finEmb_apply]
          rw [dite_eq_right (show ¬ (n + (i.val - (n + 1 + μ)) < n) by omega)]
          change i.val = n + 1 + μ + (n + (i.val - (n + 1 + μ)) - n); omega
        conv_lhs => rw [hie]; rw [glue_apply_emb]
        by_cases h3 : i.val < n + 1 + μ + cnt * r
        · rw [dite_eq_left ⟨h2, h3⟩]
          rw [padZero_append_out x _ ⟨i.val - (n + 1 + μ), by omega⟩]
          simp [z0, x]
        · rw [dite_eq_right (by omega)]
          have hi' : (⟨n + (i.val - (n + 1 + μ)), by have := i.isLt; omega⟩ :
              Fin (n + cnt * r + mRem)) =
              ⟨n + cnt * r + (i.val - (n + 1 + μ + cnt * r)), by have := i.isLt; omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hi', padZero_append_anc x _
            ⟨i.val - (n + 1 + μ + cnt * r), by have := i.isLt; omega⟩]
          rw [← hanc ⟨i.val - (n + 1 + μ), by have := i.isLt; omega⟩]
          congr 1; exact Fin.ext (by dsimp; omega)
      · have hnot : ∀ u, eH u ≠ i := fun u hu => by
          have hv := congrArg Fin.val hu; dsimp only [eH] at hv; rw [finEmb_apply] at hv
          split_ifs at hv <;> (dsimp at hv; omega)
        rw [glue_of_not eH _ w hnot, dite_eq_right (by omega)]
  -- Action of one embedded membership circuit `CmEmb j`.
  have hActMOne : ∀ (j : Fin cnt) (u : Fin N → Bool),
      (∀ p : Fin a, u ⟨n + 1 + μ + cnt * r + j.val * a + p.val, by
        have := mul_add_lt_mul j.isLt p.isLt; omega⟩ = false) →
      Circuit.eval (CmEmb j) (ket u) =
        ket (Function.update u ⟨n + 1 + flagOff + j.val, by have := j.isLt; omega⟩
          (xor (u ⟨n + 1 + flagOff + j.val, by have := j.isLt; omega⟩)
            (decide ((fun p : Fin r => u ⟨n + 1 + μ + j.val * r + p.val, by
              have := mul_add_lt_mul j.isLt p.isLt; omega⟩) ∈ Yk j)))) := by
    intro j u huanc
    let vj : Fin r → Bool := fun p => u ⟨n + 1 + μ + j.val * r + p.val, by
      have := mul_add_lt_mul j.isLt p.isLt; omega⟩
    let bj : Fin 1 → Bool := fun _ => u ⟨n + 1 + flagOff + j.val, by have := j.isLt; omega⟩
    have hcomp : u ∘ eM j = padZero (r + 1) a (Fin.append vj bj) := by
      funext i; rw [Function.comp_apply]; dsimp only [eM]; rw [finEmb_apply]
      by_cases h1 : i.val < r
      · rw [dite_eq_left h1]
        have hi' : i = ⟨i.val, by omega⟩ := rfl
        conv_rhs => rw [hi']; rw [padZero_append_in vj bj ⟨i.val, h1⟩]
      · rw [dite_eq_right h1]
        by_cases h2 : i.val = r
        · rw [dite_eq_left h2]
          have hi' : i = ⟨r + (0 : Fin 1).val, by omega⟩ := Fin.ext (by dsimp; omega)
          conv_rhs => rw [hi']; rw [padZero_append_out vj bj 0]
        · rw [dite_eq_right h2]
          have hi' : i = ⟨r + 1 + (i.val - (r + 1)), by have := i.isLt; omega⟩ :=
            Fin.ext (by dsimp; omega)
          conv_rhs =>
            rw [hi']; rw [padZero_append_anc vj bj ⟨i.val - (r + 1), by have := i.isLt; omega⟩]
          exact huanc ⟨i.val - (r + 1), by have := i.isLt; omega⟩
    have hsub := ((implementsBooleanOracle_iff _ _).mp (hImplM j)) vj bj
    rw [← hcomp] at hsub
    rw [eval_mapWires_ket (eM j) (Cmems j) u _ hsub]
    congr 1; funext i
    by_cases hit : i = ⟨n + 1 + flagOff + j.val, by have := j.isLt; omega⟩
    · subst hit
      have hte : (⟨n + 1 + flagOff + j.val, by have := j.isLt; omega⟩ : Fin N) =
          eM j ⟨r, by omega⟩ := by
        ext; dsimp only [eM]; rw [finEmb_apply]; dsimp
        rw [dite_eq_right (by omega), dite_eq_left rfl]
      conv_lhs => rw [hte]; rw [glue_apply_emb]
      rw [Function.update_self]
      have hi' : (⟨r, by omega⟩ : Fin (r + 1 + a)) = ⟨r + (0 : Fin 1).val, by omega⟩ := rfl
      rw [hi', padZero_append_out vj _ 0]
    · rw [Function.update_of_ne hit]
      by_cases hex : ∃ q : Fin (r + 1 + a), eM j q = i
      · rcases hex with ⟨q, rfl⟩
        rw [glue_apply_emb]
        by_cases hq1 : q.val < r
        · have hq' : q = ⟨q.val, by omega⟩ := rfl
          rw [hq', padZero_append_in vj _ ⟨q.val, hq1⟩]
          dsimp only [vj, eM]; rw [finEmb_apply]; dsimp; rw [dite_eq_left hq1]
        · by_cases hq2 : q.val = r
          · exfalso; apply hit; ext; dsimp only [eM]; rw [finEmb_apply]
            rw [dite_eq_right hq1, dite_eq_left hq2]
          · have hq' : q = ⟨r + 1 + (q.val - (r + 1)), by have := q.isLt; omega⟩ :=
              Fin.ext (by dsimp; omega)
            conv_lhs => rw [hq']; rw [padZero_append_anc vj _
              ⟨q.val - (r + 1), by have := q.isLt; omega⟩]
            have := huanc ⟨q.val - (r + 1), by have := q.isLt; omega⟩
            rw [← this]; congr 1; ext; dsimp only [eM]; rw [finEmb_apply]
            rw [dite_eq_right hq1, dite_eq_right hq2]
      · exact glue_of_not (eM j) _ u fun q hq => hex ⟨q, hq⟩
  -- Action of `Cpar` via induction on prefix length `k ≤ cnt`.
  have hActPar : ∀ (w : Fin N → Bool),
      (∀ u : Fin (m - μ), w ⟨n + 1 + μ + u.val, by have := u.isLt; omega⟩ = false) →
      let u0 : Fin N → Bool := fun i =>
        if h : n + 1 + μ ≤ i.val ∧ i.val < n + 1 + μ + cnt * r then
          linearHash (stackHashMatrices Hk) (fun p => w ⟨p.val, by omega⟩)
            ⟨i.val - (n + 1 + μ), by omega⟩
        else w i
      Circuit.eval Cpar (ket u0) =
        ket (fun i =>
          if h : n + 1 + flagOff ≤ i.val ∧ i.val < n + 1 + flagOff + cnt then
            xor (w i) (decide (linearHash (Hk ⟨i.val - (n + 1 + flagOff), by omega⟩)
              (fun p => w ⟨p.val, by omega⟩) ∈ Yk ⟨i.val - (n + 1 + flagOff), by omega⟩))
          else u0 i) := by
    intro w hanc u0
    let parSt : (k : ℕ) → k ≤ cnt → Fin N → Bool := fun k hk i =>
      if h : n + 1 + flagOff ≤ i.val ∧ i.val < n + 1 + flagOff + k then
        xor (w i) (decide (linearHash (Hk ⟨i.val - (n + 1 + flagOff), by omega⟩)
          (fun p => w ⟨p.val, by omega⟩) ∈ Yk ⟨i.val - (n + 1 + flagOff), by omega⟩))
      else u0 i
    have hStep : ∀ (k : ℕ) (hk : k ≤ cnt),
        Circuit.eval ((List.finRange k).flatMap fun j => CmEmb ⟨j.val, by have := j.isLt; omega⟩)
          (ket u0) = ket (parSt k hk) := by
      intro k hk
      induction k with
      | zero =>
        simp only [List.finRange_zero, List.flatMap_nil, Circuit.eval_nil]
        congr 1; funext i; simp [parSt]
      | succ k ih =>
        have hflat : ((List.finRange (k + 1)).flatMap fun j =>
              CmEmb ⟨j.val, by have := j.isLt; omega⟩) =
            ((List.finRange k).flatMap fun j => CmEmb ⟨j.val, by have := j.isLt; omega⟩) ++
            CmEmb ⟨k, by omega⟩ := by
          rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
            List.append_nil, List.flatMap_map]; rfl
        rw [hflat, Circuit.eval_append, ih (by omega)]
        let jk : Fin cnt := ⟨k, by omega⟩
        have hanc_k : ∀ p : Fin a, parSt k (by omega)
            ⟨n + 1 + μ + cnt * r + jk.val * a + p.val, by
              have := mul_add_lt_mul jk.isLt p.isLt; omega⟩ = false := by
          intro p
          have hlt := mul_add_lt_mul jk.isLt p.isLt
          simp only [parSt, show ¬ (n + 1 + flagOff ≤ n + 1 + μ + cnt * r + jk.val * a + p.val ∧
            n + 1 + μ + cnt * r + jk.val * a + p.val < n + 1 + flagOff + k) by omega, ↓reduceDIte,
            u0, show ¬ (n + 1 + μ ≤ n + 1 + μ + cnt * r + jk.val * a + p.val ∧
            n + 1 + μ + cnt * r + jk.val * a + p.val < n + 1 + μ + cnt * r) by omega]
          rw [← hanc ⟨cnt * r + jk.val * a + p.val, by omega⟩]
          congr 1; exact Fin.ext (by dsimp; omega)
        rw [hActMOne jk _ hanc_k]
        congr 1; funext i
        have hv_eq : (fun p : Fin r => parSt k (by omega)
            ⟨n + 1 + μ + jk.val * r + p.val, by
              have := mul_add_lt_mul jk.isLt p.isLt; omega⟩) =
            linearHash (Hk jk) (fun q => w ⟨q.val, by omega⟩) := by
          funext p
          have hlt := mul_add_lt_mul jk.isLt p.isLt
          dsimp only [parSt, u0]
          rw [dite_eq_right (by omega), dite_eq_left (by omega)]
          have hidx : (⟨n + 1 + μ + jk.val * r + p.val - (n + 1 + μ), by omega⟩ : Fin (cnt * r)) =
              ⟨jk.val * r + p.val, hlt⟩ := Fin.ext (by dsimp; omega)
          rw [hidx]
          exact linearHash_stackHashMatrices (by omega) Hk _ jk p
        rw [hv_eq]
        by_cases hik : i = ⟨n + 1 + flagOff + k, by omega⟩
        · subst hik
          rw [Function.update_self]
          dsimp only [parSt, u0, jk]
          rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
          congr 1; congr 1
          have hjk_eq : (⟨n + 1 + flagOff + k - (n + 1 + flagOff), by omega⟩ : Fin cnt) =
              ⟨k, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hjk_eq]
        · rw [Function.update_of_ne hik]
          have hne_val : i.val ≠ n + 1 + flagOff + k := fun h => hik (Fin.ext h)
          dsimp only [parSt]
          by_cases h1 : n + 1 + flagOff ≤ i.val ∧ i.val < n + 1 + flagOff + k
          · rw [dite_eq_left h1, dite_eq_left (by omega)]
          · rw [dite_eq_right h1, dite_eq_right (by omega)]
    have hcp : Cpar = (List.finRange cnt).flatMap fun j => CmEmb ⟨j.val, j.isLt⟩ := rfl
    rw [hcp, hStep cnt le_rfl]
  -- Assemble `Half = ChEmb ++ Cpar ++ ChEmb.reverse`.
  refine ⟨Half, hOverHalf, ?_, ?_, ?_⟩
  · intro w hanc
    let wOut : Fin N → Bool := fun i =>
      if h : n + 1 + flagOff ≤ i.val ∧ i.val < n + 1 + flagOff + cnt then
        xor (w i) (decide (linearHash (Hk ⟨i.val - (n + 1 + flagOff), by omega⟩)
          (fun p => w ⟨p.val, by omega⟩) ∈ Yk ⟨i.val - (n + 1 + flagOff), by omega⟩))
      else w i
    have hancOut : ∀ u : Fin (m - μ),
        wOut ⟨n + 1 + μ + u.val, by have := u.isLt; omega⟩ = false := fun u => by
      simp only [wOut, show ¬ (n + 1 + flagOff ≤ n + 1 + μ + u.val ∧
        n + 1 + μ + u.val < n + 1 + flagOff + cnt) by omega, ↓reduceDIte]
      exact hanc u
    have hwOut_in : ∀ (p : Fin n) (hp : p.val < N), wOut ⟨p.val, hp⟩ = w ⟨p.val, hp⟩ := by
      intro p hp
      simp only [wOut, show ¬ (n + 1 + flagOff ≤ p.val ∧
        p.val < n + 1 + flagOff + cnt) by have := p.isLt; omega, ↓reduceDIte]
    have hBack : Circuit.eval ChEmb (ket wOut) =
        ket (fun i =>
          if h : n + 1 + flagOff ≤ i.val ∧ i.val < n + 1 + flagOff + cnt then
            xor (w i) (decide (linearHash (Hk ⟨i.val - (n + 1 + flagOff), by omega⟩)
              (fun p => w ⟨p.val, by omega⟩) ∈ Yk ⟨i.val - (n + 1 + flagOff), by omega⟩))
          else
            if h2 : n + 1 + μ ≤ i.val ∧ i.val < n + 1 + μ + cnt * r then
              linearHash (stackHashMatrices Hk) (fun p => w ⟨p.val, by omega⟩)
                ⟨i.val - (n + 1 + μ), by omega⟩
            else w i) := by
      rw [hActH wOut hancOut]
      congr 1; funext i
      by_cases h1 : n + 1 + flagOff ≤ i.val ∧ i.val < n + 1 + flagOff + cnt
      · rw [dite_eq_right (by omega), dite_eq_left h1]; dsimp only [wOut]; rw [dite_eq_left h1]
      · rw [dite_eq_right h1]
        by_cases h2 : n + 1 + μ ≤ i.val ∧ i.val < n + 1 + μ + cnt * r
        · rw [dite_eq_left h2, dite_eq_left h2]; simp_rw [hwOut_in]
        · rw [dite_eq_right h2, dite_eq_right h2]; dsimp only [wOut]; rw [dite_eq_right h1]
    dsimp only [Half]
    rw [Circuit.eval_append, Circuit.eval_append, hActH w hanc, hActPar w hanc, ← hBack,
      eval_reverse_eval_of_isOver_nct hOverChE]
  · -- Size bound of `Half`.
    dsimp only [Half, ChEmb, Cpar, CmEmb]
    simp only [List.length_append, List.length_reverse, Circuit.mapWires, List.length_map,
      List.length_flatMap]
    have hsum : ((List.finRange cnt).map fun j => (Cmems j).length).sum =
        ∑ j : Fin cnt, (Cmems j).length := by rw [← Fin.sum_univ_def]
    rw [hsum]; omega
  · -- Depth bound of `Half`.
    have hDepPar : circuitDepth Cpar ≤ Dm := by
      refine circuitDepth_flatMap_le_of_pairwise_disjoint (List.finRange cnt) CmEmb ?_ ?_
      · intro j _
        dsimp only [CmEmb]; rw [circuitDepth_mapWires]; exact hDepM j
      · refine List.Pairwise.imp_of_mem ?_ (List.nodup_finRange cnt)
        intro j1 j2 _ _ hne
        rw [circuitsDisjoint_iff, Finset.disjoint_left]
        intro q h1 h2
        rcases mem_circuitWires.mp h1 with ⟨g1, hg1, hqg1⟩
        rcases mem_circuitWires.mp h2 with ⟨g2, hg2, hqg2⟩
        rcases List.mem_map.mp hg1 with ⟨g1', _, rfl⟩
        rcases List.mem_map.mp hg2 with ⟨g2', _, rfl⟩
        rw [wireSet_mapWires] at hqg1 hqg2
        rcases Finset.mem_map.mp hqg1 with ⟨u1, _, rfl⟩
        rcases Finset.mem_map.mp hqg2 with ⟨u2, _, hu2⟩
        have hv := congrArg Fin.val hu2
        dsimp only [eM] at hv; rw [finEmb_apply, finEmb_apply] at hv
        have hj1 := j1.isLt; have hj2 := j2.isLt
        have hne_val : j1.val ≠ j2.val := fun h => hne (Fin.ext h)
        by_cases h1 : u1.val < r
        · have hlt1 := mul_add_lt_mul (cnt := j1.val + 1) (Nat.lt_succ_self _) h1
          have hlt1' := mul_add_lt_mul hj1 h1
          by_cases h2 : u2.val < r
          · have hlt2 := mul_add_lt_mul (cnt := j2.val + 1) (Nat.lt_succ_self _) h2
            rw [dite_eq_left h2, dite_eq_left h1] at hv; dsimp only at hv
            rcases lt_or_gt_of_ne hne_val with hlt | hgt
            · have : (j1.val + 1) * r ≤ j2.val * r := Nat.mul_le_mul_right r hlt; omega
            · have : (j2.val + 1) * r ≤ j1.val * r := Nat.mul_le_mul_right r hgt; omega
          · by_cases h2' : u2.val = r
            · rw [dite_eq_right h2, dite_eq_left h2', dite_eq_left h1] at hv; dsimp only at hv
              omega
            · rw [dite_eq_right h2, dite_eq_right h2', dite_eq_left h1] at hv; dsimp only at hv
              omega
        · by_cases h1' : u1.val = r
          · by_cases h2 : u2.val < r
            · have hlt2' := mul_add_lt_mul hj2 h2
              rw [dite_eq_left h2, dite_eq_right h1, dite_eq_left h1'] at hv; dsimp only at hv
              omega
            · by_cases h2' : u2.val = r
              · rw [dite_eq_right h2, dite_eq_left h2', dite_eq_right h1, dite_eq_left h1'] at hv
                dsimp only at hv; omega
              · rw [dite_eq_right h2, dite_eq_right h2', dite_eq_right h1, dite_eq_left h1'] at hv
                dsimp only at hv; omega
          · by_cases h2 : u2.val < r
            · have hlt2' := mul_add_lt_mul hj2 h2
              rw [dite_eq_left h2, dite_eq_right h1, dite_eq_right h1'] at hv; dsimp only at hv
              omega
            · by_cases h2' : u2.val = r
              · rw [dite_eq_right h2, dite_eq_left h2', dite_eq_right h1, dite_eq_right h1'] at hv
                dsimp only at hv; omega
              · rw [dite_eq_right h2, dite_eq_right h2', dite_eq_right h1, dite_eq_right h1'] at hv
                dsimp only at hv
                have hu1 : u1.val - (r + 1) < a := by have := u1.isLt; omega
                have hu2' : u2.val - (r + 1) < a := by have := u2.isLt; omega
                have hlt1 := mul_add_lt_mul (cnt := j1.val + 1) (Nat.lt_succ_self _) hu1
                have hlt2 := mul_add_lt_mul (cnt := j2.val + 1) (Nat.lt_succ_self _) hu2'
                rcases lt_or_gt_of_ne hne_val with hlt | hgt
                · have : (j1.val + 1) * a ≤ j2.val * a := Nat.mul_le_mul_right a hlt; omega
                · have : (j2.val + 1) * a ≤ j1.val * a := Nat.mul_le_mul_right a hgt; omega
    have hDepChE : circuitDepth ChEmb = circuitDepth Ch := circuitDepth_mapWires eH Ch
    have hDepRev : circuitDepth ChEmb.reverse = circuitDepth ChEmb :=
      circuitDepth_reverse ChEmb (arity_pos_of_isOver_nct hOverChE)
    have hDepHalf : circuitDepth Half ≤ circuitDepth ChEmb + circuitDepth Cpar +
        circuitDepth ChEmb.reverse := by
      dsimp only [Half]
      exact (circuitDepth_append_le _ _).trans (Nat.add_le_add_right (circuitDepth_append_le _ _) _)
    omega

/-- Core 2-half membership circuit builder parameterized by the two half-batch linear-hash circuits
and per-hash membership circuits. Works for ALL `μ * (r + 1) < m` (`1 ≤ μ`, `2 ≤ r`). -/
private theorem exists_sparse_membership_core {μ n r m m1_rem m2_rem a1 a2 : ℕ}
    (hμ : 1 ≤ μ) (hr : 2 ≤ r) (hm : μ * (r + 1) < m)
    (hm1_eq : μ + (μ / 2) * r + m1_rem = m)
    (hm2_eq : μ + (μ - μ / 2) * r + m2_rem = m)
    (ha1_mul : (μ / 2) * a1 ≤ m1_rem)
    (ha2_mul : (μ - μ / 2) * a2 ≤ m2_rem)
    (H : Fin μ → Fin r → Fin n → Bool)
    (Y : Fin μ → Finset (Fin r → Bool))
    (Ch1 : Circuit (n + (μ / 2) * r + m1_rem))
    (Ch2 : Circuit (n + (μ - μ / 2) * r + m2_rem))
    (hOverH1 : Circuit.IsOver nctGateSet Ch1)
    (hOverH2 : Circuit.IsOver nctGateSet Ch2)
    (hImplH1 : ImplementsBooleanOracle
      (linearHash (stackHashMatrices (fun j : Fin (μ / 2) => H ⟨j.val, by have := j.isLt; omega⟩)))
      Ch1)
    (hImplH2 : ImplementsBooleanOracle
      (linearHash (stackHashMatrices (fun j : Fin (μ - μ / 2) =>
        H ⟨μ / 2 + j.val, by have := j.isLt; omega⟩))) Ch2)
    (Cmems1 : Fin (μ / 2) → Circuit (r + 1 + a1))
    (Cmems2 : Fin (μ - μ / 2) → Circuit (r + 1 + a2))
    (hOverM1 : ∀ j, Circuit.IsOver nctGateSet (Cmems1 j))
    (hOverM2 : ∀ j, Circuit.IsOver nctGateSet (Cmems2 j))
    (hImplM1 : ∀ j, ImplementsBooleanOracle
      (fun v (_ : Fin 1) => decide (v ∈ Y ⟨j.val, by have := j.isLt; omega⟩)) (Cmems1 j))
    (hImplM2 : ∀ j, ImplementsBooleanOracle
      (fun v (_ : Fin 1) => decide (v ∈ Y ⟨μ / 2 + j.val, by have := j.isLt; omega⟩)) (Cmems2 j))
    (D1 D2 : ℕ)
    (hDepM1 : ∀ j, circuitDepth (Cmems1 j) ≤ D1)
    (hDepM2 : ∀ j, circuitDepth (Cmems2 j) ≤ D2) :
    ∃ C : Circuit (n + 1 + m),
      Circuit.IsOver nctGateSet C ∧
      ImplementsBooleanOracle
        (fun x (_ : Fin 1) => finAll fun j : Fin μ => decide (linearHash (H j) x ∈ Y j)) C ∧
      C.length ≤
        4 * Ch1.length + 4 * Ch2.length +
          2 * (∑ j : Fin (μ / 2), (Cmems1 j).length) +
          2 * (∑ j : Fin (μ - μ / 2), (Cmems2 j).length) + (160 * μ + 64) ∧
      circuitDepth C ≤
        4 * circuitDepth Ch1 + 4 * circuitDepth Ch2 + 2 * D1 + 2 * D2 +
          (160 * Nat.clog 2 (μ + 2) + 64) := by
  let N := n + 1 + m
  let μ₁ := μ / 2
  let μ₂ := μ - μ₁
  let H1 : Fin μ₁ → Fin r → Fin n → Bool := fun j => H ⟨j.val, by have := j.isLt; omega⟩
  let H2 : Fin μ₂ → Fin r → Fin n → Bool := fun j => H ⟨μ₁ + j.val, by have := j.isLt; omega⟩
  have hμ1_le : μ₁ ≤ μ := Nat.div_le_self μ 2
  have hμ2_pos : 1 ≤ μ₂ := by omega
  -- Instantiate both halves and the `μ`-controlled Toffoli.
  obtain ⟨Half1, hOverHalf1, hActHalf1, hLenHalf1, hDepHalf1⟩ :=
    exists_sparse_membership_half 0 hr (by omega) hm1_eq ha1_mul H1
      (fun j => Y ⟨j.val, by have := j.isLt; omega⟩) Ch1 hOverH1 hImplH1 Cmems1 hOverM1 hImplM1
      D1 hDepM1
  obtain ⟨Half2, hOverHalf2, hActHalf2, hLenHalf2, hDepHalf2⟩ :=
    exists_sparse_membership_half μ₁ hr (by omega) hm2_eq ha2_mul H2
      (fun j => Y ⟨μ₁ + j.val, by have := j.isLt; omega⟩) Ch2 hOverH2 hImplH2 Cmems2 hOverM2 hImplM2
      D2 hDepM2
  obtain ⟨Ctof, hOverTof, hEvalTof, hLenTof, hDepTof⟩ := exists_toffoli_one_ancilla μ
  have hm_ge_μ1 : μ + 1 ≤ m := by nlinarith
  let eTof : Fin (μ + 2) ↪ Fin N :=
    finEmb (fun i =>
      if h1 : i.val < μ then ⟨n + 1 + i.val, by omega⟩
      else if h2 : i.val = μ then ⟨n, by omega⟩
      else ⟨n + 1 + μ, by omega⟩) (by
      intro u v huv
      split_ifs at huv <;>
        (have hv := congrArg (Fin.val (n := N)) huv; dsimp at hv; exact Fin.ext (by omega)))
  let TofEmb : Circuit N := Circuit.mapWires eTof Ctof
  let C : Circuit N := (Half1 ++ Half2) ++ TofEmb ++ (Half1 ++ Half2).reverse
  have hOverBoth : Circuit.IsOver nctGateSet (Half1 ++ Half2) :=
    isOver_append hOverHalf1 hOverHalf2
  have hOverTofE : Circuit.IsOver nctGateSet TofEmb := isOver_mapWires eTof hOverTof
  have hOverC : Circuit.IsOver nctGateSet C :=
    isOver_append (isOver_append hOverBoth hOverTofE) (isOver_reverse hOverBoth)
  refine ⟨C, hOverC, ?_, ?_, ?_⟩
  · rw [implementsBooleanOracle_iff]
    intro x b
    let stInit : Bool → Fin N → Bool := fun t0 =>
      padZero (n + 1) m (Fin.append x (fun _ => t0))
    let stFlags : Bool → Fin N → Bool := fun t0 i =>
      if h1 : i.val < n then x ⟨i.val, h1⟩
      else if h2 : i.val = n then t0
      else if h3 : i.val < n + 1 + μ then
        decide (linearHash (H ⟨i.val - (n + 1), by omega⟩) x ∈ Y ⟨i.val - (n + 1), by omega⟩)
      else false
    have hBothAct : ∀ t0 : Bool,
        Circuit.eval (Half1 ++ Half2) (ket (stInit t0)) = ket (stFlags t0) := by
      intro t0
      have hanc0 : ∀ u : Fin (m - μ),
          stInit t0 ⟨n + 1 + μ + u.val, by have := u.isLt; omega⟩ = false := fun u => by
        dsimp only [stInit]
        have h' : (⟨n + 1 + μ + u.val, by have := u.isLt; omega⟩ : Fin N) =
            ⟨n + 1 + (μ + u.val), by have := u.isLt; omega⟩ := Fin.ext (by dsimp; omega)
        rw [h', padZero_append_anc x _ ⟨μ + u.val, by have := u.isLt; omega⟩]
      have hxin0 : (fun p : Fin n => stInit t0 ⟨p.val, by omega⟩) = x := by
        funext p; dsimp only [stInit]; exact padZero_append_in x _ p
      rw [Circuit.eval_append, hActHalf1 (stInit t0) hanc0]
      let wMid : Fin N → Bool := fun i =>
        if h : n + 1 + 0 ≤ i.val ∧ i.val < n + 1 + 0 + μ₁ then
          xor (stInit t0 i)
            (decide (linearHash (H1 ⟨i.val - (n + 1 + 0), by omega⟩)
              (fun p => stInit t0 ⟨p.val, by omega⟩) ∈
                Y ⟨(⟨i.val - (n + 1 + 0), by omega⟩ : Fin μ₁).val, by omega⟩))
        else stInit t0 i
      have hanc1 : ∀ u : Fin (m - μ),
          wMid ⟨n + 1 + μ + u.val, by have := u.isLt; omega⟩ = false := fun u => by
        dsimp only [wMid]; rw [dite_eq_right (by omega)]; exact hanc0 u
      change Circuit.eval Half2 (ket wMid) = ket (stFlags t0)
      rw [hActHalf2 wMid hanc1]
      congr 1; funext i
      have hxin1 : ∀ (p : Fin n) (hp : p.val < N), wMid ⟨p.val, hp⟩ = x p := by
        intro p hp; dsimp only [wMid]; rw [dite_eq_right (by have := p.isLt; omega)]
        exact padZero_append_in x _ p
      by_cases h1 : i.val < n
      · rw [dite_eq_right (by omega)]; dsimp only [wMid]; rw [dite_eq_right (by omega)]
        dsimp only [stFlags, stInit]; rw [dite_eq_left h1]
        have hi' : i = ⟨i.val, by omega⟩ := rfl
        conv_lhs => rw [hi']; rw [padZero_append_in x _ ⟨i.val, h1⟩]
      · by_cases h2 : i.val = n
        · rw [dite_eq_right (by omega)]; dsimp only [wMid]; rw [dite_eq_right (by omega)]
          dsimp only [stFlags, stInit]; rw [dite_eq_right h1, dite_eq_left h2]
          have hi' : i = ⟨n + (0 : Fin 1).val, by omega⟩ := Fin.ext (by dsimp; omega)
          conv_lhs => rw [hi']; rw [padZero_append_out x _ 0]
        · by_cases h3 : i.val < n + 1 + μ₁
          · rw [dite_eq_right (by omega)]; dsimp only [wMid]; rw [dite_eq_left (by omega)]
            simp only [stFlags, h1, h2, show i.val < n + 1 + μ by omega, ↓reduceDIte, hxin0]
            have hi0 : stInit t0 i = false := by
              dsimp only [stInit]
              have hi' : i = ⟨n + 1 + (i.val - (n + 1)), by have := i.isLt; omega⟩ :=
                Fin.ext (by dsimp; omega)
              rw [hi', padZero_append_anc x _ ⟨i.val - (n + 1), by have := i.isLt; omega⟩]
            rw [hi0, Bool.false_xor]
          · by_cases h4 : i.val < n + 1 + μ
            · rw [dite_eq_left (by omega)]
              simp_rw [hxin1]
              dsimp only [wMid]; rw [dite_eq_right (by omega)]
              simp only [stFlags, h1, h2, h4, ↓reduceDIte]
              have hi0 : stInit t0 i = false := by
                dsimp only [stInit]
                have hi' : i = ⟨n + 1 + (i.val - (n + 1)), by have := i.isLt; omega⟩ :=
                  Fin.ext (by dsimp; omega)
                rw [hi', padZero_append_anc x _ ⟨i.val - (n + 1), by have := i.isLt; omega⟩]
              rw [hi0, Bool.false_xor]
              have hidx : (⟨μ₁ + (i.val - (n + 1 + μ₁)), by omega⟩ : Fin μ) =
                  ⟨i.val - (n + 1), by omega⟩ := Fin.ext (by dsimp; omega)
              apply decide_eq_decide.mpr; dsimp only [H2]; rw [hidx]
            · rw [dite_eq_right (by omega)]; dsimp only [wMid]; rw [dite_eq_right (by omega)]
              simp only [stFlags, h1, h2, h4, ↓reduceDIte]
              have hi' : i = ⟨n + 1 + μ + (i.val - (n + 1 + μ)), by have := i.isLt; omega⟩ :=
                Fin.ext (by dsimp; omega)
              rw [hi']; exact hanc0 ⟨i.val - (n + 1 + μ), by have := i.isLt; omega⟩
    -- Action of `TofEmb` on `stFlags (b 0)`.
    have hTofAct : Circuit.eval TofEmb (ket (stFlags (b 0))) =
        ket (stFlags (xor (b 0) (finAll fun j : Fin μ => decide (linearHash (H j) x ∈ Y j)))) := by
      have heAnc : eTof ⟨μ + 1, by omega⟩ = ⟨n + 1 + μ, by omega⟩ := by
        ext; dsimp only [eTof]; rw [finEmb_apply]; dsimp
        rw [dite_eq_right (by omega), dite_eq_right (by omega)]
      have hsub := hEvalTof (stFlags (b 0) ∘ eTof) (by
        simp only [Function.comp_apply, heAnc, stFlags, show ¬ (n + 1 + μ < n) by omega,
          show ¬ (n + 1 + μ = n) by omega, show ¬ (n + 1 + μ < n + 1 + μ) by omega, ↓reduceDIte])
      rw [eval_mapWires_ket eTof Ctof _ _ hsub]
      congr 1; funext i
      by_cases hin : i.val = n
      · have hie : i = eTof ⟨μ, by omega⟩ := by
          ext; dsimp only [eTof]; rw [finEmb_apply]; dsimp
          rw [dite_eq_right (by omega), dite_eq_left rfl]; exact hin
        conv_lhs => rw [hie]; rw [glue_apply_emb, Function.update_self, Function.comp_apply, ← hie]
        dsimp only [stFlags]
        rw [dite_eq_right (by omega), dite_eq_left hin, dite_eq_right (by omega), dite_eq_left hin]
        congr 1; apply Bool.eq_iff_iff.mpr
        rw [prefixAnd_eq_true_iff, finAll_eq_true_iff]
        constructor
        · intro hall j
          have hj := hall j
          have hej : eTof ⟨j.val, by have := j.isLt; omega⟩ = ⟨n + 1 + j.val, by omega⟩ := by
            ext; dsimp only [eTof]; rw [finEmb_apply]; dsimp; rw [dite_eq_left j.isLt]
          simp only [Function.comp_apply, hej, show ¬ (n + 1 + j.val < n) by omega,
            show ¬ (n + 1 + j.val = n) by omega, show n + 1 + j.val < n + 1 + μ by omega,
            ↓reduceDIte] at hj
          have hjeq : (⟨n + 1 + j.val - (n + 1), by omega⟩ : Fin μ) = j := Fin.ext (by dsimp; omega)
          rwa [hjeq] at hj
        · intro hall j
          have hej : eTof ⟨j.val, by have := j.isLt; omega⟩ = ⟨n + 1 + j.val, by omega⟩ := by
            ext; dsimp only [eTof]; rw [finEmb_apply]; dsimp; rw [dite_eq_left j.isLt]
          simp only [Function.comp_apply, hej, show ¬ (n + 1 + j.val < n) by omega,
            show ¬ (n + 1 + j.val = n) by omega, show n + 1 + j.val < n + 1 + μ by omega,
            ↓reduceDIte]
          have hjeq : (⟨n + 1 + j.val - (n + 1), by omega⟩ : Fin μ) = j := Fin.ext (by dsimp; omega)
          rw [hjeq]; exact hall j
      · have hsame : stFlags (b 0) i =
            stFlags (xor (b 0) (finAll fun j : Fin μ => decide (linearHash (H j) x ∈ Y j))) i := by
          simp [stFlags, hin]
        rw [← hsame]
        by_cases hex : ∃ u : Fin (μ + 2), eTof u = i
        · rcases hex with ⟨u, rfl⟩
          rw [glue_apply_emb]
          have hne_u : u ≠ ⟨μ, by omega⟩ := fun h => by
            apply hin; subst h; dsimp only [eTof]; rw [finEmb_apply]; dsimp
            rw [dite_eq_right (by omega), dite_eq_left rfl]
          rw [Function.update_of_ne hne_u, Function.comp_apply]
        · exact glue_of_not eTof _ _ fun u hu => hex ⟨u, hu⟩
    have hInit0 : padZero (n + 1) m (Fin.append x b) = stInit (b 0) := by
      have hb : b = fun _ : Fin 1 => b 0 := by funext j; rw [Fin.eq_zero j]
      rw [hb]
    have hTarget : padZero (n + 1) m
          (Fin.append x (fun j =>
            xor (b j) (finAll fun r : Fin μ => decide (linearHash (H r) x ∈ Y r)))) =
        stInit (xor (b 0) (finAll fun r : Fin μ => decide (linearHash (H r) x ∈ Y r))) := by
      have hb : (fun j : Fin 1 =>
          xor (b j) (finAll fun r : Fin μ => decide (linearHash (H r) x ∈ Y r))) =
          fun _ : Fin 1 =>
            xor (b 0) (finAll fun r : Fin μ => decide (linearHash (H r) x ∈ Y r)) := by
        funext j; rw [Fin.eq_zero j]
      rw [hb]
    rw [hInit0, hTarget]
    dsimp only [C]
    rw [Circuit.eval_append, Circuit.eval_append, hBothAct (b 0), hTofAct,
      ← hBothAct (xor (b 0) (finAll fun r : Fin μ => decide (linearHash (H r) x ∈ Y r))),
      eval_reverse_eval_of_isOver_nct hOverBoth]
  -- Size bound.
  · dsimp only [C, TofEmb]
    simp only [List.length_append, List.length_reverse, Circuit.mapWires, List.length_map]
    omega
  -- Depth bound.
  · have hDepTofE : circuitDepth TofEmb = circuitDepth Ctof := circuitDepth_mapWires eTof Ctof
    have hDepBoth : circuitDepth (Half1 ++ Half2) ≤ circuitDepth Half1 + circuitDepth Half2 :=
      circuitDepth_append_le Half1 Half2
    have hDepRev : circuitDepth (Half1 ++ Half2).reverse = circuitDepth (Half1 ++ Half2) :=
      circuitDepth_reverse _ (arity_pos_of_isOver_nct hOverBoth)
    have d1 := circuitDepth_append_le ((Half1 ++ Half2) ++ TofEmb) (Half1 ++ Half2).reverse
    have d2 := circuitDepth_append_le (Half1 ++ Half2) TofEmb
    dsimp only [C] at d1 d2 ⊢
    omega

/-! ### Shared per-half membership circuit construction -/

private theorem exists_half_membership_circuits {c_max C_tr D_tr : ℝ}
    (hc : 0 < c_max) (hCtr : 0 < C_tr) (hDtr : 0 < D_tr)
    (hTrade : ∀ (n b m : ℕ), 1 ≤ n → 1 ≤ b → 1 ≤ m →
      (m : ℝ) ≤ (3 * c_max) * ((2 : ℝ) ^ n / (n : ℝ)) →
      ∀ f : (Fin n → Bool) → (Fin b → Bool),
        ∃ C : Circuit (n + b + m),
          Circuit.IsOver nctGateSet C ∧
          ImplementsBooleanOracle f C ∧
          (C.length : ℝ) ≤ C_tr * ((b : ℝ) * (2 : ℝ) ^ n / Real.logb 2 ((n + m : ℕ) : ℝ)) ∧
          (circuitDepth C : ℝ) ≤ D_tr * ((b : ℝ) * (2 : ℝ) ^ n / ((n + m : ℕ) : ℝ)))
    {μ r m : ℕ} (hμ : 1 ≤ μ) (hr : 2 ≤ r) (hm_lb : μ * (r + 1) < m)
    (hm_ub : (m : ℝ) ≤ c_max * ((μ : ℝ) * ((2 : ℝ) ^ r / (r : ℝ))))
    (Y : Fin μ → Finset (Fin r → Bool))
    (cnt flagOff mRem : ℕ) (hcnt : 1 ≤ cnt) (hcnt_le : cnt ≤ μ)
    (hcnt_ge : μ ≤ 3 * cnt) (hflag : flagOff + cnt ≤ μ)
    (hm_eq : μ + cnt * r + mRem = m) (ha_pos : 1 ≤ mRem / cnt) :
    let a := mRem / cnt
    ∃ (Cmems : Fin cnt → Circuit (r + 1 + a)),
      (∀ j, Circuit.IsOver nctGateSet (Cmems j)) ∧
      (∀ j, ImplementsBooleanOracle
        (fun v (_ : Fin 1) => decide (v ∈ Y ⟨flagOff + j.val, by have := j.isLt; omega⟩))
        (Cmems j)) ∧
      (∀ j, ((Cmems j).length : ℝ) ≤
        3 * C_tr * ((2 : ℝ) ^ r / Real.logb 2 ((m : ℝ) / (μ : ℝ)))) ∧
      (∀ j, (circuitDepth (Cmems j) : ℝ) ≤
        3 * D_tr * (((μ : ℝ) * (2 : ℝ) ^ r) / (m : ℝ))) := by
  intro a
  have hμ_pos : (0 : ℝ) < (μ : ℝ) := by exact_mod_cast (by omega : 0 < μ)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by nlinarith : 0 < m)
  have ha_ub : (a : ℝ) ≤ (3 * c_max) * ((2 : ℝ) ^ r / (r : ℝ)) := by
    have h1 : cnt * a ≤ m := (Nat.mul_div_le mRem cnt).trans (by omega)
    have h1R : (cnt : ℝ) * (a : ℝ) ≤ (m : ℝ) := by exact_mod_cast h1
    have hcnt_pos : (0 : ℝ) < (cnt : ℝ) := by exact_mod_cast (by omega : 0 < cnt)
    have h3 : (μ : ℝ) ≤ 3 * (cnt : ℝ) := by exact_mod_cast hcnt_ge
    have h2 : (cnt : ℝ) * (a : ℝ) ≤ (3 * (cnt : ℝ)) * (c_max * ((2 : ℝ) ^ r / (r : ℝ))) := by
      calc (cnt : ℝ) * (a : ℝ) ≤ (m : ℝ) := h1R
        _ ≤ c_max * ((μ : ℝ) * ((2 : ℝ) ^ r / (r : ℝ))) := hm_ub
        _ ≤ c_max * ((3 * (cnt : ℝ)) * ((2 : ℝ) ^ r / (r : ℝ))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right h3 (by positivity)) (le_of_lt hc)
        _ = (3 * (cnt : ℝ)) * (c_max * ((2 : ℝ) ^ r / (r : ℝ))) := by ring
    nlinarith
  have hra_lb : (m : ℝ) ≤ 3 * (μ : ℝ) * ((r + a : ℕ) : ℝ) := by
    have hdm : mRem < (a + 1) * cnt := by
      have := Nat.lt_div_mul_add (a := mRem) (b := cnt) (by omega)
      dsimp only [a]; nlinarith
    have hm_sub : m - μ = cnt * r + mRem := by omega
    have h1 : m - μ < (r + a + 1) * cnt := by rw [hm_sub]; nlinarith
    have h2 : r + a + 1 ≤ 2 * (r + a) := by omega
    have h3μ : 3 * μ ≤ m := by nlinarith
    have h3 : 2 * m ≤ 3 * (m - μ) := by omega
    have h4 : m ≤ 3 * cnt * (r + a) := by nlinarith
    have h5 : m ≤ 3 * μ * (r + a) := h4.trans (by
      have := Nat.mul_le_mul_left 3 hcnt_le; exact Nat.mul_le_mul_right _ this)
    exact_mod_cast h5
  have hlog_ra_ge1 : (1 : ℝ) ≤ Real.logb 2 ((r + a : ℕ) : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by exact_mod_cast (by omega : 0 < r + a))]
    norm_num; exact_mod_cast (by omega : 2 ≤ r + a)
  have hlog_cmp : Real.logb 2 ((m : ℝ) / (μ : ℝ)) ≤ 3 * Real.logb 2 ((r + a : ℕ) : ℝ) := by
    have hdiv_le : (m : ℝ) / (μ : ℝ) ≤ 3 * ((r + a : ℕ) : ℝ) := by
      rw [div_le_iff₀ hμ_pos]; linarith
    calc Real.logb 2 ((m : ℝ) / (μ : ℝ))
        ≤ Real.logb 2 (3 * ((r + a : ℕ) : ℝ)) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) hdiv_le
      _ = Real.logb 2 3 + Real.logb 2 ((r + a : ℕ) : ℝ) :=
          Real.logb_mul (by norm_num) (by exact_mod_cast (by omega : r + a ≠ 0))
      _ ≤ 2 + Real.logb 2 ((r + a : ℕ) : ℝ) := by
          have h34 : Real.logb 2 (3 : ℝ) ≤ 2 := by
            rw [Real.logb_le_iff_le_rpow (by norm_num) (by norm_num)]; norm_num
          linarith
      _ ≤ 3 * Real.logb 2 ((r + a : ℕ) : ℝ) := by linarith
  have hlog_mμ_pos : 0 < Real.logb 2 ((m : ℝ) / (μ : ℝ)) := by
    have hge2 : (2 : ℝ) ≤ (m : ℝ) / (μ : ℝ) := by
      rw [le_div_iff₀ hμ_pos]; exact_mod_cast (by nlinarith : 2 * μ ≤ m)
    have h1 : (1 : ℝ) ≤ Real.logb 2 ((m : ℝ) / (μ : ℝ)) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]; norm_num; exact hge2
    linarith
  have hOne : ∀ j : Fin cnt,
      ∃ Cj : Circuit (r + 1 + a),
        Circuit.IsOver nctGateSet Cj ∧
        ImplementsBooleanOracle
          (fun v (_ : Fin 1) => decide (v ∈ Y ⟨flagOff + j.val, by have := j.isLt; omega⟩)) Cj ∧
        (Cj.length : ℝ) ≤ 3 * C_tr * ((2 : ℝ) ^ r / Real.logb 2 ((m : ℝ) / (μ : ℝ))) ∧
        (circuitDepth Cj : ℝ) ≤ 3 * D_tr * (((μ : ℝ) * (2 : ℝ) ^ r) / (m : ℝ)) := by
    intro j
    obtain ⟨Cj, hOv, hIm, hLn, hDp⟩ := hTrade r 1 a (by omega) le_rfl ha_pos ha_ub
      (fun v _ => decide (v ∈ Y ⟨flagOff + j.val, by have := j.isLt; omega⟩))
    refine ⟨Cj, hOv, hIm, ?_, ?_⟩
    · have hdiv : (2 : ℝ) ^ r / Real.logb 2 ((r + a : ℕ) : ℝ) ≤
          3 * ((2 : ℝ) ^ r / Real.logb 2 ((m : ℝ) / (μ : ℝ))) := by
        rw [mul_div_assoc', div_le_div_iff₀ (by linarith) hlog_mμ_pos]
        calc (2 : ℝ) ^ r * Real.logb 2 ((m : ℝ) / (μ : ℝ))
            ≤ (2 : ℝ) ^ r * (3 * Real.logb 2 ((r + a : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left hlog_cmp (by positivity)
          _ = 3 * (2 : ℝ) ^ r * Real.logb 2 ((r + a : ℕ) : ℝ) := by ring
      calc (Cj.length : ℝ) ≤ C_tr * ((1 : ℝ) * (2 : ℝ) ^ r / Real.logb 2 ((r + a : ℕ) : ℝ)) := by
            simpa using hLn
        _ = C_tr * ((2 : ℝ) ^ r / Real.logb 2 ((r + a : ℕ) : ℝ)) := by ring
        _ ≤ C_tr * (3 * ((2 : ℝ) ^ r / Real.logb 2 ((m : ℝ) / (μ : ℝ)))) :=
            mul_le_mul_of_nonneg_left hdiv (le_of_lt hCtr)
        _ = 3 * C_tr * ((2 : ℝ) ^ r / Real.logb 2 ((m : ℝ) / (μ : ℝ))) := by ring
    · have hdiv : (2 : ℝ) ^ r / ((r + a : ℕ) : ℝ) ≤
          3 * (((μ : ℝ) * (2 : ℝ) ^ r) / (m : ℝ)) := by
        rw [mul_div_assoc', div_le_div_iff₀ (by exact_mod_cast (by omega : 0 < r + a)) hm_pos]
        calc (2 : ℝ) ^ r * (m : ℝ)
            ≤ (2 : ℝ) ^ r * (3 * (μ : ℝ) * ((r + a : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left hra_lb (by positivity)
          _ = 3 * ((μ : ℝ) * (2 : ℝ) ^ r) * ((r + a : ℕ) : ℝ) := by ring
      calc (circuitDepth Cj : ℝ) ≤ D_tr * ((1 : ℝ) * (2 : ℝ) ^ r / ((r + a : ℕ) : ℝ)) := by
            simpa using hDp
        _ = D_tr * ((2 : ℝ) ^ r / ((r + a : ℕ) : ℝ)) := by ring
        _ ≤ D_tr * (3 * (((μ : ℝ) * (2 : ℝ) ^ r) / (m : ℝ))) :=
            mul_le_mul_of_nonneg_left hdiv (le_of_lt hDtr)
        _ = 3 * D_tr * (((μ : ℝ) * (2 : ℝ) ^ r) / (m : ℝ)) := by ring
  choose Cmems hOv hIm hLn hDp using hOne
  exact ⟨Cmems, hOv, hIm, hLn, hDp⟩

private theorem half_rem_bounds {μ r m : ℕ} (hμ : 1 ≤ μ) (hr : 2 ≤ r) (hm : μ * (r + 1) < m) :
    μ + (μ / 2) * r + (m - μ - (μ / 2) * r) = m ∧
    μ + (μ - μ / 2) * r + (m - μ - (μ - μ / 2) * r) = m ∧
    μ - μ / 2 ≤ m - μ - (μ - μ / 2) * r ∧
    (1 ≤ μ / 2 → μ / 2 ≤ m - μ - (μ / 2) * r ∧ m ≤ 18 * (m - μ - (μ / 2) * r)) ∧
    (2 ≤ μ → m ≤ 18 * (m - μ - (μ - μ / 2) * r)) := by
  have hμr : μ + μ * r < m := by nlinarith
  have hsum : (μ / 2) * r + (μ - μ / 2) * r = μ * r := by
    rw [← Nat.add_mul, Nat.add_sub_of_le (Nat.div_le_self μ 2)]
  refine ⟨by omega, by omega, ?_, ?_, ?_⟩
  · by_cases h1 : μ = 1
    · subst h1; omega
    · have h2 : 1 ≤ μ / 2 := by omega
      have h3 : μ - μ / 2 ≤ 2 * (μ / 2) := by omega
      have h4 : 2 * (μ / 2) ≤ (μ / 2) * r := by nlinarith
      omega
  · intro h1
    have h2 : μ / 2 ≤ (μ - μ / 2) * r := by
      have : μ / 2 ≤ μ - μ / 2 := by omega
      nlinarith
    refine ⟨by omega, ?_⟩
    by_cases hbig : 2 * μ * (r + 1) ≤ m
    · have : 2 * (μ + (μ / 2) * r) ≤ 2 * (μ + μ * r) := by omega
      have : 2 * (μ + μ * r) = 2 * μ * (r + 1) := by ring
      omega
    · have hlt : m < 2 * μ * (r + 1) := by omega
      have := Nat.mul_le_mul (show μ ≤ 3 * (μ - μ / 2) by omega) (show r + 1 ≤ 2 * r by omega)
      have : 2 * μ * (r + 1) ≤ 12 * ((μ - μ / 2) * r) := by linarith
      omega
  · intro h2
    by_cases hbig : 3 * μ * (r + 1) ≤ m
    · have : 3 * (μ + (μ - μ / 2) * r) ≤ 3 * (μ + μ * r) := by omega
      have : 3 * (μ + μ * r) = 3 * μ * (r + 1) := by ring
      omega
    · have hlt : m < 3 * μ * (r + 1) := by omega
      have := Nat.mul_le_mul (show μ ≤ 3 * (μ / 2) by omega) (show r + 1 ≤ 2 * r by omega)
      have : 3 * μ * (r + 1) ≤ 18 * ((μ / 2) * r) := by linarith
      omega

private theorem scaled_hash_frac_le {c k μ r m mRem L : ℝ}
    (hc : 0 < c) (hk0 : 0 ≤ k) (hk : k ≤ μ) (hr : 0 < r) (hL : 0 ≤ L) (hm : 0 < m)
    (hmr : 0 ≤ mRem) (hdenom : c + m ≤ 18 * (c + mRem)) :
    (c * (k * r) * L) / (c + mRem) ≤ 18 * ((μ * c * r * L) / (c + m)) := by
  have hμ0 : 0 ≤ μ := le_trans hk0 hk
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
  have hnum : c * (k * r) * L ≤ μ * c * r * L := by
    have h1 : k * (c * r * L) ≤ μ * (c * r * L) := mul_le_mul_of_nonneg_right hk (by positivity)
    linarith only [h1]
  calc c * (k * r) * L * (c + m)
      ≤ (μ * c * r * L) * (18 * (c + mRem)) :=
        mul_le_mul hnum hdenom (by positivity) (by positivity)
    _ = 18 * (μ * c * r * L) * (c + mRem) := by ring

private theorem combine_mem_size_bound {μ μ₁ μ₂ c r m : ℕ}
    (hμ : 1 ≤ μ) (hc : 2 ≤ c) (hr : 2 ≤ r) (hm : μ * (r + 1) < m) (hμ_sum_nat : μ₁ + μ₂ = μ)
    {C_hs C_tr : ℝ} (hChs : 0 < C_hs) (hCtr : 0 < C_tr)
    {lenC lenH1 lenH2 sum1 sum2 : ℝ}
    (hLenR : lenC ≤ 4 * lenH1 + 4 * lenH2 + 2 * sum1 + 2 * sum2 + (160 * (μ : ℝ) + 64))
    (hH1 : lenH1 ≤ C_hs * ((μ₁ : ℝ) * (c : ℝ) * (r : ℝ)))
    (hH2 : lenH2 ≤ C_hs * ((μ₂ : ℝ) * (c : ℝ) * (r : ℝ)))
    (hS1 : sum1 ≤ (μ₁ : ℝ) * (3 * C_tr * ((2 : ℝ) ^ r / Real.logb 2 ((m : ℝ) / (μ : ℝ)))))
    (hS2 : sum2 ≤ (μ₂ : ℝ) * (3 * C_tr * ((2 : ℝ) ^ r / Real.logb 2 ((m : ℝ) / (μ : ℝ))))) :
    lenC ≤ (4 * C_hs + 6 * C_tr + 224) * ((μ : ℝ) * (c : ℝ) * (r : ℝ) +
      ((μ : ℝ) * (2 : ℝ) ^ r) / Real.logb 2 ((m : ℝ) / (μ : ℝ))) := by
  have hμ_pos : (0 : ℝ) < (μ : ℝ) := by exact_mod_cast (by omega : 0 < μ)
  have hμ_sum : (μ₁ : ℝ) + (μ₂ : ℝ) = (μ : ℝ) := by exact_mod_cast hμ_sum_nat
  have hμ_le : 160 * (μ : ℝ) + 64 ≤ 224 * ((μ : ℝ) * (c : ℝ) * (r : ℝ)) := by
    have h1 : (1 : ℝ) ≤ (c : ℝ) * (r : ℝ) := by
      have : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
      have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      nlinarith
    have : (1 : ℝ) ≤ (μ : ℝ) := by exact_mod_cast hμ
    nlinarith
  have hlog_mμ_pos : 0 < Real.logb 2 ((m : ℝ) / (μ : ℝ)) := by
    have hge2 : (2 : ℝ) ≤ (m : ℝ) / (μ : ℝ) := by
      rw [le_div_iff₀ hμ_pos]; exact_mod_cast (by nlinarith : 2 * μ ≤ m)
    have h1 : (1 : ℝ) ≤ Real.logb 2 ((m : ℝ) / (μ : ℝ)) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]; norm_num; exact hge2
    linarith
  have hterm1_nn : 0 ≤ (μ : ℝ) * (c : ℝ) * (r : ℝ) := by positivity
  have hterm2_nn : 0 ≤ ((μ : ℝ) * (2 : ℝ) ^ r) / Real.logb 2 ((m : ℝ) / (μ : ℝ)) := by positivity
  have hmul_sum : (μ₁ : ℝ) * (3 * C_tr * ((2 : ℝ) ^ r / Real.logb 2 ((m : ℝ) / (μ : ℝ)))) +
      (μ₂ : ℝ) * (3 * C_tr * ((2 : ℝ) ^ r / Real.logb 2 ((m : ℝ) / (μ : ℝ)))) =
      3 * C_tr * (((μ : ℝ) * (2 : ℝ) ^ r) / Real.logb 2 ((m : ℝ) / (μ : ℝ))) := by
    calc _ = ((μ₁ : ℝ) + (μ₂ : ℝ)) *
          (3 * C_tr * ((2 : ℝ) ^ r / Real.logb 2 ((m : ℝ) / (μ : ℝ)))) := by ring
      _ = (μ : ℝ) * (3 * C_tr * ((2 : ℝ) ^ r / Real.logb 2 ((m : ℝ) / (μ : ℝ)))) := by rw [hμ_sum]
      _ = 3 * C_tr * (((μ : ℝ) * (2 : ℝ) ^ r) / Real.logb 2 ((m : ℝ) / (μ : ℝ))) := by ring
  have hhash_sum : C_hs * ((μ₁ : ℝ) * (c : ℝ) * (r : ℝ)) + C_hs * ((μ₂ : ℝ) * (c : ℝ) * (r : ℝ)) =
      C_hs * ((μ : ℝ) * (c : ℝ) * (r : ℝ)) := by
    calc _ = C_hs * (((μ₁ : ℝ) + (μ₂ : ℝ)) * (c : ℝ) * (r : ℝ)) := by ring
      _ = C_hs * ((μ : ℝ) * (c : ℝ) * (r : ℝ)) := by rw [hμ_sum]
  nlinarith only [hLenR, hH1, hH2, hS1, hS2, hμ_le, hmul_sum, hhash_sum,
    hterm1_nn, hterm2_nn, hChs, hCtr]

private theorem combine_mem_depth_bound {μ c r m depC depH1 depH2 D_mem : ℕ}
    (hμ : 1 ≤ μ) (hc : 2 ≤ c) (hr : 2 ≤ r) (hm : 0 < m)
    {C_hd D_tr : ℝ} (hChd : 0 < C_hd) (hDtr : 0 < D_tr)
    (hlog_ge1 : (1 : ℝ) ≤ Real.logb 2 ((μ : ℝ) * (c : ℝ) * (r : ℝ)))
    (hDepC : depC ≤ 4 * depH1 + 4 * depH2 + 2 * D_mem + 2 * D_mem + (160 * Nat.clog 2 (μ + 2) + 64))
    (hH1 : (depH1 : ℝ) ≤ 18 * C_hd *
      (((μ : ℝ) * (c : ℝ) * (r : ℝ) * Real.logb 2 (c : ℝ)) / ((c : ℝ) + (m : ℝ)) +
        Real.logb 2 ((μ : ℝ) * (c : ℝ) * (r : ℝ))))
    (hH2 : (depH2 : ℝ) ≤ 18 * C_hd *
      (((μ : ℝ) * (c : ℝ) * (r : ℝ) * Real.logb 2 (c : ℝ)) / ((c : ℝ) + (m : ℝ)) +
        ((μ : ℝ) * (2 : ℝ) ^ r) / (m : ℝ) + Real.logb 2 ((μ : ℝ) * (c : ℝ) * (r : ℝ))))
    (hDmem : (D_mem : ℝ) ≤ 3 * D_tr * (((μ : ℝ) * (2 : ℝ) ^ r) / (m : ℝ))) :
    (depC : ℝ) ≤ (144 * C_hd + 12 * D_tr + 480) *
      (((μ : ℝ) * (c : ℝ) * (r : ℝ) * Real.logb 2 (c : ℝ)) / ((c : ℝ) + (m : ℝ)) +
        ((μ : ℝ) * (2 : ℝ) ^ r) / (m : ℝ) + Real.logb 2 ((μ : ℝ) * (c : ℝ) * (r : ℝ))) := by
  have hDepR : (depC : ℝ) ≤ 4 * (depH1 : ℝ) + 4 * (depH2 : ℝ) + 4 * (D_mem : ℝ) +
      (160 * (Nat.clog 2 (μ + 2) : ℝ) + 64) := by
    have : depC ≤ 4 * depH1 + 4 * depH2 + 4 * D_mem + (160 * Nat.clog 2 (μ + 2) + 64) := by omega
    exact_mod_cast this
  have hclog_μ : (Nat.clog 2 (μ + 2) : ℝ) ≤ 2 * Real.logb 2 ((μ : ℝ) * (c : ℝ) * (r : ℝ)) := by
    have h1 := nat_clog_le_logb_add_one_sp (k := μ + 2) (by omega)
    have hle : ((μ + 2 : ℕ) : ℝ) ≤ (μ : ℝ) * (c : ℝ) * (r : ℝ) := by
      have hcr : 4 ≤ c * r := by nlinarith
      have h3 : μ + 2 ≤ μ * (c * r) := by nlinarith
      rw [← mul_assoc] at h3; exact_mod_cast h3
    have h2 : Real.logb 2 ((μ + 2 : ℕ) : ℝ) ≤ Real.logb 2 ((μ : ℝ) * (c : ℝ) * (r : ℝ)) :=
      Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast (by omega : 0 < μ + 2)) hle
    linarith only [h1, h2, hlog_ge1]
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
  have hlogc : (1 : ℝ) ≤ Real.logb 2 (c : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hc_pos]; norm_num; exact_mod_cast hc
  have hnn1 : 0 ≤ ((μ : ℝ) * (c : ℝ) * (r : ℝ) * Real.logb 2 (c : ℝ)) / ((c : ℝ) + (m : ℝ)) := by
    have : 0 ≤ Real.logb 2 (c : ℝ) := by linarith
    positivity
  have hnn2 : 0 ≤ ((μ : ℝ) * (2 : ℝ) ^ r) / (m : ℝ) := by positivity
  nlinarith only [hDepR, hH1, hH2, hDmem, hclog_μ, hlog_ge1, hnn1, hnn2, hChd, hDtr]

private theorem hash_half2_depth_ub {μ c r m : ℕ}
    (hμ : 1 ≤ μ) (hc : 2 ≤ c) (hr : 2 ≤ r) (hm_lb : μ * (r + 1) < m)
    {C_hd depH2 L2 : ℝ} (hChd : 0 < C_hd)
    (hlog_ge1 : (1 : ℝ) ≤ Real.logb 2 ((μ : ℝ) * (c : ℝ) * (r : ℝ)))
    (hlog2 : L2 ≤ Real.logb 2 ((μ : ℝ) * (c : ℝ) * (r : ℝ)))
    (hDepH2 : depH2 ≤ C_hd *
      (((c : ℝ) * (((μ - μ / 2) * r : ℕ) : ℝ) * Real.logb 2 (c : ℝ)) /
        ((c : ℝ) + ((m - μ - (μ - μ / 2) * r : ℕ) : ℝ)) + L2)) :
    depH2 ≤ 18 * C_hd *
      (((μ : ℝ) * (c : ℝ) * (r : ℝ) * Real.logb 2 (c : ℝ)) / ((c : ℝ) + (m : ℝ)) +
        ((μ : ℝ) * (2 : ℝ) ^ r) / (m : ℝ) + Real.logb 2 ((μ : ℝ) * (c : ℝ) * (r : ℝ))) := by
  let μ₂ := μ - μ / 2
  let m2_rem := m - μ - μ₂ * r
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    have : 0 < μ * (r + 1) := Nat.mul_pos (by omega) (by omega)
    exact_mod_cast (by omega : 0 < m)
  have hlogc_ge1 : (1 : ℝ) ≤ Real.logb 2 (c : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hc_pos]; norm_num; exact_mod_cast hc
  have hμ2R : (μ₂ : ℝ) ≤ (μ : ℝ) := by exact_mod_cast (by omega : μ₂ ≤ μ)
  have hrem2 := (half_rem_bounds hμ hr hm_lb).2.2.2.2
  have hfrac : ((c : ℝ) * ((μ₂ * r : ℕ) : ℝ) * Real.logb 2 (c : ℝ)) / ((c : ℝ) + (m2_rem : ℝ)) ≤
      18 * (((μ : ℝ) * (c : ℝ) * (r : ℝ) * Real.logb 2 (c : ℝ)) / ((c : ℝ) + (m : ℝ)) +
        ((μ : ℝ) * (2 : ℝ) ^ r) / (m : ℝ)) := by
    by_cases hcase : m ≤ 18 * m2_rem
    · have hdenom : (c : ℝ) + (m : ℝ) ≤ 18 * ((c : ℝ) + (m2_rem : ℝ)) := by
        have : (m : ℝ) ≤ 18 * (m2_rem : ℝ) := by exact_mod_cast hcase
        linarith
      have h1 : ((c : ℝ) * ((μ₂ * r : ℕ) : ℝ) * Real.logb 2 (c : ℝ)) / ((c : ℝ) + (m2_rem : ℝ)) ≤
          18 * (((μ : ℝ) * (c : ℝ) * (r : ℝ) * Real.logb 2 (c : ℝ)) / ((c : ℝ) + (m : ℝ))) := by
        push_cast
        exact scaled_hash_frac_le hc_pos (Nat.cast_nonneg _) hμ2R hr_pos
          (by linarith) hm_pos (by positivity) hdenom
      have hnn : 0 ≤ ((μ : ℝ) * (2 : ℝ) ^ r) / (m : ℝ) := by positivity
      linarith only [h1, hnn]
    · have hμeq1 : μ = 1 := by by_contra hne; exact hcase (hrem2 (by omega))
      have hm_le2r : m ≤ 2 * r := by
        by_contra hgt; apply hcase; dsimp only [m2_rem, μ₂]; rw [hμeq1] at *; omega
      have hμ2eq1 : μ₂ = 1 := by dsimp only [μ₂]; omega
      have hbase : ((c : ℝ) * ((μ₂ * r : ℕ) : ℝ) * Real.logb 2 (c : ℝ)) /
            ((c : ℝ) + (m2_rem : ℝ)) ≤ (r : ℝ) * Real.logb 2 (c : ℝ) := by
        rw [hμ2eq1, one_mul, div_le_iff₀ (by positivity)]
        have hcm' : (c : ℝ) ≤ (c : ℝ) + (m2_rem : ℝ) := by
          linarith [Nat.cast_nonneg (α := ℝ) m2_rem]
        calc (c : ℝ) * (r : ℝ) * Real.logb 2 (c : ℝ)
            = (c : ℝ) * ((r : ℝ) * Real.logb 2 (c : ℝ)) := by ring
          _ ≤ ((c : ℝ) + (m2_rem : ℝ)) * ((r : ℝ) * Real.logb 2 (c : ℝ)) :=
              mul_le_mul_of_nonneg_right hcm' (by positivity)
          _ = (r : ℝ) * Real.logb 2 (c : ℝ) * ((c : ℝ) + (m2_rem : ℝ)) := by ring
      by_cases hcr : 2 * r ≤ c
      · have hcm : (c : ℝ) + (m : ℝ) ≤ 2 * (c : ℝ) := by
          have : c + m ≤ 2 * c := by omega
          exact_mod_cast this
        have h1 : (r : ℝ) * Real.logb 2 (c : ℝ) ≤
            2 * (((μ : ℝ) * (c : ℝ) * (r : ℝ) * Real.logb 2 (c : ℝ)) / ((c : ℝ) + (m : ℝ))) := by
          rw [hμeq1, Nat.cast_one, one_mul, mul_div_assoc', le_div_iff₀ (by positivity)]
          calc (r : ℝ) * Real.logb 2 (c : ℝ) * ((c : ℝ) + (m : ℝ))
              ≤ (r : ℝ) * Real.logb 2 (c : ℝ) * (2 * (c : ℝ)) :=
                mul_le_mul_of_nonneg_left hcm (by positivity)
            _ = 2 * ((c : ℝ) * (r : ℝ) * Real.logb 2 (c : ℝ)) := by ring
        have hnn1 : 0 ≤ ((μ : ℝ) * (2 : ℝ) ^ r) / (m : ℝ) := by positivity
        have hnn2 : 0 ≤ ((μ : ℝ) * (c : ℝ) * (r : ℝ) * Real.logb 2 (c : ℝ)) /
            ((c : ℝ) + (m : ℝ)) := by positivity
        linarith only [hbase, h1, hnn1, hnn2]
      · have hlog_le : Real.logb 2 (c : ℝ) ≤ Real.logb 2 (2 * (r : ℝ)) :=
          Real.logb_le_logb_of_le (by norm_num) hc_pos (by exact_mod_cast (by omega : c ≤ 2 * r))
        have h1 : (r : ℝ) * Real.logb 2 (c : ℝ) ≤ 8 * ((2 : ℝ) ^ r / (m : ℝ)) := by
          calc (r : ℝ) * Real.logb 2 (c : ℝ)
              ≤ (r : ℝ) * Real.logb 2 (2 * (r : ℝ)) :=
                mul_le_mul_of_nonneg_left hlog_le (by positivity)
            _ ≤ 8 * ((2 : ℝ) ^ r / (2 * (r : ℝ))) := r_mul_logb_two_r_le_sp hr
            _ ≤ 8 * ((2 : ℝ) ^ r / (m : ℝ)) := by
                refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
                exact div_le_div_of_nonneg_left (by positivity) hm_pos (by exact_mod_cast hm_le2r)
        rw [hμeq1, Nat.cast_one, one_mul, one_mul]
        have hnnA : 0 ≤ ((c : ℝ) * (r : ℝ) * Real.logb 2 (c : ℝ)) / ((c : ℝ) + (m : ℝ)) := by
          positivity
        have hnnB : 0 ≤ (2 : ℝ) ^ r / (m : ℝ) := by positivity
        linarith only [hbase, h1, hnnA, hnnB]
  calc depH2
      ≤ C_hd * (((c : ℝ) * ((μ₂ * r : ℕ) : ℝ) * Real.logb 2 (c : ℝ)) /
          ((c : ℝ) + (m2_rem : ℝ)) + L2) := hDepH2
    _ ≤ C_hd * (18 * (((μ : ℝ) * (c : ℝ) * (r : ℝ) * Real.logb 2 (c : ℝ)) /
          ((c : ℝ) + (m : ℝ)) + ((μ : ℝ) * (2 : ℝ) ^ r) / (m : ℝ) +
          Real.logb 2 ((μ : ℝ) * (c : ℝ) * (r : ℝ)))) :=
        mul_le_mul_of_nonneg_left (by linarith only [hfrac, hlog2, hlog_ge1]) (le_of_lt hChd)
    _ = 18 * C_hd * _ := by ring

/-! ### Lemma `lem:sparse_membership_rich_anc` (`main.tex:470-483`) -/

/-- **Lemma (`lem:sparse_membership_rich_anc`, `main.tex:470-483`)**:
For any upper-bound constant `c_max > 0`, given `μ ≥ 1` linear maps `H_j : 𝔽₂ⁿ → 𝔽₂ʳ` (`n ≥ 2`,
`r ≥ 2`) and subsets `Y_j ⊆ 𝔽₂ʳ`, with `μ (r + 1) < m ≤ c_max · μ · (2^r / r)` clean ancillas,
the batched membership conjunction `⋀_{j=1}^μ [H_j(x) ∈ Y_j]` can be implemented over `nctGateSet`
in `O(μ n r + μ 2^r / log₂(m / μ))` size and
`O(μ n r log₂ n / (n + m) + μ 2^r / m + log₂(μ n r))` depth. -/
theorem lem_sparse_membership_rich_anc (c_max : ℝ) (hc : 0 < c_max) :
    ∃ C_s C_d : ℝ, 0 < C_s ∧ 0 < C_d ∧
      ∀ (μ n r m : ℕ), 1 ≤ μ → 2 ≤ n → 2 ≤ r →
        μ * (r + 1) < m → (m : ℝ) ≤ c_max * ((μ : ℝ) * ((2 : ℝ) ^ r / (r : ℝ))) →
        ∀ (H : Fin μ → Fin r → Fin n → Bool) (Y : Fin μ → Finset (Fin r → Bool)),
          ∃ C : Circuit (n + 1 + m),
            Circuit.IsOver nctGateSet C ∧
            ImplementsBooleanOracle
              (fun x (_ : Fin 1) =>
                finAll fun j : Fin μ => decide (linearHash (H j) x ∈ Y j)) C ∧
            (C.length : ℝ) ≤
              C_s * ((μ : ℝ) * (n : ℝ) * (r : ℝ) +
                ((μ : ℝ) * (2 : ℝ) ^ r) / Real.logb 2 ((m : ℝ) / (μ : ℝ))) ∧
            (circuitDepth C : ℝ) ≤
              C_d * (((μ : ℝ) * (n : ℝ) * (r : ℝ) * Real.logb 2 (n : ℝ)) /
                  ((n : ℝ) + (m : ℝ)) +
                ((μ : ℝ) * (2 : ℝ) ^ r) / (m : ℝ) +
                Real.logb 2 ((μ : ℝ) * (n : ℝ) * (r : ℝ))) := by
  obtain ⟨C_hs, C_hd, hChs, hChd, hHash⟩ := lem_hash_tradeoff
  obtain ⟨C_tr, D_tr, hCtr, hDtr, hTrade⟩ := thm_general_tradeoff (3 * c_max) (by positivity)
  let C_s : ℝ := 4 * C_hs + 6 * C_tr + 224
  let C_d : ℝ := 144 * C_hd + 12 * D_tr + 480
  refine ⟨C_s, C_d, by positivity, by positivity,
    fun μ n r m hμ hn hr hm_lb hm_ub H Y => ?_⟩
  let μ₁ := μ / 2
  let μ₂ := μ - μ₁
  let m1_rem := m - μ - μ₁ * r
  let m2_rem := m - μ - μ₂ * r
  let a1 := if μ₁ = 0 then 0 else m1_rem / μ₁
  let a2 := m2_rem / μ₂
  let H1 : Fin μ₁ → Fin r → Fin n → Bool := fun j => H ⟨j.val, by have := j.isLt; omega⟩
  let H2 : Fin μ₂ → Fin r → Fin n → Bool := fun j => H ⟨μ₁ + j.val, by have := j.isLt; omega⟩
  have hμ_pos : (0 : ℝ) < (μ : ℝ) := by exact_mod_cast (by omega : 0 < μ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by nlinarith : 0 < m)
  have hlogn_ge1 : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hn_pos]; norm_num; exact_mod_cast hn
  have hlogμnr_ge1 : (1 : ℝ) ≤ Real.logb 2 ((μ : ℝ) * (n : ℝ) * (r : ℝ)) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]; norm_num
    have h1 : (2 : ℝ) ≤ (μ : ℝ) * (n : ℝ) := by
      have : (1 : ℝ) ≤ (μ : ℝ) := by exact_mod_cast hμ
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith
    have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    nlinarith
  obtain ⟨hm1_eq, hm2_eq, hm2_ge, hrem1, hrem2⟩ := half_rem_bounds hμ hr hm_lb
  have ha1_mul : μ₁ * a1 ≤ m1_rem := by
    by_cases h0 : μ₁ = 0
    · simp [h0]
    · dsimp only [a1]; rw [ite_eq_right h0]; exact Nat.mul_div_le _ _
  have ha2_mul : μ₂ * a2 ≤ m2_rem := Nat.mul_div_le _ _
  -- Common `r + a_k` and `a_k` bounds for any nonempty half `cnt ∈ {μ₁, μ₂}`.
  have hHalfMem := exists_half_membership_circuits hc hCtr hDtr hTrade hμ hr hm_lb hm_ub Y
  -- Build Half 2 membership circuits and Half 2 hash circuit.
  have ha2_pos : 1 ≤ a2 := Nat.div_pos hm2_ge (by omega)
  have hμ2_ge : μ ≤ 3 * μ₂ := by dsimp only [μ₂, μ₁]; omega
  obtain ⟨Cmems2, hOverM2, hImplM2, hLenM2, hDepM2⟩ :=
    hHalfMem μ₂ μ₁ m2_rem (by omega) (by omega) hμ2_ge (by omega) hm2_eq ha2_pos
  obtain ⟨Ch2, hOverH2, hImplH2, hLenH2, hDepH2⟩ :=
    hHash n (μ₂ * r) m2_rem hn (by nlinarith) (stackHashMatrices H2)
  -- Build Half 1 circuits (`μ₁ = 0` gives empty circuits; `μ₁ ≥ 1` calls `hHash` & `hHalfMem`).
  have hHalf1Build :
      ∃ (Ch1 : Circuit (n + μ₁ * r + m1_rem))
        (Cmems1 : Fin μ₁ → Circuit (r + 1 + a1)),
        Circuit.IsOver nctGateSet Ch1 ∧
        ImplementsBooleanOracle (linearHash (stackHashMatrices H1)) Ch1 ∧
        (Ch1.length : ℝ) ≤ C_hs * ((μ₁ : ℝ) * (n : ℝ) * (r : ℝ)) ∧
        (circuitDepth Ch1 : ℝ) ≤
          18 * C_hd * (((μ : ℝ) * (n : ℝ) * (r : ℝ) * Real.logb 2 (n : ℝ)) / ((n : ℝ) + (m : ℝ)) +
            Real.logb 2 ((μ : ℝ) * (n : ℝ) * (r : ℝ))) ∧
        (∀ j, Circuit.IsOver nctGateSet (Cmems1 j)) ∧
        (∀ j, ImplementsBooleanOracle
          (fun v (_ : Fin 1) => decide (v ∈ Y ⟨j.val, by have := j.isLt; omega⟩)) (Cmems1 j)) ∧
        (∀ j, ((Cmems1 j).length : ℝ) ≤
          3 * C_tr * ((2 : ℝ) ^ r / Real.logb 2 ((m : ℝ) / (μ : ℝ)))) ∧
        (∀ j, (circuitDepth (Cmems1 j) : ℝ) ≤
          3 * D_tr * (((μ : ℝ) * (2 : ℝ) ^ r) / (m : ℝ))) := by
    by_cases hμ1_0 : μ₁ = 0
    · refine ⟨[], fun j => Fin.elim0 (hμ1_0 ▸ j), isOver_nil _, ?_,
        by simp only [List.length_nil, CharP.cast_eq_zero]; positivity,
        by simp only [circuitDepth_nil, CharP.cast_eq_zero]; positivity,
        fun j => Fin.elim0 (hμ1_0 ▸ j), fun j => Fin.elim0 (hμ1_0 ▸ j),
        fun j => Fin.elim0 (hμ1_0 ▸ j), fun j => Fin.elim0 (hμ1_0 ▸ j)⟩
      rw [implementsBooleanOracle_iff]; intro x t
      simp only [Circuit.eval_nil]
      congr 1; congr 1; congr 1; funext j; exact Fin.elim0 (by simpa [hμ1_0] using j)
    · have hμ1_pos : 1 ≤ μ₁ := by omega
      have hμ1_ge : μ ≤ 3 * μ₁ := by dsimp only [μ₁]; omega
      have ha1_eq : a1 = m1_rem / μ₁ := ite_eq_right hμ1_0
      obtain ⟨hm1_ge, hm1_lb⟩ := hrem1 hμ1_pos
      have ha1_pos : 1 ≤ m1_rem / μ₁ := Nat.div_pos hm1_ge hμ1_pos
      have hM1 : ∃ Cmems1 : Fin μ₁ → Circuit (r + 1 + a1),
          (∀ j, Circuit.IsOver nctGateSet (Cmems1 j)) ∧
          (∀ j, ImplementsBooleanOracle
            (fun v (_ : Fin 1) => decide (v ∈ Y ⟨0 + j.val, by have := j.isLt; omega⟩))
            (Cmems1 j)) ∧
          (∀ j, ((Cmems1 j).length : ℝ) ≤
            3 * C_tr * ((2 : ℝ) ^ r / Real.logb 2 ((m : ℝ) / (μ : ℝ)))) ∧
          (∀ j, (circuitDepth (Cmems1 j) : ℝ) ≤
            3 * D_tr * (((μ : ℝ) * (2 : ℝ) ^ r) / (m : ℝ))) := by
        rw [ha1_eq]; exact hHalfMem μ₁ 0 m1_rem hμ1_pos (by omega) hμ1_ge (by omega) hm1_eq ha1_pos
      obtain ⟨Cmems1, hOvM1, hImM1, hLnM1, hDpM1⟩ := hM1
      obtain ⟨Ch1, hOvH1, hImH1, hLnH1, hDpH1⟩ :=
        hHash n (μ₁ * r) m1_rem hn (by nlinarith) (stackHashMatrices H1)
      have hdep1 : (circuitDepth Ch1 : ℝ) ≤
          18 * C_hd * (((μ : ℝ) * (n : ℝ) * (r : ℝ) * Real.logb 2 (n : ℝ)) / ((n : ℝ) + (m : ℝ)) +
            Real.logb 2 ((μ : ℝ) * (n : ℝ) * (r : ℝ))) := by
        have hdenom : (n : ℝ) + (m : ℝ) ≤ 18 * ((n : ℝ) + (m1_rem : ℝ)) := by
          have : (m : ℝ) ≤ 18 * (m1_rem : ℝ) := by exact_mod_cast hm1_lb
          linarith
        have hμ1R : (μ₁ : ℝ) ≤ (μ : ℝ) := by exact_mod_cast (by omega : μ₁ ≤ μ)
        have hdiv : ((n : ℝ) * ((μ₁ * r : ℕ) : ℝ) * Real.logb 2 (n : ℝ)) /
              ((n : ℝ) + (m1_rem : ℝ)) ≤
            18 * (((μ : ℝ) * (n : ℝ) * (r : ℝ) * Real.logb 2 (n : ℝ)) / ((n : ℝ) + (m : ℝ))) := by
          push_cast
          exact scaled_hash_frac_le hn_pos (Nat.cast_nonneg _) hμ1R hr_pos
            (by linarith) hm_pos (by positivity) hdenom
        have hlog : Real.logb 2 ((n : ℝ) * ((μ₁ * r : ℕ) : ℝ)) ≤
            Real.logb 2 ((μ : ℝ) * (n : ℝ) * (r : ℝ)) := by
          refine Real.logb_le_logb_of_le (by norm_num)
            (mul_pos hn_pos (by exact_mod_cast (by nlinarith : 0 < μ₁ * r))) ?_
          push_cast
          have h1 : (μ₁ : ℝ) * ((n : ℝ) * (r : ℝ)) ≤ (μ : ℝ) * ((n : ℝ) * (r : ℝ)) :=
            mul_le_mul_of_nonneg_right hμ1R (by positivity)
          linarith only [h1]
        calc (circuitDepth Ch1 : ℝ)
            ≤ C_hd * (((n : ℝ) * ((μ₁ * r : ℕ) : ℝ) * Real.logb 2 (n : ℝ)) /
                ((n : ℝ) + (m1_rem : ℝ)) + Real.logb 2 ((n : ℝ) * ((μ₁ * r : ℕ) : ℝ))) := hDpH1
          _ ≤ C_hd * (18 * (((μ : ℝ) * (n : ℝ) * (r : ℝ) * Real.logb 2 (n : ℝ)) /
                ((n : ℝ) + (m : ℝ)) + Real.logb 2 ((μ : ℝ) * (n : ℝ) * (r : ℝ)))) :=
              mul_le_mul_of_nonneg_left (by linarith only [hdiv, hlog, hlogμnr_ge1]) (le_of_lt hChd)
          _ = 18 * C_hd * _ := by ring
      refine ⟨Ch1, Cmems1, hOvH1, hImH1, ?_, hdep1, hOvM1,
        fun j => by simpa using hImM1 j, hLnM1, hDpM1⟩
      · have : (Ch1.length : ℝ) ≤ C_hs * ((n : ℝ) * ((μ₁ * r : ℕ) : ℝ)) := hLnH1
        push_cast at this; linarith
  obtain ⟨Ch1, Cmems1, hOverH1, hImplH1, hLenH1, hDepH1, hOverM1, hImplM1, hLenM1, hDepM1⟩ :=
    hHalf1Build
  -- Depth bound for `Ch2` (covering both `μ ≥ 2` and `μ = 1`!).
  have hlog2 : Real.logb 2 ((n : ℝ) * ((μ₂ * r : ℕ) : ℝ)) ≤
      Real.logb 2 ((μ : ℝ) * (n : ℝ) * (r : ℝ)) := by
    have hμ2R : (μ₂ : ℝ) ≤ (μ : ℝ) := by exact_mod_cast (by omega : μ₂ ≤ μ)
    refine Real.logb_le_logb_of_le (by norm_num)
      (mul_pos hn_pos (by exact_mod_cast (by nlinarith : 0 < μ₂ * r))) ?_
    push_cast
    have h1 : (μ₂ : ℝ) * ((n : ℝ) * (r : ℝ)) ≤ (μ : ℝ) * ((n : ℝ) * (r : ℝ)) :=
      mul_le_mul_of_nonneg_right hμ2R (by positivity)
    linarith only [h1]
  have hDepH2_ub := hash_half2_depth_ub hμ hn hr hm_lb hChd hlogμnr_ge1 hlog2 hDepH2
  let D_mem : ℕ := Nat.floor (3 * D_tr * (((μ : ℝ) * (2 : ℝ) ^ r) / (m : ℝ)))
  have hDepM1_nat : ∀ j, circuitDepth (Cmems1 j) ≤ D_mem := fun j => Nat.le_floor (hDepM1 j)
  have hDepM2_nat : ∀ j, circuitDepth (Cmems2 j) ≤ D_mem := fun j => Nat.le_floor (hDepM2 j)
  obtain ⟨C, hOverC, hImplC, hLenC, hDepC⟩ :=
    exists_sparse_membership_core hμ hr hm_lb hm1_eq hm2_eq ha1_mul ha2_mul H Y Ch1 Ch2
      hOverH1 hOverH2 hImplH1 hImplH2 Cmems1 Cmems2 hOverM1 hOverM2 hImplM1 hImplM2
      D_mem D_mem hDepM1_nat hDepM2_nat
  refine ⟨C, hOverC, hImplC, ?_, ?_⟩
  · -- Size bound.
    have hLenR : (C.length : ℝ) ≤
        4 * (Ch1.length : ℝ) + 4 * (Ch2.length : ℝ) +
          2 * (∑ j : Fin μ₁, ((Cmems1 j).length : ℝ)) +
          2 * (∑ j : Fin μ₂, ((Cmems2 j).length : ℝ)) + (160 * (μ : ℝ) + 64) := by
      exact_mod_cast hLenC
    have hLenH2' : (Ch2.length : ℝ) ≤ C_hs * ((μ₂ : ℝ) * (n : ℝ) * (r : ℝ)) := by
      have : (Ch2.length : ℝ) ≤ C_hs * ((n : ℝ) * ((μ₂ * r : ℕ) : ℝ)) := hLenH2
      push_cast at this; linarith
    have hSum1 : ∑ j : Fin μ₁, ((Cmems1 j).length : ℝ) ≤
        (μ₁ : ℝ) * (3 * C_tr * ((2 : ℝ) ^ r / Real.logb 2 ((m : ℝ) / (μ : ℝ)))) :=
      (Finset.sum_le_sum fun j _ => hLenM1 j).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
    have hSum2 : ∑ j : Fin μ₂, ((Cmems2 j).length : ℝ) ≤
        (μ₂ : ℝ) * (3 * C_tr * ((2 : ℝ) ^ r / Real.logb 2 ((m : ℝ) / (μ : ℝ)))) :=
      (Finset.sum_le_sum fun j _ => hLenM2 j).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
    exact combine_mem_size_bound hμ hn hr hm_lb (by omega) hChs hCtr
      hLenR hLenH1 hLenH2' hSum1 hSum2
  · have hm_pos_nat : 0 < m := by
      have := Nat.mul_pos (by omega : 0 < μ) (by omega : 0 < r + 1); omega
    exact combine_mem_depth_bound hμ hn hr hm_pos_nat hChd hDtr hlogμnr_ge1
      hDepC hDepH1 hDepH2_ub (Nat.floor_le (by positivity))

/-! ### Lemma `lem:sparse_membership_rich_anc_improved` (`main.tex:528-535`) -/

/-- **Lemma (`lem:sparse_membership_rich_anc_improved`, `main.tex:528-535`)**:
For any upper-bound constant `c_max > 0`, given `μ ≥ 1` low-weight linear maps
`H_j : 𝔽₂ˡ → 𝔽₂ʳ` (`l ≥ 1`, `r ≥ 2`) whose rows have Hamming weight `≤ w` (`2 ≤ w ≤ r`) and
subsets `Y_j ⊆ 𝔽₂ʳ`, with `μ (r + 1) < m ≤ c_max · μ · (2^r / r)` clean ancillas, the batched
membership conjunction `⋀_{j=1}^μ [H_j(x) ∈ Y_j]` can be implemented over `nctGateSet` in
`O(μ w r + μ 2^r / log₂(m / μ))` size and
`O(μ w r log₂ w / (w + m) + μ 2^r / m + log₂(μ w r))` depth. -/
theorem lem_sparse_membership_rich_anc_improved (c_max : ℝ) (hc : 0 < c_max) :
    ∃ C_s C_d : ℝ, 0 < C_s ∧ 0 < C_d ∧
      ∀ (μ l r w m : ℕ), 1 ≤ μ → 2 ≤ w → w ≤ r →
        μ * (r + 1) < m → (m : ℝ) ≤ c_max * ((μ : ℝ) * ((2 : ℝ) ^ r / (r : ℝ))) →
        ∀ (H : Fin μ → Fin r → Fin l → Bool),
          (∀ j p, rowWeight (H j p) ≤ w) →
          ∀ (Y : Fin μ → Finset (Fin r → Bool)),
            ∃ C : Circuit (l + 1 + m),
              Circuit.IsOver nctGateSet C ∧
              ImplementsBooleanOracle
                (fun x (_ : Fin 1) =>
                  finAll fun j : Fin μ => decide (linearHash (H j) x ∈ Y j)) C ∧
              (C.length : ℝ) ≤
                C_s * ((μ : ℝ) * (w : ℝ) * (r : ℝ) +
                  ((μ : ℝ) * (2 : ℝ) ^ r) / Real.logb 2 ((m : ℝ) / (μ : ℝ))) ∧
              (circuitDepth C : ℝ) ≤
                C_d * (((μ : ℝ) * (w : ℝ) * (r : ℝ) * Real.logb 2 (w : ℝ)) /
                    ((w : ℝ) + (m : ℝ)) +
                  ((μ : ℝ) * (2 : ℝ) ^ r) / (m : ℝ) +
                  Real.logb 2 ((μ : ℝ) * (w : ℝ) * (r : ℝ))) := by
  obtain ⟨C_hs, C_hd, hChs, hChd, hHash⟩ := lem_hash_tradeoff_low_weight
  obtain ⟨C_tr, D_tr, hCtr, hDtr, hTrade⟩ := thm_general_tradeoff (3 * c_max) (by positivity)
  let C_s : ℝ := 4 * C_hs + 6 * C_tr + 224
  let C_d : ℝ := 144 * C_hd + 12 * D_tr + 480
  refine ⟨C_s, C_d, by positivity, by positivity,
    fun μ l r w m hμ hw hwr hm_lb hm_ub H hrow Y => ?_⟩
  have hr : 2 ≤ r := le_trans hw hwr
  let μ₁ := μ / 2
  let μ₂ := μ - μ₁
  let m1_rem := m - μ - μ₁ * r
  let m2_rem := m - μ - μ₂ * r
  let a1 := if μ₁ = 0 then 0 else m1_rem / μ₁
  let a2 := m2_rem / μ₂
  let H1 : Fin μ₁ → Fin r → Fin l → Bool := fun j => H ⟨j.val, by have := j.isLt; omega⟩
  let H2 : Fin μ₂ → Fin r → Fin l → Bool := fun j => H ⟨μ₁ + j.val, by have := j.isLt; omega⟩
  have hμ_pos : (0 : ℝ) < (μ : ℝ) := by exact_mod_cast (by omega : 0 < μ)
  have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast (by omega : 0 < w)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by nlinarith : 0 < m)
  have hlogw_ge1 : (1 : ℝ) ≤ Real.logb 2 (w : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hw_pos]; norm_num; exact_mod_cast hw
  have hlogμwr_ge1 : (1 : ℝ) ≤ Real.logb 2 ((μ : ℝ) * (w : ℝ) * (r : ℝ)) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]; norm_num
    have h1 : (2 : ℝ) ≤ (μ : ℝ) * (w : ℝ) := by
      have : (1 : ℝ) ≤ (μ : ℝ) := by exact_mod_cast hμ
      have : (2 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
      nlinarith
    have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    nlinarith
  obtain ⟨hm1_eq, hm2_eq, hm2_ge, hrem1, hrem2⟩ := half_rem_bounds hμ hr hm_lb
  have ha1_mul : μ₁ * a1 ≤ m1_rem := by
    by_cases h0 : μ₁ = 0
    · simp [h0]
    · dsimp only [a1]; rw [ite_eq_right h0]; exact Nat.mul_div_le _ _
  have ha2_mul : μ₂ * a2 ≤ m2_rem := Nat.mul_div_le _ _
  -- Per-half membership circuits.
  have hHalfMem := exists_half_membership_circuits hc hCtr hDtr hTrade hμ hr hm_lb hm_ub Y
  -- Build Half 2.
  have ha2_pos : 1 ≤ a2 := Nat.div_pos hm2_ge (by omega)
  have hμ2_ge : μ ≤ 3 * μ₂ := by dsimp only [μ₂, μ₁]; omega
  obtain ⟨Cmems2, hOverM2, hImplM2, hLenM2, hDepM2⟩ :=
    hHalfMem μ₂ μ₁ m2_rem (by omega) (by omega) hμ2_ge (by omega) hm2_eq ha2_pos
  have hw_le_t2 : w ≤ μ₂ * r := le_trans hwr (Nat.le_mul_of_pos_left r (by omega))
  obtain ⟨Ch2, hOverH2, hImplH2, hLenH2, hDepH2⟩ :=
    hHash l (μ₂ * r) w m2_rem hw hw_le_t2 (stackHashMatrices H2)
      (rowWeight_stackHashMatrices H2 fun j p => hrow _ p)
  -- Build Half 1.
  have hHalf1Build :
      ∃ (Ch1 : Circuit (l + μ₁ * r + m1_rem))
        (Cmems1 : Fin μ₁ → Circuit (r + 1 + a1)),
        Circuit.IsOver nctGateSet Ch1 ∧
        ImplementsBooleanOracle (linearHash (stackHashMatrices H1)) Ch1 ∧
        (Ch1.length : ℝ) ≤ C_hs * ((μ₁ : ℝ) * (w : ℝ) * (r : ℝ)) ∧
        (circuitDepth Ch1 : ℝ) ≤
          18 * C_hd * (((μ : ℝ) * (w : ℝ) * (r : ℝ) * Real.logb 2 (w : ℝ)) / ((w : ℝ) + (m : ℝ)) +
            Real.logb 2 ((μ : ℝ) * (w : ℝ) * (r : ℝ))) ∧
        (∀ j, Circuit.IsOver nctGateSet (Cmems1 j)) ∧
        (∀ j, ImplementsBooleanOracle
          (fun v (_ : Fin 1) => decide (v ∈ Y ⟨j.val, by have := j.isLt; omega⟩)) (Cmems1 j)) ∧
        (∀ j, ((Cmems1 j).length : ℝ) ≤
          3 * C_tr * ((2 : ℝ) ^ r / Real.logb 2 ((m : ℝ) / (μ : ℝ)))) ∧
        (∀ j, (circuitDepth (Cmems1 j) : ℝ) ≤
          3 * D_tr * (((μ : ℝ) * (2 : ℝ) ^ r) / (m : ℝ))) := by
    by_cases hμ1_0 : μ₁ = 0
    · refine ⟨[], fun j => Fin.elim0 (hμ1_0 ▸ j), isOver_nil _, ?_,
        by simp only [List.length_nil, CharP.cast_eq_zero]; positivity,
        by simp only [circuitDepth_nil, CharP.cast_eq_zero]; positivity,
        fun j => Fin.elim0 (hμ1_0 ▸ j), fun j => Fin.elim0 (hμ1_0 ▸ j),
        fun j => Fin.elim0 (hμ1_0 ▸ j), fun j => Fin.elim0 (hμ1_0 ▸ j)⟩
      rw [implementsBooleanOracle_iff]; intro x t
      simp only [Circuit.eval_nil]
      congr 1; congr 1; congr 1; funext j; exact Fin.elim0 (by simpa [hμ1_0] using j)
    · have hμ1_pos : 1 ≤ μ₁ := by omega
      have hμ1_ge : μ ≤ 3 * μ₁ := by dsimp only [μ₁]; omega
      have ha1_eq : a1 = m1_rem / μ₁ := ite_eq_right hμ1_0
      obtain ⟨hm1_ge, hm1_lb⟩ := hrem1 hμ1_pos
      have ha1_pos : 1 ≤ m1_rem / μ₁ := Nat.div_pos hm1_ge hμ1_pos
      have hM1 : ∃ Cmems1 : Fin μ₁ → Circuit (r + 1 + a1),
          (∀ j, Circuit.IsOver nctGateSet (Cmems1 j)) ∧
          (∀ j, ImplementsBooleanOracle
            (fun v (_ : Fin 1) => decide (v ∈ Y ⟨0 + j.val, by have := j.isLt; omega⟩))
            (Cmems1 j)) ∧
          (∀ j, ((Cmems1 j).length : ℝ) ≤
            3 * C_tr * ((2 : ℝ) ^ r / Real.logb 2 ((m : ℝ) / (μ : ℝ)))) ∧
          (∀ j, (circuitDepth (Cmems1 j) : ℝ) ≤
            3 * D_tr * (((μ : ℝ) * (2 : ℝ) ^ r) / (m : ℝ))) := by
        rw [ha1_eq]; exact hHalfMem μ₁ 0 m1_rem hμ1_pos (by omega) hμ1_ge (by omega) hm1_eq ha1_pos
      obtain ⟨Cmems1, hOvM1, hImM1, hLnM1, hDpM1⟩ := hM1
      have hw_le_t1 : w ≤ μ₁ * r := le_trans hwr (Nat.le_mul_of_pos_left r hμ1_pos)
      obtain ⟨Ch1, hOvH1, hImH1, hLnH1, hDpH1⟩ :=
        hHash l (μ₁ * r) w m1_rem hw hw_le_t1 (stackHashMatrices H1)
          (rowWeight_stackHashMatrices H1 fun j p => hrow _ p)
      have hdep1 : (circuitDepth Ch1 : ℝ) ≤
          18 * C_hd * (((μ : ℝ) * (w : ℝ) * (r : ℝ) * Real.logb 2 (w : ℝ)) / ((w : ℝ) + (m : ℝ)) +
            Real.logb 2 ((μ : ℝ) * (w : ℝ) * (r : ℝ))) := by
        have hdenom : (w : ℝ) + (m : ℝ) ≤ 18 * ((w : ℝ) + (m1_rem : ℝ)) := by
          have : (m : ℝ) ≤ 18 * (m1_rem : ℝ) := by exact_mod_cast hm1_lb
          linarith
        have hμ1R : (μ₁ : ℝ) ≤ (μ : ℝ) := by exact_mod_cast (by omega : μ₁ ≤ μ)
        have hdiv : ((w : ℝ) * ((μ₁ * r : ℕ) : ℝ) * Real.logb 2 (w : ℝ)) /
              ((w : ℝ) + (m1_rem : ℝ)) ≤
            18 * (((μ : ℝ) * (w : ℝ) * (r : ℝ) * Real.logb 2 (w : ℝ)) / ((w : ℝ) + (m : ℝ))) := by
          push_cast
          exact scaled_hash_frac_le hw_pos (Nat.cast_nonneg _) hμ1R hr_pos
            (by linarith) hm_pos (by positivity) hdenom
        have hlog : Real.logb 2 ((μ₁ * r : ℕ) : ℝ) ≤
            Real.logb 2 ((μ : ℝ) * (w : ℝ) * (r : ℝ)) := by
          refine Real.logb_le_logb_of_le (by norm_num)
            (by exact_mod_cast (by nlinarith : 0 < μ₁ * r)) ?_
          push_cast
          have h1 : (μ₁ : ℝ) * (r : ℝ) ≤ (μ : ℝ) * (r : ℝ) :=
            mul_le_mul_of_nonneg_right hμ1R (by positivity)
          have h2 : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast (by omega : 1 ≤ w)
          have h3 : (μ : ℝ) * (r : ℝ) ≤ (w : ℝ) * ((μ : ℝ) * (r : ℝ)) :=
            le_mul_of_one_le_left (by positivity) h2
          linarith only [h1, h3]
        calc (circuitDepth Ch1 : ℝ)
            ≤ C_hd * (((w : ℝ) * ((μ₁ * r : ℕ) : ℝ) * Real.logb 2 (w : ℝ)) /
                ((w : ℝ) + (m1_rem : ℝ)) + Real.logb 2 ((μ₁ * r : ℕ) : ℝ)) := hDpH1
          _ ≤ C_hd * (18 * (((μ : ℝ) * (w : ℝ) * (r : ℝ) * Real.logb 2 (w : ℝ)) /
                ((w : ℝ) + (m : ℝ)) + Real.logb 2 ((μ : ℝ) * (w : ℝ) * (r : ℝ)))) :=
              mul_le_mul_of_nonneg_left (by linarith only [hdiv, hlog, hlogμwr_ge1]) (le_of_lt hChd)
          _ = 18 * C_hd * _ := by ring
      refine ⟨Ch1, Cmems1, hOvH1, hImH1, ?_, hdep1, hOvM1,
        fun j => by simpa using hImM1 j, hLnM1, hDpM1⟩
      · have : (Ch1.length : ℝ) ≤ C_hs * ((w : ℝ) * ((μ₁ * r : ℕ) : ℝ)) := hLnH1
        push_cast at this; linarith
  obtain ⟨Ch1, Cmems1, hOverH1, hImplH1, hLenH1, hDepH1, hOverM1, hImplM1, hLenM1, hDepM1⟩ :=
    hHalf1Build
  -- Depth bound for `Ch2`.
  have hlog2 : Real.logb 2 ((μ₂ * r : ℕ) : ℝ) ≤
      Real.logb 2 ((μ : ℝ) * (w : ℝ) * (r : ℝ)) := by
    have hμ2R : (μ₂ : ℝ) ≤ (μ : ℝ) := by exact_mod_cast (by omega : μ₂ ≤ μ)
    refine Real.logb_le_logb_of_le (by norm_num)
      (by exact_mod_cast (by nlinarith : 0 < μ₂ * r)) ?_
    push_cast
    have h1 : (μ₂ : ℝ) * (r : ℝ) ≤ (μ : ℝ) * (r : ℝ) :=
      mul_le_mul_of_nonneg_right hμ2R (by positivity)
    have h2 : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast (by omega : 1 ≤ w)
    have h3 : (μ : ℝ) * (r : ℝ) ≤ (w : ℝ) * ((μ : ℝ) * (r : ℝ)) :=
      le_mul_of_one_le_left (by positivity) h2
    linarith only [h1, h3]
  have hDepH2_ub := hash_half2_depth_ub hμ hw hr hm_lb hChd hlogμwr_ge1 hlog2 hDepH2
  let D_mem : ℕ := Nat.floor (3 * D_tr * (((μ : ℝ) * (2 : ℝ) ^ r) / (m : ℝ)))
  have hDepM1_nat : ∀ j, circuitDepth (Cmems1 j) ≤ D_mem := fun j => Nat.le_floor (hDepM1 j)
  have hDepM2_nat : ∀ j, circuitDepth (Cmems2 j) ≤ D_mem := fun j => Nat.le_floor (hDepM2 j)
  obtain ⟨C, hOverC, hImplC, hLenC, hDepC⟩ :=
    exists_sparse_membership_core hμ hr hm_lb hm1_eq hm2_eq ha1_mul ha2_mul H Y Ch1 Ch2
      hOverH1 hOverH2 hImplH1 hImplH2 Cmems1 Cmems2 hOverM1 hOverM2 hImplM1 hImplM2
      D_mem D_mem hDepM1_nat hDepM2_nat
  refine ⟨C, hOverC, hImplC, ?_, ?_⟩
  · -- Size bound.
    have hLenR : (C.length : ℝ) ≤
        4 * (Ch1.length : ℝ) + 4 * (Ch2.length : ℝ) +
          2 * (∑ j : Fin μ₁, ((Cmems1 j).length : ℝ)) +
          2 * (∑ j : Fin μ₂, ((Cmems2 j).length : ℝ)) + (160 * (μ : ℝ) + 64) := by
      exact_mod_cast hLenC
    have hLenH2' : (Ch2.length : ℝ) ≤ C_hs * ((μ₂ : ℝ) * (w : ℝ) * (r : ℝ)) := by
      have : (Ch2.length : ℝ) ≤ C_hs * ((w : ℝ) * ((μ₂ * r : ℕ) : ℝ)) := hLenH2
      push_cast at this; linarith
    have hSum1 : ∑ j : Fin μ₁, ((Cmems1 j).length : ℝ) ≤
        (μ₁ : ℝ) * (3 * C_tr * ((2 : ℝ) ^ r / Real.logb 2 ((m : ℝ) / (μ : ℝ)))) :=
      (Finset.sum_le_sum fun j _ => hLenM1 j).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
    have hSum2 : ∑ j : Fin μ₂, ((Cmems2 j).length : ℝ) ≤
        (μ₂ : ℝ) * (3 * C_tr * ((2 : ℝ) ^ r / Real.logb 2 ((m : ℝ) / (μ : ℝ)))) :=
      (Finset.sum_le_sum fun j _ => hLenM2 j).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
    exact combine_mem_size_bound hμ hw hr hm_lb (by omega) hChs hCtr
      hLenR hLenH1 hLenH2' hSum1 hSum2
  · have hm_pos_nat : 0 < m := by
      have := Nat.mul_pos (by omega : 0 < μ) (by omega : 0 < r + 1); omega
    exact combine_mem_depth_bound hμ hw hr hm_pos_nat hChd hDtr hlogμwr_ge1
      hDepC hDepH1 hDepH2_ub (Nat.floor_le (by positivity))

end Papers.arxiv_2607_28402

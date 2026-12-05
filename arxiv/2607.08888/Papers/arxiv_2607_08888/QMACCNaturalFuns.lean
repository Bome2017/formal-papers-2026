module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Bun, Mandar Juvekar, Samuel King, "QMA
   Lower Bounds for Batch Verification via Approximate Degree", arXiv:2607.08888,
   https://arxiv.org/abs/2607.08888, DOI: https://doi.org/10.4230/LIPIcs.APPROX/RANDOM.2026.69.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_08888.QMACCBatchVer
public import Papers.arxiv_2607_08888.QMADTNaturalFuns

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Section 5.2 (cont.): Matching `QMA^cc` Lower Bounds and Non-Degenerate Witnesses

This module proves the matching `QMA^cc` lower bounds for `AND_m ∘ OR_n^m`, `SURJ`, and `kED`
composed with the `k`-bit indexing gadget (`qma-cc-batch-ver.tex:165`), together with
non-degenerate joint-hypothesis witnesses for the paper's core predicates.
-/

public section

open scoped BigOperators
open Finset Matrix Cslib Cslib.BitString PaperLib.QueryComplexity PaperLib.CommunicationComplexity

namespace Papers.arxiv_2607_08888

private lemma computes_commProtocolComap_gadget {M N k w : ℕ} {ε₁ ε₂ : ℝ}
    {g : BooleanFunction M} {h : BooleanFunction N} {φ : BitString M → BitString N}
    {fX : (Fin M → BitString k) → Fin N → BitString k}
    {fY : (Fin M → Fin k × Bool) → Fin N → Fin k × Bool}
    (hfXY : ∀ x y, (fun i => indexGadget k (fX x i) (fY y i)) =
      φ (fun j => indexGadget k (x j) (y j)))
    (hφ_eq : ∀ z, h (φ z) = g z)
    {P : QuantumCommProtocol (Fin N → BitString k) (Fin N → Fin k × Bool) w}
    (hP : P.Computes (fun xy => h (fun i => indexGadget k (xy.1 i) (xy.2 i))) ε₁ ε₂) :
    (commProtocolComap P fX fY).Computes
      (fun xy => g (fun i => indexGadget k (xy.1 i) (xy.2 i))) ε₁ ε₂ := by
  constructor
  · intro x y hxy
    obtain ⟨ψ, hψ, hacc⟩ := hP.1 (fX x) (fY y) (by dsimp only; rw [hfXY]; exact (hφ_eq _).trans hxy)
    exact ⟨ψ, hψ, by rw [acceptProb_commProtocolComap]; exact hacc⟩
  · intro x y hxy ψ hψ
    rw [acceptProb_commProtocolComap]
    exact hP.2 (fX x) (fY y) (by dsimp only; rw [hfXY]; exact (hφ_eq _).trans hxy) ψ hψ

/-! ### Matching `QMA^cc` Lower Bounds for AND–OR, SURJ, and kED (`qma-cc-batch-ver.tex:165`) -/

/-- Matching `QMA^cc` lower bound for `(AND_m ∘ OR_n^m) ∘ g_k^{m*n}` (`qma-cc-batch-ver.tex:165`,
with sharp `n ≤ m²` condition): `QMA^cc((AND_m ∘ OR_n^m) ∘ g_k^{m*n}) = Ω((m*n)^{1/3})`. -/
theorem qma_cc_lower_bounds_andOr {k : ℕ} (hk : 2 ≤ k) :
    ∃ (C : ℝ) (N₀ : ℕ), 0 < C ∧
      ∀ {m n : ℕ}, 1 ≤ m → 1 ≤ n → n ≤ m ^ 2 → N₀ ≤ m * n →
        C * ((m : ℝ) * (n : ℝ)) ^ (1 / 3 : ℝ) ≤
          (qmaCommComplexity (X := Fin (m * n) → BitString k) (Y := Fin (m * n) → Fin k × Bool)
            (fun xy => blockComp (andFun m) (orFun n)
              (fun i => indexGadget k (xy.1 i) (xy.2 i))) : ℝ) := by
  obtain ⟨c_cc, m₀, hc_cc, hsmall⟩ := (qma_cc_lb_small_error hk).2
  let M₀ : ℕ := max m₀ 16
  let N₀ : ℕ := (2 * M₀ + 4) ^ 3 + 48 ^ 3
  refine ⟨min (1 / 4) (c_cc / 48), N₀, lt_min (by norm_num) (by positivity), ?_⟩
  intro m n hm hn hnm hmn
  have hmn_pos : (0 : ℝ) < (m : ℝ) * (n : ℝ) := by positivity
  let m' : ℕ := ⌊((m : ℝ) * (n : ℝ)) ^ (1 / 3 : ℝ)⌋₊
  have hm'_ge_M0 : M₀ ≤ m' := by
    have h1 : ((M₀ : ℝ)) ^ (3 : ℕ) ≤ (m : ℝ) * (n : ℝ) := by
      have hnat : M₀ ^ 3 ≤ m * n := by
        have hM3 : M₀ ^ 3 ≤ N₀ :=
          (Nat.pow_le_pow_left (by omega : M₀ ≤ 2 * M₀ + 4) 3).trans (Nat.le_add_right _ _)
        omega
      exact_mod_cast hnat
    have h2 := Real.rpow_le_rpow (by positivity) h1 (show (0 : ℝ) ≤ 1 / 3 by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h2
    exact Nat.le_floor (by simpa using h2)
  have hm'_le_m : m' ≤ m := by
    have h1 : (m : ℝ) * (n : ℝ) ≤ (m : ℝ) ^ (3 : ℕ) := by
      have hnat : m * n ≤ m ^ 3 := by nlinarith
      exact_mod_cast hnat
    have h2 := Real.rpow_le_rpow hmn_pos.le h1 (show (0 : ℝ) ≤ 1 / 3 by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h2
    have hm'_r : (m' : ℝ) ≤ (m : ℝ) := (Nat.floor_le (by positivity)).trans (by simpa using h2)
    exact_mod_cast hm'_r
  let q : ℕ := m / m'
  have hq_pos : 1 ≤ q := Nat.div_pos hm'_le_m (by omega)
  have hmq_le : m' * q ≤ m := Nat.mul_div_le m m'
  have hmq_ge : m ≤ 2 * (m' * q) := by
    have hmod : m % m' < m' := Nat.mod_lt m (by omega)
    have hdiv : m' * q + m % m' = m := Nat.div_add_mod m m'
    have h1 : m' ≤ m' * q := Nat.le_mul_of_pos_right m' hq_pos
    linarith
  let φ : BitString (m' * (q * n)) → BitString (m * n) := fun x p =>
    let ij := finProdFinEquiv.symm p
    if h : ij.1.1 < m' * q then
      let ab := finProdFinEquiv.symm (⟨ij.1.1, h⟩ : Fin (m' * q))
      x (finProdFinEquiv (ab.1, finProdFinEquiv (ab.2, ij.2)))
    else true
  have hφ_lit : ∀ p : Fin (m * n),
      (∃ c : Bool, ∀ x, φ x p = c) ∨ (∃ r : Fin (m' * (q * n)), ∀ x, φ x p = x r) := by
    intro p; unfold φ; dsimp only; split_ifs with h
    · exact Or.inr ⟨_, fun _ => rfl⟩
    · exact Or.inl ⟨true, fun _ => rfl⟩
  have hφ_eq : ∀ x : BitString (m' * (q * n)),
      blockComp (andFun m) (orFun n) (φ x) =
        blockComp (andFun m') (blockComp (andFun q) (orFun n)) x := by
    intro x
    simp only [blockComp_apply, andFun_apply, orFun_apply]
    rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
    have hall : ∀ (r : ℕ) (g : Fin r → Bool), r ≤ weight g ↔ ∀ i : Fin r, g i = true := by
      intro r g; constructor
      · intro hw i
        have hfull := Finset.eq_univ_of_card _ ((le_antisymm ((Finset.card_le_univ _).trans_eq
          (Fintype.card_fin r)) hw).trans (Fintype.card_fin r).symm)
        have := Finset.ext_iff.mp hfull i; simpa using this
      · intro h
        have hfull : (Finset.univ.filter fun i : Fin r => g i = true) = Finset.univ := by
          ext i; simp [h i]
        rw [weight, hfull, Finset.card_univ, Fintype.card_fin]
    rw [hall, hall]
    simp only [decide_eq_true_eq, hall]
    constructor
    · intro h a b
      let idx : Fin m :=
        ⟨(finProdFinEquiv (a, b)).1, lt_of_lt_of_le (finProdFinEquiv (a, b)).2 hmq_le⟩
      have hidx := h idx
      have hlt : idx.1 < m' * q := (finProdFinEquiv (a, b)).2
      have hrew : ∀ j : Fin n, φ x (finProdFinEquiv (idx, j)) =
          x (finProdFinEquiv (a, finProdFinEquiv (b, j))) := fun j => by
        simp only [φ, Equiv.symm_apply_apply, hlt, ↓reduceDIte]
        have hfin : (⟨idx.1, hlt⟩ : Fin (m' * q)) = finProdFinEquiv (a, b) := by ext; rfl
        rw [hfin, Equiv.symm_apply_apply]
      simpa [hrew] using hidx
    · intro h i
      by_cases hlt : i.1 < m' * q
      · let ab := finProdFinEquiv.symm (⟨i.1, hlt⟩ : Fin (m' * q))
        have hrew : ∀ j : Fin n, φ x (finProdFinEquiv (i, j)) =
            x (finProdFinEquiv (ab.1, finProdFinEquiv (ab.2, j))) := fun j => by
          simp only [φ, Equiv.symm_apply_apply, hlt, ↓reduceDIte]; rfl
        simpa [hrew] using h ab.1 ab.2
      · have hrew : ∀ j : Fin n, φ x (finProdFinEquiv (i, j)) = true := fun j => by
          simp only [φ, Equiv.symm_apply_apply, hlt, ↓reduceDIte]
        have hw : weight (fun j : Fin n => φ x (finProdFinEquiv (i, j))) = n := by
          simp [weight, hrew]
        rw [hw]; exact hn
  obtain ⟨fX, fY, hfXY⟩ := gadget_comapLiteral (by omega : 1 ≤ k) φ hφ_lit
  refine le_qmaCommComplexity fun {w} P hP => ?_
  let P' := commProtocolComap P fX fY
  have hP'_comp : P'.Computes (fun xy => blockComp (andFun m') (blockComp (andFun q) (orFun n))
      (fun i => indexGadget k (xy.1 i) (xy.2 i))) (1 / 3) (1 / 3) :=
    computes_commProtocolComap_gadget hfXY hφ_eq hP
  have hm'_r : (1 / 2 : ℝ) * ((m : ℝ) * (n : ℝ)) ^ (1 / 3 : ℝ) ≤ (m' : ℝ) := by
    have hlt := Nat.lt_floor_add_one (((m : ℝ) * (n : ℝ)) ^ (1 / 3 : ℝ))
    have h16 : (16 : ℝ) ≤ (m' : ℝ) := by exact_mod_cast (le_trans (le_max_right m₀ 16) hm'_ge_M0)
    have hfl := Nat.floor_le (show (0 : ℝ) ≤ ((m : ℝ) * (n : ℝ)) ^ (1 / 3 : ℝ) by positivity)
    linarith
  by_cases hw : w ≤ m' - 4
  · have hdeg := andOr_signApproxDegree_lower hq_pos hn
    have hqn_ge : ((m : ℝ) * (n : ℝ)) ^ (2 / 3 : ℝ) / 2 ≤ (q : ℝ) * (n : ℝ) := by
      have h1 : (m : ℝ) ≤ 2 * (m' : ℝ) * (q : ℝ) := by
        have : (m : ℝ) ≤ (2 * (m' * q) : ℕ) := by exact_mod_cast hmq_ge
        push_cast at this; linarith
      have h2 : (m' : ℝ) ≤ ((m : ℝ) * (n : ℝ)) ^ (1 / 3 : ℝ) := Nat.floor_le (by positivity)
      have h3 : (m : ℝ) * (n : ℝ) ≤
        2 * ((m : ℝ) * (n : ℝ)) ^ (1 / 3 : ℝ) * ((q : ℝ) * (n : ℝ)) := by
        nlinarith [show (0 : ℝ) ≤ (q : ℝ) * (n : ℝ) by positivity]
      have hpow_split : ((m : ℝ) * (n : ℝ)) ^ (1 / 3 : ℝ) * ((m : ℝ) * (n : ℝ)) ^ (2 / 3 : ℝ) =
          (m : ℝ) * (n : ℝ) := by rw [← Real.rpow_add hmn_pos]; norm_num
      nlinarith [show (0 : ℝ) < ((m : ℝ) * (n : ℝ)) ^ (1 / 3 : ℝ) by positivity]
    have hsqrt_qn : (1 / 2 : ℝ) * ((m : ℝ) * (n : ℝ)) ^ (1 / 3 : ℝ) ≤
      Real.sqrt ((q : ℝ) * (n : ℝ)) := by
      have hsq : ((1 / 2 : ℝ) * ((m : ℝ) * (n : ℝ)) ^ (1 / 3 : ℝ)) ^ 2 ≤ (q : ℝ) * (n : ℝ) := by
        rw [mul_pow, ← Real.rpow_natCast (((m : ℝ) * (n : ℝ)) ^ (1 / 3 : ℝ)),
          ← Real.rpow_mul hmn_pos.le]
        norm_num; linarith [Real.rpow_nonneg hmn_pos.le (2 / 3 : ℝ)]
      exact (Real.sqrt_sq (show (0 : ℝ) ≤ (1 / 2 : ℝ) * ((m : ℝ) * (n : ℝ)) ^ (1 / 3 : ℝ) by
        positivity)).symm.trans_le (Real.sqrt_le_sqrt hsq)
    have hdeg_ge : (1 / 24 : ℝ) * ((m : ℝ) * (n : ℝ)) ^ (1 / 3 : ℝ) ≤
        (signApproxDegree (1 / 3) (blockComp (andFun q) (orFun n)) : ℝ) := by linarith
    have hdeg_ge2 : (2 : ℝ) ≤ (signApproxDegree (1 / 3) (blockComp (andFun q) (orFun n)) : ℝ) := by
      have h48 : (48 : ℝ) ≤ ((m : ℝ) * (n : ℝ)) ^ (1 / 3 : ℝ) := by
        have h1 : (48 : ℝ) ^ (3 : ℕ) ≤ (m : ℝ) * (n : ℝ) := by
          have hnat : 48 ^ 3 ≤ m * n := by simp only [N₀] at hmn; omega
          exact_mod_cast hnat
        have h2 := Real.rpow_le_rpow (by positivity) h1 (show (0 : ℝ) ≤ 1 / 3 by norm_num)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h2; simpa using h2
      linarith
    let d := signApproxDegree (1 / 3) (blockComp (andFun q) (orFun n)) - 1
    have hd1 : 1 ≤ d := by
      have : 2 ≤ signApproxDegree (1 / 3) (blockComp (andFun q) (orFun n)) := by
        exact_mod_cast hdeg_ge2
      omega
    have hd_lt : d < signApproxDegree (1 / 3) (blockComp (andFun q) (orFun n)) := by omega
    have hc_lb := hsmall (le_trans (le_max_left m₀ 16) hm'_ge_M0) hd1 hw hd_lt P' hP'_comp
    have hd_r : (1 / 48 : ℝ) * ((m : ℝ) * (n : ℝ)) ^ (1 / 3 : ℝ) ≤ (d : ℝ) := by
      have hpos : 1 ≤ signApproxDegree (1 / 3) (blockComp (andFun q) (orFun n)) := by omega
      simp only [d, Nat.cast_sub hpos, Nat.cast_one]; linarith
    have hc_ge : (c_cc / 48) * ((m : ℝ) * (n : ℝ)) ^ (1 / 3 : ℝ) ≤ (P.comm : ℝ) := by
      have hrew : (c_cc / 48) * ((m : ℝ) * (n : ℝ)) ^ (1 / 3 : ℝ) =
          c_cc * ((1 / 48 : ℝ) * ((m : ℝ) * (n : ℝ)) ^ (1 / 3 : ℝ)) := by ring
      rw [comm_commProtocolComap] at hc_lb
      rw [hrew]
      exact (mul_le_mul_of_nonneg_left hd_r hc_cc.le).trans hc_lb
    have h1 := mul_le_mul_of_nonneg_right (min_le_right (1 / 4 : ℝ) (c_cc / 48))
      (show 0 ≤ ((m : ℝ) * (n : ℝ)) ^ (1 / 3 : ℝ) by positivity)
    linarith [show (0 : ℝ) ≤ (w : ℝ) from Nat.cast_nonneg w]
  · push Not at hw
    have hm'_16 : (16 : ℝ) ≤ (m' : ℝ) := by exact_mod_cast (le_trans (le_max_right m₀ 16) hm'_ge_M0)
    have hw_ge : (m' : ℝ) - 4 ≤ (w : ℝ) := by
      have : m' - 3 ≤ w := by omega
      have hcast : ((m' - 3 : ℕ) : ℝ) ≤ (w : ℝ) := by exact_mod_cast this
      have hm'3 : 3 ≤ m' := by have := le_trans (le_max_right m₀ 16) hm'_ge_M0; omega
      rw [Nat.cast_sub hm'3] at hcast; push_cast at hcast; linarith
    have hw_X : (1 / 4 : ℝ) * ((m : ℝ) * (n : ℝ)) ^ (1 / 3 : ℝ) ≤ (w : ℝ) := by linarith
    have h1 := mul_le_mul_of_nonneg_right (min_le_left (1 / 4 : ℝ) (c_cc / 48))
      (show 0 ≤ ((m : ℝ) * (n : ℝ)) ^ (1 / 3 : ℝ) by positivity)
    linarith [show (0 : ℝ) ≤ (P.comm : ℝ) from Nat.cast_nonneg P.comm]

/-- Matching `QMA^cc` lower bound for `SURJ_{2^{b+1}, 2^b} ∘ g_k` (`qma-cc-batch-ver.tex:165`):
`QMA^cc(SURJ_{2^{b+1}, 2^b} ∘ g_k) = Ω̃((2^{b+1})^{3/7})`.

Proved unconditionally under standard Lean axioms using `bkt_surj_apdeg_lower`. -/
theorem qma_cc_lower_bounds_surj {k : ℕ} (hk : 2 ≤ k) :
    ∃ (C : ℝ) (p b₀ : ℕ), 0 < C ∧
      ∀ b : ℕ, b₀ ≤ b →
        C * ((2 : ℝ) ^ (b + 1)) ^ (3 / 7 : ℝ) / ((b : ℝ) ^ p) ≤
          (qmaCommComplexity
            (X := Fin (2 ^ (b + 1) * b) → BitString k)
            (Y := Fin (2 ^ (b + 1) * b) → Fin k × Bool)
            (fun xy => surjFun (2 ^ (b + 1)) b
              (fun i => indexGadget k (xy.1 i) (xy.2 i))) : ℝ) := by
  obtain ⟨c_cc, m₁, hc_cc, hsmall⟩ := (qma_cc_lb_small_error hk).2
  obtain ⟨C₀, p, b₁, hC₀, hb₁, hbkt⟩ := bkt_surj_apdeg_lower
  have hex_b0 : ∃ b₀ : ℕ, 1 ≤ b₀ ∧
      ∀ b : ℕ, b₀ ≤ b →
        max m₁ 16 ≤ 2 ^ (3 * b / 7) ∧
        b₁ ≤ b - 3 * b / 7 ∧
        (2 : ℝ) ≤ C₀ * ((2 : ℝ) ^ (b - 3 * b / 7 +
          1)) ^ (3 / 4 : ℝ) / ((b - 3 * b / 7 : ℕ) : ℝ) ^ p := by
    have hpow_poly : ∀ (q : ℕ) (A : ℝ), ∃ r₀ : ℕ, 1 ≤ r₀ ∧
        ∀ r : ℕ, r₀ ≤ r → A * ((r : ℝ) ^ q) ≤ (2 : ℝ) ^ ((3 : ℝ) / 4 * (r : ℝ)) := by
      intro q A
      have hlog : (1 / 2 : ℝ) ≤ (3 / 4 : ℝ) * Real.log 2 := by linarith [Real.log_two_gt_d9]
      let B : ℝ := max A 1 * ((Nat.factorial (q + 1) : ℝ) * (2 : ℝ) ^ (q + 1)) + 1
      refine ⟨⌈B⌉₊ + 2, by omega, fun r hr => ?_⟩
      have hr_ge : B ≤ (r : ℝ) := le_trans (Nat.le_ceil B) (by exact_mod_cast (by omega : ⌈B⌉₊ ≤ r))
      have hexp := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ (r : ℝ) / 2 by positivity) (q + 2)
      have hterm : ((r : ℝ) / 2) ^ (q + 1) / (Nat.factorial (q + 1) : ℝ) ≤ Real.exp ((r : ℝ) / 2) :=
        (Finset.single_le_sum (fun _ _ => by positivity)
          (Finset.mem_range.mpr (Nat.lt_succ_self _))).trans hexp
      have hexp_le : Real.exp ((r : ℝ) / 2) ≤ (2 : ℝ) ^ ((3 / 4 : ℝ) * (r : ℝ)) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact Real.exp_le_exp.mpr (by nlinarith)
      have h1 : A * (r : ℝ) ^ q ≤ ((r : ℝ) / 2) ^ (q + 1) / (Nat.factorial (q + 1) : ℝ) := by
        rw [div_pow, div_div, le_div_iff₀ (by positivity)]
        have hB1 : max A 1 * ((Nat.factorial (q + 1) : ℝ) * (2 : ℝ) ^ (q + 1)) ≤ (r : ℝ) := by
          have : max A 1 * ((Nat.factorial (q + 1) : ℝ) * (2 : ℝ) ^ (q + 1)) ≤ B := by
            simp only [B]; linarith
          linarith
        calc A * (r : ℝ) ^ q * ((2 : ℝ) ^ (q + 1) * (Nat.factorial (q + 1) : ℝ))
            ≤ max A 1 * ((Nat.factorial (q + 1) : ℝ) * (2 : ℝ) ^ (q + 1)) * (r : ℝ) ^ q := by
              have : A * (r : ℝ) ^ q * ((2 : ℝ) ^ (q + 1) * (Nat.factorial (q + 1) : ℝ)) =
                  A * ((Nat.factorial (q + 1) : ℝ) * (2 : ℝ) ^ (q + 1)) * (r : ℝ) ^ q := by ring
              rw [this]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (le_max_left A 1) (by positivity)) (by positivity)
          _ ≤ (r : ℝ) * (r : ℝ) ^ q := mul_le_mul_of_nonneg_right hB1 (by positivity)
          _ = (r : ℝ) ^ (q + 1) := by rw [pow_succ, mul_comm]
      exact (h1.trans hterm).trans hexp_le
    obtain ⟨r₀, hr₀, hgr⟩ := hpow_poly p (2 / C₀)
    refine ⟨max (3 * (max m₁ 16) + 7) (max (3 * b₁ + 7) (3 * r₀ + 7)), by omega, fun b hb => ?_⟩
    have ha_ge : max m₁ 16 ≤ 3 * b / 7 := by
      have : 3 * (max m₁ 16) + 7 ≤ b := le_trans (le_max_left _ _) hb; omega
    have hb'_ge1 : b₁ ≤ b - 3 * b / 7 := by
      have : 3 * b₁ + 7 ≤ b := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hb); omega
    have hb'_ger : r₀ ≤ b - 3 * b / 7 := by
      have : 3 * r₀ + 7 ≤ b := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hb); omega
    refine ⟨le_trans ha_ge (Nat.le_of_lt (Nat.lt_two_pow_self)), hb'_ge1, ?_⟩
    set r := b - 3 * b / 7
    have h1 := hgr r hb'_ger
    have h2 : (2 : ℝ) ^ ((3 / 4 : ℝ) * (r : ℝ)) ≤ ((2 : ℝ) ^ (r + 1)) ^ (3 / 4 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
    rw [le_div_iff₀ (pow_pos (Nat.cast_pos.mpr (by omega)) p)]
    have h4 := mul_le_mul_of_nonneg_left (h1.trans h2) hC₀.le
    rw [← mul_assoc, mul_div_cancel₀ _ hC₀.ne'] at h4
    linarith
  obtain ⟨b₀, hb₀, hb₀_spec⟩ := hex_b0
  refine ⟨min (1 / 8) (c_cc * C₀ / 4), p, max b₀ 14, lt_min (by norm_num) (by positivity), ?_⟩
  intro b hb
  obtain ⟨hm_ge, hb'_ge, hdeg2⟩ := hb₀_spec b (le_trans (le_max_left _ _) hb)
  have hb14 : 14 ≤ b := le_trans (le_max_right _ _) hb
  set a : ℕ := 3 * b / 7
  set b' : ℕ := b - a
  have hab : a + b' = b := by omega
  have hN_eq : 2 ^ a * 2 ^ (b' + 1) = 2 ^ (b + 1) := by rw [← pow_add]; congr 1; omega
  let φ : BitString (2 ^ a * (2 ^ (b' + 1) * b')) → BitString (2 ^ (b + 1) * b) := fun x q =>
    let ij := finProdFinEquiv.symm q
    disjointRangeEmbed a b' (2 ^ (b' + 1)) x
      (finProdFinEquiv (Fin.cast hN_eq.symm ij.1, Fin.cast hab.symm ij.2))
  have hφ_lit : ∀ q : Fin (2 ^ (b + 1) * b),
      (∃ c : Bool, ∀ x, φ x q = c) ∨ (∃ r : Fin (2 ^ a * (2 ^ (b' + 1) * b')), ∀ x, φ x q = x r) :=
    fun q => disjointRangeEmbed_is_literal a b' (2 ^ (b' + 1)) _
  have hφ_eq : ∀ x : BitString (2 ^ a * (2 ^ (b' + 1) * b')),
      surjFun (2 ^ (b + 1)) b (φ x) = blockComp (andFun (2 ^ a)) (surjFun (2 ^ (b' + 1)) b') x := by
    intro x
    rw [← surjFun_disjointRangeEmbed a b' (2 ^ (b' + 1)) x]
    rw [Bool.eq_iff_iff, surjFun_eq_true_iff, surjFun_eq_true_iff]
    have hdec : ∀ i : Fin (2 ^ a * 2 ^ (b' + 1)),
        (decodeTuple (2 ^ (b + 1)) b (φ x) (Fin.cast hN_eq i)).1 =
        (decodeTuple (2 ^ a * 2 ^ (b' + 1)) (a + b') (disjointRangeEmbed a b' (2 ^ (b' +
          1)) x) i).1 := by
      intro i; simp only [decodeTuple_apply, decodeFin_val_eq_sum, φ]
      refine Fintype.sum_equiv (Fin.castOrderIso hab).symm.toEquiv _ _ fun j => ?_
      simp
    constructor
    · intro h r
      obtain ⟨i, hi⟩ := h (Fin.cast (congrArg (2 ^ ·) hab) r)
      refine ⟨Fin.cast hN_eq.symm i, Fin.ext ?_⟩
      have h2 := hdec (Fin.cast hN_eq.symm i)
      rw [show Fin.cast hN_eq (Fin.cast hN_eq.symm i) = i by ext; rfl] at h2
      rw [← h2, hi]; rfl
    · intro h r
      obtain ⟨i, hi⟩ := h (Fin.cast (congrArg (2 ^ ·) hab.symm) r)
      refine ⟨Fin.cast hN_eq i, Fin.ext ?_⟩
      rw [hdec i, hi]; rfl
  obtain ⟨fX, fY, hfXY⟩ := gadget_comapLiteral (by omega : 1 ≤ k) φ hφ_lit
  refine le_qmaCommComplexity fun {w} P hP => ?_
  let P' := commProtocolComap P fX fY
  have hP'_comp : P'.Computes (fun xy => blockComp (andFun (2 ^ a)) (surjFun (2 ^ (b' + 1)) b')
      (fun i => indexGadget k (xy.1 i) (xy.2 i))) (1 / 3) (1 / 3) :=
    computes_commProtocolComap_gadget hfXY hφ_eq hP
  have h2a_ge : (1 / 4 : ℝ) * ((2 : ℝ) ^ (b + 1)) ^ (3 / 7 : ℝ) ≤ (2 : ℝ) ^ a := by
    have hexp : (3 / 7 : ℝ) * ((b : ℝ) + 1) - 2 ≤ (a : ℝ) := by
      have hnat : 3 * b ≤ 7 * a + 6 := by omega
      have hcast : (3 : ℝ) * (b : ℝ) ≤ 7 * (a : ℝ) + 6 := by exact_mod_cast hnat
      linarith
    have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp
    rw [Real.rpow_sub (by norm_num), show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num,
      mul_comm (3 / 7 : ℝ), Real.rpow_mul (by norm_num),
      show (b : ℝ) + 1 = ((b + 1 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast, Real.rpow_natCast] at hpow
    linarith
  have h2b'_ge : (1 / 2 : ℝ) * ((2 : ℝ) ^ (b + 1)) ^ (3 / 7 : ℝ) ≤
    ((2 : ℝ) ^ (b' + 1)) ^ (3 / 4 : ℝ) := by
    have hexp : (3 / 7 : ℝ) * ((b : ℝ) + 1) ≤ (3 / 4 : ℝ) * ((b' : ℝ) + 1) := by
      have hnat : 4 * b ≤ 7 * b' := by omega
      have hcast : (4 : ℝ) * (b : ℝ) ≤ 7 * (b' : ℝ) := by exact_mod_cast hnat
      linarith
    have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp
    rw [mul_comm (3 / 7 : ℝ), Real.rpow_mul (by norm_num), mul_comm (3 / 4 : ℝ),
      Real.rpow_mul (by norm_num),
      show (b : ℝ) + 1 = ((b + 1 : ℕ) : ℝ) by push_cast; ring,
      show (b' : ℝ) + 1 = ((b' + 1 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast, Real.rpow_natCast] at hpow
    have hnn : (0 : ℝ) ≤ ((2 : ℝ) ^ (b + 1)) ^ (3 / 7 : ℝ) := by positivity
    linarith
  have hbp_le : ((b' : ℝ) ^ p) ≤ ((b : ℝ) ^ p) :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (by omega : b' ≤ b)) p
  have hb'_pos : (0 : ℝ) < (b' : ℝ) ^ p := pow_pos (Nat.cast_pos.mpr (by omega)) p
  by_cases hw : w ≤ 2 ^ a - 4
  · have hdeg := hbkt b' hb'_ge
    let d := signApproxDegree (1 / 3) (surjFun (2 ^ (b' + 1)) b') - 1
    have hd1 : 1 ≤ d := by
      have : (2 : ℝ) ≤ (signApproxDegree (1 / 3) (surjFun (2 ^ (b' + 1)) b') : ℝ) :=
        hdeg2.trans hdeg
      have : 2 ≤ signApproxDegree (1 / 3) (surjFun (2 ^ (b' + 1)) b') := by exact_mod_cast this
      omega
    have hd_lt : d < signApproxDegree (1 / 3) (surjFun (2 ^ (b' + 1)) b') := by omega
    have hc_lb := hsmall (le_trans (le_max_left m₁ 16) hm_ge) hd1 hw hd_lt P' hP'_comp
    have hd_r : (C₀ / 4) * ((2 : ℝ) ^ (b + 1)) ^ (3 / 7 : ℝ) / ((b : ℝ) ^ p) ≤ (d : ℝ) := by
      have hpos : 1 ≤ signApproxDegree (1 / 3) (surjFun (2 ^ (b' + 1)) b') := by omega
      have hhalf : (signApproxDegree (1 / 3) (surjFun (2 ^ (b' + 1)) b') : ℝ) / 2 ≤ (d : ℝ) := by
        simp only [d, Nat.cast_sub hpos, Nat.cast_one]
        have : (2 : ℝ) ≤ (signApproxDegree (1 / 3) (surjFun (2 ^ (b' + 1)) b') : ℝ) :=
          hdeg2.trans hdeg
        linarith
      have h1 : C₀ * ((1 / 2 : ℝ) * ((2 : ℝ) ^ (b + 1)) ^ (3 / 7 : ℝ)) / ((b : ℝ) ^ p) ≤
          (signApproxDegree (1 / 3) (surjFun (2 ^ (b' + 1)) b') : ℝ) :=
        (div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_left h2b'_ge hC₀.le) hb'_pos hbp_le).trans hdeg
      have h2 : (C₀ / 4) * ((2 : ℝ) ^ (b + 1)) ^ (3 / 7 : ℝ) / ((b : ℝ) ^ p) =
          (C₀ * ((1 / 2 : ℝ) * ((2 : ℝ) ^ (b + 1)) ^ (3 / 7 : ℝ)) / ((b : ℝ) ^ p)) / 2 := by ring
      linarith
    have hc_ge := (mul_le_mul_of_nonneg_left hd_r hc_cc.le).trans hc_lb
    have h1 := mul_le_mul_of_nonneg_right (min_le_right (1 / 8 : ℝ) (c_cc * C₀ / 4))
      (show 0 ≤ ((2 : ℝ) ^ (b + 1)) ^ (3 / 7 : ℝ) / ((b : ℝ) ^ p) by positivity)
    rw [comm_commProtocolComap] at hc_ge
    have hrew : (c_cc * C₀ / 4) * (((2 : ℝ) ^ (b + 1)) ^ (3 / 7 : ℝ) / (b : ℝ) ^ p) =
        c_cc * ((C₀ / 4) * ((2 : ℝ) ^ (b + 1)) ^ (3 / 7 : ℝ) / (b : ℝ) ^ p) := by ring
    rw [hrew] at h1
    have hc_final : min (1 / 8 : ℝ) (c_cc * C₀ / 4) *
        ((2 : ℝ) ^ (b + 1)) ^ (3 / 7 : ℝ) / (b : ℝ) ^ p ≤ (P.comm : ℝ) := by
      rw [mul_div_assoc]; exact h1.trans hc_ge
    linarith [show (0 : ℝ) ≤ (w : ℝ) from Nat.cast_nonneg w]
  · push Not at hw
    have h2a16 : (16 : ℝ) ≤ (2 : ℝ) ^ a := by exact_mod_cast (le_trans (le_max_right m₁ 16) hm_ge)
    have hw_ge : (1 / 8 : ℝ) * ((2 : ℝ) ^ (b + 1)) ^ (3 / 7 : ℝ) ≤ (w : ℝ) := by
      have : 2 ^ a - 3 ≤ w := by omega
      have hcast : ((2 ^ a - 3 : ℕ) : ℝ) ≤ (w : ℝ) := by exact_mod_cast this
      have h3 : 3 ≤ 2 ^ a := by have := le_trans (le_max_right m₁ 16) hm_ge; omega
      rw [Nat.cast_sub h3] at hcast; push_cast at hcast; linarith
    have hbp1 : (1 : ℝ) ≤ (b : ℝ) ^ p := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ b))
    have hdiv_le : ((2 : ℝ) ^ (b + 1)) ^ (3 / 7 : ℝ) / ((b : ℝ) ^ p) ≤
      ((2 : ℝ) ^ (b + 1)) ^ (3 / 7 : ℝ) :=
      div_le_self (by positivity) hbp1
    have h1 := mul_le_mul_of_nonneg_right (min_le_left (1 / 8 : ℝ) (c_cc * C₀ / 4))
      (show 0 ≤ ((2 : ℝ) ^ (b + 1)) ^ (3 / 7 : ℝ) / ((b : ℝ) ^ p) by positivity)
    have h2 : (1 / 8 : ℝ) * (((2 : ℝ) ^ (b + 1)) ^ (3 / 7 : ℝ) / ((b : ℝ) ^ p)) ≤
        (1 / 8 : ℝ) * ((2 : ℝ) ^ (b + 1)) ^ (3 / 7 : ℝ) :=
      mul_le_mul_of_nonneg_left hdiv_le (by norm_num)
    rw [mul_div_assoc]
    linarith [show (0 : ℝ) ≤ (P.comm : ℝ) from Nat.cast_nonneg P.comm]

/-- Matching `QMA^cc` lower bound for `kED_{2^b, 2^b} ∘ g_{k_g}` (`qma-cc-batch-ver.tex:165`):
for every `k ≥ 2` and `k_g ≥ 2`, `QMA^cc(kED_{2^b, 2^b} ∘ g_{k_g}) = Ω̃((2^b)^{(3k-1)/(7k-1)})`.

Proved unconditionally under standard Lean axioms using `mtz_kED_apdeg_lower`. -/
theorem qma_cc_lower_bounds_kED {k k_g : ℕ} (hk : 2 ≤ k) (hkg : 2 ≤ k_g) :
    ∃ (C : ℝ) (p b₀ : ℕ), 0 < C ∧
      ∀ b : ℕ, b₀ ≤ b →
        C * ((2 : ℝ) ^ b) ^ ((3 * (k : ℝ) - 1) / (7 * (k : ℝ) - 1)) / ((b : ℝ) ^ p) ≤
          (qmaCommComplexity
            (X := Fin (2 ^ b * b) → BitString k_g)
            (Y := Fin (2 ^ b * b) → Fin k_g × Bool)
            (fun xy => kEDFun k (2 ^ b) b
              (fun i => indexGadget k_g (xy.1 i) (xy.2 i))) : ℝ) := by
  obtain ⟨c_cc, m₁, hc_cc, hsmall⟩ := (qma_cc_lb_small_error hkg).2
  obtain ⟨C₀, p, b₁, hC₀, hb₁, hmtz⟩ := mtz_kED_apdeg_lower k hk
  have hex_b0 : ∃ b₀ : ℕ, 1 ≤ b₀ ∧
      ∀ b : ℕ, b₀ ≤ b →
        max m₁ 16 ≤ 2 ^ (((3 * k - 1) * b) / (7 * k - 1)) ∧
        b₁ ≤ b - ((3 * k - 1) * b) / (7 * k - 1) ∧
        (2 : ℝ) ≤ C₀ * ((2 : ℝ) ^ (b - ((3 * k - 1) * b) / (7 * k - 1))) ^
            (3 / 4 - 1 / (4 * (k : ℝ))) /
          ((b - ((3 * k - 1) * b) / (7 * k - 1) : ℕ) : ℝ) ^ p := by
    have hexp_pos : (1 / 2 : ℝ) ≤ 3 / 4 - 1 / (4 * (k : ℝ)) := by
      have : (2 : ℝ) ≤ k := by exact_mod_cast hk
      have : 1 / (4 * (k : ℝ)) ≤ 1 / 8 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    have hpow_poly : ∀ (q : ℕ) (A : ℝ), ∃ r₀ : ℕ, 1 ≤ r₀ ∧
        ∀ r : ℕ, r₀ ≤ r → A * ((r : ℝ) ^ q) ≤ (2 : ℝ) ^ ((1 / 2 : ℝ) * (r : ℝ)) := by
      intro q A
      have hlog : (1 / 4 : ℝ) ≤ (1 / 2 : ℝ) * Real.log 2 := by linarith [Real.log_two_gt_d9]
      let B : ℝ := max A 1 * ((Nat.factorial (q + 1) : ℝ) * (4 : ℝ) ^ (q + 1)) + 1
      refine ⟨⌈B⌉₊ + 2, by omega, fun r hr => ?_⟩
      have hr_ge : B ≤ (r : ℝ) := le_trans (Nat.le_ceil B) (by exact_mod_cast (by omega : ⌈B⌉₊ ≤ r))
      have hexp := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ (r : ℝ) / 4 by positivity) (q + 2)
      have hterm : ((r : ℝ) / 4) ^ (q + 1) / (Nat.factorial (q + 1) : ℝ) ≤ Real.exp ((r : ℝ) / 4) :=
        (Finset.single_le_sum (fun _ _ => by positivity)
          (Finset.mem_range.mpr (Nat.lt_succ_self _))).trans hexp
      have hexp_le : Real.exp ((r : ℝ) / 4) ≤ (2 : ℝ) ^ ((1 / 2 : ℝ) * (r : ℝ)) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact Real.exp_le_exp.mpr (by nlinarith)
      have h1 : A * (r : ℝ) ^ q ≤ ((r : ℝ) / 4) ^ (q + 1) / (Nat.factorial (q + 1) : ℝ) := by
        rw [div_pow, div_div, le_div_iff₀ (by positivity)]
        have hB1 : max A 1 * ((Nat.factorial (q + 1) : ℝ) * (4 : ℝ) ^ (q + 1)) ≤ (r : ℝ) := by
          have : max A 1 * ((Nat.factorial (q + 1) : ℝ) * (4 : ℝ) ^ (q + 1)) ≤ B := by
            simp only [B]; linarith
          linarith
        calc A * (r : ℝ) ^ q * ((4 : ℝ) ^ (q + 1) * (Nat.factorial (q + 1) : ℝ))
            ≤ max A 1 * ((Nat.factorial (q + 1) : ℝ) * (4 : ℝ) ^ (q + 1)) * (r : ℝ) ^ q := by
              have : A * (r : ℝ) ^ q * ((4 : ℝ) ^ (q + 1) * (Nat.factorial (q + 1) : ℝ)) =
                  A * ((Nat.factorial (q + 1) : ℝ) * (4 : ℝ) ^ (q + 1)) * (r : ℝ) ^ q := by ring
              rw [this]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (le_max_left A 1) (by positivity)) (by positivity)
          _ ≤ (r : ℝ) * (r : ℝ) ^ q := mul_le_mul_of_nonneg_right hB1 (by positivity)
          _ = (r : ℝ) ^ (q + 1) := by rw [pow_succ, mul_comm]
      exact (h1.trans hterm).trans hexp_le
    obtain ⟨r₀, hr₀, hgr⟩ := hpow_poly p (2 / C₀)
    refine ⟨max (3 * (max m₁ 16) + 7 * k) (max (3 * b₁ + 7 * k) (3 * r₀ +
      7 * k)), by omega, fun b hb => ?_⟩
    have ha_ge : max m₁ 16 ≤ ((3 * k - 1) * b) / (7 * k - 1) := by
      have h1 : 3 * (max m₁ 16) + 7 * k ≤ b := le_trans (le_max_left _ _) hb
      refine (Nat.le_div_iff_mul_le (by omega)).mpr ?_
      have h3k : 7 * k - 1 ≤ 3 * (3 * k - 1) := by omega
      calc max m₁ 16 * (7 * k - 1) ≤ max m₁ 16 * (3 * (3 * k - 1)) := Nat.mul_le_mul_left _ h3k
        _ = (3 * k - 1) * (3 * max m₁ 16) := by ring
        _ ≤ (3 * k - 1) * b := Nat.mul_le_mul_left _ (by omega)
    have hb'_ge1 : b₁ ≤ b - ((3 * k - 1) * b) / (7 * k - 1) := by
      have h1 : 3 * b₁ + 7 * k ≤ b := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hb)
      have hsub_k : 4 * k + (3 * k - 1) = 7 * k - 1 := by omega
      have hkb : 4 * k * b + (3 * k - 1) * b = (7 * k - 1) * b := by rw [← add_mul, hsub_k]
      have h3 : (7 * k - 1) * (((3 * k - 1) * b) / (7 * k - 1)) ≤ (3 * k - 1) * b :=
        Nat.mul_div_le _ _
      have h4 : 4 * k * b ≤ (7 * k - 1) * (b - ((3 * k - 1) * b) / (7 * k - 1)) := by
        rw [Nat.mul_sub]; omega
      have h7_le : 7 * k - 1 ≤ 12 * k := by omega
      have hmul1 : (7 * k - 1) * b₁ ≤
          (7 * k - 1) * (b - ((3 * k - 1) * b) / (7 * k - 1)) := by
        calc (7 * k - 1) * b₁ ≤ 12 * k * b₁ := Nat.mul_le_mul_right _ h7_le
          _ = 4 * k * (3 * b₁) := by ring
          _ ≤ 4 * k * b := Nat.mul_le_mul_left _ (by omega)
          _ ≤ (7 * k - 1) * (b - ((3 * k - 1) * b) / (7 * k - 1)) := h4
      exact Nat.le_of_mul_le_mul_left hmul1 (by omega)
    have hb'_ger : r₀ ≤ b - ((3 * k - 1) * b) / (7 * k - 1) := by
      have h1 : 3 * r₀ + 7 * k ≤ b := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hb)
      have hsub_k : 4 * k + (3 * k - 1) = 7 * k - 1 := by omega
      have hkb : 4 * k * b + (3 * k - 1) * b = (7 * k - 1) * b := by rw [← add_mul, hsub_k]
      have h3 : (7 * k - 1) * (((3 * k - 1) * b) / (7 * k - 1)) ≤ (3 * k - 1) * b :=
        Nat.mul_div_le _ _
      have h4 : 4 * k * b ≤ (7 * k - 1) * (b - ((3 * k - 1) * b) / (7 * k - 1)) := by
        rw [Nat.mul_sub]; omega
      have h7_le : 7 * k - 1 ≤ 12 * k := by omega
      have hmul1 : (7 * k - 1) * r₀ ≤
          (7 * k - 1) * (b - ((3 * k - 1) * b) / (7 * k - 1)) := by
        calc (7 * k - 1) * r₀ ≤ 12 * k * r₀ := Nat.mul_le_mul_right _ h7_le
          _ = 4 * k * (3 * r₀) := by ring
          _ ≤ 4 * k * b := Nat.mul_le_mul_left _ (by omega)
          _ ≤ (7 * k - 1) * (b - ((3 * k - 1) * b) / (7 * k - 1)) := h4
      exact Nat.le_of_mul_le_mul_left hmul1 (by omega)
    refine ⟨le_trans ha_ge (Nat.le_of_lt (Nat.lt_two_pow_self)), hb'_ge1, ?_⟩
    set r := b - ((3 * k - 1) * b) / (7 * k - 1)
    have h1 := hgr r hb'_ger
    have h2 : (2 : ℝ) ^ ((1 / 2 : ℝ) * (r : ℝ)) ≤ ((2 : ℝ) ^ r) ^ (3 / 4 - 1 / (4 * (k : ℝ))) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm (r : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_right hexp_pos (Nat.cast_nonneg r))
    rw [le_div_iff₀ (pow_pos (Nat.cast_pos.mpr (by omega)) p)]
    have h4 := mul_le_mul_of_nonneg_left (h1.trans h2) hC₀.le
    rw [← mul_assoc, mul_div_cancel₀ _ hC₀.ne'] at h4
    linarith
  obtain ⟨b₀, hb₀, hb₀_spec⟩ := hex_b0
  refine ⟨min (1 / 4) (c_cc * C₀ / 4), p, max b₀ 14, lt_min (by norm_num) (by positivity), ?_⟩
  intro b hb
  obtain ⟨hm_ge, hb'_ge, hdeg2⟩ := hb₀_spec b (le_trans (le_max_left _ _) hb)
  have hb14 : 14 ≤ b := le_trans (le_max_right _ _) hb
  set a : ℕ := ((3 * k - 1) * b) / (7 * k - 1)
  set b' : ℕ := b - a
  have hab : a + b' = b := by
    have : a ≤ b := Nat.div_le_of_le_mul (Nat.mul_le_mul_right b (by omega : 3 * k - 1 ≤ 7 * k - 1))
    omega
  have hN_eq : 2 ^ a * 2 ^ b' = 2 ^ b := by rw [← pow_add, hab]
  let φ : BitString (2 ^ a * (2 ^ b' * b')) → BitString (2 ^ b * b) := fun x q =>
    let ij := finProdFinEquiv.symm q
    disjointRangeEmbed a b' (2 ^ b') x
      (finProdFinEquiv (Fin.cast hN_eq.symm ij.1, Fin.cast hab.symm ij.2))
  have hφ_lit : ∀ q : Fin (2 ^ b * b),
      (∃ c : Bool, ∀ x, φ x q = c) ∨ (∃ r : Fin (2 ^ a * (2 ^ b' * b')), ∀ x, φ x q = x r) :=
    fun q => disjointRangeEmbed_is_literal a b' (2 ^ b') _
  have hφ_eq : ∀ x : BitString (2 ^ a * (2 ^ b' * b')),
      kEDFun k (2 ^ b) b (φ x) = blockComp (andFun (2 ^ a)) (kEDFun k (2 ^ b') b') x := by
    intro x
    rw [← kEDFun_disjointRangeEmbed k a b' (2 ^ b') x]
    rw [Bool.eq_iff_iff, kEDFun_eq_true_iff, kEDFun_eq_true_iff]
    have hdec : ∀ i : Fin (2 ^ a * 2 ^ b'),
        (decodeTuple (2 ^ b) b (φ x) (Fin.cast hN_eq i)).1 =
        (decodeTuple (2 ^ a * 2 ^ b') (a + b') (disjointRangeEmbed a b' (2 ^ b') x) i).1 := by
      intro i; simp only [decodeTuple_apply, decodeFin_val_eq_sum, φ]
      refine Fintype.sum_equiv (Fin.castOrderIso hab).symm.toEquiv _ _ fun j => ?_
      simp
    have hcard_eq : ∀ r : Fin (2 ^ (a + b')),
        #{i : Fin (2 ^ b) | decodeTuple (2 ^ b) b (φ x) i = Fin.cast (congrArg (2 ^ ·) hab) r} =
        #{i : Fin (2 ^ a * 2 ^ b') |
          decodeTuple (2 ^ a * 2 ^ b') (a + b') (disjointRangeEmbed a b' (2 ^ b') x) i = r} := by
      intro r
      refine Finset.card_bij (fun i _ => Fin.cast hN_eq.symm i)
        (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext ?_⟩)
        (fun i₁ _ i₂ _ h => by simpa using congrArg (Fin.cast hN_eq) h)
        (fun i hi => ⟨Fin.cast hN_eq i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext ?_⟩,
          by simp⟩)
      · have h1 := congrArg Fin.val (Finset.mem_filter.mp hi).2
        have h2 := hdec (Fin.cast hN_eq.symm i)
        rw [show Fin.cast hN_eq (Fin.cast hN_eq.symm i) = i by ext; rfl] at h2
        rw [← h2, h1]; rfl
      · have h1 := congrArg Fin.val (Finset.mem_filter.mp hi).2
        rw [hdec i, h1]; rfl
    constructor
    · intro h r; rw [← hcard_eq r]; exact h _
    · intro h r
      have h' := h (Fin.cast (congrArg (2 ^ ·) hab.symm) r)
      rw [← hcard_eq] at h'; convert h' using 2; ext; rfl
  obtain ⟨fX, fY, hfXY⟩ := gadget_comapLiteral (by omega : 1 ≤ k_g) φ hφ_lit
  refine le_qmaCommComplexity fun {w} P hP => ?_
  let P' := commProtocolComap P fX fY
  have hP'_comp : P'.Computes (fun xy => blockComp (andFun (2 ^ a)) (kEDFun k (2 ^ b') b')
      (fun i => indexGadget k_g (xy.1 i) (xy.2 i))) (1 / 3) (1 / 3) :=
    computes_commProtocolComap_gadget hfXY hφ_eq hP
  have h2a_ge : (1 / 2 : ℝ) * ((2 : ℝ) ^ b) ^ ((3 * (k : ℝ) - 1) / (7 * (k : ℝ) - 1)) ≤
    (2 : ℝ) ^ a := by
    have hexp : (3 * (k : ℝ) - 1) / (7 * (k : ℝ) - 1) * (b : ℝ) - 1 ≤ (a : ℝ) := by
      have hdiv : (7 * k - 1) * a + ((3 * k - 1) * b) % (7 * k - 1) = (3 * k - 1) * b :=
        Nat.div_add_mod ((3 * k - 1) * b) (7 * k - 1)
      have hmod := Nat.mod_lt ((3 * k - 1) * b) (show 0 < 7 * k - 1 by omega)
      have hnat : (3 * k - 1) * b ≤ (7 * k - 1) * a + (7 * k - 1) := by omega
      have hcast : ((3 * (k : ℝ) - 1) * (b : ℝ)) ≤
        (7 * (k : ℝ) - 1) * (a : ℝ) + (7 * (k : ℝ) - 1) := by
        have hc : (((3 * k - 1) * b : ℕ) : ℝ) ≤ (((7 * k - 1) * a + (7 * k - 1) : ℕ) : ℝ) := by
          exact_mod_cast hnat
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega),
          Nat.cast_sub (by omega)] at hc
        push_cast at hc; linarith
      have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      rw [div_mul_eq_mul_div, sub_le_iff_le_add, div_le_iff₀ (by linarith)]
      linarith
    have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp
    rw [Real.rpow_sub (by norm_num), Real.rpow_one,
      mul_comm ((3 * (k : ℝ) - 1) / (7 * (k : ℝ) - 1)),
      Real.rpow_mul (by norm_num), Real.rpow_natCast, Real.rpow_natCast] at hpow
    linarith
  have h2b'_ge : ((2 : ℝ) ^ b) ^ ((3 * (k : ℝ) - 1) / (7 * (k : ℝ) - 1)) ≤
      ((2 : ℝ) ^ b') ^ (3 / 4 - 1 / (4 * (k : ℝ))) := by
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hden_pos : (0 : ℝ) < 7 * (k : ℝ) - 1 := by linarith
    have hk_pos : (0 : ℝ) < k := by positivity
    have hexp : (3 * (k : ℝ) - 1) / (7 * (k : ℝ) - 1) * (b : ℝ) ≤
        (3 / 4 - 1 / (4 * (k : ℝ))) * (b' : ℝ) := by
      have hsub_k : 4 * k + (3 * k - 1) = 7 * k - 1 := by omega
      have hkb : 4 * k * b + (3 * k - 1) * b = (7 * k - 1) * b := by rw [← add_mul, hsub_k]
      have hmul : (7 * k - 1) * a ≤ (3 * k - 1) * b := Nat.mul_div_le _ _
      have hnat : 4 * k * b ≤ (7 * k - 1) * b' := by
        have : (7 * k - 1) * b' = (7 * k - 1) * b - (7 * k - 1) * a := by rw [Nat.mul_sub]
        omega
      have hcast : 4 * (k : ℝ) * (b : ℝ) ≤ (7 * (k : ℝ) - 1) * (b' : ℝ) := by
        have hc : ((4 * k * b : ℕ) : ℝ) ≤ (((7 * k - 1) * b' : ℕ) : ℝ) := by exact_mod_cast hnat
        simp only [Nat.cast_mul, Nat.cast_sub (show 1 ≤ 7 * k by omega), Nat.cast_ofNat,
          Nat.cast_one] at hc
        linarith
      have hfrac : 3 / 4 - 1 / (4 * (k : ℝ)) = (3 * (k : ℝ) - 1) / (4 * (k : ℝ)) := by
        field_simp [hk_pos.ne']
      rw [hfrac, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ hden_pos (by positivity)]
      have h3k : 0 ≤ 3 * (k : ℝ) - 1 := by linarith
      nlinarith only [hcast, h3k]
    have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp
    rwa [mul_comm ((3 * (k : ℝ) - 1) / (7 * (k : ℝ) - 1)), Real.rpow_mul (by norm_num),
      mul_comm (3 / 4 - 1 / (4 * (k : ℝ))), Real.rpow_mul (by norm_num),
      Real.rpow_natCast, Real.rpow_natCast] at hpow
  have hbp_le : ((b' : ℝ) ^ p) ≤ ((b : ℝ) ^ p) :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_le b a) p
  have hb'_pos : (0 : ℝ) < (b' : ℝ) ^ p := pow_pos (Nat.cast_pos.mpr (by omega)) p
  by_cases hw : w ≤ 2 ^ a - 4
  · have hdeg := hmtz b' hb'_ge
    let d := signApproxDegree (1 / 3) (kEDFun k (2 ^ b') b') - 1
    have hd1 : 1 ≤ d := by
      have : (2 : ℝ) ≤ (signApproxDegree (1 / 3) (kEDFun k (2 ^ b') b') : ℝ) := hdeg2.trans hdeg
      have : 2 ≤ signApproxDegree (1 / 3) (kEDFun k (2 ^ b') b') := by exact_mod_cast this
      omega
    have hd_lt : d < signApproxDegree (1 / 3) (kEDFun k (2 ^ b') b') := by omega
    have hc_lb := hsmall (le_trans (le_max_left m₁ 16) hm_ge) hd1 hw hd_lt P' hP'_comp
    have hd_r : (C₀ / 2) * ((2 : ℝ) ^ b) ^ ((3 * (k : ℝ) - 1) / (7 * (k : ℝ) - 1)) / ((b : ℝ) ^ p) ≤
      (d : ℝ) := by
      have hpos : 1 ≤ signApproxDegree (1 / 3) (kEDFun k (2 ^ b') b') := by omega
      have hhalf : (signApproxDegree (1 / 3) (kEDFun k (2 ^ b') b') : ℝ) / 2 ≤ (d : ℝ) := by
        simp only [d, Nat.cast_sub hpos, Nat.cast_one]
        have : (2 : ℝ) ≤ (signApproxDegree (1 / 3) (kEDFun k (2 ^ b') b') : ℝ) := hdeg2.trans hdeg
        linarith
      have h1 : C₀ * ((2 : ℝ) ^ b) ^ ((3 * (k : ℝ) - 1) / (7 * (k : ℝ) - 1)) / ((b : ℝ) ^ p) ≤
          (signApproxDegree (1 / 3) (kEDFun k (2 ^ b') b') : ℝ) :=
        (div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_left h2b'_ge hC₀.le) hb'_pos hbp_le).trans hdeg
      have h2 : (C₀ / 2) * ((2 : ℝ) ^ b) ^ ((3 * (k : ℝ) - 1) / (7 * (k : ℝ) - 1)) / ((b : ℝ) ^ p) =
          (C₀ * ((2 : ℝ) ^ b) ^ ((3 * (k : ℝ) - 1) / (7 * (k : ℝ) - 1)) / ((b : ℝ) ^ p)) / 2 := by
            ring
      linarith
    have hc_ge := (mul_le_mul_of_nonneg_left hd_r hc_cc.le).trans hc_lb
    have hmin_le : min (1 / 4 : ℝ) (c_cc * C₀ / 4) ≤ c_cc * C₀ / 2 :=
      (min_le_right _ _).trans (by linarith [mul_pos hc_cc hC₀])
    have h1 := mul_le_mul_of_nonneg_right hmin_le
      (show 0 ≤ ((2 : ℝ) ^ b) ^ ((3 * (k : ℝ) - 1) / (7 * (k : ℝ) -
        1)) / ((b : ℝ) ^ p) by positivity)
    rw [comm_commProtocolComap] at hc_ge
    have hrew : (c_cc * C₀ / 2) *
        (((2 : ℝ) ^ b) ^ ((3 * (k : ℝ) - 1) / (7 * (k : ℝ) - 1)) / (b : ℝ) ^ p) =
        c_cc * ((C₀ / 2) *
          ((2 : ℝ) ^ b) ^ ((3 * (k : ℝ) - 1) / (7 * (k : ℝ) - 1)) / (b : ℝ) ^ p) := by ring
    rw [hrew] at h1
    have hc_final : min (1 / 4 : ℝ) (c_cc * C₀ / 4) *
        ((2 : ℝ) ^ b) ^ ((3 * (k : ℝ) - 1) / (7 * (k : ℝ) - 1)) / (b : ℝ) ^ p ≤
          (P.comm : ℝ) := by
      rw [mul_div_assoc]; exact h1.trans hc_ge
    linarith [show (0 : ℝ) ≤ (w : ℝ) from Nat.cast_nonneg w]
  · push Not at hw
    have h2a16 : (16 : ℝ) ≤ (2 : ℝ) ^ a := by exact_mod_cast (le_trans (le_max_right m₁ 16) hm_ge)
    have hw_ge : (1 / 4 : ℝ) * ((2 : ℝ) ^ b) ^ ((3 * (k : ℝ) - 1) / (7 * (k : ℝ) - 1)) ≤
      (w : ℝ) := by
      have : 2 ^ a - 3 ≤ w := by omega
      have hcast : ((2 ^ a - 3 : ℕ) : ℝ) ≤ (w : ℝ) := by exact_mod_cast this
      have h3 : 3 ≤ 2 ^ a := by have := le_trans (le_max_right m₁ 16) hm_ge; omega
      rw [Nat.cast_sub h3] at hcast; push_cast at hcast; linarith
    have hbp1 : (1 : ℝ) ≤ (b : ℝ) ^ p := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ b))
    have hdiv_le : ((2 : ℝ) ^ b) ^ ((3 * (k : ℝ) - 1) / (7 * (k : ℝ) - 1)) / ((b : ℝ) ^ p) ≤
        ((2 : ℝ) ^ b) ^ ((3 * (k : ℝ) - 1) / (7 * (k : ℝ) - 1)) :=
      div_le_self (by positivity) hbp1
    have h1 := mul_le_mul_of_nonneg_right (min_le_left (1 / 4 : ℝ) (c_cc * C₀ / 4))
      (show 0 ≤ ((2 : ℝ) ^ b) ^ ((3 * (k : ℝ) - 1) / (7 * (k : ℝ) -
        1)) / ((b : ℝ) ^ p) by positivity)
    have h2 : (1 / 4 : ℝ) *
        (((2 : ℝ) ^ b) ^ ((3 * (k : ℝ) - 1) / (7 * (k : ℝ) - 1)) / ((b : ℝ) ^ p)) ≤
        (1 / 4 : ℝ) * ((2 : ℝ) ^ b) ^ ((3 * (k : ℝ) - 1) / (7 * (k : ℝ) - 1)) :=
      mul_le_mul_of_nonneg_left hdiv_le (by norm_num)
    rw [mul_div_assoc]
    linarith [show (0 : ℝ) ≤ (P.comm : ℝ) from Nat.cast_nonneg P.comm]

/-! ### Non-Degenerate Joint-Hypothesis Witnesses -/

/-- Non-degenerate witness that `RelaxedSBQPDual` is inhabited on `andFun 2`
(`M = 1, ε = 1/8, d = 1`). -/
theorem witness_relaxedSBQPDual_nondegenerate :
    ∃ φ : BitString 2 → ℝ, RelaxedSBQPDual 1 (1 / 8) 1 (andFun 2) φ := by
  obtain ⟨φ, hcorr, hl1, hphd, hos, _, _⟩ := apdeg_dual_nonstrict_counterexample
  refine ⟨φ, by linarith, hl1.le, hphd, ?_⟩
  have h0 : ∑ x : BitString 2 with andFun 2 x = true ∧ 0 < φ x, φ x = 0 :=
    Finset.sum_eq_zero fun x hx => by
      have h1 := hos x (Finset.mem_filter.mp hx).2.1
      have h2 := (Finset.mem_filter.mp hx).2.2
      linarith
  rw [h0]; norm_num

/-- Non-degenerate witness that `HasSBQPApproxDeg` is inhabited on `orFun 2`. -/
theorem witness_hasSBQPApproxDeg_nondegenerate :
    HasSBQPApproxDeg 1 1 (1 / 4) (orFun 2) :=
  (sbqp_dual_nonstrict_counterexample).choose_spec.2.2.2.2

/-- Non-degenerate witness that `QMAQueryProtocol.Computes` is inhabited on `AND_1 ∘ OR_4^1`
with total cost `w + P.queries ≤ 3`. -/
theorem witness_qmaQueryProtocol_nondegenerate :
    ∃ (w : ℕ) (P : QMAQueryProtocol (1 * 4) w),
      P.Computes (blockComp (andFun 1) (orFun 4)) (1 / 3) (1 / 3) ∧ w + P.queries ≤ 3 := by
  have h := qma_dt_lower_bounds_andOr_unconstrained_counterexample.1 (n := 4) (by omega)
  obtain ⟨P0, hP0, _⟩ := exists_qmaQueryProtocol_exact (N := 1 * 4) (by omega)
    (blockComp (andFun 1) (orFun 4))
  have hP0' : P0.Computes (blockComp (andFun 1) (orFun 4)) (1 / 3) (1 / 3) :=
    ⟨fun x hx => let ⟨ψ, h1, h2⟩ := hP0.1 x hx; ⟨ψ, h1, by linarith⟩,
     fun x hx ψ hψ => (hP0.2 x hx ψ hψ).trans (by norm_num)⟩
  obtain ⟨w, P, hP, hEq⟩ := exists_protocol_eq_qmaQueryComplexity ⟨0, P0, hP0'⟩
  have hclog : Nat.clog 2 4 = 2 := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.clog_pow 2 2 (by norm_num)]
  refine ⟨w, P, hP, ?_⟩
  omega

/-- Non-degenerate witness that `QuantumCommProtocol.Computes` is inhabited on a non-constant
`Fin 2 × Fin 2` equality function. -/
theorem witness_quantumCommProtocol_nondegenerate :
    ∃ P : QuantumCommProtocol (Fin 2) (Fin 2) 0,
      P.Computes (fun p : Fin 2 × Fin 2 => decide (p.1 = p.2)) (1 / 3) (1 / 3) := by
  obtain ⟨P, hP⟩ := exists_quantumCommProtocol_exact (fun p : Fin 2 × Fin 2 => decide (p.1 = p.2))
  exact ⟨P, ⟨fun x y hxy => let ⟨ψ, h1, h2⟩ := hP.1 x y hxy; ⟨ψ, h1, by linarith⟩,
    fun x y hxy ψ hψ => (hP.2 x y hxy ψ hψ).trans (by norm_num)⟩⟩

end Papers.arxiv_2607_08888

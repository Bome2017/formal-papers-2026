module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shi-Qiang Chen, "On a problem of Nathanson
   related to strongly minimal asymptotic bases of order $h$", arXiv:2609.38865,
   https://arxiv.org/abs/2609.38865. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.Group.Pointwise.Finset.BigOperators
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.ZMod.Defs
public import Papers.arxiv_2609_38865.BlockParameters
public import Papers.arxiv_2609_38865.Defs

import PaperLib.Combinatorics.Additive.IntegerSumset.Affine
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2609_38865.ResidueAvoidance

/-!
# Higher-Order Interior Window Cover and Essential Representations

This module formalizes the higher-order (`3 ≤ h`, `p = h - 1 ≥ 2`) interior target-congruence
covering construction and essential-representation verification for the inductive basis step in
Shi-Qiang Chen's preprint `arXiv:2609.38865` under standard Lean axioms:

1. **Interior interval placement in `B_H(L)`**: centers `p = h - 1` identical integer intervals
   `V_i = [c_0 - T / p, c_0 + T / p] ∩ ℤ` at `c_0 = (\mathrm{mid}(J_0) - e_j) / p` inside the upper
   block interval `B_H(L)`, proving both inclusion in `B_H(L)` and the sumset margin
   `(J_0 - e_j) + [⌈-c_1 T⌉, ⌊c_1 T⌋] ⊆ ∑ i, V_i` at `c_1 = 1 / (10 p)` for `T ≥ 3 p`.
2. **Residue-avoiding interior summands `D_i`**: combines `p`-fold singleton Chinese remainder lifts
   at residue `r (mod q_j)` with sumset interval placement at scale `X = T` to construct
   `D : Fin (h - 1) → Finset ℤ` inside `B_H(L)` avoiding all prefix residues, satisfying
   `∑_i #(D_i) = O(T^{1 / (h - 1)})`, and covering `J_0 ∩ (t + q_j ℤ)` via `{e_j} + ∑_i D_i`.
3. **Essential `h`-fold representations in `P_a = J_1 ∩ (t + q_j ℤ)`**: combines exterior mixed-sum
   separation, block-interval disjointness, rigid `h`-fold block-sum classification, and prefix
   residue isolation to show `P_a ⊆ h • A_p \ h • (A_p.erase e_j)` with `#P_a ≥ c_P * (T / q_j)`.

## Main declarations

* `Papers.arxiv_2609_38865.lem37_higher_order`: uniform higher-order (`3 ≤ h`) interior-window
  summand construction and essential-representation lower bound with constants `L₀, C_D, c_P > 0`
  depending only on `h, θ` and the fixed parameters.

## Source correspondence

Corresponds to `Chen20260930.tex`, Section 3 (lines 3963–4224,
–).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_38865

open scoped Finset Pointwise

/-! ### 1. Finite Sumsets, Congruence Sums, and Arithmetic Progression Lower Bounds -/

private lemma sum_mem_fin_sum :
    ∀ {m : ℕ} {F : Fin m → Finset ℤ} {x : Fin m → ℤ},
      (∀ i, x i ∈ F i) → ∑ i, x i ∈ ∑ i, F i
  | 0, _, _, _ => by simp
  | m + 1, F, x, hx => by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    exact Finset.add_mem_add (sum_mem_fin_sum fun i ↦ hx i.castSucc) (hx (Fin.last m))

private lemma sum_subset_nsmul_finset :
    ∀ {m : ℕ} {D : Fin m → Finset ℤ} {S : Finset ℤ},
      (∀ i : Fin m, D i ⊆ S) → ∑ i : Fin m, D i ⊆ m • S
  | 0, _, _, _ => by simp
  | m + 1, D, S, hDS => by
    rw [Fin.sum_univ_castSucc, succ_nsmul]
    exact Finset.add_subset_add (sum_subset_nsmul_finset fun i ↦ hDS i.castSucc) (hDS (Fin.last m))

private lemma nsmul_subset_nsmul_finset {S T : Finset ℤ} (hST : S ⊆ T) :
    ∀ m : ℕ, m • S ⊆ m • T
  | 0 => by rw [zero_nsmul, zero_nsmul]
  | m + 1 => by
    rw [succ_nsmul, succ_nsmul]
    exact Finset.add_subset_add (nsmul_subset_nsmul_finset hST m) hST

private lemma mem_nsmul_iff_tuple :
    ∀ {m : ℕ} {S : Finset ℤ} {z : ℤ},
      z ∈ m • S ↔ ∃ x : Fin m → ℤ, (∀ i, x i ∈ S) ∧ ∑ i, x i = z
  | 0, _, z => by
    simp only [zero_nsmul, Finset.mem_zero, Finset.univ_eq_empty, Finset.sum_empty,
      IsEmpty.forall_iff, true_and]
    exact ⟨fun h ↦ ⟨Fin.elim0, h.symm⟩, fun ⟨_, h⟩ ↦ h.symm⟩
  | m + 1, S, z => by
    rw [succ_nsmul]
    refine ⟨fun hz ↦ ?_, fun ⟨x, hx, hsum⟩ ↦ ?_⟩
    · obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp hz
      obtain ⟨g, hg, rfl⟩ := mem_nsmul_iff_tuple.mp hu
      exact ⟨Fin.snoc g v, fun i ↦ i.lastCases (by simpa using hv) (fun l ↦ by simpa using hg l),
        by simp [Fin.sum_univ_castSucc]⟩
    · rw [← hsum, Fin.sum_univ_castSucc]
      exact Finset.add_mem_add
        (mem_nsmul_iff_tuple.mpr ⟨fun i ↦ x i.castSucc, fun i ↦ hx i.castSucc, rfl⟩)
        (hx (Fin.last m))

private lemma mem_nsmul_split_or_sdiff {B E : Finset ℤ} :
    ∀ (m : ℕ) {n : ℤ}, n ∈ m • B →
      (∃ s ∈ Finset.Icc 1 m, n ∈ s • E + (m - s) • (B \ E)) ∨ n ∈ m • (B \ E)
  | 0, n, hn => by
    rw [zero_nsmul, Finset.mem_zero] at hn
    exact Or.inr (by rw [hn, zero_nsmul]; exact Finset.zero_mem_zero)
  | m + 1, n, hn => by
    rw [succ_nsmul] at hn
    obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp hn
    rcases mem_nsmul_split_or_sdiff m hu with ⟨s, hs, hus⟩ | hu_sdiff
    · obtain ⟨hs1, hsm⟩ := Finset.mem_Icc.mp hs
      obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Finset.mem_add.mp hus
      by_cases hvE : v ∈ E
      · refine Or.inl ⟨s + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
        rw [Nat.succ_sub_succ_eq_sub, succ_nsmul, show u₁ + u₂ + v = (u₁ + v) + u₂ by ring]
        exact Finset.add_mem_add (Finset.add_mem_add hu₁ hvE) hu₂
      · refine Or.inl ⟨s, Finset.mem_Icc.mpr ⟨hs1, by omega⟩, ?_⟩
        rw [show m + 1 - s = (m - s) + 1 by omega, succ_nsmul, add_assoc]
        exact Finset.add_mem_add hu₁ (Finset.add_mem_add hu₂ (Finset.mem_sdiff.mpr ⟨hv, hvE⟩))
    · by_cases hvE : v ∈ E
      · refine Or.inl ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, ?_⟩
        rw [Nat.add_sub_cancel, one_nsmul, add_comm u v]
        exact Finset.add_mem_add hvE hu_sdiff
      · rw [succ_nsmul]
        exact Or.inr (Finset.add_mem_add hu_sdiff (Finset.mem_sdiff.mpr ⟨hv, hvE⟩))

private lemma modEq_sum_finset {α : Type*} (S : Finset α) {q : ℤ} {f g : α → ℤ}
    (hfg : ∀ a ∈ S, f a ≡ g a [ZMOD q]) :
    ∑ a ∈ S, f a ≡ ∑ a ∈ S, g a [ZMOD q] := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has]
    exact (hfg a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hfg b (Finset.mem_insert_of_mem hb))

private lemma sum_const_singleton_zmod {q : ℕ} (p : ℕ) (x : ZMod q) :
    (∑ _i : Fin p, ({x} : Finset (ZMod q))) = {(p : ZMod q) * x} := by
  induction p with
  | zero => ext y; simp [Finset.mem_zero]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, ih, Finset.singleton_add_singleton]; congr 1; push_cast; ring

private lemma card_Icc_div_le_card_filter_modEq (u v t : ℤ) {q : ℕ} (hq : 1 ≤ q) :
    #(Finset.Icc u v) / q ≤
      #((Finset.Icc u v).filter (fun n : ℤ ↦ n ≡ t [ZMOD (q : ℤ)])) := by
  let F : Finset ℤ := Finset.Icc u v
  let S : Finset ℤ := F.filter (fun n : ℤ ↦ n ≡ t [ZMOD (q : ℤ)])
  let m : ℕ := #F / q
  have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
  let φ : ℕ → ℤ := fun s ↦ u + (s : ℤ) * (q : ℤ) + (t - (u + (s : ℤ) * (q : ℤ))) % (q : ℤ)
  have hφ_bounds : ∀ s : ℕ,
      u + (s : ℤ) * (q : ℤ) ≤ φ s ∧ φ s < u + ((s + 1 : ℕ) : ℤ) * (q : ℤ) := fun s ↦ by
    have hnn := Int.emod_nonneg (t - (u + (s : ℤ) * (q : ℤ))) hqZ.ne'
    have hlt := Int.emod_lt_of_pos (t - (u + (s : ℤ) * (q : ℤ))) hqZ
    refine ⟨by dsimp [φ]; omega, ?_⟩
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    dsimp [φ]; omega
  have hφ_mem : ∀ s ∈ Finset.range m, φ s ∈ (S : Set ℤ) := fun s hs ↦ by
    have hs_lt : s < m := Finset.mem_range.mp hs
    have hmul_le : (s + 1) * q ≤ #F :=
      (Nat.mul_le_mul_right q (Nat.succ_le_of_lt hs_lt)).trans (Nat.div_mul_le_self #F q)
    have hF_pos : 0 < #F := lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos s) hq) hmul_le
    have huv : u ≤ v := Finset.nonempty_Icc.mp (Finset.card_pos.mp hF_pos)
    have hF_card : ((#F : ℕ) : ℤ) = v + 1 - u := by
      dsimp [F]; rw [Int.card_Icc, Int.toNat_of_nonneg (by omega)]
    have hmulZ : ((s + 1 : ℕ) : ℤ) * (q : ℤ) ≤ v + 1 - u := by
      rw [← hF_card]; exact_mod_cast hmul_le
    obtain ⟨hlo, hhi⟩ := hφ_bounds s
    have hsq_nn : 0 ≤ (s : ℤ) * (q : ℤ) := by positivity
    have hmem_F : φ s ∈ F := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hmod : φ s ≡ t [ZMOD (q : ℤ)] := by
      have hm1 := (Int.mod_modEq (t - (u + (s : ℤ) * (q : ℤ))) (q : ℤ)).add_left
        (u + (s : ℤ) * (q : ℤ))
      simpa only [φ, add_sub_cancel] using hm1
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hmem_F, hmod⟩)
  have hφ_inj : Set.InjOn φ (Finset.range m : Set ℕ) := fun s₁ _ s₂ _ heq ↦ by
    rcases lt_trichotomy s₁ s₂ with hlt | rfl | hgt
    · have hle : ((s₁ + 1 : ℕ) : ℤ) * (q : ℤ) ≤ (s₂ : ℤ) * (q : ℤ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hlt) hqZ.le
      linarith [(hφ_bounds s₁).2, (hφ_bounds s₂).1]
    · rfl
    · have hle : ((s₂ + 1 : ℕ) : ℤ) * (q : ℤ) ≤ (s₁ : ℤ) * (q : ℤ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hgt) hqZ.le
      linarith [(hφ_bounds s₂).2, (hφ_bounds s₁).1]
  simpa only [Finset.card_range, m, F, S] using Finset.card_le_card_of_injOn φ hφ_mem hφ_inj

private lemma card_filter_modEq_Icc_real_ge (u v t : ℤ) {q : ℕ} (hq : 1 ≤ q) :
    (#(Finset.Icc u v) : ℝ) / (q : ℝ) - 1 ≤
      (#((Finset.Icc u v).filter (fun n : ℤ ↦ n ≡ t [ZMOD (q : ℤ)])) : ℝ) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hlt_nat : #(Finset.Icc u v) < #(Finset.Icc u v) / q * q + q :=
    Nat.lt_div_mul_add hq
  have hle_real : (#(Finset.Icc u v) : ℝ) ≤
      (((#(Finset.Icc u v) / q : ℕ) : ℝ) + 1) * (q : ℝ) := by
    have hcast : (#(Finset.Icc u v) : ℝ) ≤
        ((#(Finset.Icc u v) / q * q + q : ℕ) : ℝ) := by
      exact_mod_cast hlt_nat.le
    push_cast at hcast; linarith
  have hdiv : (#(Finset.Icc u v) : ℝ) / (q : ℝ) - 1 ≤ ((#(Finset.Icc u v) / q : ℕ) : ℝ) := by
    have h1 := (div_le_iff₀ hq_pos).mpr hle_real
    linarith
  exact hdiv.trans (by exact_mod_cast card_Icc_div_le_card_filter_modEq u v t hq)

/-! ### 2. Higher-Order Scale Threshold and Summand Interval Margin Bounds -/

private lemma higher_order_scale_bounds {h b : ℕ} {θ ρ R σ ζ η q₀ Cstar : ℝ}
    (hh3 : 3 ≤ h) (hθ_lo : 1 / (h : ℝ) < θ) (hθ_hi : θ ≤ 1 / ((h - 1 : ℕ) : ℝ))
    (hbounds : FixedParamBounds h b ρ R σ ζ η q₀ Cstar) :
    ∃ L₀ > (0 : ℝ), ∀ L : ℝ, L₀ ≤ L →
      let T : ℕ := ⌊σ * L ^ (((h - 1 : ℕ) : ℝ) * θ)⌋₊
      1 ≤ L ∧ 3 * (h - 1) ≤ T ∧ (T : ℝ) ≤ σ * L ∧ σ < paramEps ρ / (100 * (h : ℝ)) := by
  have hfb := fixedParamBounds_iff.mp hbounds
  have hσ_pos : 0 < σ := hfb.2.2.2.2.1
  have hσ_lt : σ < paramEps ρ / (100 * (h : ℝ)) := hfb.2.2.2.2.2.1
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
  have hp_pos : (0 : ℝ) < ((h - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < h - 1)
  have hθ_pos : 0 < θ := lt_trans (div_pos zero_lt_one hh_pos) hθ_lo
  let κ : ℝ := ((h - 1 : ℕ) : ℝ) * θ
  have hκ_pos : 0 < κ := mul_pos hp_pos hθ_pos
  have hκ_le_one : κ ≤ 1 :=
    (mul_le_mul_of_nonneg_left hθ_hi hp_pos.le).trans_eq (mul_one_div_cancel hp_pos.ne')
  let T_req : ℝ := ((3 * (h - 1) : ℕ) : ℝ)
  let L₀ : ℝ := max 1 ((T_req / σ) ^ (1 / κ))
  refine ⟨L₀, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun L hL ↦ ?_⟩
  intro T
  have hL1 : 1 ≤ L := (le_max_left 1 _).trans hL
  have hL_pow : (T_req / σ) ^ (1 / κ) ≤ L := (le_max_right 1 _).trans hL
  have hT_ge_real : T_req ≤ σ * L ^ κ := by
    have hrpow := Real.rpow_le_rpow (by positivity) hL_pow hκ_pos.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hκ_pos.ne', Real.rpow_one] at hrpow
    exact (div_le_iff₀' hσ_pos).mp hrpow
  have hT_le : (T : ℝ) ≤ σ * L :=
    (Nat.floor_le (by positivity)).trans
      (mul_le_mul_of_nonneg_left
        ((Real.rpow_le_rpow_of_exponent_le hL1 hκ_le_one).trans_eq (Real.rpow_one L)) hσ_pos.le)
  exact ⟨hL1, Nat.le_floor hT_ge_real, hT_le, hσ_lt⟩

private lemma higher_order_interval_placement_bounds {h b e_j T : ℕ}
    {ρ R σ ζ η q₀ Cstar L : ℝ} {uJ₀ vJ₀ : ℤ}
    (hh3 : 3 ≤ h) (hbounds : FixedParamBounds h b ρ R σ ζ η q₀ Cstar)
    (hL1 : 1 ≤ L) (hT_ge : 3 * (h - 1) ≤ T) (hT_le : (T : ℝ) ≤ σ * L)
    (hσ_lt : σ < paramEps ρ / (100 * (h : ℝ)))
    (hej : (e_j : ℝ) ≤ ρ * (T : ℝ) / 10)
    (huJ₀_le_vJ₀ : uJ₀ ≤ vJ₀)
    (hJ₀_sub : Finset.Icc uJ₀ vJ₀ ⊆ windowK ρ L)
    (hJ₀_card : (#(Finset.Icc uJ₀ vJ₀) : ℝ) ≤ ζ * (T : ℝ) + 1) :
    let p : ℕ := h - 1
    let c₁ : ℝ := 1 / (10 * (p : ℝ))
    let c₀ : ℝ := (intervalMid uJ₀ vJ₀ - (e_j : ℝ)) / (p : ℝ)
    let u_0 : ℤ := ⌈c₀ - (T : ℝ) / (p : ℝ)⌉
    let v_0 : ℤ := ⌊c₀ + (T : ℝ) / (p : ℝ)⌋
    Finset.Icc u_0 v_0 ⊆ blockIntInterval h b ρ L (blockH h b) ∧
      c₁ * (T : ℝ) ≤ (#(Finset.Icc u_0 v_0) : ℝ) ∧
      (#(Finset.Icc (uJ₀ - (e_j : ℤ)) (vJ₀ - (e_j : ℤ))) : ℝ) ≤ 1 * (T : ℝ) ∧
      Finset.Icc (uJ₀ - (e_j : ℤ)) (vJ₀ - (e_j : ℤ)) +
          Finset.Icc ⌈-c₁ * (T : ℝ)⌉ ⌊c₁ * (T : ℝ)⌋ ⊆
        ∑ _i : Fin p, Finset.Icc u_0 v_0 := by
  intro p c₁ c₀ u_0 v_0
  have hh2 : 2 ≤ h := by omega
  have hp2 : 2 ≤ p := by omega
  have hp_real : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hh_real : (3 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh3
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  have hfb := fixedParamBounds_iff.mp hbounds
  have hρ_pos : 0 < ρ := hfb.2.1
  have hζ_half : ζ ≤ 1 / 2 := (le_min_iff.mp hfb.2.2.2.2.2.2.2.1).1
  have h3p_le_T : 3 * (p : ℝ) ≤ (T : ℝ) := by
    have hcast : ((3 * p : ℕ) : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT_ge
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hcast
  have hT_ge6 : (6 : ℝ) ≤ (T : ℝ) := by linarith
  have hσ_lt_ρ4 : σ < ρ / 4 := by
    have hmul := (lt_div_iff₀' (by linarith : (0 : ℝ) < 100 * (h : ℝ))).mp hσ_lt
    have h300 : 300 * σ ≤ (100 * (h : ℝ)) * σ :=
      mul_le_mul_of_nonneg_right (by linarith) hfb.2.2.2.2.1.le
    rw [paramEps_def] at hmul; linarith
  have hT_lt_ρ4L : (T : ℝ) ≤ (ρ / 4) * L :=
    hT_le.trans (mul_le_mul_of_nonneg_right hσ_lt_ρ4.le hL_pos.le)
  have hσ_le1 : σ ≤ 1 := by
    have hρ_ub2 := (lt_min_iff.mp hfb.2.2.1).2
    have hdenom : (900 : ℝ) ≤ 100 * (h : ℝ) ^ 2 * ((h - 1 : ℕ) : ℝ) := by nlinarith
    have hmul := (lt_div_iff₀' (by linarith)).mp hρ_ub2
    have hle := mul_le_mul_of_nonneg_right hdenom hρ_pos.le
    rw [blockOmega_def] at hmul; linarith
  have hej_nn : 0 ≤ (e_j : ℝ) := Nat.cast_nonneg e_j
  have hej_ub : (e_j : ℝ) ≤ (ρ / 10) * L := by
    have hTL_le : (T : ℝ) ≤ L := hT_le.trans (by nlinarith)
    linarith [mul_le_mul_of_nonneg_left hTL_le hρ_pos.le]
  have hu_in_K : uJ₀ ∈ windowK ρ L := hJ₀_sub (Finset.left_mem_Icc.mpr huJ₀_le_vJ₀)
  have hv_in_K : vJ₀ ∈ windowK ρ L := hJ₀_sub (Finset.right_mem_Icc.mpr huJ₀_le_vJ₀)
  obtain ⟨hu_lo, hu_hi⟩ := mem_windowK.mp hu_in_K
  obtain ⟨hv_lo, hv_hi⟩ := mem_windowK.mp hv_in_K
  let m₀ : ℝ := intervalMid uJ₀ vJ₀
  have hm₀_lo : (blockOmega - paramEps ρ / 4) * L ≤ m₀ := by
    dsimp [m₀]; rw [intervalMid_def]; linarith
  have hm₀_hi : m₀ ≤ (blockOmega + paramEps ρ / 4) * L := by
    dsimp [m₀]; rw [intervalMid_def]; linarith
  have hV_sub : Finset.Icc u_0 v_0 ⊆ blockIntInterval h b ρ L (blockH h b) := by
    rw [ ← intInterval_def, blockIntInterval_def]
    refine intInterval_subset_intInterval ?_ ?_
    · have hαH : blockAlpha h b * (blockH h b : ℝ) * L = blockOmega * L / (p : ℝ) := by
        rw [blockAlpha_mul_blockH hh2]; dsimp [p]; ring
      rw [hαH]
      have hdiff : c₀ - (T : ℝ) / (p : ℝ) - blockOmega * L / (p : ℝ) =
          ((m₀ - blockOmega * L) - (e_j : ℝ) - (T : ℝ)) / (p : ℝ) := by
        dsimp [c₀, m₀]; ring
      have hnum : -ρ * L * (p : ℝ) ≤ (m₀ - blockOmega * L) - (e_j : ℝ) - (T : ℝ) := by
        have h2ρL : 2 * (ρ * L) ≤ (p : ℝ) * (ρ * L) :=
          mul_le_mul_of_nonneg_right hp_real (by positivity)
        rw [paramEps_def] at hm₀_lo
        linarith
      have hdiv := (le_div_iff₀ hp_pos).mpr hnum
      linarith
    · have hαH : blockAlpha h b * (blockH h b : ℝ) * L = blockOmega * L / (p : ℝ) := by
        rw [blockAlpha_mul_blockH hh2]; dsimp [p]; ring
      rw [hαH]
      have hdiff : c₀ + (T : ℝ) / (p : ℝ) - blockOmega * L / (p : ℝ) =
          ((m₀ - blockOmega * L) - (e_j : ℝ) + (T : ℝ)) / (p : ℝ) := by
        dsimp [c₀, m₀]; ring
      have hnum : (m₀ - blockOmega * L) - (e_j : ℝ) + (T : ℝ) ≤ ρ * L * (p : ℝ) := by
        have h2ρL : 2 * (ρ * L) ≤ (p : ℝ) * (ρ * L) :=
          mul_le_mul_of_nonneg_right hp_real (by positivity)
        rw [paramEps_def] at hm₀_hi
        linarith
      have hdiv := (div_le_iff₀ hp_pos).mpr hnum
      linarith
  have hc₁_pos : 0 < c₁ := by dsimp [c₁]; positivity
  have hV_card : c₁ * (T : ℝ) ≤ (#(Finset.Icc u_0 v_0) : ℝ) := by
    have hlow := card_intInterval_lower (c₀ - (T : ℝ) / (p : ℝ)) (c₀ + (T : ℝ) / (p : ℝ))
    rw [intInterval_def] at hlow
    have hTp_ge3 : 3 ≤ (T : ℝ) / (p : ℝ) := (le_div_iff₀ hp_pos).mpr h3p_le_T
    have hc₁_le : c₁ * (T : ℝ) ≤ (T : ℝ) / (p : ℝ) := by
      dsimp [c₁]
      rw [one_div_mul_eq_div]
      exact div_le_div_of_nonneg_left (by positivity) hp_pos (by linarith)
    dsimp [u_0, v_0]
    linarith
  have hU_card_eq : #(Finset.Icc (uJ₀ - (e_j : ℤ)) (vJ₀ - (e_j : ℤ))) =
      #(Finset.Icc uJ₀ vJ₀) := by
    rw [Int.card_Icc, Int.card_Icc]
    congr 1; ring
  have hJ₀_le_T : (#(Finset.Icc uJ₀ vJ₀) : ℝ) ≤ (T : ℝ) := by
    linarith [mul_le_mul_of_nonneg_right hζ_half (Nat.cast_nonneg T)]
  have hU_card : (#(Finset.Icc (uJ₀ - (e_j : ℤ)) (vJ₀ - (e_j : ℤ))) : ℝ) ≤ 1 * (T : ℝ) := by
    rw [hU_card_eq, one_mul]; exact hJ₀_le_T
  refine ⟨hV_sub, hV_card, hU_card, ?_⟩
  have hu₀_le_v₀ : u_0 ≤ v_0 := Finset.nonempty_Icc.mp <|
    Finset.card_pos.mp (by exact_mod_cast (mul_pos hc₁_pos (by linarith)).trans_le hV_card)
  have hsum_V : (∑ _i : Fin p, Finset.Icc u_0 v_0) =
      Finset.Icc ((p : ℤ) * u_0) ((p : ℤ) * v_0) := by
    rw [Finset.sum_const, Finset.card_fin, PaperLib.Finset.nsmul_Icc_int hu₀_le_v₀ p]
  rw [hsum_V]
  have hlen_J₀ : (vJ₀ : ℝ) - (uJ₀ : ℝ) ≤ (T : ℝ) := by
    have hcardZ : ((#(Finset.Icc uJ₀ vJ₀) : ℕ) : ℝ) = (vJ₀ : ℝ) + 1 - (uJ₀ : ℝ) := by
      rw [Int.card_Icc]
      exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ vJ₀ + 1 - uJ₀)
    linarith
  have vpc₀ : (p : ℝ) * c₀ = m₀ - (e_j : ℝ) := mul_div_cancel₀ _ hp_pos.ne'
  have vpTp : (p : ℝ) * ((T : ℝ) / (p : ℝ)) = (T : ℝ) := mul_div_cancel₀ _ hp_pos.ne'
  have hpu₀_ub : (((p : ℤ) * u_0 : ℤ) : ℝ) ≤ (m₀ - (e_j : ℝ)) - (T : ℝ) + (p : ℝ) := by
    have hceil : (u_0 : ℝ) ≤ c₀ - (T : ℝ) / (p : ℝ) + 1 :=
      (Int.ceil_lt_add_one (c₀ - (T : ℝ) / (p : ℝ))).le
    have hmul := mul_le_mul_of_nonneg_left hceil hp_pos.le
    push_cast; linarith
  have hpv₀_lb : (m₀ - (e_j : ℝ)) + (T : ℝ) - (p : ℝ) ≤ (((p : ℤ) * v_0 : ℤ) : ℝ) := by
    have hfloor : c₀ + (T : ℝ) / (p : ℝ) - 1 ≤ (v_0 : ℝ) :=
      (Int.sub_one_lt_floor (c₀ + (T : ℝ) / (p : ℝ))).le
    have hmul := mul_le_mul_of_nonneg_left hfloor hp_pos.le
    push_cast; linarith
  have hc₁_ub : c₁ ≤ 1 / 20 := by
    dsimp [c₁]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hc₁T_ub : c₁ * (T : ℝ) ≤ (T : ℝ) / 20 := by
    have hm := mul_le_mul_of_nonneg_right hc₁_ub (by linarith : (0 : ℝ) ≤ (T : ℝ))
    linarith
  intro z hz
  obtain ⟨x, hxU, y, hyC, rfl⟩ := Finset.mem_add.mp hz
  obtain ⟨hx_lo, hx_hi⟩ := Finset.mem_Icc.mp hxU
  obtain ⟨hy_lo_Z, hy_hi_Z⟩ := Finset.mem_Icc.mp hyC
  have hy_lo : -c₁ * (T : ℝ) ≤ (y : ℝ) := Int.ceil_le.mp hy_lo_Z
  have hy_hi : (y : ℝ) ≤ c₁ * (T : ℝ) := Int.le_floor.mp hy_hi_Z
  have hx_lo_R : (uJ₀ : ℝ) - (e_j : ℝ) ≤ (x : ℝ) := by
    have h1 : ((uJ₀ - (e_j : ℤ) : ℤ) : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx_lo
    push_cast at h1; exact h1
  have hx_hi_R : (x : ℝ) ≤ (vJ₀ : ℝ) - (e_j : ℝ) := by
    have h1 : (x : ℝ) ≤ ((vJ₀ - (e_j : ℤ) : ℤ) : ℝ) := by exact_mod_cast hx_hi
    push_cast at h1; exact h1
  have hm₀_def : 2 * m₀ = (uJ₀ : ℝ) + (vJ₀ : ℝ) := by dsimp [m₀]; rw [intervalMid_def]; ring
  have hlo_real : (((p : ℤ) * u_0 : ℤ) : ℝ) ≤ ((x + y : ℤ) : ℝ) := by
    push_cast at hpu₀_ub ⊢; linarith
  have hhi_real : ((x + y : ℤ) : ℝ) ≤ (((p : ℤ) * v_0 : ℤ) : ℝ) := by
    push_cast at hpv₀_lb ⊢; linarith
  exact Finset.mem_Icc.mpr ⟨Int.cast_le.mp hlo_real, Int.cast_le.mp hhi_real⟩

/-! ### 3. Chinese Remainder Lift and Interior Target-Congruence Cover -/

private lemma higher_order_interior_cover {h b N k j T : ℕ} {ρ R σ ζ η q₀ Cstar L : ℝ}
    {e q : ℕ → ℕ} {r t uJ₀ vJ₀ : ℤ}
    (hh3 : 3 ≤ h) (hbounds : FixedParamBounds h b ρ R σ ζ η q₀ Cstar)
    (hk1 : 1 ≤ k) (hkN : k ≤ N) (hj : j ∈ Finset.Icc 1 k)
    (hq : PrimeGrowthSeq h q₀ Cstar N q)
    (hL1 : 1 ≤ L) (hT_ge : 3 * (h - 1) ≤ T) (hT_le : (T : ℝ) ≤ σ * L)
    (hσ_lt : σ < paramEps ρ / (100 * (h : ℝ)))
    (hQT : (primeProd q k : ℝ) ≤ η * (T : ℝ))
    (hej : (e j : ℝ) ≤ ρ * (T : ℝ) / 10)
    (hr : r ≡ (e j : ℤ) + (h : ℤ) * (shiftBase h : ℤ) [ZMOD (q j : ℤ)])
    (ht : t ≡ (e j : ℤ) + ((h - 1 : ℕ) : ℤ) * r [ZMOD (q j : ℤ)])
    (huJ₀_le_vJ₀ : uJ₀ ≤ vJ₀)
    (hJ₀_sub : Finset.Icc uJ₀ vJ₀ ⊆ windowK ρ L)
    (hJ₀_card : (#(Finset.Icc uJ₀ vJ₀) : ℝ) ≤ ζ * (T : ℝ) + 1) :
    let p : ℕ := h - 1
    let K_28 : ℝ := ((2 * p + 3 : ℕ) : ℝ) * (3 + 3 * (2 : ℝ) ^ (p + 1) * 1 / ζ) *
      ζ ^ (1 / (p : ℝ))
    let C_D : ℝ := (p : ℝ) * K_28 * Real.exp ((2 : ℝ) ^ (-10 : ℝ))
    ∃ D : Fin (h - 1) → Finset ℤ,
      (∀ i : Fin (h - 1), D i ⊆ blockIntInterval h b ρ L (blockH h b)) ∧
      (∀ i : Fin (h - 1), ∀ x ∈ D i, x ≡ r [ZMOD (q j : ℤ)]) ∧
      (∀ i : Fin (h - 1), ∀ x ∈ D i, AvoidsPrefixResidues N k e q L x) ∧
      ((∑ i : Fin (h - 1), #(D i) : ℕ) : ℝ) ≤ C_D * (T : ℝ) ^ (1 / ((h - 1 : ℕ) : ℝ)) ∧
      (∀ n ∈ Finset.Icc uJ₀ vJ₀, n ≡ t [ZMOD (q j : ℤ)] →
        n ∈ {(e j : ℤ)} + ∑ i : Fin (h - 1), D i) := by
  intro p K_28 C_D
  have hh2 : 2 ≤ h := by omega
  have hp2 : 2 ≤ p := by omega
  have hph : p ≤ h := Nat.sub_le h 1
  obtain ⟨hj1, hjk⟩ := Finset.mem_Icc.mp hj
  have hjN : j ≤ N := hjk.trans hkN
  have hqj_5 : 5 ≤ q j := hq.five_le hh2 hj1 hjN
  have hqj_shift : 10 * h ^ 2 * shiftBase h < q j := by
    have hq0_lt : q₀ < (q j : ℝ) :=
      (primeGrowthSeq_iff.mp hq).2.2.1 j (Finset.mem_Icc.mpr ⟨hj1, hjN⟩)
    have hlt_real : ((10 * h ^ 2 * shiftBase h : ℕ) : ℝ) < (q j : ℝ) := by
      push_cast; exact hbounds.ten_mul_sq_shiftBase_lt_q0.trans hq0_lt
    exact Nat.cast_lt.mp hlt_real
  have hr_ne_ej : (r : ZMod (q j)) ≠ ((e j : ℤ) : ZMod (q j)) := by
    intro heq
    have hmod_ej : r ≡ (e j : ℤ) [ZMOD (q j : ℤ)] :=
      (ZMod.intCast_eq_intCast_iff r (e j : ℤ) (q j)).mp heq
    have hdvd_int : (q j : ℤ) ∣ ((h * shiftBase h : ℕ) : ℤ) := by
      have hdiff : ((e j : ℤ) + (h : ℤ) * (shiftBase h : ℤ)) - (e j : ℤ) =
          ((h * shiftBase h : ℕ) : ℤ) := by push_cast; ring
      exact hdiff ▸ (hr.symm.trans hmod_ej).symm.dvd
    have hpos : 0 < h * shiftBase h := by rw [shiftBase_def]; positivity
    have hlt : h * shiftBase h < q j := by
      have h1 : 1 * (h * shiftBase h) ≤ 10 * h ^ 2 * shiftBase h := by nlinarith
      omega
    exact Nat.not_dvd_of_pos_of_lt hpos hlt (Int.ofNat_dvd.mp hdvd_int)
  let S : Fin p → Finset (ZMod (q j)) := fun _ ↦ {(r : ZMod (q j))}
  obtain ⟨R_set, hR_ne_sub, hR_mem_S, hR_avoid, hR_sum_iff, hR_card⟩ :=
    lem27 (e := e) hp2 hph hk1 hkN hj hq S (fun _ ↦ Finset.singleton_nonempty _)
      (fun _ hmem ↦ hr_ne_ej (Finset.mem_singleton.mp hmem).symm)
  let c₁ : ℝ := 1 / (10 * (p : ℝ))
  let c₀ : ℝ := (intervalMid uJ₀ vJ₀ - (e j : ℝ)) / (p : ℝ)
  let u_0 : ℤ := ⌈c₀ - (T : ℝ) / (p : ℝ)⌉
  let v_0 : ℤ := ⌊c₀ + (T : ℝ) / (p : ℝ)⌋
  obtain ⟨hV_sub_BH, hV_card_0, hU_card, hUV_sum⟩ :=
    higher_order_interval_placement_bounds hh3 hbounds hL1 hT_ge hT_le hσ_lt hej huJ₀_le_vJ₀
      hJ₀_sub hJ₀_card
  have hc₁_pos : 0 < c₁ := by dsimp [c₁]; positivity
  have hT_pos : (0 : ℝ) < (T : ℝ) := by
    have : 0 < 3 * (h - 1) := by omega
    exact_mod_cast lt_of_lt_of_le this hT_ge
  have hcg_le_c₁ : paramCg h ρ R ≤ c₁ := by
    rw [paramCg_def]; exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨hζ_pos, hζ_c₁, hη_pos, hη_c₁⟩ := hbounds.lem28_margins hph hcg_le_c₁
  obtain ⟨D, hD_sub, hD_cov, hD_card, hD_mod_av⟩ :=
    lem28_i (L := L) hp2 hph hk1 hkN hq (fun i ↦ (hR_ne_sub i).1) (fun i ↦ (hR_ne_sub i).2)
      hR_avoid hc₁_pos zero_lt_one hT_pos (u_v := fun _ ↦ u_0) (v_v := fun _ ↦ v_0)
      (fun _ ↦ hV_card_0) hU_card hUV_sum hζ_pos hζ_c₁ hη_pos hη_c₁ hQT
  refine ⟨D, fun i ↦ (hD_sub i).trans hV_sub_BH, ?_, fun i x hx ↦ (hD_mod_av i x hx).2, ?_, ?_⟩
  · intro i x hx
    have hmemS := hR_mem_S i (x % (primeProd q k : ℤ)) (hD_mod_av i x hx).1
    rw [Finset.mem_singleton, ZMod.intCast_eq_intCast_iff] at hmemS
    have hdvd : (q j : ℤ) ∣ (primeProd q k : ℤ) := Int.ofNat_dvd.mpr (dvd_primeProd q hj1 hjk)
    exact ((Int.mod_modEq x (primeProd q k : ℤ)).symm.of_dvd hdvd).trans hmemS
  · let Q : ℕ := primeProd q k
    have hQ_pos : (0 : ℝ) < (Q : ℝ) := by
      exact_mod_cast primeProd_pos fun ν hν ↦
        ((primeGrowthSeq_iff.mp hq).1 ν (Finset.Icc_subset_Icc_right hkN hν)).pos
    have hqj_ge1 : (1 : ℝ) ≤ (q j : ℝ) := by exact_mod_cast (by omega : 1 ≤ q j)
    have hqj_pos : (0 : ℝ) < (q j : ℝ) := lt_of_lt_of_le zero_lt_one hqj_ge1
    have hrpow_cancel : ((T : ℝ) / (Q : ℝ)) ^ (1 / (p : ℝ)) *
        ((Q : ℝ) / (q j : ℝ)) ^ (1 / (p : ℝ)) ≤ (T : ℝ) ^ (1 / (p : ℝ)) := by
      rw [← Real.mul_rpow (by positivity) (by positivity), div_mul_div_cancel₀ hQ_pos.ne']
      exact Real.rpow_le_rpow (by positivity) (div_le_self hT_pos.le hqj_ge1) (by positivity)
    have hDi_le : ∀ i : Fin p,
        (#(D i) : ℝ) ≤ K_28 * Real.exp ((2 : ℝ) ^ (-10 : ℝ)) * (T : ℝ) ^ (1 / (p : ℝ)) := fun i ↦ by
      have hRi_le : (#(R_set i) : ℝ) ≤
          Real.exp ((2 : ℝ) ^ (-10 : ℝ)) * ((Q : ℝ) / (q j : ℝ)) ^ (1 / (p : ℝ)) := by
        have hc := hR_card i
        have hS1 : (#(S i) : ℝ) = 1 := by simp [S]
        rwa [hS1, mul_one] at hc
      calc
        (#(D i) : ℝ) ≤ K_28 * ((T : ℝ) / (Q : ℝ)) ^ (1 / (p : ℝ)) *
            (Real.exp ((2 : ℝ) ^ (-10 : ℝ)) * ((Q : ℝ) / (q j : ℝ)) ^ (1 / (p : ℝ))) :=
          (hD_card i).trans (mul_le_mul_of_nonneg_left hRi_le (by positivity))
        _ = K_28 * Real.exp ((2 : ℝ) ^ (-10 : ℝ)) *
            (((T : ℝ) / (Q : ℝ)) ^ (1 / (p : ℝ)) * ((Q : ℝ) / (q j : ℝ)) ^ (1 / (p : ℝ))) := by
          ring
        _ ≤ K_28 * Real.exp ((2 : ℝ) ^ (-10 : ℝ)) * (T : ℝ) ^ (1 / (p : ℝ)) :=
          mul_le_mul_of_nonneg_left hrpow_cancel (by positivity)
    rw [Nat.cast_sum]
    calc
      ∑ i : Fin p, (#(D i) : ℝ)
          ≤ ∑ _i : Fin p, K_28 * Real.exp ((2 : ℝ) ^ (-10 : ℝ)) * (T : ℝ) ^ (1 / (p : ℝ)) :=
        Finset.sum_le_sum fun i _ ↦ hDi_le i
      _ = C_D * (T : ℝ) ^ (1 / (p : ℝ)) := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; dsimp [C_D]; ring
  · intro n hn hn_mod
    obtain ⟨hn_lo, hn_hi⟩ := Finset.mem_Icc.mp hn
    have hu_mem : n - (e j : ℤ) ∈ Finset.Icc (uJ₀ - (e j : ℤ)) (vJ₀ - (e j : ℤ)) :=
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hu_mod : n - (e j : ℤ) ≡ (p : ℤ) * r [ZMOD (q j : ℤ)] := by
      have hsub := (hn_mod.trans ht).sub_right (e j : ℤ)
      simpa only [add_sub_cancel_left] using hsub
    have hu_in_S : ((n - (e j : ℤ) : ℤ) : ZMod (q j)) ∈ ∑ i : Fin p, S i := by
      dsimp only [S]
      rw [sum_const_singleton_zmod, Finset.mem_singleton]
      have hzmod := (ZMod.intCast_eq_intCast_iff (n - (e j : ℤ)) ((p : ℤ) * r) (q j)).mpr hu_mod
      simpa only [Int.cast_mul, Int.cast_natCast] using hzmod
    have hu_in_D : n - (e j : ℤ) ∈ ∑ i : Fin p, D i :=
      hD_cov (n - (e j : ℤ)) hu_mem ((hR_sum_iff (n - (e j : ℤ))).mpr hu_in_S)
    have hn_eq : (e j : ℤ) + (n - (e j : ℤ)) = n := by ring
    exact hn_eq ▸ Finset.add_mem_add (Finset.mem_singleton_self (e j : ℤ)) hu_in_D

/-! ### 4. Complement Block Classification, Essential Representations, and Main Theorem -/

private lemma complement_block_structure {h b e_j q_j : ℕ} {ρ R σ ζ η q₀ Cstar L : ℝ}
    {r : ℤ} {A₀ : Finset ℕ} {E_L D_o V : Finset ℤ} {H_o U D : Fin (h - 1) → Finset ℤ}
    (hh2 : 2 ≤ h) (hbounds : FixedParamBounds h b ρ R σ ζ η q₀ Cstar)
    (hL_pos : 0 < L) (hA₀ : ∀ a ∈ A₀, (a : ℝ) ≤ L / R)
    (hr : r ≡ (e_j : ℤ) + (h : ℤ) * (shiftBase h : ℤ) [ZMOD (q_j : ℤ)])
    (hDo_sub : D_o ⊆ intInterval (paramDelta R * L) (ρ * L))
    (hHo_sub : ∀ i : Fin (h - 1), H_o i ⊆ blockIntInterval h b ρ L (blockH h b))
    (hHo_mod : ∀ i : Fin (h - 1), ∀ x ∈ H_o i, x ≡ r [ZMOD (q_j : ℤ)])
    (hV_sub : V ⊆ blockIntInterval h b ρ L (blockC h b))
    (hV_mod : ∀ x ∈ V, x ≡ (e_j : ℤ) + ((h - 1 : ℕ) : ℤ) * (shiftBase h : ℤ) [ZMOD (q_j : ℤ)])
    (hU_sub : ∀ i : Fin (h - 1), U i ⊆ blockIntInterval h b ρ L (blockO h b i.val))
    (hU_mod : ∀ i : Fin (h - 1), ∀ x ∈ U i,
      x ≡ (e_j : ℤ) + ((h - 1 : ℕ) : ℤ) * (shiftBase h : ℤ) [ZMOD (q_j : ℤ)])
    (hD_sub : ∀ i : Fin (h - 1), D i ⊆ blockIntInterval h b ρ L (blockH h b))
    (hD_mod : ∀ i : Fin (h - 1), ∀ x ∈ D i, x ≡ r [ZMOD (q_j : ℤ)]) :
    let A_p : Finset ℤ := toIntFinset A₀ ∪ E_L ∪ D_o ∪ Finset.univ.biUnion H_o ∪
      V ∪ Finset.univ.biUnion U ∪ Finset.univ.biUnion D
    let C_set : Finset ℤ := A_p \ E_L
    C_set ⊆ intInterval 0 (paramTau ρ * L) ∪
        (blockSet h b).biUnion (blockIntInterval h b ρ L) ∧
      (∀ x ∈ C_set ∩ (blockSet h b).biUnion (blockIntInterval h b ρ L),
        (((x - (e_j : ℤ)) : ℤ) : ZMod q_j) ∈ resRq h q_j) ∧
      (∀ x ∈ C_set ∩ blockIntInterval h b ρ L (blockH h b), x ≡ r [ZMOD (q_j : ℤ)]) ∧
      C_set ∩ blockIntInterval h b ρ L (blockC h b) ⊆ V ∧
      (∀ i : Fin (h - 1), C_set ∩ blockIntInterval h b ρ L (blockO h b i.val) ⊆ U i) := by
  intro A_p C_set
  have hfb := fixedParamBounds_iff.mp hbounds
  have hder := hbounds.derived_bounds hh2
  have h1R_lt_τ : 1 / R < paramTau ρ := hder.1
  obtain ⟨⟨_, hO_bounds, hO_inj⟩, _⟩ := lem31 hh2 hfb.1
  obtain ⟨hdisj_0, hdisj_blk, _⟩ := lem32_int hh2 hfb.1 hfb.2.1 hfb.2.2.1 hL_pos
  have hH_mem : blockH h b ∈ blockSet h b := mem_blockSet.mpr (Or.inl rfl)
  have hC_mem : blockC h b ∈ blockSet h b := mem_blockSet.mpr (Or.inr (Or.inl rfl))
  have hO_mem : ∀ i : Fin (h - 1), blockO h b i.val ∈ blockSet h b := fun i ↦
    mem_blockSet.mpr (Or.inr (Or.inr ⟨i.val, i.is_lt, rfl⟩))
  have hA₀_tau : toIntFinset A₀ ⊆ intInterval 0 (paramTau ρ * L) := fun x hx ↦ by
    obtain ⟨a, ha, rfl⟩ := mem_toIntFinset.mp hx
    have ha_hi : ((a : ℤ) : ℝ) ≤ paramTau ρ * L := by
      rw [Int.cast_natCast]
      exact (hA₀ a ha).trans ((by ring : L / R = (1 / R) * L).trans_le
        (mul_le_mul_of_nonneg_right h1R_lt_τ.le hL_pos.le))
    exact mem_intInterval.mpr ⟨by positivity, ha_hi⟩
  have hDo_tau : D_o ⊆ intInterval 0 (paramTau ρ * L) :=
    hDo_sub.trans (hbounds.blockIntInterval_subset_delta_one hh2 hL_pos.le hH_mem).2.2
  have hC_cases : ∀ {x : ℤ}, x ∈ C_set →
      x ∈ intInterval 0 (paramTau ρ * L) ∨
        (∃ i : Fin (h - 1), x ∈ H_o i) ∨ x ∈ V ∨
        (∃ i : Fin (h - 1), x ∈ U i) ∨ (∃ i : Fin (h - 1), x ∈ D i) := by
    intro x hx
    obtain ⟨hxA, hx_not_E⟩ := Finset.mem_sdiff.mp hx
    simp only [A_p, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and] at hxA
    rcases hxA with ((((((hx0 | hxE) | hxDo) | ⟨i, hxHo⟩) | hxV) | ⟨i, hxU⟩) | ⟨i, hxD⟩)
    · exact Or.inl (hA₀_tau hx0)
    · exact False.elim (hx_not_E hxE)
    · exact Or.inl (hDo_tau hxDo)
    · exact Or.inr (Or.inl ⟨i, hxHo⟩)
    · exact Or.inr (Or.inr (Or.inl hxV))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hxU⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨i, hxD⟩)))
  have hC_sub : C_set ⊆ intInterval 0 (paramTau ρ * L) ∪
      (blockSet h b).biUnion (blockIntInterval h b ρ L) := fun x hx ↦ by
    rcases hC_cases hx with hx0 | ⟨i, hxHo⟩ | hxV | ⟨i, hxU⟩ | ⟨i, hxD⟩
    · exact Finset.mem_union_left _ hx0
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨blockH h b, hH_mem, hHo_sub i hxHo⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨blockC h b, hC_mem, hV_sub hxV⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨blockO h b i.val, hO_mem i, hU_sub i hxU⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨blockH h b, hH_mem, hD_sub i hxD⟩)
  have hH_ne_C : blockH h b ≠ blockC h b := by
    have := hO_bounds 0 (by omega); omega
  have hblk_absurd : ∀ {d₁ d₂ : ℕ} {x : ℤ}, d₁ ∈ blockSet h b → d₂ ∈ blockSet h b → d₁ ≠ d₂ →
      x ∈ blockIntInterval h b ρ L d₁ → x ∈ blockIntInterval h b ρ L d₂ → False :=
    fun hd₁ hd₂ hne hx₁ hx₂ ↦ Finset.disjoint_left.mp (hdisj_blk _ hd₁ _ hd₂ hne) hx₁ hx₂
  have h0_absurd : ∀ {d : ℕ} {x : ℤ}, d ∈ blockSet h b → x ∈ intInterval 0 (paramTau ρ * L) →
      x ∈ blockIntInterval h b ρ L d → False :=
    fun hd hx0 hxd ↦ Finset.disjoint_left.mp (hdisj_0 _ hd) hx0 hxd
  refine ⟨hC_sub, fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_, fun i x hx ↦ ?_⟩
  · obtain ⟨hxC, hx_blk⟩ := Finset.mem_inter.mp hx
    obtain ⟨d, hd_mem, hxd⟩ := Finset.mem_biUnion.mp hx_blk
    have hr_pair := lem33_pair_subset_resRq h q_j
    have hH_res : ∀ y : ℤ, y ≡ r [ZMOD (q_j : ℤ)] →
        (((y - (e_j : ℤ)) : ℤ) : ZMod q_j) ∈ resRq h q_j := fun y hy ↦ by
      have hsub : y - (e_j : ℤ) ≡ ((h * shiftBase h : ℕ) : ℤ) [ZMOD (q_j : ℤ)] := by
        simpa only [add_sub_cancel_left, Nat.cast_mul] using (hy.trans hr).sub_right (e_j : ℤ)
      rw [(ZMod.intCast_eq_intCast_iff _ _ q_j).mpr hsub, Int.cast_natCast]
      exact hr_pair (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hCO_res : ∀ y : ℤ,
        y ≡ (e_j : ℤ) + ((h - 1 : ℕ) : ℤ) * (shiftBase h : ℤ) [ZMOD (q_j : ℤ)] →
        (((y - (e_j : ℤ)) : ℤ) : ZMod q_j) ∈ resRq h q_j := fun y hy ↦ by
      have hsub : y - (e_j : ℤ) ≡ (((h - 1) * shiftBase h : ℕ) : ℤ) [ZMOD (q_j : ℤ)] := by
        simpa only [add_sub_cancel_left, Nat.cast_mul] using hy.sub_right (e_j : ℤ)
      rw [(ZMod.intCast_eq_intCast_iff _ _ q_j).mpr hsub, Int.cast_natCast]
      exact hr_pair (Finset.mem_insert_self _ _)
    rcases hC_cases hxC with hx0 | ⟨i, hxHo⟩ | hxV | ⟨i, hxU⟩ | ⟨i, hxD⟩
    · exact (h0_absurd hd_mem hx0 hxd).elim
    · exact hH_res x (hHo_mod i x hxHo)
    · exact hCO_res x (hV_mod x hxV)
    · exact hCO_res x (hU_mod i x hxU)
    · exact hH_res x (hD_mod i x hxD)
  · obtain ⟨hxC, hxH⟩ := Finset.mem_inter.mp hx
    rcases hC_cases hxC with hx0 | ⟨i, hxHo⟩ | hxV | ⟨i, hxU⟩ | ⟨i, hxD⟩
    · exact (h0_absurd hH_mem hx0 hxH).elim
    · exact hHo_mod i x hxHo
    · exact (hblk_absurd hC_mem hH_mem hH_ne_C.symm (hV_sub hxV) hxH).elim
    · exact (hblk_absurd (hO_mem i) hH_mem (hO_bounds i.val i.is_lt).2.ne (hU_sub i hxU) hxH).elim
    · exact hD_mod i x hxD
  · obtain ⟨hxC, hxBC⟩ := Finset.mem_inter.mp hx
    rcases hC_cases hxC with hx0 | ⟨i, hxHo⟩ | hxV | ⟨i, hxU⟩ | ⟨i, hxD⟩
    · exact (h0_absurd hC_mem hx0 hxBC).elim
    · exact (hblk_absurd hH_mem hC_mem hH_ne_C (hHo_sub i hxHo) hxBC).elim
    · exact hxV
    · exact (hblk_absurd (hO_mem i) hC_mem (hO_bounds i.val i.is_lt).1.ne'
        (hU_sub i hxU) hxBC).elim
    · exact (hblk_absurd hH_mem hC_mem hH_ne_C (hD_sub i hxD) hxBC).elim
  · obtain ⟨hxC, hxBO⟩ := Finset.mem_inter.mp hx
    rcases hC_cases hxC with hx0 | ⟨l, hxHo⟩ | hxV | ⟨l, hxU⟩ | ⟨l, hxD⟩
    · exact (h0_absurd (hO_mem i) hx0 hxBO).elim
    · exact (hblk_absurd hH_mem (hO_mem i) (hO_bounds i.val i.is_lt).2.ne'
        (hHo_sub l hxHo) hxBO).elim
    · exact (hblk_absurd hC_mem (hO_mem i) (hO_bounds i.val i.is_lt).1.ne (hV_sub hxV) hxBO).elim
    · by_cases hli : l = i
      · exact hli ▸ hxU
      · exact (hblk_absurd (hO_mem l) (hO_mem i)
          (hO_inj l.val l.is_lt i.val i.is_lt fun hv ↦ hli (Fin.ext hv)) (hU_sub l hxU) hxBO).elim
    · exact (hblk_absurd hH_mem (hO_mem i) (hO_bounds i.val i.is_lt).2.ne'
        (hD_sub l hxD) hxBO).elim

private lemma unique_prefix_residue_in_Ap {h N k j : ℕ} {L : ℝ} {e q : ℕ → ℕ}
    {A₀ : Finset ℕ} {E_L D_o V : Finset ℤ} {H_o U D : Fin (h - 1) → Finset ℤ}
    (hkN : k ≤ N) (hj : j ∈ Finset.Icc 1 k)
    (hA₀_iso : PairwiseResidueIsolated N e q A₀)
    (hEL_av : ∀ x ∈ E_L, AvoidsPrefixResidues N k e q L x)
    (hDo_av : ∀ x ∈ D_o, AvoidsPrefixResidues N k e q L x)
    (hHo_av : ∀ i : Fin (h - 1), ∀ x ∈ H_o i, AvoidsPrefixResidues N k e q L x)
    (hV_av : ∀ x ∈ V, AvoidsPrefixResidues N k e q L x)
    (hU_av : ∀ i : Fin (h - 1), ∀ x ∈ U i, AvoidsPrefixResidues N k e q L x)
    (hD_av : ∀ i : Fin (h - 1), ∀ x ∈ D i, AvoidsPrefixResidues N k e q L x) :
    let A_p : Finset ℤ := toIntFinset A₀ ∪ E_L ∪ D_o ∪ Finset.univ.biUnion H_o ∪
      V ∪ Finset.univ.biUnion U ∪ Finset.univ.biUnion D
    (e j : ℤ) ∈ A_p ∧ ∀ x ∈ A_p, x ≡ (e j : ℤ) [ZMOD (q j : ℤ)] → x = (e j : ℤ) := by
  intro A_p
  have hiso := pairwiseResidueIsolated_iff.mp hA₀_iso
  have hjN : j ∈ Finset.Icc 1 N := Finset.Icc_subset_Icc_right hkN hj
  have hej_A₀ : e j ∈ A₀ := hiso.1 ▸ Finset.mem_image_of_mem e hjN
  have hej_Ap : (e j : ℤ) ∈ A_p := by
    have hmem0 : (e j : ℤ) ∈ toIntFinset A₀ := mem_toIntFinset.mpr ⟨e j, hej_A₀, rfl⟩
    simp only [A_p, Finset.mem_union]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hmem0)))))
  refine ⟨hej_Ap, fun x hx hmod ↦ ?_⟩
  simp only [A_p, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and] at hx
  rcases hx with ((((((hx0 | hxE) | hxDo) | ⟨i, hxHo⟩) | hxV) | ⟨i, hxU⟩) | ⟨i, hxD⟩)
  · obtain ⟨b₀, hb₀, rfl⟩ := mem_toIntFinset.mp hx0
    exact congrArg Nat.cast (hiso.2.2 j hjN b₀ hb₀ hmod)
  · exact False.elim ((avoidsPrefixResidues_iff.mp (hEL_av x hxE)).1 j hj hmod)
  · exact False.elim ((avoidsPrefixResidues_iff.mp (hDo_av x hxDo)).1 j hj hmod)
  · exact False.elim ((avoidsPrefixResidues_iff.mp (hHo_av i x hxHo)).1 j hj hmod)
  · exact False.elim ((avoidsPrefixResidues_iff.mp (hV_av x hxV)).1 j hj hmod)
  · exact False.elim ((avoidsPrefixResidues_iff.mp (hU_av i x hxU)).1 j hj hmod)
  · exact False.elim ((avoidsPrefixResidues_iff.mp (hD_av i x hxD)).1 j hj hmod)

/-- Uniform higher-order (`3 ≤ h`) interior-window summand construction and essential
`h`-fold representation estimate: given `3 ≤ h`, `1 / h < θ ≤ 1 / (h - 1)`, and fixed parameters
satisfying `FixedParamBounds`, there exist positive constants `L₀, C_D, c_P` depending only on
`h, θ` and the fixed parameters such that for every `L ≥ L₀`, every admissible prime/residue step
configuration, every exterior set `E_L`, every off-congruence pair `(D_o, H_o)`, and every isolated
window decomposition `(J₀, J₁, V, U)`, there exist finite integer sets
`D : Fin (h - 1) → Finset ℤ` inside `B_H(L)` and `P_a = J₁ ∩ (t + q_j ℤ)` satisfying the modular
congruence `x ≡ r (mod q_j)`, prefix-residue avoidance, total cardinality `O(T^{1 / (h - 1)})`,
interior covering `J₀ ∩ (t + q_j ℤ) ⊆ {e_j} + ∑ i, D i`, density lower bound
`#P_a ≥ c_P * (T / q_j)`, and essential representations `P_a ⊆ h • A_p \ h • (A_p.erase e_j)`. -/
theorem lem37_higher_order {h b : ℕ} {θ ρ R σ ζ η q₀ Cstar : ℝ}
    (hh3 : 3 ≤ h) (hθ_lo : 1 / (h : ℝ) < θ) (hθ_hi : θ ≤ 1 / ((h - 1 : ℕ) : ℝ))
    (hbounds : FixedParamBounds h b ρ R σ ζ η q₀ Cstar) :
    ∃ L₀ > (0 : ℝ), ∃ C_D > (0 : ℝ), ∃ c_P > (0 : ℝ), ∀ L : ℝ, L₀ ≤ L →
      let T : ℕ := ⌊σ * L ^ (((h - 1 : ℕ) : ℝ) * θ)⌋₊
      ∀ (N j : ℕ) (e q : ℕ → ℕ) (A₀ : Finset ℕ),
        1 ≤ N → (∀ a ∈ A₀, (a : ℝ) ≤ L / R) → (primeProd q 1 : ℝ) ≤ η * (T : ℝ) →
        PrimeGrowthSeq h q₀ Cstar N q → PairwiseResidueIsolated N e q A₀ →
        let k : ℕ := maxProdIndex N q (η * (T : ℝ))
        j ∈ Finset.Icc 1 k → (e j : ℝ) ≤ ρ * (T : ℝ) / 10 →
        ((q j ^ (h - 1) : ℕ) : ℝ) ≤ L ^ ((h : ℝ) * θ - 1) →
        ∀ (r t : ℤ), r ≡ (e j : ℤ) + (h : ℤ) * (shiftBase h : ℤ) [ZMOD (q j : ℤ)] →
        t ≡ (e j : ℤ) + ((h - 1 : ℕ) : ℤ) * r [ZMOD (q j : ℤ)] →
        ∀ (E_L D_o V : Finset ℤ) (H_o U : Fin (h - 1) → Finset ℤ) (uJ₀ vJ₀ uJ₁ vJ₁ : ℤ),
          E_L ⊆ intInterval (paramDelta R * L) L →
          (∀ x ∈ E_L, AvoidsPrefixResidues N k e q L x) →
          (∀ C_set : Finset ℤ,
            C_set ⊆ intInterval 0 (paramTau ρ * L) ∪
              (blockSet h b).biUnion (blockIntInterval h b ρ L) →
            (∀ x ∈ C_set ∩ (blockSet h b).biUnion (blockIntInterval h b ρ L),
              (((x - (e j : ℤ)) : ℤ) : ZMod (q j)) ∈ resRq h (q j)) →
            ∀ s ∈ Finset.Icc 1 h, ∀ n ∈ windowK ρ L,
              n ≡ t [ZMOD (q j : ℤ)] → n ∉ s • E_L + (h - s) • C_set) →
          D_o ⊆ intInterval (paramDelta R * L) (ρ * L) →
          (∀ i : Fin (h - 1), H_o i ⊆ blockIntInterval h b ρ L (blockH h b)) →
          (∀ x ∈ D_o, AvoidsPrefixResidues N k e q L x) →
          (∀ i : Fin (h - 1), ∀ x ∈ H_o i, AvoidsPrefixResidues N k e q L x) →
          (∀ i : Fin (h - 1), ∀ x ∈ H_o i, x ≡ r [ZMOD (q j : ℤ)]) →
          let J₀ : Finset ℤ := Finset.Icc uJ₀ vJ₀
          let J₁ : Finset ℤ := Finset.Icc uJ₁ vJ₁
          uJ₀ ≤ uJ₁ → uJ₁ ≤ vJ₁ → vJ₁ ≤ vJ₀ → J₀ ⊆ windowK ρ L →
          V ⊆ blockIntInterval h b ρ L (blockC h b) →
          (∀ i : Fin (h - 1), U i ⊆ blockIntInterval h b ρ L (blockO h b i.val)) →
          Disjoint J₁ (V + ∑ i : Fin (h - 1), U i) →
          (∀ x ∈ V, AvoidsPrefixResidues N k e q L x) →
          (∀ i : Fin (h - 1), ∀ x ∈ U i, AvoidsPrefixResidues N k e q L x) →
          (∀ x ∈ V,
            x ≡ (e j : ℤ) + ((h - 1 : ℕ) : ℤ) * (shiftBase h : ℤ) [ZMOD (q j : ℤ)]) →
          (∀ i : Fin (h - 1), ∀ x ∈ U i,
            x ≡ (e j : ℤ) + ((h - 1 : ℕ) : ℤ) * (shiftBase h : ℤ) [ZMOD (q j : ℤ)]) →
          (#J₀ : ℝ) ≤ ζ * (T : ℝ) + 1 →
          (ζ / (2 : ℝ) ^ h) * (T : ℝ) ≤ (#J₁ : ℝ) →
          ∃ (D : Fin (h - 1) → Finset ℤ) (P_a : Finset ℤ),
            (∀ i : Fin (h - 1), D i ⊆ blockIntInterval h b ρ L (blockH h b)) ∧
            (∀ i : Fin (h - 1), ∀ x ∈ D i, x ≡ r [ZMOD (q j : ℤ)]) ∧
            (∀ i : Fin (h - 1), ∀ x ∈ D i, AvoidsPrefixResidues N k e q L x) ∧
            ((∑ i : Fin (h - 1), #(D i) : ℕ) : ℝ) ≤
              C_D * (T : ℝ) ^ (1 / ((h - 1 : ℕ) : ℝ)) ∧
            (∀ n ∈ J₀, n ≡ t [ZMOD (q j : ℤ)] → n ∈ {(e j : ℤ)} + ∑ i : Fin (h - 1), D i) ∧
            let A_p : Finset ℤ := toIntFinset A₀ ∪ E_L ∪ D_o ∪ Finset.univ.biUnion H_o ∪
              V ∪ Finset.univ.biUnion U ∪ Finset.univ.biUnion D
            P_a = J₁.filter (fun n ↦ n ≡ t [ZMOD (q j : ℤ)]) ∧
            P_a ⊆ J₁ ∧ c_P * ((T : ℝ) / (q j : ℝ)) ≤ (#P_a : ℝ) ∧
            P_a ⊆ h • A_p \ h • (A_p.erase (e j : ℤ)) := by
  classical
  have hh2 : 2 ≤ h := by omega
  have hfb := fixedParamBounds_iff.mp hbounds
  have hρ_pos : 0 < ρ := hfb.2.1
  have hζ_pos : 0 < ζ := hfb.2.2.2.2.2.2.1
  have hη_bound : η ≤ ζ / ((2 : ℝ) ^ (h + 1) * (h : ℝ)) :=
    (le_min_iff.mp (le_min_iff.mp hfb.2.2.2.2.2.2.2.2.2.1).2).1
  let p : ℕ := h - 1
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  let K_28 : ℝ := ((2 * p + 3 : ℕ) : ℝ) * (3 + 3 * (2 : ℝ) ^ (p + 1) * 1 / ζ) *
    ζ ^ (1 / (p : ℝ))
  let C_D : ℝ := (p : ℝ) * K_28 * Real.exp ((2 : ℝ) ^ (-10 : ℝ))
  let c_P : ℝ := ζ / (2 : ℝ) ^ (h + 1)
  obtain ⟨L₀, hL₀_pos, hL₀_scale⟩ := higher_order_scale_bounds hh3 hθ_lo hθ_hi hbounds
  refine ⟨L₀, hL₀_pos, C_D, by positivity, c_P, by positivity, fun L hL ↦ ?_⟩
  obtain ⟨hL1, hT_ge, hT_le, hσ_lt⟩ := hL₀_scale L hL
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  intro T N j e q A₀ hN hA₀ hQ1 hq hA₀_iso k hj hej _ r t hr ht
    E_L D_o V H_o U uJ₀ vJ₀ uJ₁ vJ₁
    _ hEL_av hEL_sep hDo_sub hHo_sub hDo_av hHo_av hHo_mod
    J₀ J₁ huJ₀_uJ₁ huJ₁_vJ₁ hvJ₁_vJ₀ hJ₀_sub_K
    hV_sub hU_sub hdisj_J₁_VU hV_av hU_av hV_mod hU_mod hJ₀_card hJ₁_card
  obtain ⟨hk1, hkN, hQT, _, _⟩ := maxProdIndex_spec hN hQ1
  have huJ₀_vJ₀ : uJ₀ ≤ vJ₀ := (huJ₀_uJ₁.trans huJ₁_vJ₁).trans hvJ₁_vJ₀
  have hJ₁_sub_J₀ : J₁ ⊆ J₀ := Finset.Icc_subset_Icc huJ₀_uJ₁ hvJ₁_vJ₀
  obtain ⟨D, hD_sub, hD_mod, hD_av, hD_card, hD_cov⟩ :=
    higher_order_interior_cover hh3 hbounds hk1 hkN hj hq hL1 hT_ge hT_le hσ_lt hQT hej hr ht
      huJ₀_vJ₀ hJ₀_sub_K hJ₀_card
  let P_a : Finset ℤ := J₁.filter (fun n ↦ n ≡ t [ZMOD (q j : ℤ)])
  refine ⟨D, P_a, hD_sub, hD_mod, hD_av, hD_card, hD_cov, ?_⟩
  let A_p : Finset ℤ := toIntFinset A₀ ∪ E_L ∪ D_o ∪ Finset.univ.biUnion H_o ∪
    V ∪ Finset.univ.biUnion U ∪ Finset.univ.biUnion D
  refine ⟨rfl, Finset.filter_subset _ _, ?_, ?_⟩
  · obtain ⟨hj1, hjk⟩ := Finset.mem_Icc.mp hj
    have hqj_5 : 5 ≤ q j := hq.five_le hh2 hj1 (hjk.trans hkN)
    have hqj_1 : 1 ≤ q j := by omega
    have hqj_pos : (0 : ℝ) < (q j : ℝ) := by exact_mod_cast hqj_1
    have hQ_pos : 0 < primeProd q k := primeProd_pos fun ν hν ↦
      ((primeGrowthSeq_iff.mp hq).1 ν (Finset.Icc_subset_Icc_right hkN hν)).pos
    have hqj_le_Q : (q j : ℝ) ≤ (primeProd q k : ℝ) := by
      exact_mod_cast Nat.le_of_dvd hQ_pos (dvd_primeProd q hj1 hjk)
    have hqj_le_ηT : (q j : ℝ) ≤ η * (T : ℝ) := hqj_le_Q.trans hQT
    have hone_le_ηTq : 1 ≤ η * ((T : ℝ) / (q j : ℝ)) := by
      have hdiv := (div_le_div_iff_of_pos_right hqj_pos).mpr hqj_le_ηT
      rwa [div_self hqj_pos.ne', mul_div_assoc] at hdiv
    have hη_le_cP : η ≤ c_P := by
      have hh1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast (by omega : 1 ≤ h)
      refine hη_bound.trans ?_
      dsimp [c_P]
      exact div_le_div_of_nonneg_left hζ_pos.le (by positivity)
        (le_mul_of_one_le_right (by positivity) hh1)
    have hone_le_cPTq : 1 ≤ c_P * ((T : ℝ) / (q j : ℝ)) :=
      hone_le_ηTq.trans (mul_le_mul_of_nonneg_right hη_le_cP (by positivity))
    have hPa_ge := card_filter_modEq_Icc_real_ge uJ₁ vJ₁ t hqj_1
    have hJ₁_div : 2 * c_P * ((T : ℝ) / (q j : ℝ)) ≤ (#J₁ : ℝ) / (q j : ℝ) := by
      have hdiv := (div_le_div_iff_of_pos_right hqj_pos).mpr hJ₁_card
      have h2cP : ζ / (2 : ℝ) ^ h = 2 * c_P := by
        dsimp [c_P]; rw [pow_succ]; field_simp
      rwa [h2cP, mul_div_assoc] at hdiv
    change c_P * ((T : ℝ) / (q j : ℝ)) ≤ (#P_a : ℝ)
    dsimp only [P_a, J₁] at hPa_ge hJ₁_div ⊢
    linarith
  · obtain ⟨hej_Ap, hAp_unique⟩ :=
      unique_prefix_residue_in_Ap hkN hj hA₀_iso hEL_av hDo_av hHo_av hV_av hU_av hD_av
    obtain ⟨hC_sub, hC_resRq, hC_modH, hC_subV, hC_subU⟩ :=
      complement_block_structure hh2 hbounds hL_pos hA₀ hr hDo_sub hHo_sub hHo_mod hV_sub hV_mod
        hU_sub hU_mod hD_sub hD_mod
    intro n hn_Pa
    obtain ⟨hn_J₁, hn_mod⟩ := Finset.mem_filter.mp hn_Pa
    have hn_J₀ : n ∈ J₀ := hJ₁_sub_J₀ hn_J₁
    have hn_K : n ∈ windowK ρ L := hJ₀_sub_K hn_J₀
    have hn_J : n ∈ windowJ ρ L := windowK_subset_windowJ hρ_pos.le hL_pos.le hn_K
    have hn_in_sum : n ∈ h • A_p := by
      have hn_D : n ∈ {(e j : ℤ)} + ∑ i : Fin (h - 1), D i := hD_cov n hn_J₀ hn_mod
      have hD_sub_Ap : ∀ i : Fin (h - 1), D i ⊆ A_p := fun i x hx ↦ by
        have hbi : x ∈ Finset.univ.biUnion D := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩
        simp only [A_p, Finset.mem_union]
        exact Or.inr hbi
      have hsub_add : {(e j : ℤ)} + ∑ i : Fin (h - 1), D i ⊆ (h - 1) • A_p + A_p := by
        rw [add_comm ((h - 1) • A_p) A_p]
        exact Finset.add_subset_add (Finset.singleton_subset_iff.mpr hej_Ap)
          (sum_subset_nsmul_finset hD_sub_Ap)
      have hnsmul_eq : (h - 1) • A_p + A_p = h • A_p := by
        rw [← succ_nsmul, Nat.sub_add_cancel (by omega : 1 ≤ h)]
      exact hnsmul_eq ▸ hsub_add hn_D
    refine Finset.mem_sdiff.mpr ⟨hn_in_sum, fun hn_erase ↦ ?_⟩
    let B : Finset ℤ := A_p.erase (e j : ℤ)
    let C_set : Finset ℤ := A_p \ E_L
    have hBE_sub_C : B \ E_L ⊆ C_set := Finset.sdiff_subset_sdiff (Finset.erase_subset _ _) le_rfl
    rcases mem_nsmul_split_or_sdiff h hn_erase with ⟨s, hs, hns⟩ | hn_no_E
    · have hns_C : n ∈ s • E_L + (h - s) • C_set :=
        Finset.add_subset_add (Finset.Subset.refl _)
          (nsmul_subset_nsmul_finset hBE_sub_C (h - s)) hns
      exact hEL_sep C_set hC_sub hC_resRq s hs n hn_K hn_mod hns_C
    · obtain ⟨y, hy_BE, rfl⟩ := mem_nsmul_iff_tuple.mp hn_no_E
      have hy_C : ∀ ν : Fin h, y ν ∈ C_set := fun ν ↦ hBE_sub_C (hy_BE ν)
      have hd_ex : ∀ ν : Fin h, ∃ d ∈ insert 0 (blockSet h b),
          y ν ∈ if d = 0 then intInterval 0 (paramTau ρ * L)
            else blockIntInterval h b ρ L d := fun ν ↦ by
        rcases Finset.mem_union.mp (hC_sub (hy_C ν)) with hy0 | hyd
        · exact ⟨0, Finset.mem_insert_self 0 _, by simp [hy0]⟩
        · obtain ⟨d, hd_mem, hyd_int⟩ := Finset.mem_biUnion.mp hyd
          have hd_ne0 : d ≠ 0 := (le_blockH_of_mem_blockSet hh2 hfb.1 hd_mem).1.ne'
          exact ⟨d, Finset.mem_insert_of_mem hd_mem, by simp [hd_ne0, hyd_int]⟩
      choose d hd_mem hd_int using hd_ex
      have hd_sum : ∑ ν : Fin h, d ν = blockZ h b :=
        ((lem32_int hh2 hfb.1 hρ_pos hfb.2.2.1 hL_pos).2.2 d y hd_mem hd_int hn_J).1
      rcases lem31_sum_cases hh2 hfb.1 hd_mem hd_sum y with
        ⟨ν₀, _, hd_H, hsum_split⟩ | ⟨νC, νO, hd_C, hd_O, _, _, _, hsum_split⟩
      · have hyH_mod : ∀ ν ∈ Finset.univ.erase ν₀, y ν ≡ r [ZMOD (q j : ℤ)] := fun ν hν ↦ by
          have hdν : d ν = blockH h b := hd_H ν (Finset.mem_erase.mp hν).1
          have hH_ne0 : blockH h b ≠ 0 :=
            (le_blockH_of_mem_blockSet hh2 hfb.1 (mem_blockSet.mpr (Or.inl rfl))).1.ne'
          have hyν_H : y ν ∈ blockIntInterval h b ρ L (blockH h b) := by
            have h1 := hd_int ν; rwa [hdν, ite_eq_right_iff.mpr fun h0 ↦ (hH_ne0 h0).elim] at h1
          exact hC_modH (y ν) (Finset.mem_inter.mpr ⟨hy_C ν, hyν_H⟩)
        have htail_mod : ∑ ν ∈ Finset.univ.erase ν₀, y ν ≡
            ((h - 1 : ℕ) : ℤ) * r [ZMOD (q j : ℤ)] := by
          have h1 := modEq_sum_finset (Finset.univ.erase ν₀) hyH_mod
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ ν₀), Finset.card_fin,
            nsmul_eq_mul] at h1
          exact h1
        have hy0_mod : y ν₀ ≡ (e j : ℤ) [ZMOD (q j : ℤ)] := by
          have htot : y ν₀ + ∑ ν ∈ Finset.univ.erase ν₀, y ν ≡
              (e j : ℤ) + ((h - 1 : ℕ) : ℤ) * r [ZMOD (q j : ℤ)] :=
            (hsum_split ▸ hn_mod).trans ht
          simpa only [add_sub_cancel_right] using htot.sub htail_mod
        obtain ⟨hy0_B, _⟩ := Finset.mem_sdiff.mp (hy_BE ν₀)
        obtain ⟨hy0_ne, hy0_Ap⟩ := Finset.mem_erase.mp hy0_B
        exact hy0_ne (hAp_unique (y ν₀) hy0_Ap hy0_mod)
      · have hC_ne0 : blockC h b ≠ 0 := (lem31 hh2 hfb.1).1.1.ne'
        have hyC_BC : y νC ∈ blockIntInterval h b ρ L (blockC h b) := by
          have h1 := hd_int νC; rwa [hd_C, ite_eq_right_iff.mpr fun h0 ↦ (hC_ne0 h0).elim] at h1
        have hyC_V : y νC ∈ V := hC_subV (Finset.mem_inter.mpr ⟨hy_C νC, hyC_BC⟩)
        have hyO_U : ∀ i : Fin (h - 1), y (νO i) ∈ U i := fun i ↦ by
          have hO_ne0 : blockO h b i.val ≠ 0 :=
            (le_blockH_of_mem_blockSet hh2 hfb.1
              (mem_blockSet.mpr (Or.inr (Or.inr ⟨i.val, i.is_lt, rfl⟩)))).1.ne'
          have hyO_BO : y (νO i) ∈ blockIntInterval h b ρ L (blockO h b i.val) := by
            have h1 := hd_int (νO i)
            rwa [hd_O i, ite_eq_right_iff.mpr fun h0 ↦ (hO_ne0 h0).elim] at h1
          exact hC_subU i (Finset.mem_inter.mpr ⟨hy_C (νO i), hyO_BO⟩)
        have hn_VU : ∑ ν : Fin h, y ν ∈ V + ∑ i : Fin (h - 1), U i :=
          hsum_split ▸ Finset.add_mem_add hyC_V (sum_mem_fin_sum hyO_U)
        exact Finset.disjoint_left.mp hdisj_J₁_VU hn_J₁ hn_VU

end Papers.arxiv_2609_38865

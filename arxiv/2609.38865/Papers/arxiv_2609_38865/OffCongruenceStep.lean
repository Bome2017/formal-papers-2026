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
public import Papers.arxiv_2609_38865.BlockParameters
public import Papers.arxiv_2609_38865.Defs

import PaperLib.Combinatorics.Additive.IntegerSumset.Affine
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2609_38865.ResidueAvoidance

/-!
# Off-Congruence Window Cover and Upper-Tail Sifted Padding

This module formalizes the two order-independent sub-constructions of the inductive basis step for
Shi-Qiang Chen's construction of strongly minimal asymptotic bases of order `h` in
`arXiv:2609.38865` under standard Lean axioms:

1. **Off-congruence window covering (`lem37_off_congruence`)**: constructs bounded-cardinality
   prefix-residue-avoiding finite integer sets `D_o ⊆ [δ L, ρ L] ∩ ℤ` and
   `H_o i ⊆ B_H(L) ∩ ℤ` (`0 ≤ i < h - 1`) with `H_o i ≡ r (mod q_j)` whose sumset
   `D_o + ∑ i, H_o i` covers all integers `n ∈ J` outside the target congruence class
   `t + q_j ℤ`, while keeping `#D_o + ∑ i, #(H_o i) ≤ C_o * L ^ θ` uniformly in the admissible
   step data.
2. **Upper-tail sifted padding (`lem37_tail_padding`)**: filters the upper interval
   `[(1 - ρ) L, L] ∩ ℤ` to elements satisfying `AvoidsPrefixResidues`, proves a linear lower bound
   `#(calF) ≥ (ρ / 2) * L` via reciprocal-prime and index-growth estimates, selects a disjoint
   padding subset `F₀` enforcing `c * L ^ θ ≤ #((A_star2 ∪ F₀) \ A₀) ≤ C₁ * L ^ θ`, and proves
   that adjoining `F₀` introduces no sums inside `[0, W L]` using elements of `F₀`, thereby
   preserving essential `h`-fold representations in `P_a`.

## Main declarations

* `Papers.arxiv_2609_38865.lem37_off_congruence`: uniform off-congruence sumset covering of
  `windowJ ρ L \ (t + q_j ℤ)` by `D_o + ∑ i : Fin (h - 1), H_o i` with prefix-residue avoidance,
  `r (mod q_j)` congruence on each `H_o i`, and `O(L ^ θ)` total cardinality.
* `Papers.arxiv_2609_38865.lem37_tail_padding`: uniform upper-tail sifted padding in
  `[(1 - ρ) L, L] ∩ ℤ` achieving two-sided `Θ(L ^ θ)` cardinality bounds on `(A_star2 ∪ F₀) \ A₀`
  while preserving prefix-residue avoidance and essential representations in `P_a ⊆ [0, W L]`.

## Source correspondence

Corresponds to `Chen20260930.tex`, Section 3 (proof of
):

* Lines 3822–3955 (–): `lem37_off_congruence`.
* Lines 4339–4493 (including ): `lem37_tail_padding`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_38865

open scoped Finset Pointwise

/-! ### 1. Finite Index Splitting, Pointwise Sumsets, and Progression Counting -/

private lemma sum_fin_zero_add_tail {M : Type*} [AddCommMonoid M] {h : ℕ} (hh : 2 ≤ h)
    (f : Fin h → M) :
    ∑ ν : Fin h, f ν =
      f ⟨0, by omega⟩ + ∑ i : Fin (h - 1), f ⟨i.val + 1, by omega⟩ := by
  let ν₀ : Fin h := ⟨0, by omega⟩
  let νT : Fin (h - 1) → Fin h := fun i ↦ ⟨i.val + 1, by omega⟩
  have hnotMem : ν₀ ∉ Set.range νT := by
    rintro ⟨i, hi⟩; have hval := congrArg Fin.val hi; dsimp [ν₀, νT] at hval; omega
  have hinj : Function.Injective νT := fun i j hij ↦ by
    have hval := congrArg Fin.val hij; dsimp [νT] at hval; exact Fin.ext (by omega)
  have hcov : ∀ ν : Fin h, ν = ν₀ ∨ ν ∈ Set.range νT := fun ν ↦ by
    rcases Nat.eq_zero_or_pos ν.val with h0 | hpos
    · exact Or.inl (Fin.ext h0)
    · exact Or.inr ⟨⟨ν.val - 1, by omega⟩, Fin.ext (by dsimp [νT]; omega)⟩
  exact sum_fin_eq_add_sum_of_compl_singleton hnotMem hinj hcov f

private lemma nsmul_singleton_finset {M : Type*} [DecidableEq M] [AddCommMonoid M]
    (m : ℕ) (x : M) : m • ({x} : Finset M) = {m • x} := by
  induction m with
  | zero => rw [zero_nsmul, zero_nsmul]; rfl
  | succ k ih => rw [succ_nsmul, succ_nsmul, ih, Finset.singleton_add_singleton]

private lemma erase_add_singleton_zmod {q : ℕ} [NeZero q] (a c : ZMod q) :
    (Finset.univ : Finset (ZMod q)).erase a + {c} =
      (Finset.univ : Finset (ZMod q)).erase (a + c) := by
  ext w
  simp only [Finset.mem_add, Finset.mem_erase, Finset.mem_univ, Finset.mem_singleton, and_true,
    exists_eq_left]
  constructor
  · rintro ⟨x, hxa, rfl⟩ hsum
    exact hxa (add_right_cancel hsum)
  · intro hw
    refine ⟨w - c, fun hsub ↦ hw ?_, sub_add_cancel w c⟩
    rw [← hsub, sub_add_cancel]

private lemma nsmul_subset_nsmul_finset {S T : Finset ℤ} (hST : S ⊆ T) :
    ∀ m : ℕ, m • S ⊆ m • T
  | 0 => by rw [zero_nsmul, zero_nsmul]
  | m + 1 => by
    rw [succ_nsmul, succ_nsmul]
    exact Finset.add_subset_add (nsmul_subset_nsmul_finset hST m) hST

private lemma nsmul_nonneg_finset {S : Finset ℤ} (hS : ∀ z ∈ S, 0 ≤ z) :
    ∀ (m : ℕ), ∀ y ∈ m • S, 0 ≤ y
  | 0, y, hy => by rw [zero_nsmul, Finset.mem_zero] at hy; omega
  | m + 1, y, hy => by
    rw [succ_nsmul] at hy
    obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp hy
    exact add_nonneg (nsmul_nonneg_finset hS m u hu) (hS v hv)

private lemma mem_nsmul_union_or_exists_le {B F₀ : Finset ℤ}
    (hB : ∀ x ∈ B, 0 ≤ x) (hF₀ : ∀ x ∈ F₀, 0 ≤ x) :
    ∀ (m : ℕ) {y : ℤ}, y ∈ m • (B ∪ F₀) → y ∈ m • B ∨ ∃ f ∈ F₀, f ≤ y
  | 0, y, hy => by
    rw [zero_nsmul, Finset.mem_zero] at hy
    exact Or.inl (by rw [hy, zero_nsmul]; exact Finset.zero_mem_zero)
  | m + 1, y, hy => by
    have hBF : ∀ x ∈ B ∪ F₀, 0 ≤ x := fun x hx ↦
      (Finset.mem_union.mp hx).elim (hB x) (hF₀ x)
    rw [succ_nsmul] at hy
    obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp hy
    have hu_nn : 0 ≤ u := nsmul_nonneg_finset hBF m u hu
    have hv_nn : 0 ≤ v := hBF v hv
    by_cases hvF : v ∈ F₀
    · exact Or.inr ⟨v, hvF, by omega⟩
    · have hvB : v ∈ B := (Finset.mem_union.mp hv).resolve_right hvF
      rcases mem_nsmul_union_or_exists_le hB hF₀ m hu with huB | ⟨f, hf, hfu⟩
      · rw [succ_nsmul]; exact Or.inl (Finset.add_mem_add huB hvB)
      · exact Or.inr ⟨f, hf, by omega⟩

private lemma card_filter_modEq_Icc_le (u v b : ℤ) {m : ℕ} (hm : 1 ≤ m) :
    #((Finset.Icc u v).filter (fun x : ℤ ↦ x ≡ b [ZMOD (m : ℤ)])) ≤
      #(Finset.Icc u v) / m + 1 := by
  classical
  let F : Finset ℤ := Finset.Icc u v
  let S : Finset ℤ := F.filter (fun x : ℤ ↦ x ≡ b [ZMOD (m : ℤ)])
  change #S ≤ #F / m + 1
  by_cases hS : S.Nonempty
  · let x₀ : ℤ := S.min' hS
    obtain ⟨hx₀_F, hx₀_mod⟩ := Finset.mem_filter.mp (Finset.min'_mem S hS)
    obtain ⟨hu_x₀, hx₀_v⟩ := Finset.mem_Icc.mp hx₀_F
    have huv : u ≤ v := hu_x₀.trans hx₀_v
    have hm_pos : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
    let φ : ℤ → ℕ := fun x ↦ ((x - x₀) / (m : ℤ)).toNat
    have hφ_eq : ∀ x ∈ S, (m : ℤ) * (φ x : ℤ) = x - x₀ := fun x hx ↦ by
      obtain ⟨_, hx_mod⟩ := Finset.mem_filter.mp hx
      have hx₀_le : x₀ ≤ x := Finset.min'_le S x hx
      have hdvd : (m : ℤ) ∣ x - x₀ := (hx₀_mod.trans hx_mod.symm).dvd
      have hcast : ((φ x : ℕ) : ℤ) = (x - x₀) / (m : ℤ) :=
        Int.toNat_of_nonneg (Int.ediv_nonneg (by omega) hm_pos.le)
      rw [hcast]; exact Int.mul_ediv_cancel' hdvd
    have hφ_range : ∀ x ∈ S, φ x ∈ (Finset.range (#F / m + 1) : Set ℕ) := fun x hx ↦ by
      rw [Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff, Nat.le_div_iff_mul_le hm]
      have hx_v : x ≤ v := (Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1).2
      have hF_card : ((#F : ℕ) : ℤ) = v + 1 - u := by
        dsimp [F]; rw [Int.card_Icc, Int.toNat_of_nonneg (by omega)]
      have hmul_le : ((φ x * m : ℕ) : ℤ) ≤ ((#F : ℕ) : ℤ) := by
        rw [Nat.cast_mul, mul_comm, hφ_eq x hx, hF_card]; omega
      exact Nat.cast_le.mp hmul_le
    have hφ_inj : Set.InjOn φ (S : Set ℤ) := fun x hx y hy hxy ↦ by
      have hx_eq := hφ_eq x hx; have hy_eq := hφ_eq y hy; rw [hxy] at hx_eq; linarith
    exact (Finset.card_le_card_of_injOn φ hφ_range hφ_inj).trans_eq (Finset.card_range _)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty]; exact Nat.zero_le _

private lemma card_filter_modEq_Icc_real_le (u v b : ℤ) {m : ℕ} (hm : 1 ≤ m) :
    (#((Finset.Icc u v).filter (fun x : ℤ ↦ x ≡ b [ZMOD (m : ℤ)])) : ℝ) ≤
      (#(Finset.Icc u v) : ℝ) / (m : ℝ) + 1 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hdiv : ((#(Finset.Icc u v) / m : ℕ) : ℝ) ≤ (#(Finset.Icc u v) : ℝ) / (m : ℝ) :=
    (le_div_iff₀ hm_pos).mpr (by exact_mod_cast Nat.div_mul_le_self _ m)
  have hnat : (#((Finset.Icc u v).filter (fun x : ℤ ↦ x ≡ b [ZMOD (m : ℤ)])) : ℝ) ≤
      ((#(Finset.Icc u v) / m + 1 : ℕ) : ℝ) := by
    exact_mod_cast card_filter_modEq_Icc_le u v b hm
  rw [Nat.cast_add, Nat.cast_one] at hnat
  linarith

/-! ### 2. Fixed-Parameter Inequalities and Interval Margin Estimates -/

private lemma fixed_param_step_facts {h b : ℕ} {ρ R σ ζ η q₀ Cstar : ℝ} (hh : 2 ≤ h)
    (hbounds : FixedParamBounds h b ρ R σ ζ η q₀ Cstar) :
    0 < ρ ∧ ρ < 1 / 4 ∧ 0 < paramEps ρ ∧ 0 < R ∧ 1 < R ∧ 0 < paramDelta R ∧
      paramDelta R < ρ ∧ paramDelta R < 1 - ρ ∧ 1 / R < 1 - ρ ∧ paramW ρ < 1 - ρ ∧
      0 < σ ∧ σ < 1 ∧ 0 < ζ ∧ 0 < η ∧ η < 1 ∧ 8000 < q₀ ∧ 1 < Cstar ∧
      0 < paramCJ h ρ R ∧ paramCg h ρ R ≤ paramCJ h ρ R := by
  have hder := hbounds.derived_bounds hh
  obtain ⟨_, hρ_pos, hρ_lt, _, hσ_pos, hσ_lt, hζ_pos, hζ_le, hη_pos, _, _, _, _, _⟩ :=
    fixedParamBounds_iff.mp hbounds
  have hh_real : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hp_real : (1 : ℝ) ≤ ((h - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ h - 1)
  have hρ_quarter : ρ < 1 / 4 := by
    have hdenom : (400 : ℝ) ≤ 100 * (h : ℝ) ^ 2 * ((h - 1 : ℕ) : ℝ) := by nlinarith
    have hmul := (lt_div_iff₀' (by linarith)).mp (lt_min_iff.mp hρ_lt).2
    have hle := mul_le_mul_of_nonneg_right hdenom hρ_pos.le
    rw [blockOmega_def] at hmul; linarith
  have hε_pos : 0 < paramEps ρ := by rw [paramEps_def]; positivity
  have hε_bound : paramEps ρ < 1 / 400 := by rw [paramEps_def]; linarith
  have hR1 : 1 < R := hder.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hδ_pos : 0 < paramDelta R := by rw [paramDelta_def]; positivity
  have hδ_lt_ρ : paramDelta R < ρ := by
    have h1 := (lt_div_iff₀' (by linarith : (0 : ℝ) < 10 * (h : ℝ))).mp hder.2.1
    have h2 := mul_le_mul_of_nonneg_right (by linarith : (20 : ℝ) ≤ 10 * (h : ℝ)) hδ_pos.le
    rw [paramEps_def] at h1; linarith
  have h1R_lt_one_sub : 1 / R < 1 - ρ := by
    have h1R_τ : 1 / R < paramTau ρ := hder.1; rw [paramTau_def] at h1R_τ; linarith
  have hW_lt_one_sub : paramW ρ < 1 - ρ := by rw [paramW_def, blockOmega_def]; linarith
  have hσ_lt_one : σ < 1 := by
    have hmul := (lt_div_iff₀' (by linarith)).mp hσ_lt
    have hle := mul_le_mul_of_nonneg_right (by linarith : (200 : ℝ) ≤ 100 * (h : ℝ)) hσ_pos.le
    linarith
  have hη_lt_one : η < 1 := by
    linarith [(le_min_iff.mp hζ_le).1, hder.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
  have hcg_le_cJ : paramCg h ρ R ≤ paramCJ h ρ R := by
    rw [paramCg_def]; exact (min_le_right _ _).trans (min_le_left _ _)
  exact ⟨hρ_pos, hρ_quarter, hε_pos, by linarith, hR1, hδ_pos, hδ_lt_ρ, by linarith,
    h1R_lt_one_sub, hW_lt_one_sub, hσ_pos, hσ_lt_one, hζ_pos, hη_pos, hη_lt_one,
    hder.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hder.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hder.2.2.2.2.2.2.2.2.2.2.1, hcg_le_cJ⟩

private lemma floor_T_and_eta_le_L {h : ℕ} {θ σ η L : ℝ} (hh : 2 ≤ h)
    (hθ_hi : θ ≤ 1 / ((h - 1 : ℕ) : ℝ)) (hσ_pos : 0 < σ) (hσ_lt : σ < 1)
    (hη_lt : η < 1) (hL1 : 1 ≤ L) :
    let T : ℕ := ⌊σ * L ^ (((h - 1 : ℕ) : ℝ) * θ)⌋₊
    (T : ℝ) ≤ L ∧ η * (T : ℝ) ≤ L := by
  intro T
  have hp_pos : (0 : ℝ) < ((h - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < h - 1)
  have hκ_le : ((h - 1 : ℕ) : ℝ) * θ ≤ 1 := by
    simpa only [mul_one_div_cancel hp_pos.ne'] using mul_le_mul_of_nonneg_left hθ_hi hp_pos.le
  have hrpow_le : L ^ (((h - 1 : ℕ) : ℝ) * θ) ≤ L := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hL1 hκ_le
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  have hrpow_nn : 0 ≤ L ^ (((h - 1 : ℕ) : ℝ) * θ) := Real.rpow_nonneg hL_pos.le _
  have hT_le : (T : ℝ) ≤ L :=
    (Nat.floor_le (mul_nonneg hσ_pos.le hrpow_nn)).trans
      ((mul_le_mul_of_nonneg_right hσ_lt.le hrpow_nn).trans (by linarith))
  exact ⟨hT_le, (mul_le_mul_of_nonneg_right hη_lt.le (Nat.cast_nonneg T)).trans (by linarith)⟩

private lemma windowJ_margin_and_cards {h b : ℕ} {ρ R L : ℝ} (hh : 2 ≤ h)
    (hρ_pos : 0 < ρ) (hcJ_pos : 0 < paramCJ h ρ R)
    (hL1 : 1 ≤ L) (hL_margin : (h : ℝ) / paramCJ h ρ R ≤ L) :
    paramCJ h ρ R * L ≤ (#(intInterval (paramDelta R * L) (ρ * L)) : ℝ) ∧
      paramCJ h ρ R * L ≤ (#(blockIntInterval h b ρ L (blockH h b)) : ℝ) ∧
      (#(windowJ ρ L) : ℝ) ≤ (2 * paramEps ρ + 1) * L ∧
      windowJ ρ L + Finset.Icc ⌈-paramCJ h ρ R * L⌉ ⌊paramCJ h ρ R * L⌋ ⊆
        intInterval (paramDelta R * L) (ρ * L) +
          (h - 1) • blockIntInterval h b ρ L (blockH h b) := by
  let cJ : ℝ := paramCJ h ρ R
  let δ : ℝ := paramDelta R
  let ε : ℝ := paramEps ρ
  let ω : ℝ := blockOmega
  let α : ℝ := blockAlpha h b
  let H : ℕ := blockH h b
  let p : ℕ := h - 1
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  have hh_le_cJL : (h : ℝ) ≤ cJ * L := by
    have hmul := (div_le_iff₀ hcJ_pos).mp hL_margin; dsimp [cJ]; linarith
  have hh_ge2 : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hone_le_cJL : 1 ≤ cJ * L := by linarith
  have hp_add_one : (p : ℝ) + 1 = (h : ℝ) := by
    dsimp [p]; rw [Nat.cast_sub (by omega : 1 ≤ h), Nat.cast_one]; ring
  have hcJ_eq := paramCJ_def h ρ R
  have hm1 : 4 * cJ ≤ (p : ℝ) * ρ - δ - ε := by
    have hle : cJ ≤ (1 / 4) * ((p : ℝ) * ρ - δ - ε) := by
      dsimp [cJ, p, δ, ε]; rw [hcJ_eq]
      exact mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (min_le_left _ _)) (by norm_num)
    linarith
  have hm2 : 4 * cJ ≤ (h : ℝ) * ρ - ε := by
    have hle : cJ ≤ (1 / 4) * (((p : ℝ) + 1) * ρ - ε) := by
      dsimp [cJ, p, ε]; rw [hcJ_eq]
      exact mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (min_le_right _ _)) (by norm_num)
    rw [hp_add_one] at hle; linarith
  have hm3 : 4 * cJ ≤ ρ - δ := by
    have hle : cJ ≤ (1 / 4) * (ρ - δ) := by
      dsimp [cJ, δ]; rw [hcJ_eq]
      exact mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) (by norm_num)
    linarith
  have hm4 : 4 * cJ ≤ 2 * ρ := by
    have hle : cJ ≤ (1 / 4) * (2 * ρ) := by
      dsimp [cJ]; rw [hcJ_eq]
      exact mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num)
    linarith
  have hcard_V0 : cJ * L ≤ (#(intInterval (δ * L) (ρ * L)) : ℝ) := by
    linarith [mul_le_mul_of_nonneg_right hm3 hL_pos.le, card_intInterval_lower (δ * L) (ρ * L)]
  have hcard_VH : cJ * L ≤ (#(blockIntInterval h b ρ L H) : ℝ) := by
    rw [blockIntInterval_def]
    linarith [mul_le_mul_of_nonneg_right hm4 hL_pos.le,
      card_intInterval_lower (α * (H : ℝ) * L - ρ * L) (α * (H : ℝ) * L + ρ * L)]
  have hcard_J : (#(windowJ ρ L) : ℝ) ≤ (2 * ε + 1) * L := by
    rw [windowJ_def]
    have hε_nn : 0 ≤ ε := by dsimp [ε]; rw [paramEps_def]; positivity
    linarith [card_intInterval_upper (u := (ω - ε) * L) (v := (ω + ε) * L)
      (mul_le_mul_of_nonneg_right (by linarith) hL_pos.le)]
  refine ⟨hcard_V0, hcard_VH, hcard_J, ?_⟩
  let a₀ : ℤ := ⌈δ * L⌉
  let b₀ : ℤ := ⌊ρ * L⌋
  let aH : ℤ := ⌈α * (H : ℝ) * L - ρ * L⌉
  let bH : ℤ := ⌊α * (H : ℝ) * L + ρ * L⌋
  have ha₀b₀ : a₀ ≤ b₀ := Finset.nonempty_Icc.mp <| by
    rw [← intInterval_def]
    exact Finset.card_pos.mp (by exact_mod_cast (mul_pos hcJ_pos hL_pos).trans_le hcard_V0)
  have haHbH : aH ≤ bH := Finset.nonempty_Icc.mp <| by
    have heq : Finset.Icc aH bH = blockIntInterval h b ρ L H := by
      rw [blockIntInterval_def, intInterval_def]
    rw [heq]
    exact Finset.card_pos.mp (by exact_mod_cast (mul_pos hcJ_pos hL_pos).trans_le hcard_VH)
  have hrhs_eq : intInterval (δ * L) (ρ * L) + p • blockIntInterval h b ρ L H =
      Finset.Icc (a₀ + (p : ℤ) * aH) (b₀ + (p : ℤ) * bH) := by
    rw [intInterval_def, blockIntInterval_def, intInterval_def]
    change Finset.Icc a₀ b₀ + p • Finset.Icc aH bH = _
    rw [PaperLib.Finset.nsmul_Icc_int haHbH p,
      PaperLib.Finset.Icc_add_Icc_int ha₀b₀
        (mul_le_mul_of_nonneg_left haHbH (Nat.cast_nonneg p))]
  rw [hrhs_eq]
  have hpαH : (p : ℝ) * (α * (H : ℝ)) = ω := by
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    rw [blockAlpha_mul_blockH hh, mul_div_cancel₀ ω hp_pos.ne']
  intro z hz
  obtain ⟨x, hxJ, y, hyC, rfl⟩ := Finset.mem_add.mp hz
  obtain ⟨hx_lo, hx_hi⟩ := mem_windowJ.mp hxJ
  obtain ⟨hy_lo_Z, hy_hi_Z⟩ := Finset.mem_Icc.mp hyC
  have hy_lo : -cJ * L ≤ (y : ℝ) := Int.ceil_le.mp hy_lo_Z
  have hy_hi : (y : ℝ) ≤ cJ * L := Int.le_floor.mp hy_hi_Z
  have ha₀_up : (a₀ : ℝ) ≤ δ * L + 1 := (Int.ceil_lt_add_one (δ * L)).le
  have haH_up : (aH : ℝ) ≤ (α * (H : ℝ) - ρ) * L + 1 := by
    linarith [Int.ceil_lt_add_one (α * (H : ℝ) * L - ρ * L)]
  have hb₀_lo : ρ * L - 1 ≤ (b₀ : ℝ) := (Int.sub_one_lt_floor (ρ * L)).le
  have hbH_lo : (α * (H : ℝ) + ρ) * L - 1 ≤ (bH : ℝ) := by
    linarith [Int.sub_one_lt_floor (α * (H : ℝ) * L + ρ * L)]
  have hlo_real : ((a₀ + (p : ℤ) * aH : ℤ) : ℝ) ≤ ((x + y : ℤ) : ℝ) := by
    have hp_aH := mul_le_mul_of_nonneg_left haH_up (Nat.cast_nonneg p)
    have hid : (δ * L + 1) + (p : ℝ) * ((α * (H : ℝ) - ρ) * L + 1) =
        ((p : ℝ) * (α * (H : ℝ)) - (p : ℝ) * ρ + δ) * L + ((p : ℝ) + 1) := by ring
    rw [hpαH, hp_add_one] at hid
    have hmul := mul_le_mul_of_nonneg_right hm1 hL_pos.le
    push_cast
    change (a₀ : ℝ) + (p : ℝ) * (aH : ℝ) ≤ (x : ℝ) + (y : ℝ)
    change (ω - ε) * L ≤ (x : ℝ) at hx_lo
    linarith
  have hhi_real : ((x + y : ℤ) : ℝ) ≤ ((b₀ + (p : ℤ) * bH : ℤ) : ℝ) := by
    have hp_bH := mul_le_mul_of_nonneg_left hbH_lo (Nat.cast_nonneg p)
    have hid : (ρ * L - 1) + (p : ℝ) * ((α * (H : ℝ) + ρ) * L - 1) =
        ((p : ℝ) * (α * (H : ℝ)) + ((p : ℝ) + 1) * ρ) * L - ((p : ℝ) + 1) := by ring
    rw [hpαH, hp_add_one] at hid
    have hmul := mul_le_mul_of_nonneg_right hm2 hL_pos.le
    push_cast
    change (x : ℝ) + (y : ℝ) ≤ (b₀ : ℝ) + (p : ℝ) * (bH : ℝ)
    change (x : ℝ) ≤ (ω + ε) * L at hx_hi
    linarith
  exact Finset.mem_Icc.mpr ⟨Int.cast_le.mp hlo_real, Int.cast_le.mp hhi_real⟩

private lemma off_congruence_rpow_bounds {h q_j Q : ℕ} {θ L s : ℝ} (hh : 2 ≤ h)
    (hθ_lo : 1 / (h : ℝ) < θ) (hL1 : 1 ≤ L) (hq5 : 5 ≤ q_j) (hQ_pos : 0 < Q)
    (hq_pow : ((q_j ^ (h - 1) : ℕ) : ℝ) ≤ L ^ ((h : ℝ) * θ - 1)) (hs_le : s ≤ (q_j : ℝ)) :
    (L / (Q : ℝ)) ^ (1 / (h : ℝ)) * (s * ((Q : ℝ) / (q_j : ℝ)) ^ (1 / (h : ℝ))) ≤ L ^ θ ∧
      (L / (Q : ℝ)) ^ (1 / (h : ℝ)) * ((1 : ℝ) * ((Q : ℝ) / (q_j : ℝ)) ^ (1 / (h : ℝ))) ≤
        L ^ θ := by
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
  have hq_ge1 : (1 : ℝ) ≤ (q_j : ℝ) := by exact_mod_cast (by omega : 1 ≤ q_j)
  have hq_pos : (0 : ℝ) < (q_j : ℝ) := lt_of_lt_of_le zero_lt_one hq_ge1
  have hQ_posR : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ_pos
  have hmul_Q : (L / (Q : ℝ)) ^ (1 / (h : ℝ)) * ((Q : ℝ) / (q_j : ℝ)) ^ (1 / (h : ℝ)) =
      (L / (q_j : ℝ)) ^ (1 / (h : ℝ)) := by
    rw [← Real.mul_rpow (div_nonneg hL_pos.le hQ_posR.le) (div_nonneg hQ_posR.le hq_pos.le)]
    congr 1; field_simp
  refine ⟨?_, ?_⟩
  · have hq_rpow : (q_j : ℝ) = ((q_j : ℝ) ^ h) ^ (1 / (h : ℝ)) := by
      rw [← Real.rpow_natCast (q_j : ℝ) h, ← Real.rpow_mul hq_pos.le,
        mul_one_div_cancel hh_pos.ne', Real.rpow_one]
    have hprod_base : (q_j : ℝ) ^ h * (L / (q_j : ℝ)) = (q_j : ℝ) ^ (h - 1) * L := by
      have hpow_succ : (q_j : ℝ) ^ h = (q_j : ℝ) ^ (h - 1) * (q_j : ℝ) := by
        conv_lhs => rw [show h = (h - 1) + 1 by omega, pow_succ]
      rw [hpow_succ]; field_simp
    have hbase_le : (q_j : ℝ) ^ (h - 1) * L ≤ L ^ ((h : ℝ) * θ) := by
      have hq_powR : (q_j : ℝ) ^ (h - 1) ≤ L ^ ((h : ℝ) * θ - 1) := by exact_mod_cast hq_pow
      calc
        (q_j : ℝ) ^ (h - 1) * L ≤ L ^ ((h : ℝ) * θ - 1) * L :=
          mul_le_mul_of_nonneg_right hq_powR hL_pos.le
        _ = L ^ (((h : ℝ) * θ - 1) + 1) := (Real.rpow_add_one hL_pos.ne' _).symm
        _ = L ^ ((h : ℝ) * θ) := by ring_nf
    have hexp_cancel : (h : ℝ) * θ * (1 / (h : ℝ)) = θ := by field_simp
    calc
      (L / (Q : ℝ)) ^ (1 / (h : ℝ)) * (s * ((Q : ℝ) / (q_j : ℝ)) ^ (1 / (h : ℝ)))
          = s * ((L / (Q : ℝ)) ^ (1 / (h : ℝ)) * ((Q : ℝ) / (q_j : ℝ)) ^ (1 / (h : ℝ))) := by ring
      _ = s * (L / (q_j : ℝ)) ^ (1 / (h : ℝ)) := by rw [hmul_Q]
      _ ≤ (q_j : ℝ) * (L / (q_j : ℝ)) ^ (1 / (h : ℝ)) :=
        mul_le_mul_of_nonneg_right hs_le (Real.rpow_nonneg (div_nonneg hL_pos.le hq_pos.le) _)
      _ = ((q_j : ℝ) ^ h * (L / (q_j : ℝ))) ^ (1 / (h : ℝ)) := by
        conv_lhs => arg 1; rw [hq_rpow]
        rw [← Real.mul_rpow (pow_nonneg hq_pos.le h) (div_nonneg hL_pos.le hq_pos.le)]
      _ = ((q_j : ℝ) ^ (h - 1) * L) ^ (1 / (h : ℝ)) := by rw [hprod_base]
      _ ≤ (L ^ ((h : ℝ) * θ)) ^ (1 / (h : ℝ)) :=
        Real.rpow_le_rpow (by positivity) hbase_le (by positivity)
      _ = L ^ θ := by rw [← Real.rpow_mul hL_pos.le, hexp_cancel]
  · rw [one_mul, hmul_Q]
    calc
      (L / (q_j : ℝ)) ^ (1 / (h : ℝ)) ≤ L ^ (1 / (h : ℝ)) :=
        Real.rpow_le_rpow (div_nonneg hL_pos.le hq_pos.le)
          (div_le_self hL_pos.le hq_ge1) (by positivity)
      _ ≤ L ^ θ := Real.rpow_le_rpow_of_exponent_le hL1 hθ_lo.le

/-! ### 3. Off-Congruence Window Cover (`lem37_off_congruence`) -/

private lemma off_congruence_residue_sumset {h e_j q_j : ℕ} [NeZero q_j] {r t : ℤ} (hh : 2 ≤ h)
    (hq5 : 5 ≤ q_j) (hq_shift : 10 * h ^ 2 * shiftBase h < q_j)
    (hr : r ≡ (e_j : ℤ) + (h : ℤ) * (shiftBase h : ℤ) [ZMOD (q_j : ℤ)])
    (ht : t ≡ (e_j : ℤ) + ((h - 1 : ℕ) : ℤ) * r [ZMOD (q_j : ℤ)]) :
    let S : Fin h → Finset (ZMod q_j) := fun i ↦
      if i.val = 0 then (Finset.univ : Finset (ZMod q_j)).erase ((e_j : ℤ) : ZMod q_j)
      else {(r : ZMod q_j)}
    (∀ i : Fin h, (S i).Nonempty) ∧
      (∀ i : Fin h, ((e_j : ℤ) : ZMod q_j) ∉ S i) ∧
      (#(S ⟨0, by omega⟩) : ℝ) ≤ (q_j : ℝ) ∧
      (∀ idx : Fin (h - 1), (#(S ⟨idx.val + 1, by omega⟩) : ℝ) = 1) ∧
      ∀ u : ℤ, (u : ZMod q_j) ∈ ∑ i : Fin h, S i ↔ ¬ (u ≡ t [ZMOD (q_j : ℤ)]) := by
  intro S
  let a : ZMod q_j := ((e_j : ℤ) : ZMod q_j)
  let rbar : ZMod q_j := (r : ZMod q_j)
  have hr_ne_a : rbar ≠ a := by
    intro heq
    have hr_cast : rbar = a + ((h * shiftBase h : ℕ) : ZMod q_j) := by
      have h1 := (ZMod.intCast_eq_intCast_iff r ((e_j : ℤ) + (h : ℤ) * (shiftBase h : ℤ)) q_j).mpr
        hr
      simpa only [rbar, a, Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_mul] using h1
    have hzero : ((h * shiftBase h : ℕ) : ZMod q_j) = 0 :=
      add_left_cancel (hr_cast.symm.trans (heq.trans (add_zero a).symm))
    have hdvd : q_j ∣ h * shiftBase h := (ZMod.natCast_eq_zero_iff _ _).mp hzero
    have hpos : 0 < h * shiftBase h := by rw [shiftBase_def]; positivity
    have hlt : h * shiftBase h < q_j := by
      have : 1 ≤ 10 * h := by omega
      have h1 : 1 * (h * shiftBase h) ≤ 10 * h ^ 2 * shiftBase h := by nlinarith
      omega
    exact Nat.not_dvd_of_pos_of_lt hpos hlt hdvd
  have hS_ne : ∀ i : Fin h, (S i).Nonempty := fun i ↦ by
    dsimp [S]; split_ifs
    · exact ⟨rbar, Finset.mem_erase.mpr ⟨hr_ne_a, Finset.mem_univ _⟩⟩
    · exact Finset.singleton_nonempty rbar
  have hS_avoid : ∀ i : Fin h, a ∉ S i := fun i ↦ by
    dsimp [S]; split_ifs
    · exact Finset.notMem_erase a Finset.univ
    · rw [Finset.mem_singleton]; exact hr_ne_a.symm
  have hS0_card : (#(S ⟨0, by omega⟩) : ℝ) ≤ (q_j : ℝ) := by
    dsimp [S]
    have hle : #(Finset.univ.erase a) ≤ q_j := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, ZMod.card]; omega
    exact Nat.cast_le.mpr hle
  have hStail_card : ∀ idx : Fin (h - 1), (#(S ⟨idx.val + 1, by omega⟩) : ℝ) = 1 := fun _ ↦ by
    dsimp [S]; rw [Finset.card_singleton, Nat.cast_one]
  refine ⟨hS_ne, hS_avoid, hS0_card, hStail_card, fun u ↦ ?_⟩
  have hsum_S : ∑ i : Fin h, S i = (Finset.univ : Finset (ZMod q_j)).erase (t : ZMod q_j) := by
    rw [sum_fin_zero_add_tail hh S]
    have h0 : S ⟨0, by omega⟩ = Finset.univ.erase a := by simp [S, a]
    have htail : ∑ idx : Fin (h - 1), S ⟨idx.val + 1, by omega⟩ = {(h - 1) • rbar} := by
      have hcongr : ∑ idx : Fin (h - 1), S ⟨idx.val + 1, by omega⟩ =
          ∑ _idx : Fin (h - 1), ({rbar} : Finset (ZMod q_j)) :=
        Finset.sum_congr rfl fun idx _ ↦ by simp [S, rbar]
      rw [hcongr, Finset.sum_const, Finset.card_fin, nsmul_singleton_finset]
    have ht_eq : a + (h - 1) • rbar = (t : ZMod q_j) := by
      have h1 := (ZMod.intCast_eq_intCast_iff t ((e_j : ℤ) + ((h - 1 : ℕ) : ℤ) * r) q_j).mpr ht
      symm
      simpa only [a, rbar, nsmul_eq_mul, Int.cast_add, Int.cast_mul, Int.cast_natCast] using h1
    rw [h0, htail, erase_add_singleton_zmod, ht_eq]
  rw [hsum_S, Finset.mem_erase, and_iff_left (Finset.mem_univ _), Ne,
    ZMod.intCast_eq_intCast_iff]

/-- Uniform off-congruence sumset cover: given fixed parameters satisfying `FixedParamBounds` and
`1 / h < θ ≤ 1 / (h - 1)`, there exist positive constants `L₀` and `C_o` depending only on `h, θ`
and the fixed parameters such that for every `L ≥ L₀` and every admissible step configuration with
`q_j ^ (h - 1) ≤ L ^ (h θ - 1)`, `r ≡ e_j + h B_0 (mod q_j)`, and `t ≡ e_j + (h - 1) r (mod q_j)`,
there exist `D_o ⊆ [δ L, ρ L] ∩ ℤ` and `H_o i ⊆ B_H(L) ∩ ℤ` (`0 ≤ i < h - 1`) of total size at
most `C_o * L ^ θ` avoiding all prefix residues, satisfying `x ≡ r (mod q_j)` on every `H_o i`,
and covering `windowJ ρ L \ (t + q_j ℤ)` via `D_o + ∑ i, H_o i`. -/
theorem lem37_off_congruence {h b : ℕ} {θ ρ R σ ζ η q₀ Cstar : ℝ}
    (hh : 2 ≤ h) (hθ_lo : 1 / (h : ℝ) < θ) (hθ_hi : θ ≤ 1 / ((h - 1 : ℕ) : ℝ))
    (hbounds : FixedParamBounds h b ρ R σ ζ η q₀ Cstar) :
    ∃ L₀ > (0 : ℝ), ∃ C_o > (0 : ℝ), ∀ L : ℝ, L₀ ≤ L →
      let T : ℕ := ⌊σ * L ^ (((h - 1 : ℕ) : ℝ) * θ)⌋₊
      ∀ (N j : ℕ) (e q : ℕ → ℕ) (A₀ : Finset ℕ),
        1 ≤ N → (∀ a ∈ A₀, (a : ℝ) ≤ L / R) → (primeProd q 1 : ℝ) ≤ η * (T : ℝ) →
        PrimeGrowthSeq h q₀ Cstar N q → PairwiseResidueIsolated N e q A₀ →
        let k : ℕ := maxProdIndex N q (η * (T : ℝ))
        j ∈ Finset.Icc 1 k → (e j : ℝ) ≤ ρ * (T : ℝ) / 10 →
        ((q j ^ (h - 1) : ℕ) : ℝ) ≤ L ^ ((h : ℝ) * θ - 1) →
        ∀ (r t : ℤ), r ≡ (e j : ℤ) + (h : ℤ) * (shiftBase h : ℤ) [ZMOD (q j : ℤ)] →
        t ≡ (e j : ℤ) + ((h - 1 : ℕ) : ℤ) * r [ZMOD (q j : ℤ)] →
        ∃ (D_o : Finset ℤ) (H_o : Fin (h - 1) → Finset ℤ),
          (D_o ⊆ intInterval (paramDelta R * L) (ρ * L) ∧
            ∀ i : Fin (h - 1), H_o i ⊆ blockIntInterval h b ρ L (blockH h b)) ∧
          ((#D_o + ∑ i : Fin (h - 1), #(H_o i) : ℕ) : ℝ) ≤ C_o * L ^ θ ∧
          ((∀ x ∈ D_o, AvoidsPrefixResidues N k e q L x) ∧
            ∀ i : Fin (h - 1), ∀ x ∈ H_o i, AvoidsPrefixResidues N k e q L x) ∧
          (∀ i : Fin (h - 1), ∀ x ∈ H_o i, x ≡ r [ZMOD (q j : ℤ)]) ∧
          ∀ n ∈ windowJ ρ L, ¬ (n ≡ t [ZMOD (q j : ℤ)]) → n ∈ D_o + ∑ i : Fin (h - 1), H_o i := by
  obtain ⟨hρ_pos, _, hε_pos, _, _, _, _, _, _, _, hσ_pos, hσ_lt, hζ_pos, hη_pos, hη_lt, _, _,
    hcJ_pos, hcg_le_cJ⟩ := fixed_param_step_facts hh hbounds
  let cJ : ℝ := paramCJ h ρ R
  let C_J : ℝ := 2 * paramEps ρ + 1
  have hC_J_pos : 0 < C_J := by positivity
  let K_28 : ℝ := ((2 * h + 3 : ℕ) : ℝ) * (3 + 3 * (2 : ℝ) ^ (h + 1) * C_J / ζ) *
    ζ ^ (1 / (h : ℝ))
  let K_27 : ℝ := Real.exp ((2 : ℝ) ^ (-10 : ℝ))
  let C_o : ℝ := (h : ℝ) * K_28 * K_27
  have hK_28_pos : 0 < K_28 := by positivity
  have hK_27_pos : 0 < K_27 := by positivity
  have hC_o_pos : 0 < C_o := by positivity
  let L₀ : ℝ := max 1 ((h : ℝ) / cJ)
  have hL₀_pos : 0 < L₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨_, hζ_cJ, _, hη_cJ⟩ := hbounds.lem28_margins (le_rfl : h ≤ h) hcg_le_cJ
  refine ⟨L₀, hL₀_pos, C_o, hC_o_pos, fun L hL ↦ ?_⟩
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  have hL_margin : (h : ℝ) / cJ ≤ L := (le_max_right _ _).trans hL
  obtain ⟨hcard_V0, hcard_VH, hcard_J, hJ_sum⟩ :=
    windowJ_margin_and_cards (b := b) hh hρ_pos hcJ_pos hL1 hL_margin
  intro T N j e q A₀ hN _ hQ1 hq _ k hj _ hq_pow r t hr ht
  obtain ⟨hk1, hkN, hk_bound, _, _⟩ := maxProdIndex_spec hN hQ1
  obtain ⟨hT_le_L, _⟩ := floor_T_and_eta_le_L hh hθ_hi hσ_pos hσ_lt hη_lt hL1
  have hQk_le : (primeProd q k : ℝ) ≤ η * L :=
    hk_bound.trans (mul_le_mul_of_nonneg_left hT_le_L hη_pos.le)
  obtain ⟨hj1, hjk⟩ := Finset.mem_Icc.mp hj
  have hjN : j ≤ N := hjk.trans hkN
  have hqj_5 : 5 ≤ q j := hq.five_le hh hj1 hjN
  have hqj_shift : 10 * h ^ 2 * shiftBase h < q j := by
    have hq0_lt : q₀ < (q j : ℝ) := (primeGrowthSeq_iff.mp hq).2.2.1 j
      (Finset.mem_Icc.mpr ⟨hj1, hjN⟩)
    have hlt_real : ((10 * h ^ 2 * shiftBase h : ℕ) : ℝ) < (q j : ℝ) := by
      push_cast; exact hbounds.ten_mul_sq_shiftBase_lt_q0.trans hq0_lt
    exact Nat.cast_lt.mp hlt_real
  have : NeZero (q j) := ⟨by omega⟩
  let S : Fin h → Finset (ZMod (q j)) := fun i ↦
    if i.val = 0 then (Finset.univ : Finset (ZMod (q j))).erase ((e j : ℤ) : ZMod (q j))
    else {(r : ZMod (q j))}
  obtain ⟨hS_ne, hS_avoid, hS0_card, hStail_card, hS_sum⟩ :=
    off_congruence_residue_sumset hh hqj_5 hqj_shift hr ht
  obtain ⟨R_set, hR_ne_sub, hR_mem_S, hR_avoid, hR_sum_iff, hR_card⟩ :=
    lem27 (e := e) hh le_rfl hk1 hkN hj hq S hS_ne hS_avoid
  let u_v : Fin h → ℤ := fun i ↦
    if i.val = 0 then ⌈paramDelta R * L⌉
    else ⌈blockAlpha h b * (blockH h b : ℝ) * L - ρ * L⌉
  let v_v : Fin h → ℤ := fun i ↦
    if i.val = 0 then ⌊ρ * L⌋
    else ⌊blockAlpha h b * (blockH h b : ℝ) * L + ρ * L⌋
  have hV_eq_0 : Finset.Icc (u_v ⟨0, by omega⟩) (v_v ⟨0, by omega⟩) =
      intInterval (paramDelta R * L) (ρ * L) := by dsimp [u_v, v_v]; rw [intInterval_def]
  have hV_eq_pos : ∀ idx : Fin (h - 1),
      Finset.Icc (u_v ⟨idx.val + 1, by omega⟩) (v_v ⟨idx.val + 1, by omega⟩) =
        blockIntInterval h b ρ L (blockH h b) := fun _ ↦ by
    dsimp [u_v, v_v]; rw [blockIntInterval_def, intInterval_def]
  have hV_card : ∀ i : Fin h, cJ * L ≤ (#(Finset.Icc (u_v i) (v_v i)) : ℝ) := fun i ↦ by
    by_cases hi0 : i.val = 0
    · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
      rw [hi_eq, hV_eq_0]; exact hcard_V0
    · dsimp [u_v, v_v]; simp only [hi0, ↓reduceIte]
      rw [← intInterval_def, ← blockIntInterval_def]; exact hcard_VH
  have hV_sum_eq : ∑ i : Fin h, Finset.Icc (u_v i) (v_v i) =
      intInterval (paramDelta R * L) (ρ * L) +
        (h - 1) • blockIntInterval h b ρ L (blockH h b) := by
    rw [sum_fin_zero_add_tail hh (fun i ↦ Finset.Icc (u_v i) (v_v i)), hV_eq_0]
    congr 1; rw [Finset.sum_congr rfl fun idx _ ↦ hV_eq_pos idx, Finset.sum_const, Finset.card_fin]
  let uJ : ℤ := ⌈(blockOmega - paramEps ρ) * L⌉
  let vJ : ℤ := ⌊(blockOmega + paramEps ρ) * L⌋
  have hJ_eq : Finset.Icc uJ vJ = windowJ ρ L := by rw [windowJ_def, intInterval_def]
  have hU_card : (#(Finset.Icc uJ vJ) : ℝ) ≤ C_J * L := by rwa [hJ_eq]
  have hUV_sum : Finset.Icc uJ vJ + Finset.Icc ⌈-cJ * L⌉ ⌊cJ * L⌋ ⊆
      ∑ i : Fin h, Finset.Icc (u_v i) (v_v i) := by rwa [hJ_eq, hV_sum_eq]
  obtain ⟨D, hD_sub, hD_cov, hD_card, hD_mod_avoid⟩ :=
    lem28_i (L := L) hh le_rfl hk1 hkN hq (fun i ↦ (hR_ne_sub i).1) (fun i ↦ (hR_ne_sub i).2)
      hR_avoid hcJ_pos hC_J_pos hL_pos hV_card hU_card hUV_sum hζ_pos hζ_cJ hη_pos hη_cJ hQk_le
  let D_o : Finset ℤ := D ⟨0, by omega⟩
  let H_o : Fin (h - 1) → Finset ℤ := fun idx ↦ D ⟨idx.val + 1, by omega⟩
  have hD_sum_eq : ∑ i : Fin h, D i = D_o + ∑ idx : Fin (h - 1), H_o idx :=
    sum_fin_zero_add_tail hh D
  refine ⟨D_o, H_o, ⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · simpa only [D_o, hV_eq_0] using hD_sub ⟨0, by omega⟩
  · exact fun idx ↦ by simpa only [H_o, hV_eq_pos idx] using hD_sub ⟨idx.val + 1, by omega⟩
  · have hQ_pos : 0 < primeProd q k := primeProd_pos fun ν hν ↦
      ((primeGrowthSeq_iff.mp hq).1 ν
        (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hν).1, (Finset.mem_Icc.mp hν).2.trans hkN⟩)).pos
    obtain ⟨hrpow_0, hrpow_tail⟩ :=
      off_congruence_rpow_bounds hh hθ_lo hL1 hqj_5 hQ_pos hq_pow hS0_card
    have hD0_le : (#D_o : ℝ) ≤ K_28 * K_27 * L ^ θ := by
      let i0 : Fin h := ⟨0, by omega⟩
      calc
        (#D_o : ℝ) ≤ K_28 * (L / (primeProd q k : ℝ)) ^ (1 / (h : ℝ)) *
            (K_27 * (#(S i0) : ℝ) * ((primeProd q k : ℝ) / (q j : ℝ)) ^ (1 / (h : ℝ))) :=
          (hD_card i0).trans (mul_le_mul_of_nonneg_left (hR_card i0) (by positivity))
        _ = K_28 * K_27 * ((L / (primeProd q k : ℝ)) ^ (1 / (h : ℝ)) *
            ((#(S i0) : ℝ) * ((primeProd q k : ℝ) / (q j : ℝ)) ^ (1 / (h : ℝ)))) := by ring
        _ ≤ K_28 * K_27 * L ^ θ := mul_le_mul_of_nonneg_left hrpow_0 (by positivity)
    have hH_le : ∀ idx : Fin (h - 1), (#(H_o idx) : ℝ) ≤ K_28 * K_27 * L ^ θ := fun idx ↦ by
      let i : Fin h := ⟨idx.val + 1, by omega⟩
      calc
        (#(H_o idx) : ℝ) ≤ K_28 * (L / (primeProd q k : ℝ)) ^ (1 / (h : ℝ)) *
            (K_27 * (1 : ℝ) * ((primeProd q k : ℝ) / (q j : ℝ)) ^ (1 / (h : ℝ))) := by
          have h1 := (hD_card i).trans (mul_le_mul_of_nonneg_left (hR_card i) (by positivity))
          have hc : (#(S i) : ℝ) = 1 := hStail_card idx
          rw [hc] at h1; exact h1
        _ = K_28 * K_27 * ((L / (primeProd q k : ℝ)) ^ (1 / (h : ℝ)) *
            ((1 : ℝ) * ((primeProd q k : ℝ) / (q j : ℝ)) ^ (1 / (h : ℝ)))) := by ring
        _ ≤ K_28 * K_27 * L ^ θ := mul_le_mul_of_nonneg_left hrpow_tail (by positivity)
    rw [Nat.cast_add, Nat.cast_sum]
    calc
      (#D_o : ℝ) + ∑ idx : Fin (h - 1), (#(H_o idx) : ℝ)
          ≤ K_28 * K_27 * L ^ θ + ∑ _idx : Fin (h - 1), K_28 * K_27 * L ^ θ :=
        add_le_add hD0_le (Finset.sum_le_sum fun idx _ ↦ hH_le idx)
      _ = C_o * L ^ θ := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ h),
          Nat.cast_one]
        dsimp [C_o]; ring
  · exact fun x hx ↦ (hD_mod_avoid ⟨0, by omega⟩ x hx).2
  · exact fun idx x hx ↦ (hD_mod_avoid ⟨idx.val + 1, by omega⟩ x hx).2
  · intro idx x hx
    let i : Fin h := ⟨idx.val + 1, by omega⟩
    have hmemS : ((x % (primeProd q k : ℤ) : ℤ) : ZMod (q j)) ∈ S i :=
      hR_mem_S i (x % (primeProd q k : ℤ)) (hD_mod_avoid i x hx).1
    have hSi_eq : S i = {(r : ZMod (q j))} := by simp [S, i]
    rw [hSi_eq, Finset.mem_singleton, ZMod.intCast_eq_intCast_iff] at hmemS
    have hdvd : (q j : ℤ) ∣ (primeProd q k : ℤ) := Int.ofNat_dvd.mpr (dvd_primeProd q hj1 hjk)
    exact ((Int.mod_modEq x (primeProd q k : ℤ)).symm.of_dvd hdvd).trans hmemS
  · intro n hn hnt
    rw [← hD_sum_eq]
    exact hD_cov n (hJ_eq.symm ▸ hn) ((hR_sum_iff n).mpr ((hS_sum n).mpr hnt))

/-! ### 4. Upper-Tail Sifted Padding (`lem37_tail_padding`) -/

private lemma tail_sifted_exists {h : ℕ} {ρ R q₀ Cstar L : ℝ} {N k : ℕ} {e q : ℕ → ℕ}
    (hh : 2 ≤ h) (hρ_pos : 0 < ρ) (hq₀_8000 : 8000 < q₀) (hδ_lt : paramDelta R < 1 - ρ)
    (h1R_lt : 1 / R < 1 - ρ) (hk1 : 1 ≤ k) (hkN : k ≤ N)
    (hq : PrimeGrowthSeq h q₀ Cstar N q) (hkL : (primeProd q k : ℝ) ≤ L)
    {A₀ : Finset ℕ} (hA₀ : ∀ a ∈ A₀, (a : ℝ) ≤ L / R)
    (hL1 : 1 ≤ L) (hL_lin : 16 / ρ ≤ L)
    (hL_log : (8 * Real.sqrt (2 / ((h : ℝ) * Real.log 2)) / ρ) ^ 2 ≤ L) :
    ∃ calF : Finset ℤ,
      calF ⊆ intInterval ((1 - ρ) * L) L ∧
        intInterval ((1 - ρ) * L) L ⊆ intInterval (paramDelta R * L) L ∧
        Disjoint (intInterval ((1 - ρ) * L) L) (toIntFinset A₀) ∧
        (∀ x ∈ calF, AvoidsPrefixResidues N k e q L x) ∧
        ρ / 2 * L ≤ (#calF : ℝ) := by
  classical
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  let F : Finset ℤ := intInterval ((1 - ρ) * L) L
  let calF : Finset ℤ := F.filter (AvoidsPrefixResidues N k e q L)
  have hF_sub_δ : F ⊆ intInterval (paramDelta R * L) L :=
    intInterval_subset_intInterval (mul_le_mul_of_nonneg_right hδ_lt.le hL_pos.le) le_rfl
  have hF_disj_A₀ : Disjoint F (toIntFinset A₀) := by
    rw [Finset.disjoint_left]
    intro x hxF hxA₀
    obtain ⟨a, ha, rfl⟩ := mem_toIntFinset.mp hxA₀
    have ha_le : ((a : ℤ) : ℝ) ≤ (1 / R) * L := by
      rw [Int.cast_natCast, one_div_mul_eq_div]; exact hA₀ a ha
    have hx_ge : (1 - ρ) * L ≤ ((a : ℤ) : ℝ) := (mem_intInterval.mp hxF).1
    linarith [mul_lt_mul_of_pos_right h1R_lt hL_pos]
  have hF_lo : ρ * L - 1 ≤ (#F : ℝ) := by
    have hlow := card_intInterval_lower ((1 - ρ) * L) L
    dsimp [F]; linarith
  have hF_eq : F = Finset.Icc ⌈(1 - ρ) * L⌉ ⌊L⌋ := intInterval_def ((1 - ρ) * L) L
  let B₁ : Finset ℤ :=
    (Finset.Icc 1 k).biUnion fun i ↦ F.filter (fun x : ℤ ↦ x ≡ (e i : ℤ) [ZMOD (q i : ℤ)])
  let B₂ : Finset ℤ :=
    if k < N ∧ (q (k + 1) : ℝ) ≤ 2 * L then
      F.filter (fun x : ℤ ↦ x ≡ (e (k + 1) : ℤ) [ZMOD (q (k + 1) : ℤ)])
    else ∅
  have hF_cov : F ⊆ calF ∪ (B₁ ∪ B₂) := by
    intro x hxF
    by_cases hav : AvoidsPrefixResidues N k e q L x
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxF, hav⟩)
    · refine Finset.mem_union_right _ ?_
      rw [avoidsPrefixResidues_iff] at hav; push Not at hav
      by_cases hpre : ∃ i ∈ Finset.Icc 1 k, x ≡ (e i : ℤ) [ZMOD (q i : ℤ)]
      · obtain ⟨i, hi, hmod⟩ := hpre
        exact Finset.mem_union_left _
          (Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨hxF, hmod⟩⟩)
      · push Not at hpre
        obtain ⟨hk_lt, hq2L, hmod⟩ := hav hpre
        refine Finset.mem_union_right _ ?_
        dsimp [B₂]
        rw [ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot ⟨hk_lt, hq2L⟩)]
        exact Finset.mem_filter.mpr ⟨hxF, hmod⟩
  have hcard_cov : (#F : ℝ) ≤ (#calF : ℝ) + (#B₁ : ℝ) + (#B₂ : ℝ) := by
    have hnat : #F ≤ #calF + (#B₁ + #B₂) :=
      (Finset.card_le_card hF_cov).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _))
    have hcast : (#F : ℝ) ≤ ((#calF + (#B₁ + #B₂) : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at hcast; linarith
  have hB₁_le : (#B₁ : ℝ) ≤ (#F : ℝ) * (2 : ℝ) ^ (-10 : ℝ) + (k : ℝ) := by
    have hbi_nat : #B₁ ≤ ∑ i ∈ Finset.Icc 1 k,
        #(F.filter (fun x : ℤ ↦ x ≡ (e i : ℤ) [ZMOD (q i : ℤ)])) := Finset.card_biUnion_le
    have hbi_real : (#B₁ : ℝ) ≤ ∑ i ∈ Finset.Icc 1 k,
        (#(F.filter (fun x : ℤ ↦ x ≡ (e i : ℤ) [ZMOD (q i : ℤ)])) : ℝ) := by
      exact_mod_cast hbi_nat
    have hterm : ∀ i ∈ Finset.Icc 1 k,
        (#(F.filter (fun x : ℤ ↦ x ≡ (e i : ℤ) [ZMOD (q i : ℤ)])) : ℝ) ≤
          (#F : ℝ) * (1 / (q i : ℝ)) + 1 := fun i hi ↦ by
      have hqi1 : 1 ≤ q i := le_trans (by decide : 1 ≤ 5)
        (hq.five_le hh (Finset.mem_Icc.mp hi).1 ((Finset.mem_Icc.mp hi).2.trans hkN))
      have hflt := card_filter_modEq_Icc_real_le ⌈(1 - ρ) * L⌉ ⌊L⌋ (e i : ℤ) hqi1
      rw [← hF_eq, div_eq_mul_one_div] at hflt
      exact hflt
    have hsum_recip : ∑ i ∈ Finset.Icc 1 k, (1 / (q i : ℝ)) ≤ (2 : ℝ) ^ (-10 : ℝ) :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hkN)
        fun i _ _ ↦ by positivity).trans (lem21_euler_bound hh hq).2.le
    have hsum_le : (#B₁ : ℝ) ≤ ∑ i ∈ Finset.Icc 1 k, ((#F : ℝ) * (1 / (q i : ℝ)) + 1) :=
      hbi_real.trans (Finset.sum_le_sum hterm)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc,
      Nat.add_sub_cancel, nsmul_eq_mul, mul_one] at hsum_le
    exact hsum_le.trans (add_le_add
      (mul_le_mul_of_nonneg_left hsum_recip (Nat.cast_nonneg _)) le_rfl)
  have hB₂_le : (#B₂ : ℝ) ≤ (#F : ℝ) / 8000 + 1 := by
    dsimp [B₂]
    split_ifs with hcond
    · obtain ⟨hk_lt, _⟩ := hcond
      have hk1_mem : k + 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hqk1_1 : 1 ≤ q (k + 1) := le_trans (by decide : 1 ≤ 5)
        (hq.five_le hh (by omega) (by omega))
      have hqk1_gt : (8000 : ℝ) < (q (k + 1) : ℝ) :=
        hq₀_8000.trans ((primeGrowthSeq_iff.mp hq).2.2.1 (k + 1) hk1_mem)
      have hflt := card_filter_modEq_Icc_real_le ⌈(1 - ρ) * L⌉ ⌊L⌋ (e (k + 1) : ℤ) hqk1_1
      rw [← hF_eq] at hflt
      have hdiv_le : (#F : ℝ) / (q (k + 1) : ℝ) ≤ (#F : ℝ) / 8000 :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num) hqk1_gt.le
      linarith
    · rw [Finset.card_empty, Nat.cast_zero]; positivity
  have hk_le_ρL : (k : ℝ) ≤ ρ / 8 * L := by
    let A_log : ℝ := 2 / ((h : ℝ) * Real.log 2)
    have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
    have hA_pos : 0 < A_log := div_pos (by norm_num) (mul_pos hh_pos (Real.log_pos (by norm_num)))
    have hlogL_le : Real.log L ≤ L := by linarith [Real.log_le_sub_one_of_pos hL_pos]
    have hk_sqrt : (k : ℝ) ≤ Real.sqrt A_log * Real.sqrt L := by
      calc
        (k : ℝ) ≤ Real.sqrt (2 * Real.log L / ((h : ℝ) * Real.log 2)) :=
          lem21_k_upper hh hq hk1 hkN hkL
        _ = Real.sqrt (A_log * Real.log L) := by congr 1; dsimp [A_log]; ring
        _ ≤ Real.sqrt (A_log * L) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hlogL_le hA_pos.le)
        _ = Real.sqrt A_log * Real.sqrt L := Real.sqrt_mul hA_pos.le L
    have hsqrt_ge : 8 * Real.sqrt A_log / ρ ≤ Real.sqrt L := by
      have hnn : 0 ≤ 8 * Real.sqrt A_log / ρ := by positivity
      have hsq := Real.sqrt_le_sqrt hL_log
      rwa [Real.sqrt_sq hnn] at hsq
    have hA_le : Real.sqrt A_log ≤ ρ / 8 * Real.sqrt L := by
      have hmul := (div_le_iff₀ hρ_pos).mp hsqrt_ge; linarith
    calc
      (k : ℝ) ≤ Real.sqrt A_log * Real.sqrt L := hk_sqrt
      _ ≤ (ρ / 8 * Real.sqrt L) * Real.sqrt L :=
        mul_le_mul_of_nonneg_right hA_le (Real.sqrt_nonneg L)
      _ = ρ / 8 * (Real.sqrt L * Real.sqrt L) := by ring
      _ = ρ / 8 * L := by rw [Real.mul_self_sqrt hL_pos.le]
  have hcalF_ge : ρ / 2 * L ≤ (#calF : ℝ) := by
    have h2_10 : (2 : ℝ) ^ (-10 : ℝ) = 1 / 1024 := by norm_num
    rw [h2_10] at hB₁_le
    have hmul := (div_le_iff₀ hρ_pos).mp hL_lin
    linarith
  exact ⟨calF, Finset.filter_subset _ _, hF_sub_δ, hF_disj_A₀,
    fun x hx ↦ (Finset.mem_filter.mp hx).2, hcalF_ge⟩

private lemma tail_padding_sumset_disjoint {h : ℕ} {ρ R L : ℝ}
    {A₀ : Finset ℕ} {A_star2 P_a F₀ : Finset ℤ}
    (hρ_pos : 0 < ρ) (hL_pos : 0 < L) (hδ_pos : 0 < paramDelta R) (hW_lt : paramW ρ < 1 - ρ)
    (hA_sdiff : A_star2 \ toIntFinset A₀ ⊆ intInterval (paramDelta R * L) L)
    (hPa_sub : P_a ⊆ intInterval 0 (paramW ρ * L))
    (hF₀_sub : F₀ ⊆ intInterval ((1 - ρ) * L) L) :
    (∀ s ∈ Finset.Icc 1 h, Disjoint P_a (s • F₀ + (h - s) • (A_star2 ∪ F₀))) ∧
      ∀ a₀ : ℤ, P_a ⊆ h • A_star2 \ h • (A_star2.erase a₀) →
        P_a ⊆ h • (A_star2 ∪ F₀) \ h • ((A_star2 ∪ F₀).erase a₀) := by
  have hA_nn : ∀ z ∈ A_star2, 0 ≤ z := fun z hz ↦ by
    by_cases hz0 : z ∈ toIntFinset A₀
    · exact toIntFinset_nonneg A₀ z hz0
    · exact intInterval_nonneg (mul_nonneg hδ_pos.le hL_pos.le) z
        (hA_sdiff (Finset.mem_sdiff.mpr ⟨hz, hz0⟩))
  have h1ρ_pos : 0 ≤ (1 - ρ) * L := by
    have hW_nn : 0 ≤ paramW ρ := by rw [paramW_def, paramEps_def, blockOmega_def]; positivity
    exact mul_nonneg (hW_nn.trans hW_lt.le) hL_pos.le
  have hF₀_nn : ∀ z ∈ F₀, 0 ≤ z := fun z hz ↦ intInterval_nonneg h1ρ_pos z (hF₀_sub hz)
  have hA₁_nn : ∀ z ∈ A_star2 ∪ F₀, 0 ≤ z := fun z hz ↦
    (Finset.mem_union.mp hz).elim (hA_nn z) (hF₀_nn z)
  have hgap_L : paramW ρ * L < (1 - ρ) * L := mul_lt_mul_of_pos_right hW_lt hL_pos
  have hnot_Pa_of_ge_F₀ : ∀ {n f : ℤ}, f ∈ F₀ → f ≤ n → n ∉ P_a := by
    intro n f hf hfn hnP
    have hf_lo : (1 - ρ) * L ≤ (f : ℝ) := (mem_intInterval.mp (hF₀_sub hf)).1
    have hn_hi : (n : ℝ) ≤ paramW ρ * L := (mem_intInterval.mp (hPa_sub hnP)).2
    have hfn_R : (f : ℝ) ≤ (n : ℝ) := by exact_mod_cast hfn
    linarith
  refine ⟨fun s hs ↦ ?_, fun a₀ hPa n hnP ↦ ?_⟩
  · rw [Finset.disjoint_left]
    intro n hnP hnSum
    obtain ⟨hs1, _⟩ := Finset.mem_Icc.mp hs
    obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp hnSum
    rw [show s = (s - 1) + 1 by omega, succ_nsmul] at hu
    obtain ⟨u', hu', f, hf, rfl⟩ := Finset.mem_add.mp hu
    have hu'_nn : 0 ≤ u' := nsmul_nonneg_finset hF₀_nn (s - 1) u' hu'
    have hv_nn : 0 ≤ v := nsmul_nonneg_finset hA₁_nn (h - s) v hv
    exact hnot_Pa_of_ge_F₀ hf (by omega) hnP
  · obtain ⟨hn_in, hn_out⟩ := Finset.mem_sdiff.mp (hPa hnP)
    refine Finset.mem_sdiff.mpr ⟨nsmul_subset_nsmul_finset Finset.subset_union_left h hn_in, ?_⟩
    intro hn_erase
    have herase_sub : (A_star2 ∪ F₀).erase a₀ ⊆ A_star2.erase a₀ ∪ F₀ := fun x hx ↦ by
      obtain ⟨hxa, hxU⟩ := Finset.mem_erase.mp hx
      rcases Finset.mem_union.mp hxU with hxA | hxF
      · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hxa, hxA⟩)
      · exact Finset.mem_union_right _ hxF
    have hn_union : n ∈ h • (A_star2.erase a₀ ∪ F₀) :=
      nsmul_subset_nsmul_finset herase_sub h hn_erase
    have hB_nn : ∀ x ∈ A_star2.erase a₀, 0 ≤ x := fun x hx ↦ hA_nn x (Finset.mem_of_mem_erase hx)
    rcases mem_nsmul_union_or_exists_le hB_nn hF₀_nn h hn_union with hnB | ⟨f, hf, hfn⟩
    · exact hn_out hnB
    · exact hnot_Pa_of_ge_F₀ hf hfn hnP

/-- Uniform upper-tail sifted padding: given fixed parameters satisfying `FixedParamBounds`,
`1 / h < θ ≤ 1 / (h - 1)`, and positive constants `C₀, c₂`, there exist positive constants
`L₀, c, C₁` with `c ≤ c₂` depending only on `h, θ, C₀, c₂` and the fixed parameters such that for
every `L ≥ L₀`, every admissible prime/residue configuration, and every intermediate set
`A_star2 ⊇ toIntFinset A₀` with `#(A_star2 \ toIntFinset A₀) ≤ C₀ * L ^ θ` and essential-sum
witness `P_a ⊆ [0, W L] ∩ ℤ`, there exists `F₀ ⊆ [(1 - ρ) L, L] ∩ ℤ` disjoint from `A_star2`
avoiding all prefix residues, enforcing `c * L ^ θ ≤ #((A_star2 ∪ F₀) \ A₀) ≤ C₁ * L ^ θ`, and
preserving disjointness from `P_a` across all positive-multiplicity sumsets of `F₀` as well as
essential representations in `P_a`. -/
theorem lem37_tail_padding {h b : ℕ} {θ ρ R σ ζ η q₀ Cstar : ℝ}
    (hh : 2 ≤ h) (hθ_lo : 1 / (h : ℝ) < θ) (hθ_hi : θ ≤ 1 / ((h - 1 : ℕ) : ℝ))
    (hbounds : FixedParamBounds h b ρ R σ ζ η q₀ Cstar)
    {C₀ c₂ : ℝ} (hC₀ : 0 < C₀) (hc₂ : 0 < c₂) :
    ∃ L₀ > (0 : ℝ), ∃ c > (0 : ℝ), ∃ C₁ > (0 : ℝ), c ≤ c₂ ∧ ∀ L : ℝ, L₀ ≤ L →
      let T : ℕ := ⌊σ * L ^ (((h - 1 : ℕ) : ℝ) * θ)⌋₊
      ∀ (N : ℕ) (e q : ℕ → ℕ) (A₀ : Finset ℕ),
        1 ≤ N → (∀ a ∈ A₀, (a : ℝ) ≤ L / R) → (primeProd q 1 : ℝ) ≤ η * (T : ℝ) →
        PrimeGrowthSeq h q₀ Cstar N q →
        let k : ℕ := maxProdIndex N q (η * (T : ℝ))
        ∀ (A_star2 P_a : Finset ℤ),
          toIntFinset A₀ ⊆ A_star2 →
          A_star2 \ toIntFinset A₀ ⊆ intInterval (paramDelta R * L) L →
          (#(A_star2 \ toIntFinset A₀) : ℝ) ≤ C₀ * L ^ θ →
          P_a ⊆ intInterval 0 (paramW ρ * L) →
          ∃ F₀ : Finset ℤ,
            (F₀ ⊆ intInterval ((1 - ρ) * L) L ∧ F₀ ⊆ intInterval (paramDelta R * L) L) ∧
            (Disjoint F₀ A_star2 ∧ Disjoint F₀ (toIntFinset A₀)) ∧
            (∀ x ∈ F₀, AvoidsPrefixResidues N k e q L x) ∧
            (c * L ^ θ ≤ (#((A_star2 ∪ F₀) \ toIntFinset A₀) : ℝ) ∧
              (#((A_star2 ∪ F₀) \ toIntFinset A₀) : ℝ) ≤ C₁ * L ^ θ) ∧
            (∀ s ∈ Finset.Icc 1 h, Disjoint P_a (s • F₀ + (h - s) • (A_star2 ∪ F₀))) ∧
            ∀ a₀ : ℤ, P_a ⊆ h • A_star2 \ h • (A_star2.erase a₀) →
              P_a ⊆ h • (A_star2 ∪ F₀) \ h • ((A_star2 ∪ F₀).erase a₀) := by
  classical
  obtain ⟨hρ_pos, _, _, _, _, hδ_pos, _, hδ_lt, h1R_lt, hW_lt, hσ_pos, hσ_lt, _, _,
    hη_lt, hq₀_8000, _, _, _⟩ := fixed_param_step_facts hh hbounds
  have hθ_pos : 0 < θ := lt_trans (div_pos one_pos (by positivity)) hθ_lo
  have hθ_le_one : θ ≤ 1 := by
    have hp_ge1 : (1 : ℝ) ≤ ((h - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ h - 1)
    exact hθ_hi.trans (div_le_one_of_le₀ hp_ge1 (by positivity))
  let c : ℝ := min c₂ (ρ / 8)
  have hc_pos : 0 < c := lt_min hc₂ (by positivity)
  have hc_le_c₂ : c ≤ c₂ := min_le_left _ _
  have hc_le_ρ8 : c ≤ ρ / 8 := min_le_right _ _
  let C₁ : ℝ := C₀ + c + 1
  have hC₁_pos : 0 < C₁ := by positivity
  let L_log : ℝ := (8 * Real.sqrt (2 / ((h : ℝ) * Real.log 2)) / ρ) ^ 2
  let L₀ : ℝ := max (max 1 (16 / ρ)) L_log
  have hL₀_pos : 0 < L₀ := lt_of_lt_of_le zero_lt_one
    ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨L₀, hL₀_pos, c, hc_pos, C₁, hC₁_pos, hc_le_c₂, fun L hL ↦ ?_⟩
  have hL1 : 1 ≤ L := ((le_max_left _ _).trans (le_max_left _ _)).trans hL
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  have hL_lin : 16 / ρ ≤ L := ((le_max_right _ _).trans (le_max_left _ _)).trans hL
  have hL_log : L_log ≤ L := (le_max_right _ _).trans hL
  intro T N e q A₀ hN hA₀ hQ1 hq k A_star2 P_a hA₀_sub hA_sdiff hM_ub hPa_sub
  obtain ⟨hk1, hkN, hk_bound, _, _⟩ := maxProdIndex_spec hN hQ1
  obtain ⟨_, hηT_le_L⟩ := floor_T_and_eta_le_L hh hθ_hi hσ_pos hσ_lt hη_lt hL1
  have hkL : (primeProd q k : ℝ) ≤ L := hk_bound.trans hηT_le_L
  obtain ⟨calF, hcalF_sub, hF_sub_δ, hF_disj_A₀, hcalF_avoid, hcalF_card⟩ :=
    tail_sifted_exists hh hρ_pos hq₀_8000 hδ_lt h1R_lt hk1 hkN hq hkL hA₀ hL1 hL_lin hL_log
  let M_L : ℕ := #(A_star2 \ toIntFinset A₀)
  let target : ℕ := ⌈c * L ^ θ⌉₊
  have hrpow_ge1 : 1 ≤ L ^ θ := Real.one_le_rpow hL1 hθ_pos.le
  have hrpow_le_L : L ^ θ ≤ L := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hL1 hθ_le_one
  by_cases hM_case : target ≤ M_L
  · refine ⟨∅, ⟨Finset.empty_subset _, Finset.empty_subset _⟩,
      ⟨Finset.disjoint_empty_left _, Finset.disjoint_empty_left _⟩,
      fun _ hx ↦ False.elim (Finset.notMem_empty _ hx), ?_,
      tail_padding_sumset_disjoint hρ_pos hL_pos hδ_pos hW_lt hA_sdiff hPa_sub
        (Finset.empty_subset _)⟩
    rw [Finset.union_empty]
    have hlo : c * L ^ θ ≤ (M_L : ℝ) :=
      (Nat.le_ceil (c * L ^ θ)).trans (by exact_mod_cast hM_case)
    have hhi : (M_L : ℝ) ≤ C₁ * L ^ θ := by
      have hnonneg : 0 ≤ (c + 1) * L ^ θ := by positivity
      dsimp [C₁]; linarith [hM_ub]
    exact ⟨hlo, hhi⟩
  · have hM_lt : M_L < target := Nat.lt_of_not_ge hM_case
    have hcalF_cov : calF ⊆ calF \ A_star2 ∪ (A_star2 \ toIntFinset A₀) := fun x hx ↦ by
      by_cases hxA : x ∈ A_star2
      · exact Finset.mem_union_right _
          (Finset.mem_sdiff.mpr ⟨hxA, Finset.disjoint_left.mp hF_disj_A₀ (hcalF_sub hx)⟩)
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxA⟩)
    have hcalF_le_sum : #calF ≤ #(calF \ A_star2) + M_L :=
      (Finset.card_le_card hcalF_cov).trans (Finset.card_union_le _ _)
    have htarget_le_calF : target ≤ #calF := by
      have hceil_lt : (target : ℝ) ≤ c * L ^ θ + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      have hcLθ_le : c * L ^ θ ≤ ρ / 8 * L :=
        (mul_le_mul_of_nonneg_right hc_le_ρ8 (by positivity)).trans
          (mul_le_mul_of_nonneg_left hrpow_le_L (by positivity))
      have hmul := (div_le_iff₀ hρ_pos).mp hL_lin
      exact Nat.cast_le.mp (by linarith : (target : ℝ) ≤ (#calF : ℝ))
    obtain ⟨F₀, hF₀_sub_sdiff, hF₀_card⟩ :=
      Finset.exists_subset_card_eq (by omega : target - M_L ≤ #(calF \ A_star2))
    have hF₀_calF : F₀ ⊆ calF := hF₀_sub_sdiff.trans Finset.sdiff_subset
    have hF₀_F : F₀ ⊆ intInterval ((1 - ρ) * L) L := hF₀_calF.trans hcalF_sub
    have hF₀_disj_A : Disjoint F₀ A_star2 := (Finset.subset_sdiff.mp hF₀_sub_sdiff).2
    have hF₀_disj_A₀ : Disjoint F₀ (toIntFinset A₀) := hF₀_disj_A.mono_right hA₀_sub
    have hsdiff_eq : (A_star2 ∪ F₀) \ toIntFinset A₀ = (A_star2 \ toIntFinset A₀) ∪ F₀ := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
      refine ⟨fun ⟨hxU, hx0⟩ ↦ hxU.imp (fun hA ↦ ⟨hA, hx0⟩) id, ?_⟩
      rintro (⟨hxA, hx0⟩ | hxF)
      · exact ⟨Or.inl hxA, hx0⟩
      · exact ⟨Or.inr hxF, Finset.disjoint_left.mp hF₀_disj_A₀ hxF⟩
    have hdisj_parts : Disjoint (A_star2 \ toIntFinset A₀) F₀ :=
      (hF₀_disj_A.mono_right Finset.sdiff_subset).symm
    have hcard_union : #((A_star2 ∪ F₀) \ toIntFinset A₀) = target := by
      rw [hsdiff_eq, Finset.card_union_of_disjoint hdisj_parts, hF₀_card]
      change M_L + (target - M_L) = target; omega
    refine ⟨F₀, ⟨hF₀_F, hF₀_F.trans hF_sub_δ⟩, ⟨hF₀_disj_A, hF₀_disj_A₀⟩,
      fun x hx ↦ hcalF_avoid x (hF₀_calF hx), ?_,
      tail_padding_sumset_disjoint hρ_pos hL_pos hδ_pos hW_lt hA_sdiff hPa_sub hF₀_F⟩
    rw [hcard_union]
    have hlo : c * L ^ θ ≤ (target : ℝ) := Nat.le_ceil (c * L ^ θ)
    have hhi : (target : ℝ) ≤ C₁ * L ^ θ := by
      have hceil_le : (target : ℝ) ≤ c * L ^ θ + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      have hC₀_term : 0 ≤ C₀ * L ^ θ := mul_nonneg hC₀.le (by positivity)
      dsimp [C₁]; linarith
    exact ⟨hlo, hhi⟩

end Papers.arxiv_2609_38865

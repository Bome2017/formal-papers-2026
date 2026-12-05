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

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Basic
public import Papers.arxiv_2609_38865.BlockParameters
public import Papers.arxiv_2609_38865.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Pointwise.Finset.BigOperators
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2609_38865.ExteriorSet
import Papers.arxiv_2609_38865.HigherOrderStep
import Papers.arxiv_2609_38865.OffCongruenceStep
import Papers.arxiv_2609_38865.OrderTwoStep
import Papers.arxiv_2609_38865.WindowDecomposition

/-!
# Inductive Single-Stage Basis Extension (`lem37`)

This module formalizes Lemma 3.7 of Shi-Qiang Chen's preprint `arXiv:2609.38865` under standard
Lean axioms, assembling the five single-stage sub-constructions into the complete inductive step
producing `A₁ ⊇ A₀` and the essential representation set `P_a`:

1. **Exterior sumset cover (`lem34`)**: covers `[λ L, μ L] \ J` via `h • E_L` while preventing
   mixed representations on `K ∩ (t + q_j ℤ)`.
2. **Isolated interior subwindow decomposition (`lem35`)**: produces nested subwindows
   `J₁ ⊆ J₀ ⊆ K` together with `V ⊆ B_C(L)` and `U_i ⊆ B_{O_i}(L)` covering
   `(J \ J₀) ∩ (t + q_j ℤ)` while keeping `J₁` disjoint from `V + ∑_i U_i`.
3. **Off-congruence window cover (`lem37_off_congruence`)**: covers `J \ (t + q_j ℤ)` via
   `D_o + ∑_i H_o i`.
4. **Target congruence covering and essential representations (`lem37_higher_order` for `h ≥ 3`,
   `lem36` for `h = 2`)**: covers `J₀ ∩ (t + q_j ℤ)` while producing `P_a ⊆ J₁` of size at least
   `c_P * (T / q_j)` whose `h`-fold representations all require `e_j`.
5. **Upper-tail sifted padding (`lem37_tail_padding`)**: adjoins a prefix-residue-avoiding subset
   `F₀ ⊆ [(1 - ρ) L, L] ∩ ℤ` achieving the two-sided growth bound
   `c * L ^ θ ≤ #(A₁ \ A₀) ≤ C₁ * L ^ θ` without disturbing essential representations in `P_a`,
   followed by transfer from `Finset ℤ` to `Finset ℕ`.

## Main declarations

* `Papers.arxiv_2609_38865.lem37`: complete single-stage inductive step (Lemma 3.7, equations
  `(3.63)`–`(3.68)`), valid for all orders `h ≥ 2` and exponents `1 / h < θ ≤ 1 / (h - 1)`.

## Source correspondence

Corresponds to `Chen20260930.tex`, Section 3, Lemma 3.7
(, lines 3797–4493, equations –).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_38865

open scoped Finset Pointwise

/-! ### 1. Pointwise Sumset Inclusion and `Finset ℤ` → `Finset ℕ` Transfer Helpers -/

private lemma nsmul_subset_nsmul_finset {M : Type*} [DecidableEq M] [AddCommMonoid M]
    {S T : Finset M} (hST : S ⊆ T) : ∀ m : ℕ, m • S ⊆ m • T
  | 0 => by rw [zero_nsmul, zero_nsmul]
  | m + 1 => by
    rw [succ_nsmul, succ_nsmul]
    exact Finset.add_subset_add (nsmul_subset_nsmul_finset hST m) hST

private lemma sum_fin_subset_nsmul_finset {p : ℕ} {A : Finset ℤ} {F : Fin p → Finset ℤ}
    (hF : ∀ i : Fin p, F i ⊆ A) : ∑ i : Fin p, F i ⊆ p • A := by
  classical
  have hsub : ∀ s : Finset (Fin p), ∑ i ∈ s, F i ⊆ #s • A := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · simp
    · intro a s has ih
      rw [Finset.sum_insert has, Finset.card_insert_of_notMem has, succ_nsmul']
      exact Finset.add_subset_add (hF a) ih
  simpa using hsub Finset.univ

private lemma add_sum_fin_subset_nsmul_finset {h : ℕ} (hh : 1 ≤ h) {A B : Finset ℤ}
    {F : Fin (h - 1) → Finset ℤ} (hB : B ⊆ A) (hF : ∀ i : Fin (h - 1), F i ⊆ A) :
    B + ∑ i : Fin (h - 1), F i ⊆ h • A := by
  have h1 : B + ∑ i : Fin (h - 1), F i ⊆ A + (h - 1) • A :=
    Finset.add_subset_add hB (sum_fin_subset_nsmul_finset hF)
  rwa [← succ_nsmul', Nat.sub_add_cancel hh] at h1

private lemma two_sum_subset_two_nsmul {A X Y : Finset ℤ} (hX : X ⊆ A) (hY : Y ⊆ A) :
    X + Y ⊆ 2 • A := by
  rw [two_nsmul]
  exact Finset.add_subset_add hX hY

private lemma toIntFinset_erase (S : Finset ℕ) (a : ℕ) :
    toIntFinset (S.erase a) = (toIntFinset S).erase (a : ℤ) := by
  classical
  ext z
  simp only [mem_toIntFinset, Finset.mem_erase]
  constructor
  · rintro ⟨n, ⟨hna, hnS⟩, rfl⟩
    exact ⟨Nat.cast_injective.ne hna, n, hnS, rfl⟩
  · rintro ⟨hza, n, hnS, rfl⟩
    exact ⟨n, ⟨fun hna ↦ hza (congrArg Nat.cast hna), hnS⟩, rfl⟩

private lemma toIntFinset_subset_iff {S₁ S₂ : Finset ℕ} :
    toIntFinset S₁ ⊆ toIntFinset S₂ ↔ S₁ ⊆ S₂ := by
  constructor
  · intro h n hn
    have hz : (n : ℤ) ∈ toIntFinset S₂ := h (mem_toIntFinset.mpr ⟨n, hn, rfl⟩)
    obtain ⟨m, hm, hmn⟩ := mem_toIntFinset.mp hz
    exact Nat.cast_injective hmn ▸ hm
  · intro h z hz
    obtain ⟨n, hn, rfl⟩ := mem_toIntFinset.mp hz
    exact mem_toIntFinset.mpr ⟨n, h hn, rfl⟩

private lemma windowK_subset_zero_paramW {ρ L : ℝ} (hρ : 0 < ρ) (hρ_lt : ρ < 1 / 4)
    (hL : 0 ≤ L) : windowK ρ L ⊆ intInterval 0 (paramW ρ * L) := by
  rw [windowK_def, paramW_def, blockOmega_def, paramEps_def]
  exact intInterval_subset_intInterval
    (mul_nonneg (by linarith) hL)
    (mul_le_mul_of_nonneg_right (by linarith) hL)

private lemma rho_lt_quarter_of_bounds {h b : ℕ} {ρ R σ ζ η q₀ Cstar : ℝ}
    (hh : 2 ≤ h) (hbounds : FixedParamBounds h b ρ R σ ζ η q₀ Cstar) : ρ < 1 / 4 := by
  have hfb := fixedParamBounds_iff.mp hbounds
  have hρ_pos : 0 < ρ := hfb.2.1
  have hh_real : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hp_real : (1 : ℝ) ≤ ((h - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ h - 1)
  have hdenom : (400 : ℝ) ≤ 100 * (h : ℝ) ^ 2 * ((h - 1 : ℕ) : ℝ) := by nlinarith
  have hmul := (lt_div_iff₀' (by linarith)).mp (lt_min_iff.mp hfb.2.2.1).2
  have := mul_le_mul_of_nonneg_right hdenom hρ_pos.le
  rw [blockOmega_def] at hmul
  linarith

private lemma natFloor_bounds_of_two_le {h : ℕ} {θ σ L : ℝ}
    (hh : 2 ≤ h) (hθ_pos : 0 < θ) (hσ_pos : 0 < σ) (hL1 : 1 ≤ L)
    (hL_thr : (2 / σ) ^ (1 / (((h - 1 : ℕ) : ℝ) * θ)) ≤ L) :
    (σ / 2) * L ^ (((h - 1 : ℕ) : ℝ) * θ) ≤ (⌊σ * L ^ (((h - 1 : ℕ) : ℝ) * θ)⌋₊ : ℝ) ∧
      (⌊σ * L ^ (((h - 1 : ℕ) : ℝ) * θ)⌋₊ : ℝ) ≤ σ * L ^ (((h - 1 : ℕ) : ℝ) * θ) ∧
      0 < (⌊σ * L ^ (((h - 1 : ℕ) : ℝ) * θ)⌋₊ : ℝ) := by
  let κ : ℝ := ((h - 1 : ℕ) : ℝ) * θ
  have hp_pos : (0 : ℝ) < ((h - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < h - 1)
  have hκ_pos : 0 < κ := mul_pos hp_pos hθ_pos
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  have hpow_pos : 0 < L ^ κ := Real.rpow_pos_of_pos hL_pos κ
  have h2_le : 2 ≤ σ * L ^ κ := by
    have h1 : ((2 / σ) ^ (1 / κ)) ^ κ ≤ L ^ κ :=
      Real.rpow_le_rpow (by positivity) hL_thr hκ_pos.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hκ_pos.ne', Real.rpow_one] at h1
    have h2 := (div_le_iff₀ hσ_pos).mp h1
    linarith
  have hT_ub : (⌊σ * L ^ κ⌋₊ : ℝ) ≤ σ * L ^ κ := Nat.floor_le (by positivity)
  have hT_lt : σ * L ^ κ < (⌊σ * L ^ κ⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (σ * L ^ κ)
  have hT_lb : (σ / 2) * L ^ κ ≤ (⌊σ * L ^ κ⌋₊ : ℝ) := by linarith
  exact ⟨hT_lb, hT_ub, lt_of_lt_of_le (by positivity) hT_lb⟩

private lemma transfer_step_output {h j N k T qj : ℕ} {θ ρ R L c C₁ : ℝ} {e q : ℕ → ℕ}
    {A₀ : Finset ℕ} {A₁_Z P_a_Z : Finset ℤ}
    (hbounds_R : 1 < R) (hL_pos : 0 < L)
    (hA₀_le : ∀ a ∈ A₀, (a : ℝ) ≤ L / R)
    (hA₀_sub : toIntFinset A₀ ⊆ A₁_Z)
    (hdiff_sub : A₁_Z \ toIntFinset A₀ ⊆ intInterval (paramDelta R * L) L)
    (hcard_lo : c * L ^ θ ≤ (#(A₁_Z \ toIntFinset A₀) : ℝ))
    (hcard_hi : (#(A₁_Z \ toIntFinset A₀) : ℝ) ≤ C₁ * L ^ θ)
    (hcov : intInterval (paramLambda h R * L) (paramMu h * L) ⊆ h • A₁_Z)
    (hav : ∀ x ∈ A₁_Z \ toIntFinset A₀, AvoidsPrefixResidues N k e q L x)
    (hPa_W : P_a_Z ⊆ intInterval 0 (paramW ρ * L))
    (hPa_ess : P_a_Z ⊆ h • A₁_Z \ h • (A₁_Z.erase (e j : ℤ)))
    (hPa_card : c * ((T : ℝ) / (qj : ℝ)) ≤ (#P_a_Z : ℝ)) :
    A₀ ⊆ toNatFinset A₁_Z ∧
    (∀ x ∈ toNatFinset A₁_Z, (x : ℝ) ≤ L) ∧
    (∀ x ∈ toNatFinset A₁_Z \ A₀, paramDelta R * L ≤ (x : ℝ) ∧ (x : ℝ) ≤ L) ∧
    (c * L ^ θ ≤ (#(toNatFinset A₁_Z \ A₀) : ℝ) ∧
      (#(toNatFinset A₁_Z \ A₀) : ℝ) ≤ C₁ * L ^ θ) ∧
    intInterval (paramLambda h R * L) (paramMu h * L) ⊆
      toIntFinset (h • toNatFinset A₁_Z) ∧
    (∀ x ∈ toNatFinset A₁_Z \ A₀, AvoidsPrefixResidues N k e q L (x : ℤ)) ∧
    (∀ n ∈ toNatFinset P_a_Z, (n : ℝ) ≤ paramW ρ * L) ∧
    toNatFinset P_a_Z ⊆ h • toNatFinset A₁_Z \ h • ((toNatFinset A₁_Z).erase (e j)) ∧
    c * ((T : ℝ) / (qj : ℝ)) ≤ (#(toNatFinset P_a_Z) : ℝ) := by
  let A₁ : Finset ℕ := toNatFinset A₁_Z
  let P_a : Finset ℕ := toNatFinset P_a_Z
  have hδ_pos : 0 < paramDelta R := by rw [paramDelta_def]; positivity
  have hA₁_nn : ∀ z ∈ A₁_Z, 0 ≤ z := fun z hz ↦ by
    by_cases hz0 : z ∈ toIntFinset A₀
    · exact toIntFinset_nonneg A₀ z hz0
    · exact intInterval_nonneg (mul_nonneg hδ_pos.le hL_pos.le) z
        (hdiff_sub (Finset.mem_sdiff.mpr ⟨hz, hz0⟩))
  have hPa_nn : ∀ z ∈ P_a_Z, 0 ≤ z := fun z hz ↦
    intInterval_nonneg le_rfl z (hPa_W hz)
  have hA₁_round : toIntFinset A₁ = A₁_Z := toIntFinset_toNatFinset_of_nonneg hA₁_nn
  have hPa_round : toIntFinset P_a = P_a_Z := toIntFinset_toNatFinset_of_nonneg hPa_nn
  have hdiff_eq : toIntFinset (A₁ \ A₀) = A₁_Z \ toIntFinset A₀ := by
    rw [toIntFinset_sdiff, hA₁_round]
  have hcard_diff : #(A₁ \ A₀) = #(A₁_Z \ toIntFinset A₀) := by
    rw [← card_toIntFinset (A₁ \ A₀), hdiff_eq]
  have hA₀_sub_A₁ : A₀ ⊆ A₁ := by
    rw [← toIntFinset_subset_iff, hA₁_round]; exact hA₀_sub
  refine ⟨hA₀_sub_A₁, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    by_cases hx0 : x ∈ A₀
    · exact (hA₀_le x hx0).trans (div_le_self hL_pos.le hbounds_R.le)
    · have hxz : (x : ℤ) ∈ A₁_Z \ toIntFinset A₀ := by
        rw [← hdiff_eq]; exact mem_toIntFinset.mpr ⟨x, Finset.mem_sdiff.mpr ⟨hx, hx0⟩, rfl⟩
      exact (mem_intInterval.mp (hdiff_sub hxz)).2
  · intro x hx
    have hxz : (x : ℤ) ∈ A₁_Z \ toIntFinset A₀ := by
      rw [← hdiff_eq]; exact mem_toIntFinset.mpr ⟨x, hx, rfl⟩
    exact mem_intInterval.mp (hdiff_sub hxz)
  · change c * L ^ θ ≤ (#(A₁ \ A₀) : ℝ) ∧ (#(A₁ \ A₀) : ℝ) ≤ C₁ * L ^ θ
    rw [hcard_diff]; exact ⟨hcard_lo, hcard_hi⟩
  · change intInterval (paramLambda h R * L) (paramMu h * L) ⊆ toIntFinset (h • A₁)
    rwa [toIntFinset_nsmul, hA₁_round]
  · intro x hx
    have hxz : (x : ℤ) ∈ A₁_Z \ toIntFinset A₀ := by
      rw [← hdiff_eq]; exact mem_toIntFinset.mpr ⟨x, hx, rfl⟩
    exact hav (x : ℤ) hxz
  · intro n hn
    have hnz : (n : ℤ) ∈ P_a_Z := by rw [← hPa_round]; exact mem_toIntFinset.mpr ⟨n, hn, rfl⟩
    exact (mem_intInterval.mp (hPa_W hnz)).2
  · change P_a ⊆ h • A₁ \ h • (A₁.erase (e j))
    rw [← toIntFinset_subset_iff, hPa_round, toIntFinset_sdiff, toIntFinset_nsmul,
      toIntFinset_nsmul, toIntFinset_erase, hA₁_round]
    exact hPa_ess
  · change c * ((T : ℝ) / (qj : ℝ)) ≤ (#P_a : ℝ)
    rwa [card_toNatFinset_of_nonneg hPa_nn]

/-! ### 2. Order-Two Case (`h = 2`) and Higher-Order Case (`3 ≤ h`) -/

private lemma lem37_case_two {b : ℕ} {θ ρ R σ ζ η q₀ Cstar : ℝ}
    (hθ_lo : 1 / ((2 : ℕ) : ℝ) < θ) (hθ_hi : θ ≤ 1 / ((2 - 1 : ℕ) : ℝ))
    (hbounds : FixedParamBounds 2 b ρ R σ ζ η q₀ Cstar) :
    ∃ L_star > (0 : ℝ), ∃ c > (0 : ℝ), ∃ C₁ > (0 : ℝ), ∀ L : ℝ, L_star ≤ L →
      let T : ℕ := ⌊σ * L ^ (((2 - 1 : ℕ) : ℝ) * θ)⌋₊
      ∀ (N j : ℕ) (e q : ℕ → ℕ) (A₀ : Finset ℕ),
        1 ≤ N → (∀ a ∈ A₀, (a : ℝ) ≤ L / R) → (primeProd q 1 : ℝ) ≤ η * (T : ℝ) →
        PrimeGrowthSeq 2 q₀ Cstar N q → PairwiseResidueIsolated N e q A₀ →
        let k : ℕ := maxProdIndex N q (η * (T : ℝ))
        j ∈ Finset.Icc 1 k → (e j : ℝ) ≤ ρ * (T : ℝ) / 10 →
        ((q j ^ (2 - 1) : ℕ) : ℝ) ≤ L ^ (((2 : ℕ) : ℝ) * θ - 1) →
        ∃ (A₁ P_a : Finset ℕ),
          A₀ ⊆ A₁ ∧
          (∀ x ∈ A₁, (x : ℝ) ≤ L) ∧
          (∀ x ∈ A₁ \ A₀, paramDelta R * L ≤ (x : ℝ) ∧ (x : ℝ) ≤ L) ∧
          (c * L ^ θ ≤ (#(A₁ \ A₀) : ℝ) ∧ (#(A₁ \ A₀) : ℝ) ≤ C₁ * L ^ θ) ∧
          intInterval (paramLambda 2 R * L) (paramMu 2 * L) ⊆ toIntFinset (2 • A₁) ∧
          (∀ x ∈ A₁ \ A₀, AvoidsPrefixResidues N k e q L (x : ℤ)) ∧
          (∀ n ∈ P_a, (n : ℝ) ≤ paramW ρ * L) ∧
          P_a ⊆ 2 • A₁ \ 2 • (A₁.erase (e j)) ∧
          c * ((T : ℝ) / (q j : ℝ)) ≤ (#P_a : ℝ) := by
  classical
  have hh : 2 ≤ (2 : ℕ) := le_rfl
  have hfb := fixedParamBounds_iff.mp hbounds
  have hder := hbounds.derived_bounds hh
  have hρ_pos : 0 < ρ := hfb.2.1
  have hρ_lt : ρ < 1 / 4 := rho_lt_quarter_of_bounds hh hbounds
  have hσ_pos : 0 < σ := hfb.2.2.2.2.1
  have hR1 : 1 < R := hder.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hθ_lo2 : (1 : ℝ) / 2 < θ := by simpa using hθ_lo
  have hθ_hi2 : θ ≤ 1 := by simpa using hθ_hi
  have hθ_pos : 0 < θ := by linarith
  obtain ⟨L_34, _, C_E, hCE_pos, h34⟩ := lem34 hh hθ_lo hθ_hi hbounds
  obtain ⟨L_35, _, _, _, _, _, C_U, hCU_pos, C_V, hCV_pos, h35⟩ :=
    lem35 hh hθ_lo hθ_hi hbounds
  obtain ⟨L_off, _, C_o, hCo_pos, hoff⟩ := lem37_off_congruence hh hθ_lo hθ_hi hbounds
  obtain ⟨L_36, _, C_D, hCD_pos, c_P, hcP_pos, h36⟩ := lem36 hθ_lo2 hθ_hi2 hbounds
  let C₀ : ℝ := C_E + C_o + C_V + (C_U + C_D) * σ
  have hC₀_pos : 0 < C₀ := by positivity
  obtain ⟨L_pad, _, c, hc_pos, C₁, hC₁_pos, hc_le_cP, hpad⟩ :=
    lem37_tail_padding hh hθ_lo hθ_hi hbounds hC₀_pos hcP_pos
  let L_thr : ℝ := (2 / σ) ^ (1 / (((2 - 1 : ℕ) : ℝ) * θ))
  let L_star : ℝ := max (max (max L_34 L_35) (max L_off L_36)) (max (max L_pad 1) L_thr)
  have hLstar_pos : 0 < L_star :=
    lt_of_lt_of_le zero_lt_one
      (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _))
  refine ⟨L_star, hLstar_pos, c, hc_pos, C₁, hC₁_pos, fun L hL ↦ ?_⟩
  have hL_34 : L_34 ≤ L :=
    (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hL
  have hL_35 : L_35 ≤ L :=
    (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hL
  have hL_off : L_off ≤ L :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hL
  have hL_36 : L_36 ≤ L :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hL
  have hL_pad : L_pad ≤ L :=
    (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hL
  have hL1 : 1 ≤ L :=
    (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hL
  have hL_thr_le : L_thr ≤ L := ((le_max_right _ _).trans (le_max_right _ _)).trans hL
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  intro T N j e q A₀ hN hA₀ hQ1 hq hA₀_iso k hj hej hq_pow
  obtain ⟨_, hT_ub_raw, _⟩ := natFloor_bounds_of_two_le hh hθ_pos hσ_pos hL1 hL_thr_le
  have hpow_eq : σ * L ^ (((2 - 1 : ℕ) : ℝ) * θ) = σ * L ^ θ := by norm_num
  have hT_eq : T = ⌊σ * L ^ θ⌋₊ := by change ⌊σ * L ^ (((2 - 1 : ℕ) : ℝ) * θ)⌋₊ = _; rw [hpow_eq]
  have hT_ub : (T : ℝ) ≤ σ * L ^ θ := by
    change (⌊σ * L ^ (((2 - 1 : ℕ) : ℝ) * θ)⌋₊ : ℝ) ≤ σ * L ^ θ
    rwa [← hpow_eq]
  have hq_pow2 : (q j : ℝ) ≤ L ^ (2 * θ - 1) := by simpa using hq_pow
  let r : ℤ := resR (e j) 2
  let t : ℤ := resT (e j) 2
  have hr_mod : r ≡ (e j : ℤ) + ((2 : ℕ) : ℤ) * (shiftBase 2 : ℤ) [ZMOD (q j : ℤ)] := by
    change resR (e j) 2 ≡ _ [ZMOD _]; rw [resR_def]
  have ht_mod : t ≡ (e j : ℤ) + ((2 - 1 : ℕ) : ℤ) * r [ZMOD (q j : ℤ)] := by
    change resT (e j) 2 ≡ _ [ZMOD _]; rw [resT_def]
  have hr_mod2 : r ≡ (e j : ℤ) + 2 * (shiftBase 2 : ℤ) [ZMOD (q j : ℤ)] := by simpa using hr_mod
  have ht_mod2 : t ≡ (e j : ℤ) + r [ZMOD (q j : ℤ)] := by simpa using ht_mod
  obtain ⟨E_L, hEL_sub, hEL_card, hEL_av, hEL_cov, hEL_sep, _⟩ :=
    h34 L hL_34 N j e q A₀ hN hA₀ hQ1 hq hA₀_iso hj hej hq_pow
  obtain ⟨uJ₀, vJ₀, uJ₁, vJ₁, V, U, hJ_ord, hVU_sub, _, hVU_cov, hJ₁_disj, hVU_av,
    hVU_mod, _, hVU_h2, hJ₀_card, hJ₁_cards⟩ :=
    h35 L hL_35 N j e q A₀ hN hA₀ hQ1 hq hA₀_iso hj hej hq_pow r t hr_mod ht_mod
  obtain ⟨D_o, H_o, hDoHo_sub, hDoHo_card, hDoHo_av, hHo_mod, hDoHo_cov⟩ :=
    hoff L hL_off N j e q A₀ hN hA₀ hQ1 hq hA₀_iso hj hej hq_pow r t hr_mod ht_mod
  let i₀ : Fin (2 - 1) := ⟨0, by decide⟩
  let H_o0 : Finset ℤ := H_o i₀
  let U_0 : Finset ℤ := U i₀
  have hsum_U : ∑ i : Fin (2 - 1), U i = U_0 := Fin.sum_univ_one U
  have hsum_Ho : ∑ i : Fin (2 - 1), H_o i = H_o0 := Fin.sum_univ_one H_o
  have hV_mod2 : ∀ x ∈ V, x ≡ (e j : ℤ) + (shiftBase 2 : ℤ) [ZMOD (q j : ℤ)] := fun x hx ↦ by
    simpa using hVU_mod.1 x hx
  have hU0_mod2 : ∀ x ∈ U_0, x ≡ (e j : ℤ) + (shiftBase 2 : ℤ) [ZMOD (q j : ℤ)] := fun x hx ↦ by
    simpa using hVU_mod.2 i₀ x hx
  have hdisj_U0 : Disjoint (Finset.Icc uJ₁ vJ₁) (V + U_0) := by rwa [← hsum_U]
  have hEL_sep2 := hEL_sep r t hr_mod ht_mod
  have h36_inst := h36 L hL_36
  rw [← hT_eq] at h36_inst
  obtain ⟨D_r, X, Y, P_a_Z, hDr_sub, hX_sub, hY_sub, hDXY_card, hDXY_av, hDXY_cov,
    hPa_sub_J₁, hPa_card_cP, hPa_ess⟩ :=
    h36_inst N j e q A₀ hN hA₀ hQ1 hq hA₀_iso hj hej hq_pow2 r t hr_mod2 ht_mod2
      E_L D_o H_o0 V U_0 uJ₀ vJ₀ uJ₁ vJ₁
      hEL_sub hEL_av hEL_sep2 hDoHo_sub.1 (hDoHo_sub.2 i₀) hDoHo_av.1 (hDoHo_av.2 i₀)
      (hHo_mod i₀) hJ_ord.1 hJ_ord.2.1 hJ_ord.2.2.1 hJ_ord.2.2.2.2
      hVU_sub.1 (hVU_sub.2 i₀) hdisj_U0 hVU_av.1 (hVU_av.2 i₀) hV_mod2 hU0_mod2
      hJ₀_card (hJ₁_cards.2 rfl)
  let A_star2 : Finset ℤ := toIntFinset A₀ ∪ E_L ∪ D_o ∪ H_o0 ∪ V ∪ U_0 ∪ D_r ∪ X ∪ Y
  have hA₀_sub_star : toIntFinset A₀ ⊆ A_star2 := fun x hx ↦ by
    simp only [A_star2, Finset.mem_union]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hx)))))))
  have hBH_sub := hbounds.blockIntInterval_subset_delta_one hh hL_pos.le
    (mem_blockSet.mpr (Or.inl rfl))
  have hBC_sub := (hbounds.blockIntInterval_subset_delta_one hh hL_pos.le
    (mem_blockSet.mpr (Or.inr (Or.inl rfl)))).1
  have hBO_sub := (hbounds.blockIntInterval_subset_delta_one hh hL_pos.le
    (mem_blockSet.mpr (Or.inr (Or.inr ⟨0, by decide, rfl⟩)))).1
  have hdiff_sub : A_star2 \ toIntFinset A₀ ⊆ intInterval (paramDelta R * L) L := by
    intro z hz
    obtain ⟨hz_mem, hz_not⟩ := Finset.mem_sdiff.mp hz
    simp only [A_star2, Finset.mem_union] at hz_mem
    rcases hz_mem with (((((((hz0 | hzE) | hzDo) | hzHo) | hzV) | hzU) | hzDr) | hzX) | hzY
    · exact (hz_not hz0).elim
    · exact hEL_sub hzE
    · exact hBH_sub.2.1 (hDoHo_sub.1 hzDo)
    · exact hBH_sub.1 (hDoHo_sub.2 i₀ hzHo)
    · exact hBC_sub (hVU_sub.1 hzV)
    · exact hBO_sub (hVU_sub.2 i₀ hzU)
    · exact hBH_sub.1 (hDr_sub hzDr)
    · exact hBC_sub (hX_sub hzX)
    · exact hBO_sub (hY_sub hzY)
  have hstar_av : ∀ z ∈ A_star2 \ toIntFinset A₀, AvoidsPrefixResidues N k e q L z := by
    intro z hz
    obtain ⟨hz_mem, hz_not⟩ := Finset.mem_sdiff.mp hz
    simp only [A_star2, Finset.mem_union] at hz_mem
    rcases hz_mem with (((((((hz0 | hzE) | hzDo) | hzHo) | hzV) | hzU) | hzDr) | hzX) | hzY
    · exact (hz_not hz0).elim
    · exact hEL_av z hzE
    · exact hDoHo_av.1 z hzDo
    · exact hDoHo_av.2 i₀ z hzHo
    · exact hVU_av.1 z hzV
    · exact hVU_av.2 i₀ z hzU
    · exact hDXY_av z (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl hzDr))))
    · exact hDXY_av z (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr hzX))))
    · exact hDXY_av z (Finset.mem_union.mpr (Or.inr hzY))
  obtain ⟨_, hkN, _⟩ := maxProdIndex_spec hN hQ1
  obtain ⟨hj1, hjk⟩ := Finset.mem_Icc.mp hj
  have hqj_ge5 : 5 ≤ q j := hq.five_le hh hj1 (hjk.trans hkN)
  have hqj_ge1 : (1 : ℝ) ≤ (q j : ℝ) := by exact_mod_cast (by omega : 1 ≤ q j)
  have hU0_card : (#U_0 : ℝ) ≤ C_U * σ * L ^ θ := by
    have h1 : (#U_0 : ℝ) ≤ C_U * ((T : ℝ) / (q j : ℝ)) := (hVU_h2 rfl).1 i₀
    have h2 : (T : ℝ) / (q j : ℝ) ≤ (T : ℝ) := div_le_self (Nat.cast_nonneg T) hqj_ge1
    have h3 : C_U * ((T : ℝ) / (q j : ℝ)) ≤ C_U * (σ * L ^ θ) :=
      mul_le_mul_of_nonneg_left (h2.trans hT_ub) hCU_pos.le
    linarith
  have hV_card : (#V : ℝ) ≤ C_V * L ^ θ := (hVU_h2 rfl).2.2
  have hDoHo_card2 : ((#D_o + #H_o0 : ℕ) : ℝ) ≤ C_o * L ^ θ := by
    have hsum_c : ∑ i : Fin (2 - 1), #(H_o i) = #H_o0 := Fin.sum_univ_one (fun i ↦ #(H_o i))
    simpa only [hsum_c] using hDoHo_card
  have hDXY_card2 : ((#D_r + #X + #Y : ℕ) : ℝ) ≤ C_D * σ * L ^ θ := by
    have := mul_le_mul_of_nonneg_left hT_ub hCD_pos.le
    linarith
  have hcard_star : (#(A_star2 \ toIntFinset A₀) : ℝ) ≤ C₀ * L ^ θ := by
    let S_new : Finset ℤ := E_L ∪ D_o ∪ H_o0 ∪ V ∪ U_0 ∪ D_r ∪ X ∪ Y
    have hsub_new : A_star2 \ toIntFinset A₀ ⊆ S_new := by
      intro z hz
      obtain ⟨hz_mem, hz_not⟩ := Finset.mem_sdiff.mp hz
      simp only [A_star2, S_new, Finset.mem_union] at hz_mem ⊢
      rcases hz_mem with (((((((hz0 | hzE) | hzDo) | hzHo) | hzV) | hzU) | hzDr) | hzX) | hzY
      · exact (hz_not hz0).elim
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hzE))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hzDo))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hzHo)))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hzV))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr hzU)))
      · exact Or.inl (Or.inl (Or.inr hzDr))
      · exact Or.inl (Or.inr hzX)
      · exact Or.inr hzY
    have hcard_nat : #(A_star2 \ toIntFinset A₀) ≤
        #E_L + (#D_o + #H_o0) + #V + #U_0 + (#D_r + #X + #Y) := by
      calc
        #(A_star2 \ toIntFinset A₀) ≤ #S_new := Finset.card_le_card hsub_new
        _ ≤ #(E_L ∪ D_o ∪ H_o0 ∪ V ∪ U_0 ∪ D_r ∪ X) + #Y := Finset.card_union_le _ _
        _ ≤ #(E_L ∪ D_o ∪ H_o0 ∪ V ∪ U_0 ∪ D_r) + #X + #Y := by
              have := Finset.card_union_le (E_L ∪ D_o ∪ H_o0 ∪ V ∪ U_0 ∪ D_r) X; omega
        _ ≤ #(E_L ∪ D_o ∪ H_o0 ∪ V ∪ U_0) + #D_r + #X + #Y := by
              have := Finset.card_union_le (E_L ∪ D_o ∪ H_o0 ∪ V ∪ U_0) D_r; omega
        _ ≤ #(E_L ∪ D_o ∪ H_o0 ∪ V) + #U_0 + #D_r + #X + #Y := by
              have := Finset.card_union_le (E_L ∪ D_o ∪ H_o0 ∪ V) U_0; omega
        _ ≤ #(E_L ∪ D_o ∪ H_o0) + #V + #U_0 + #D_r + #X + #Y := by
              have := Finset.card_union_le (E_L ∪ D_o ∪ H_o0) V; omega
        _ ≤ #(E_L ∪ D_o) + #H_o0 + #V + #U_0 + #D_r + #X + #Y := by
              have := Finset.card_union_le (E_L ∪ D_o) H_o0; omega
        _ ≤ #E_L + (#D_o + #H_o0) + #V + #U_0 + (#D_r + #X + #Y) := by
              have := Finset.card_union_le E_L D_o; omega
    have hcard_r : (#(A_star2 \ toIntFinset A₀) : ℝ) ≤
        (#E_L : ℝ) + ((#D_o + #H_o0 : ℕ) : ℝ) + (#V : ℝ) + (#U_0 : ℝ) +
          ((#D_r + #X + #Y : ℕ) : ℝ) := by
      exact_mod_cast hcard_nat
    change (#(A_star2 \ toIntFinset A₀) : ℝ) ≤
      (C_E + C_o + C_V + (C_U + C_D) * σ) * L ^ θ
    linarith
  have hPa_W : P_a_Z ⊆ intInterval 0 (paramW ρ * L) :=
    hPa_sub_J₁.trans (hJ_ord.2.2.2.1.trans
      (hJ_ord.2.2.2.2.trans (windowK_subset_zero_paramW hρ_pos hρ_lt hL_pos.le)))
  have hcov_star : intInterval (paramLambda 2 R * L) (paramMu 2 * L) ⊆ 2 • A_star2 := by
    have hEL_sub_s : E_L ⊆ A_star2 := fun x hx ↦ by
      simp only [A_star2, Finset.mem_union]
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx)))))))
    have hDo_sub_s : D_o ⊆ A_star2 := fun x hx ↦ by
      simp only [A_star2, Finset.mem_union]
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx))))))
    have hHo_sub_s : H_o0 ⊆ A_star2 := fun x hx ↦ by
      simp only [A_star2, Finset.mem_union]
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx)))))
    have hV_sub_s : V ⊆ A_star2 := fun x hx ↦ by
      simp only [A_star2, Finset.mem_union]
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx))))
    have hU0_sub_s : U_0 ⊆ A_star2 := fun x hx ↦ by
      simp only [A_star2, Finset.mem_union]
      exact Or.inl (Or.inl (Or.inl (Or.inr hx)))
    have hDr_sub_s : D_r ⊆ A_star2 := fun x hx ↦ by
      simp only [A_star2, Finset.mem_union]
      exact Or.inl (Or.inl (Or.inr hx))
    have hX_sub_s : X ⊆ A_star2 := fun x hx ↦ by
      simp only [A_star2, Finset.mem_union]
      exact Or.inl (Or.inr hx)
    have hY_sub_s : Y ⊆ A_star2 := fun x hx ↦ by
      simp only [A_star2, Finset.mem_union]
      exact Or.inr hx
    have hej_mem_A₀ : e j ∈ A₀ := by
      rw [(pairwiseResidueIsolated_iff.mp hA₀_iso).1]
      exact Finset.mem_image_of_mem e (Finset.mem_Icc.mpr ⟨hj1, hjk.trans hkN⟩)
    have hej_sub_s : ({(e j : ℤ)} : Finset ℤ) ⊆ A_star2 := by
      rw [Finset.singleton_subset_iff]
      exact hA₀_sub_star (mem_toIntFinset.mpr ⟨e j, hej_mem_A₀, rfl⟩)
    intro n hn
    by_cases hnJ : n ∈ windowJ ρ L
    · by_cases hnt : n ≡ t [ZMOD (q j : ℤ)]
      · by_cases hnJ₀ : n ∈ Finset.Icc uJ₀ vJ₀
        · rcases Finset.mem_union.mp (hDXY_cov n hnJ₀ hnt) with h1 | h2
          · exact two_sum_subset_two_nsmul hej_sub_s hDr_sub_s h1
          · exact two_sum_subset_two_nsmul hX_sub_s hY_sub_s h2
        · have hn_VU : n ∈ V + U_0 := by
            rw [← hsum_U]
            exact hVU_cov n (Finset.mem_sdiff.mpr ⟨hnJ, hnJ₀⟩) hnt
          exact two_sum_subset_two_nsmul hV_sub_s hU0_sub_s hn_VU
      · have hn_DoHo : n ∈ D_o + H_o0 := by
          rw [← hsum_Ho]
          exact hDoHo_cov n hnJ hnt
        exact two_sum_subset_two_nsmul hDo_sub_s hHo_sub_s hn_DoHo
    · exact nsmul_subset_nsmul_finset hEL_sub_s 2 (hEL_cov (Finset.mem_sdiff.mpr ⟨hn, hnJ⟩))
  obtain ⟨F₀, hF₀_int, _, hF₀_av, hF₀_cards, _, hF₀_ess⟩ :=
    hpad L hL_pad N e q A₀ hN hA₀ hQ1 hq A_star2 P_a_Z
      hA₀_sub_star hdiff_sub hcard_star hPa_W
  let A₁_Z : Finset ℤ := A_star2 ∪ F₀
  have hA₀_sub_A₁Z : toIntFinset A₀ ⊆ A₁_Z := hA₀_sub_star.trans Finset.subset_union_left
  have hdiff_A₁Z : A₁_Z \ toIntFinset A₀ ⊆ intInterval (paramDelta R * L) L := by
    intro z hz
    obtain ⟨hz_u, hz_not⟩ := Finset.mem_sdiff.mp hz
    rcases Finset.mem_union.mp hz_u with hz_s | hz_f
    · exact hdiff_sub (Finset.mem_sdiff.mpr ⟨hz_s, hz_not⟩)
    · exact hF₀_int.2 hz_f
  have hav_A₁Z : ∀ z ∈ A₁_Z \ toIntFinset A₀, AvoidsPrefixResidues N k e q L z := by
    intro z hz
    obtain ⟨hz_u, hz_not⟩ := Finset.mem_sdiff.mp hz
    rcases Finset.mem_union.mp hz_u with hz_s | hz_f
    · exact hstar_av z (Finset.mem_sdiff.mpr ⟨hz_s, hz_not⟩)
    · exact hF₀_av z hz_f
  have hcov_A₁Z : intInterval (paramLambda 2 R * L) (paramMu 2 * L) ⊆ 2 • A₁_Z :=
    hcov_star.trans (nsmul_subset_nsmul_finset Finset.subset_union_left 2)
  have hPa_ess_A₁Z : P_a_Z ⊆ 2 • A₁_Z \ 2 • (A₁_Z.erase (e j : ℤ)) :=
    hF₀_ess (e j : ℤ) hPa_ess
  have hPa_card_c : c * ((T : ℝ) / (q j : ℝ)) ≤ (#P_a_Z : ℝ) :=
    (mul_le_mul_of_nonneg_right hc_le_cP (by positivity)).trans hPa_card_cP
  exact ⟨toNatFinset A₁_Z, toNatFinset P_a_Z,
    transfer_step_output hR1 hL_pos hA₀ hA₀_sub_A₁Z hdiff_A₁Z
      hF₀_cards.1 hF₀_cards.2 hcov_A₁Z hav_A₁Z hPa_W hPa_ess_A₁Z hPa_card_c⟩

private lemma lem37_case_higher {h b : ℕ} {θ ρ R σ ζ η q₀ Cstar : ℝ}
    (hh3 : 3 ≤ h) (hθ_lo : 1 / (h : ℝ) < θ) (hθ_hi : θ ≤ 1 / ((h - 1 : ℕ) : ℝ))
    (hbounds : FixedParamBounds h b ρ R σ ζ η q₀ Cstar) :
    ∃ L_star > (0 : ℝ), ∃ c > (0 : ℝ), ∃ C₁ > (0 : ℝ), ∀ L : ℝ, L_star ≤ L →
      let T : ℕ := ⌊σ * L ^ (((h - 1 : ℕ) : ℝ) * θ)⌋₊
      ∀ (N j : ℕ) (e q : ℕ → ℕ) (A₀ : Finset ℕ),
        1 ≤ N → (∀ a ∈ A₀, (a : ℝ) ≤ L / R) → (primeProd q 1 : ℝ) ≤ η * (T : ℝ) →
        PrimeGrowthSeq h q₀ Cstar N q → PairwiseResidueIsolated N e q A₀ →
        let k : ℕ := maxProdIndex N q (η * (T : ℝ))
        j ∈ Finset.Icc 1 k → (e j : ℝ) ≤ ρ * (T : ℝ) / 10 →
        ((q j ^ (h - 1) : ℕ) : ℝ) ≤ L ^ ((h : ℝ) * θ - 1) →
        ∃ (A₁ P_a : Finset ℕ),
          A₀ ⊆ A₁ ∧
          (∀ x ∈ A₁, (x : ℝ) ≤ L) ∧
          (∀ x ∈ A₁ \ A₀, paramDelta R * L ≤ (x : ℝ) ∧ (x : ℝ) ≤ L) ∧
          (c * L ^ θ ≤ (#(A₁ \ A₀) : ℝ) ∧ (#(A₁ \ A₀) : ℝ) ≤ C₁ * L ^ θ) ∧
          intInterval (paramLambda h R * L) (paramMu h * L) ⊆ toIntFinset (h • A₁) ∧
          (∀ x ∈ A₁ \ A₀, AvoidsPrefixResidues N k e q L (x : ℤ)) ∧
          (∀ n ∈ P_a, (n : ℝ) ≤ paramW ρ * L) ∧
          P_a ⊆ h • A₁ \ h • (A₁.erase (e j)) ∧
          c * ((T : ℝ) / (q j : ℝ)) ≤ (#P_a : ℝ) := by
  classical
  have hh : 2 ≤ h := by omega
  have hfb := fixedParamBounds_iff.mp hbounds
  have hder := hbounds.derived_bounds hh
  have hρ_pos : 0 < ρ := hfb.2.1
  have hρ_lt : ρ < 1 / 4 := rho_lt_quarter_of_bounds hh hbounds
  have hσ_pos : 0 < σ := hfb.2.2.2.2.1
  have hR1 : 1 < R := hder.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
  have hθ_pos : 0 < θ := lt_trans (div_pos one_pos hh_pos) hθ_lo
  obtain ⟨L_34, _, C_E, hCE_pos, h34⟩ := lem34 hh hθ_lo hθ_hi hbounds
  obtain ⟨L_35, _, _, _, _, _, C_U, hCU_pos, C_V, hCV_pos, h35⟩ :=
    lem35 hh hθ_lo hθ_hi hbounds
  obtain ⟨L_off, _, C_o, hCo_pos, hoff⟩ := lem37_off_congruence hh hθ_lo hθ_hi hbounds
  obtain ⟨L_hi, _, C_D, hCD_pos, c_P, hcP_pos, hhi⟩ :=
    lem37_higher_order hh3 hθ_lo hθ_hi hbounds
  let p_r : ℝ := ((h - 1 : ℕ) : ℝ)
  have hp_pos : 0 < p_r := by
    change (0 : ℝ) < ((h - 1 : ℕ) : ℝ); exact_mod_cast (by omega : 0 < h - 1)
  let C₀ : ℝ := C_E + C_o + (C_U + C_D) * σ ^ (1 / p_r) + C_V * (2 / σ)
  have hC₀_pos : 0 < C₀ := by positivity
  obtain ⟨L_pad, _, c, hc_pos, C₁, hC₁_pos, hc_le_cP, hpad⟩ :=
    lem37_tail_padding hh hθ_lo hθ_hi hbounds hC₀_pos hcP_pos
  let L_thr : ℝ := (2 / σ) ^ (1 / (p_r * θ))
  let L_star : ℝ := max (max (max L_34 L_35) (max L_off L_hi)) (max (max L_pad 1) L_thr)
  have hLstar_pos : 0 < L_star :=
    lt_of_lt_of_le zero_lt_one
      (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _))
  refine ⟨L_star, hLstar_pos, c, hc_pos, C₁, hC₁_pos, fun L hL ↦ ?_⟩
  have hL_34 : L_34 ≤ L :=
    (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hL
  have hL_35 : L_35 ≤ L :=
    (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hL
  have hL_off : L_off ≤ L :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hL
  have hL_hi : L_hi ≤ L :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hL
  have hL_pad : L_pad ≤ L :=
    (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hL
  have hL1 : 1 ≤ L :=
    (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hL
  have hL_thr_le : L_thr ≤ L := ((le_max_right _ _).trans (le_max_right _ _)).trans hL
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  intro T N j e q A₀ hN hA₀ hQ1 hq hA₀_iso k hj hej hq_pow
  obtain ⟨hT_lb_raw, hT_ub_raw, hT_pos_raw⟩ :=
    natFloor_bounds_of_two_le hh hθ_pos hσ_pos hL1 hL_thr_le
  have hT_lb : (σ / 2) * L ^ (p_r * θ) ≤ (T : ℝ) := hT_lb_raw
  have hT_ub : (T : ℝ) ≤ σ * L ^ (p_r * θ) := hT_ub_raw
  have hT_pos : 0 < (T : ℝ) := hT_pos_raw
  let r : ℤ := resR (e j) h
  let t : ℤ := resT (e j) h
  have hr_mod : r ≡ (e j : ℤ) + (h : ℤ) * (shiftBase h : ℤ) [ZMOD (q j : ℤ)] := by
    change resR (e j) h ≡ _ [ZMOD _]; rw [resR_def]
  have ht_mod : t ≡ (e j : ℤ) + ((h - 1 : ℕ) : ℤ) * r [ZMOD (q j : ℤ)] := by
    change resT (e j) h ≡ _ [ZMOD _]; rw [resT_def]
  obtain ⟨E_L, hEL_sub, hEL_card, hEL_av, hEL_cov, hEL_sep, _⟩ :=
    h34 L hL_34 N j e q A₀ hN hA₀ hQ1 hq hA₀_iso hj hej hq_pow
  obtain ⟨uJ₀, vJ₀, uJ₁, vJ₁, V, U, hJ_ord, hVU_sub, _, hVU_cov, hJ₁_disj, hVU_av,
    hVU_mod, hVU_h3, _, hJ₀_card, hJ₁_cards⟩ :=
    h35 L hL_35 N j e q A₀ hN hA₀ hQ1 hq hA₀_iso hj hej hq_pow r t hr_mod ht_mod
  obtain ⟨D_o, H_o, hDoHo_sub, hDoHo_card, hDoHo_av, hHo_mod, hDoHo_cov⟩ :=
    hoff L hL_off N j e q A₀ hN hA₀ hQ1 hq hA₀_iso hj hej hq_pow r t hr_mod ht_mod
  obtain ⟨D, P_a_Z, hD_sub, _, hD_av, hD_card, hD_cov, _, hPa_sub_J₁, hPa_card_cP, hPa_ess⟩ :=
    hhi L hL_hi N j e q A₀ hN hA₀ hQ1 hq hA₀_iso hj hej hq_pow r t hr_mod ht_mod
      E_L D_o V H_o U uJ₀ vJ₀ uJ₁ vJ₁
      hEL_sub hEL_av (hEL_sep r t hr_mod ht_mod)
      hDoHo_sub.1 hDoHo_sub.2 hDoHo_av.1 hDoHo_av.2 hHo_mod
      hJ_ord.1 hJ_ord.2.1 hJ_ord.2.2.1 hJ_ord.2.2.2.2
      hVU_sub.1 hVU_sub.2 hJ₁_disj hVU_av.1 hVU_av.2 hVU_mod.1 hVU_mod.2
      hJ₀_card (hJ₁_cards.1 hh3)
  let A_star2 : Finset ℤ := toIntFinset A₀ ∪ E_L ∪ D_o ∪ Finset.univ.biUnion H_o ∪
    V ∪ Finset.univ.biUnion U ∪ Finset.univ.biUnion D
  have hA₀_sub_star : toIntFinset A₀ ⊆ A_star2 := fun x hx ↦ by
    simp only [A_star2, Finset.mem_union]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hx)))))
  have hBH_sub := hbounds.blockIntInterval_subset_delta_one hh hL_pos.le
    (mem_blockSet.mpr (Or.inl rfl))
  have hBC_sub := (hbounds.blockIntInterval_subset_delta_one hh hL_pos.le
    (mem_blockSet.mpr (Or.inr (Or.inl rfl)))).1
  have hBO_sub : ∀ i : Fin (h - 1),
      blockIntInterval h b ρ L (blockO h b i.val) ⊆ intInterval (paramDelta R * L) L :=
    fun i ↦ (hbounds.blockIntInterval_subset_delta_one hh hL_pos.le
      (mem_blockSet.mpr (Or.inr (Or.inr ⟨i.val, i.isLt, rfl⟩)))).1
  have hdiff_sub : A_star2 \ toIntFinset A₀ ⊆ intInterval (paramDelta R * L) L := by
    intro z hz
    obtain ⟨hz_mem, hz_not⟩ := Finset.mem_sdiff.mp hz
    simp only [A_star2, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and] at hz_mem
    rcases hz_mem with (((((hz0 | hzE) | hzDo) | ⟨i, hzHo⟩) | hzV) | ⟨i, hzU⟩) | ⟨i, hzD⟩
    · exact (hz_not hz0).elim
    · exact hEL_sub hzE
    · exact hBH_sub.2.1 (hDoHo_sub.1 hzDo)
    · exact hBH_sub.1 (hDoHo_sub.2 i hzHo)
    · exact hBC_sub (hVU_sub.1 hzV)
    · exact hBO_sub i (hVU_sub.2 i hzU)
    · exact hBH_sub.1 (hD_sub i hzD)
  have hstar_av : ∀ z ∈ A_star2 \ toIntFinset A₀, AvoidsPrefixResidues N k e q L z := by
    intro z hz
    obtain ⟨hz_mem, hz_not⟩ := Finset.mem_sdiff.mp hz
    simp only [A_star2, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and] at hz_mem
    rcases hz_mem with (((((hz0 | hzE) | hzDo) | ⟨i, hzHo⟩) | hzV) | ⟨i, hzU⟩) | ⟨i, hzD⟩
    · exact (hz_not hz0).elim
    · exact hEL_av z hzE
    · exact hDoHo_av.1 z hzDo
    · exact hDoHo_av.2 i z hzHo
    · exact hVU_av.1 z hzV
    · exact hVU_av.2 i z hzU
    · exact hD_av i z hzD
  have hT_rpow_le : (T : ℝ) ^ (1 / p_r) ≤ σ ^ (1 / p_r) * L ^ θ := by
    calc
      (T : ℝ) ^ (1 / p_r) ≤ (σ * L ^ (p_r * θ)) ^ (1 / p_r) :=
        Real.rpow_le_rpow (Nat.cast_nonneg T) hT_ub (by positivity)
      _ = σ ^ (1 / p_r) * (L ^ (p_r * θ)) ^ (1 / p_r) :=
        Real.mul_rpow hσ_pos.le (by positivity)
      _ = σ ^ (1 / p_r) * L ^ ((p_r * θ) * (1 / p_r)) := by
        rw [← Real.rpow_mul hL_pos.le]
      _ = σ ^ (1 / p_r) * L ^ θ := by
        congr 2; field_simp [hp_pos.ne']
  have hLT_le : L / (T : ℝ) ≤ (2 / σ) * L ^ θ := by
    have h1_sub_le : 1 - p_r * θ ≤ θ := by
      have hmul_gt : 1 < θ * (h : ℝ) := (div_lt_iff₀ hh_pos).mp hθ_lo
      have hp_eq : p_r = (h : ℝ) - 1 := by
        change ((h - 1 : ℕ) : ℝ) = (h : ℝ) - 1
        rw [Nat.cast_sub (by omega : 1 ≤ h), Nat.cast_one]
      rw [hp_eq]; linarith
    calc
      L / (T : ℝ) ≤ L / ((σ / 2) * L ^ (p_r * θ)) :=
        div_le_div_of_nonneg_left hL_pos.le (by positivity) hT_lb
      _ = (2 / σ) * (L / L ^ (p_r * θ)) := by ring
      _ = (2 / σ) * L ^ (1 - p_r * θ) := by
        congr 1
        rw [Real.rpow_sub hL_pos 1 (p_r * θ), Real.rpow_one]
      _ ≤ (2 / σ) * L ^ θ :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL1 h1_sub_le) (by positivity)
  obtain ⟨hU_card_h3, hV_card_h3⟩ := hVU_h3 hh3
  have hU_card_bound : ((∑ i : Fin (h - 1), #(U i) : ℕ) : ℝ) ≤
      C_U * σ ^ (1 / p_r) * L ^ θ := by
    have := mul_le_mul_of_nonneg_left hT_rpow_le hCU_pos.le
    linarith
  have hD_card_bound : ((∑ i : Fin (h - 1), #(D i) : ℕ) : ℝ) ≤
      C_D * σ ^ (1 / p_r) * L ^ θ := by
    have := mul_le_mul_of_nonneg_left hT_rpow_le hCD_pos.le
    linarith
  have hV_card_bound : (#V : ℝ) ≤ C_V * (2 / σ) * L ^ θ := by
    have := mul_le_mul_of_nonneg_left hLT_le hCV_pos.le
    linarith
  have hcard_star : (#(A_star2 \ toIntFinset A₀) : ℝ) ≤ C₀ * L ^ θ := by
    let S_new : Finset ℤ := E_L ∪ D_o ∪ Finset.univ.biUnion H_o ∪
      V ∪ Finset.univ.biUnion U ∪ Finset.univ.biUnion D
    have hsub_new : A_star2 \ toIntFinset A₀ ⊆ S_new := by
      intro z hz
      obtain ⟨hz_mem, hz_not⟩ := Finset.mem_sdiff.mp hz
      simp only [A_star2, S_new, Finset.mem_union] at hz_mem ⊢
      rcases hz_mem with (((((hz0 | hzE) | hzDo) | hzHo) | hzV) | hzU) | hzD
      · exact (hz_not hz0).elim
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hzE))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hzDo))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr hzHo)))
      · exact Or.inl (Or.inl (Or.inr hzV))
      · exact Or.inl (Or.inr hzU)
      · exact Or.inr hzD
    have hbi_Ho : #(Finset.univ.biUnion H_o) ≤ ∑ i : Fin (h - 1), #(H_o i) :=
      Finset.card_biUnion_le
    have hbi_U : #(Finset.univ.biUnion U) ≤ ∑ i : Fin (h - 1), #(U i) :=
      Finset.card_biUnion_le
    have hbi_D : #(Finset.univ.biUnion D) ≤ ∑ i : Fin (h - 1), #(D i) :=
      Finset.card_biUnion_le
    have hcard_nat : #(A_star2 \ toIntFinset A₀) ≤
        #E_L + (#D_o + ∑ i : Fin (h - 1), #(H_o i)) + #V +
          (∑ i : Fin (h - 1), #(U i)) + (∑ i : Fin (h - 1), #(D i)) := by
      calc
        #(A_star2 \ toIntFinset A₀) ≤ #S_new := Finset.card_le_card hsub_new
        _ ≤ #(E_L ∪ D_o ∪ Finset.univ.biUnion H_o ∪ V ∪ Finset.univ.biUnion U) +
              #(Finset.univ.biUnion D) := Finset.card_union_le _ _
        _ ≤ #(E_L ∪ D_o ∪ Finset.univ.biUnion H_o ∪ V) +
              #(Finset.univ.biUnion U) + #(Finset.univ.biUnion D) := by
            have := Finset.card_union_le
              (E_L ∪ D_o ∪ Finset.univ.biUnion H_o ∪ V) (Finset.univ.biUnion U)
            omega
        _ ≤ #(E_L ∪ D_o ∪ Finset.univ.biUnion H_o) + #V +
              #(Finset.univ.biUnion U) + #(Finset.univ.biUnion D) := by
            have := Finset.card_union_le (E_L ∪ D_o ∪ Finset.univ.biUnion H_o) V; omega
        _ ≤ #(E_L ∪ D_o) + #(Finset.univ.biUnion H_o) + #V +
              #(Finset.univ.biUnion U) + #(Finset.univ.biUnion D) := by
            have := Finset.card_union_le (E_L ∪ D_o) (Finset.univ.biUnion H_o); omega
        _ ≤ #E_L + #D_o + #(Finset.univ.biUnion H_o) + #V +
              #(Finset.univ.biUnion U) + #(Finset.univ.biUnion D) := by
            have := Finset.card_union_le E_L D_o; omega
        _ ≤ #E_L + (#D_o + ∑ i : Fin (h - 1), #(H_o i)) + #V +
              (∑ i : Fin (h - 1), #(U i)) + (∑ i : Fin (h - 1), #(D i)) := by omega
    have hcard_r : (#(A_star2 \ toIntFinset A₀) : ℝ) ≤
        (#E_L : ℝ) + ((#D_o + ∑ i : Fin (h - 1), #(H_o i) : ℕ) : ℝ) + (#V : ℝ) +
          ((∑ i : Fin (h - 1), #(U i) : ℕ) : ℝ) +
          ((∑ i : Fin (h - 1), #(D i) : ℕ) : ℝ) := by
      exact_mod_cast hcard_nat
    change (#(A_star2 \ toIntFinset A₀) : ℝ) ≤
      (C_E + C_o + (C_U + C_D) * σ ^ (1 / p_r) + C_V * (2 / σ)) * L ^ θ
    linarith
  have hPa_W : P_a_Z ⊆ intInterval 0 (paramW ρ * L) :=
    hPa_sub_J₁.trans (hJ_ord.2.2.2.1.trans
      (hJ_ord.2.2.2.2.trans (windowK_subset_zero_paramW hρ_pos hρ_lt hL_pos.le)))
  have hcov_star : intInterval (paramLambda h R * L) (paramMu h * L) ⊆ h • A_star2 := by
    have hh1 : 1 ≤ h := by omega
    have hEL_sub_s : E_L ⊆ A_star2 := fun x hx ↦ by
      simp only [A_star2, Finset.mem_union]
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx)))))
    have hDo_sub_s : D_o ⊆ A_star2 := fun x hx ↦ by
      simp only [A_star2, Finset.mem_union]
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx))))
    have hHo_sub_s : ∀ i : Fin (h - 1), H_o i ⊆ A_star2 := fun i x hx ↦ by
      simp only [A_star2, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact Or.inl (Or.inl (Or.inl (Or.inr ⟨i, hx⟩)))
    have hV_sub_s : V ⊆ A_star2 := fun x hx ↦ by
      simp only [A_star2, Finset.mem_union]
      exact Or.inl (Or.inl (Or.inr hx))
    have hU_sub_s : ∀ i : Fin (h - 1), U i ⊆ A_star2 := fun i x hx ↦ by
      simp only [A_star2, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact Or.inl (Or.inr ⟨i, hx⟩)
    have hD_sub_s : ∀ i : Fin (h - 1), D i ⊆ A_star2 := fun i x hx ↦ by
      simp only [A_star2, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact Or.inr ⟨i, hx⟩
    obtain ⟨_, hkN, _⟩ := maxProdIndex_spec hN hQ1
    obtain ⟨hj1, hjk⟩ := Finset.mem_Icc.mp hj
    have hej_mem_A₀ : e j ∈ A₀ := by
      rw [(pairwiseResidueIsolated_iff.mp hA₀_iso).1]
      exact Finset.mem_image_of_mem e (Finset.mem_Icc.mpr ⟨hj1, hjk.trans hkN⟩)
    have hej_sub_s : ({(e j : ℤ)} : Finset ℤ) ⊆ A_star2 := by
      rw [Finset.singleton_subset_iff]
      exact hA₀_sub_star (mem_toIntFinset.mpr ⟨e j, hej_mem_A₀, rfl⟩)
    intro n hn
    by_cases hnJ : n ∈ windowJ ρ L
    · by_cases hnt : n ≡ t [ZMOD (q j : ℤ)]
      · by_cases hnJ₀ : n ∈ Finset.Icc uJ₀ vJ₀
        · exact add_sum_fin_subset_nsmul_finset hh1 hej_sub_s hD_sub_s (hD_cov n hnJ₀ hnt)
        · exact add_sum_fin_subset_nsmul_finset hh1 hV_sub_s hU_sub_s
            (hVU_cov n (Finset.mem_sdiff.mpr ⟨hnJ, hnJ₀⟩) hnt)
      · exact add_sum_fin_subset_nsmul_finset hh1 hDo_sub_s hHo_sub_s (hDoHo_cov n hnJ hnt)
    · exact nsmul_subset_nsmul_finset hEL_sub_s h (hEL_cov (Finset.mem_sdiff.mpr ⟨hn, hnJ⟩))
  obtain ⟨F₀, hF₀_int, _, hF₀_av, hF₀_cards, _, hF₀_ess⟩ :=
    hpad L hL_pad N e q A₀ hN hA₀ hQ1 hq A_star2 P_a_Z
      hA₀_sub_star hdiff_sub hcard_star hPa_W
  let A₁_Z : Finset ℤ := A_star2 ∪ F₀
  have hA₀_sub_A₁Z : toIntFinset A₀ ⊆ A₁_Z := hA₀_sub_star.trans Finset.subset_union_left
  have hdiff_A₁Z : A₁_Z \ toIntFinset A₀ ⊆ intInterval (paramDelta R * L) L := by
    intro z hz
    obtain ⟨hz_u, hz_not⟩ := Finset.mem_sdiff.mp hz
    rcases Finset.mem_union.mp hz_u with hz_s | hz_f
    · exact hdiff_sub (Finset.mem_sdiff.mpr ⟨hz_s, hz_not⟩)
    · exact hF₀_int.2 hz_f
  have hav_A₁Z : ∀ z ∈ A₁_Z \ toIntFinset A₀, AvoidsPrefixResidues N k e q L z := by
    intro z hz
    obtain ⟨hz_u, hz_not⟩ := Finset.mem_sdiff.mp hz
    rcases Finset.mem_union.mp hz_u with hz_s | hz_f
    · exact hstar_av z (Finset.mem_sdiff.mpr ⟨hz_s, hz_not⟩)
    · exact hF₀_av z hz_f
  have hcov_A₁Z : intInterval (paramLambda h R * L) (paramMu h * L) ⊆ h • A₁_Z :=
    hcov_star.trans (nsmul_subset_nsmul_finset Finset.subset_union_left h)
  have hPa_ess_A₁Z : P_a_Z ⊆ h • A₁_Z \ h • (A₁_Z.erase (e j : ℤ)) :=
    hF₀_ess (e j : ℤ) hPa_ess
  have hPa_card_c : c * ((T : ℝ) / (q j : ℝ)) ≤ (#P_a_Z : ℝ) :=
    (mul_le_mul_of_nonneg_right hc_le_cP (by positivity)).trans hPa_card_cP
  exact ⟨toNatFinset A₁_Z, toNatFinset P_a_Z,
    transfer_step_output hR1 hL_pos hA₀ hA₀_sub_A₁Z hdiff_A₁Z
      hF₀_cards.1 hF₀_cards.2 hcov_A₁Z hav_A₁Z hPa_W hPa_ess_A₁Z hPa_card_c⟩

/-! ### 3. Main Single-Stage Basis Extension (`lem37`) -/

/-- Complete single-stage inductive basis extension: given `h ≥ 2`, `1 / h < θ ≤ 1 / (h - 1)`, and
fixed parameters satisfying `FixedParamBounds`, there exist positive constants `L_star, c, C₁`
depending only on `h, θ` and the fixed parameters such that for every `L ≥ L_star` and every
admissible step configuration `(N, j, e, q, A₀)`, there exist finite sets `A₁, P_a : Finset ℕ`
extending `A₀` inside `[0, L]` with `A₁ \ A₀ ⊆ [δ L, L]`,
`c * L ^ θ ≤ #(A₁ \ A₀) ≤ C₁ * L ^ θ`, `[λ L, μ L] ⊆ h • A₁`, prefix-residue avoidance on
`A₁ \ A₀`, `P_a ⊆ [0, W L] ∩ (h • A₁ \ h • (A₁.erase (e j)))`, and `#P_a ≥ c * (T / q_j)`. -/
theorem lem37 {h b : ℕ} {θ ρ R σ ζ η q₀ Cstar : ℝ}
    (hh : 2 ≤ h) (hθ_lo : 1 / (h : ℝ) < θ) (hθ_hi : θ ≤ 1 / ((h - 1 : ℕ) : ℝ))
    (hbounds : FixedParamBounds h b ρ R σ ζ η q₀ Cstar) :
    ∃ L_star > (0 : ℝ), ∃ c > (0 : ℝ), ∃ C₁ > (0 : ℝ), ∀ L : ℝ, L_star ≤ L →
      let T : ℕ := ⌊σ * L ^ (((h - 1 : ℕ) : ℝ) * θ)⌋₊
      ∀ (N j : ℕ) (e q : ℕ → ℕ) (A₀ : Finset ℕ),
        1 ≤ N → (∀ a ∈ A₀, (a : ℝ) ≤ L / R) → (primeProd q 1 : ℝ) ≤ η * (T : ℝ) →
        PrimeGrowthSeq h q₀ Cstar N q → PairwiseResidueIsolated N e q A₀ →
        let k : ℕ := maxProdIndex N q (η * (T : ℝ))
        j ∈ Finset.Icc 1 k → (e j : ℝ) ≤ ρ * (T : ℝ) / 10 →
        ((q j ^ (h - 1) : ℕ) : ℝ) ≤ L ^ ((h : ℝ) * θ - 1) →
        ∃ (A₁ P_a : Finset ℕ),
          A₀ ⊆ A₁ ∧
          (∀ x ∈ A₁, (x : ℝ) ≤ L) ∧
          (∀ x ∈ A₁ \ A₀, paramDelta R * L ≤ (x : ℝ) ∧ (x : ℝ) ≤ L) ∧
          (c * L ^ θ ≤ (#(A₁ \ A₀) : ℝ) ∧ (#(A₁ \ A₀) : ℝ) ≤ C₁ * L ^ θ) ∧
          intInterval (paramLambda h R * L) (paramMu h * L) ⊆ toIntFinset (h • A₁) ∧
          (∀ x ∈ A₁ \ A₀, AvoidsPrefixResidues N k e q L (x : ℤ)) ∧
          (∀ n ∈ P_a, (n : ℝ) ≤ paramW ρ * L) ∧
          P_a ⊆ h • A₁ \ h • (A₁.erase (e j)) ∧
          c * ((T : ℝ) / (q j : ℝ)) ≤ (#P_a : ℝ) := by
  rcases eq_or_lt_of_le hh with rfl | hh3
  · exact lem37_case_two hθ_lo hθ_hi hbounds
  · exact lem37_case_higher hh3 hθ_lo hθ_hi hbounds

end Papers.arxiv_2609_38865

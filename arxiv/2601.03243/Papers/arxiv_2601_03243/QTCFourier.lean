module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Grier, Jackson Morris, Kewen Wu,
   "$\mathsf{QAC}^0$ Contains $\mathsf{TC}^0$ (with Many Copies of the Input)",
   arXiv:2601.03243, https://arxiv.org/abs/2601.03243. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_03243.Defs
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fourier Mass of the Middle Slice for the $\mathsf{QTC}$ Nekomata

Elementary binomial, Walsh orthogonality, pairwise correlation, and Chebyshev block-weight
concentration bounds for the Fourier-transformed middle slice `middleFourierProb m`, supporting
`QTCNekomata.lean` (Corollaries `cor:exact_qtc0` and `cor:qtc0_exact_intro`).

## Main definitions

* `Papers.arxiv_2601_03243.middleFourierProb`: Fourier probability mass on the middle slice.

## Main results

* `Papers.arxiv_2601_03243.centralBinom_div_four_pow_sq_le`: $(C(2m,m)/4^m)^2 \le 1/(2m+1)$.
* `Papers.arxiv_2601_03243.inv_le_centralBinom_div_four_pow`: $1/(2m+1) \le C(2m,m)/4^m$.
* `Papers.arxiv_2601_03243.middleFourierProb_good_ge`: block-weight concentration $\ge 1/12$.
-/

public section

namespace Papers.arxiv_2601_03243

open Cslib Cslib.Quantum Cslib.BitString Finset

/-! ### Central Binomial Bounds and Fourier Mass of the Middle Slice -/

/-- Exact recurrence `(m + 1) * C(2m + 2, m + 1) = 2 * (2m + 1) * C(2m, m)`. -/
private theorem centralBinom_recurrence (m : ℕ) :
    (m + 1) * Nat.choose (2 * (m + 1)) (m + 1) = 2 * (2 * m + 1) * Nat.choose (2 * m) m := by
  have h1 : (2 * m + 2) * Nat.choose (2 * m + 1) m =
      Nat.choose (2 * m + 2) (m + 1) * (m + 1) := by
    simpa [Nat.mul_comm] using Nat.add_one_mul_choose_eq (2 * m + 1) m
  have h2 : (2 * m + 1) * Nat.choose (2 * m) m =
      Nat.choose (2 * m + 1) (m + 1) * (m + 1) := by
    simpa [Nat.mul_comm] using Nat.add_one_mul_choose_eq (2 * m) m
  have hsym : Nat.choose (2 * m + 1) (m + 1) = Nat.choose (2 * m + 1) m := by
    have hsub := Nat.choose_symm (show m ≤ 2 * m + 1 by omega)
    have hdiff : 2 * m + 1 - m = m + 1 := by omega
    rw [hdiff] at hsub
    exact hsub
  rw [hsym] at h2
  have hmul : (m + 1) * (Nat.choose (2 * m + 2) (m + 1) * (m + 1)) =
      (2 * m + 2) * ((2 * m + 1) * Nat.choose (2 * m) m) := by
    rw [← h1, h2]; ring
  have hcancel : (m + 1) * ((m + 1) * Nat.choose (2 * (m + 1)) (m + 1)) =
      (m + 1) * (2 * (2 * m + 1) * Nat.choose (2 * m) m) := by
    have : 2 * (m + 1) = 2 * m + 2 := by ring
    rw [this]; linarith
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos m) hcancel

/-- Elementary upper bound `(C(2m, m) / 4^m)^2 ≤ 1 / (2m + 1)` for all `m : ℕ`. -/
theorem centralBinom_div_four_pow_sq_le (m : ℕ) :
    ((Nat.choose (2 * m) m : ℝ) / (4 : ℝ) ^ m) ^ 2 ≤ 1 / (2 * (m : ℝ) + 1) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have h2m1 : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
    have h2m3 : (0 : ℝ) < 2 * ((m + 1 : ℕ) : ℝ) + 1 := by positivity
    have hrec : ((Nat.choose (2 * (m + 1)) (m + 1) : ℝ) / (4 : ℝ) ^ (m + 1)) =
        ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) * ((Nat.choose (2 * m) m : ℝ) / (4 : ℝ) ^ m) := by
      have hr : ((m + 1 : ℕ) : ℝ) * (Nat.choose (2 * (m + 1)) (m + 1) : ℝ) =
          (2 * (2 * (m : ℝ) + 1)) * (Nat.choose (2 * m) m : ℝ) := by
        exact_mod_cast centralBinom_recurrence m
      have h4 : (4 : ℝ) ^ (m + 1) = 4 * (4 : ℝ) ^ m := by rw [pow_succ]; ring
      rw [h4]
      have h2m2 : (2 * (m : ℝ) + 2) ≠ 0 := by positivity
      have h4m : (4 : ℝ) ^ m ≠ 0 := by positivity
      field_simp [h2m2, h4m]
      push_cast at hr
      linarith
    rw [hrec, mul_pow]
    calc ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) ^ 2 *
          ((Nat.choose (2 * m) m : ℝ) / (4 : ℝ) ^ m) ^ 2
        ≤ ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) ^ 2 * (1 / (2 * (m : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left ih (sq_nonneg _)
      _ = (2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2) ^ 2 := by
          field_simp [h2m1.ne', (show (2 * (m : ℝ) + 2) ≠ 0 by positivity)]
      _ ≤ 1 / (2 * ((m + 1 : ℕ) : ℝ) + 1) := by
          rw [div_le_div_iff₀ (by positivity) h2m3]
          push_cast; nlinarith

/-- Elementary lower bound `1 / (2m + 1) ≤ C(2m, m) / 4^m` for all `m : ℕ`. -/
theorem inv_le_centralBinom_div_four_pow (m : ℕ) :
    1 / (2 * (m : ℝ) + 1) ≤ (Nat.choose (2 * m) m : ℝ) / (4 : ℝ) ^ m := by
  have hsum : ∑ k ∈ Finset.range (2 * m + 1), Nat.choose (2 * m) k = 4 ^ m := by
    rw [Nat.sum_range_choose, show (4 : ℕ) ^ m = (2 ^ 2) ^ m from by norm_num, ← pow_mul]
  have hle : 4 ^ m ≤ (2 * m + 1) * Nat.choose (2 * m) m := by
    rw [← hsum]
    calc ∑ k ∈ Finset.range (2 * m + 1), Nat.choose (2 * m) k
        ≤ ∑ _k ∈ Finset.range (2 * m + 1), Nat.choose (2 * m) m :=
          Finset.sum_le_sum fun k _ => by
            have := Nat.choose_le_middle k (2 * m)
            simpa [Nat.mul_div_cancel_left m (by norm_num : 0 < 2)] using this
      _ = (2 * m + 1) * Nat.choose (2 * m) m := by simp
  have hleR : (4 : ℝ) ^ m ≤ (2 * (m : ℝ) + 1) * (Nat.choose (2 * m) m : ℝ) := by
    exact_mod_cast hle
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- Cardinality of a weight slice on `BitString N`: `#{x | weight x = w} = C(N, w)`. -/
private theorem card_weight_slice (N w : ℕ) :
    #(Finset.univ.filter fun x : BitString N => weight x = w) = Nat.choose N w := by
  calc #(Finset.univ.filter fun x : BitString N => weight x = w)
      = #(Finset.powersetCard w (Finset.univ : Finset (Fin N))) :=
        Finset.card_bij (fun x _ => Finset.univ.filter fun i : Fin N => x i = true)
          (fun x hx => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
            (Finset.mem_filter.mp hx).2⟩)
          (fun x₁ _ x₂ _ h => funext fun i => by
            have := Finset.ext_iff.mp h i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
            cases h1 : x₁ i <;> cases h2 : x₂ i <;> simp_all)
          (fun T hT => ⟨fun i => decide (i ∈ T),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              rw [weight]
              have : (Finset.univ.filter fun i : Fin N => decide (i ∈ T) = true) = T := by
                ext i; simp
              rw [this]; exact (Finset.mem_powersetCard.mp hT).2⟩,
            by ext i; simp⟩)
    _ = (#(Finset.univ : Finset (Fin N))).choose w := Finset.card_powersetCard w _
    _ = Nat.choose N w := by simp

/-- Helper for `#(s \ t) = #s - #t` when `t ⊆ s`. -/
private theorem card_sdiff_eq {α : Type*} [DecidableEq α] {s t : Finset α} (h : t ⊆ s) :
    #(s \ t) = #s - #t := by
  have := Finset.card_sdiff_add_card_eq_card h
  omega

/-- Pairwise correlation identity on the middle slice:
`#{x : BitString (2m) | weight x = m ∧ x u ≠ x v} = 2 * C(2m - 2, m - 1)`. -/
private theorem card_middle_slice_ne_coords {m : ℕ} (hm : 1 ≤ m) {u v : Fin (2 * m)} (huv : u ≠ v) :
    #{x : BitString (2 * m) | weight x = m ∧ x u ≠ x v} = 2 * Nat.choose (2 * m - 2) (m - 1) := by
  let S01 := Finset.univ.filter fun x : BitString (2 * m) =>
    weight x = m ∧ x u = false ∧ x v = true
  let S10 := Finset.univ.filter fun x : BitString (2 * m) =>
    weight x = m ∧ x u = true ∧ x v = false
  have hun : (Finset.univ.filter fun x : BitString (2 * m) => weight x = m ∧ x u ≠ x v) =
      S01 ∪ S10 := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, S01, S10]
    cases x u <;> cases x v <;> simp
  have hdisj : Disjoint S01 S10 := by
    rw [Finset.disjoint_left]; intro x h1 h2
    have a := (Finset.mem_filter.mp h1).2.2.1
    have b := (Finset.mem_filter.mp h2).2.2.1
    rw [a] at b; simp at b
  rw [hun, Finset.card_union_of_disjoint hdisj]
  have hcard_one : ∀ (a b : Fin (2 * m)), a ≠ b →
      #{x : BitString (2 * m) | weight x = m ∧ x a = false ∧ x b = true} =
        Nat.choose (2 * m - 2) (m - 1) := by
    intro a b hab
    let R : Finset (Fin (2 * m)) := Finset.univ \ {a, b}
    have hR : #R = 2 * m - 2 := by
      rw [card_sdiff_eq (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        Finset.card_pair hab]
    rw [← hR, ← Finset.card_powersetCard (m - 1) R]
    refine Finset.card_bij
      (fun x _ => (Finset.univ.filter fun i : Fin (2 * m) => x i = true) \ {b})
      (fun x hx => by
        obtain ⟨hw, ha, hb⟩ := (Finset.mem_filter.mp hx).2
        rw [Finset.mem_powersetCard]
        refine ⟨fun i hi => ?_, ?_⟩
        · rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_singleton] at hi
          simp only [R, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
            true_and, not_or]
          exact ⟨fun hia => by subst hia; rw [ha] at hi; simp at hi, hi.2⟩
        · have hbmem : ({b} : Finset (Fin (2 * m))) ⊆
              Finset.univ.filter (fun i : Fin (2 * m) => x i = true) := by
            intro i hi; rw [Finset.mem_singleton] at hi; subst hi; simp [hb]
          rw [card_sdiff_eq hbmem, Finset.card_singleton]; exact congrArg (· - 1) hw)
      (fun x₁ hx₁ x₂ hx₂ heq => by
        obtain ⟨_, _, hb₁⟩ := (Finset.mem_filter.mp hx₁).2
        obtain ⟨_, _, hb₂⟩ := (Finset.mem_filter.mp hx₂).2
        funext i
        by_cases hib : i = b
        · subst hib; rw [hb₁, hb₂]
        · have hiff : x₁ i = true ↔ x₂ i = true := by
            have := Finset.ext_iff.mp heq i
            simpa [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_singleton, hib] using this
          cases h1 : x₁ i <;> cases h2 : x₂ i <;> simp_all)
      (fun T hT => by
        rw [Finset.mem_powersetCard] at hT
        let x : BitString (2 * m) := fun i => decide (i ∈ T ∨ i = b)
        have ha_not : a ∉ T := fun h => by
          have := hT.1 h; simp [R] at this
        have hb_not : b ∉ T := fun h => by
          have := hT.1 h; simp [R] at this
        refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩, ?_⟩
        · rw [weight]
          have hset : (Finset.univ.filter fun i : Fin (2 * m) => x i = true) = insert b T := by
            ext i; simp [x, or_comm]
          rw [hset, Finset.card_insert_of_notMem hb_not, hT.2]; omega
        · simp [x, ha_not, hab]
        · simp [x]
        · ext i; simp [x, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_singleton]
          by_cases hib : i = b
          · subst hib; simp [hb_not]
          · simp [hib])
  have hS01 : #S01 = Nat.choose (2 * m - 2) (m - 1) := hcard_one u v huv
  have hS10 : #S10 = Nat.choose (2 * m - 2) (m - 1) := by
    have hswap : S10 = Finset.univ.filter fun x : BitString (2 * m) =>
        weight x = m ∧ x v = false ∧ x u = true := by
      ext x; simp only [S10, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    rw [hswap]; exact hcard_one v u huv.symm
  rw [hS01, hS10]; ring

/-- Distribution `p_D(y) = ‖⟨y | D⟩‖^2` of the Fourier-transformed middle slice on `2m` bits:
`p_D(y) = (∑_{|x|=m} (-1)^{x · y})^2 / (4^m * C(2m, m))`. -/
noncomputable def middleFourierProb (m : ℕ) (y : BitString (2 * m)) : ℝ :=
  (∑ x ∈ Finset.univ.filter (fun x : BitString (2 * m) => weight x = m),
      ∏ i : Fin (2 * m), if x i && y i then (-1 : ℝ) else 1) ^ 2 /
    ((4 : ℝ) ^ m * (Nat.choose (2 * m) m : ℝ))

/-- Definitional formula for `middleFourierProb`. -/
theorem middleFourierProb_eq (m : ℕ) (y : BitString (2 * m)) :
    middleFourierProb m y =
      (∑ x ∈ Finset.univ.filter (fun x : BitString (2 * m) => weight x = m),
          ∏ i : Fin (2 * m), if x i && y i then (-1 : ℝ) else 1) ^ 2 /
        ((4 : ℝ) ^ m * (Nat.choose (2 * m) m : ℝ)) := by
  rfl

/-- Helper: `∑_{y : BitString N} ∏_i (-1)^{x_i y_i}` equals `2^N` if `x = 0^N` else `0`. -/
theorem sum_walsh_all {N : ℕ} (x : BitString N) :
    (∑ y : BitString N, ∏ i : Fin N, if x i && y i then (-1 : ℝ) else 1) =
      if x = zeroStr N then (2 : ℝ) ^ N else 0 := by
  have hprod : (∑ y : BitString N, ∏ i : Fin N, if x i && y i then (-1 : ℝ) else 1) =
      ∏ i : Fin N, ∑ b : Bool, if x i && b then (-1 : ℝ) else 1 := by
    rw [Fintype.prod_sum]
  rw [hprod]
  by_cases hx : x = zeroStr N
  · subst hx
    rw [ite_eq_left rfl]
    have heach : ∀ i : Fin N, (∑ b : Bool, if zeroStr N i && b then (-1 : ℝ) else 1) = 2 := by
      intro i; norm_num [Fintype.sum_bool]
    simp_rw [heach]; simp
  · rw [ite_eq_right hx]
    have hex : ∃ i : Fin N, x i = true := by
      by_contra h; push Not at h; apply hx; funext i
      cases hxi : x i with
      | false => simp
      | true => exact absurd hxi (h i)
    obtain ⟨i₀, hi₀⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    norm_num [hi₀, Fintype.sum_bool]

/-- Orthogonality of Walsh characters on `BitString N`. -/
private theorem sum_walsh_mul {N : ℕ} (x₁ x₂ : BitString N) :
    (∑ y : BitString N,
        (∏ i : Fin N, if x₁ i && y i then (-1 : ℝ) else 1) *
        (∏ i : Fin N, if x₂ i && y i then (-1 : ℝ) else 1)) =
      if x₁ = x₂ then (2 : ℝ) ^ N else 0 := by
  have hcomb : ∀ y : BitString N,
      (∏ i : Fin N, if x₁ i && y i then (-1 : ℝ) else 1) *
      (∏ i : Fin N, if x₂ i && y i then (-1 : ℝ) else 1) =
      ∏ i : Fin N, if (x₁ i ^^ x₂ i) && y i then (-1 : ℝ) else 1 := fun y => by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    cases x₁ i <;> cases x₂ i <;> cases y i <;> norm_num
  simp_rw [hcomb]
  rw [sum_walsh_all (fun i => x₁ i ^^ x₂ i)]
  refine if_congr ?_ rfl rfl
  constructor
  · intro h; funext i; have := congrFun h i; cases h1 : x₁ i <;> cases h2 : x₂ i <;> simp_all
  · rintro rfl; funext i; simp

/-- `middleFourierProb m` is a probability distribution on `BitString (2 * m)`. -/
private theorem sum_middleFourierProb (m : ℕ) :
    ∑ y : BitString (2 * m), middleFourierProb m y = 1 := by
  let S := Finset.univ.filter fun x : BitString (2 * m) => weight x = m
  have hScard : #S = Nat.choose (2 * m) m := card_weight_slice (2 * m) m
  have hchoose_pos : (0 : ℝ) < (Nat.choose (2 * m) m : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : m ≤ 2 * m)
  dsimp only [middleFourierProb]
  rw [← Finset.sum_div]
  have hnum : ∑ y : BitString (2 * m),
      (∑ x ∈ S, ∏ i : Fin (2 * m), if x i && y i then (-1 : ℝ) else 1) ^ 2 =
      (4 : ℝ) ^ m * (Nat.choose (2 * m) m : ℝ) := by
    simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ x₁ ∈ S,
        ∑ y : BitString (2 * m), ∑ x₂ ∈ S,
          (∏ i : Fin (2 * m), if x₁ i && y i then (-1 : ℝ) else 1) *
          (∏ i : Fin (2 * m), if x₂ i && y i then (-1 : ℝ) else 1) = (4 : ℝ) ^ m := by
      intro x₁ hx₁
      rw [Finset.sum_comm]
      have h2m : (2 : ℝ) ^ (2 * m) = (4 : ℝ) ^ m := by rw [pow_mul]; norm_num
      simp_rw [sum_walsh_mul, h2m]
      simp [Finset.sum_ite_eq, hx₁]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, hScard, mul_comm]
  rw [hnum, div_self (by positivity)]

/-- Exact pairwise Z-correlation of `middleFourierProb m`: for `m ≥ 1` and `u ≠ v`,
`E[(-1)^{y_u ⊕ y_v}] = m / (2m - 1)`. -/
theorem middleFourierProb_pair_corr {m : ℕ} (hm : 1 ≤ m) {u v : Fin (2 * m)} (huv : u ≠ v) :
    ∑ y : BitString (2 * m),
        middleFourierProb m y * (if y u = y v then (1 : ℝ) else -1) =
      (m : ℝ) / (2 * (m : ℝ) - 1) := by
  let S := Finset.univ.filter fun x : BitString (2 * m) => weight x = m
  let flip (x : BitString (2 * m)) : BitString (2 * m) :=
    fun i => if i = u ∨ i = v then !x i else x i
  have hchoose_pos : (0 : ℝ) < (Nat.choose (2 * m) m : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : m ≤ 2 * m)
  dsimp only [middleFourierProb]
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
  have hnum : ∑ y : BitString (2 * m),
      (∑ x ∈ S, ∏ i : Fin (2 * m), if x i && y i then (-1 : ℝ) else 1) ^ 2 *
        (if y u = y v then (1 : ℝ) else -1) =
      (4 : ℝ) ^ m * (2 * (Nat.choose (2 * m - 2) (m - 1) : ℝ)) := by
    have hflip_prod : ∀ (x y : BitString (2 * m)),
        (∏ i : Fin (2 * m), if x i && y i then (-1 : ℝ) else 1) *
          (if y u = y v then (1 : ℝ) else -1) =
        ∏ i : Fin (2 * m), if flip x i && y i then (-1 : ℝ) else 1 := fun x y => by
      have hfactor : (if y u = y v then (1 : ℝ) else -1) =
          (if y u then (-1 : ℝ) else 1) * (if y v then (-1 : ℝ) else 1) := by
        cases y u <;> cases y v <;> norm_num
      rw [hfactor]
      have hprod_uv : (∏ i : Fin (2 * m),
          if i = u ∨ i = v then (if y i then (-1 : ℝ) else 1) else 1) =
          (if y u then (-1 : ℝ) else 1) * (if y v then (-1 : ℝ) else 1) := by
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
        have hpair : (Finset.univ.filter fun i : Fin (2 * m) => i = u ∨ i = v) = {u, v} := by
          ext i; simp
        rw [hpair, Finset.prod_pair huv]
      rw [← hprod_uv, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      dsimp only [flip]
      by_cases hi : i = u ∨ i = v
      · simp only [hi, ↓reduceIte]; cases x i <;> cases y i <;> norm_num
      · simp [hi]
    have hexpand : ∀ y : BitString (2 * m),
        (∑ x ∈ S, ∏ i : Fin (2 * m), if x i && y i then (-1 : ℝ) else 1) ^ 2 *
          (if y u = y v then (1 : ℝ) else -1) =
        ∑ x₁ ∈ S, ∑ x₂ ∈ S,
          (∏ i : Fin (2 * m), if x₁ i && y i then (-1 : ℝ) else 1) *
          (∏ i : Fin (2 * m), if flip x₂ i && y i then (-1 : ℝ) else 1) := fun y => by
      rw [sq, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x₁ _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x₂ _ => ?_
      rw [mul_assoc, hflip_prod]
    simp_rw [hexpand]
    rw [Finset.sum_comm]
    have hinner : ∀ x₁ ∈ S,
        ∑ y : BitString (2 * m), ∑ x₂ ∈ S,
          (∏ i : Fin (2 * m), if x₁ i && y i then (-1 : ℝ) else 1) *
          (∏ i : Fin (2 * m), if flip x₂ i && y i then (-1 : ℝ) else 1) =
        if x₁ u ≠ x₁ v then (4 : ℝ) ^ m else 0 := by
      intro x₁ hx₁
      rw [Finset.sum_comm]
      have h2m : (2 : ℝ) ^ (2 * m) = (4 : ℝ) ^ m := by rw [pow_mul]; norm_num
      simp_rw [sum_walsh_mul, h2m]
      have hflip_inv : ∀ x, flip (flip x) = x := fun x => funext fun i => by
        dsimp only [flip]; split_ifs <;> simp
      have hiff : ∀ x₂ : BitString (2 * m), x₁ = flip x₂ ↔ x₂ = flip x₁ := fun x₂ =>
        ⟨fun h => by rw [h, hflip_inv], fun h => by rw [h, hflip_inv]⟩
      simp_rw [if_congr (hiff _) rfl rfl]
      rw [Finset.sum_ite_eq' S (flip x₁)]
      refine if_congr ?_ rfl rfl
      have hwt1 : weight x₁ = m := (Finset.mem_filter.mp hx₁).2
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      have hwt_flip : weight (flip x₁) + (x₁ u).toNat + (x₁ v).toNat =
          weight x₁ + (!x₁ u).toNat + (!x₁ v).toNat := by
        rw [weight, weight]
        have hsplit : ∀ f : BitString (2 * m),
            #{i : Fin (2 * m) | f i = true} =
              #{i ∈ Finset.univ \ {u, v} | f i = true} + (f u).toNat + (f v).toNat := by
          intro f
          have hun : (Finset.univ.filter fun i : Fin (2 * m) => f i = true) =
              ((Finset.univ \ {u, v}).filter fun i => f i = true) ∪
              (({u, v} : Finset (Fin (2 * m))).filter fun i => f i = true) := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
              Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]; tauto
          have hdj : Disjoint ((Finset.univ \ {u, v}).filter fun i => f i = true)
              (({u, v} : Finset (Fin (2 * m))).filter fun i => f i = true) := by
            rw [Finset.disjoint_left]; intro i h1 h2
            exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2 (Finset.mem_filter.mp h2).1
          rw [hun, Finset.card_union_of_disjoint hdj, add_assoc]
          congr 1
          rw [Finset.filter_insert, Finset.filter_singleton]
          by_cases hfu : f u = true <;> by_cases hfv : f v = true <;> simp [hfu, hfv, huv]
        rw [hsplit (flip x₁), hsplit x₁]
        have hsame : ((Finset.univ \ {u, v}).filter fun i => flip x₁ i = true) =
            ((Finset.univ \ {u, v}).filter fun i => x₁ i = true) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ,
            Finset.mem_insert, Finset.mem_singleton, true_and, not_or, flip]
          constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩ <;> exact ⟨⟨h1, h2⟩, by simpa [h1, h2] using h3⟩
        rw [hsame]
        simp only [flip, true_or, or_true, ↓reduceIte]
        omega
      rw [hwt1] at hwt_flip
      cases hu : x₁ u <;> cases hv : x₁ v <;> simp [hu, hv] at hwt_flip ⊢ <;> omega
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero,
      add_zero, nsmul_eq_mul]
    have hflt : (S.filter fun x => x u ≠ x v) =
        Finset.univ.filter fun x : BitString (2 * m) => weight x = m ∧ x u ≠ x v := by
      ext x; simp [S]
    rw [hflt, card_middle_slice_ne_coords hm huv]
    push_cast; ring
  rw [hnum]
  have hrec : (m : ℝ) * (Nat.choose (2 * m) m : ℝ) =
      2 * (2 * (m : ℝ) - 1) * (Nat.choose (2 * m - 2) (m - 1) : ℝ) := by
    have hnat := centralBinom_recurrence (m - 1)
    have h3 : 2 * (m - 1) + 1 = 2 * m - 1 := by omega
    have h1 : m - 1 + 1 = m := by omega
    have h2 : 2 * (m - 1) = 2 * m - 2 := by omega
    rw [h3, h1, h2] at hnat
    have hcast : ((m : ℕ) : ℝ) * (Nat.choose (2 * m) m : ℝ) =
        2 * ((2 * m - 1 : ℕ) : ℝ) * (Nat.choose (2 * m - 2) (m - 1) : ℝ) := by
      exact_mod_cast hnat
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * m)] at hcast
    push_cast at hcast; linarith
  have h2m1_pos : (0 : ℝ) < 2 * (m : ℝ) - 1 := by
    have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  field_simp [hchoose_pos.ne', h2m1_pos.ne', (show (4 : ℝ) ^ m ≠ 0 by positivity)]
  linarith

/-- `middleFourierProb m` is invariant under bitwise complement `y ↦ !y`. -/
theorem middleFourierProb_compl (m : ℕ) (y : BitString (2 * m)) :
    middleFourierProb m (fun i => !y i) = middleFourierProb m y := by
  dsimp only [middleFourierProb]
  congr 1
  have hsum : (∑ x ∈ Finset.univ.filter (fun x : BitString (2 * m) => weight x = m),
      ∏ i : Fin (2 * m), if x i && !y i then (-1 : ℝ) else 1) =
      (-1 : ℝ) ^ m * (∑ x ∈ Finset.univ.filter (fun x : BitString (2 * m) => weight x = m),
      ∏ i : Fin (2 * m), if x i && y i then (-1 : ℝ) else 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hwx : weight x = m := (Finset.mem_filter.mp hx).2
    have hneg1 : (-1 : ℝ) ^ m = ∏ i : Fin (2 * m), if x i then (-1 : ℝ) else 1 := by
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
      exact congrArg ((-1 : ℝ) ^ ·) hwx.symm
    rw [hneg1, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    cases x i <;> cases y i <;> norm_num
  rw [hsum, mul_pow, ← pow_mul, mul_comm m 2, pow_mul]
  norm_num

/-- Coordinate permutation preserves Hamming weight. -/
private theorem weight_comp_perm {N : ℕ} (x : BitString N) (σ : Equiv.Perm (Fin N)) :
    weight (x ∘ σ) = weight x := by
  rw [weight, weight]
  exact Finset.card_bij (fun i _ => σ i)
    (fun i hi => by simpa using hi)
    (fun _ _ _ _ h => σ.injective h)
    (fun j hj => ⟨σ.symm j, by simpa using hj, σ.apply_symm_apply j⟩)

/-- `middleFourierProb m` is invariant under coordinate permutations `σ : Perm (Fin (2*m))`. -/
theorem middleFourierProb_perm (m : ℕ) (σ : Equiv.Perm (Fin (2 * m)))
    (y : BitString (2 * m)) :
    middleFourierProb m (y ∘ σ) = middleFourierProb m y := by
  dsimp only [middleFourierProb]
  congr 2
  refine Finset.sum_bij (fun x _ => x ∘ σ.symm)
    (fun x hx => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [weight_comp_perm, hx])
    (fun x₁ _ x₂ _ h => funext fun i => by
      have := congrFun h (σ i); simpa using this)
    (fun x hx => ⟨x ∘ σ, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [weight_comp_perm, hx],
      funext fun i => by simp⟩)
    (fun x _ => Fintype.prod_equiv σ _ _ fun i => by simp [Function.comp_apply])

/-- Step 1 of block-weight concentration: for `m = 4 n^2` (`n ≥ 4`), at least `1 / 6` of the
Fourier mass lies on strings of weight `≥ 6 n^2`. -/
private theorem middleFourierProb_hi_ge {n : ℕ} (hn : 4 ≤ n) :
    (1 / 6 : ℝ) ≤
      ∑ y ∈ Finset.univ.filter (fun y : BitString (2 * (4 * n ^ 2)) => 6 * n ^ 2 ≤ weight y),
        middleFourierProb (4 * n ^ 2) y := by
  set m : ℕ := 4 * n ^ 2
  have hm1 : 1 ≤ m := by dsimp only [m]; nlinarith
  set N : ℕ := 2 * m
  have hN_eq : N = 8 * n ^ 2 := by dsimp only [N, m]; ring
  have hp_nn : ∀ y : BitString (2 * m), 0 ≤ middleFourierProb m y := fun y => by
    dsimp only [middleFourierProb]; positivity
  have hsecond_moment :
      ∑ y : BitString (2 * m),
        middleFourierProb m y * (2 * (weight y : ℝ) - (N : ℝ)) ^ 2 =
        (N : ℝ) + (N : ℝ) ^ 2 / 2 := by
    have hsq_id : ∀ y : BitString (2 * m),
        (2 * (weight y : ℝ) - (N : ℝ)) ^ 2 =
          (N : ℝ) + ∑ u : Fin (2 * m), ∑ v ∈ Finset.univ.erase u,
            if y u = y v then (1 : ℝ) else -1 := fun y => by
      have hlin : (2 * (weight y : ℝ) - (N : ℝ)) =
          ∑ u : Fin (2 * m), if y u = true then (1 : ℝ) else -1 := by
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
        have h1 : #(Finset.univ.filter fun u : Fin (2 * m) => y u = true) = weight y := rfl
        have h0 : #(Finset.univ.filter fun u : Fin (2 * m) => ¬y u = true) = N - weight y := by
          have hdj : Disjoint (Finset.univ.filter fun u : Fin (2 * m) => y u = true)
              (Finset.univ.filter fun u : Fin (2 * m) => ¬y u = true) :=
            Finset.disjoint_filter.mpr fun _ _ a b => b a
          have hun : (Finset.univ.filter fun u : Fin (2 * m) => y u = true) ∪
              (Finset.univ.filter fun u : Fin (2 * m) => ¬y u = true) = Finset.univ := by
            ext u; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
          have hs := Finset.card_union_of_disjoint hdj
          rw [hun, Finset.card_univ, Fintype.card_fin, h1] at hs; dsimp only [N]; omega
        rw [h1, h0, Nat.cast_sub (weight_le_length y)]; ring
      rw [hlin, sq, Finset.sum_mul]
      have hsplit : ∑ u : Fin (2 * m),
          (if y u = true then (1 : ℝ) else -1) *
            (∑ v : Fin (2 * m), if y v = true then (1 : ℝ) else -1) =
          ∑ u : Fin (2 * m),
            ((1 : ℝ) + ∑ v ∈ Finset.univ.erase u, if y u = y v then (1 : ℝ) else -1) := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
        congr 1
        · cases y u <;> norm_num
        · refine Finset.sum_congr rfl fun v _ => ?_
          cases y u <;> cases y v <;> norm_num
      rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      simp [N]
    simp_rw [hsq_id, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_middleFourierProb,
      one_mul]
    congr 1
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have heach_u : ∀ u : Fin (2 * m),
        ∑ y : BitString (2 * m), ∑ v ∈ Finset.univ.erase u,
          middleFourierProb m y * (if y u = y v then (1 : ℝ) else -1) = (N : ℝ) / 2 := by
      intro u
      rw [Finset.sum_comm]
      have heach_v : ∀ v ∈ Finset.univ.erase u,
          ∑ y : BitString (2 * m), middleFourierProb m y * (if y u = y v then (1 : ℝ) else -1) =
            (m : ℝ) / (2 * (m : ℝ) - 1) := fun v hv =>
        middleFourierProb_pair_corr hm1 (Finset.ne_of_mem_erase hv).symm
      rw [Finset.sum_congr rfl heach_v, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ u),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ 2 * m)]
      have h2m1 : (2 * (m : ℝ) - 1) ≠ 0 := by
        have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm1
        linarith
      dsimp only [N]; push_cast; field_simp [h2m1]
    rw [Finset.sum_congr rfl fun u _ => heach_u u, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    dsimp only [N]; push_cast; ring
  let Hi := Finset.univ.filter fun y : BitString (2 * m) => 6 * n ^ 2 ≤ weight y
  let Lo := Finset.univ.filter fun y : BitString (2 * m) => weight y ≤ 2 * n ^ 2
  let Extr := Finset.univ.filter fun y : BitString (2 * m) =>
    6 * n ^ 2 ≤ weight y ∨ weight y ≤ 2 * n ^ 2
  have hExtr_ge : (1 / 3 : ℝ) ≤ ∑ y ∈ Extr, middleFourierProb m y := by
    have hbound : ∑ y : BitString (2 * m),
        middleFourierProb m y * (2 * (weight y : ℝ) - (N : ℝ)) ^ 2 ≤
        (N : ℝ) ^ 2 * (∑ y ∈ Extr, middleFourierProb m y) +
          ((N : ℝ) ^ 2 / 4) * (1 - ∑ y ∈ Extr, middleFourierProb m y) := by
      have hcomp : ∑ y ∈ Extrᶜ, middleFourierProb m y =
          1 - ∑ y ∈ Extr, middleFourierProb m y := by
        have := Finset.sum_add_sum_compl Extr (middleFourierProb m)
        rw [sum_middleFourierProb] at this; linarith
      rw [← Finset.sum_add_sum_compl Extr, ← hcomp, Finset.mul_sum, Finset.mul_sum]
      refine add_le_add (Finset.sum_le_sum fun y _ => ?_) (Finset.sum_le_sum fun y hy => ?_)
      · rw [mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (hp_nn y)
        have hwl : (weight y : ℝ) ≤ N := by exact_mod_cast weight_le_length y
        have habs : |2 * (weight y : ℝ) - N| ≤ N := by
          rw [abs_le]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (weight y)]
        nlinarith [sq_abs (2 * (weight y : ℝ) - N)]
      · rw [mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (hp_nn y)
        simp only [Extr, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
          not_or, not_le] at hy
        have h1 : (2 * n ^ 2 : ℝ) ≤ weight y := by exact_mod_cast hy.2.le
        have h2 : (weight y : ℝ) ≤ 6 * n ^ 2 := by exact_mod_cast hy.1.le
        have hN8 : (N : ℝ) = 8 * (n : ℝ) ^ 2 := by exact_mod_cast hN_eq
        have habs : |2 * (weight y : ℝ) - N| ≤ (N : ℝ) / 2 := by
          rw [abs_le]; constructor <;> linarith
        nlinarith [sq_abs (2 * (weight y : ℝ) - N)]
    rw [hsecond_moment] at hbound
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (by dsimp only [N]; omega : 0 < N)
    have hNsq : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
    nlinarith
  have hcompl_wt : ∀ y : BitString (2 * m), weight (fun i => !y i) + weight y = 8 * n ^ 2 := by
    intro y
    rw [weight, weight]
    have hdj : Disjoint (Finset.univ.filter fun i : Fin (2 * m) => (!y i) = true)
        (Finset.univ.filter fun i : Fin (2 * m) => y i = true) := by
      rw [Finset.disjoint_left]; intro i h1 h2
      have a := (Finset.mem_filter.mp h1).2; have b := (Finset.mem_filter.mp h2).2
      simp [b] at a
    have hun : (Finset.univ.filter fun i : Fin (2 * m) => (!y i) = true) ∪
        (Finset.univ.filter fun i : Fin (2 * m) => y i = true) = Finset.univ := by
      ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases y i <;> simp
    rw [← Finset.card_union_of_disjoint hdj, hun, Finset.card_univ, Fintype.card_fin]
    dsimp only [m]; ring
  have hLo_eq : ∑ y ∈ Lo, middleFourierProb m y = ∑ y ∈ Hi, middleFourierProb m y := by
    refine Finset.sum_bij (fun y _ => fun i => !y i)
      (fun y hy => by
        have hw := (Finset.mem_filter.mp hy).2
        simp only [Hi, Finset.mem_filter, Finset.mem_univ, true_and]
        have := hcompl_wt y; linarith)
      (fun y₁ _ y₂ _ h => funext fun i => by
        have := congrFun h i; cases h1 : y₁ i <;> cases h2 : y₂ i <;> simp_all)
      (fun y hy => ⟨fun i => !y i, by
        have hw := (Finset.mem_filter.mp hy).2
        simp only [Lo, Finset.mem_filter, Finset.mem_univ, true_and]
        have := hcompl_wt y; linarith,
        funext fun i => Bool.not_not (y i)⟩)
      (fun y _ => (middleFourierProb_compl m y).symm)
  have hun : Extr = Hi ∪ Lo := by ext y; simp [Extr, Hi, Lo]
  have hsub : ∑ y ∈ Extr, middleFourierProb m y ≤
      ∑ y ∈ Hi, middleFourierProb m y + ∑ y ∈ Lo, middleFourierProb m y := by
    rw [hun]
    have hu := Finset.sum_union_inter (s₁ := Hi) (s₂ := Lo) (f := middleFourierProb m)
    have hnn : 0 ≤ ∑ y ∈ Hi ∩ Lo, middleFourierProb m y :=
      Finset.sum_nonneg fun y _ => hp_nn y
    linarith
  linarith

/-- Hypergeometric Chebyshev bound for a single block `B` of size `2 * k` inside a fixed weight
slice `Sw = {y : BitString N | weight y = w}` with `w ≥ 3 * N / 4` and `k = 4 * n`, `N = 8 * n^2`.
At most `#Sw / (2 * n)` strings in `Sw` have fewer than `k` ones inside `B`. -/
private theorem hypergeom_single_block_bad_le {n w : ℕ} (hn : 4 ≤ n)
    (hwlo : 6 * n ^ 2 ≤ w) (hwhi : w ≤ 8 * n ^ 2)
    (B : Finset (Fin (8 * n ^ 2))) (hB_card : #B = 8 * n) :
    let Sw := Finset.univ.filter fun y : BitString (8 * n ^ 2) => weight y = w
    (#(Sw.filter fun y => ¬(4 * n ≤ #{u ∈ B | y u = true})) : ℝ) ≤
      (#Sw : ℝ) / (2 * (n : ℝ)) := by
  intro Sw
  let N : ℕ := 8 * n ^ 2
  let k : ℕ := 4 * n
  have hN_ge : 128 ≤ N := by dsimp only [N]; nlinarith
  have hw_ge : 96 ≤ w := by nlinarith
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
    linarith
  have hSw_card : #Sw = Nat.choose N w := card_weight_slice N w
  have hSw_pos : (0 : ℝ) < (#Sw : ℝ) := by
    rw [hSw_card]; exact_mod_cast Nat.choose_pos hwhi
  have hcard_one : ∀ u : Fin N,
      #(Sw.filter fun y => y u = true) = Nat.choose (N - 1) (w - 1) := by
    intro u
    let R := Finset.univ.erase u
    have hR : #R = N - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
    rw [← hR, ← Finset.card_powersetCard (w - 1) R]
    refine Finset.card_bij
      (fun y _ => (Finset.univ.filter fun v : Fin N => y v = true).erase u)
      (fun y hy => by
        obtain ⟨hw, hyu⟩ := Finset.mem_filter.mp hy
        have hwy : #(Finset.univ.filter fun v : Fin N => y v = true) = w :=
          (Finset.mem_filter.mp hw).2
        rw [Finset.mem_powersetCard]
        refine ⟨fun v hv => by
          rw [Finset.mem_erase] at hv; exact Finset.mem_erase.mpr ⟨hv.1, Finset.mem_univ _⟩, ?_⟩
        have hmem : u ∈ Finset.univ.filter (fun v : Fin N => y v = true) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ u, hyu⟩
        rw [Finset.card_erase_of_mem hmem, hwy])
      (fun y₁ hy₁ y₂ hy₂ h => by
        have h1 := (Finset.mem_filter.mp hy₁).2
        have h2 := (Finset.mem_filter.mp hy₂).2
        funext v
        by_cases hvu : v = u
        · subst hvu; rw [h1, h2]
        · have := Finset.ext_iff.mp h v
          simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at this
          cases a : y₁ v <;> cases b : y₂ v <;> simp_all)
      (fun T hT => by
        rw [Finset.mem_powersetCard] at hT
        have huT : u ∉ T := fun h => (Finset.mem_erase.mp (hT.1 h)).1 rfl
        let y : BitString N := fun v => decide (v ∈ T ∨ v = u)
        refine ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩, ?_⟩
        · rw [weight]
          have hs : (Finset.univ.filter fun v => y v = true) = insert u T := by
            ext v; simp [y, or_comm]
          rw [hs, Finset.card_insert_of_notMem huT, hT.2]; omega
        · simp [y]
        · ext v; simp [y, Finset.mem_erase, Finset.mem_filter]
          by_cases hvu : v = u
          · subst hvu; simp [huT]
          · simp [hvu])
  have hcard_two : ∀ u v : Fin N, u ≠ v →
      #(Sw.filter fun y => y u = true ∧ y v = true) = Nat.choose (N - 2) (w - 2) := by
    intro u v huv
    let R := Finset.univ \ {u, v}
    have hR : #R = N - 2 := by
      rw [card_sdiff_eq (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        Finset.card_pair huv]
    rw [← hR, ← Finset.card_powersetCard (w - 2) R]
    refine Finset.card_bij
      (fun y _ => (Finset.univ.filter fun t : Fin N => y t = true) \ {u, v})
      (fun y hy => by
        obtain ⟨hw, hyu, hyv⟩ := Finset.mem_filter.mp hy
        have hwy : #(Finset.univ.filter fun t : Fin N => y t = true) = w :=
          (Finset.mem_filter.mp hw).2
        rw [Finset.mem_powersetCard]
        refine ⟨fun t ht => by
          rw [Finset.mem_sdiff] at ht; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ht.2⟩, ?_⟩
        have hsub : ({u, v} : Finset (Fin N)) ⊆ Finset.univ.filter (fun t => y t = true) := by
          intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl <;> simp [hyu, hyv]
        rw [card_sdiff_eq hsub, Finset.card_pair huv, hwy])
      (fun y₁ hy₁ y₂ hy₂ h => by
        obtain ⟨_, hu₁, hv₁⟩ := Finset.mem_filter.mp hy₁
        obtain ⟨_, hu₂, hv₂⟩ := Finset.mem_filter.mp hy₂
        funext t
        by_cases htu : t = u
        · subst htu; rw [hu₁, hu₂]
        · by_cases htv : t = v
          · subst htv; rw [hv₁, hv₂]
          · have := Finset.ext_iff.mp h t
            simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_insert, Finset.mem_singleton, htu, htv, or_self,
              not_false_eq_true] at this
            cases a : y₁ t <;> cases b : y₂ t <;> simp_all)
      (fun T hT => by
        rw [Finset.mem_powersetCard] at hT
        have huT : u ∉ T := fun h => by have := hT.1 h; simp [R] at this
        have hvT : v ∉ T := fun h => by have := hT.1 h; simp [R] at this
        let y : BitString N := fun t => decide (t ∈ T ∨ t = u ∨ t = v)
        refine ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_,
          ?_⟩, ?_⟩
        · rw [weight]
          have hs : (Finset.univ.filter fun t => y t = true) = insert u (insert v T) := by
            ext t; simp [y]; tauto
          rw [hs, Finset.card_insert_of_notMem (by simp [huv, huT]),
            Finset.card_insert_of_notMem hvT, hT.2]; omega
        · simp [y]
        · simp [y]
        · ext t; simp [y, Finset.mem_sdiff, Finset.mem_filter]
          by_cases htu : t = u
          · subst htu; simp [huT]
          · by_cases htv : t = v
            · subst htv; simp [hvT]
            · simp [htu, htv])
  let X (y : BitString N) : ℕ := #{u ∈ B | y u = true}
  have hB2k : #B = 2 * k := by rw [hB_card]; dsimp only [k]; ring
  have hsum1 : ∑ y ∈ Sw, (X y : ℝ) = (2 * (k : ℝ)) * (Nat.choose (N - 1) (w - 1) : ℝ) := by
    have hnat : ∑ y ∈ Sw, X y = (2 * k) * Nat.choose (N - 1) (w - 1) := by
      simp_rw [X, Finset.card_filter]
      rw [Finset.sum_comm]
      have heach : ∀ u ∈ B, ∑ y ∈ Sw, (if y u = true then 1 else 0) =
          Nat.choose (N - 1) (w - 1) := fun u _ => by
        rw [← Finset.card_filter]; exact hcard_one u
      rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul, hB2k]
    exact_mod_cast hnat
  have hsum2 : ∑ y ∈ Sw, (X y : ℝ) * ((X y : ℝ) - 1) =
      (2 * (k : ℝ)) * (2 * (k : ℝ) - 1) * (Nat.choose (N - 2) (w - 2) : ℝ) := by
    have hnat : ∑ y ∈ Sw, X y * (X y - 1) =
        (2 * k) * (2 * k - 1) * Nat.choose (N - 2) (w - 2) := by
      have hid : ∀ y : BitString N,
          X y * (X y - 1) =
            ∑ u ∈ B, ∑ v ∈ B.erase u, if y u = true ∧ y v = true then 1 else 0 := fun y => by
        let T := B.filter fun u => y u = true
        have hT : #T * (#T - 1) = ∑ u ∈ T, ∑ _v ∈ T.erase u, 1 := by
          have he : ∀ u ∈ T, ∑ _v ∈ T.erase u, 1 = #T - 1 := fun u hu => by
            rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hu]
          rw [Finset.sum_congr rfl he, Finset.sum_const, smul_eq_mul]
        change #T * (#T - 1) = _
        rw [hT]
        have hstep : ∀ u ∈ B,
            ∑ v ∈ B.erase u, (if y u = true ∧ y v = true then 1 else 0) =
              if y u = true then ∑ _v ∈ T.erase u, 1 else 0 := fun u _ => by
          by_cases hyu : y u = true
          · simp only [hyu, true_and, ↓reduceIte]
            rw [← Finset.card_filter, Finset.sum_const, smul_eq_mul, mul_one]
            congr 1; ext v; simp [T, Finset.mem_erase, Finset.mem_filter]; tauto
          · simp [hyu]
        rw [Finset.sum_congr rfl hstep, ← Finset.sum_filter]
      simp_rw [hid]
      rw [Finset.sum_comm]
      have heach_u : ∀ u ∈ B,
          ∑ y ∈ Sw, ∑ v ∈ B.erase u, (if y u = true ∧ y v = true then 1 else 0) =
            (2 * k - 1) * Nat.choose (N - 2) (w - 2) := fun u hu => by
        rw [Finset.sum_comm]
        have heach_v : ∀ v ∈ B.erase u,
            ∑ y ∈ Sw, (if y u = true ∧ y v = true then 1 else 0) =
              Nat.choose (N - 2) (w - 2) := fun v hv => by
          rw [← Finset.card_filter]; exact hcard_two u v (Finset.ne_of_mem_erase hv).symm
        rw [Finset.sum_congr rfl heach_v, Finset.sum_const, smul_eq_mul,
          Finset.card_erase_of_mem hu, hB2k]
      rw [Finset.sum_congr rfl heach_u, Finset.sum_const, smul_eq_mul, hB2k, ← mul_assoc]
    have hcast : ∀ y : BitString N,
        (X y : ℝ) * ((X y : ℝ) - 1) = ((X y * (X y - 1) : ℕ) : ℝ) := fun y => by
      cases hxy : X y with
      | zero => simp
      | succ r => simp
    have hR : ((2 * k * (2 * k - 1) * Nat.choose (N - 2) (w - 2) : ℕ) : ℝ) =
        (2 * (k : ℝ)) * (2 * (k : ℝ) - 1) * (Nat.choose (N - 2) (w - 2) : ℝ) := by
      have hk1 : 1 ≤ 2 * k := by dsimp only [k]; omega
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hk1]; push_cast; ring
    rw [← hR, ← hnat, Nat.cast_sum]
    exact Finset.sum_congr rfl fun y _ => hcast y
  have hrat1 : (Nat.choose (N - 1) (w - 1) : ℝ) = ((w : ℝ) / (N : ℝ)) * (#Sw : ℝ) := by
    have hnat : N * Nat.choose (N - 1) (w - 1) = w * Nat.choose N w := by
      have h := Nat.add_one_mul_choose_eq (N - 1) (w - 1)
      have h1 : N - 1 + 1 = N := by omega
      have h2 : w - 1 + 1 = w := by omega
      rw [h1, h2] at h; linarith
    have hR : (N : ℝ) * (Nat.choose (N - 1) (w - 1) : ℝ) = (w : ℝ) * (#Sw : ℝ) := by
      rw [hSw_card]; exact_mod_cast hnat
    field_simp [hN_pos.ne']; linarith
  have hrat2 : (Nat.choose (N - 2) (w - 2) : ℝ) =
      (((w : ℝ) * ((w : ℝ) - 1)) / ((N : ℝ) * ((N : ℝ) - 1))) * (#Sw : ℝ) := by
    have hnat : (N - 1) * Nat.choose (N - 2) (w - 2) = (w - 1) * Nat.choose (N - 1) (w - 1) := by
      have h := Nat.add_one_mul_choose_eq (N - 2) (w - 2)
      have h1 : N - 2 + 1 = N - 1 := by omega
      have h2 : w - 2 + 1 = w - 1 := by omega
      rw [h1, h2] at h; linarith
    have hR : ((N : ℝ) - 1) * (Nat.choose (N - 2) (w - 2) : ℝ) =
        ((w : ℝ) - 1) * (Nat.choose (N - 1) (w - 1) : ℝ) := by
      have hcast : ((N - 1 : ℕ) : ℝ) * (Nat.choose (N - 2) (w - 2) : ℝ) =
          ((w - 1 : ℕ) : ℝ) * (Nat.choose (N - 1) (w - 1) : ℝ) := by exact_mod_cast hnat
      rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_sub (by omega : 1 ≤ w)] at hcast
      push_cast at hcast; exact hcast
    rw [hrat1] at hR
    field_simp [hN_pos.ne', hN1_pos.ne'] at hR ⊢; linarith
  let p : ℝ := (w : ℝ) / (N : ℝ)
  let μ : ℝ := 2 * (k : ℝ) * p
  have hp_lo : (3 / 4 : ℝ) ≤ p := by
    dsimp only [p]
    rw [div_le_div_iff₀ (by norm_num) hN_pos]
    have hN8 : (N : ℝ) = 8 * (n : ℝ) ^ 2 := by dsimp only [N]; push_cast; ring
    have hw6 : 6 * (n : ℝ) ^ 2 ≤ (w : ℝ) := by exact_mod_cast hwlo
    linarith
  have hp_hi : p ≤ 1 := by
    dsimp only [p]; rw [div_le_one hN_pos]; exact_mod_cast hwhi
  have hvar : ∑ y ∈ Sw, ((X y : ℝ) - μ) ^ 2 ≤ ((k : ℝ) / 2) * (#Sw : ℝ) := by
    have hexp : ∑ y ∈ Sw, ((X y : ℝ) - μ) ^ 2 =
        (∑ y ∈ Sw, (X y : ℝ) * ((X y : ℝ) - 1)) +
        (1 - 2 * μ) * (∑ y ∈ Sw, (X y : ℝ)) + μ ^ 2 * (#Sw : ℝ) := by
      have hpt : ∀ y : BitString N,
          ((X y : ℝ) - μ) ^ 2 = (X y : ℝ) * ((X y : ℝ) - 1) + (1 - 2 * μ) * (X y : ℝ) + μ ^ 2 :=
        fun _ => by ring
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]; ring
    rw [hexp, hsum1, hsum2, hrat1, hrat2]
    have hneg_corr : ((w : ℝ) * ((w : ℝ) - 1)) / ((N : ℝ) * ((N : ℝ) - 1)) ≤ p ^ 2 := by
      dsimp only [p]
      rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      have hwle : (w : ℝ) ≤ N := by exact_mod_cast hwhi
      have hwnn : (0 : ℝ) ≤ w := Nat.cast_nonneg w
      nlinarith [mul_nonneg (mul_nonneg hwnn hN_pos.le) (by linarith : (0 : ℝ) ≤ (N : ℝ) - w)]
    have h2k_ge : (0 : ℝ) ≤ (2 * (k : ℝ)) * (2 * (k : ℝ) - 1) := by
      have : (1 : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast (by dsimp only [k]; omega : 1 ≤ 2 * k)
      nlinarith
    have hterm2 : (2 * (k : ℝ)) * (2 * (k : ℝ) - 1) *
        ((((w : ℝ) * ((w : ℝ) - 1)) / ((N : ℝ) * ((N : ℝ) - 1))) * (#Sw : ℝ)) ≤
        (2 * (k : ℝ)) * (2 * (k : ℝ) - 1) * (p ^ 2 * (#Sw : ℝ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hneg_corr hSw_pos.le) h2k_ge
    have hsimp : (2 * (k : ℝ)) * (2 * (k : ℝ) - 1) * (p ^ 2 * (#Sw : ℝ)) +
        (1 - 2 * μ) * (2 * (k : ℝ) * (p * (#Sw : ℝ))) + μ ^ 2 * (#Sw : ℝ) =
        (2 * (k : ℝ) * p * (1 - p)) * (#Sw : ℝ) := by dsimp only [μ]; ring
    have hp1p : p * (1 - p) ≤ 1 / 4 := by nlinarith
    have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have h1 : (2 * (k : ℝ) * p * (1 - p)) * (#Sw : ℝ) ≤ ((k : ℝ) / 2) * (#Sw : ℝ) := by
      have h2 : 2 * (k : ℝ) * (p * (1 - p)) ≤ (k : ℝ) / 2 := by nlinarith
      have h3 : 2 * (k : ℝ) * p * (1 - p) = 2 * (k : ℝ) * (p * (1 - p)) := by ring
      rw [h3]; exact mul_le_mul_of_nonneg_right h2 hSw_pos.le
    have hrew : (2 * (k : ℝ)) * (2 * (k : ℝ) - 1) *
        ((((w : ℝ) * ((w : ℝ) - 1)) / ((N : ℝ) * ((N : ℝ) - 1))) * (#Sw : ℝ)) +
        (1 - 2 * μ) * (2 * (k : ℝ) * (p * (#Sw : ℝ))) + μ ^ 2 * (#Sw : ℝ) ≤
        ((k : ℝ) / 2) * (#Sw : ℝ) := by linarith
    simpa only [p] using hrew
  have hcheb : ((k : ℝ) ^ 2 / 4) * (#(Sw.filter fun y => ¬(k ≤ X y)) : ℝ) ≤
      ∑ y ∈ Sw, ((X y : ℝ) - μ) ^ 2 := by
    calc ((k : ℝ) ^ 2 / 4) * (#(Sw.filter fun y => ¬(k ≤ X y)) : ℝ)
        = ∑ _y ∈ Sw.filter (fun y => ¬(k ≤ X y)), ((k : ℝ) ^ 2 / 4) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ y ∈ Sw.filter (fun y => ¬(k ≤ X y)), ((X y : ℝ) - μ) ^ 2 := by
          refine Finset.sum_le_sum fun y hy => ?_
          have hlt : (X y : ℝ) ≤ (k : ℝ) := by
            have := (Finset.mem_filter.mp hy).2; exact_mod_cast (by omega : X y ≤ k)
          have hμ_ge : (3 / 2 : ℝ) * (k : ℝ) ≤ μ := by
            dsimp only [μ]; nlinarith [Nat.cast_nonneg (α := ℝ) k]
          nlinarith
      _ ≤ ∑ y ∈ Sw, ((X y : ℝ) - μ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
  have hk_eq : (k : ℝ) = 4 * (n : ℝ) := by dsimp only [k]; push_cast; ring
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hcomb : ((k : ℝ) ^ 2 / 4) * (#(Sw.filter fun y => ¬(k ≤ X y)) : ℝ) ≤
      ((k : ℝ) / 2) * (#Sw : ℝ) := hcheb.trans hvar
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * n)]
  rw [hk_eq] at hcomb
  have h4n : 0 < (n : ℝ) := hn_pos
  have hdiv : (#(Sw.filter fun y => ¬(4 * n ≤ X y)) : ℝ) * (2 * (n : ℝ)) ≤ (#Sw : ℝ) := by
    nlinarith [hcomb, h4n]
  exact hdiv

/-- Helper bound for block indexing: `i * (8 * n) + j < 2 * (4 * n^2)` when `i < n`, `j < 8 * n`. -/
theorem block_idx_lt {n : ℕ} (i : Fin n) (j : Fin (2 * (4 * n))) :
    i.1 * (2 * (4 * n)) + j.1 < 2 * (4 * n ^ 2) := by
  have hj : j.1 < 8 * n := by have := j.2; omega
  have h1 : i.1 * (8 * n) + 8 * n = (i.1 + 1) * (8 * n) := by ring
  have h2 : (i.1 + 1) * (8 * n) ≤ n * (8 * n) := Nat.mul_le_mul_right _ i.2
  have h3 : n * (8 * n) = 2 * (4 * n ^ 2) := by ring
  have h4 : i.1 * (2 * (4 * n)) = i.1 * (8 * n) := by ring
  omega

/-- For `n ≥ 4`, `k = 4n`, `m = 4n^2` (`2m = 8n^2 = 2nk`), the Fourier distribution
`middleFourierProb m` assigns probability at least `1 / 12` to the event that every one of the
`n` disjoint blocks of size `2k = 8n` has Hamming weight at least `k`. -/
theorem middleFourierProb_good_ge {n : ℕ} (hn : 4 ≤ n) :
    let k := 4 * n
    let m := 4 * n ^ 2
    let blockWeight (i : Fin n) (y : BitString (2 * m)) : ℕ :=
      #{j : Fin (2 * k) | y ⟨i.1 * (2 * k) + j.1, block_idx_lt i j⟩ = true}
    (1 / 12 : ℝ) ≤
      ∑ y ∈ Finset.univ.filter (fun y : BitString (2 * m) => ∀ i : Fin n, k ≤ blockWeight i y),
        middleFourierProb m y := by
  intro k m blockWeight
  have h2m_eq : 2 * m = 8 * n ^ 2 := by dsimp only [m]; ring
  have hp_nn : ∀ y : BitString (2 * m), 0 ≤ middleFourierProb m y := fun y => by
    dsimp only [middleFourierProb]; positivity
  have hHi_ge : (1 / 6 : ℝ) ≤
      ∑ y ∈ Finset.univ.filter (fun y : BitString (2 * m) => 6 * n ^ 2 ≤ weight y),
        middleFourierProb m y := middleFourierProb_hi_ge hn
  have hslice_good : ∀ w : ℕ, 6 * n ^ 2 ≤ w → w ≤ 2 * m →
      let Sw := Finset.univ.filter fun y : BitString (2 * m) => weight y = w
      let Gw := Sw.filter fun y => ∀ i : Fin n, k ≤ blockWeight i y
      (#Sw : ℝ) / 2 ≤ (#Gw : ℝ) := by
    intro w hwlo hwhi Sw Gw
    let eqv : Fin (2 * m) ≃ Fin (8 * n ^ 2) := finCongr h2m_eq
    have hbad_one : ∀ i : Fin n,
        (#(Sw.filter fun y => ¬(k ≤ blockWeight i y)) : ℝ) ≤ (#Sw : ℝ) / (2 * (n : ℝ)) := by
      intro i
      let B : Finset (Fin (8 * n ^ 2)) :=
        Finset.univ.image fun j : Fin (2 * k) => eqv ⟨i.1 * (2 * k) + j.1, block_idx_lt i j⟩
      have hB_card : #B = 8 * n := by
        rw [Finset.card_image_of_injective _ (fun j₁ j₂ h => Fin.ext (by
          have h' := congrArg Fin.val (eqv.injective h); dsimp at h'; omega)),
          Finset.card_univ, Fintype.card_fin]; dsimp only [k]; ring
      have hbad := hypergeom_single_block_bad_le hn hwlo (h2m_eq ▸ hwhi) B hB_card
      let Sw' := Finset.univ.filter fun y : BitString (8 * n ^ 2) => weight y = w
      have hSw_eq : #Sw = #Sw' := by
        rw [card_weight_slice, card_weight_slice, h2m_eq]
      have hfilt_eq : #(Sw.filter fun y => ¬(k ≤ blockWeight i y)) =
          #(Sw'.filter fun y => ¬(4 * n ≤ #{u ∈ B | y u = true})) := by
        refine Finset.card_bij (fun y _ => y ∘ eqv.symm)
          (fun y hy => by
            obtain ⟨hySw, hyBad⟩ := Finset.mem_filter.mp hy
            have hwy : weight (y ∘ eqv.symm) = w := by
              rw [weight, ← (Finset.mem_filter.mp hySw).2, weight]
              exact Finset.card_bij (fun u _ => eqv.symm u)
                (fun u hu => by simpa using hu)
                (fun _ _ _ _ h => eqv.symm.injective h)
                (fun v hv => ⟨eqv v, by simpa using hv, eqv.symm_apply_apply v⟩)
            have hbw : #{u ∈ B | (y ∘ eqv.symm) u = true} = blockWeight i y :=
              Finset.card_bij
                (fun u hu => (Finset.mem_image.mp (Finset.mem_filter.mp hu).1).choose)
                (fun u hu => by
                  have hspec := (Finset.mem_image.mp (Finset.mem_filter.mp hu).1).choose_spec
                  have hyu := (Finset.mem_filter.mp hu).2
                  rw [← hspec.2, Function.comp_apply, Equiv.symm_apply_apply] at hyu
                  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyu⟩)
                (fun u₁ hu₁ u₂ hu₂ heq => by
                  have h1 := (Finset.mem_image.mp (Finset.mem_filter.mp hu₁).1).choose_spec.2
                  have h2 := (Finset.mem_image.mp (Finset.mem_filter.mp hu₂).1).choose_spec.2
                  rw [← h1, ← h2, heq])
                (fun j hj => by
                  let u : Fin (8 * n ^ 2) := eqv ⟨i.1 * (2 * k) + j.1, block_idx_lt i j⟩
                  have huB : u ∈ B := Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
                  refine ⟨u, Finset.mem_filter.mpr ⟨huB, by
                    simpa [u, Function.comp_apply] using (Finset.mem_filter.mp hj).2⟩, ?_⟩
                  have hspec := (Finset.mem_image.mp huB).choose_spec.2
                  have hinj := congrArg Fin.val (eqv.injective hspec)
                  exact Fin.ext (by dsimp at hinj; omega))
            exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwy⟩,
              by rw [hbw]; exact hyBad⟩)
          (fun y₁ _ y₂ _ h => funext fun v => by
            have := congrFun h (eqv v); simpa using this)
          (fun z hz => by
            obtain ⟨hzSw, hzBad⟩ := Finset.mem_filter.mp hz
            refine ⟨z ∘ eqv, ?_, funext fun u => by simp⟩
            have hwy : weight (z ∘ eqv) = w := by
              rw [weight, ← (Finset.mem_filter.mp hzSw).2, weight]
              exact Finset.card_bij (fun v _ => eqv v)
                (fun v hv => by simpa using hv)
                (fun _ _ _ _ h => eqv.injective h)
                (fun u hu => ⟨eqv.symm u, by simpa using hu, eqv.apply_symm_apply u⟩)
            have hbw : blockWeight i (z ∘ eqv) = #{u ∈ B | z u = true} :=
              Finset.card_bij
                (fun j _ => eqv ⟨i.1 * (2 * k) + j.1, block_idx_lt i j⟩)
                (fun j hj => Finset.mem_filter.mpr
                  ⟨Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩,
                    (Finset.mem_filter.mp hj).2⟩)
                (fun j₁ _ j₂ _ h => Fin.ext (by
                  have h' := congrArg Fin.val (eqv.injective h); dsimp at h'; omega))
                (fun u hu => by
                  obtain ⟨huB, hzu⟩ := Finset.mem_filter.mp hu
                  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp huB
                  exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzu⟩, rfl⟩)
            exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwy⟩,
              by rw [hbw]; exact hzBad⟩)
      rw [hfilt_eq, hSw_eq]
      exact hbad
    have hbad_all : (#(Sw \ Gw) : ℝ) ≤ (#Sw : ℝ) / 2 := by
      have hsub : Sw \ Gw ⊆ Finset.univ.biUnion fun i : Fin n =>
          Sw.filter fun y => ¬(k ≤ blockWeight i y) := by
        intro y hy
        rw [Finset.mem_sdiff] at hy
        have hnot : ¬(∀ i : Fin n, k ≤ blockWeight i y) := fun hall =>
          hy.2 (Finset.mem_filter.mpr ⟨hy.1, hall⟩)
        push Not at hnot
        obtain ⟨i, hi⟩ := hnot
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hy.1, by omega⟩⟩
      calc (#(Sw \ Gw) : ℝ)
          ≤ (#(Finset.univ.biUnion fun i : Fin n => Sw.filter fun y => ¬(k ≤ blockWeight i y)) :
              ℝ) := by exact_mod_cast Finset.card_le_card hsub
        _ ≤ ∑ i : Fin n, (#(Sw.filter fun y => ¬(k ≤ blockWeight i y)) : ℝ) := by
            exact_mod_cast Finset.card_biUnion_le
        _ ≤ ∑ _i : Fin n, (#Sw : ℝ) / (2 * (n : ℝ)) :=
            Finset.sum_le_sum fun i _ => hbad_one i
        _ = (#Sw : ℝ) / 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
            field_simp [hn_ne]
    have hGw_sub : Gw ⊆ Sw := Finset.filter_subset _ _
    have hcard_eq : (#(Sw \ Gw) : ℝ) + (#Gw : ℝ) = (#Sw : ℝ) := by
      exact_mod_cast Finset.card_sdiff_add_card_eq_card hGw_sub
    linarith
  let Hi := Finset.univ.filter fun y : BitString (2 * m) => 6 * n ^ 2 ≤ weight y
  let G := Finset.univ.filter fun y : BitString (2 * m) => ∀ i : Fin n, k ≤ blockWeight i y
  have hconst_weight : ∀ (w : ℕ) (y₁ y₂ : BitString (2 * m)),
      weight y₁ = w → weight y₂ = w → middleFourierProb m y₁ = middleFourierProb m y₂ := by
    intro w y₁ y₂ h1 h2
    let A₁ := Finset.univ.filter fun i : Fin (2 * m) => y₁ i = true
    let A₂ := Finset.univ.filter fun i : Fin (2 * m) => y₂ i = true
    have hcardA : #A₁ = #A₂ := h1.trans h2.symm
    have hcardAc : #A₁ᶜ = #A₂ᶜ := by
      rw [Finset.card_compl, Finset.card_compl, hcardA]
    let e1 : {i : Fin (2 * m) // i ∈ A₁} ≃ {i : Fin (2 * m) // i ∈ A₂} :=
      Fintype.equivOfCardEq (by simp only [Fintype.card_coe]; exact hcardA)
    let e2 : {i : Fin (2 * m) // i ∈ A₁ᶜ} ≃ {i : Fin (2 * m) // i ∈ A₂ᶜ} :=
      Fintype.equivOfCardEq (by simp only [Fintype.card_coe]; exact hcardAc)
    let σ : Equiv.Perm (Fin (2 * m)) :=
      { toFun := fun i => if h : i ∈ A₁ then (e1 ⟨i, h⟩).1 else (e2 ⟨i, Finset.mem_compl.mpr h⟩).1
        invFun := fun j => if h : j ∈ A₂ then (e1.symm ⟨j, h⟩).1
          else (e2.symm ⟨j, Finset.mem_compl.mpr h⟩).1
        left_inv := fun i => by
          dsimp only
          by_cases h : i ∈ A₁
          · have h2 : (e1 ⟨i, h⟩).1 ∈ A₂ := (e1 ⟨i, h⟩).2
            rw [dite_eq_left h, dite_eq_left h2]
            exact congrArg Subtype.val (e1.symm_apply_apply ⟨i, h⟩)
          · have hnot : (e2 ⟨i, Finset.mem_compl.mpr h⟩).1 ∉ A₂ :=
              Finset.mem_compl.mp (e2 ⟨i, Finset.mem_compl.mpr h⟩).2
            rw [dite_eq_right h, dite_eq_right hnot]
            exact congrArg Subtype.val (e2.symm_apply_apply ⟨i, Finset.mem_compl.mpr h⟩)
        right_inv := fun j => by
          dsimp only
          by_cases h : j ∈ A₂
          · have h1 : (e1.symm ⟨j, h⟩).1 ∈ A₁ := (e1.symm ⟨j, h⟩).2
            rw [dite_eq_left h, dite_eq_left h1]
            exact congrArg Subtype.val (e1.apply_symm_apply ⟨j, h⟩)
          · have hnot : (e2.symm ⟨j, Finset.mem_compl.mpr h⟩).1 ∉ A₁ :=
              Finset.mem_compl.mp (e2.symm ⟨j, Finset.mem_compl.mpr h⟩).2
            rw [dite_eq_right h, dite_eq_right hnot]
            exact congrArg Subtype.val (e2.apply_symm_apply ⟨j, Finset.mem_compl.mpr h⟩) }
    have hy_eq : y₂ ∘ σ = y₁ := by
      funext i
      change y₂ (if h : i ∈ A₁ then (e1 ⟨i, h⟩).1 else (e2 ⟨i, Finset.mem_compl.mpr h⟩).1) = y₁ i
      by_cases h : i ∈ A₁
      · rw [dite_eq_left h]
        rw [(Finset.mem_filter.mp h).2, (Finset.mem_filter.mp (e1 ⟨i, h⟩).2).2]
      · rw [dite_eq_right h]
        have h1' : y₁ i = false := by
          cases hy : y₁ i with
          | false => rfl
          | true => exact absurd (show i ∈ A₁ from Finset.mem_filter.mpr ⟨Finset.mem_univ i, hy⟩) h
        have hnot2 : (e2 ⟨i, Finset.mem_compl.mpr h⟩).1 ∉ A₂ :=
          Finset.mem_compl.mp (e2 ⟨i, Finset.mem_compl.mpr h⟩).2
        have h2' : y₂ (e2 ⟨i, Finset.mem_compl.mpr h⟩).1 = false := by
          cases hy : y₂ (e2 ⟨i, Finset.mem_compl.mpr h⟩).1 with
          | false => rfl
          | true =>
            exact absurd
              (show (e2 ⟨i, Finset.mem_compl.mpr h⟩).1 ∈ A₂ from
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩)
              hnot2
        rw [h1', h2']
    rw [← hy_eq]
    exact middleFourierProb_perm m σ y₂
  have hG_ge : (1 / 2 : ℝ) * (∑ y ∈ Hi, middleFourierProb m y) ≤
      ∑ y ∈ G, middleFourierProb m y := by
    have hle1 : ∑ y ∈ Hi ∩ G, middleFourierProb m y ≤ ∑ y ∈ G, middleFourierProb m y :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun y _ _ => hp_nn y
    let W := Finset.Icc (6 * n ^ 2) (2 * m)
    have hpart_Hi : ∑ y ∈ Hi, middleFourierProb m y =
        ∑ w ∈ W, ∑ y ∈ Finset.univ.filter (fun y : BitString (2 * m) => weight y = w),
          middleFourierProb m y := by
      rw [← Finset.sum_biUnion]
      · congr 1; ext y; simp only [Hi, W, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_biUnion, Finset.mem_Icc]
        exact ⟨fun h => ⟨weight y, ⟨h, weight_le_length y⟩, rfl⟩,
          fun ⟨w, ⟨hw, _⟩, heq⟩ => heq ▸ hw⟩
      · intro w₁ _ w₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro y h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hpart_HiG : ∑ y ∈ Hi ∩ G, middleFourierProb m y =
        ∑ w ∈ W, ∑ y ∈ (Finset.univ.filter (fun y : BitString (2 * m) => weight y = w)).filter
            (fun y => ∀ i : Fin n, k ≤ blockWeight i y), middleFourierProb m y := by
      rw [← Finset.sum_biUnion]
      · congr 1; ext y; simp only [Hi, G, W, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_biUnion, Finset.mem_Icc]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨weight y, ⟨h1, weight_le_length y⟩, rfl, h2⟩
        · rintro ⟨w, ⟨hw, _⟩, heq, h2⟩; exact ⟨heq ▸ hw, h2⟩
      · intro w₁ _ w₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro y h1 h2
        exact hne ((Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2.symm.trans
          (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2)
    refine le_trans ?_ hle1
    rw [hpart_Hi, hpart_HiG, Finset.mul_sum]
    refine Finset.sum_le_sum fun w hw => ?_
    obtain ⟨hwlo, hwhi⟩ := Finset.mem_Icc.mp hw
    let Sw := Finset.univ.filter fun y : BitString (2 * m) => weight y = w
    let y0 : BitString (2 * m) := fun j => decide (j.1 < w)
    have hy0_w : weight y0 = w := by
      rw [weight]
      refine (Finset.card_bij
        (fun j hj => (⟨j.1, of_decide_eq_true (Finset.mem_filter.mp hj).2⟩ : Fin w))
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun j _ => ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, decide_eq_true j.2⟩,
          Fin.ext rfl⟩)).trans (Fintype.card_fin w)
    have hsum_Sw : ∑ y ∈ Sw, middleFourierProb m y = (#Sw : ℝ) * middleFourierProb m y0 := by
      rw [Finset.sum_congr rfl fun y hy => hconst_weight w y y0 (Finset.mem_filter.mp hy).2 hy0_w,
        Finset.sum_const, nsmul_eq_mul]
    have hsum_Gw : ∑ y ∈ Sw.filter (fun y => ∀ i : Fin n, k ≤ blockWeight i y),
        middleFourierProb m y =
        (#(Sw.filter fun y => ∀ i : Fin n, k ≤ blockWeight i y) : ℝ) * middleFourierProb m y0 := by
      rw [Finset.sum_congr rfl fun y hy =>
          hconst_weight w y y0 (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2 hy0_w,
        Finset.sum_const, nsmul_eq_mul]
    rw [hsum_Sw, hsum_Gw]
    have hmul := mul_le_mul_of_nonneg_right (hslice_good w hwlo hwhi) (hp_nn y0)
    linarith
  linarith

end Papers.arxiv_2601_03243

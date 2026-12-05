module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Demian Banakh, Katzper Michno, "Boolean
   PCSPs through the lens of Fourier Analysis", arXiv:2604.22742,
   https://arxiv.org/abs/2604.22742. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_22742.PTFRegular
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Adversary Quadratic Threshold Function `fan^(n)`

This module formalizes Section 4.1 (`polynomials/s.adversary-quadratic-ptf.tex`) of
arXiv:2604.22742:

- `fanFunction`, `fanFunction_isPTF` (**Example 4.1**): degree-2 PTF `fan^(n)` on
  `{0, 1}^{4n+1}`
- `adversary_fan` (**Claim 4.2**): the central coordinate has uniform influence
  `≥ 1/24 - 1 / (4 √(2n + 1))`, yet for every set `I` of size `≤ n - 1` there is a minor map
  avoiding collisions inside `I` that kills the central influence to `0` and boosts an outside
  coordinate's influence to `≥ 1/2 - (1/2)^(2n - 1)`
-/

public section

open scoped BigOperators
open MeasureTheory ProbabilityTheory Cslib.BitString

namespace Papers.arxiv_2604_22742

/-! ### Example 4.1 and Claim 4.2: Adversary Quadratic Threshold Function `fan^(n)` -/

/-- Linear weight of coordinate `i` in `fan^(n)` (`n ≥ 1`):
- `i < 2 n` (`A(-,+)` and `A(-,-)`): `-1`
- `2 n ≤ i < 4 n` (`A(+,+)` and `A(+,-)`): `1 + 1 / (2 n)`
- `i = 4 n` (center vertex): `0`. -/
@[expose] noncomputable def fanLinWeight (n : ℕ) (i : Fin (4 * n + 1)) : ℝ :=
  if i.val < 2 * n then -1
  else if i.val < 4 * n then 1 + (2 * (n : ℝ))⁻¹
  else 0

/-- Quadratic weight of edge `(i, 4n)` in `fan^(n)`:
- `i < n` (`A(-,+)`): `+2 n`
- `n ≤ i < 2 n` (`A(-,-)`): `-2 n`
- `2 n ≤ i < 3 n` (`A(+,+)`): `+2 n`
- `3 n ≤ i < 4 n` (`A(+,-)`): `-2 n`
- `i = 4 n`: `0`. -/
@[expose] noncomputable def fanQuadWeight (n : ℕ) (i : Fin (4 * n + 1)) : ℝ :=
  if i.val < n then 2 * (n : ℝ)
  else if i.val < 2 * n then -(2 * (n : ℝ))
  else if i.val < 3 * n then 2 * (n : ℝ)
  else if i.val < 4 * n then -(2 * (n : ℝ))
  else 0

private theorem fanLinWeight_last (n : ℕ) : fanLinWeight n ⟨4 * n, by omega⟩ = 0 := by
  simp only [fanLinWeight]; split_ifs <;> first | rfl | omega

private theorem fanQuadWeight_last (n : ℕ) : fanQuadWeight n ⟨4 * n, by omega⟩ = 0 := by
  simp only [fanQuadWeight]; split_ifs <;> first | rfl | omega

private theorem blockIdx_lt {n : ℕ} (b : Fin 4) (r : Fin n) : b.val * n + r.val < 4 * n := by
  have hb : b.val ≤ 3 := Nat.lt_succ_iff.1 b.isLt
  have hmul : b.val * n ≤ 3 * n := Nat.mul_le_mul_right n hb
  have hr : r.val < n := r.isLt
  omega

private theorem blockIdx_div_lt {n m : ℕ} (hm : m < 4 * n) : m / n < 4 :=
  Nat.div_lt_of_lt_mul (by omega)

private theorem fanLinWeight_block (n : ℕ) (b : Fin 4) (r : Fin n) :
    fanLinWeight n ⟨b.val * n + r.val, Nat.lt_succ_of_lt (blockIdx_lt b r)⟩ =
      if b.val < 2 then -1 else 1 + (2 * (n : ℝ))⁻¹ := by
  fin_cases b <;> (simp only [fanLinWeight]; split_ifs <;> first | rfl | omega)

private theorem fanQuadWeight_block (n : ℕ) (b : Fin 4) (r : Fin n) :
    fanQuadWeight n ⟨b.val * n + r.val, Nat.lt_succ_of_lt (blockIdx_lt b r)⟩ =
      if b = 0 ∨ b = 2 then 2 * (n : ℝ) else -(2 * (n : ℝ)) := by
  have hr := r.isLt
  rcases b with ⟨k, hk⟩
  have hk4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hk4 with rfl | rfl | rfl | rfl
  · have h0 : (⟨0, hk⟩ : Fin 4) = 0 ∨ (⟨0, hk⟩ : Fin 4) = 2 := Or.inl rfl
    simp only [fanQuadWeight, h0, ↓reduceIte]; split_ifs <;> first | rfl | omega
  · have h1 : ¬ ((⟨1, hk⟩ : Fin 4) = 0 ∨ (⟨1, hk⟩ : Fin 4) = 2) := by decide +revert
    simp only [fanQuadWeight, h1, ↓reduceIte]; split_ifs <;> first | rfl | omega
  · have h2 : (⟨2, hk⟩ : Fin 4) = 0 ∨ (⟨2, hk⟩ : Fin 4) = 2 := Or.inr rfl
    simp only [fanQuadWeight, h2, ↓reduceIte]; split_ifs <;> first | rfl | omega
  · have h3 : ¬ ((⟨3, hk⟩ : Fin 4) = 0 ∨ (⟨3, hk⟩ : Fin 4) = 2) := by decide +revert
    simp only [fanQuadWeight, h3, ↓reduceIte]; split_ifs <;> first | rfl | omega

private theorem strictAnti_fin4 {f : Fin 4 → ℕ} (h01 : f 1 < f 0) (h12 : f 2 < f 1)
    (h23 : f 3 < f 2) : StrictAnti f := by
  intro a b hab
  fin_cases a <;> fin_cases b
  all_goals first | exact absurd hab (by decide) | exact h01 | exact h12 | exact h23 |
    exact h12.trans h01 | exact h23.trans h12 | exact h23.trans (h12.trans h01)

private theorem boolReal_sub_sq_eq_one {n : ℕ} {f : (Fin n → Bool) → Bool} {x y : Fin n → Bool}
    (h : f x ≠ f y) : (boolReal f x - boolReal f y) ^ 2 = 1 := by
  simp only [boolReal_eq_bitVal, bitVal]
  cases hx : f x <;> cases hy : f y <;> first | exact absurd (hx.trans hy.symm) h | norm_num

/-- Defining degree-2 multilinear polynomial of `fan^(n)` on `{0, 1}^{4n+1}`. -/
@[expose] noncomputable def fanPoly (n : ℕ) (x : Fin (4 * n + 1) → Bool) : ℝ :=
  (∑ i : Fin (4 * n + 1), fanLinWeight n i * bitVal ℝ (x i)) +
    (∑ i : Fin (4 * n + 1),
      fanQuadWeight n i * bitVal ℝ (x i) * bitVal ℝ (x ⟨4 * n, by omega⟩))

/-- **Example 4.1** (`polynomials/s.adversary-quadratic-ptf.tex:3-8`):
the adversary quadratic threshold function `fan^(n) : {0, 1}^{4n+1} → {0, 1}`. -/
@[expose] noncomputable def fanFunction (n : ℕ) (x : Fin (4 * n + 1) → Bool) : Bool :=
  sgnBool (fanPoly n x)

theorem fanFunction_isPTF (n : ℕ) : IsPTF 2 (fanFunction n) := by
  rw [isPTF_iff_exists_multilinear_pos]
  let c0 : Fin (4 * n + 1) := ⟨4 * n, by omega⟩
  let c : Finset (Fin (4 * n + 1)) → ℝ := fun S =>
    if h1 : S.card = 1 then
      ∑ i : Fin (4 * n + 1), if S = {i} then fanLinWeight n i else 0
    else if h2 : S.card = 2 then
      ∑ i : Fin (4 * n + 1), if i ≠ c0 ∧ S = {i, c0} then fanQuadWeight n i else 0
    else 0
  refine ⟨c, fun S hS => ?_, fun x => ?_⟩
  · dsimp only [c]; split_ifs <;> first | rfl | omega
  · simp only [fanFunction, sgnBool_eq_true_iff]
    suffices heq : ∑ S : Finset (Fin (4 * n + 1)), c S * ∏ i ∈ S, bitVal ℝ (x i) = fanPoly n x by
      rw [heq]
    have hsplit : ∑ S : Finset (Fin (4 * n + 1)), c S * ∏ i ∈ S, bitVal ℝ (x i) =
        (∑ S with S.card = 1, c S * ∏ i ∈ S, bitVal ℝ (x i)) +
          ∑ S with S.card = 2, c S * ∏ i ∈ S, bitVal ℝ (x i) := by
      have h12 : Disjoint (Finset.univ.filter fun S : Finset (Fin (4 * n + 1)) => S.card = 1)
          (Finset.univ.filter fun S : Finset (Fin (4 * n + 1)) => S.card = 2) := by
        rw [Finset.disjoint_filter]; intro S _ h1 h2; omega
      rw [← Finset.sum_union h12]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun S _ hS => ?_
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hS
      simp [c, hS.1, hS.2]
    rw [hsplit, fanPoly]
    congr 1
    · have hlin : ∑ S with S.card = 1, c S * ∏ i ∈ S, bitVal ℝ (x i) =
          ∑ i : Fin (4 * n + 1), c {i} * ∏ j ∈ ({i} : Finset _), bitVal ℝ (x j) := by
        symm
        refine Finset.sum_bij (fun i _ => ({i} : Finset (Fin (4 * n + 1)))) ?_ ?_ ?_ ?_
        · intro i _; simp
        · intro i₁ _ i₂ _ h; exact Finset.singleton_injective h
        · intro S hS
          obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 (Finset.mem_filter.1 hS).2
          exact ⟨i, Finset.mem_univ i, rfl⟩
        · intro _ _; rfl
      rw [hlin]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hc : c {i} = fanLinWeight n i := by
        simp only [c, Finset.card_singleton, ↓reduceDIte]
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [Finset.singleton_injective.ne hji.symm]
        · intro h; exact (h (Finset.mem_univ i)).elim
      rw [hc, Finset.prod_singleton]
    · have hquad : ∑ S with S.card = 2, c S * ∏ i ∈ S, bitVal ℝ (x i) =
          ∑ i with i ≠ c0, c {i, c0} * ∏ j ∈ ({i, c0} : Finset _), bitVal ℝ (x j) := by
        symm
        refine Finset.sum_bij_ne_zero (fun i _ _ => ({i, c0} : Finset (Fin (4 * n + 1))))
          ?_ ?_ ?_ ?_
        · intro i hi _
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          exact Finset.card_pair hi
        · intro i₁ hi1 _ i₂ hi2 _ heq
          have h1 : i₁ ≠ c0 := (Finset.mem_filter.1 hi1).2
          have h2 : i₂ ≠ c0 := (Finset.mem_filter.1 hi2).2
          have hmem : i₁ ∈ ({i₂, c0} : Finset _) := by rw [← heq]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          exact hmem.resolve_right h1
        · intro S hS hne
          have hS2 : S.card = 2 := (Finset.mem_filter.1 hS).2
          have hcS_ne : c S ≠ 0 := fun h => hne (by rw [h, zero_mul])
          dsimp only [c] at hcS_ne; split_ifs at hcS_ne <;> try omega
          have hex : ∃ i ∈ Finset.univ,
              (if i ≠ c0 ∧ S = {i, c0} then fanQuadWeight n i else 0) ≠ 0 :=
            Finset.exists_ne_zero_of_sum_ne_zero hcS_ne
          obtain ⟨i, _, hi⟩ := hex
          have hcond : i ≠ c0 ∧ S = {i, c0} := by
            by_contra hc'; simp only [hc', ↓reduceIte] at hi; exact hi rfl
          refine ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hcond.1⟩, ?_, hcond.2.symm⟩
          rwa [← hcond.2]
        · intro _ _ _; rfl
      rw [hquad]
      have hsum_c0 : ∑ i : Fin (4 * n + 1),
          fanQuadWeight n i * bitVal ℝ (x i) * bitVal ℝ (x c0) =
          ∑ i with i ≠ c0, fanQuadWeight n i * bitVal ℝ (x i) * bitVal ℝ (x c0) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
        subst hi; simp only [c0, fanQuadWeight_last, zero_mul]
      rw [hsum_c0]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hne : i ≠ c0 := (Finset.mem_filter.1 hi).2
      have hpair : ({i, c0} : Finset (Fin (4 * n + 1))).card = 2 := Finset.card_pair hne
      have hc : c {i, c0} = fanQuadWeight n i := by
        dsimp only [c]; split_ifs <;> try omega
        rw [Finset.sum_eq_single i]
        · simp [hne]
        · intro j _ hji
          have hne_set : ({i, c0} : Finset _) ≠ {j, c0} := by
            intro heq
            have hmem : j ∈ ({i, c0} : Finset _) := by rw [heq]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with rfl | rfl
            · exact hji rfl
            · have hmem2 : i ∈ ({c0, c0} : Finset _) := by rw [← heq]; simp
              simp only [Finset.mem_insert, Finset.mem_singleton, or_self] at hmem2
              exact hne hmem2
          simp [hne_set]
        · intro h; exact (h (Finset.mem_univ i)).elim
      rw [hc, Finset.prod_pair hne]; ring

/-- Elementary central binomial bound `C(2n, n) / 4^n ≤ 1 / √(2n + 1)`. -/
private theorem centralBinom_div_four_pow_le (n : ℕ) :
    ((2 * n).choose n : ℝ) / (4 : ℝ) ^ n ≤ (Real.sqrt ((2 * n + 1 : ℕ) : ℝ))⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hbin : (n + 1) * (2 * (n + 1)).choose (n + 1) = 2 * (2 * n + 1) * (2 * n).choose n := by
      have h1 := Nat.choose_mul_factorial_mul_factorial (show n + 1 ≤ 2 * (n + 1) by omega)
      have h2 := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
      rw [show 2 * (n + 1) - (n + 1) = n + 1 by omega] at h1
      rw [show 2 * n - n = n by omega] at h2
      have hmul : ((n + 1) * (2 * (n + 1)).choose (n + 1)) * (n.factorial * n.factorial) =
          (2 * (2 * n + 1) * (2 * n).choose n) * (n.factorial * n.factorial) := by
        have hstep1 : (2 * (n + 1)).factorial = (2 * n + 2) * (2 * n + 1) * (2 * n).factorial := by
          rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Nat.factorial_succ,
            Nat.factorial_succ]; ring
        have hmul1 : (n + 1) * ((2 * (n + 1)).choose (n + 1) *
            ((n + 1) * n.factorial) * ((n + 1) * n.factorial)) =
            (n + 1) * ((2 * n + 2) * (2 * n + 1) *
              ((2 * n).choose n * n.factorial * n.factorial)) := by
          rw [← Nat.factorial_succ n, h1, hstep1, ← h2]
        have hcancel : (n + 1) ^ 2 * (((n + 1) * (2 * (n + 1)).choose (n + 1)) *
            (n.factorial * n.factorial)) =
            (n + 1) ^ 2 * ((2 * (2 * n + 1) * (2 * n).choose n) *
            (n.factorial * n.factorial)) := by linarith
        exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (n + 1) ^ 2) hcancel
      exact Nat.eq_of_mul_eq_mul_right (by positivity : 0 < n.factorial * n.factorial) hmul
    have hbinR : ((2 * (n + 1)).choose (n + 1) : ℝ) / (4 : ℝ) ^ (n + 1) =
        (((2 * n + 1 : ℕ) : ℝ) / (2 * ((n + 1 : ℕ) : ℝ))) *
          (((2 * n).choose n : ℝ) / (4 : ℝ) ^ n) := by
      have hR : ((n + 1 : ℕ) : ℝ) * ((2 * (n + 1)).choose (n + 1) : ℝ) =
          2 * ((2 * n + 1 : ℕ) : ℝ) * ((2 * n).choose n : ℝ) := by exact_mod_cast hbin
      rw [pow_succ]
      have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have h4n : (4 : ℝ) ^ n ≠ 0 := by positivity
      field_simp [hn1, h4n]
      linarith
    rw [hbinR]
    calc (((2 * n + 1 : ℕ) : ℝ) / (2 * ((n + 1 : ℕ) : ℝ))) *
            (((2 * n).choose n : ℝ) / (4 : ℝ) ^ n)
        ≤ (((2 * n + 1 : ℕ) : ℝ) / (2 * ((n + 1 : ℕ) : ℝ))) *
            (Real.sqrt ((2 * n + 1 : ℕ) : ℝ))⁻¹ :=
          mul_le_mul_of_nonneg_left ih (by positivity)
      _ ≤ (Real.sqrt ((2 * (n + 1) + 1 : ℕ) : ℝ))⁻¹ := by
          have hs1 : 0 < Real.sqrt ((2 * n + 1 : ℕ) : ℝ) := Real.sqrt_pos.2 (by positivity)
          have hs2 : 0 < Real.sqrt ((2 * (n + 1) + 1 : ℕ) : ℝ) := Real.sqrt_pos.2 (by positivity)
          have hprod_le : Real.sqrt ((2 * n + 1 : ℕ) : ℝ) *
              Real.sqrt ((2 * (n + 1) + 1 : ℕ) : ℝ) ≤ 2 * ((n + 1 : ℕ) : ℝ) := by
            rw [← Real.sqrt_mul (by positivity)]
            have hsq : ((2 * n + 1 : ℕ) : ℝ) * ((2 * (n + 1) + 1 : ℕ) : ℝ) ≤
                (2 * ((n + 1 : ℕ) : ℝ)) ^ 2 := by push_cast; nlinarith
            exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
          have hgoal : ((2 * n + 1 : ℕ) : ℝ) * Real.sqrt ((2 * (n + 1) + 1 : ℕ) : ℝ) ≤
              2 * ((n + 1 : ℕ) : ℝ) * Real.sqrt ((2 * n + 1 : ℕ) : ℝ) := by
            calc ((2 * n + 1 : ℕ) : ℝ) * Real.sqrt ((2 * (n + 1) + 1 : ℕ) : ℝ)
                = Real.sqrt ((2 * n + 1 : ℕ) : ℝ) * (Real.sqrt ((2 * n + 1 : ℕ) : ℝ) *
                    Real.sqrt ((2 * (n + 1) + 1 : ℕ) : ℝ)) := by
                  rw [← mul_assoc, Real.mul_self_sqrt (by positivity)]
              _ ≤ Real.sqrt ((2 * n + 1 : ℕ) : ℝ) * (2 * ((n + 1 : ℕ) : ℝ)) :=
                  mul_le_mul_of_nonneg_left hprod_le hs1.le
              _ = 2 * ((n + 1 : ℕ) : ℝ) * Real.sqrt ((2 * n + 1 : ℕ) : ℝ) := by ring
          rw [← div_eq_mul_inv, div_div, inv_eq_one_div,
            div_le_div_iff₀ (by positivity) hs2, one_mul]
          exact hgoal

/-- Helper: pairing two finite sets of equal size `m` while avoiding pairing two elements of `I`,
whenever `#(U ∩ I) + #(V ∩ I) ≤ m`. -/
private theorem exists_avoiding_bij {α : Type*} [DecidableEq α] {U V I : Finset α}
    (hcard : U.card = V.card) (hI : (U ∩ I).card + (V ∩ I).card ≤ U.card) :
    ∃ f : U ≃ V, ∀ u : U, ¬ (u.1 ∈ I ∧ (f u).1 ∈ I) := by
  let U₁ := U ∩ I; let U₂ := U \ I; let V₁ := V \ I; let V₂ := V ∩ I
  have hU_card : U₁.card + U₂.card = U.card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_sdiff_inter U I).symm,
      Finset.union_comm, Finset.sdiff_union_inter]
  have hV_card : V₁.card + V₂.card = V.card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_sdiff_inter V I),
      Finset.sdiff_union_inter]
  let eSplitU : U ≃ U₁ ⊕ U₂ :=
    { toFun := fun u => if h : u.1 ∈ I then Sum.inl ⟨u.1, Finset.mem_inter.2 ⟨u.2, h⟩⟩
        else Sum.inr ⟨u.1, Finset.mem_sdiff.2 ⟨u.2, h⟩⟩
      invFun := Sum.elim (fun u => ⟨u.1, (Finset.mem_inter.1 u.2).1⟩)
        (fun u => ⟨u.1, (Finset.mem_sdiff.1 u.2).1⟩)
      left_inv := fun u => by by_cases h : u.1 ∈ I <;> simp [h]
      right_inv := fun s => by
        cases s with
        | inl u => simp [(Finset.mem_inter.1 u.2).2]
        | inr u => simp [(Finset.mem_sdiff.1 u.2).2] }
  let eSplitV : V ≃ V₁ ⊕ V₂ :=
    { toFun := fun v => if h : v.1 ∈ I then Sum.inr ⟨v.1, Finset.mem_inter.2 ⟨v.2, h⟩⟩
        else Sum.inl ⟨v.1, Finset.mem_sdiff.2 ⟨v.2, h⟩⟩
      invFun := Sum.elim (fun v => ⟨v.1, (Finset.mem_sdiff.1 v.2).1⟩)
        (fun v => ⟨v.1, (Finset.mem_inter.1 v.2).1⟩)
      left_inv := fun v => by by_cases h : v.1 ∈ I <;> simp [h]
      right_inv := fun s => by
        cases s with
        | inl v => simp [(Finset.mem_sdiff.1 v.2).2]
        | inr v => simp [(Finset.mem_inter.1 v.2).2] }
  let eU : U ≃ Fin U.card := eSplitU.trans
    ((Equiv.sumCongr (Finset.equivFin U₁) (Finset.equivFin U₂)).trans
      (finSumFinEquiv.trans (finCongr hU_card)))
  let eV : V ≃ Fin U.card := eSplitV.trans
    ((Equiv.sumCongr (Finset.equivFin V₁) (Finset.equivFin V₂)).trans
      (finSumFinEquiv.trans (finCongr (hV_card.trans hcard.symm))))
  refine ⟨eU.trans eV.symm, fun u ⟨huI, hvI⟩ => ?_⟩
  have hpos_u : (eU u).val < U₁.card := by
    simp only [eU, eSplitU, Equiv.trans_apply, Equiv.coe_fn_mk, huI, ↓reduceDIte,
      Equiv.sumCongr_apply, Sum.map_inl, finSumFinEquiv_apply_left, finCongr_apply,
      Fin.val_cast, Fin.val_castAdd]
    exact (Finset.equivFin U₁ ⟨u.1, Finset.mem_inter.2 ⟨u.2, huI⟩⟩).isLt
  set v := eV.symm (eU u) with hv_def
  have hvI' : v.1 ∈ I := hvI
  have hpos_v : V₁.card ≤ (eV v).val := by
    simp only [eV, eSplitV, Equiv.trans_apply, Equiv.coe_fn_mk, hvI', ↓reduceDIte,
      Equiv.sumCongr_apply, Sum.map_inr, finSumFinEquiv_apply_right, finCongr_apply,
      Fin.val_cast, Fin.val_natAdd]
    exact Nat.le_add_right _ _
  rw [hv_def, Equiv.apply_symm_apply] at hpos_v
  have hI' : U₁.card + V₂.card ≤ U.card := hI
  omega

/-- Part 1 of **Claim 4.2**: uniform influence of the center coordinate `4n` of `fan^(n)`. -/
private theorem adversary_fan_influence {n : ℕ} (hn : 1 ≤ n) :
    (1 / 24 : ℝ) - (4 * Real.sqrt ((2 * n + 1 : ℕ) : ℝ))⁻¹ ≤
      biasedInfluence (1 / 2) (boolReal (fanFunction n)) ⟨4 * n, by omega⟩ := by
  let mid : Fin (4 * n + 1) := ⟨4 * n, by omega⟩
  change (1 / 24 : ℝ) - (4 * Real.sqrt ((2 * n + 1 : ℕ) : ℝ))⁻¹ ≤
    biasedInfluence (1 / 2) (boolReal (fanFunction n)) mid
  let wBlock (b : Fin 4) (x : Fin (4 * n + 1) → Bool) : ℕ :=
    (Finset.univ.filter fun r : Fin n =>
      x ⟨b.val * n + r.val, Nat.lt_succ_of_lt (blockIdx_lt b r)⟩ = true).card
  have hw_le (b : Fin 4) (x : Fin (4 * n + 1) → Bool) : wBlock b x ≤ n := by
    simpa [wBlock, Fintype.card_fin] using Finset.card_le_univ (Finset.univ.filter fun r : Fin n =>
      x ⟨b.val * n + r.val, Nat.lt_succ_of_lt (blockIdx_lt b r)⟩ = true)
  have hflip_of_order (x : Fin (4 * n + 1) → Bool)
      (h01 : wBlock 1 x < wBlock 0 x) (h12 : wBlock 2 x < wBlock 1 x)
      (h23 : wBlock 3 x < wBlock 2 x) :
      fanFunction n (Function.update x mid false) ≠
        fanFunction n (Function.update x mid true) := by
    have hpoly (b : Bool) :
        fanPoly n (Function.update x mid b) =
          -((wBlock 0 x : ℝ) + (wBlock 1 x : ℝ)) +
          (1 + (2 * (n : ℝ))⁻¹) * ((wBlock 2 x : ℝ) + (wBlock 3 x : ℝ)) +
          (if b = true then
            2 * (n : ℝ) * (((wBlock 0 x : ℝ) + (wBlock 2 x : ℝ)) -
              ((wBlock 1 x : ℝ) + (wBlock 3 x : ℝ)))
          else 0) := by
      have hsum4 (F : Fin (4 * n + 1) → ℝ) (hmid0 : F mid = 0) :
          ∑ i : Fin (4 * n + 1), F i =
            ∑ blk : Fin 4, ∑ r : Fin n,
              F ⟨blk.val * n + r.val, Nat.lt_succ_of_lt (blockIdx_lt blk r)⟩ := by
        rw [← Finset.sum_product']
        symm
        refine Finset.sum_bij_ne_zero
          (fun p _ _ => ⟨p.1.val * n + p.2.val, Nat.lt_succ_of_lt (blockIdx_lt p.1 p.2)⟩)
          ?_ ?_ ?_ ?_
        · intro _ _ _; exact Finset.mem_univ _
        · rintro ⟨b₁, r₁⟩ _ _ ⟨b₂, r₂⟩ _ _ heq
          simp only [Fin.mk.injEq] at heq
          have hb : b₁.val = b₂.val := by
            have hq1 : (b₁.val * n + r₁.val) / n = b₁.val := by
              rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega),
                Nat.div_eq_of_lt r₁.isLt, zero_add]
            have hq2 : (b₂.val * n + r₂.val) / n = b₂.val := by
              rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega),
                Nat.div_eq_of_lt r₂.isLt, zero_add]
            rw [← hq1, ← hq2, heq]
          have hr : r₁.val = r₂.val := by rw [hb] at heq; omega
          exact Prod.ext (Fin.ext hb) (Fin.ext hr)
        · intro i _ hFi
          have hi_ne : i ≠ mid := fun h => hFi (by rw [h]; exact hmid0)
          have hi_lt : i.val < 4 * n := by
            have := i.isLt; have : i.val ≠ 4 * n := fun h => hi_ne (Fin.ext h); omega
          have hdiv : (⟨(i.val / n) * n + i.val % n,
              Nat.lt_succ_of_lt (blockIdx_lt ⟨i.val / n, blockIdx_div_lt hi_lt⟩
                ⟨i.val % n, Nat.mod_lt _ (by omega)⟩)⟩ : Fin (4 * n + 1)) = i :=
            Fin.ext (by dsimp only; rw [Nat.mul_comm (i.val / n) n]; exact Nat.div_add_mod i.val n)
          refine ⟨(⟨i.val / n, blockIdx_div_lt hi_lt⟩,
            ⟨i.val % n, Nat.mod_lt _ (by omega)⟩), Finset.mem_univ _, ?_, hdiv⟩
          convert hFi using 2
        · intro _ _ _; rfl
      have hblock_sum (blk : Fin 4) :
          ∑ r : Fin n, bitVal ℝ (Function.update x mid b
            ⟨blk.val * n + r.val, Nat.lt_succ_of_lt (blockIdx_lt blk r)⟩) =
            (wBlock blk x : ℝ) := by
        have hne (r : Fin n) : (⟨blk.val * n + r.val,
            Nat.lt_succ_of_lt (blockIdx_lt blk r)⟩ : Fin (4 * n + 1)) ≠ mid := by
          intro h; have hv := congrArg Fin.val h; dsimp [mid] at hv
          have := blockIdx_lt blk r; omega
        simp only [wBlock, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Function.update_of_ne (hne r)]
        cases x ⟨blk.val * n + r.val, Nat.lt_succ_of_lt (blockIdx_lt blk r)⟩ <;> simp [bitVal]
      have hlin_b (blk : Fin 4) :
          ∑ r : Fin n, fanLinWeight n
              ⟨blk.val * n + r.val, Nat.lt_succ_of_lt (blockIdx_lt blk r)⟩ *
            bitVal ℝ (Function.update x mid b
              ⟨blk.val * n + r.val, Nat.lt_succ_of_lt (blockIdx_lt blk r)⟩) =
            (if blk.val < 2 then (-1 : ℝ) else 1 + (2 * (n : ℝ))⁻¹) * (wBlock blk x : ℝ) := by
        simp_rw [fanLinWeight_block n blk, ← Finset.mul_sum, hblock_sum blk]
      have hlin_sum :
          ∑ i : Fin (4 * n + 1), fanLinWeight n i * bitVal ℝ (Function.update x mid b i) =
            -((wBlock 0 x : ℝ) + (wBlock 1 x : ℝ)) +
            (1 + (2 * (n : ℝ))⁻¹) * ((wBlock 2 x : ℝ) + (wBlock 3 x : ℝ)) := by
        rw [hsum4 _ (by simp only [mid, fanLinWeight_last, zero_mul]), Fin.sum_univ_four,
          hlin_b 0, hlin_b 1, hlin_b 2, hlin_b 3]
        norm_num; ring
      have hquad_sum :
          ∑ i : Fin (4 * n + 1), fanQuadWeight n i * bitVal ℝ (Function.update x mid b i) *
            bitVal ℝ (Function.update x mid b mid) =
            if b = true then
              2 * (n : ℝ) * (((wBlock 0 x : ℝ) + (wBlock 2 x : ℝ)) -
                ((wBlock 1 x : ℝ) + (wBlock 3 x : ℝ)))
            else 0 := by
        simp only [Function.update_self]
        cases b
        · simp [bitVal]
        · simp only [bitVal_true, mul_one, ↓reduceIte]
          have hquad_b (blk : Fin 4) :
              ∑ r : Fin n, fanQuadWeight n
                  ⟨blk.val * n + r.val, Nat.lt_succ_of_lt (blockIdx_lt blk r)⟩ *
                bitVal ℝ (Function.update x mid true
                  ⟨blk.val * n + r.val, Nat.lt_succ_of_lt (blockIdx_lt blk r)⟩) =
                (if blk = 0 ∨ blk = 2 then 2 * (n : ℝ) else -(2 * (n : ℝ))) *
                  (wBlock blk x : ℝ) := by
            simp_rw [fanQuadWeight_block n blk, ← Finset.mul_sum, hblock_sum blk]
          rw [hsum4 _ (by simp only [mid, fanQuadWeight_last, zero_mul]), Fin.sum_univ_four,
            hquad_b 0, hquad_b 1, hquad_b 2, hquad_b 3]
          simp; ring
      rw [fanPoly, hlin_sum, hquad_sum]
    have hfalse : fanPoly n (Function.update x mid false) ≤ 0 := by
      rw [hpoly false]; simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      have hgap1 : (wBlock 2 x : ℝ) + 2 ≤ (wBlock 0 x : ℝ) := by exact_mod_cast (by omega)
      have hgap2 : (wBlock 3 x : ℝ) + 2 ≤ (wBlock 1 x : ℝ) := by exact_mod_cast (by omega)
      have hbound : (2 * (n : ℝ))⁻¹ * ((wBlock 2 x : ℝ) + (wBlock 3 x : ℝ)) ≤ 1 := by
        have hn_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
        rw [inv_mul_le_iff₀ hn_pos, mul_one]
        have h2R : (wBlock 2 x : ℝ) ≤ (n : ℝ) := by exact_mod_cast hw_le 2 x
        have h3R : (wBlock 3 x : ℝ) ≤ (n : ℝ) := by exact_mod_cast hw_le 3 x
        linarith
      nlinarith
    have htrue : 0 < fanPoly n (Function.update x mid true) := by
      rw [hpoly true]; simp only [↓reduceIte]
      have hdiff1 : (1 : ℝ) ≤ (wBlock 0 x : ℝ) - (wBlock 1 x : ℝ) := by
        have : wBlock 1 x + 1 ≤ wBlock 0 x := by omega
        have hR : (wBlock 1 x : ℝ) + 1 ≤ (wBlock 0 x : ℝ) := by exact_mod_cast this
        linarith
      have hdiff2 : (1 : ℝ) ≤ (wBlock 2 x : ℝ) - (wBlock 3 x : ℝ) := by
        have : wBlock 3 x + 1 ≤ wBlock 2 x := by omega
        have hR : (wBlock 3 x : ℝ) + 1 ≤ (wBlock 2 x : ℝ) := by exact_mod_cast this
        linarith
      have h0R : (wBlock 0 x : ℝ) ≤ (n : ℝ) := by exact_mod_cast hw_le 0 x
      have h1R : (wBlock 1 x : ℝ) ≤ (n : ℝ) := by exact_mod_cast hw_le 1 x
      have hnn : 0 ≤ (1 + (2 * (n : ℝ))⁻¹) * ((wBlock 2 x : ℝ) + (wBlock 3 x : ℝ)) := by
        positivity
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      nlinarith
    simp [fanFunction, sgnBool_eq_decide, not_lt.2 hfalse, htrue]
  rw [biasedInfluence_eq_update]
  have hbw_half (x : Fin (4 * n + 1) → Bool) :
      bernoulliWeight (1 / 2 : ℝ) x = (2 : ℝ)⁻¹ ^ (4 * n + 1) := by
    simp only [bernoulliWeight]
    calc ∏ i : Fin (4 * n + 1), (if x i = true then (1 / 2 : ℝ) else 1 - 1 / 2)
        = ∏ _i : Fin (4 * n + 1), (2 : ℝ)⁻¹ :=
          Finset.prod_congr rfl fun i _ => by cases x i <;> norm_num
      _ = (2 : ℝ)⁻¹ ^ (4 * n + 1) := by simp
  let E_ord : Finset (Fin (4 * n + 1) → Bool) := Finset.univ.filter fun x =>
    wBlock 1 x < wBlock 0 x ∧ wBlock 2 x < wBlock 1 x ∧ wBlock 3 x < wBlock 2 x
  have hinf_ge : (E_ord.card : ℝ) * (2 : ℝ)⁻¹ ^ (4 * n + 1) ≤
      bernoulliAverage (1 / 2) (fun x =>
        (boolReal (fanFunction n) (Function.update x mid true) -
          boolReal (fanFunction n) (Function.update x mid false)) ^ 2) := by
    simp only [bernoulliAverage]
    calc (E_ord.card : ℝ) * (2 : ℝ)⁻¹ ^ (4 * n + 1)
        = ∑ _x ∈ E_ord, (2 : ℝ)⁻¹ ^ (4 * n + 1) := by simp
      _ ≤ ∑ x ∈ E_ord, bernoulliWeight (1 / 2) x *
            (boolReal (fanFunction n) (Function.update x mid true) -
              boolReal (fanFunction n) (Function.update x mid false)) ^ 2 := by
          refine Finset.sum_le_sum fun x hx => ?_
          have ho := (Finset.mem_filter.1 hx).2
          have hne := (hflip_of_order x ho.1 ho.2.1 ho.2.2).symm
          rw [hbw_half x, boolReal_sub_sq_eq_one hne, mul_one]
      _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun x =>
            mul_nonneg (bernoulliWeight_nonneg (by norm_num) (by norm_num) x) (sq_nonneg _)
  let E_dist : Finset (Fin (4 * n + 1) → Bool) := Finset.univ.filter fun x =>
    ∀ a b : Fin 4, a ≠ b → wBlock a x ≠ wBlock b x
  let permAct (σ : Equiv.Perm (Fin 4)) (x : Fin (4 * n + 1) → Bool) :
      Fin (4 * n + 1) → Bool := fun i =>
    if h : i.val < 4 * n then
      x ⟨(σ ⟨i.val / n, blockIdx_div_lt h⟩).val * n + i.val % n,
        Nat.lt_succ_of_lt (blockIdx_lt _ ⟨i.val % n, Nat.mod_lt _ (by omega)⟩)⟩
    else x i
  have hperm_w (σ : Equiv.Perm (Fin 4)) (x : Fin (4 * n + 1) → Bool) (b : Fin 4) :
      wBlock b (permAct σ x) = wBlock (σ b) x := by
    simp only [wBlock, permAct]
    congr 1; ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hlt : b.val * n + r.val < 4 * n := blockIdx_lt b r
    have hdiv : (b.val * n + r.val) / n = b.val := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt r.isLt, zero_add]
    have hmod : (b.val * n + r.val) % n = r.val := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
    simp only [hlt, ↓reduceDIte]
    have heq : (⟨(σ ⟨(b.val * n + r.val) / n, blockIdx_div_lt hlt⟩).val * n +
        (b.val * n + r.val) % n, Nat.lt_succ_of_lt (blockIdx_lt _
          ⟨(b.val * n + r.val) % n, Nat.mod_lt _ (by omega)⟩)⟩ : Fin (4 * n + 1)) =
        ⟨(σ b).val * n + r.val, Nat.lt_succ_of_lt (blockIdx_lt (σ b) r)⟩ := by
      apply Fin.ext; simp [hdiv, hmod]
    rw [heq]
  have hperm_inv (σ : Equiv.Perm (Fin 4)) (x : Fin (4 * n + 1) → Bool) :
      permAct σ.symm (permAct σ x) = x := by
    ext i
    simp only [permAct]
    by_cases h1 : i.val < 4 * n
    · simp only [h1, ↓reduceDIte]
      have hlt2 : (σ.symm ⟨i.val / n, blockIdx_div_lt h1⟩).val * n + i.val % n < 4 * n :=
        blockIdx_lt _ ⟨i.val % n, Nat.mod_lt _ (by omega)⟩
      simp only [hlt2, ↓reduceDIte]
      have hdiv : ((σ.symm ⟨i.val / n, blockIdx_div_lt h1⟩).val * n + i.val % n) / n =
          (σ.symm ⟨i.val / n, blockIdx_div_lt h1⟩).val := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega),
          Nat.div_eq_of_lt (Nat.mod_lt _ (by omega)), zero_add]
      have hmod : ((σ.symm ⟨i.val / n, blockIdx_div_lt h1⟩).val * n + i.val % n) % n =
          i.val % n := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega))]
      congr 1; apply Fin.ext
      simp only [hdiv, hmod, Fin.eta, Equiv.apply_symm_apply]
      rw [Nat.mul_comm]; exact Nat.div_add_mod i.val n
    · simp only [h1, ↓reduceDIte]
  have h24 : 24 * E_ord.card = E_dist.card := by
    have hcard_perm : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by
      rw [Fintype.card_perm, Fintype.card_fin]; decide
    rw [← hcard_perm, ← Finset.card_univ, ← Finset.card_product]
    refine Finset.card_bij (fun p _ => permAct p.1 p.2) ?_ ?_ ?_
    · rintro ⟨σ, x⟩ hx
      have ho := (Finset.mem_filter.1 (Finset.mem_product.1 hx).2).2
      have hstrict := strictAnti_fin4 (f := fun c => wBlock c x) ho.1 ho.2.1 ho.2.2
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun a b hab => ?_⟩
      rw [hperm_w, hperm_w]
      exact hstrict.injective.ne (σ.injective.ne hab)
    · rintro ⟨σ₁, x₁⟩ h1 ⟨σ₂, x₂⟩ h2 heq
      have ho1 := (Finset.mem_filter.1 (Finset.mem_product.1 h1).2).2
      have ho2 := (Finset.mem_filter.1 (Finset.mem_product.1 h2).2).2
      have hstrict1 := strictAnti_fin4 (f := fun c => wBlock c x₁) ho1.1 ho1.2.1 ho1.2.2
      have hstrict2 := strictAnti_fin4 (f := fun c => wBlock c x₂) ho2.1 ho2.2.1 ho2.2.2
      -- Since `wBlock b (permAct σ₁ x₁) = wBlock (σ₁ b) x₁` has the same values for `σ₁, σ₂`,
      -- both `σ₁.symm` and `σ₂.symm` strictly decrease the same function `b ↦ wBlock b y`,
      -- hence `σ₁ = σ₂`!
      have hσ : σ₁ = σ₂ := by
        -- Count how many `b : Fin 4` have `wBlock b y > wBlock (σ₁.symm c) y`: equals `c.val`!
        have hrank (σ : Equiv.Perm (Fin 4)) (x : Fin (4 * n + 1) → Bool)
            (hs : StrictAnti (fun c : Fin 4 => wBlock c x)) (a : Fin 4) :
            (Finset.univ.filter fun b : Fin 4 =>
              wBlock a (permAct σ x) < wBlock b (permAct σ x)).card = (σ a).val := by
          have hfilt : (Finset.univ.filter fun b : Fin 4 =>
              wBlock a (permAct σ x) < wBlock b (permAct σ x)) =
              Finset.univ.filter fun b : Fin 4 => (σ b).val < (σ a).val := by
            ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hperm_w]
            exact ⟨fun h => by by_contra hge; exact not_lt_of_ge (hs.antitone (not_lt.1 hge)) h,
              fun h => hs h⟩
          rw [hfilt]
          have hbij : (Finset.univ.filter fun b : Fin 4 => (σ b).val < (σ a).val).card =
              (Finset.univ.filter fun c : Fin 4 => c.val < (σ a).val).card := by
            refine Finset.card_bij (fun b _ => σ b) ?_ ?_ ?_
            · intro b hb
              simp only [Fin.val_fin_lt, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
              exact hb
            · intro b₁ _ b₂ _ h; exact σ.injective h
            · intro c hc
              refine ⟨σ.symm c, ?_, by simp⟩
              simp only [Fin.val_fin_lt, Finset.mem_filter, Finset.mem_univ, Equiv.apply_symm_apply,
                true_and] at hc ⊢
              exact hc
          rw [hbij]
          have hfin : (Finset.univ.filter fun c : Fin 4 => c.val < (σ a).val).card =
              (Finset.range (σ a).val).card := by
            refine Finset.card_bij (fun c _ => c.val) ?_ ?_ ?_
            · intro c hc
              simp only [Finset.mem_range, Fin.val_fin_lt, Finset.mem_filter, Finset.mem_univ,
                true_and] at hc ⊢
              exact hc
            · intro c₁ _ c₂ _ h; exact Fin.ext h
            · intro m hm; simp only [Finset.mem_range] at hm
              exact ⟨⟨m, lt_trans hm (σ a).isLt⟩,
                Finset.mem_filter.2 ⟨Finset.mem_univ _, hm⟩, rfl⟩
          rw [hfin, Finset.card_range]
        ext a
        have h1' := hrank σ₁ x₁ hstrict1 a
        have h2' := hrank σ₂ x₂ hstrict2 a
        dsimp only at heq
        rw [heq] at h1'; exact h1'.symm.trans h2'
      subst hσ
      have hx : x₁ = x₂ := by
        have := congrArg (permAct σ₁.symm) heq
        rwa [hperm_inv, hperm_inv] at this
      exact Prod.ext rfl hx
    · intro y hy
      have hdist := (Finset.mem_filter.1 hy).2
      -- Sort `Fin 4` in strictly decreasing order of `b ↦ wBlock b y`.
      let τ : Equiv.Perm (Fin 4) :=
        Tuple.sort (fun b : Fin 4 => OrderDual.toDual (wBlock b y))
      have hanti : Antitone (fun c : Fin 4 => wBlock (τ c) y) :=
        Tuple.monotone_sort (fun b : Fin 4 => OrderDual.toDual (wBlock b y))
      have hstrict : StrictAnti (fun c : Fin 4 => wBlock (τ c) y) := fun c₁ c₂ hc =>
        lt_of_le_of_ne (hanti hc.le) (hdist _ _ (τ.injective.ne hc.ne)).symm
      refine ⟨(τ.symm, permAct τ y), Finset.mem_product.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_, ?_⟩ <;>
          simp only [hperm_w]
        · exact hstrict (by decide : (0 : Fin 4) < 1)
        · exact hstrict (by decide : (1 : Fin 4) < 2)
        · exact hstrict (by decide : (2 : Fin 4) < 3)
      · exact hperm_inv τ y
  -- Bound the collision probability `Pr[wBlock a x = wBlock b x] ≤ 1 / √(2n + 1)` for `a ≠ b`.
  have hcoll (a b : Fin 4) (hab : a ≠ b) :
      ((Finset.univ.filter fun x : Fin (4 * n + 1) → Bool => wBlock a x = wBlock b x).card : ℝ) *
        (2 : ℝ)⁻¹ ^ (4 * n + 1) ≤ (Real.sqrt ((2 * n + 1 : ℕ) : ℝ))⁻¹ := by
    -- Map `x ↦ (block a, block b, rest)` to see `Pr[wBlock a = wBlock b] = C(2n, n) / 4^n`.
    have hcard_eq : (Finset.univ.filter fun x : Fin (4 * n + 1) → Bool =>
          wBlock a x = wBlock b x).card =
        (2 * n).choose n * 2 ^ (2 * n + 1) := by
      -- Identify `(Fin (4n + 1) → Bool)` with `(Fin n → Bool) × (Fin n → Bool) × Rest`.
      let Blk (c : Fin 4) : Finset (Fin (4 * n + 1)) :=
        Finset.univ.image fun r : Fin n =>
          (⟨c.val * n + r.val, Nat.lt_succ_of_lt (blockIdx_lt c r)⟩ : Fin (4 * n + 1))
      let S_ab : Finset (Fin (4 * n + 1)) := Blk a ∪ Blk b
      have hdisj : Disjoint (Blk a) (Blk b) := by
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        rcases Finset.mem_image.1 hi1 with ⟨r₁, _, rfl⟩
        rcases Finset.mem_image.1 hi2 with ⟨r₂, _, heq⟩
        simp only [Fin.mk.injEq] at heq
        have hq1 : (a.val * n + r₁.val) / n = a.val := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega),
            Nat.div_eq_of_lt r₁.isLt, zero_add]
        have hq2 : (b.val * n + r₂.val) / n = b.val := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega),
            Nat.div_eq_of_lt r₂.isLt, zero_add]
        exact hab (Fin.ext (by rw [← hq1, ← hq2, heq]))
      have hS_card : S_ab.card = 2 * n := by
        rw [Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ (fun r₁ r₂ h => by
            simp only [Fin.mk.injEq] at h; exact Fin.ext (by omega)),
          Finset.card_image_of_injective _ (fun r₁ r₂ h => by
            simp only [Fin.mk.injEq] at h; exact Fin.ext (by omega)),
          Finset.card_univ, Fintype.card_fin]; ring
      let eSplit : (Fin (4 * n + 1) → Bool) ≃ (S_ab → Bool) × ((S_abᶜ : Finset _) → Bool) :=
        { toFun := fun x => (fun i => x i.1, fun i => x i.1)
          invFun := fun p i => if hi : i ∈ S_ab then p.1 ⟨i, hi⟩
            else p.2 ⟨i, Finset.mem_compl.2 hi⟩
          left_inv := fun x => by ext i; by_cases hi : i ∈ S_ab <;> simp [hi]
          right_inv := fun ⟨u, v⟩ => Prod.ext (by ext ⟨i, hi⟩; simp [hi])
            (by ext ⟨i, hi⟩; simp [Finset.mem_compl.1 hi]) }
      let e2n : Fin (2 * n) ≃ S_ab :=
        { toFun := fun t =>
            if ht : t.val < n then
              ⟨⟨a.val * n + t.val, Nat.lt_succ_of_lt (blockIdx_lt a ⟨t.val, ht⟩)⟩,
                Finset.mem_union_left _
                  (Finset.mem_image.2 ⟨⟨t.val, ht⟩, Finset.mem_univ _, rfl⟩)⟩
            else
              ⟨⟨b.val * n + (t.val - n),
                  Nat.lt_succ_of_lt (blockIdx_lt b ⟨t.val - n, by omega⟩)⟩,
                Finset.mem_union_right _
                  (Finset.mem_image.2 ⟨⟨t.val - n, by omega⟩, Finset.mem_univ _, rfl⟩)⟩
          invFun := fun ⟨i, _⟩ =>
            if _ : i ∈ Blk a then
              ⟨i.val % n, lt_trans (Nat.mod_lt _ (by omega)) (by omega)⟩
            else ⟨n + i.val % n, by have := Nat.mod_lt i.val (by omega : 0 < n); omega⟩
          left_inv := fun t => by
            by_cases ht : t.val < n
            · simp only [ht, ↓reduceDIte]
              have hmem : (⟨a.val * n + t.val,
                  Nat.lt_succ_of_lt (blockIdx_lt a ⟨t.val, ht⟩)⟩ : Fin (4 * n + 1)) ∈ Blk a :=
                Finset.mem_image.2 ⟨⟨t.val, ht⟩, Finset.mem_univ _, rfl⟩
              simp only [hmem, ↓reduceDIte]; apply Fin.ext
              simp only [Nat.add_comm (a.val * n), Nat.add_mul_mod_self_right,
                Nat.mod_eq_of_lt ht]
            · simp only [ht, ↓reduceDIte]
              have hmem_b : (⟨b.val * n + (t.val - n),
                  Nat.lt_succ_of_lt (blockIdx_lt b ⟨t.val - n, by omega⟩)⟩ :
                  Fin (4 * n + 1)) ∈ Blk b :=
                Finset.mem_image.2 ⟨⟨t.val - n, by omega⟩, Finset.mem_univ _, rfl⟩
              have hnot_a := Finset.disjoint_right.1 hdisj hmem_b
              simp only [hnot_a, ↓reduceDIte]; apply Fin.ext
              have hlt : t.val - n < n := by omega
              simp only [Nat.add_comm (b.val * n), Nat.add_mul_mod_self_right,
                Nat.mod_eq_of_lt hlt]
              omega
          right_inv := fun ⟨i, hi⟩ => Subtype.ext <| by
            rcases Finset.mem_union.1 hi with ha | hb
            · rcases Finset.mem_image.1 ha with ⟨r, _, rfl⟩
              simp only [ha, ↓reduceDIte]
              have hmod : (a.val * n + r.val) % n = r.val := by
                rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
              simp only [hmod, r.isLt, ↓reduceDIte]
            · have hnot_a := Finset.disjoint_right.1 hdisj hb
              rcases Finset.mem_image.1 hb with ⟨r, _, rfl⟩
              simp only [hnot_a, ↓reduceDIte]
              have hmod : (b.val * n + r.val) % n = r.val := by
                rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
              have hng : ¬ n + r.val < n := by omega
              simp [hmod, hng] }
      let flipped (u : S_ab → Bool) : Finset (Fin (2 * n)) :=
        Finset.univ.filter fun t : Fin (2 * n) =>
          if t.val < n then u (e2n t) = true else u (e2n t) = false
      have hflip_iff (x : Fin (4 * n + 1) → Bool) :
          wBlock a x = wBlock b x ↔ (flipped (eSplit x).1).card = n := by
        have hcard_f : (flipped (eSplit x).1).card =
            wBlock a x + (n - wBlock b x) := by
          have hdisj_t : Disjoint
              ((flipped (eSplit x).1).filter fun t : Fin (2 * n) => t.val < n)
              ((flipped (eSplit x).1).filter fun t : Fin (2 * n) => ¬ t.val < n) :=
            Finset.disjoint_filter.2 fun _ _ h1 h2 => h2 h1
          have hun : (flipped (eSplit x).1) =
              ((flipped (eSplit x).1).filter fun t : Fin (2 * n) => t.val < n) ∪
              ((flipped (eSplit x).1).filter fun t : Fin (2 * n) => ¬ t.val < n) := by
            ext t; by_cases ht : t.val < n
            · simp [ht]
            · simp [ht, le_of_not_gt ht]
          rw [hun, Finset.card_union_of_disjoint hdisj_t]
          congr 1
          · refine Finset.card_bij (fun t ht => ⟨t.val, (Finset.mem_filter.1 ht).2⟩) ?_ ?_ ?_
            · intro t ht
              have h1 := Finset.mem_filter.1 ht
              have h2 := (Finset.mem_filter.1 h1.1).2
              simp only [h1.2, ↓reduceIte, eSplit, e2n, Equiv.coe_fn_mk, ↓reduceDIte] at h2
              exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h2⟩
            · intro t₁ _ t₂ _ h; simp only [Fin.mk.injEq] at h; exact Fin.ext h
            · intro r hr
              refine ⟨⟨r.val, by omega⟩, ?_, rfl⟩
              have hr' := (Finset.mem_filter.1 hr).2
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, flipped, r.isLt,
                ↓reduceIte, eSplit, e2n, Equiv.coe_fn_mk, ↓reduceDIte]
              exact ⟨hr', trivial⟩
          · have hcompl : (Finset.univ.filter fun r : Fin n =>
                x ⟨b.val * n + r.val, Nat.lt_succ_of_lt (blockIdx_lt b r)⟩ = false).card =
                n - wBlock b x := by
              have hsum := Finset.card_filter_add_card_filter_not (s := Finset.univ)
                (fun r : Fin n =>
                  x ⟨b.val * n + r.val, Nat.lt_succ_of_lt (blockIdx_lt b r)⟩ = true)
              simp only [Finset.card_univ, Fintype.card_fin, Bool.not_eq_true] at hsum
              change wBlock b x + (Finset.univ.filter fun r : Fin n =>
                x ⟨b.val * n + r.val, Nat.lt_succ_of_lt (blockIdx_lt b r)⟩ = false).card =
                n at hsum
              omega
            rw [← hcompl]
            refine Finset.card_bij (fun t ht => ⟨t.val - n, by
              have := (Finset.mem_filter.1 ht).2; omega⟩) ?_ ?_ ?_
            · intro t ht
              have h1 := Finset.mem_filter.1 ht
              have h2 := (Finset.mem_filter.1 h1.1).2
              simp only [h1.2, ↓reduceIte, eSplit, e2n, Equiv.coe_fn_mk, ↓reduceDIte] at h2
              exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h2⟩
            · intro t₁ h1 t₂ h2 h
              have h1' := (Finset.mem_filter.1 h1).2
              have h2' := (Finset.mem_filter.1 h2).2
              have hv := congrArg Fin.val h; dsimp at hv
              exact Fin.ext (by omega)
            · intro r hr
              refine ⟨⟨n + r.val, by omega⟩, ?_, Fin.ext (by simp)⟩
              have hr' := (Finset.mem_filter.1 hr).2
              have hng : ¬ n + r.val < n := by omega
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, flipped, hng,
                ↓reduceIte, eSplit, e2n, Equiv.coe_fn_mk, ↓reduceDIte, Nat.add_sub_cancel_left]
              exact ⟨hr', not_false⟩
        have hwb : wBlock b x ≤ n := hw_le b x
        omega
      -- Bijection onto `{T : Finset (Fin (2n)) | T.card = n} × (S_abᶜ → Bool)`.
      have hbij : (Finset.univ.filter fun x : Fin (4 * n + 1) → Bool =>
            wBlock a x = wBlock b x).card =
          ((Finset.powersetCard n (Finset.univ : Finset (Fin (2 * n)))) ×ˢ
            (Finset.univ : Finset ((S_abᶜ : Finset _) → Bool))).card := by
        refine Finset.card_bij (fun x _ => (flipped (eSplit x).1, (eSplit x).2)) ?_ ?_ ?_
        · intro x hx
          refine Finset.mem_product.2 ⟨Finset.mem_powersetCard.2 ⟨Finset.subset_univ _,
            (hflip_iff x).1 (Finset.mem_filter.1 hx).2⟩, Finset.mem_univ _⟩
        · intro x₁ _ x₂ _ heq
          have h1 := congrArg Prod.fst heq
          have h2 := congrArg Prod.snd heq
          dsimp at h1 h2
          apply eSplit.injective
          refine Prod.ext (funext fun i => ?_) h2
          let t := e2n.symm i
          have ht_iff : t ∈ flipped (eSplit x₁).1 ↔ t ∈ flipped (eSplit x₂).1 := by rw [h1]
          simp only [flipped, Finset.mem_filter, Finset.mem_univ, true_and,
            Equiv.apply_symm_apply, t] at ht_iff
          by_cases hlt : (e2n.symm i).val < n
          · simp only [hlt, ↓reduceIte] at ht_iff
            cases hA : (eSplit x₁).1 i <;> cases hB : (eSplit x₂).1 i <;> simp_all
          · simp only [hlt, ↓reduceIte] at ht_iff
            cases hA : (eSplit x₁).1 i <;> cases hB : (eSplit x₂).1 i <;> simp_all
        · rintro ⟨T, v⟩ hTv
          have hT : T.card = n := (Finset.mem_powersetCard.1 (Finset.mem_product.1 hTv).1).2
          let u : S_ab → Bool := fun i =>
            if (e2n.symm i).val < n then decide (e2n.symm i ∈ T) else !decide (e2n.symm i ∈ T)
          let x := eSplit.symm (u, v)
          have hfl : flipped u = T := by
            ext t
            simp only [flipped, Finset.mem_filter, Finset.mem_univ, true_and, u,
              Equiv.symm_apply_apply]
            by_cases hlt : t.val < n <;> simp [hlt]
          refine ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, (hflip_iff x).2 ?_⟩, ?_⟩
          · simp only [x, Equiv.apply_symm_apply, hfl, hT]
          · simp only [x, Equiv.apply_symm_apply, hfl]
      rw [hbij, Finset.card_product, Finset.card_powersetCard, Finset.card_univ,
        Fintype.card_fin, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_coe, Finset.card_compl, Fintype.card_fin, hS_card]
      have hsub : 4 * n + 1 - 2 * n = 2 * n + 1 := by omega
      rw [hsub]
    rw [hcard_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hpow : (2 : ℝ) ^ (2 * n + 1) * (2 : ℝ)⁻¹ ^ (4 * n + 1) = ((4 : ℝ) ^ n)⁻¹ := by
      rw [inv_pow, show 4 * n + 1 = (2 * n + 1) + 2 * n by omega, pow_add (2 : ℝ) (2 * n + 1),
        mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul, pow_mul]
      norm_num
    rw [mul_assoc, hpow, ← div_eq_mul_inv]
    exact centralBinom_div_four_pow_le n
  -- Union bound over the 6 unordered pairs `a < b` in `Fin 4`.
  have hcompl_le : (Finset.univ \ E_dist).card ≤
      ∑ p ∈ Finset.univ.filter (fun p : Fin 4 × Fin 4 => p.1 < p.2),
        (Finset.univ.filter fun x : Fin (4 * n + 1) → Bool =>
          wBlock p.1 x = wBlock p.2 x).card := by
    have hsub : Finset.univ \ E_dist ⊆
        (Finset.univ.filter fun p : Fin 4 × Fin 4 => p.1 < p.2).biUnion fun p =>
          Finset.univ.filter fun x : Fin (4 * n + 1) → Bool => wBlock p.1 x = wBlock p.2 x := by
      intro x hx
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, E_dist, Finset.mem_filter,
        not_forall, not_not] at hx
      obtain ⟨a, b, hab, heq⟩ := hx
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact Finset.mem_biUnion.2 ⟨(a, b), by simp [hlt], by simp [heq]⟩
      · exact Finset.mem_biUnion.2 ⟨(b, a), by simp [hgt], by simp [heq.symm]⟩
    exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hpair_cnt : (Finset.univ.filter fun p : Fin 4 × Fin 4 => p.1 < p.2).card = 6 := by decide
  have hdist_ge : (1 : ℝ) - 6 * (Real.sqrt ((2 * n + 1 : ℕ) : ℝ))⁻¹ ≤
      (E_dist.card : ℝ) * (2 : ℝ)⁻¹ ^ (4 * n + 1) := by
    have htot : E_dist.card + (Finset.univ \ E_dist).card = 2 ^ (4 * n + 1) := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ E_dist)
      simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at this
      omega
    have hbad : ((Finset.univ \ E_dist).card : ℝ) * (2 : ℝ)⁻¹ ^ (4 * n + 1) ≤
        6 * (Real.sqrt ((2 * n + 1 : ℕ) : ℝ))⁻¹ := by
      have hleR : ((Finset.univ \ E_dist).card : ℝ) ≤
          ∑ p ∈ Finset.univ.filter (fun p : Fin 4 × Fin 4 => p.1 < p.2),
            ((Finset.univ.filter fun x => wBlock p.1 x = wBlock p.2 x).card : ℝ) := by
        exact_mod_cast hcompl_le
      calc ((Finset.univ \ E_dist).card : ℝ) * (2 : ℝ)⁻¹ ^ (4 * n + 1)
          ≤ (∑ p ∈ Finset.univ.filter (fun p : Fin 4 × Fin 4 => p.1 < p.2),
              ((Finset.univ.filter fun x => wBlock p.1 x = wBlock p.2 x).card : ℝ)) *
              (2 : ℝ)⁻¹ ^ (4 * n + 1) :=
            mul_le_mul_of_nonneg_right hleR (by positivity)
        _ = ∑ p ∈ Finset.univ.filter (fun p : Fin 4 × Fin 4 => p.1 < p.2),
              ((Finset.univ.filter fun x => wBlock p.1 x = wBlock p.2 x).card : ℝ) *
                (2 : ℝ)⁻¹ ^ (4 * n + 1) := Finset.sum_mul _ _ _
        _ ≤ ∑ _p ∈ Finset.univ.filter (fun p : Fin 4 × Fin 4 => p.1 < p.2),
              (Real.sqrt ((2 * n + 1 : ℕ) : ℝ))⁻¹ :=
            Finset.sum_le_sum fun p hp => hcoll p.1 p.2 (Finset.mem_filter.1 hp).2.ne
        _ = 6 * (Real.sqrt ((2 * n + 1 : ℕ) : ℝ))⁻¹ := by
            rw [Finset.sum_const, hpair_cnt, nsmul_eq_mul]; norm_num
    have htotR : (E_dist.card : ℝ) * (2 : ℝ)⁻¹ ^ (4 * n + 1) +
        ((Finset.univ \ E_dist).card : ℝ) * (2 : ℝ)⁻¹ ^ (4 * n + 1) = 1 := by
      rw [← add_mul]
      have h1 : (E_dist.card : ℝ) + ((Finset.univ \ E_dist).card : ℝ) =
          (2 : ℝ) ^ (4 * n + 1) := by
        exact_mod_cast htot
      rw [h1, inv_pow, mul_inv_cancel₀ (by positivity)]
    linarith
  have h24R : 24 * ((E_ord.card : ℝ) * (2 : ℝ)⁻¹ ^ (4 * n + 1)) =
      (E_dist.card : ℝ) * (2 : ℝ)⁻¹ ^ (4 * n + 1) := by
    have : (24 : ℝ) * (E_ord.card : ℝ) = (E_dist.card : ℝ) := by exact_mod_cast h24
    rw [← mul_assoc, this]
  have hord_ge : (1 / 24 : ℝ) - (4 * Real.sqrt ((2 * n + 1 : ℕ) : ℝ))⁻¹ ≤
      (E_ord.card : ℝ) * (2 : ℝ)⁻¹ ^ (4 * n + 1) := by
    have h4eq : (4 * Real.sqrt ((2 * n + 1 : ℕ) : ℝ))⁻¹ =
        6 * (Real.sqrt ((2 * n + 1 : ℕ) : ℝ))⁻¹ / 24 := by
      have hs : Real.sqrt ((2 * n + 1 : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
      field_simp [hs]; ring
    rw [h4eq]; linarith
  exact hord_ge.trans hinf_ge

/-- Coordinate-0 influence lower bound for the adversarial minor of `fan^(n)`. -/
private theorem adversary_fan_minor_coord0_inf {n : ℕ} (hn : 1 ≤ n)
    (π : Fin (4 * n + 1) → Fin (2 * n + 1))
    (hminor_poly : ∀ y : Fin (2 * n + 1) → Bool,
      fanPoly n (y ∘ π) =
        -2 * bitVal ℝ (y ⟨0, by omega⟩) +
        (2 + 2 * (2 * (n : ℝ))⁻¹) * bitVal ℝ (y ⟨1, by omega⟩) +
        ∑ r : Fin (2 * n + 1) with 2 ≤ r.val ∧ r.val < 2 * n,
          (2 * (n : ℝ))⁻¹ * bitVal ℝ (y r)) :
    (1 / 2 : ℝ) - (2 : ℝ)⁻¹ ^ (2 * n - 1) ≤
      biasedInfluence (1 / 2) (boolReal (minor (fanFunction n) π)) ⟨0, by omega⟩ := by
  rcases Nat.eq_or_lt_of_le hn with rfl | hn2
  · have hzero : (1 / 2 : ℝ) - (2 : ℝ)⁻¹ ^ (2 * 1 - 1) = 0 := by norm_num
    rw [hzero, biasedInfluence_eq_update]
    exact Finset.sum_nonneg fun y _ =>
      mul_nonneg (bernoulliWeight_nonneg (by norm_num) (by norm_num) y) (sq_nonneg _)
  · rw [biasedInfluence_eq_update]
    let S_mid : Finset (Fin (2 * n + 1)) :=
      Finset.univ.filter fun r : Fin (2 * n + 1) => 2 ≤ r.val ∧ r.val < 2 * n
    let Good : Finset (Fin (2 * n + 1) → Bool) := Finset.univ.filter fun y =>
      y ⟨1, by omega⟩ = false ∧ ∃ r ∈ S_mid, y r = true
    have hbw (y : Fin (2 * n + 1) → Bool) :
        bernoulliWeight (1 / 2 : ℝ) y = (2 : ℝ)⁻¹ ^ (2 * n + 1) := by
      simp only [bernoulliWeight]
      rw [Finset.prod_congr rfl (g := fun _ => (2 : ℝ)⁻¹) fun r _ => by cases y r <;> norm_num,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hflip (y : Fin (2 * n + 1) → Bool) (hy : y ∈ Good) :
        minor (fanFunction n) π (Function.update y ⟨0, by omega⟩ true) ≠
          minor (fanFunction n) π (Function.update y ⟨0, by omega⟩ false) := by
      obtain ⟨hy1, r₀, hr0S, hr0t⟩ := (Finset.mem_filter.1 hy).2
      have h1ne : (⟨1, by omega⟩ : Fin (2 * n + 1)) ≠ ⟨0, by omega⟩ := by simp [Fin.ext_iff]
      have hsum_pos : 0 < ∑ r ∈ S_mid, (2 * (n : ℝ))⁻¹ * bitVal ℝ (y r) := by
        have hle := Finset.single_le_sum (f := fun r => (2 * (n : ℝ))⁻¹ * bitVal ℝ (y r))
          (fun r _ => mul_nonneg (by positivity) (by cases y r <;> simp [bitVal])) hr0S
        rw [hr0t, bitVal_true, mul_one] at hle; exact lt_of_lt_of_le (by positivity) hle
      have hsum_le1 : ∑ r ∈ S_mid, (2 * (n : ℝ))⁻¹ * bitVal ℝ (y r) ≤ 1 := by
        have hcardS' : S_mid.card ≤ 2 * n := by
          have hc := Finset.card_le_card (show S_mid ⊆ Finset.univ.erase ⟨0, by omega⟩ from
            fun r hr => Finset.mem_erase.2
              ⟨fun h => (by simp [S_mid] : (⟨0, by omega⟩ : Fin (2 * n + 1)) ∉ S_mid) (h ▸ hr),
                Finset.mem_univ _⟩)
          simp only [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
            Fintype.card_fin] at hc; omega
        calc ∑ r ∈ S_mid, (2 * (n : ℝ))⁻¹ * bitVal ℝ (y r)
            ≤ ∑ _r ∈ S_mid, (2 * (n : ℝ))⁻¹ := Finset.sum_le_sum fun r _ =>
                mul_le_of_le_one_right (by positivity) (by cases y r <;> simp [bitVal])
          _ = (S_mid.card : ℝ) * (2 * (n : ℝ))⁻¹ := by simp
          _ ≤ (2 * (n : ℝ)) * (2 * (n : ℝ))⁻¹ :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hcardS') (by positivity)
          _ = 1 := mul_inv_cancel₀ (by positivity)
      have hsum_upd (b : Bool) :
          ∑ r ∈ S_mid, (2 * (n : ℝ))⁻¹ * bitVal ℝ (Function.update y ⟨0, by omega⟩ b r) =
            ∑ r ∈ S_mid, (2 * (n : ℝ))⁻¹ * bitVal ℝ (y r) :=
        Finset.sum_congr rfl fun r hr => by
          rw [Function.update_of_ne (fun h => by
            have := (Finset.mem_filter.1 hr).2.1; rw [h] at this; simp at this)]
      have htrue_neg : fanPoly n (Function.update y ⟨0, by omega⟩ true ∘ π) ≤ 0 := by
        rw [hminor_poly, Function.update_self, Function.update_of_ne h1ne, hy1,
          bitVal_true, bitVal_false, mul_zero, add_zero, mul_one]
        change -2 + ∑ r ∈ S_mid, (2 * (n : ℝ))⁻¹ *
          bitVal ℝ (Function.update y ⟨0, by omega⟩ true r) ≤ 0
        rw [hsum_upd]; linarith
      have hfalse_pos : 0 < fanPoly n (Function.update y ⟨0, by omega⟩ false ∘ π) := by
        rw [hminor_poly, Function.update_self, Function.update_of_ne h1ne, hy1,
          bitVal_false, mul_zero, mul_zero, add_zero, zero_add]
        change 0 < ∑ r ∈ S_mid, (2 * (n : ℝ))⁻¹ *
          bitVal ℝ (Function.update y ⟨0, by omega⟩ false r)
        rwa [hsum_upd]
      change sgnBool (fanPoly n (Function.update y ⟨0, by omega⟩ true ∘ π)) ≠
        sgnBool (fanPoly n (Function.update y ⟨0, by omega⟩ false ∘ π))
      rw [sgnBool_eq_decide, sgnBool_eq_decide, decide_eq_false (not_lt.2 htrue_neg),
        decide_eq_true hfalse_pos]
      decide
    have hGood_prob : (1 / 2 : ℝ) - (2 : ℝ)⁻¹ ^ (2 * n - 1) ≤
        (Good.card : ℝ) * (2 : ℝ)⁻¹ ^ (2 * n + 1) := by
      let T1 : Finset (Fin (2 * n + 1) → Bool) := Finset.univ.filter fun y =>
        y ⟨1, by omega⟩ = false
      let T0 : Finset (Fin (2 * n + 1) → Bool) := Finset.univ.filter fun y =>
        y ⟨1, by omega⟩ = false ∧ ∀ r ∈ S_mid, y r = false
      have hdisj : Disjoint Good T0 := Finset.disjoint_filter.2 fun y _ ⟨_, r, hrS, hrt⟩ ⟨_, ha⟩ =>
        Bool.false_ne_true ((hrt.symm.trans (ha r hrS)).symm)
      have hun : Good ∪ T0 = T1 := by
        ext y; simp only [Finset.mem_union, Good, T0, T1, Finset.mem_filter, Finset.mem_univ,
          true_and]
        refine ⟨by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h, fun h => ?_⟩
        by_cases hex : ∃ r ∈ S_mid, y r = true
        · exact Or.inl ⟨h, hex⟩
        · push Not at hex; exact Or.inr ⟨h, fun r hr => Bool.eq_false_iff.2 (hex r hr)⟩
      have hT1_card : T1.card = 2 ^ (2 * n) := by
        have hbij : T1.card = (Finset.univ : Finset ({r : Fin (2 * n + 1) //
            r ≠ ⟨1, by omega⟩} → Bool)).card := by
          refine Finset.card_bij (fun y _ r => y r.1) (fun _ _ => Finset.mem_univ _) ?_ ?_
          · intro y₁ hy1 y₂ hy2 heq; ext r
            by_cases hr : r = ⟨1, by omega⟩
            · rw [hr, (Finset.mem_filter.1 hy1).2, (Finset.mem_filter.1 hy2).2]
            · exact congrFun heq ⟨r, hr⟩
          · intro g _
            refine ⟨fun r => if h : r = ⟨1, by omega⟩ then false else g ⟨r, h⟩,
              Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp⟩,
              funext fun ⟨r, hr⟩ => by simp [hr]⟩
        rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]; simp
      have hT0_card : T0.card = 4 := by
        have hbij : T0.card = (Finset.univ : Finset (Bool × Bool)).card := by
          refine Finset.card_bij (fun y _ => (y ⟨0, by omega⟩, y ⟨2 * n, by omega⟩))
            (fun _ _ => Finset.mem_univ _) ?_ ?_
          · intro y₁ hy1 y₂ hy2 heq
            have h1 := (Finset.mem_filter.1 hy1).2; have h2 := (Finset.mem_filter.1 hy2).2
            ext r
            by_cases h0 : r.val = 0
            · rw [show r = ⟨0, by omega⟩ from Fin.ext h0]; exact congrArg Prod.fst heq
            · by_cases h2n : r.val = 2 * n
              · rw [show r = ⟨2 * n, by omega⟩ from Fin.ext h2n]; exact congrArg Prod.snd heq
              · by_cases h1r : r.val = 1
                · rw [show r = ⟨1, by omega⟩ from Fin.ext h1r, h1.1, h2.1]
                · have hmem : r ∈ S_mid := Finset.mem_filter.2 ⟨Finset.mem_univ _,
                    by have := r.isLt; omega, by have := r.isLt; omega⟩
                  rw [h1.2 r hmem, h2.2 r hmem]
          · rintro ⟨a, b⟩ _
            refine ⟨fun r => if r.val = 0 then a else if r.val = 2 * n then b else false,
              Finset.mem_filter.2 ⟨Finset.mem_univ _,
                ⟨by simp [show 1 ≠ 2 * n by omega], fun r hr => by
                  have hrc := (Finset.mem_filter.1 hr).2
                  dsimp only; split_ifs <;> first | rfl | omega⟩⟩,
              Prod.ext (by simp) (by dsimp only; split_ifs <;> first | rfl | omega)⟩
        rw [hbij]; decide
      have hGood_c : Good.card + 4 = 2 ^ (2 * n) := by
        rw [← hT0_card, ← Finset.card_union_of_disjoint hdisj, hun, hT1_card]
      have hGoodR : (Good.card : ℝ) = (2 : ℝ) ^ (2 * n) - 4 := by
        have h1 : (Good.card : ℝ) + 4 = (2 : ℝ) ^ (2 * n) := by exact_mod_cast hGood_c
        linarith
      rw [hGoodR, sub_mul,
        show (2 : ℝ) ^ (2 * n) * (2 : ℝ)⁻¹ ^ (2 * n + 1) = 1 / 2 by
          rw [pow_succ, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow, one_mul,
            one_div],
        show (4 : ℝ) * (2 : ℝ)⁻¹ ^ (2 * n + 1) = (2 : ℝ)⁻¹ ^ (2 * n - 1) by
          rw [show 2 * n + 1 = (2 * n - 1) + 2 by omega, pow_add]; ring]
    refine hGood_prob.trans ?_
    simp only [bernoulliAverage]
    calc (Good.card : ℝ) * (2 : ℝ)⁻¹ ^ (2 * n + 1)
        = ∑ _y ∈ Good, (2 : ℝ)⁻¹ ^ (2 * n + 1) := by simp
      _ ≤ ∑ y ∈ Good, bernoulliWeight (1 / 2) y *
            (boolReal (minor (fanFunction n) π) (Function.update y ⟨0, by omega⟩ true) -
              boolReal (minor (fanFunction n) π)
                (Function.update y ⟨0, by omega⟩ false)) ^ 2 :=
          Finset.sum_le_sum fun y hy => by
            rw [hbw y, boolReal_sub_sq_eq_one (hflip y hy), mul_one]
      _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun y =>
            mul_nonneg (bernoulliWeight_nonneg (by norm_num) (by norm_num) y) (sq_nonneg _)

/-- Part 2 of **Claim 4.2**: adversarial minor map `π : Fin (4n + 1) → Fin (2n + 1)` avoiding
collisions inside `I`, killing center influence to `0`, and boosting an outside coordinate. -/
private theorem adversary_fan_minor {n : ℕ} (hn : 1 ≤ n) (I : Finset (Fin (4 * n + 1)))
    (hIcard : I.card ≤ n - 1) :
    let mid : Fin (4 * n + 1) := ⟨4 * n, by omega⟩
    ∃ π : Fin (4 * n + 1) → Fin (2 * n + 1),
      (∀ j : Fin (4 * n + 1), π j = ⟨2 * n, by omega⟩ ↔ j = mid) ∧
      (∀ r : Fin (2 * n + 1), r ≠ ⟨2 * n, by omega⟩ →
        (Finset.univ.filter fun j => π j = r).card = 2 ∧
        ((Finset.univ.filter fun j => π j = r) ∩ I).card ≤ 1) ∧
      biasedInfluence (1 / 2) (boolReal (minor (fanFunction n) π)) (π mid) = 0 ∧
      ∃ i : Fin (4 * n + 1), i ≠ mid ∧ i ∉ I ∧
        (1 / 2 : ℝ) - (2 : ℝ)⁻¹ ^ (2 * n - 1) ≤
          biasedInfluence (1 / 2) (boolReal (minor (fanFunction n) π)) (π i) := by
  intro mid
  -- Define the 4 blocks of size `n`.
  let B (b : Fin 4) : Finset (Fin (4 * n + 1)) :=
    Finset.univ.image fun r : Fin n =>
      (⟨b.val * n + r.val, Nat.lt_succ_of_lt (blockIdx_lt b r)⟩ : Fin (4 * n + 1))
  have hB_card (b : Fin 4) : (B b).card = n := by
    rw [Finset.card_image_of_injective _ (fun r₁ r₂ h => by
      simp only [Fin.mk.injEq] at h; exact Fin.ext (by omega)),
      Finset.card_univ, Fintype.card_fin]
  have hB_disj (b₁ b₂ : Fin 4) (h : b₁ ≠ b₂) : Disjoint (B b₁) (B b₂) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    rcases Finset.mem_image.1 hj1 with ⟨r₁, _, rfl⟩
    rcases Finset.mem_image.1 hj2 with ⟨r₂, _, heq⟩
    simp only [Fin.mk.injEq] at heq
    have hq1 : (b₁.val * n + r₁.val) / n = b₁.val := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt r₁.isLt, zero_add]
    have hq2 : (b₂.val * n + r₂.val) / n = b₂.val := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt r₂.isLt, zero_add]
    exact h (Fin.ext (by rw [← hq1, ← hq2, heq]))
  -- Pick one element outside `I` from each of the 4 blocks.
  have hex_out (b : Fin 4) : ∃ j ∈ B b, j ∉ I := by
    have hsub : (B b \ I).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.1 hemp)
      rw [hB_card b] at hle; omega
    obtain ⟨j, hj⟩ := hsub
    exact ⟨j, (Finset.mem_sdiff.1 hj).1, (Finset.mem_sdiff.1 hj).2⟩
  obtain ⟨i0, hi0B, hi0I⟩ := hex_out 0; obtain ⟨j0, hj0B, hj0I⟩ := hex_out 1
  obtain ⟨k0, hk0B, hk0I⟩ := hex_out 2; obtain ⟨l0, hl0B, hl0I⟩ := hex_out 3
  let U1 := B 0 \ {i0}; let V1 := B 3 \ {l0}; let U2 := B 2 \ {k0}; let V2 := B 1 \ {j0}
  have hscard {b : Fin 4} {x : Fin (4 * n + 1)} (hx : x ∈ B b) : (B b \ {x}).card = n - 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.2 hx), hB_card b,
      Finset.card_singleton]
  have hU1c : U1.card = n - 1 := hscard hi0B; have hV1c : V1.card = n - 1 := hscard hl0B
  have hU2c : U2.card = n - 1 := hscard hk0B; have hV2c : V2.card = n - 1 := hscard hj0B
  have hI_pair {b₁ b₂ : Fin 4} {x₁ x₂ : Fin (4 * n + 1)} (hne : b₁ ≠ b₂) (hx₁ : x₁ ∈ B b₁) :
      ((B b₁ \ {x₁}) ∩ I).card + ((B b₂ \ {x₂}) ∩ I).card ≤ (B b₁ \ {x₁}).card := by
    have hd : Disjoint ((B b₁ \ {x₁}) ∩ I) ((B b₂ \ {x₂}) ∩ I) :=
      ((hB_disj b₁ b₂ hne).mono Finset.sdiff_subset Finset.sdiff_subset).mono
        Finset.inter_subset_left Finset.inter_subset_left
    rw [← Finset.card_union_of_disjoint hd, hscard hx₁]
    exact (Finset.card_le_card (Finset.union_subset Finset.inter_subset_right
      Finset.inter_subset_right)).trans hIcard
  obtain ⟨f1, hf1⟩ := exists_avoiding_bij (hU1c.trans hV1c.symm) (hI_pair (by decide) hi0B)
  obtain ⟨f2, hf2⟩ := exists_avoiding_bij (hU2c.trans hV2c.symm) (hI_pair (by decide) hk0B)
  let eU1 : U1 ≃ Fin (n - 1) := (Finset.equivFin U1).trans (finCongr hU1c)
  let eU2 : U2 ≃ Fin (n - 1) := (Finset.equivFin U2).trans (finCongr hU2c)
  let π : Fin (4 * n + 1) → Fin (2 * n + 1) := fun x =>
    if x = i0 ∨ x = j0 then ⟨0, by omega⟩
    else if x = k0 ∨ x = l0 then ⟨1, by omega⟩
    else if h1 : x ∈ U1 then ⟨2 + (eU1 ⟨x, h1⟩).val, by omega⟩
    else if h2 : x ∈ V1 then ⟨2 + (eU1 (f1.symm ⟨x, h2⟩)).val, by omega⟩
    else if h3 : x ∈ U2 then ⟨n + 1 + (eU2 ⟨x, h3⟩).val, by omega⟩
    else if h4 : x ∈ V2 then ⟨n + 1 + (eU2 (f2.symm ⟨x, h4⟩)).val, by omega⟩
    else ⟨2 * n, by omega⟩
  have hmem_B (x : Fin (4 * n + 1)) (hx : x ≠ mid) :
      x ∈ B 0 ∨ x ∈ B 1 ∨ x ∈ B 2 ∨ x ∈ B 3 := by
    have hlt : x.val < 4 * n := by
      have := x.isLt; have : x.val ≠ 4 * n := fun h => hx (Fin.ext h); omega
    obtain ⟨q, hq⟩ : ∃ q : Fin 4, q.val = x.val / n := ⟨⟨x.val / n, blockIdx_div_lt hlt⟩, rfl⟩
    let r : Fin n := ⟨x.val % n, Nat.mod_lt _ (by omega)⟩
    have hx_mem : x ∈ B q :=
      Finset.mem_image.2 ⟨r, Finset.mem_univ _,
        Fin.ext (by dsimp only [r]; rw [hq, Nat.mul_comm]; exact Nat.div_add_mod x.val n)⟩
    fin_cases q
    · exact Or.inl hx_mem
    · exact Or.inr (Or.inl hx_mem)
    · exact Or.inr (Or.inr (Or.inl hx_mem))
    · exact Or.inr (Or.inr (Or.inr hx_mem))
  have hmid_notB (b : Fin 4) : mid ∉ B b := by
    intro h; rcases Finset.mem_image.1 h with ⟨r, _, heq⟩
    have hv := congrArg Fin.val heq; dsimp [mid] at hv; have := blockIdx_lt b r; omega
  have hB_ne {b₁ b₂ : Fin 4} {x y : Fin (4 * n + 1)} (h : b₁ ≠ b₂) (hx : x ∈ B b₁)
      (hy : y ∈ B b₂) : x ≠ y := fun he =>
    Finset.disjoint_left.1 (hB_disj b₁ b₂ h) hx (he ▸ hy)
  have hB_ns {b₁ b₂ : Fin 4} {x y : Fin (4 * n + 1)} (h : b₁ ≠ b₂) (hx : x ∈ B b₁) :
      x ∉ B b₂ \ {y} := fun hs =>
    Finset.disjoint_left.1 (hB_disj b₁ b₂ h) hx (Finset.mem_sdiff.1 hs).1
  have hπ_i0 : π i0 = ⟨0, by omega⟩ := by simp [π]
  have hπ_j0 : π j0 = ⟨0, by omega⟩ := by simp [π]
  have hπ_k0 : π k0 = ⟨1, by omega⟩ := by
    simp [π, hB_ne (by decide) hk0B hi0B, hB_ne (by decide) hk0B hj0B]
  have hπ_l0 : π l0 = ⟨1, by omega⟩ := by
    simp [π, hB_ne (by decide) hl0B hi0B, hB_ne (by decide) hl0B hj0B]
  have hπ_U1 (u : U1) : π u.1 = ⟨2 + (eU1 u).val, by omega⟩ := by
    have h0 := (Finset.mem_sdiff.1 u.2).1
    have hne : u.1 ≠ i0 := fun h => (Finset.mem_sdiff.1 u.2).2 (by simp [h])
    simp [π, hne, hB_ne (by decide) h0 hj0B, hB_ne (by decide) h0 hk0B,
      hB_ne (by decide) h0 hl0B, u.2]
  have hπ_V1 (v : V1) : π v.1 = ⟨2 + (eU1 (f1.symm v)).val, by omega⟩ := by
    have h3 := (Finset.mem_sdiff.1 v.2).1
    have hne : v.1 ≠ l0 := fun h => (Finset.mem_sdiff.1 v.2).2 (by simp [h])
    have hnu1 : v.1 ∉ U1 := hB_ns (b₂ := 0) (by decide) h3
    simp [π, hB_ne (by decide) h3 hi0B, hB_ne (by decide) h3 hj0B,
      hB_ne (by decide) h3 hk0B, hne, hnu1, v.2]
  have hπ_U2 (u : U2) : π u.1 = ⟨n + 1 + (eU2 u).val, by omega⟩ := by
    have h2 := (Finset.mem_sdiff.1 u.2).1
    have hne : u.1 ≠ k0 := fun h => (Finset.mem_sdiff.1 u.2).2 (by simp [h])
    have hnu1 : u.1 ∉ U1 := hB_ns (b₂ := 0) (by decide) h2
    have hnv1 : u.1 ∉ V1 := hB_ns (b₂ := 3) (by decide) h2
    simp [π, hB_ne (by decide) h2 hi0B, hB_ne (by decide) h2 hj0B, hne,
      hB_ne (by decide) h2 hl0B, hnu1, hnv1, u.2]
  have hπ_V2 (v : V2) : π v.1 = ⟨n + 1 + (eU2 (f2.symm v)).val, by omega⟩ := by
    have h1 := (Finset.mem_sdiff.1 v.2).1
    have hne : v.1 ≠ j0 := fun h => (Finset.mem_sdiff.1 v.2).2 (by simp [h])
    have hnu1 : v.1 ∉ U1 := hB_ns (b₂ := 0) (by decide) h1
    have hnv1 : v.1 ∉ V1 := hB_ns (b₂ := 3) (by decide) h1
    have hnu2 : v.1 ∉ U2 := hB_ns (b₂ := 2) (by decide) h1
    simp [π, hB_ne (by decide) h1 hi0B, hne, hB_ne (by decide) h1 hk0B,
      hB_ne (by decide) h1 hl0B, hnu1, hnv1, hnu2, v.2]
  have hπ_mid : π mid = ⟨2 * n, by omega⟩ := by
    have h0 : mid ≠ i0 := fun h => hmid_notB 0 (h ▸ hi0B)
    have h1 : mid ≠ j0 := fun h => hmid_notB 1 (h ▸ hj0B)
    have h2 : mid ≠ k0 := fun h => hmid_notB 2 (h ▸ hk0B)
    have h3 : mid ≠ l0 := fun h => hmid_notB 3 (h ▸ hl0B)
    have hu1 : mid ∉ U1 := fun h => hmid_notB 0 (Finset.mem_sdiff.1 h).1
    have hv1 : mid ∉ V1 := fun h => hmid_notB 3 (Finset.mem_sdiff.1 h).1
    have hu2 : mid ∉ U2 := fun h => hmid_notB 2 (Finset.mem_sdiff.1 h).1
    have hv2 : mid ∉ V2 := fun h => hmid_notB 1 (Finset.mem_sdiff.1 h).1
    simp [π, h0, h1, h2, h3, hu1, hv1, hu2, hv2]
  have hπ_cases (j : Fin (4 * n + 1)) (hjm : j ≠ mid) :
      (j = i0 ∧ (π j).val = 0) ∨ (j = j0 ∧ (π j).val = 0) ∨
      (j = k0 ∧ (π j).val = 1) ∨ (j = l0 ∧ (π j).val = 1) ∨
      (∃ u : U1, j = u.1 ∧ (π j).val = 2 + (eU1 u).val) ∨
      (∃ v : V1, j = v.1 ∧ (π j).val = 2 + (eU1 (f1.symm v)).val) ∨
      (∃ u : U2, j = u.1 ∧ (π j).val = n + 1 + (eU2 u).val) ∨
      (∃ v : V2, j = v.1 ∧ (π j).val = n + 1 + (eU2 (f2.symm v)).val) := by
    rcases hmem_B j hjm with h0 | h1 | h2 | h3
    · by_cases hi : j = i0
      · exact Or.inl ⟨hi, by rw [hi, hπ_i0]⟩
      · let u : U1 := ⟨j, Finset.mem_sdiff.2 ⟨h0, by simp [hi]⟩⟩
        exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨u, rfl, by rw [hπ_U1 u]⟩
    · by_cases hj : j = j0
      · exact Or.inr <| Or.inl ⟨hj, by rw [hj, hπ_j0]⟩
      · let v : V2 := ⟨j, Finset.mem_sdiff.2 ⟨h1, by simp [hj]⟩⟩
        exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr
          ⟨v, rfl, by rw [hπ_V2 v]⟩
    · by_cases hk : j = k0
      · exact Or.inr <| Or.inr <| Or.inl ⟨hk, by rw [hk, hπ_k0]⟩
      · let u : U2 := ⟨j, Finset.mem_sdiff.2 ⟨h2, by simp [hk]⟩⟩
        exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
          ⟨u, rfl, by rw [hπ_U2 u]⟩
    · by_cases hl : j = l0
      · exact Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨hl, by rw [hl, hπ_l0]⟩
      · let v : V1 := ⟨j, Finset.mem_sdiff.2 ⟨h3, by simp [hl]⟩⟩
        exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
          ⟨v, rfl, by rw [hπ_V1 v]⟩
  -- Exact fiber characterizations.
  have hfiber_mid (x : Fin (4 * n + 1)) : π x = ⟨2 * n, by omega⟩ ↔ x = mid := by
    constructor
    · intro hx; by_contra hne
      have hv : (π x).val = 2 * n := congrArg Fin.val hx
      rcases hπ_cases x hne with
        ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨u, _, h⟩ | ⟨v, _, h⟩ | ⟨u, _, h⟩ | ⟨v, _, h⟩
      all_goals omega
    · rintro rfl; exact hπ_mid
  -- Exact formula for `fanPoly n (y ∘ π)`!
  have hminor_poly (y : Fin (2 * n + 1) → Bool) :
      fanPoly n (y ∘ π) =
        -2 * bitVal ℝ (y ⟨0, by omega⟩) +
        (2 + 2 * (2 * (n : ℝ))⁻¹) * bitVal ℝ (y ⟨1, by omega⟩) +
        ∑ r : Fin (2 * n + 1) with 2 ≤ r.val ∧ r.val < 2 * n,
          (2 * (n : ℝ))⁻¹ * bitVal ℝ (y r) := by
    -- Group the sum over `Fin (4n + 1)` by the 6 disjoint sets + `{mid}`!
    have hlin_val (b : Fin 4) (j : Fin (4 * n + 1)) (hj : j ∈ B b) :
        fanLinWeight n j = if b.val < 2 then -1 else 1 + (2 * (n : ℝ))⁻¹ := by
      rcases Finset.mem_image.1 hj with ⟨r, _, rfl⟩; exact fanLinWeight_block n b r
    have hquad_val (b : Fin 4) (j : Fin (4 * n + 1)) (hj : j ∈ B b) :
        fanQuadWeight n j = if b = 0 ∨ b = 2 then 2 * (n : ℝ) else -(2 * (n : ℝ)) := by
      rcases Finset.mem_image.1 hj with ⟨r, _, rfl⟩; exact fanQuadWeight_block n b r
    have hdecomp (F : Fin (4 * n + 1) → ℝ) (hFmid : F mid = 0) :
        ∑ x : Fin (4 * n + 1), F x =
          (F i0 + F j0) + (F k0 + F l0) +
          (∑ u : U1, (F u.1 + F (f1 u).1)) +
          (∑ u : U2, (F u.1 + F (f2 u).1)) := by
      have hpart : (Finset.univ : Finset (Fin (4 * n + 1))) =
          B 0 ∪ B 1 ∪ B 2 ∪ B 3 ∪ {mid} := by
        ext x; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_singleton, true_iff]
        by_cases hx : x = mid
        · exact Or.inr hx
        · rcases hmem_B x hx with h | h | h | h <;> tauto
      rw [hpart, Finset.sum_union (by simp [hmid_notB]), Finset.sum_singleton, hFmid, add_zero,
        Finset.sum_union (by simp only [Finset.disjoint_union_left]; exact
          ⟨⟨hB_disj 0 3 (by decide), hB_disj 1 3 (by decide)⟩, hB_disj 2 3 (by decide)⟩),
        Finset.sum_union (by simp only [Finset.disjoint_union_left]; exact
          ⟨hB_disj 0 2 (by decide), hB_disj 1 2 (by decide)⟩),
        Finset.sum_union (hB_disj 0 1 (by decide))]
      have hB0 : ∑ x ∈ B 0, F x = F i0 + ∑ u : U1, F u.1 := by
        rw [← Finset.add_sum_erase _ _ hi0B, Finset.sum_coe_sort U1]
        congr 2; ext x; simp [U1, Finset.mem_erase, and_comm]
      have hB1 : ∑ x ∈ B 1, F x = F j0 + ∑ u : U2, F (f2 u).1 := by
        rw [← Finset.add_sum_erase _ _ hj0B]; congr 1
        rw [show (B 1).erase j0 = V2 by ext x; simp [V2, Finset.mem_erase, and_comm],
          ← Finset.sum_coe_sort V2, ← f2.sum_comp (fun v : V2 => F v.1)]
      have hB2 : ∑ x ∈ B 2, F x = F k0 + ∑ u : U2, F u.1 := by
        rw [← Finset.add_sum_erase _ _ hk0B, Finset.sum_coe_sort U2]
        congr 2; ext x; simp [U2, Finset.mem_erase, and_comm]
      have hB3 : ∑ x ∈ B 3, F x = F l0 + ∑ u : U1, F (f1 u).1 := by
        rw [← Finset.add_sum_erase _ _ hl0B]; congr 1
        rw [show (B 3).erase l0 = V1 by ext x; simp [V1, Finset.mem_erase, and_comm],
          ← Finset.sum_coe_sort V1, ← f1.sum_comp (fun v : V1 => F v.1)]
      rw [hB0, hB1, hB2, hB3, Finset.sum_add_distrib, Finset.sum_add_distrib]; ring
    have hquad0 : ∑ x : Fin (4 * n + 1),
        fanQuadWeight n x * bitVal ℝ (y (π x)) * bitVal ℝ (y (π mid)) = 0 := by
      rw [hdecomp _ (by simp only [mid, fanQuadWeight_last, zero_mul])]
      have h1 : fanQuadWeight n i0 * bitVal ℝ (y (π i0)) * bitVal ℝ (y (π mid)) +
          fanQuadWeight n j0 * bitVal ℝ (y (π j0)) * bitVal ℝ (y (π mid)) = 0 := by
        rw [hquad_val 0 i0 hi0B, hquad_val 1 j0 hj0B, hπ_i0, hπ_j0]; simp
      have h2 : fanQuadWeight n k0 * bitVal ℝ (y (π k0)) * bitVal ℝ (y (π mid)) +
          fanQuadWeight n l0 * bitVal ℝ (y (π l0)) * bitVal ℝ (y (π mid)) = 0 := by
        rw [hquad_val 2 k0 hk0B, hquad_val 3 l0 hl0B, hπ_k0, hπ_l0]; simp
      have h3 : ∑ u : U1, (fanQuadWeight n u.1 * bitVal ℝ (y (π u.1)) * bitVal ℝ (y (π mid)) +
          fanQuadWeight n (f1 u).1 * bitVal ℝ (y (π (f1 u).1)) * bitVal ℝ (y (π mid))) = 0 := by
        refine Finset.sum_eq_zero fun u _ => ?_
        have hpi : π (f1 u).1 = π u.1 := by
          rw [hπ_V1 (f1 u), hπ_U1 u]; exact Fin.ext (by simp)
        rw [hquad_val 0 u.1 (Finset.mem_sdiff.1 u.2).1,
          hquad_val 3 (f1 u).1 (Finset.mem_sdiff.1 (f1 u).2).1, hpi]; simp
      have h4 : ∑ u : U2, (fanQuadWeight n u.1 * bitVal ℝ (y (π u.1)) * bitVal ℝ (y (π mid)) +
          fanQuadWeight n (f2 u).1 * bitVal ℝ (y (π (f2 u).1)) * bitVal ℝ (y (π mid))) = 0 := by
        refine Finset.sum_eq_zero fun u _ => ?_
        have hpi : π (f2 u).1 = π u.1 := by
          rw [hπ_V2 (f2 u), hπ_U2 u]; exact Fin.ext (by simp)
        rw [hquad_val 2 u.1 (Finset.mem_sdiff.1 u.2).1,
          hquad_val 1 (f2 u).1 (Finset.mem_sdiff.1 (f2 u).2).1, hpi]; simp
      rw [h1, h2, h3, h4]; ring
    have hlin_eq : ∑ x : Fin (4 * n + 1), fanLinWeight n x * bitVal ℝ (y (π x)) =
        -2 * bitVal ℝ (y ⟨0, by omega⟩) +
        (2 + 2 * (2 * (n : ℝ))⁻¹) * bitVal ℝ (y ⟨1, by omega⟩) +
        ∑ r : Fin (2 * n + 1) with 2 ≤ r.val ∧ r.val < 2 * n,
          (2 * (n : ℝ))⁻¹ * bitVal ℝ (y r) := by
      rw [hdecomp _ (by simp only [mid, fanLinWeight_last, zero_mul])]
      have h1 : fanLinWeight n i0 * bitVal ℝ (y (π i0)) +
          fanLinWeight n j0 * bitVal ℝ (y (π j0)) = -2 * bitVal ℝ (y ⟨0, by omega⟩) := by
        rw [hlin_val 0 i0 hi0B, hlin_val 1 j0 hj0B, hπ_i0, hπ_j0]; simp; ring
      have h2 : fanLinWeight n k0 * bitVal ℝ (y (π k0)) +
          fanLinWeight n l0 * bitVal ℝ (y (π l0)) =
          (2 + 2 * (2 * (n : ℝ))⁻¹) * bitVal ℝ (y ⟨1, by omega⟩) := by
        rw [hlin_val 2 k0 hk0B, hlin_val 3 l0 hl0B, hπ_k0, hπ_l0]; simp; ring
      have h3 : ∑ u : U1, (fanLinWeight n u.1 * bitVal ℝ (y (π u.1)) +
          fanLinWeight n (f1 u).1 * bitVal ℝ (y (π (f1 u).1))) =
          ∑ r : Fin (2 * n + 1) with 2 ≤ r.val ∧ r.val < n + 1,
            (2 * (n : ℝ))⁻¹ * bitVal ℝ (y r) := by
        refine Finset.sum_bij (fun u _ => (⟨2 + (eU1 u).val, by omega⟩ : Fin (2 * n + 1)))
          ?_ ?_ ?_ ?_
        · intro u _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have := (eU1 u).isLt; omega
        · intro u₁ _ u₂ _ h; apply eU1.injective; apply Fin.ext
          simp only [Fin.mk.injEq] at h; omega
        · intro r hr
          have hrc := (Finset.mem_filter.1 hr).2
          refine ⟨eU1.symm ⟨r.val - 2, by omega⟩, Finset.mem_univ _, Fin.ext ?_⟩
          simp only [Equiv.apply_symm_apply]; omega
        · intro u _
          have hpi : π (f1 u).1 = π u.1 := by
            rw [hπ_V1 (f1 u), hπ_U1 u]; exact Fin.ext (by simp)
          rw [hlin_val 0 u.1 (Finset.mem_sdiff.1 u.2).1,
            hlin_val 3 (f1 u).1 (Finset.mem_sdiff.1 (f1 u).2).1, hpi, hπ_U1 u]; simp; ring
      have h4 : ∑ u : U2, (fanLinWeight n u.1 * bitVal ℝ (y (π u.1)) +
          fanLinWeight n (f2 u).1 * bitVal ℝ (y (π (f2 u).1))) =
          ∑ r : Fin (2 * n + 1) with n + 1 ≤ r.val ∧ r.val < 2 * n,
            (2 * (n : ℝ))⁻¹ * bitVal ℝ (y r) := by
        refine Finset.sum_bij (fun u _ => (⟨n + 1 + (eU2 u).val, by omega⟩ : Fin (2 * n + 1)))
          ?_ ?_ ?_ ?_
        · intro u _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have := (eU2 u).isLt; omega
        · intro u₁ _ u₂ _ h; apply eU2.injective; apply Fin.ext
          simp only [Fin.mk.injEq] at h; omega
        · intro r hr
          have hrc := (Finset.mem_filter.1 hr).2
          refine ⟨eU2.symm ⟨r.val - (n + 1), by omega⟩, Finset.mem_univ _, Fin.ext ?_⟩
          simp only [Equiv.apply_symm_apply]; omega
        · intro u _
          have hpi : π (f2 u).1 = π u.1 := by
            rw [hπ_V2 (f2 u), hπ_U2 u]; exact Fin.ext (by simp)
          rw [hlin_val 2 u.1 (Finset.mem_sdiff.1 u.2).1,
            hlin_val 1 (f2 u).1 (Finset.mem_sdiff.1 (f2 u).2).1, hpi, hπ_U2 u]; simp; ring
      rw [h1, h2, h3, h4, add_assoc]
      congr 1
      have hdisj_r : Disjoint
          (Finset.univ.filter fun r : Fin (2 * n + 1) => 2 ≤ r.val ∧ r.val < n + 1)
          (Finset.univ.filter fun r : Fin (2 * n + 1) => n + 1 ≤ r.val ∧ r.val < 2 * n) := by
        rw [Finset.disjoint_filter]; intro r _ h1 h2; omega
      rw [← Finset.sum_union hdisj_r]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext r; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [fanPoly]
    change (∑ x : Fin (4 * n + 1), fanLinWeight n x * bitVal ℝ (y (π x))) +
        (∑ x : Fin (4 * n + 1), fanQuadWeight n x * bitVal ℝ (y (π x)) * bitVal ℝ (y (π mid))) = _
    rw [hlin_eq, hquad0, add_zero]
  -- Verify the 4 properties of `π`!
  refine ⟨π, hfiber_mid, ?_, ?_, ⟨i0, fun h => hmid_notB 0 (h ▸ hi0B), hi0I, ?_⟩⟩
  · -- Property (2): every `r ≠ 2n` has fiber of size `2` with `≤ 1` element in `I`.
    intro r hr
    have hr_lt : r.val < 2 * n := by
      have := r.isLt; have : r.val ≠ 2 * n := fun h => hr (Fin.ext h); omega
    have hpair_ok {x y : Fin (4 * n + 1)} (hne : x ≠ y) (hnot : ¬(x ∈ I ∧ y ∈ I))
        (hfib : (Finset.univ.filter fun j => π j = r) = {x, y}) :
        (Finset.univ.filter fun j => π j = r).card = 2 ∧
          ((Finset.univ.filter fun j => π j = r) ∩ I).card ≤ 1 := by
      rw [hfib, Finset.card_pair hne]
      refine ⟨rfl, ?_⟩
      by_contra hgt; push Not at hgt
      have heq2 : (({x, y} ∩ I : Finset _)) = {x, y} :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left
          (by rw [Finset.card_pair hne]; omega)
      exact hnot ⟨(Finset.mem_inter.1 (by rw [heq2]; simp)).2,
        (Finset.mem_inter.1 (by rw [heq2]; simp)).2⟩
    by_cases hr0 : r.val = 0
    · refine hpair_ok (hB_ne (by decide) hi0B hj0B) (fun h => hi0I h.1) ?_
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      refine ⟨fun hj => ?_, ?_⟩
      · have hne_m : j ≠ mid := fun h => by rw [h, hπ_mid] at hj; rw [← hj] at hr0; omega
        have hv : (π j).val = 0 := by rw [hj, hr0]
        rcases hπ_cases j hne_m with
          ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        all_goals omega
      · rintro (rfl | rfl)
        · exact hπ_i0.trans (Fin.ext hr0.symm)
        · exact hπ_j0.trans (Fin.ext hr0.symm)
    · by_cases hr1 : r.val = 1
      · refine hpair_ok (hB_ne (by decide) hk0B hl0B) (fun h => hk0I h.1) ?_
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        refine ⟨fun hj => ?_, ?_⟩
        · have hne_m : j ≠ mid := fun h => by rw [h, hπ_mid] at hj; rw [← hj] at hr1; omega
          have hv : (π j).val = 1 := by rw [hj, hr1]
          rcases hπ_cases j hne_m with
            ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩
          all_goals omega
        · rintro (rfl | rfl)
          · exact hπ_k0.trans (Fin.ext hr1.symm)
          · exact hπ_l0.trans (Fin.ext hr1.symm)
      · by_cases hmid_r : r.val < n + 1
        · let u : U1 := eU1.symm ⟨r.val - 2, by omega⟩
          refine hpair_ok (hB_ne (by decide) (Finset.mem_sdiff.1 u.2).1
            (Finset.mem_sdiff.1 (f1 u).2).1) (hf1 u) ?_
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton]
          refine ⟨fun hj => ?_, ?_⟩
          · have hne_m : j ≠ mid := fun h => by rw [h, hπ_mid] at hj; rw [← hj] at hr_lt; omega
            have hv : (π j).val = r.val := congrArg Fin.val hj
            rcases hπ_cases j hne_m with
              ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨u', rfl, h⟩ | ⟨v', rfl, h⟩ |
              ⟨_, _, h⟩ | ⟨_, _, h⟩
            all_goals try omega
            · left
              have heq : eU1 u' = ⟨r.val - 2, by omega⟩ := Fin.ext (by dsimp only; omega)
              exact congrArg Subtype.val
                (eU1.injective (heq.trans (Equiv.apply_symm_apply _ _).symm))
            · right
              have heq : eU1 (f1.symm v') = ⟨r.val - 2, by omega⟩ :=
                Fin.ext (by dsimp only; omega)
              have hf1eq : f1.symm v' = u :=
                eU1.injective (heq.trans (Equiv.apply_symm_apply _ _).symm)
              exact congrArg Subtype.val ((Equiv.symm_apply_eq f1).1 hf1eq)
          · rintro (rfl | rfl)
            · rw [hπ_U1 u]; apply Fin.ext; simp [u]; omega
            · rw [hπ_V1 (f1 u)]; apply Fin.ext; simp [u]; omega
        · let u : U2 := eU2.symm ⟨r.val - (n + 1), by omega⟩
          refine hpair_ok (hB_ne (by decide) (Finset.mem_sdiff.1 u.2).1
            (Finset.mem_sdiff.1 (f2 u).2).1) (hf2 u) ?_
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton]
          refine ⟨fun hj => ?_, ?_⟩
          · have hne_m : j ≠ mid := fun h => by rw [h, hπ_mid] at hj; rw [← hj] at hr_lt; omega
            have hv : (π j).val = r.val := congrArg Fin.val hj
            rcases hπ_cases j hne_m with
              ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨u', _, h⟩ | ⟨v', _, h⟩ |
              ⟨u', rfl, h⟩ | ⟨v', rfl, h⟩
            all_goals try omega
            · left
              have heq : eU2 u' = ⟨r.val - (n + 1), by omega⟩ := Fin.ext (by dsimp only; omega)
              exact congrArg Subtype.val
                (eU2.injective (heq.trans (Equiv.apply_symm_apply _ _).symm))
            · right
              have heq : eU2 (f2.symm v') = ⟨r.val - (n + 1), by omega⟩ :=
                Fin.ext (by dsimp only; omega)
              have hf2eq : f2.symm v' = u :=
                eU2.injective (heq.trans (Equiv.apply_symm_apply _ _).symm)
              exact congrArg Subtype.val ((Equiv.symm_apply_eq f2).1 hf2eq)
          · rintro (rfl | rfl)
            · rw [hπ_U2 u]; apply Fin.ext; simp [u]; omega
            · rw [hπ_V2 (f2 u)]; apply Fin.ext; simp [u]; omega
  · -- Property (3): `π(mid)` has influence `0` in `minor (fanFunction n) π`.
    rw [hπ_mid, biasedInfluence_eq_update]
    simp only [bernoulliAverage]
    refine Finset.sum_eq_zero fun y _ => ?_
    have heq : minor (fanFunction n) π (Function.update y ⟨2 * n, by omega⟩ true) =
        minor (fanFunction n) π (Function.update y ⟨2 * n, by omega⟩ false) := by
      simp only [minor, fanFunction]; congr 1
      change fanPoly n (Function.update y ⟨2 * n, by omega⟩ true ∘ π) =
        fanPoly n (Function.update y ⟨2 * n, by omega⟩ false ∘ π)
      have h0ne : (⟨0, by omega⟩ : Fin (2 * n + 1)) ≠ ⟨2 * n, by omega⟩ := by simp; omega
      have h1ne : (⟨1, by omega⟩ : Fin (2 * n + 1)) ≠ ⟨2 * n, by omega⟩ := by simp; omega
      rw [hminor_poly, hminor_poly, Function.update_of_ne h0ne, Function.update_of_ne h1ne,
        Function.update_of_ne h0ne, Function.update_of_ne h1ne]
      congr 1
      refine Finset.sum_congr rfl fun r hr => ?_
      have hne : r ≠ ⟨2 * n, by omega⟩ := fun h => by
        have := (Finset.mem_filter.1 hr).2.2; rw [h] at this; simp at this
      simp [Function.update_of_ne hne]
    simp only [boolReal_eq_bitVal, heq, sub_self, zero_pow two_ne_zero, mul_zero]
  · rw [hπ_i0]; exact adversary_fan_minor_coord0_inf hn π hminor_poly

/-- **Claim 4.2** (`polynomials/s.adversary-quadratic-ptf.tex:12-29`): for `n ≥ 1`, `4n` has
uniform influence `≥ 1/24 - 1 / (4 √(2n + 1))`, yet for every `I` of size `≤ n - 1` a minor map
isolates `4n`, avoids collisions in `I`, kills `π(4n)`'s influence, and boosts some `i ∉ I`. -/
theorem adversary_fan {n : ℕ} (hn : 1 ≤ n) :
    let mid : Fin (4 * n + 1) := ⟨4 * n, by omega⟩
    (1 / 24 : ℝ) - (4 * Real.sqrt ((2 * n + 1 : ℕ) : ℝ))⁻¹ ≤
        biasedInfluence (1 / 2) (boolReal (fanFunction n)) mid ∧
      ∀ I : Finset (Fin (4 * n + 1)), I.card ≤ n - 1 →
        ∃ π : Fin (4 * n + 1) → Fin (2 * n + 1),
          (∀ j : Fin (4 * n + 1), π j = ⟨2 * n, by omega⟩ ↔ j = mid) ∧
          (∀ r : Fin (2 * n + 1), r ≠ ⟨2 * n, by omega⟩ →
            (Finset.univ.filter fun j => π j = r).card = 2 ∧
            ((Finset.univ.filter fun j => π j = r) ∩ I).card ≤ 1) ∧
          biasedInfluence (1 / 2) (boolReal (minor (fanFunction n) π)) (π mid) = 0 ∧
          ∃ i : Fin (4 * n + 1), i ≠ mid ∧ i ∉ I ∧
            (1 / 2 : ℝ) - (2 : ℝ)⁻¹ ^ (2 * n - 1) ≤
              biasedInfluence (1 / 2) (boolReal (minor (fanFunction n) π)) (π i) :=
  ⟨adversary_fan_influence hn, fun I hI => adversary_fan_minor hn I hI⟩

end Papers.arxiv_2604_22742

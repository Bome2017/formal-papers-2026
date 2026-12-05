module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pieter Thijs Eendebak, "A divisibility
   theorem for odd $J$-characteristics of two-level designs", arXiv:2607.09478,
   https://arxiv.org/abs/2607.09478v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Papers.arxiv_2607_09478.Divisibility
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Sharpness via the Even-Weight Half-Fraction and Non-Vacuity

This module formalizes Section 5 of Pieter Thijs Eendebak, *"A divisibility theorem for odd
$J$-characteristics of two-level designs"* (`arXiv:2607.09478v1` / `arXiv:2607.09478`), together
with concrete intended-domain witnesses verifying joint satisfiability of the main theorem and
corollary hypotheses.

## Main declarations

- `Papers.arxiv_2607_09478.evenWeightHalfFraction` and
  `Papers.arxiv_2607_09478.evenWeightDesign`: the even-weight half-fraction
  $H_q = \{x \in \{-1, +1\}^q : \chi_{[q]}(x) = +1\}$ and its multiplicity-one design.
- `Papers.arxiv_2607_09478.card_evenWeightHalfFraction`,
  `Papers.arxiv_2607_09478.designJChar_evenWeightDesign_univ`,
  `Papers.arxiv_2607_09478.designJChar_evenWeightDesign_eq_zero`, and
  `Papers.arxiv_2607_09478.evenWeightDesign_sharp`: $H_q$ has $2^{q-1}$ runs,
  $j_{H_q}([q]) = 2^{q-1}$, and $j_{H_q}(s) = 0$ for every $\varnothing \ne s \ne [q]$.
- `Papers.arxiv_2607_09478.evenWeightDesign_seven`: the regular $2^{7-1}_{\mathrm{VII}}$ design
  $H_7$ has $64$ runs, strength $6$, $J_5 \equiv 0$, and $J_7([7]) = 64$, demonstrating that the
  hypothesis $J_7 \equiv 0$ cannot be omitted at $N = 64$.
- `Papers.arxiv_2607_09478.evenWeightDesign_nine_attains_bound` and
  `Papers.arxiv_2607_09478.exists_evenOddDesign_vanishes_five_seven`: concrete $9$-factor
  designs inhabiting all hypotheses of `run_bound_of_strength_three` (attaining $N = 256$) and of
  strength-$3$ even–odd designs with $J_5 \equiv J_7 \equiv 0$.

## Source correspondence

- Proposition `prop:sharp` (`divisibility_arxiv.tex:278-293`):
  `evenWeightHalfFraction`, `evenWeightDesign`, `mem_evenWeightHalfFraction_iff_mem_ker`,
  `card_evenWeightHalfFraction`, `designJChar_evenWeightDesign_univ`,
  `designJChar_evenWeightDesign_eq_zero`, `evenWeightDesign_sharp`.
- Sharpness of $J_7 \equiv 0$ at $q = 7, N = 64$ (`divisibility_arxiv.tex:295-299`):
  `hasStrength_evenWeightDesign`, `evenWeightDesign_seven`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_09478

/-! ### Section 5: Even-weight half-fraction, sharpness, and non-vacuity -/

section Sharpness

private def singleFlip {n : ℕ} (i : Fin n) : Fin n → ℤˣ :=
  Function.update 1 i (-1)

private lemma singleFlip_mul_self {n : ℕ} (i : Fin n) :
    singleFlip i * singleFlip i = (1 : Fin n → ℤˣ) := by
  ext j
  by_cases hj : j = i
  · subst hj
    simp [singleFlip]
  · simp [singleFlip, hj]

private lemma walshChar_singleFlip {n : ℕ} (s : Finset (Fin n)) (i : Fin n) :
    walshChar s (singleFlip i) = if i ∈ s then -1 else 1 := by
  rw [walshChar_def]
  split_ifs with hi
  · rw [← Finset.mul_prod_erase s _ hi]
    have hrest : (∏ j ∈ s.erase i, singleFlip i j) = 1 := by
      refine Finset.prod_eq_one fun j hj ↦ ?_
      simp [singleFlip, Finset.ne_of_mem_erase hj]
    rw [hrest, mul_one]
    simp [singleFlip]
  · refine Finset.prod_eq_one fun j hj ↦ ?_
    have hji : j ≠ i := fun h ↦ hi (h ▸ hj)
    simp [singleFlip, hji]

private def parityHalfFraction {n : ℕ} (s₀ : Finset (Fin n)) : Finset (Fin n → ℤˣ) :=
  Finset.univ.filter fun x ↦ walshChar s₀ x = 1

private lemma card_parityHalfFraction {n : ℕ} {s₀ : Finset (Fin n)} (hs₀ : s₀ ≠ ∅) :
    (parityHalfFraction s₀).card = 2 ^ (n - 1) := by
  obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr hs₀
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (by rintro rfl; exact Fin.elim0 i₀)
  let negSet : Finset (Fin n → ℤˣ) := Finset.univ.filter fun x ↦ walshChar s₀ x = -1
  have hbij : (parityHalfFraction s₀).card = negSet.card := by
    refine Finset.card_bij (fun x _ ↦ singleFlip i₀ * x) ?_ ?_ ?_
    · intro x hx
      rw [parityHalfFraction, Finset.mem_filter] at hx
      dsimp [negSet]
      simp [walshChar_mul, walshChar_singleFlip, hi₀, hx.2]
    · intro x₁ _ x₂ _ h
      exact mul_left_cancel h
    · intro y hy
      dsimp [negSet] at hy
      rw [Finset.mem_filter] at hy
      refine ⟨singleFlip i₀ * y, ?_, ?_⟩
      · simp [parityHalfFraction, walshChar_mul, walshChar_singleFlip, hi₀, hy.2]
      · rw [← mul_assoc, singleFlip_mul_self, one_mul]
  have hdisj : Disjoint (parityHalfFraction s₀) negSet := by
    dsimp [parityHalfFraction, negSet]
    rw [Finset.disjoint_filter]
    intro x _ h1 h2
    have : (1 : ℤˣ) = -1 := h1.symm.trans h2
    exact absurd this (by decide)
  have hunion : parityHalfFraction s₀ ∪ negSet = Finset.univ := by
    ext x
    dsimp [parityHalfFraction, negSet]
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact Int.units_eq_one_or (walshChar s₀ x)
  have hcard_univ : (Finset.univ : Finset (Fin n → ℤˣ)).card = 2 ^ n := by
    simp [Fintype.card_units_int]
  have hsum : (parityHalfFraction s₀).card + negSet.card = 2 ^ n := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, hcard_univ]
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn1, pow_succ']
  omega

private lemma designJChar_parityHalfFraction_self {n : ℕ} {s₀ : Finset (Fin n)} (hs₀ : s₀ ≠ ∅) :
    designJChar (parityHalfFraction s₀).val s₀ = (2 : ℤ) ^ (n - 1) := by
  rw [designJChar_def]
  change (∑ x ∈ parityHalfFraction s₀, (walshChar s₀ x : ℤ)) = (2 : ℤ) ^ (n - 1)
  have h1 : (∑ x ∈ parityHalfFraction s₀, (walshChar s₀ x : ℤ)) =
      ∑ _ ∈ parityHalfFraction s₀, (1 : ℤ) := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [parityHalfFraction, Finset.mem_filter] at hx
    simp [hx.2]
  rw [h1, Finset.sum_const, card_parityHalfFraction hs₀]
  simp

private lemma sum_neg_involution_eq_zero {α : Type*} (S : Finset α)
    (g : α → α) (hg_mem : ∀ x ∈ S, g x ∈ S) (hg_inv : ∀ x ∈ S, g (g x) = x)
    (ϕ : α → ℤ) (hϕ : ∀ x ∈ S, ϕ (g x) = -ϕ x) :
    (∑ x ∈ S, ϕ x) = 0 := by
  have hbij : (∑ x ∈ S, ϕ (g x)) = ∑ x ∈ S, ϕ x := by
    refine Finset.sum_bij (fun x _ ↦ g x) hg_mem ?_ ?_ (fun _ _ ↦ rfl)
    · intro x₁ hx₁ x₂ hx₂ h
      calc
        x₁ = g (g x₁) := (hg_inv x₁ hx₁).symm
        _ = g (g x₂) := by rw [h]
        _ = x₂ := hg_inv x₂ hx₂
    · intro y hy
      exact ⟨g y, hg_mem y hy, hg_inv y hy⟩
  have hneg : (∑ x ∈ S, ϕ (g x)) = -∑ x ∈ S, ϕ x := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl hϕ
  linarith

private lemma designJChar_parityHalfFraction_eq_zero {n : ℕ} {s₀ s : Finset (Fin n)}
    (hs_ne : s ≠ ∅) (hs_ne_s₀ : s ≠ s₀) :
    designJChar (parityHalfFraction s₀).val s = 0 := by
  rw [designJChar_def]
  change (∑ x ∈ parityHalfFraction s₀, (walshChar s x : ℤ)) = 0
  by_cases hsub : s ⊆ s₀
  · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hs_ne
    have hnot : ∃ k ∈ s₀, k ∉ s := by
      by_contra! hall
      exact hs_ne_s₀ (Finset.Subset.antisymm hsub hall)
    obtain ⟨k, hk_s₀, hk_s⟩ := hnot
    let v := singleFlip i * singleFlip k
    have hv_mul : v * v = 1 := by
      dsimp [v]
      calc
        (singleFlip i * singleFlip k) * (singleFlip i * singleFlip k)
            = (singleFlip i * singleFlip i) * (singleFlip k * singleFlip k) := by
              ext j; simp [mul_left_comm, mul_comm]
        _ = 1 := by rw [singleFlip_mul_self, singleFlip_mul_self, one_mul]
    have hv_s₀ : walshChar s₀ v = 1 := by
      simp [v, walshChar_mul, walshChar_singleFlip, hsub hi, hk_s₀]
    have hv_s : walshChar s v = -1 := by
      simp [v, walshChar_mul, walshChar_singleFlip, hi, hk_s]
    refine sum_neg_involution_eq_zero (parityHalfFraction s₀) (fun x ↦ v * x) ?_ ?_ _ ?_
    · intro x hx
      rw [parityHalfFraction, Finset.mem_filter] at hx ⊢
      exact ⟨Finset.mem_univ _, by rw [walshChar_mul, hv_s₀, hx.2, one_mul]⟩
    · intro x _
      rw [← mul_assoc, hv_mul, one_mul]
    · intro x _
      rw [walshChar_mul, hv_s, Units.val_mul, Units.val_neg, Units.val_one, neg_one_mul]
  · rw [Finset.not_subset] at hsub
    obtain ⟨k, hk_s, hk_s₀⟩ := hsub
    let v := singleFlip k
    have hv_s₀ : walshChar s₀ v = 1 := by simp [v, walshChar_singleFlip, hk_s₀]
    have hv_s : walshChar s v = -1 := by simp [v, walshChar_singleFlip, hk_s]
    refine sum_neg_involution_eq_zero (parityHalfFraction s₀) (fun x ↦ v * x) ?_ ?_ _ ?_
    · intro x hx
      rw [parityHalfFraction, Finset.mem_filter] at hx ⊢
      exact ⟨Finset.mem_univ _, by rw [walshChar_mul, hv_s₀, hx.2, one_mul]⟩
    · intro x _
      rw [← mul_assoc, singleFlip_mul_self, one_mul]
    · intro x _
      rw [walshChar_mul, hv_s, Units.val_mul, Units.val_neg, Units.val_one, neg_one_mul]

/-- The even-weight half-fraction $H_q = \{x \in \{-1, +1\}^q : \chi_{[q]}(x) = +1\}$. -/
def evenWeightHalfFraction (q : ℕ) : Finset (Fin q → ℤˣ) :=
  Finset.univ.filter fun x ↦ walshChar Finset.univ x = 1

lemma evenWeightHalfFraction_def (q : ℕ) :
    evenWeightHalfFraction q = Finset.univ.filter fun x ↦ walshChar Finset.univ x = 1 := by
  rfl

@[simp, grind =]
lemma mem_evenWeightHalfFraction_iff {q : ℕ} (x : Fin q → ℤˣ) :
    x ∈ evenWeightHalfFraction q ↔ walshChar Finset.univ x = 1 := by
  simp [evenWeightHalfFraction_def]

/-- Characterization of $H_q$ as the kernel of the top Walsh–Hadamard character homomorphism
$x \mapsto \chi_{[q]}(x)$ from $(\{-1, +1\}^q, \cdot)$ to $\{-1, +1\}$. -/
lemma mem_evenWeightHalfFraction_iff_mem_ker {q : ℕ} (x : Fin q → ℤˣ) :
    x ∈ evenWeightHalfFraction q ↔ x ∈ (walshCharHom (Finset.univ : Finset (Fin q))).ker := by
  simp [MonoidHom.mem_ker]

/-- The even-weight half-fraction $H_q$ viewed as a multiplicity-one two-level design on $q$
factors. -/
def evenWeightDesign (q : ℕ) : Multiset (Fin q → ℤˣ) :=
  (evenWeightHalfFraction q).val

lemma evenWeightDesign_def (q : ℕ) :
    evenWeightDesign q = (evenWeightHalfFraction q).val := by
  rfl

private lemma univ_fin_ne_empty {q : ℕ} (hq : 1 ≤ q) :
    (Finset.univ : Finset (Fin q)) ≠ ∅ :=
  Finset.nonempty_iff_ne_empty.mp ⟨⟨0, hq⟩, Finset.mem_univ _⟩

/-- For every $q \ge 1$, the even-weight half-fraction $H_q$ contains $2^{q-1}$ runs. -/
theorem card_evenWeightHalfFraction {q : ℕ} (hq : 1 ≤ q) :
    (evenWeightHalfFraction q).card = 2 ^ (q - 1) :=
  card_parityHalfFraction (univ_fin_ne_empty hq)

@[simp]
lemma card_evenWeightDesign {q : ℕ} (hq : 1 ≤ q) :
    (evenWeightDesign q).card = 2 ^ (q - 1) := by
  rw [evenWeightDesign_def, Finset.card_val, card_evenWeightHalfFraction hq]

/-- For every $q \ge 1$, the top $J$-characteristic of $H_q$ equals $2^{q-1}$. -/
theorem designJChar_evenWeightDesign_univ {q : ℕ} (hq : 1 ≤ q) :
    designJChar (evenWeightDesign q) Finset.univ = (2 : ℤ) ^ (q - 1) :=
  designJChar_parityHalfFraction_self (univ_fin_ne_empty hq)

/-- For every $q \ge 1$ and every subset $\varnothing \ne s \ne [q]$, the $J$-characteristic
$j_{H_q}(s)$ vanishes. -/
theorem designJChar_evenWeightDesign_eq_zero {q : ℕ} {s : Finset (Fin q)}
    (hs_ne : s ≠ ∅) (hs_univ : s ≠ Finset.univ) :
    designJChar (evenWeightDesign q) s = 0 :=
  designJChar_parityHalfFraction_eq_zero hs_ne hs_univ

/-- Sharpness of the divisibility and run-size bounds: for every $q \ge 1$, the multiplicity-one
even-weight half-fraction $H_q$ has $2^{q-1}$ runs, $j_{H_q}([q]) = 2^{q-1}$, and $j_{H_q}(s) = 0$
for every $\varnothing \ne s \ne [q]$. -/
theorem evenWeightDesign_sharp {q : ℕ} (hq : 1 ≤ q) :
    (evenWeightDesign q).card = 2 ^ (q - 1) ∧
      designJChar (evenWeightDesign q) Finset.univ = (2 : ℤ) ^ (q - 1) ∧
      ∀ s : Finset (Fin q), s ≠ ∅ → s ≠ Finset.univ →
        designJChar (evenWeightDesign q) s = 0 :=
  ⟨card_evenWeightDesign hq, designJChar_evenWeightDesign_univ hq,
    fun _ hs_ne hs_univ ↦ designJChar_evenWeightDesign_eq_zero hs_ne hs_univ⟩

/-- For every $q \ge 1$, the even-weight half-fraction $H_q$ has strength $q - 1$. -/
theorem hasStrength_evenWeightDesign {q : ℕ} (hq : 1 ≤ q) :
    HasStrength (evenWeightDesign q) (q - 1) := by
  rw [hasStrength_iff_card]
  intro s hs1 hsq
  refine designJChar_evenWeightDesign_eq_zero ?_ ?_
  · exact (Finset.card_pos.mp hs1).ne_empty
  · intro huniv
    rw [huniv, Finset.card_fin] at hsq
    omega

/-- At $q = 7$, the regular $2^{7-1}_{\mathrm{VII}}$ fractional factorial design $H_7$ has $64$
runs, strength $6$ (hence strength $3$ and $J_5 \equiv 0$), and $J_7([7]) = 64$, showing that the
hypothesis $J_7 \equiv 0$ cannot be omitted at $N = 64$. -/
theorem evenWeightDesign_seven :
    (evenWeightDesign 7).card = 64 ∧
      HasStrength (evenWeightDesign 7) 6 ∧
      VanishesAtOrder (evenWeightDesign 7) 5 ∧
      designAbsJChar (evenWeightDesign 7) Finset.univ = 64 := by
  have hstr6 : HasStrength (evenWeightDesign 7) 6 :=
    hasStrength_evenWeightDesign (by decide : 1 ≤ 7)
  have h5 : VanishesAtOrder (evenWeightDesign 7) 5 := by
    have h := hstr6
    rw [hasStrength_iff] at h
    exact h 5 (by decide) (by decide)
  refine ⟨by simp, hstr6, h5, ?_⟩
  rw [designAbsJChar_def, designJChar_evenWeightDesign_univ (by decide : 1 ≤ 7)]
  norm_num

/-- At $q = 9$, the $256$-run even-weight half-fraction $H_9$ satisfies all hypotheses of
`run_bound_of_strength_three` jointly and attains the $256$-run threshold with
$\mathrm{minOddOrder}\,H_9 = 9$. -/
theorem evenWeightDesign_nine_attains_bound :
    (evenWeightDesign 9).card = 256 ∧
      HasStrength (evenWeightDesign 9) 3 ∧
      VanishesAtOrder (evenWeightDesign 9) 5 ∧
      VanishesAtOrder (evenWeightDesign 9) 7 ∧
      (∃ s : Finset (Fin 9), Odd s.card ∧ designJChar (evenWeightDesign 9) s ≠ 0) ∧
      minOddOrder (evenWeightDesign 9) = 9 := by
  have hstr8 : HasStrength (evenWeightDesign 9) 8 :=
    hasStrength_evenWeightDesign (by decide : 1 ≤ 9)
  have hstr3 : HasStrength (evenWeightDesign 9) 3 := hstr8.mono (by decide)
  have h5 : VanishesAtOrder (evenWeightDesign 9) 5 := by
    have h := hstr8; rw [hasStrength_iff] at h; exact h 5 (by decide) (by decide)
  have h7 : VanishesAtOrder (evenWeightDesign 9) 7 := by
    have h := hstr8; rw [hasStrength_iff] at h; exact h 7 (by decide) (by decide)
  have huniv_ne : designJChar (evenWeightDesign 9) Finset.univ ≠ 0 := by
    rw [designJChar_evenWeightDesign_univ (by decide : 1 ≤ 9)]
    norm_num
  have huniv_odd : Odd (Finset.univ : Finset (Fin 9)).card := by decide
  have hodd : ∃ s : Finset (Fin 9), Odd s.card ∧ designJChar (evenWeightDesign 9) s ≠ 0 :=
    ⟨Finset.univ, huniv_odd, huniv_ne⟩
  have hge9 : 9 ≤ minOddOrder (evenWeightDesign 9) :=
    nine_le_minOddOrder hstr3 h5 h7 hodd
  have hle9 : minOddOrder (evenWeightDesign 9) ≤ 9 := by
    simpa using minOddOrder_le huniv_odd huniv_ne
  exact ⟨by simp, hstr3, h5, h7, hodd, le_antisymm hle9 hge9⟩

/-- Joint non-vacuity of strength-$3$ even–odd designs with $J_5 \equiv J_7 \equiv 0$: there
exists a $512$-run strength-$3$ even–odd design on $9$ factors satisfying
$J_5 \equiv J_7 \equiv 0$. -/
theorem exists_evenOddDesign_vanishes_five_seven :
    ∃ A : Multiset (Fin 9 → ℤˣ),
      A.card = 512 ∧ IsEvenOddDesign A ∧ VanishesAtOrder A 5 ∧ VanishesAtOrder A 7 := by
  let s₄ : Finset (Fin 9) := {0, 1, 2, 3}
  have hs₄_card : s₄.card = 4 := by decide
  have hs₄_ne : s₄ ≠ ∅ := by decide
  let B : Multiset (Fin 9 → ℤˣ) := (parityHalfFraction s₄).val
  let A : Multiset (Fin 9 → ℤˣ) := B + evenWeightDesign 9
  have hcardB : B.card = 256 := by
    rw [Finset.card_val, card_parityHalfFraction hs₄_ne]
    norm_num
  have hcardH : (evenWeightDesign 9).card = 256 := by simp
  have hvanish : ∀ s : Finset (Fin 9), s ≠ ∅ → s ≠ s₄ → s ≠ Finset.univ →
      designJChar A s = 0 := by
    intro s hs0 hss4 hsuniv
    rw [designJChar_add, designJChar_parityHalfFraction_eq_zero hs0 hss4,
      designJChar_evenWeightDesign_eq_zero hs0 hsuniv, add_zero]
  have hstr3 : HasStrength A 3 := by
    rw [hasStrength_iff_card]
    intro s hs1 hs3
    refine hvanish s (Finset.card_pos.mp hs1).ne_empty ?_ ?_
    · intro h; rw [h, hs₄_card] at hs3; omega
    · intro h; rw [h, Finset.card_fin] at hs3; omega
  have h5 : VanishesAtOrder A 5 := by
    rw [vanishesAtOrder_iff]
    intro s hs
    refine hvanish s ?_ ?_ ?_
    · intro h; rw [h] at hs; simp at hs
    · intro h; rw [h, hs₄_card] at hs; omega
    · intro h; rw [h, Finset.card_fin] at hs; omega
  have h7 : VanishesAtOrder A 7 := by
    rw [vanishesAtOrder_iff]
    intro s hs
    refine hvanish s ?_ ?_ ?_
    · intro h; rw [h] at hs; simp at hs
    · intro h; rw [h, hs₄_card] at hs; omega
    · intro h; rw [h, Finset.card_fin] at hs; omega
  have heven : ∃ s : Finset (Fin 9), s ≠ ∅ ∧ Even s.card ∧ designJChar A s ≠ 0 := by
    refine ⟨s₄, hs₄_ne, by rw [hs₄_card]; decide, ?_⟩
    have hs₄_univ : s₄ ≠ Finset.univ := by
      intro h; have := congrArg Finset.card h; rw [hs₄_card, Finset.card_fin] at this; omega
    rw [designJChar_add, designJChar_parityHalfFraction_self hs₄_ne,
      designJChar_evenWeightDesign_eq_zero hs₄_ne hs₄_univ]
    norm_num
  have hodd : ∃ s : Finset (Fin 9), Odd s.card ∧ designJChar A s ≠ 0 := by
    refine ⟨Finset.univ, by decide, ?_⟩
    have huniv_s₄ : (Finset.univ : Finset (Fin 9)) ≠ s₄ := by
      intro h; have := congrArg Finset.card h; rw [hs₄_card, Finset.card_fin] at this; omega
    rw [designJChar_add,
      designJChar_parityHalfFraction_eq_zero (univ_fin_ne_empty (by decide)) huniv_s₄,
      designJChar_evenWeightDesign_univ (by decide : 1 ≤ 9)]
    norm_num
  have hevenOdd : IsEvenOddDesign A := by
    rw [isEvenOddDesign_iff]
    exact ⟨hstr3, heven, hodd⟩
  refine ⟨A, ?_, hevenOdd, h5, h7⟩
  simp [A, hcardB, hcardH]

end Sharpness

end Papers.arxiv_2607_09478

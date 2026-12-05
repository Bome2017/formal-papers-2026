module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Campbell, "On a conjecture
   concerning antipodal labelings for cycles", arXiv:2609.29477,
   https://arxiv.org/abs/2609.29477. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
public import Papers.arxiv_2609_29477.Defs

/-!
# Juan--Liu Upper Bound, the $C_4$ Base Case, and Remark 1 on $C_8$

This module formalizes:
* `juanLiuLabeling`: the explicit optimal antipodal labeling of $C_{4k}$ achieving span $2k^2 - 1$,
  establishing the Juan--Liu upper bound $\mathrm{an}(C_{4k}) \leq 2k^2 - 1$ (Equation (3),
  , Section 1, lines 119--124, and Section 2, lines 131--135, 430--432).
* `antipodalNumber_cycleGraph_four`: the base case $k = 1$ ($\mathrm{an}(C_4) = 1 = 2(1)^2 - 1$,
  Section 2, lines 190--198).
* `remarkSpanNineLabeling` and `remarkSpanSevenLabeling`: the two explicit antipodal labelings of
  $C_8$ analyzed in Remark 1 (, Section 2, lines 139--146), with spans $9$ and
  $7$ respectively.
-/

public section

namespace Papers.arxiv_2609_29477

open SimpleGraph

/-! ## Juan and Liu's optimal antipodal labeling of $C_{4k}$ -/

/-- Explicit optimal antipodal labeling of $C_{4k}$ achieving span $2k^2 - 1$
(Juan and Liu 2012, Theorem 9; Equation (3), ).
For $v \in V(C_{4k})$ with $v = 2k c + k b + m$ ($c, b \in \{0, 1\}$, $0 \leq m < k$),
this assigns label $m(2k + 1) + b k$. -/
def juanLiuLabeling (k : ℕ) (v : Fin (4 * k)) : ℕ :=
  (v.val % k) * (2 * k + 1) + ((v.val % (2 * k)) / k) * k

theorem juanLiuLabeling_def (k : ℕ) (v : Fin (4 * k)) :
    juanLiuLabeling k v = (v.val % k) * (2 * k + 1) + ((v.val % (2 * k)) / k) * k := by
  rfl

private theorem natDist_eq_add_sub' (a b : ℕ) :
    Nat.dist a b = (a - b) + (b - a) := by
  rfl

private theorem decomp_fin_four_mul {k : ℕ} (hk : 1 ≤ k) (v : Fin (4 * k)) :
    ∃ c b m : ℕ, c < 2 ∧ b < 2 ∧ m < k ∧
      v.val = c * (2 * k) + b * k + m ∧
      juanLiuLabeling k v = m * (2 * k + 1) + b * k := by
  let c := v.val / (2 * k)
  let r := v.val % (2 * k)
  let b := r / k
  let m := v.val % k
  refine ⟨c, b, m, ?_, ?_, ?_, ?_, rfl⟩
  · have hv : v.val < 2 * k * 2 := by
      have := v.isLt
      omega
    exact Nat.div_lt_of_lt_mul hv
  · have hr : r < k * 2 := by
      have : r < 2 * k := Nat.mod_lt v.val (by omega)
      omega
    exact Nat.div_lt_of_lt_mul hr
  · exact Nat.mod_lt v.val (by omega)
  · have hrm : r % k = m := by
      dsimp [r, m]
      exact Nat.mod_mod_of_dvd v.val ⟨2, by ring⟩
    have hr_eq : b * k + m = r := by
      rw [← hrm]
      have h := Nat.div_add_mod r k
      dsimp [b]
      linarith
    have hv_eq := Nat.div_add_mod v.val (2 * k)
    dsimp [c, r] at hv_eq hr_eq ⊢
    linarith

private theorem isAntipodal_step_of_le {k c₁ b₁ m₁ c₂ b₂ m₂ : ℕ}
    (hk : 1 ≤ k) (hc₁ : c₁ < 2) (hb₁ : b₁ < 2) (hm₁ : m₁ < k)
    (hc₂ : c₂ < 2) (hb₂ : b₂ < 2) (hm₂ : m₂ < k)
    (hne : c₁ * (2 * k) + b₁ * k + m₁ ≠ c₂ * (2 * k) + b₂ * k + m₂)
    (hm : m₁ ≤ m₂) :
    2 * k - min (Nat.dist (c₁ * (2 * k) + b₁ * k + m₁) (c₂ * (2 * k) + b₂ * k + m₂))
      (4 * k - Nat.dist (c₁ * (2 * k) + b₁ * k + m₁) (c₂ * (2 * k) + b₂ * k + m₂)) ≤
      Nat.dist (m₁ * (2 * k + 1) + b₁ * k) (m₂ * (2 * k + 1) + b₂ * k) := by
  rw [natDist_eq_add_sub', natDist_eq_add_sub']
  rcases eq_or_lt_of_le hm with rfl | hlt
  · have hmul : m₁ * (2 * k + 1) + b₁ * k - (m₁ * (2 * k + 1) + b₂ * k) +
        (m₁ * (2 * k + 1) + b₂ * k - (m₁ * (2 * k + 1) + b₁ * k)) =
        (b₁ * k - b₂ * k) + (b₂ * k - b₁ * k) := by omega
    rw [hmul]
    have hc₁' : c₁ = 0 ∨ c₁ = 1 := by omega
    have hb₁' : b₁ = 0 ∨ b₁ = 1 := by omega
    have hc₂' : c₂ = 0 ∨ c₂ = 1 := by omega
    have hb₂' : b₂ = 0 ∨ b₂ = 1 := by omega
    rcases hc₁' with rfl | rfl <;> rcases hb₁' with rfl | rfl <;>
      rcases hc₂' with rfl | rfl <;> rcases hb₂' with rfl | rfl <;> omega
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with hm_eq | hm_gt
    · change m₁ + 1 = m₂ at hm_eq
      have hmul : m₂ * (2 * k + 1) = m₁ * (2 * k + 1) + (2 * k + 1) := by
        rw [← hm_eq]
        ring
      rw [hmul]
      have hc₁' : c₁ = 0 ∨ c₁ = 1 := by omega
      have hb₁' : b₁ = 0 ∨ b₁ = 1 := by omega
      have hc₂' : c₂ = 0 ∨ c₂ = 1 := by omega
      have hb₂' : b₂ = 0 ∨ b₂ = 1 := by omega
      rcases hc₁' with rfl | rfl <;> rcases hb₁' with rfl | rfl <;>
        rcases hc₂' with rfl | rfl <;> rcases hb₂' with rfl | rfl <;> omega
    · have hgap : m₁ * (2 * k + 1) + 2 * (2 * k + 1) ≤ m₂ * (2 * k + 1) := by
        have h2 : m₁ + 2 ≤ m₂ := hm_gt
        nlinarith
      have hb₁_le : b₁ * k ≤ k := by nlinarith
      omega

/-- The Juan--Liu labeling `juanLiuLabeling k` is an antipodal labeling of $C_{4k}$ for every
$k \geq 1$. -/
theorem isAntipodalLabeling_juanLiuLabeling {k : ℕ} (hk : 1 ≤ k) :
    IsAntipodalLabeling (cycleGraph (4 * k)) (juanLiuLabeling k) := by
  rw [isAntipodalLabeling_iff_nat]
  intro u v huv
  rw [diam_cycleGraph_four_mul, dist_cycleGraph_eq_min_natDist]
  obtain ⟨c₁, b₁, m₁, hc₁, hb₁, hm₁, hu_val, hu_f⟩ := decomp_fin_four_mul hk u
  obtain ⟨c₂, b₂, m₂, hc₂, hb₂, hm₂, hv_val, hv_f⟩ := decomp_fin_four_mul hk v
  have hne : u.val ≠ v.val := fun h ↦ huv (Fin.ext h)
  rw [hu_val, hv_val] at hne ⊢
  rw [hu_f, hv_f]
  rcases le_total m₁ m₂ with hm | hm
  · exact isAntipodal_step_of_le hk hc₁ hb₁ hm₁ hc₂ hb₂ hm₂ hne hm
  · rw [Nat.dist_comm (c₁ * (2 * k) + b₁ * k + m₁),
      Nat.dist_comm (m₁ * (2 * k + 1) + b₁ * k)]
    exact isAntipodal_step_of_le hk hc₂ hb₂ hm₂ hc₁ hb₁ hm₁ hne.symm hm

theorem juanLiuLabeling_zero {k : ℕ} (hk : 1 ≤ k) :
    juanLiuLabeling k ⟨0, by omega⟩ = 0 := by
  simp [juanLiuLabeling_def]

theorem juanLiuLabeling_two_mul_sub_one {k : ℕ} (hk : 1 ≤ k) :
    juanLiuLabeling k ⟨2 * k - 1, by omega⟩ = 2 * k ^ 2 - 1 := by
  rw [juanLiuLabeling_def]
  dsimp
  have hmod2 : (2 * k - 1) % (2 * k) = 2 * k - 1 := Nat.mod_eq_of_lt (by omega)
  have hdecomp : 2 * k - 1 = (k - 1) + 1 * k := by omega
  have hmod1 : (2 * k - 1) % k = k - 1 := by
    rw [hdecomp, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hdiv : (2 * k - 1) / k = 1 := by
    rw [hdecomp, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
  rw [hmod2, hmod1, hdiv]
  have hsq : (k - 1) * (2 * k + 1) + 1 * k + 1 = 2 * k ^ 2 := by
    cases k with
    | zero => omega
    | succ m =>
      simp only [Nat.add_sub_cancel]
      ring
  omega

theorem juanLiuLabeling_le {k : ℕ} (hk : 1 ≤ k) (v : Fin (4 * k)) :
    juanLiuLabeling k v ≤ 2 * k ^ 2 - 1 := by
  obtain ⟨c, b, m, _, hb, hm, _, hfv⟩ := decomp_fin_four_mul hk v
  rw [hfv]
  have hm' : m ≤ k - 1 := by omega
  have hb' : b ≤ 1 := by omega
  have hle : m * (2 * k + 1) + b * k ≤ (k - 1) * (2 * k + 1) + 1 * k := by
    have h1 : m * (2 * k + 1) ≤ (k - 1) * (2 * k + 1) := Nat.mul_le_mul_right _ hm'
    have h2 : b * k ≤ 1 * k := Nat.mul_le_mul_right _ hb'
    omega
  have hsq : (k - 1) * (2 * k + 1) + 1 * k + 1 = 2 * k ^ 2 := by
    cases k with
    | zero => omega
    | succ n =>
      simp only [Nat.add_sub_cancel]
      ring
  omega

/-- The span of `juanLiuLabeling k` is $2k^2 - 1$. -/
theorem labelingSpan_juanLiuLabeling {k : ℕ} (hk : 1 ≤ k) :
    labelingSpan (juanLiuLabeling k) = 2 * k ^ 2 - 1 := by
  let u₀ : Fin (4 * k) := ⟨0, by omega⟩
  let u₁ : Fin (4 * k) := ⟨2 * k - 1, by omega⟩
  have hmin : ∀ v : Fin (4 * k), juanLiuLabeling k u₀ ≤ juanLiuLabeling k v := by
    intro v
    rw [juanLiuLabeling_zero hk]
    exact Nat.zero_le _
  have hmax : ∀ v : Fin (4 * k), juanLiuLabeling k v ≤ juanLiuLabeling k u₁ := by
    intro v
    rw [juanLiuLabeling_two_mul_sub_one hk]
    exact juanLiuLabeling_le hk v
  rw [labelingSpan_eq_max_of_le hmin hmax, juanLiuLabeling_two_mul_sub_one hk,
    juanLiuLabeling_zero hk, Nat.sub_zero]

/-- **Juan--Liu Upper Bound** (Equation (3), , Section 1, lines 119--124):
$\mathrm{an}(C_{4k}) \leq 2k^2 - 1$ for every positive integer $k \geq 1$. -/
theorem antipodalNumber_cycleGraph_four_mul_le {k : ℕ} (hk : 1 ≤ k) :
    antipodalNumber (cycleGraph (4 * k)) ≤ 2 * k ^ 2 - 1 := by
  rw [← labelingSpan_juanLiuLabeling hk]
  exact antipodalNumber_le_of_isAntipodalLabeling (isAntipodalLabeling_juanLiuLabeling hk)

/-! ## Base case $k = 1$ ($C_4$, Section 2, lines 190--198) -/

/-- The cyclic label sequence $0, 1, 0, 1$ on the vertices of $C_4$ (Section 2, lines 194--197). -/
def c4CyclicLabeling (v : Fin 4) : ℕ :=
  v.val % 2

theorem c4CyclicLabeling_def (v : Fin 4) :
    c4CyclicLabeling v = v.val % 2 := by
  rfl

theorem c4CyclicLabeling_values :
    List.map c4CyclicLabeling (List.finRange 4) = [0, 1, 0, 1] := by
  decide

theorem isAntipodalLabeling_c4CyclicLabeling :
    IsAntipodalLabeling (cycleGraph 4) c4CyclicLabeling := by
  rw [isAntipodalLabeling_iff_nat]
  intro u v huv
  have hd : (cycleGraph 4).diam = 2 := diam_cycleGraph_four_mul 1
  rw [hd, dist_cycleGraph_eq_min_natDist]
  fin_cases u <;> fin_cases v <;> revert huv <;> decide

theorem labelingSpan_c4CyclicLabeling :
    labelingSpan c4CyclicLabeling = 1 := by
  rw [labelingSpan_def]
  decide

/-- For an arbitrary antipodal labeling $f$ of $C_4$, adjacent vertices $0$ and $1$ satisfy
$|f(0) - f(1)| \geq \mathrm{diam}(C_4) - d(0, 1) = 1$, so $\mathrm{sp}(f) \geq 1$
(Section 2, lines 190--193). -/
theorem one_le_labelingSpan_of_cycleGraph_four {f : Fin 4 → ℕ}
    (hf : IsAntipodalLabeling (cycleGraph 4) f) :
    1 ≤ labelingSpan f := by
  have hne : (0 : Fin 4) ≠ (1 : Fin 4) := by decide
  have hant := hf.diam_sub_dist_le hne
  have hd : (cycleGraph 4).diam = 2 := diam_cycleGraph_four_mul 1
  have hdist : (cycleGraph 4).dist (0 : Fin 4) (1 : Fin 4) = 1 := by
    rw [dist_cycleGraph_eq_min_natDist]
    decide
  have hsp := natDist_le_labelingSpan f (0 : Fin 4) (1 : Fin 4)
  omega

/-- Base case $k = 1$ of Theorem 1 (Section 2, lines 190--198):
$\mathrm{an}(C_4) = 1$. -/
theorem antipodalNumber_cycleGraph_four :
    antipodalNumber (cycleGraph 4) = 1 := by
  apply le_antisymm
  · rw [← labelingSpan_c4CyclicLabeling]
    exact antipodalNumber_le_of_isAntipodalLabeling isAntipodalLabeling_c4CyclicLabeling
  · exact le_antipodalNumber_of_forall fun _ hf ↦ one_le_labelingSpan_of_cycleGraph_four hf

/-! ## Remark 1 (, Section 2, lines 139--146): explicit labelings of $C_8$ -/

/-- The vertex ordering $z_0, z_4, z_1, z_5, z_2, z_6, z_3, z_7$ of $C_8$ from Remark 1
(, Section 2, line 143). -/
def remarkOrdering : Fin 8 ≃ Fin 8 where
  toFun j := ⟨j.val / 2 + 4 * (j.val % 2), by omega⟩
  invFun v := ⟨2 * (v.val % 4) + v.val / 4, by omega⟩
  left_inv j := by
    ext
    dsimp
    omega
  right_inv v := by
    ext
    dsimp
    omega

theorem remarkOrdering_values :
    List.map (fun j : Fin 8 ↦ (remarkOrdering j).val) (List.finRange 8) =
      [0, 4, 1, 5, 2, 6, 3, 7] := by
  decide

/-- The antipodal labeling of $C_8$ from Remark 1 (, Section 2, lines 142--145)
that assigns respective labels $0, 0, 3, 3, 6, 6, 9, 9$ to the ordering
$z_0, z_4, z_1, z_5, z_2, z_6, z_3, z_7$ and has span $9$. -/
def remarkSpanNineLabeling (v : Fin 8) : ℕ :=
  3 * (v.val % 4)

theorem remarkSpanNineLabeling_def (v : Fin 8) :
    remarkSpanNineLabeling v = 3 * (v.val % 4) := by
  rfl

theorem remarkSpanNineLabeling_comp_ordering :
    List.map (remarkSpanNineLabeling ∘ remarkOrdering) (List.finRange 8) =
      [0, 0, 3, 3, 6, 6, 9, 9] := by
  decide

theorem isAntipodalLabeling_remarkSpanNineLabeling :
    IsAntipodalLabeling (cycleGraph 8) remarkSpanNineLabeling := by
  rw [isAntipodalLabeling_iff_nat]
  intro u v huv
  have hd : (cycleGraph 8).diam = 4 := diam_cycleGraph_four_mul 2
  rw [hd, dist_cycleGraph_eq_min_natDist]
  fin_cases u <;> fin_cases v <;> revert huv <;> decide

theorem labelingSpan_remarkSpanNineLabeling :
    labelingSpan remarkSpanNineLabeling = 9 := by
  have hmin : ∀ v : Fin 8, remarkSpanNineLabeling 0 ≤ remarkSpanNineLabeling v := by
    intro v
    fin_cases v <;> decide
  have hmax : ∀ v : Fin 8, remarkSpanNineLabeling v ≤ remarkSpanNineLabeling 3 := by
    intro v
    fin_cases v <;> decide
  rw [labelingSpan_eq_max_of_le hmin hmax]
  decide

/-- The cyclic antipodal labeling $0, 5, 2, 7, 0, 5, 2, 7$ of $C_8$ from Remark 1
(, Section 2, lines 145--146), which has span $7$. -/
def remarkSpanSevenLabeling (v : Fin 8) : ℕ :=
  juanLiuLabeling 2 v

theorem remarkSpanSevenLabeling_def (v : Fin 8) :
    remarkSpanSevenLabeling v = juanLiuLabeling 2 v := by
  rfl

theorem remarkSpanSevenLabeling_values :
    List.map remarkSpanSevenLabeling (List.finRange 8) = [0, 5, 2, 7, 0, 5, 2, 7] := by
  decide

theorem isAntipodalLabeling_remarkSpanSevenLabeling :
    IsAntipodalLabeling (cycleGraph 8) remarkSpanSevenLabeling :=
  isAntipodalLabeling_juanLiuLabeling (k := 2) (by decide)

theorem labelingSpan_remarkSpanSevenLabeling :
    labelingSpan remarkSpanSevenLabeling = 7 :=
  labelingSpan_juanLiuLabeling (k := 2) (by decide)

end Papers.arxiv_2609_29477

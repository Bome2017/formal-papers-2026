module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: El'mira Yu. Kalimulina, "A gap theorem for
   non-trivial maximal intersecting families and an exact weighted asymptotic",
   arXiv:2607.16040, https://arxiv.org/abs/2607.16040v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_16040.Extremal

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-Defect Systems, Profile Identity, Rigidity, and Reconstruction

This module formalizes Section 5.1 (`\label{sec:onedefect}`, Proposition `\ref{prop:defect}`)
and the structural lemmas of Section 5.2 of El'mira Yu. Kalimulina, *A gap theorem for
non-trivial maximal
intersecting families and an exact weighted asymptotic* (`arXiv:2607.16040`).

## Main declarations

- **One-defect family (`prop:defect`)**: `isKernelFree_oneDefect`,
  `oneDefect_mem_kernelFreeMLSFinset`, `mu_p_oneDefect`, `defectCost`,
  `mu_p_star_sub_mu_p_oneDefect`, `defectCost_two_eq_three`, `defectCost_sub_succ`,
  `defectCost_succ_lt_defectCost`, `strictAntiOn_defectCost`, `defectCost_sub_one_le`,
  `defectCost_sub_one_lt`.
- **Profile identity, rigidity, and reconstruction (`lem:profile`, `lem:rigidity`,
  `lem:reconstruct`)**: `profileBaseline_B`, `profileBaseline`, `profileBaseline_eq`,
  `Lambda_B_eq_profileBaseline_B_add_sum`, `Lambda_eq_profileBaseline_add_sum`,
  `layerCount_two_le_sub_two_of_ne_oneFlipStar`, `eq_oneDefect_of_filter_card_two_eq`.

## Source correspondence

- Section 5.1: `isKernelFree_oneDefect`,
  `mu_p_oneDefect`, `defectCost`, `defectCost_two_eq_three`, `strictAntiOn_defectCost`.
- Section 5.2:
  `profileBaseline`, `Lambda_eq_profileBaseline_add_sum`,
  `layerCount_two_le_sub_two_of_ne_oneFlipStar`, `eq_oneDefect_of_filter_card_two_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_16040

open scoped Finset

/-! ### 1. One-Defect Family and Defect Cost -/

section OneDefectAndCost

/-- Every one-defect system `oneDefect n i B` with `i ∉ B` and `2 ≤ #B` is kernel-free. -/
theorem isKernelFree_oneDefect {n : ℕ} {i : Fin n} {B : Finset (Fin n)}
    (hiB : i ∉ B) (hB : 2 ≤ #B) : IsKernelFree n (oneDefect n i B) := by
  rw [isKernelFree_iff_forall]
  intro x
  by_cases hxi : x = i
  · subst hxi
    exact ⟨B, mem_oneDefect_iff.mpr (Or.inr ⟨hiB, Finset.Subset.rfl⟩), hiB⟩
  · by_cases hxB : x ∈ B
    · have hpos : 0 < #(B.erase x) := by rw [Finset.card_erase_of_mem hxB]; omega
      obtain ⟨b, hb⟩ := Finset.card_pos.mp hpos
      have hbx : b ≠ x := (Finset.mem_erase.mp hb).1
      have hbB : b ∈ B := (Finset.mem_erase.mp hb).2
      refine ⟨{i, b}, mem_oneDefect_iff.mpr (Or.inl ⟨Finset.mem_insert_self i {b},
        ⟨b, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self b), hbB⟩⟩⟩),
        ?_⟩
      simp [hxi, hbx.symm]
    · obtain ⟨b, hbB⟩ := Finset.card_pos.mp (by omega : 0 < #B)
      have hbx : b ≠ x := fun hEq ↦ hxB (hEq ▸ hbB)
      refine ⟨{i, b}, mem_oneDefect_iff.mpr (Or.inl ⟨Finset.mem_insert_self i {b},
        ⟨b, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self b), hbB⟩⟩⟩),
        ?_⟩
      simp [hxi, hbx.symm]

/-- Every one-defect system `oneDefect n i B` with `i ∉ B` and `2 ≤ #B` belongs to
`kernelFreeMLSFinset n`. -/
lemma oneDefect_mem_kernelFreeMLSFinset {n : ℕ} {i : Fin n} {B : Finset (Fin n)}
    (hiB : i ∉ B) (hB : 2 ≤ #B) :
    oneDefect n i B ∈ kernelFreeMLSFinset n :=
  mem_kernelFreeMLSFinset_iff.mpr
    ⟨isMLS_oneDefect (Finset.card_pos.mp (by omega)), isKernelFree_oneDefect hiB hB⟩

private lemma sum_powerset_p_sub_one {α : Type*} (U : Finset α) (p : ℝ) :
    ∑ T ∈ U.powerset, p ^ #T * (1 - p) ^ (#U - #T) = 1 := by
  classical
  have hprod : ∏ _x ∈ U, (p + (1 - p)) =
      ∑ T ∈ U.powerset, (∏ _x ∈ T, p) * (∏ _x ∈ U \ T, (1 - p)) :=
    Finset.prod_add (s := U) (fun _ ↦ p) (fun _ ↦ (1 - p))
  have hlhs : ∏ _x ∈ U, (p + (1 - p)) = (1 : ℝ) := by
    simp [add_sub_cancel]
  rw [hlhs] at hprod
  conv_rhs => rw [hprod]
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  rw [Finset.prod_const, Finset.prod_const, Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hT)]

private lemma mu_p_filter_subset_disjoint {n : ℕ} {A C : Finset (Fin n)} (hAC : Disjoint A C)
    (p : ℝ) :
    mu_p n p (Finset.univ.filter fun S ↦ A ⊆ S ∧ Disjoint C S) =
      p ^ #A * (1 - p) ^ #C := by
  let U : Finset (Fin n) := (A ∪ C)ᶜ
  have hU_card : #U = n - (#A + #C) := by
    rw [Finset.card_compl, Fintype.card_fin, Finset.card_union_of_disjoint hAC]
  have hle_AC : #A + #C ≤ n := by
    have := (A ∪ C).card_le_univ
    rw [Finset.card_union_of_disjoint hAC, Fintype.card_fin] at this
    exact this
  rw [mu_p_eq_sum]
  have hbij : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ A ⊆ S ∧ Disjoint C S),
        p ^ #S * (1 - p) ^ (n - #S) =
      ∑ T ∈ U.powerset, p ^ #A * (1 - p) ^ #C * (p ^ #T * (1 - p) ^ (#U - #T)) := by
    refine Finset.sum_bij (fun S _ ↦ S \ A) ?_ ?_ ?_ ?_
    · intro S hS
      rw [Finset.mem_powerset]
      intro x hx
      rw [Finset.mem_sdiff] at hx
      rw [Finset.mem_compl, Finset.mem_union]
      rintro (hxA | hxC)
      · exact hx.2 hxA
      · exact Finset.disjoint_left.mp (Finset.mem_filter.mp hS).2.2 hxC hx.1
    · intro S₁ hS₁ S₂ hS₂ hEq
      have hA₁ := (Finset.mem_filter.mp hS₁).2.1
      have hA₂ := (Finset.mem_filter.mp hS₂).2.1
      rw [← Finset.union_sdiff_of_subset hA₁, ← Finset.union_sdiff_of_subset hA₂, hEq]
    · intro T hT
      have hTU := Finset.mem_powerset.mp hT
      have hTA : Disjoint T A := Finset.disjoint_left.mpr fun x hxT hxA ↦
        (Finset.mem_compl.mp (hTU hxT)) (Finset.mem_union_left C hxA)
      have hTC : Disjoint C T := Finset.disjoint_left.mpr fun x hxC hxT ↦
        (Finset.mem_compl.mp (hTU hxT)) (Finset.mem_union_right A hxC)
      refine ⟨A ∪ T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_left,
        Finset.disjoint_union_right.mpr ⟨hAC.symm, hTC⟩⟩, ?_⟩
      exact Finset.union_sdiff_cancel_left hTA.symm
    · intro S hS
      have hAS := (Finset.mem_filter.mp hS).2.1
      have hCS := (Finset.mem_filter.mp hS).2.2
      have hAT : Disjoint A (S \ A) := disjoint_sdiff_self_right
      have hcardS : #S = #A + #(S \ A) := by
        rw [← Finset.card_union_of_disjoint hAT, Finset.union_sdiff_of_subset hAS]
      have hST_le : #(S \ A) ≤ #U := Finset.card_le_card fun x hx ↦ by
        rw [Finset.mem_sdiff] at hx
        rw [Finset.mem_compl, Finset.mem_union]
        rintro (hxA | hxC)
        · exact hx.2 hxA
        · exact Finset.disjoint_left.mp hCS hxC hx.1
      have hsub_eq : n - #S = #C + (#U - #(S \ A)) := by
        rw [hcardS, hU_card]; omega
      rw [hsub_eq, hcardS, pow_add, pow_add]
      ring
  rw [hbij, ← Finset.mul_sum, sum_powerset_p_sub_one, mul_one]

/-- Exact $p$-biased measure of a one-defect system: for `i ∉ B`,
$\mu_p(U_{i, B}) = p - p(1 - p)^{|B|} + (1 - p) p^{|B|}$. -/
theorem mu_p_oneDefect {n : ℕ} {i : Fin n} {B : Finset (Fin n)} (hiB : i ∉ B) (p : ℝ) :
    mu_p n p (oneDefect n i B) = p - p * (1 - p) ^ #B + (1 - p) * p ^ #B := by
  let excl : Finset (Finset (Fin n)) :=
    Finset.univ.filter fun S ↦ ({i} : Finset (Fin n)) ⊆ S ∧ Disjoint B S
  let addFam : Finset (Finset (Fin n)) :=
    Finset.univ.filter fun S ↦ B ⊆ S ∧ Disjoint ({i} : Finset (Fin n)) S
  have hexcl_sub : excl ⊆ Star n i := fun S hS ↦
    mem_star_iff.mpr ((Finset.mem_filter.mp hS).2.1 (Finset.mem_singleton_self i))
  have hpart : oneDefect n i B = (Star n i \ excl) ∪ addFam := by
    ext S
    simp only [mem_oneDefect_iff, Finset.mem_union, Finset.mem_sdiff, mem_star_iff, excl,
      addFam, Finset.mem_filter, Finset.mem_univ, true_and, Finset.singleton_subset_iff,
      Finset.disjoint_singleton_left, Finset.nonempty_iff_ne_empty]
    constructor
    · rintro (⟨hiS, hne⟩ | ⟨hiS, hBS⟩)
      · left
        refine ⟨hiS, fun ⟨_, hd⟩ ↦ hne ?_⟩
        exact Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦
          Finset.disjoint_left.mp hd (Finset.mem_inter.mp hx).2 (Finset.mem_inter.mp hx).1
      · right; exact ⟨hBS, hiS⟩
    · rintro (⟨hiS, hnex⟩ | ⟨hBS, hiS⟩)
      · left
        refine ⟨hiS, fun hemp ↦ hnex ⟨hiS, ?_⟩⟩
        rw [Finset.disjoint_left]
        intro x hxB hxS
        exact Finset.notMem_empty x (hemp ▸ Finset.mem_inter.mpr ⟨hxS, hxB⟩)
      · right; exact ⟨hiS, hBS⟩
  have hdisj_union : Disjoint (Star n i \ excl) addFam := by
    rw [Finset.disjoint_left]
    intro S h1 h2
    have hiS : i ∈ S := mem_star_iff.mp (Finset.mem_sdiff.mp h1).1
    have hniS := Finset.disjoint_singleton_left.mp (Finset.mem_filter.mp h2).2.2
    exact hniS hiS
  have hexcl_mu : mu_p n p excl = p * (1 - p) ^ #B := by
    simpa [excl] using mu_p_filter_subset_disjoint (Finset.disjoint_singleton_left.mpr hiB) p
  have hadd_mu : mu_p n p addFam = (1 - p) * p ^ #B := by
    have hdisj : Disjoint B ({i} : Finset (Fin n)) := Finset.disjoint_singleton_right.mpr hiB
    simpa [addFam, mul_comm] using mu_p_filter_subset_disjoint hdisj p
  have hstar_split : Star n i = (Star n i \ excl) ∪ excl :=
    (Finset.sdiff_union_of_subset hexcl_sub).symm
  have hmu_star :=
    mu_p_union_of_disjoint p (disjoint_sdiff_self_left : Disjoint (Star n i \ excl) excl)
  rw [← hstar_split, mu_p_star] at hmu_star
  rw [hpart, mu_p_union_of_disjoint p hdisj_union, hadd_mu]
  linarith

/-- The defect cost $\delta_m(p) = p(1 - p)^m - (1 - p)p^m$ of opening a branch of width $m$. -/
def defectCost (m : ℕ) (p : ℝ) : ℝ :=
  p * (1 - p) ^ m - (1 - p) * p ^ m

/-- Definitional unfolding of `defectCost`. -/
lemma defectCost_def (m : ℕ) (p : ℝ) :
    defectCost m p = p * (1 - p) ^ m - (1 - p) * p ^ m := rfl

/-- Measure deficit between `Star n i` and `oneDefect n i B`:
$\mu_p(\Star(i)) - \mu_p(U_{i, B}) = \delta_{|B|}(p)$ for `i ∉ B`. -/
theorem mu_p_star_sub_mu_p_oneDefect {n : ℕ} {i : Fin n} {B : Finset (Fin n)}
    (hiB : i ∉ B) (p : ℝ) :
    mu_p n p (Star n i) - mu_p n p (oneDefect n i B) = defectCost (#B) p := by
  rw [mu_p_star, mu_p_oneDefect hiB, defectCost_def]
  ring

/-- Coincidence at widths $2$ and $3$: $\delta_2(p) = \delta_3(p)$ for every $p \in \mathbb{R}$. -/
theorem defectCost_two_eq_three (p : ℝ) : defectCost 2 p = defectCost 3 p := by
  rw [defectCost_def, defectCost_def]
  ring

/-- One-step defect difference
$\delta_{m + 2}(p) - \delta_{m + 3}(p) = p^2(1 - p)^2\bigl((1 - p)^m - p^m\bigr)$. -/
theorem defectCost_sub_succ (m : ℕ) (p : ℝ) :
    defectCost (m + 2) p - defectCost (m + 3) p =
      p ^ 2 * (1 - p) ^ 2 * ((1 - p) ^ m - p ^ m) := by
  rw [defectCost_def, defectCost_def]
  ring

/-- For $0 < p < 1 / 2$ and $3 \le m$, the defect cost strictly decreases at each step:
$\delta_{m + 1}(p) < \delta_m(p)$. -/
theorem defectCost_succ_lt_defectCost {m : ℕ} (hm : 3 ≤ m) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1 / 2) :
    defectCost (m + 1) p < defectCost m p := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  have hk : 1 ≤ k := by omega
  have hdiff := defectCost_sub_succ k p
  have hlt : p < 1 - p := by linarith
  have hpow : p ^ k < (1 - p) ^ k := pow_lt_pow_left₀ hlt hp0.le (by omega)
  have hpos : 0 < p ^ 2 * (1 - p) ^ 2 * ((1 - p) ^ k - p ^ k) :=
    mul_pos (mul_pos (pow_pos hp0 2) (pow_pos (by linarith) 2)) (sub_pos.mpr hpow)
  linarith

/-- For $0 < p < 1 / 2$, $m \mapsto \delta_m(p)$ is strictly decreasing on $\{m : 3 \le m\}$. -/
theorem strictAntiOn_defectCost {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    StrictAntiOn (fun m : ℕ ↦ defectCost m p) {m : ℕ | 3 ≤ m} := by
  intro a ha b hb hab
  change 3 ≤ a at ha
  change 3 ≤ b at hb
  have hstep : ∀ d : ℕ, defectCost (a + d + 1) p < defectCost a p := by
    intro d
    induction d with
    | zero => exact defectCost_succ_lt_defectCost ha hp0 hp1
    | succ d ih =>
      exact (defectCost_succ_lt_defectCost (by omega : 3 ≤ a + d + 1) hp0 hp1).trans ih
  obtain ⟨d, rfl⟩ : ∃ d, b = a + d + 1 := ⟨b - a - 1, by omega⟩
  exact hstep d

/-- Over $2 \le m \le n - 1$ ($3 \le n$, $0 < p \le 1 / 2$), $\delta_m(p)$ attains its minimum at
$m = n - 1$ (`oneFlipStar`). -/
theorem defectCost_sub_one_le {n m : ℕ} (hn : 3 ≤ n) (hm2 : 2 ≤ m) (hmn : m ≤ n - 1)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    defectCost (n - 1) p ≤ defectCost m p := by
  have hstep : ∀ k : ℕ, 3 ≤ k → defectCost (k + 1) p ≤ defectCost k p := fun k hk ↦ by
    obtain ⟨r, rfl⟩ : ∃ r, k = r + 2 := ⟨k - 2, by omega⟩
    have hdiff := defectCost_sub_succ r p
    have hle : p ≤ 1 - p := by linarith
    have hpow : p ^ r ≤ (1 - p) ^ r := pow_le_pow_left₀ hp0.le hle r
    have hnn : 0 ≤ p ^ 2 * (1 - p) ^ 2 * ((1 - p) ^ r - p ^ r) :=
      mul_nonneg (mul_nonneg (pow_nonneg hp0.le 2) (pow_nonneg (by linarith) 2))
        (sub_nonneg.mpr hpow)
    linarith
  have hmono : ∀ a b : ℕ, 3 ≤ a → a ≤ b → defectCost b p ≤ defectCost a p := by
    intro a b ha hab
    induction hab with
    | refl => exact le_rfl
    | @step d had ih => exact (hstep d (ha.trans had)).trans ih
  rcases (by omega : n = 3 ∨ 4 ≤ n) with rfl | hn4
  · have hm_eq : m = 2 := by omega
    subst hm_eq
    exact le_rfl
  · rcases (by omega : m = 2 ∨ 3 ≤ m) with rfl | hm3
    · rw [defectCost_two_eq_three]
      exact hmono 3 (n - 1) le_rfl (by omega)
    · exact hmono m (n - 1) hm3 hmn

/-- For $5 \le n$ and $0 < p < 1 / 2$, $\delta_{n - 1}(p) < \delta_m(p)$ strictly for every
$2 \le m < n - 1$. -/
theorem defectCost_sub_one_lt {n m : ℕ} (hn : 5 ≤ n) (hm2 : 2 ≤ m) (hmn : m < n - 1)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    defectCost (n - 1) p < defectCost m p := by
  have hanti := strictAntiOn_defectCost hp0 hp1
  rcases (by omega : m = 2 ∨ 3 ≤ m) with rfl | hm3
  · rw [defectCost_two_eq_three]
    exact hanti (by decide : 3 ∈ {k : ℕ | 3 ≤ k}) (by change 3 ≤ n - 1; omega) (by omega)
  · exact hanti (by change 3 ≤ m; omega) (by change 3 ≤ n - 1; omega) hmn

end OneDefectAndCost

/-! ### 2. Profile Identity, Layer-2 Rigidity, and Reconstruction -/

section ProfileRigidityReconstruction

/-- The baseline constant $A_B(n)$ in the profile identity for $\Lambda_B$. -/
def profileBaseline_B (n B : ℕ) : ℕ :=
  1 + (∑ k ∈ Finset.Ico 1 ((n + 1) / 2), n.choose k * B ^ k) +
    if Even n then (n.choose (n / 2) / 2) * B ^ (n / 2) else 0

/-- Definitional unfolding of `profileBaseline_B`. -/
lemma profileBaseline_B_def (n B : ℕ) :
    profileBaseline_B n B =
      1 + (∑ k ∈ Finset.Ico 1 ((n + 1) / 2), n.choose k * B ^ k) +
        if Even n then (n.choose (n / 2) / 2) * B ^ (n / 2) else 0 := rfl

/-- The baseline constant $A(n) = A_2(n)$ in Lemma `lem:profile`. -/
def profileBaseline (n : ℕ) : ℕ :=
  profileBaseline_B n 2

/-- Definitional unfolding of `profileBaseline`. -/
lemma profileBaseline_def (n : ℕ) :
    profileBaseline n = profileBaseline_B n 2 := rfl

/-- Explicit sum formula for `profileBaseline n`. -/
lemma profileBaseline_eq (n : ℕ) :
    profileBaseline n =
      1 + (∑ k ∈ Finset.Ico 1 ((n + 1) / 2), n.choose k * 2 ^ k) +
        if Even n then (n.choose (n / 2) / 2) * 2 ^ (n / 2) else 0 := rfl

private lemma Lambda_B_eq_sum_layerCount (n B : ℕ) (ℱ : Finset (Finset (Fin n))) :
    Lambda_B n B ℱ = ∑ k ∈ Finset.range (n + 1), layerCount n k ℱ * B ^ (n - k) := by
  rw [Lambda_B_def]
  have hmaps : ∀ S ∈ ℱ, #S ∈ Finset.range (n + 1) := fun S _ ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using S.card_le_univ))
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) hmaps]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hin : ∑ S ∈ ℱ with #S = k, B ^ (n - #S) = ∑ _S ∈ ℱ with #_S = k, B ^ (n - k) :=
    Finset.sum_congr rfl fun S hS ↦ by rw [(Finset.mem_filter.mp hS).2]
  rw [hin, Finset.sum_const, smul_eq_mul, layerCount_def]

/-- $B$-parameter profile identity: for $1 \le n$ and every MLS `M` on `Fin n`,
$\Lambda_B(M) = A_B(n) + \sum_{1 \le k < n / 2} f_k(M)(B^{n - k} - B^k)$. -/
theorem Lambda_B_eq_profileBaseline_B_add_sum {n B : ℕ} (hn : 1 ≤ n)
    {M : Finset (Finset (Fin n))} (hM : IsMLS n M) :
    Lambda_B n B M = profileBaseline_B n B +
      ∑ k ∈ Finset.Ico 1 ((n + 1) / 2), layerCount n k M * (B ^ (n - k) - B ^ k) := by
  let lo : Finset ℕ := Finset.Ico 1 ((n + 1) / 2)
  let hi : Finset ℕ := lo.image fun k ↦ n - k
  have hdisj : Disjoint lo hi := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [lo, hi, Finset.mem_image, Finset.mem_Ico] at hx1 hx2
    obtain ⟨y, _, rfl⟩ := hx2
    omega
  have hhi_sum : ∑ k ∈ hi, layerCount n k M * B ^ (n - k) =
      ∑ k ∈ lo, layerCount n (n - k) M * B ^ k := by
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_bd := Finset.mem_Ico.mp hk
      rw [Nat.sub_sub_self (by omega : k ≤ n)]
    · intro x hx y hy hxy
      rw [Finset.mem_coe] at hx hy
      simp only [lo, Finset.mem_Ico] at hx hy
      dsimp only at hxy
      omega
  have hpair : ∀ k ∈ lo,
      layerCount n k M * B ^ (n - k) + layerCount n (n - k) M * B ^ k =
        n.choose k * B ^ k + layerCount n k M * (B ^ (n - k) - B ^ k) := by
    intro k hk
    have hk_bd := Finset.mem_Ico.mp hk
    have hcomp := layerCount_add_compl_of_isMLS hn (by omega : 2 * k < n) hM
    have hpow_le : B ^ k ≤ B ^ (n - k) := by
      rcases eq_or_ne B 0 with rfl | hB0
      · rw [zero_pow (by omega : k ≠ 0), zero_pow (by omega : n - k ≠ 0)]
      · exact Nat.pow_le_pow_right (Nat.pos_of_ne_zero hB0) (by omega)
    zify [hpow_le]
    have hc : (layerCount n (n - k) M : ℤ) = (n.choose k : ℤ) - (layerCount n k M : ℤ) := by
      have : (layerCount n k M : ℤ) + (layerCount n (n - k) M : ℤ) = (n.choose k : ℤ) := by
        exact_mod_cast hcomp
      linarith
    rw [hc]
    ring
  rw [Lambda_B_eq_sum_layerCount, Finset.range_add_one,
    Finset.sum_insert Finset.notMem_range_self, layerCount_univ_of_isMLS hn hM, Nat.sub_self,
    pow_zero, mul_one]
  have hsplit0 : Finset.range n = insert 0 (Finset.Ico 1 n) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hsplit0, Finset.sum_insert (by simp : (0 : ℕ) ∉ Finset.Ico 1 n),
    layerCount_zero_of_mem_intFam hM.mem_intFam, zero_mul, zero_add]
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hpart : Finset.Ico 1 (m + m) = insert m (lo ∪ hi) := by
      ext x
      simp only [lo, hi, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_Ico]
      constructor
      · intro hx
        rcases lt_trichotomy x m with hlt | rfl | hgt
        · right; left; omega
        · left; rfl
        · right; right; exact ⟨m + m - x, by omega, by omega⟩
      · rintro (rfl | h | ⟨y, _, rfl⟩) <;> omega
    have hm_not : m ∉ lo ∪ hi := by
      simp only [lo, hi, Finset.mem_union, Finset.mem_image, Finset.mem_Ico]
      rintro (h | ⟨y, _, hyEq⟩) <;> omega
    have hm_comp := layerCount_add_compl_of_isMLS_of_le hn (by omega : m ≤ m + m) hM
    rw [show m + m - m = m by omega] at hm_comp
    have hlayer_m : layerCount (m + m) m M = (m + m).choose ((m + m) / 2) / 2 := by
      rw [show (m + m) / 2 = m by omega]; omega
    have heven_mm : Even (m + m) := ⟨m, rfl⟩
    rw [hpart, Finset.sum_insert hm_not, Finset.sum_union hdisj, hhi_sum,
      ← Finset.sum_add_distrib, Finset.sum_congr rfl hpair, Finset.sum_add_distrib,
      profileBaseline_B_def]
    simp only [heven_mm, ↓reduceIte]
    rw [hlayer_m, show m + m - m = (m + m) / 2 by omega]
    dsimp only [lo]
    omega
  · have hpart : Finset.Ico 1 (2 * m + 1) = lo ∪ hi := by
      ext x
      simp only [lo, hi, Finset.mem_union, Finset.mem_image, Finset.mem_Ico]
      constructor
      · intro hx
        by_cases hlt : x < m + 1
        · left; omega
        · right; exact ⟨2 * m + 1 - x, by omega, by omega⟩
      · rintro (h | ⟨y, _, rfl⟩) <;> omega
    have hnot_even : ¬ Even (2 * m + 1) := by simp
    rw [hpart, Finset.sum_union hdisj, hhi_sum, ← Finset.sum_add_distrib,
      Finset.sum_congr rfl hpair, Finset.sum_add_distrib, profileBaseline_B_def]
    simp only [hnot_even, ↓reduceIte, add_zero]
    dsimp only [lo]
    omega

/-- Profile identity: for $1 \le n$ and every MLS `M` on `Fin n`,
$\Lambda(M) = A(n) + \sum_{1 \le k < n / 2} f_k(M)(2^{n - k} - 2^k)$. -/
theorem Lambda_eq_profileBaseline_add_sum {n : ℕ} (hn : 1 ≤ n)
    {M : Finset (Finset (Fin n))} (hM : IsMLS n M) :
    Lambda n M = profileBaseline n +
      ∑ k ∈ Finset.Ico 1 ((n + 1) / 2), layerCount n k M * (2 ^ (n - k) - 2 ^ k) :=
  Lambda_B_eq_profileBaseline_B_add_sum hn hM

/-- Layer-2 rigidity: for $5 \le n$, any kernel-free MLS other than
the one-flip stars $\mathcal{F}_a^*$ has at most $n - 2$ sets of size $2$. -/
theorem layerCount_two_le_sub_two_of_ne_oneFlipStar {n : ℕ} (hn : 5 ≤ n)
    {M : Finset (Finset (Fin n))} (hM : IsMLS n M) (hkf : IsKernelFree n M)
    (hne : ∀ a : Fin n, M ≠ oneFlipStar n a) :
    layerCount n 2 M ≤ n - 2 := by
  have hekr := layerCount_le_choose_pred_of_intersecting (n := n) (k := 2)
    (by decide) (by omega) hM.mem_intFam
  rw [Nat.choose_one_right] at hekr
  by_contra hlt
  have hf2 : layerCount n 2 M = n - 1 := by omega
  obtain ⟨a, ha⟩ := exists_eq_oneFlipStar_of_layerCount_two_eq hn hM hkf hf2
  exact hne a ha

/-- Reconstruction from a punctured star: for $5 \le n$, if the
$2$-sets of a kernel-free MLS `M` are $\{\{a, j\} : j \in [n] \setminus \{a, c\}\}$ with
$a \neq c$, then $M = U_{a, [n] \setminus \{a, c\}}$. -/
theorem eq_oneDefect_of_filter_card_two_eq {n : ℕ} (hn : 5 ≤ n)
    {M : Finset (Finset (Fin n))} (hM : IsMLS n M) (hkf : IsKernelFree n M)
    {a c : Fin n} (hac : a ≠ c)
    (hf2 : M.filter (fun S ↦ #S = 2) =
      (({a, c}ᶜ : Finset (Fin n)).image ({a, ·}))) :
    M = oneDefect n a ({a, c}ᶜ) := by
  let B : Finset (Fin n) := {a, c}ᶜ
  have hB_card : #B = n - 2 := by
    rw [Finset.card_compl, Finset.card_pair hac, Fintype.card_fin]
  have hB_ne : B.Nonempty := Finset.card_pos.mp (by omega)
  have hsub : M ⊆ oneDefect n a B := by
    intro S hS
    rw [mem_oneDefect_iff]
    by_cases haS : a ∈ S
    · left
      refine ⟨haS, ?_⟩
      by_contra hnot
      rw [Finset.not_nonempty_iff_eq_empty] at hnot
      have hsub_ac : S ⊆ {a, c} := fun x hxS ↦ by
        by_contra hxac
        have hmem : x ∈ S ∩ B := Finset.mem_inter.mpr ⟨hxS, Finset.mem_compl.mpr hxac⟩
        rw [hnot] at hmem
        exact Finset.notMem_empty x hmem
      have hcard_le : #S ≤ 2 := (Finset.card_le_card hsub_ac).trans (Finset.card_pair hac).le
      have h1 : 1 ≤ #S := Finset.card_pos.mpr ⟨a, haS⟩
      rcases (by omega : #S = 1 ∨ #S = 2) with hs1 | hs2
      · have hSa : S = {a} := Finset.eq_singleton_iff_unique_mem.mpr ⟨haS, fun x hxS ↦ by
          by_contra hxa
          have h12 : ({a, x} : Finset (Fin n)) ⊆ S := by
            intro y hy
            rcases Finset.mem_insert.mp hy with rfl | hy'
            · exact haS
            · rw [Finset.mem_singleton.mp hy']; exact hxS
          have hc := Finset.card_le_card h12
          rw [Finset.card_pair (Ne.symm hxa), hs1] at hc
          omega⟩
        exact hM.singleton_notMem_of_isKernelFree hkf a (hSa ▸ hS)
      · have hSac : S = {a, c} :=
          Finset.eq_of_subset_of_card_le hsub_ac (by rw [hs2, Finset.card_pair hac])
        have hS_f2 : S ∈ M.filter (fun T ↦ #T = 2) := Finset.mem_filter.mpr ⟨hS, hs2⟩
        rw [hf2, Finset.mem_image] at hS_f2
        obtain ⟨j, hjB, hj_eq⟩ := hS_f2
        have hcj : c ∈ ({a, j} : Finset (Fin n)) := hj_eq ▸ hSac ▸ Finset.mem_insert_of_mem
          (Finset.mem_singleton_self c)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hcj
        rcases hcj with rfl | rfl
        · exact hac rfl
        · exact (Finset.mem_compl.mp hjB) (Finset.mem_insert_of_mem (Finset.mem_singleton_self c))
    · right
      refine ⟨haS, fun j hjB ↦ ?_⟩
      have hpair : ({a, j} : Finset (Fin n)) ∈ M.filter (fun T ↦ #T = 2) := by
        rw [hf2]; exact Finset.mem_image.mpr ⟨j, hjB, rfl⟩
      have hnd := hM.intersecting hS (Finset.mem_filter.mp hpair).1
      obtain ⟨x, hxS, hxaj⟩ := Finset.not_disjoint_iff.mp hnd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxaj
      rcases hxaj with rfl | rfl
      · exact False.elim (haS hxS)
      · exact hxS
  exact (hM.2 (oneDefect n a B) (isMLS_oneDefect hB_ne).mem_intFam hsub).symm

end ProfileRigidityReconstruction

end Papers.arxiv_2607_16040

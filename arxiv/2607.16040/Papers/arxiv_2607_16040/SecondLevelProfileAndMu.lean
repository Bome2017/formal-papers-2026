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

public import Papers.arxiv_2607_16040.SecondLevel
public import PaperLib.Combinatorics.SetFamily.MaximalIntersecting

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Profile Non-Separation at $n = 5$ and Second Level for $\mu_p$

This module formalizes Proposition `\ref{prop:oneprofile}` and Corollary `\ref{cor:second-mu}`
of Section 5.2 of El'mira Yu. Kalimulina, *A gap theorem for non-trivial maximal intersecting
families and an exact weighted asymptotic* (`arXiv:2607.16040`).

## Main declarations

- **One profile, two families (`prop:oneprofile`)**: `layerCount_five_oneDefect`,
  `layerCount_five_akBall`, `layerCount_five_eq_of_secondLevel`,
  `not_familyIsomorphic_oneDefect_akBall_five`, `profile_fn_eq_of_oneDefect_akBall_five`.
- **Second level for $\mu_p$ (`cor:second-mu`)**: `maxNontrivialMu_sub_gainFn_two_eq`,
  `mu_p_le_secondLevel_of_ne_oneFlipStar`, `mu_p_eq_secondLevel_iff`,
  `sSup_mu_p_nonExtremal_eq`.

## Source correspondence

- Section 5.2: `layerCount_five_oneDefect`,
  `layerCount_five_akBall`, `layerCount_five_eq_of_secondLevel`,
  `not_familyIsomorphic_oneDefect_akBall_five`, `profile_fn_eq_of_oneDefect_akBall_five`.
- Section 5.2: `maxNontrivialMu_sub_gainFn_two_eq`,
  `mu_p_le_secondLevel_of_ne_oneFlipStar`, `mu_p_eq_secondLevel_iff`,
  `sSup_mu_p_nonExtremal_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_16040

open scoped Finset

/-! ### 1. One Profile, Two Families -/

section OneProfileTwoFamilies

private lemma layerCount_three_four_five_of_two {M : Finset (Finset (Fin 5))}
    (hM : IsMLS 5 M) (hkf : IsKernelFree 5 M) (hf2 : layerCount 5 2 M = 3) :
    layerCount 5 1 M = 0 ∧ layerCount 5 2 M = 3 ∧ layerCount 5 3 M = 7 ∧
      layerCount 5 4 M = 5 ∧ layerCount 5 5 M = 1 := by
  have hf1 := layerCount_one_of_isMLS_isKernelFree hM hkf
  have hf5 := layerCount_univ_of_isMLS (n := 5) (by decide) hM
  have hc14 := layerCount_add_compl_of_isMLS (n := 5) (k := 1) (by decide) (by decide) hM
  have hc23 := layerCount_add_compl_of_isMLS (n := 5) (k := 2) (by decide) (by decide) hM
  rw [show (5 - 1 : ℕ) = 4 by rfl, Nat.choose_one_right] at hc14
  rw [show (5 - 2 : ℕ) = 3 by rfl, show (5 : ℕ).choose 2 = 10 by decide] at hc23
  refine ⟨hf1, hf2, by omega, by omega, hf5⟩

/-- Every second-level one-defect system at $n = 5$ has layer profile `(0, 3, 7, 5, 1)`. -/
theorem layerCount_five_oneDefect {a : Fin 5} {B : Finset (Fin 5)}
    (hiB : a ∉ B) (hB : #B = 3) :
    (layerCount 5 1 (oneDefect 5 a B), layerCount 5 2 (oneDefect 5 a B),
      layerCount 5 3 (oneDefect 5 a B), layerCount 5 4 (oneDefect 5 a B),
      layerCount 5 5 (oneDefect 5 a B)) = (0, 3, 7, 5, 1) := by
  have h := layerCount_three_four_five_of_two
    (isMLS_oneDefect (Finset.card_pos.mp (by omega)))
    (isKernelFree_oneDefect hiB (by omega))
    (layerCount_two_oneDefect (by decide) hiB (by omega))
  simp [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2]

/-- Every Ahlswede--Khachatrian ball `akBall 5 T 2` ($|T| = 3$) has layer profile
`(0, 3, 7, 5, 1)`. -/
theorem layerCount_five_akBall {T : Finset (Fin 5)} (hT : #T = 3) :
    (layerCount 5 1 (akBall 5 T 2), layerCount 5 2 (akBall 5 T 2),
      layerCount 5 3 (akBall 5 T 2), layerCount 5 4 (akBall 5 T 2),
      layerCount 5 5 (akBall 5 T 2)) = (0, 3, 7, 5, 1) := by
  have h := layerCount_three_four_five_of_two (isMLS_akBall_three hT)
    (isKernelFree_akBall_three hT) (layerCount_two_akBall_three hT)
  simp [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2]

/-- Every second-level extremiser at $n = 5$ has the exact same layer profile at all sizes `k`.
-/
theorem layerCount_five_eq_of_secondLevel {M : Finset (Finset (Fin 5))}
    (hM : IsMLS 5 M) (hkf : IsKernelFree 5 M) (hne : ∀ a : Fin 5, M ≠ oneFlipStar 5 a)
    (hLam : Lambda 5 M = M_star 5 - (2 ^ (5 - 2) - 4)) (k : ℕ) :
    layerCount 5 k M =
      if k = 2 then 3 else if k = 3 then 7 else if k = 4 then 5 else if k = 5 then 1 else 0 := by
  have hprof : layerCount 5 1 M = 0 ∧ layerCount 5 2 M = 3 ∧ layerCount 5 3 M = 7 ∧
      layerCount 5 4 M = 5 ∧ layerCount 5 5 M = 1 := by
    rcases (Lambda_eq_secondLevel_iff_of_five_le (by decide)).mp ⟨hM, hkf, hne, hLam⟩ with
      ⟨a, B, hiB, hB, rfl⟩ | ⟨_, T, hT, rfl⟩
    · exact layerCount_three_four_five_of_two
        (isMLS_oneDefect (Finset.card_pos.mp (by omega)))
        (isKernelFree_oneDefect hiB (by omega))
        (layerCount_two_oneDefect (by decide) hiB (by omega))
    · exact layerCount_three_four_five_of_two (isMLS_akBall_three hT)
        (isKernelFree_akBall_three hT) (layerCount_two_akBall_three hT)
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ 6 ≤ k) with
    rfl | rfl | rfl | rfl | rfl | rfl | hk6
  · simp [layerCount_zero_of_mem_intFam hM.mem_intFam]
  · simp [hprof.1]
  · simp [hprof.2.1]
  · simp [hprof.2.2.1]
  · simp [hprof.2.2.2.1]
  · simp [hprof.2.2.2.2]
  · have hzero : layerCount 5 k M = 0 := by
      rw [layerCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro S _ hcard
      have hle : #S ≤ 5 := by simpa using S.card_le_univ
      omega
    rw [hzero]
    split_ifs <;> omega

/-- At $n = 5$, `oneDefect 5 a B` ($a \notin B$, $|B| = 3$) and `akBall 5 T 2` ($|T| = 3$) are
non-isomorphic (`¬ Finset.FamilyIsomorphic`). -/
theorem not_familyIsomorphic_oneDefect_akBall_five {a : Fin 5} {B T : Finset (Fin 5)}
    (hiB : a ∉ B) (hB : #B = 3) (hT : #T = 3) :
    ¬ Finset.FamilyIsomorphic (oneDefect 5 a B) (akBall 5 T 2) := by
  intro ⟨e, he⟩
  let G₁ : Finset (Finset (Fin 5)) := (oneDefect 5 a B).filter fun S ↦ #S = 2
  let G₂ : Finset (Finset (Fin 5)) := (akBall 5 T 2).filter fun S ↦ #S = 2
  have hG_iso : Finset.FamilyIsomorphic G₁ G₂ := by
    rw [Finset.familyIsomorphic_iff]
    refine ⟨e, ?_⟩
    dsimp only [G₁, G₂]
    rw [← he]
    ext S
    simp only [Finset.mem_map, Finset.mem_filter, Equiv.coe_toEmbedding,
      Equiv.finsetCongr_apply]
    constructor
    · rintro ⟨U, ⟨hU, hU2⟩, rfl⟩
      exact ⟨⟨U, hU, rfl⟩, by simpa using hU2⟩
    · rintro ⟨⟨U, hU, rfl⟩, hS2⟩
      exact ⟨U, ⟨hU, by simpa using hS2⟩, rfl⟩
  have htr_eq := hG_iso.transversalNum_eq
  have hG1_ne : G₁.Nonempty := by
    rw [← Finset.card_pos, ← layerCount_def, layerCount_two_oneDefect (by decide) hiB hB]
    decide
  have hG1_star : (G₁ : Set (Finset (Fin 5))).IsStarFamily := by
    rw [Set.isStarFamily_iff]
    refine ⟨a, fun S hS ↦ ?_⟩
    have hSf := Finset.mem_filter.mp (Finset.mem_coe.mp hS)
    rcases mem_oneDefect_iff.mp hSf.1 with ⟨haS, _⟩ | ⟨_, hBS⟩
    · exact haS
    · have := Finset.card_le_card hBS; omega
  have htr1 : G₁.transversalNum = 1 :=
    (Finset.transversalNum_eq_one_iff hG1_ne (fun h ↦ by
      have := (Finset.mem_filter.mp h).2; simp at this)).mpr hG1_star
  have hG2_ne : G₂.Nonempty := by
    rw [← Finset.card_pos, ← layerCount_def, layerCount_two_akBall_three hT]
    decide
  have hG2_not_star : ¬ (G₂ : Set (Finset (Fin 5))).IsStarFamily := by
    rw [Set.isStarFamily_iff]
    rintro ⟨x, hx⟩
    by_cases hxT : x ∈ T
    · have hmem : T.erase x ∈ G₂ := Finset.mem_filter.mpr ⟨mem_akBall_iff.mpr (by
        rw [Finset.inter_eq_left.mpr (Finset.erase_subset x T), Finset.card_erase_of_mem hxT, hT]),
        by rw [Finset.card_erase_of_mem hxT, hT]⟩
      exact Finset.notMem_erase x T (hx hmem)
    · obtain ⟨P, hP_sub, hP_card⟩ := Finset.exists_subset_card_eq (s := T) (n := 2) (by omega)
      have hmem : P ∈ G₂ := Finset.mem_filter.mpr ⟨mem_akBall_iff.mpr (by
        rw [Finset.inter_eq_left.mpr hP_sub, hP_card]), hP_card⟩
      exact hxT (hP_sub (hx hmem))
  have htr2 : G₂.transversalNum ≠ 1 := fun h ↦
    hG2_not_star ((Finset.transversalNum_eq_one_iff hG2_ne (fun h0 ↦ by
      have := (Finset.mem_filter.mp h0).2; simp at this)).mp h)
  exact htr2 (htr_eq.symm.trans htr1)

/-- No function of the layer profile alone can separate the two non-isomorphic second-level types
at $n = 5$. -/
theorem profile_fn_eq_of_oneDefect_akBall_five {α : Type*} (Φ : (ℕ → ℕ) → α)
    {a : Fin 5} {B T : Finset (Fin 5)} (hiB : a ∉ B) (hB : #B = 3) (hT : #T = 3) :
    Φ (fun k ↦ layerCount 5 k (oneDefect 5 a B)) =
      Φ (fun k ↦ layerCount 5 k (akBall 5 T 2)) := by
  congr 1
  ext k
  have h1 := layerCount_five_eq_of_secondLevel
    (isMLS_oneDefect (Finset.card_pos.mp (by omega)))
    (isKernelFree_oneDefect hiB (by omega))
    (oneDefect_ne_oneFlipStar (by decide) hiB (by omega))
    (Lambda_oneDefect_sub_two (by decide) hiB (by omega)) k
  have h2 := layerCount_five_eq_of_secondLevel
    (isMLS_akBall_three hT) (isKernelFree_akBall_three hT)
    (akBall_five_ne_oneFlipStar hT) (Lambda_akBall_five hT) k
  rw [h1, h2]

end OneProfileTwoFamilies

/-! ### 2. Second Level for $\mu_p$ -/

section SecondLevelMu

/-- Algebraic identity $M_2(n, p) - h_2(p) = p - p(1 - p)^{n - 2} + (1 - p) p^{n - 2}$
for $3 \le n$. -/
theorem maxNontrivialMu_sub_gainFn_two_eq {n : ℕ} (hn : 3 ≤ n) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p ≤ 1 / 2) :
    maxNontrivialMu n p - gainFn n 2 p =
      p - p * (1 - p) ^ (n - 2) + (1 - p) * p ^ (n - 2) := by
  rw [maxNontrivialMu_eq hn hp0 hp1, gainFn_def]
  have hn1 : n - 1 = (n - 2) + 1 := by omega
  rw [hn1, pow_succ', pow_succ']
  ring

/-- Second-level upper bound for $\mu_p$: for $5 \le n$, $0 < p < 1 / 2$,
and any kernel-free MLS `M` other than the one-flip stars,
$\mu_p(M) \le p - p(1 - p)^{n - 2} + (1 - p) p^{n - 2}$. -/
theorem mu_p_le_secondLevel_of_ne_oneFlipStar {n : ℕ} (hn : 5 ≤ n) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1 / 2) {M : Finset (Finset (Fin n))} (hM : IsMLS n M) (hkf : IsKernelFree n M)
    (hne : ∀ a : Fin n, M ≠ oneFlipStar n a) :
    mu_p n p M ≤ p - p * (1 - p) ^ (n - 2) + (1 - p) * p ^ (n - 2) := by
  let a₀ : Fin n := ⟨0, by omega⟩
  have hdiff := mu_p_oneFlipStar_sub_mu_p_of_isMLS (by omega : 2 ≤ n) p hM hkf a₀
  have hnonneg : ∀ k ∈ Finset.Ico 2 ((n + 1) / 2),
      0 ≤ (((n - 1).choose (k - 1) : ℝ) - (layerCount n k M : ℝ)) * gainFn n k p := by
    intro k hk
    have hk_bd := Finset.mem_Ico.mp hk
    have hk2n : 2 * k < n := by have := Nat.mul_div_le (n + 1) 2; omega
    have hekr := layerCount_le_choose_pred_of_intersecting (by omega) hk2n.le hM.mem_intFam
    have hcoeff : 0 ≤ ((n - 1).choose (k - 1) : ℝ) - (layerCount n k M : ℝ) := by
      have : (layerCount n k M : ℝ) ≤ ((n - 1).choose (k - 1) : ℝ) := by exact_mod_cast hekr
      linarith
    exact mul_nonneg hcoeff (gainFn_nonneg hk2n hp0.le hp1.le)
  have h2 : 2 ∈ Finset.Ico 2 ((n + 1) / 2) := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
  have hsingle := Finset.single_le_sum hnonneg h2
  have hf2 := layerCount_two_le_sub_two_of_ne_oneFlipStar hn hM hkf hne
  have hcoeff2 : (1 : ℝ) ≤ ((n - 1).choose (2 - 1) : ℝ) - (layerCount n 2 M : ℝ) := by
    rw [show 2 - 1 = 1 by rfl, Nat.choose_one_right]
    have hcast : (1 : ℝ) + (layerCount n 2 M : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 + layerCount n 2 M ≤ n - 1)
    linarith
  have hg2 : gainFn n 2 p ≤ mu_p n p (oneFlipStar n a₀) - mu_p n p M := by
    calc gainFn n 2 p = 1 * gainFn n 2 p := (one_mul _).symm
      _ ≤ (((n - 1).choose (2 - 1) : ℝ) - (layerCount n 2 M : ℝ)) * gainFn n 2 p :=
          mul_le_mul_of_nonneg_right hcoeff2 (gainFn_nonneg (by omega) hp0.le hp1.le)
      _ ≤ mu_p n p (oneFlipStar n a₀) - mu_p n p M := hsingle.trans hdiff.symm.le
  rw [← maxNontrivialMu_sub_gainFn_two_eq (by omega) hp0 hp1.le,
    maxNontrivialMu_eq (by omega) hp0 hp1.le, ← mu_p_oneFlipStar (by omega : 2 ≤ n) p a₀]
  linarith

/-- Exact equality characterization for the second level of $\mu_p$:
for $5 \le n$ and $0 < p < 1 / 2$, a non-extremal kernel-free MLS attains
$p - p(1 - p)^{n - 2} + (1 - p) p^{n - 2}$ iff it is `oneDefect n a B` ($a \notin B$,
$|B| = n - 2$) or ($n = 5$ and) `akBall n T 2` ($|T| = 3$). -/
theorem mu_p_eq_secondLevel_iff {n : ℕ} (hn : 5 ≤ n) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    {M : Finset (Finset (Fin n))} :
    (IsMLS n M ∧ IsKernelFree n M ∧ (∀ a : Fin n, M ≠ oneFlipStar n a) ∧
        mu_p n p M = p - p * (1 - p) ^ (n - 2) + (1 - p) * p ^ (n - 2)) ↔
      (∃ (a : Fin n) (B : Finset (Fin n)), a ∉ B ∧ #B = n - 2 ∧ M = oneDefect n a B) ∨
        (n = 5 ∧ ∃ T : Finset (Fin n), #T = 3 ∧ M = akBall n T 2) := by
  constructor
  · rintro ⟨hM, hkf, hne, hmu⟩
    let a₀ : Fin n := ⟨0, by omega⟩
    have hdiff := mu_p_oneFlipStar_sub_mu_p_of_isMLS (by omega : 2 ≤ n) p hM hkf a₀
    rw [← maxNontrivialMu_sub_gainFn_two_eq (by omega) hp0 hp1.le,
      maxNontrivialMu_eq (by omega) hp0 hp1.le, ← mu_p_oneFlipStar (by omega : 2 ≤ n) p a₀] at hmu
    have hsum_eq : ∑ k ∈ Finset.Ico 2 ((n + 1) / 2),
        (((n - 1).choose (k - 1) : ℝ) - (layerCount n k M : ℝ)) * gainFn n k p =
        gainFn n 2 p := by linarith
    have hnonneg : ∀ k ∈ Finset.Ico 2 ((n + 1) / 2),
        0 ≤ (((n - 1).choose (k - 1) : ℝ) - (layerCount n k M : ℝ)) * gainFn n k p := by
      intro k hk
      have hk_bd := Finset.mem_Ico.mp hk
      have hk2n : 2 * k < n := by have := Nat.mul_div_le (n + 1) 2; omega
      have hekr := layerCount_le_choose_pred_of_intersecting (by omega) hk2n.le hM.mem_intFam
      have hcoeff : 0 ≤ ((n - 1).choose (k - 1) : ℝ) - (layerCount n k M : ℝ) := by
        have : (layerCount n k M : ℝ) ≤ ((n - 1).choose (k - 1) : ℝ) := by exact_mod_cast hekr
        linarith
      exact mul_nonneg hcoeff (gainFn_nonneg hk2n hp0.le hp1.le)
    have h2 : 2 ∈ Finset.Ico 2 ((n + 1) / 2) := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
    have hsingle := Finset.single_le_sum hnonneg h2
    have hg2_pos : 0 < gainFn n 2 p := gainFn_pos (by omega) hp0 hp1
    have hle_one : ((n - 1).choose (2 - 1) : ℝ) - (layerCount n 2 M : ℝ) ≤ 1 := by
      have hmul : (((n - 1).choose (2 - 1) : ℝ) - (layerCount n 2 M : ℝ)) * gainFn n 2 p ≤
          1 * gainFn n 2 p := by linarith
      exact le_of_mul_le_mul_right hmul hg2_pos
    have hf2_le := layerCount_two_le_sub_two_of_ne_oneFlipStar hn hM hkf hne
    have hf2 : layerCount n 2 M = n - 2 := by
      rw [show 2 - 1 = 1 by rfl, Nat.choose_one_right] at hle_one
      have hnat : n - 1 ≤ 1 + layerCount n 2 M := by
        exact_mod_cast (by push_cast; linarith :
          ((n - 1 : ℕ) : ℝ) ≤ ((1 + layerCount n 2 M : ℕ) : ℝ))
      omega
    exact eq_oneDefect_or_akBall_of_layerCount_two_eq_sub_two hn hM hkf hf2
  · rintro (⟨a, B, hiB, hB, rfl⟩ | ⟨rfl, T, hT, rfl⟩)
    · refine ⟨isMLS_oneDefect (Finset.card_pos.mp (by omega)),
        isKernelFree_oneDefect hiB (by omega), oneDefect_ne_oneFlipStar hn hiB hB, ?_⟩
      rw [mu_p_oneDefect hiB, hB]
    · refine ⟨isMLS_akBall_three hT, isKernelFree_akBall_three hT, akBall_five_ne_oneFlipStar hT,
        ?_⟩
      simpa using mu_p_akBall_five hT p

/-- Maximum of $\mu_p$ over kernel-free MLS other than the one-flip stars:
for $5 \le n$ and $0 < p < 1 / 2$,
$\max \mu_p = p - p(1 - p)^{n - 2} + (1 - p) p^{n - 2} = M_2(n, p) - h_2(p)$. -/
theorem sSup_mu_p_nonExtremal_eq {n : ℕ} (hn : 5 ≤ n) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    sSup ((mu_p n p) '' (((kernelFreeMLSFinset n).filter
        fun M ↦ ∀ a : Fin n, M ≠ oneFlipStar n a) : Set (Finset (Finset (Fin n))))) =
      p - p * (1 - p) ^ (n - 2) + (1 - p) * p ^ (n - 2) := by
  let S := (kernelFreeMLSFinset n).filter fun M ↦ ∀ a : Fin n, M ≠ oneFlipStar n a
  let a₀ : Fin n := ⟨0, by omega⟩
  let c₀ : Fin n := ⟨1, by omega⟩
  have hca : c₀ ≠ a₀ := fun h ↦ by have := congrArg Fin.val h; simp [a₀, c₀] at this
  let B₀ : Finset (Fin n) := {a₀, c₀}ᶜ
  have hiB₀ : a₀ ∉ B₀ := by simp [B₀]
  have hB₀ : #B₀ = n - 2 := by
    rw [Finset.card_compl, Finset.card_pair hca.symm, Fintype.card_fin]
  have hmem₀ : oneDefect n a₀ B₀ ∈ S := by
    rw [Finset.mem_filter, mem_kernelFreeMLSFinset_iff]
    exact ⟨⟨isMLS_oneDefect (Finset.card_pos.mp (by omega)),
        isKernelFree_oneDefect hiB₀ (by omega)⟩,
      oneDefect_ne_oneFlipStar hn hiB₀ hB₀⟩
  have hne : ((mu_p n p) '' (S : Set (Finset (Finset (Fin n))))).Nonempty :=
    ⟨mu_p n p (oneDefect n a₀ B₀), oneDefect n a₀ B₀, hmem₀, rfl⟩
  refine le_antisymm ?_ ?_
  · refine csSup_le hne ?_
    rintro _ ⟨M, hM, rfl⟩
    rw [Finset.mem_coe, Finset.mem_filter, mem_kernelFreeMLSFinset_iff] at hM
    exact mu_p_le_secondLevel_of_ne_oneFlipStar hn hp0 hp1 hM.1.1 hM.1.2 hM.2
  · have hval : mu_p n p (oneDefect n a₀ B₀) =
        p - p * (1 - p) ^ (n - 2) + (1 - p) * p ^ (n - 2) := by
      rw [mu_p_oneDefect hiB₀, hB₀]
    rw [← hval]
    exact le_csSup ((Finset.finite_toSet _).image (mu_p n p)).bddAbove
      ⟨oneDefect n a₀ B₀, hmem₀, rfl⟩

end SecondLevelMu

end Papers.arxiv_2607_16040

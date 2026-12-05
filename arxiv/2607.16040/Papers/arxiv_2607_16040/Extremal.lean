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

public import Papers.arxiv_2607_16040.WeightsAndPartitions

import PaperLib.Combinatorics.SetFamily.Shifting
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Extremal $p$-Biased Bound, Maximiser Classification, and $Q$-ary Embedding

This module formalizes Section 3 and the Section 1.2 extremal theorems of El'mira Yu. Kalimulina,
*A gap theorem for non-trivial maximal intersecting families and an exact weighted asymptotic*
(`arXiv:2607.16040`).

## Main declarations

- **Gains, layer counts, and 2-uniform classification**: `gainFn`, `layerCount`,
  `layerCount_one_of_isMLS_isKernelFree`, `layerCount_le_choose_pred_of_intersecting`,
  `layerCount_add_compl_of_isMLS`, `sized_two_intersecting_dichotomy`,
  `eq_star_two_of_sized_two_intersecting_card_eq`.
- **Assembly identities**: `mu_p_eq_sum_layerCount`, `mu_p_sub_mu_p_of_isMLS`,
  `mu_p_star_sub_mu_p_of_isMLS`, `mu_p_oneFlipStar_sub_mu_p_of_isMLS`.
- **Main extremal theorem (`thm:main-mu`)**: `maxNontrivialMu_eq`,
  `mu_p_le_extremal_of_isKernelFree`, `exists_eq_oneFlipStar_of_layerCount_two_eq`,
  `mu_p_eq_maxNontrivialMu_iff_of_five_le`, `mu_p_eq_maxNontrivialMu_iff_of_four`,
  `card_maximisers_four`, `mu_p_eq_maxNontrivialMu_iff_of_three`, `maxNontrivialMu_half`,
  `mu_p_half_eq_iff_isMLS`.
- **$Q$-ary corollary and $\Phi_Q$ embedding (`cor:qary`, `\Phi_Q`)**: `Lambda_Q_oneFlipStar`,
  `Lambda_Q_le_of_isKernelFree`, `Lambda_Q_eq_iff_of_five_le`, `Lambda_Q_eq_iff_of_four`,
  `Lambda_Q_eq_iff_of_three`, `Lambda_Q_two_eq_iff_isMLS`, `Lambda_le_M_star_of_isKernelFree`,
  `phiQ`, `card_phiQ`, `phiQ_coordIntersecting`, `phiQ_coordNontrivial`.
- **Ahlswede--Khachatrian odd balls (`rem:AKball`)**: `akOddBall`, `isMLS_akOddBall`,
  `isKernelFree_akOddBall`, `mu_p_akOddBall_four`, `mu_p_akOddBall_lt_oneFlipStar`.

## Source correspondence

- Section 1.2:
  `maxNontrivialMu_eq`, `mu_p_le_extremal_of_isKernelFree`,
  `mu_p_eq_maxNontrivialMu_iff_of_five_le`, `mu_p_eq_maxNontrivialMu_iff_of_four`,
  `mu_p_eq_maxNontrivialMu_iff_of_three`, `mu_p_half_eq_iff_isMLS`, `Lambda_Q_le_of_isKernelFree`,
  `Lambda_le_M_star_of_isKernelFree`, `phiQ`, `card_phiQ`, `phiQ_coordIntersecting`,
  `phiQ_coordNontrivial`.
- Section 3:
  `gainFn`, `layerCount`, `mu_p_star_sub_mu_p_of_isMLS`, `mu_p_oneFlipStar_sub_mu_p_of_isMLS`,
  `sized_two_intersecting_dichotomy`, `eq_star_two_of_sized_two_intersecting_card_eq`,
  `akOddBall`, `isMLS_akOddBall`, `isKernelFree_akOddBall`, `mu_p_akOddBall_four`,
  `mu_p_akOddBall_lt_oneFlipStar`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_16040

open scoped Finset

/-! ### 1. Gains, Layer Counts, and 2-Uniform Intersecting Classification -/

section GainsAndLayers

/-- The complementary-pair gain $h_k(p) = p^k (1 - p)^{n - k} - p^{n - k} (1 - p)^k$. -/
def gainFn (n k : ℕ) (p : ℝ) : ℝ :=
  p ^ k * (1 - p) ^ (n - k) - p ^ (n - k) * (1 - p) ^ k

/-- Definitional unfolding of `gainFn`. -/
lemma gainFn_def (n k : ℕ) (p : ℝ) :
    gainFn n k p = p ^ k * (1 - p) ^ (n - k) - p ^ (n - k) * (1 - p) ^ k := rfl

/-- At $p = 1 / 2$, the complementary-pair gain vanishes identically. -/
lemma gainFn_half (n k : ℕ) : gainFn n k (1 / 2) = 0 := by
  rw [gainFn_def, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, mul_comm, sub_self]

private lemma gainFn_factor {n k : ℕ} (hk : 2 * k ≤ n) (p : ℝ) :
    gainFn n k p = p ^ k * (1 - p) ^ k * ((1 - p) ^ (n - 2 * k) - p ^ (n - 2 * k)) := by
  have hnk : n - k = k + (n - 2 * k) := by omega
  rw [gainFn_def, hnk, pow_add, pow_add]
  ring

/-- For $2k < n$ and $0 < p < 1 / 2$, the gain `gainFn n k p` is strictly positive. -/
lemma gainFn_pos {n k : ℕ} {p : ℝ} (hk : 2 * k < n) (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    0 < gainFn n k p := by
  rw [gainFn_factor (Nat.le_of_lt hk)]
  have hlt : p < 1 - p := by linarith
  have hpow : p ^ (n - 2 * k) < (1 - p) ^ (n - 2 * k) :=
    pow_lt_pow_left₀ hlt hp0.le (by omega)
  exact mul_pos (mul_pos (pow_pos hp0 k) (pow_pos (by linarith) k)) (sub_pos.mpr hpow)

/-- For $2k < n$ and $0 \le p \le 1 / 2$, the gain `gainFn n k p` is nonnegative. -/
lemma gainFn_nonneg {n k : ℕ} {p : ℝ} (hk : 2 * k < n) (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) :
    0 ≤ gainFn n k p := by
  rw [gainFn_factor (Nat.le_of_lt hk)]
  have hle : p ≤ 1 - p := by linarith
  have hpow : p ^ (n - 2 * k) ≤ (1 - p) ^ (n - 2 * k) := pow_le_pow_left₀ hp0 hle (n - 2 * k)
  exact mul_nonneg (mul_nonneg (pow_nonneg hp0 k) (pow_nonneg (by linarith) k))
    (sub_nonneg.mpr hpow)

/-- The $k$-th layer count $f_k(\mathcal{F}) = |\{S \in \mathcal{F} : |S| = k\}|$. -/
def layerCount (n k : ℕ) (ℱ : Finset (Finset (Fin n))) : ℕ :=
  #(ℱ.filter fun S ↦ #S = k)

/-- Definitional unfolding of `layerCount`. -/
lemma layerCount_def (n k : ℕ) (ℱ : Finset (Finset (Fin n))) :
    layerCount n k ℱ = #(ℱ.filter fun S ↦ #S = k) := rfl

/-- Explicit filter-cardinality formula for `layerCount`. -/
lemma layerCount_eq_card_filter (n k : ℕ) (ℱ : Finset (Finset (Fin n))) :
    layerCount n k ℱ = #(ℱ.filter fun S ↦ #S = k) := rfl

/-- The empty family has zero members in every layer. -/
@[simp]
lemma layerCount_empty (n k : ℕ) : layerCount n k ∅ = 0 := by
  simp [layerCount_def]

/-- Membership in `intFam n` implies layer `0` is empty. -/
lemma layerCount_zero_of_mem_intFam {n : ℕ} {ℱ : Finset (Finset (Fin n))} (hℱ : ℱ ∈ intFam n) :
    layerCount n 0 ℱ = 0 := by
  rw [layerCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro S hS hcard
  rw [Finset.card_eq_zero.mp hcard] at hS
  exact (mem_intFam_iff.mp hℱ).1 hS

/-- For an MLS `M`, layer `n` has count `1` when $1 \le n$. -/
lemma layerCount_univ_of_isMLS {n : ℕ} (hn : 1 ≤ n) {M : Finset (Finset (Fin n))}
    (hM : IsMLS n M) : layerCount n n M = 1 := by
  rw [layerCount_def]
  have hfilt : (M.filter fun S ↦ #S = n) = {Finset.univ} := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨_, hcard⟩
      exact Finset.eq_univ_of_card S (by simpa using hcard)
    · rintro rfl
      exact ⟨hM.univ_mem hn, by simp⟩
  rw [hfilt, Finset.card_singleton]

/-- Every star `Star n a` has layer-$k$ count $\binom{n - 1}{k - 1}$ for $1 \le k$. -/
lemma layerCount_star {n k : ℕ} (hk : 1 ≤ k) (a : Fin n) :
    layerCount n k (Star n a) = (n - 1).choose (k - 1) := by
  rw [layerCount_def]
  have hbij : #((Star n a).filter fun S ↦ #S = k) =
      #((Finset.univ.erase a).powersetCard (k - 1)) := by
    refine Finset.card_bij (fun S _ ↦ S.erase a) ?_ ?_ ?_
    · intro S hS
      obtain ⟨hSa, hSk⟩ := Finset.mem_filter.mp hS
      rw [mem_star_iff] at hSa
      rw [Finset.mem_powersetCard, Finset.card_erase_of_mem hSa, hSk]
      exact ⟨Finset.erase_subset_erase a (Finset.subset_univ S), rfl⟩
    · intro S₁ hS₁ S₂ hS₂ hEq
      have ha₁ : a ∈ S₁ := mem_star_iff.mp (Finset.mem_filter.mp hS₁).1
      have ha₂ : a ∈ S₂ := mem_star_iff.mp (Finset.mem_filter.mp hS₂).1
      rw [← Finset.insert_erase ha₁, ← Finset.insert_erase ha₂, hEq]
    · intro T hT
      obtain ⟨hTsub, hTcard⟩ := Finset.mem_powersetCard.mp hT
      have haT : a ∉ T := fun ha ↦ Finset.notMem_erase a Finset.univ (hTsub ha)
      refine ⟨insert a T, Finset.mem_filter.mpr ⟨mem_star_iff.mpr (Finset.mem_insert_self a T),
        ?_⟩, Finset.erase_insert haT⟩
      rw [Finset.card_insert_of_notMem haT, hTcard, Nat.sub_add_cancel hk]
  rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ a),
    Finset.card_univ, Fintype.card_fin]

/-- A kernel-free MLS contains no singletons, so its layer-$1$ count is `0`. -/
theorem layerCount_one_of_isMLS_isKernelFree {n : ℕ}
    {M : Finset (Finset (Fin n))} (hM : IsMLS n M) (hkf : IsKernelFree n M) :
    layerCount n 1 M = 0 := by
  rw [layerCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro S hS hcard
  obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hcard
  exact hM.singleton_notMem_of_isKernelFree hkf i hS

/-- By Erdős--Ko--Rado, an intersecting family has layer-$k$ count at most
$\binom{n - 1}{k - 1}$ whenever $1 \le k$ and $2k \le n$. -/
theorem layerCount_le_choose_pred_of_intersecting {n k : ℕ} (hk1 : 1 ≤ k) (hk2 : 2 * k ≤ n)
    {ℱ : Finset (Finset (Fin n))} (hℱ : ℱ ∈ intFam n) :
    layerCount n k ℱ ≤ (n - 1).choose (k - 1) := by
  rw [layerCount_def]
  let 𝒜 := ℱ.filter fun S ↦ #S = k
  have hsz : (𝒜 : Set (Finset (Fin n))).Sized k :=
    fun _ hS ↦ (Finset.mem_filter.mp (Finset.mem_coe.mp hS)).2
  have hint : (𝒜 : Set (Finset (Fin n))).Intersecting :=
    (mem_intFam_iff.mp hℱ).2.mono (Finset.filter_subset _ _)
  have hcross : Set.CrossIntersecting (𝒜 : Set (Finset (Fin n))) (𝒜 : Set (Finset (Fin n))) :=
    fun _ ha _ hb ↦ hint ha hb
  have hle := Finset.min_card_le_choose_pred_of_sized_crossIntersecting hk1
    (by simpa using hk2) hsz hsz hcross
  simpa [𝒜] using hle

/-- Complementary layer counts of an MLS sum to $\binom{n}{k}$ for $1 \le n$ and $k \le n$. -/
theorem layerCount_add_compl_of_isMLS_of_le {n k : ℕ} (hn : 1 ≤ n) (hkn : k ≤ n)
    {M : Finset (Finset (Fin n))} (hM : IsMLS n M) :
    layerCount n k M + layerCount n (n - k) M = n.choose k := by
  let L : Finset (Finset (Fin n)) := Finset.univ.powersetCard k
  have hL_card : #L = n.choose k := by simp [L]
  let M₁ : Finset (Finset (Fin n)) := M.filter fun S ↦ #S = k
  let M₂ : Finset (Finset (Fin n)) := M.filter fun S ↦ #S = n - k
  have hM₁_sub : M₁ ⊆ L := fun S hS ↦
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, (Finset.mem_filter.mp hS).2⟩
  have hM₂_eq : M₂.image compl = L \ M₁ := by
    ext S
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_sdiff, L, M₁, M₂,
      Finset.mem_powersetCard, Finset.subset_univ, true_and]
    constructor
    · rintro ⟨T, ⟨hTM, hTc⟩, rfl⟩
      have hcard : #Tᶜ = k := by
        rw [Finset.card_compl, Fintype.card_fin, hTc]
        omega
      exact ⟨hcard, fun ⟨hTcM, _⟩ ↦ hM.compl_notMem_of_mem hTM hTcM⟩
    · rintro ⟨hSk, hnot⟩
      have hSnM : S ∉ M := fun hSM ↦ hnot ⟨hSM, hSk⟩
      refine ⟨Sᶜ, ⟨hM.compl_mem_of_notMem hn hSnM, ?_⟩, compl_compl S⟩
      rw [Finset.card_compl, Fintype.card_fin, hSk]
  have hcard₂ : #M₂ = #(L \ M₁) := by
    rw [← hM₂_eq, Finset.card_image_of_injective M₂ compl_injective]
  rw [layerCount_def, layerCount_def]
  change #M₁ + #M₂ = n.choose k
  rw [hcard₂, Finset.card_sdiff_of_subset hM₁_sub, hL_card]
  exact Nat.add_sub_cancel' (hL_card ▸ Finset.card_le_card hM₁_sub)

/-- Complementary layer counts of an MLS sum to $\binom{n}{k}$ whenever $1 \le n$ and $2k < n$. -/
theorem layerCount_add_compl_of_isMLS {n k : ℕ} (hn : 1 ≤ n) (hk : 2 * k < n)
    {M : Finset (Finset (Fin n))} (hM : IsMLS n M) :
    layerCount n k M + layerCount n (n - k) M = n.choose k :=
  layerCount_add_compl_of_isMLS_of_le hn (by omega) hM

/-- A `2`-uniform intersecting family on `Fin n` ($1 \le n$) is either contained in a star or
contained in $\binom{T}{2}$ for some $3$-element subset $T$. -/
theorem sized_two_intersecting_dichotomy {n : ℕ} (hn : 1 ≤ n)
    {𝒢 : Finset (Finset (Fin n))} (hsz : ∀ S ∈ 𝒢, #S = 2)
    (hint : (𝒢 : Set (Finset (Fin n))).Intersecting) :
    (∃ a : Fin n, ∀ S ∈ 𝒢, a ∈ S) ∨ (∃ T : Finset (Fin n), #T = 3 ∧ 𝒢 ⊆ T.powersetCard 2) := by
  by_cases hstar : ∃ a : Fin n, ∀ S ∈ 𝒢, a ∈ S
  · exact Or.inl hstar
  · right
    push Not at hstar
    have hne : 𝒢.Nonempty := by
      by_contra hE
      rw [Finset.not_nonempty_iff_eq_empty] at hE
      subst hE
      obtain ⟨S, hS, _⟩ := hstar ⟨0, hn⟩
      exact Finset.notMem_empty S hS
    obtain ⟨S₀, hS₀⟩ := hne
    obtain ⟨a, b, hab, hS₀_eq⟩ := Finset.card_eq_two.mp (hsz S₀ hS₀)
    obtain ⟨S₁, hS₁, haS₁⟩ := hstar a
    have hbS₁ : b ∈ S₁ := by
      have hnd : ¬ Disjoint S₀ S₁ := hint hS₀ hS₁
      obtain ⟨x, hx0, hx1⟩ := Finset.not_disjoint_iff.mp hnd
      rw [hS₀_eq, Finset.mem_insert, Finset.mem_singleton] at hx0
      rcases hx0 with rfl | rfl
      · exact False.elim (haS₁ hx1)
      · exact hx1
    have hS₁_er : #(S₁.erase b) = 1 := by rw [Finset.card_erase_of_mem hbS₁, hsz S₁ hS₁]
    obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hS₁_er
    have hc_mem : c ∈ S₁.erase b := hc_eq ▸ Finset.mem_singleton_self c
    have hcb : c ≠ b := (Finset.mem_erase.mp hc_mem).1
    have hca : c ≠ a := fun hEq ↦ haS₁ (hEq ▸ (Finset.mem_erase.mp hc_mem).2)
    have hS₁_eq : S₁ = {b, c} := by
      rw [← Finset.insert_erase hbS₁, hc_eq]
    obtain ⟨S₂, hS₂, hbS₂⟩ := hstar b
    have haS₂ : a ∈ S₂ := by
      obtain ⟨x, hx0, hx2⟩ := Finset.not_disjoint_iff.mp (hint hS₀ hS₂)
      rw [hS₀_eq, Finset.mem_insert, Finset.mem_singleton] at hx0
      rcases hx0 with rfl | rfl
      · exact hx2
      · exact False.elim (hbS₂ hx2)
    have hcS₂ : c ∈ S₂ := by
      obtain ⟨x, hx1, hx2⟩ := Finset.not_disjoint_iff.mp (hint hS₁ hS₂)
      rw [hS₁_eq, Finset.mem_insert, Finset.mem_singleton] at hx1
      rcases hx1 with rfl | rfl
      · exact False.elim (hbS₂ hx2)
      · exact hx2
    have hS₂_eq : S₂ = {a, c} := by
      symm
      refine Finset.eq_of_subset_of_card_le ?_ (by rw [hsz S₂ hS₂, Finset.card_pair hca.symm])
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    let T : Finset (Fin n) := {a, b, c}
    have hT_card : #T = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hab, hca.symm]), Finset.card_pair hcb.symm]
    refine ⟨T, hT_card, fun S hS ↦ Finset.mem_powersetCard.mpr ⟨?_, hsz S hS⟩⟩
    intro x hx
    by_contra hxT
    have hS_er : #(S.erase x) = 1 := by rw [Finset.card_erase_of_mem hx, hsz S hS]
    obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp hS_er
    have hS_eq : S = {x, y} := by rw [← Finset.insert_erase hx, hy_eq]
    have hmeet0 : y ∈ S₀ := by
      obtain ⟨z, hzS, hz0⟩ := Finset.not_disjoint_iff.mp (hint hS hS₀)
      rw [hS_eq, Finset.mem_insert, Finset.mem_singleton] at hzS
      rcases hzS with rfl | rfl
      · exfalso
        rw [hS₀_eq, Finset.mem_insert, Finset.mem_singleton] at hz0
        rcases hz0 with rfl | rfl <;> exact hxT (by simp [T])
      · exact hz0
    have hmeet1 : y ∈ S₁ := by
      obtain ⟨z, hzS, hz1⟩ := Finset.not_disjoint_iff.mp (hint hS hS₁)
      rw [hS_eq, Finset.mem_insert, Finset.mem_singleton] at hzS
      rcases hzS with rfl | rfl
      · exfalso
        rw [hS₁_eq, Finset.mem_insert, Finset.mem_singleton] at hz1
        rcases hz1 with rfl | rfl <;> exact hxT (by simp [T])
      · exact hz1
    have hmeet2 : y ∈ S₂ := by
      obtain ⟨z, hzS, hz2⟩ := Finset.not_disjoint_iff.mp (hint hS hS₂)
      rw [hS_eq, Finset.mem_insert, Finset.mem_singleton] at hzS
      rcases hzS with rfl | rfl
      · exfalso
        rw [hS₂_eq, Finset.mem_insert, Finset.mem_singleton] at hz2
        rcases hz2 with rfl | rfl <;> exact hxT (by simp [T])
      · exact hz2
    rw [hS₀_eq, Finset.mem_insert, Finset.mem_singleton] at hmeet0
    rw [hS₁_eq, Finset.mem_insert, Finset.mem_singleton] at hmeet1
    rw [hS₂_eq, Finset.mem_insert, Finset.mem_singleton] at hmeet2
    rcases hmeet0 with rfl | rfl <;> rcases hmeet1 with h1 | h1 <;> rcases hmeet2 with h2 | h2 <;>
      simp_all

/-- A `2`-uniform family whose members all contain `a` is contained in
`(Finset.univ.erase a).image ({a, ·})`. -/
lemma subset_starTwo_of_forall_mem {n : ℕ} {𝒢 : Finset (Finset (Fin n))} {a : Fin n}
    (hsz : ∀ S ∈ 𝒢, #S = 2) (hmem : ∀ S ∈ 𝒢, a ∈ S) :
    𝒢 ⊆ (Finset.univ.erase a).image ({a, ·}) := by
  intro S hS
  have haS : a ∈ S := hmem S hS
  have her : #(S.erase a) = 1 := by rw [Finset.card_erase_of_mem haS, hsz S hS]
  obtain ⟨b, hb⟩ := Finset.card_eq_one.mp her
  have hba : b ≠ a := (Finset.mem_erase.mp (hb ▸ Finset.mem_singleton_self b)).1
  refine Finset.mem_image.mpr ⟨b, Finset.mem_erase.mpr ⟨hba, Finset.mem_univ b⟩, ?_⟩
  rw [← Finset.insert_erase haS, hb]

/-- The `2`-uniform star at `a` has cardinality `n - 1`. -/
lemma card_starTwo (n : ℕ) (a : Fin n) :
    #((Finset.univ.erase a).image ({a, ·} : Fin n → Finset (Fin n))) = n - 1 := by
  rw [Finset.card_image_of_injOn, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ,
    Fintype.card_fin]
  intro b₁ hb₁ b₂ hb₂ hEq
  dsimp only at hEq
  have hb₁a : b₁ ≠ a := (Finset.mem_coe.mp hb₁ |> Finset.mem_erase.mp).1
  have hmem : b₁ ∈ ({a, b₂} : Finset (Fin n)) :=
    hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b₁)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  exact hmem.resolve_left hb₁a

/-- A `3`-element subset `𝒢` of `T.powersetCard 2` with `#T = 3` equals `T.powersetCard 2`. -/
private lemma eq_powersetCard_two_of_subset_card_three {n : ℕ} {T : Finset (Fin n)} (hT : #T = 3)
    {𝒢 : Finset (Finset (Fin n))} (hsub : 𝒢 ⊆ T.powersetCard 2) (hcard : #𝒢 = 3) :
    𝒢 = T.powersetCard 2 :=
  Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_powersetCard, hT, hcard]; decide)

/-- For $5 \le n$, every `2`-uniform intersecting family of size $n - 1$ is uniquely a `2`-star
`(Finset.univ.erase a).image ({a, ·})`. -/
theorem eq_star_two_of_sized_two_intersecting_card_eq {n : ℕ} (hn : 5 ≤ n)
    {𝒢 : Finset (Finset (Fin n))} (hsz : ∀ S ∈ 𝒢, #S = 2)
    (hint : (𝒢 : Set (Finset (Fin n))).Intersecting) (hcard : #𝒢 = n - 1) :
    ∃! a : Fin n, 𝒢 = (Finset.univ.erase a).image ({a, ·}) := by
  rcases sized_two_intersecting_dichotomy (by omega) hsz hint with
    ⟨a, ha⟩ | ⟨T, hT, hsub⟩
  · have hsub : 𝒢 ⊆ (Finset.univ.erase a).image ({a, ·}) :=
      subset_starTwo_of_forall_mem hsz ha
    have hEq : 𝒢 = (Finset.univ.erase a).image ({a, ·}) :=
      Finset.eq_of_subset_of_card_le hsub (by rw [card_starTwo, hcard])
    refine ⟨a, hEq, fun b hb ↦ ?_⟩
    by_contra hba
    have hrest : 0 < #((Finset.univ.erase a).erase b) := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hba, Finset.mem_univ b⟩),
        Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨c, hc⟩ := Finset.card_pos.mp hrest
    have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
    have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
    have hmem : ({a, c} : Finset (Fin n)) ∈ 𝒢 :=
      hEq ▸ Finset.mem_image.mpr ⟨c, Finset.mem_erase.mpr ⟨hca, Finset.mem_univ c⟩, rfl⟩
    rw [hb] at hmem
    obtain ⟨d, _, hd⟩ := Finset.mem_image.mp hmem
    have hbm : b ∈ ({a, c} : Finset (Fin n)) := hd ▸ Finset.mem_insert_self b {d}
    simp only [Finset.mem_insert, Finset.mem_singleton] at hbm
    rcases hbm with rfl | rfl
    · exact hba rfl
    · exact hcb rfl
  · exfalso
    have hle := Finset.card_le_card hsub
    rw [Finset.card_powersetCard, hT, hcard] at hle
    norm_num at hle
    omega

end GainsAndLayers

/-! ### 2. Assembly Identity -/

section AssemblyIdentity

/-- Decomposition of $\mu_p(\mathcal{F})$ by layer counts. -/
theorem mu_p_eq_sum_layerCount (n : ℕ) (p : ℝ) (ℱ : Finset (Finset (Fin n))) :
    mu_p n p ℱ = ∑ k ∈ Finset.range (n + 1),
      (layerCount n k ℱ : ℝ) * (p ^ k * (1 - p) ^ (n - k)) := by
  rw [mu_p_eq_sum]
  have hmaps : ∀ S ∈ ℱ, #S ∈ Finset.range (n + 1) := fun S _ ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using S.card_le_univ))
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) hmaps]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hin : ∑ S ∈ ℱ with #S = k, p ^ #S * (1 - p) ^ (n - #S) =
      ∑ _S ∈ ℱ with #_S = k, p ^ k * (1 - p) ^ (n - k) :=
    Finset.sum_congr rfl fun S hS ↦ by rw [(Finset.mem_filter.mp hS).2]
  rw [hin, Finset.sum_const, nsmul_eq_mul, layerCount_def]

/-- Complementary-pair difference identity for any two MLS on `Fin n` ($1 \le n$). -/
theorem mu_p_sub_mu_p_of_isMLS {n : ℕ} (hn : 1 ≤ n) (p : ℝ)
    {M₁ M₂ : Finset (Finset (Fin n))} (hM₁ : IsMLS n M₁) (hM₂ : IsMLS n M₂) :
    mu_p n p M₁ - mu_p n p M₂ =
      ∑ k ∈ Finset.Ico 1 ((n + 1) / 2),
        ((layerCount n k M₁ : ℝ) - (layerCount n k M₂ : ℝ)) * gainFn n k p := by
  let w : ℕ → ℝ := fun k ↦ p ^ k * (1 - p) ^ (n - k)
  let d : ℕ → ℝ := fun k ↦ (layerCount n k M₁ : ℝ) - (layerCount n k M₂ : ℝ)
  rw [mu_p_eq_sum_layerCount, mu_p_eq_sum_layerCount, ← Finset.sum_sub_distrib]
  have hsub_eq : ∑ k ∈ Finset.range (n + 1),
      ((layerCount n k M₁ : ℝ) * w k - (layerCount n k M₂ : ℝ) * w k) =
      ∑ k ∈ Finset.range (n + 1), d k * w k :=
    Finset.sum_congr rfl fun k _ ↦ by dsimp only [d]; ring
  rw [hsub_eq]
  have hd0 : d 0 = 0 := by
    simp [d, layerCount_zero_of_mem_intFam hM₁.mem_intFam,
      layerCount_zero_of_mem_intFam hM₂.mem_intFam]
  have hdn : d n = 0 := by
    simp [d, layerCount_univ_of_isMLS hn hM₁, layerCount_univ_of_isMLS hn hM₂]
  have hsplit_top : Finset.range (n + 1) = insert n (Finset.range n) := Finset.range_add_one
  have hnot_n : n ∉ Finset.range n := Finset.notMem_range_self
  rw [hsplit_top, Finset.sum_insert hnot_n, hdn, zero_mul, zero_add]
  have hsplit_zero : Finset.range n = insert 0 (Finset.Ico 1 n) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  have hnot_zero : 0 ∉ Finset.Ico 1 n := by simp
  rw [hsplit_zero, Finset.sum_insert hnot_zero, hd0, zero_mul, zero_add]
  let lo : Finset ℕ := Finset.Ico 1 ((n + 1) / 2)
  let hi : Finset ℕ := lo.image fun k ↦ n - k
  have hdisj : Disjoint lo hi := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [lo, hi, Finset.mem_image, Finset.mem_Ico] at hx1 hx2
    obtain ⟨y, hy, rfl⟩ := hx2
    omega
  have hhi_sum : ∑ k ∈ hi, d k * w k = ∑ k ∈ lo, d (n - k) * w (n - k) := by
    rw [Finset.sum_image]
    intro x hx y hy hxy
    rw [Finset.mem_coe] at hx hy
    simp only [lo, Finset.mem_Ico] at hx hy
    dsimp only at hxy
    omega
  have hpair_sum : ∀ k ∈ lo, d k * w k + d (n - k) * w (n - k) = d k * gainFn n k p := by
    intro k hk
    have hk_bd : 1 ≤ k ∧ k < (n + 1) / 2 := Finset.mem_Ico.mp hk
    have hcomp1 := layerCount_add_compl_of_isMLS hn (by omega : 2 * k < n) hM₁
    have hcomp2 := layerCount_add_compl_of_isMLS hn (by omega : 2 * k < n) hM₂
    have hd_comp : d (n - k) = -d k := by
      have hc1 : (layerCount n k M₁ : ℝ) + (layerCount n (n - k) M₁ : ℝ) = (n.choose k : ℝ) := by
        exact_mod_cast hcomp1
      have hc2 : (layerCount n k M₂ : ℝ) + (layerCount n (n - k) M₂ : ℝ) = (n.choose k : ℝ) := by
        exact_mod_cast hcomp2
      dsimp only [d]
      linarith
    have hw_diff : w k - w (n - k) = gainFn n k p := by
      dsimp only [w]
      rw [gainFn_def, Nat.sub_sub_self (by omega : k ≤ n)]
    rw [hd_comp, ← hw_diff]
    ring
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hpart : Finset.Ico 1 (m + m) = insert m (lo ∪ hi) := by
      ext x
      simp only [lo, hi, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_Ico]
      constructor
      · intro hx
        rcases lt_trichotomy x m with hlt | rfl | hgt
        · right; left; omega
        · left; rfl
        · right; right; refine ⟨m + m - x, by omega, by omega⟩
      · rintro (rfl | h | ⟨y, hy, rfl⟩) <;> omega
    have hm_not : m ∉ lo ∪ hi := by
      simp only [lo, hi, Finset.mem_union, Finset.mem_image, Finset.mem_Ico]
      rintro (h | ⟨y, hy, hyEq⟩) <;> omega
    have hdm : d m = 0 := by
      have hm1 := layerCount_add_compl_of_isMLS_of_le hn (by omega : m ≤ m + m) hM₁
      have hm2 := layerCount_add_compl_of_isMLS_of_le hn (by omega : m ≤ m + m) hM₂
      rw [show m + m - m = m by omega] at hm1 hm2
      have hcast1 : (layerCount (m + m) m M₁ : ℝ) + (layerCount (m + m) m M₁ : ℝ) =
          ((m + m).choose m : ℝ) := by exact_mod_cast hm1
      have hcast2 : (layerCount (m + m) m M₂ : ℝ) + (layerCount (m + m) m M₂ : ℝ) =
          ((m + m).choose m : ℝ) := by exact_mod_cast hm2
      dsimp only [d]
      linarith
    rw [hpart, Finset.sum_insert hm_not, hdm, zero_mul, zero_add, Finset.sum_union hdisj,
      hhi_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl hpair_sum
  · have hpart : Finset.Ico 1 (2 * m + 1) = lo ∪ hi := by
      ext x
      simp only [lo, hi, Finset.mem_union, Finset.mem_image, Finset.mem_Ico]
      constructor
      · intro hx
        by_cases hlt : x < m + 1
        · left; omega
        · right; refine ⟨2 * m + 1 - x, by omega, by omega⟩
      · rintro (h | ⟨y, hy, rfl⟩) <;> omega
    rw [hpart, Finset.sum_union hdisj, hhi_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl hpair_sum

/-- Assembly identity comparing a star and any kernel-free MLS
($2 \le n$). -/
theorem mu_p_star_sub_mu_p_of_isMLS {n : ℕ} (hn : 2 ≤ n) (p : ℝ)
    {M : Finset (Finset (Fin n))} (hM : IsMLS n M) (hkf : IsKernelFree n M) (a : Fin n) :
    mu_p n p (Star n a) - mu_p n p M =
      (p * (1 - p) ^ (n - 1) - (1 - p) * p ^ (n - 1)) +
        ∑ k ∈ Finset.Ico 2 ((n + 1) / 2),
          (((n - 1).choose (k - 1) : ℝ) - (layerCount n k M : ℝ)) * gainFn n k p := by
  by_cases hn2 : n = 2
  · exfalso
    exact not_exists_kernelFree_intFam_of_le_two (by omega) (by omega)
      ⟨M, hM.mem_intFam, hkf⟩
  · have hn3 : 3 ≤ n := by omega
    rw [mu_p_sub_mu_p_of_isMLS (by omega) p (isMLS_star n a) hM]
    have hsplit : Finset.Ico 1 ((n + 1) / 2) = insert 1 (Finset.Ico 2 ((n + 1) / 2)) := by
      ext k
      simp only [Finset.mem_insert, Finset.mem_Ico]
      omega
    have hnot1 : 1 ∉ Finset.Ico 2 ((n + 1) / 2) := by simp
    rw [hsplit, Finset.sum_insert hnot1]
    have h1_star : layerCount n 1 (Star n a) = 1 := by
      rw [layerCount_star le_rfl a, Nat.sub_self, Nat.choose_zero_right]
    have h1_M : layerCount n 1 M = 0 := layerCount_one_of_isMLS_isKernelFree hM hkf
    have hg1 : gainFn n 1 p = p * (1 - p) ^ (n - 1) - (1 - p) * p ^ (n - 1) := by
      rw [gainFn_def, pow_one, pow_one, mul_comm (p ^ (n - 1)) (1 - p)]
    rw [h1_star, h1_M, Nat.cast_one, Nat.cast_zero, sub_zero, one_mul, hg1]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := by have := (Finset.mem_Ico.mp hk).1; omega
    rw [layerCount_star hk1 a]

/-- Assembly identity relative to a one-flip star $\mathcal{F}_a^*$ for $2 \le n$. -/
theorem mu_p_oneFlipStar_sub_mu_p_of_isMLS {n : ℕ} (hn : 2 ≤ n) (p : ℝ)
    {M : Finset (Finset (Fin n))} (hM : IsMLS n M) (hkf : IsKernelFree n M) (a : Fin n) :
    mu_p n p (oneFlipStar n a) - mu_p n p M =
      ∑ k ∈ Finset.Ico 2 ((n + 1) / 2),
        (((n - 1).choose (k - 1) : ℝ) - (layerCount n k M : ℝ)) * gainFn n k p := by
  have hstar := mu_p_star_sub_mu_p_of_isMLS hn p hM hkf a
  rw [mu_p_star] at hstar
  rw [mu_p_oneFlipStar hn]
  linarith

end AssemblyIdentity

/-! ### 3. Main Extremal Theorem -/

section MainExtremalTheorem

/-- Every kernel-free intersecting family on `Fin n` ($3 \le n$, $0 < p \le 1 / 2$) satisfies
$\mu_p(\mathcal{F}) \le p - p(1 - p)^{n - 1} + (1 - p) p^{n - 1}$. -/
theorem mu_p_le_extremal_of_isKernelFree {n : ℕ} (hn : 3 ≤ n) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p ≤ 1 / 2) {ℱ : Finset (Finset (Fin n))} (hℱ : ℱ ∈ intFam n)
    (hkf : IsKernelFree n ℱ) :
    mu_p n p ℱ ≤ p - p * (1 - p) ^ (n - 1) + (1 - p) * p ^ (n - 1) := by
  obtain ⟨M, hM, hMkf, hsub⟩ := exists_kernelFreeMLS_superset hℱ hkf
  have hp_le1 : p ≤ 1 := by linarith
  have hmono : mu_p n p ℱ ≤ mu_p n p M := mu_p_mono hp0.le hp_le1 hsub
  let a : Fin n := ⟨0, by omega⟩
  have hdiff := mu_p_oneFlipStar_sub_mu_p_of_isMLS (by omega : 2 ≤ n) p hM hMkf a
  have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.Ico 2 ((n + 1) / 2),
      (((n - 1).choose (k - 1) : ℝ) - (layerCount n k M : ℝ)) * gainFn n k p := by
    refine Finset.sum_nonneg fun k hk ↦ ?_
    have hk_bd := Finset.mem_Ico.mp hk
    have hekr : layerCount n k M ≤ (n - 1).choose (k - 1) :=
      layerCount_le_choose_pred_of_intersecting (by omega) (by omega) hM.mem_intFam
    have hcoeff : 0 ≤ ((n - 1).choose (k - 1) : ℝ) - (layerCount n k M : ℝ) := by
      have : (layerCount n k M : ℝ) ≤ ((n - 1).choose (k - 1) : ℝ) := by exact_mod_cast hekr
      linarith
    exact mul_nonneg hcoeff (gainFn_nonneg (by omega) hp0.le hp1)
  have hle_ofs : mu_p n p M ≤ mu_p n p (oneFlipStar n a) := by linarith
  rw [mu_p_oneFlipStar (by omega : 2 ≤ n)] at hle_ofs
  exact hmono.trans hle_ofs

/-- Closed form for $M_2(n, p)$ for $3 \le n$ and $0 < p \le 1 / 2$. -/
theorem maxNontrivialMu_eq {n : ℕ} (hn : 3 ≤ n) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    maxNontrivialMu n p = p - p * (1 - p) ^ (n - 1) + (1 - p) * p ^ (n - 1) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨ℱ, hℱ, hEq⟩ := exists_kernelFreeIntFam_eq_maxNontrivialMu hn p
    rw [← hEq]
    rw [mem_kernelFreeIntFam_iff] at hℱ
    exact mu_p_le_extremal_of_isKernelFree hn hp0 hp1 hℱ.1 hℱ.2
  · let a : Fin n := ⟨0, by omega⟩
    have hle := le_maxNontrivialMu p (oneFlipStar_mem_intFam (by omega) a)
      (isKernelFree_oneFlipStar hn a)
    rwa [mu_p_oneFlipStar (by omega : 2 ≤ n)] at hle

private lemma eq_of_subset_of_mu_p_eq {n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {ℱ 𝒢 : Finset (Finset (Fin n))} (hsub : ℱ ⊆ 𝒢) (hEq : mu_p n p ℱ = mu_p n p 𝒢) :
    ℱ = 𝒢 := by
  by_contra hne
  have hdiff_ne : (𝒢 \ ℱ).Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hE ↦
    hne (Finset.Subset.antisymm hsub (Finset.sdiff_eq_empty_iff_subset.mp hE))
  have hun : ℱ ∪ (𝒢 \ ℱ) = 𝒢 := Finset.union_sdiff_of_subset hsub
  have hd : Disjoint ℱ (𝒢 \ ℱ) := disjoint_sdiff_self_right
  have hpos : 0 < mu_p n p (𝒢 \ ℱ) := mu_p_pos_of_nonempty hp0 hp1 hdiff_ne
  have hadd := mu_p_union_of_disjoint p hd
  rw [hun] at hadd
  linarith

/-- Any kernel-free intersecting family attaining `maxNontrivialMu n p` for $0 < p < 1$
must be a kernel-free MLS. -/
lemma isMLS_of_mu_p_eq_maxNontrivialMu {n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {ℱ : Finset (Finset (Fin n))} (hℱ : ℱ ∈ intFam n) (hkf : IsKernelFree n ℱ)
    (hEq : mu_p n p ℱ = maxNontrivialMu n p) : IsMLS n ℱ := by
  obtain ⟨M, hM, hMkf, hsub⟩ := exists_kernelFreeMLS_superset hℱ hkf
  have hle : mu_p n p M ≤ maxNontrivialMu n p := le_maxNontrivialMu p hM.mem_intFam hMkf
  have hmono : mu_p n p ℱ ≤ mu_p n p M := mu_p_mono hp0.le hp1.le hsub
  have hℱM : ℱ = M := eq_of_subset_of_mu_p_eq hp0 hp1 hsub (le_antisymm hmono (by linarith))
  exact hℱM ▸ hM

/-- Layer-2 rigidity: for $5 \le n$, any kernel-free MLS with $f_2(M) = n - 1$ is a one-flip star
$\mathcal{F}_a^*$ for some $a \in [n]$. -/
theorem exists_eq_oneFlipStar_of_layerCount_two_eq {n : ℕ} (hn : 5 ≤ n)
    {M : Finset (Finset (Fin n))} (hM : IsMLS n M) (hkf : IsKernelFree n M)
    (hf2 : layerCount n 2 M = n - 1) : ∃ a : Fin n, M = oneFlipStar n a := by
  let 𝒢 : Finset (Finset (Fin n)) := M.filter fun S ↦ #S = 2
  have hsz : ∀ S ∈ 𝒢, #S = 2 := fun S hS ↦ (Finset.mem_filter.mp hS).2
  have hint : (𝒢 : Set (Finset (Fin n))).Intersecting :=
    hM.intersecting.mono (Finset.filter_subset _ _)
  have hcard : #𝒢 = n - 1 := by rwa [← layerCount_def]
  obtain ⟨a, ha_eq, _⟩ := eq_star_two_of_sized_two_intersecting_card_eq hn hsz hint hcard
  have hsub : M ⊆ oneFlipStar n a := by
    intro S hS
    rw [mem_oneFlipStar_iff]
    by_cases haS : a ∈ S
    · refine Or.inr ⟨haS, fun hEq ↦ hM.singleton_notMem_of_isKernelFree hkf a (hEq ▸ hS)⟩
    · left
      ext b
      simp only [Finset.mem_compl, Finset.mem_singleton]
      refine ⟨fun hb hba ↦ haS (hba ▸ hb), fun hba ↦ ?_⟩
      have hpair : ({a, b} : Finset (Fin n)) ∈ 𝒢 := by
        rw [ha_eq]
        exact Finset.mem_image.mpr ⟨b, Finset.mem_erase.mpr ⟨hba, Finset.mem_univ b⟩, rfl⟩
      have hnd : ¬ Disjoint S ({a, b} : Finset (Fin n)) :=
        hM.intersecting hS (Finset.mem_filter.mp hpair).1
      obtain ⟨x, hxS, hxab⟩ := Finset.not_disjoint_iff.mp hnd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxab
      rcases hxab with rfl | rfl
      · exact False.elim (haS hxS)
      · exact hxS
  exact ⟨a, (hM.2 (oneFlipStar n a) (oneFlipStar_mem_intFam (by omega) a) hsub).symm⟩

/-- Equality characterization in Theorem `thm:main-mu`(i) for $5 \le n$ and $0 < p < 1 / 2$. -/
theorem mu_p_eq_maxNontrivialMu_iff_of_five_le {n : ℕ} (hn : 5 ≤ n) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1 / 2) {ℱ : Finset (Finset (Fin n))} (hℱ : ℱ ∈ intFam n)
    (hkf : IsKernelFree n ℱ) :
    mu_p n p ℱ = maxNontrivialMu n p ↔ ∃ a : Fin n, ℱ = oneFlipStar n a := by
  constructor
  · intro hEq
    have hM : IsMLS n ℱ := isMLS_of_mu_p_eq_maxNontrivialMu hp0 (by linarith) hℱ hkf hEq
    rw [maxNontrivialMu_eq (by omega) hp0 hp1.le] at hEq
    let a₀ : Fin n := ⟨0, by omega⟩
    have hdiff := mu_p_oneFlipStar_sub_mu_p_of_isMLS (by omega : 2 ≤ n) p hM hkf a₀
    rw [mu_p_oneFlipStar (by omega : 2 ≤ n), hEq, sub_self] at hdiff
    have hnonneg : ∀ k ∈ Finset.Ico 2 ((n + 1) / 2),
        0 ≤ (((n - 1).choose (k - 1) : ℝ) - (layerCount n k ℱ : ℝ)) * gainFn n k p := by
      intro k hk
      have hk_bd := Finset.mem_Ico.mp hk
      have hk2n : 2 * k < n := by have := Nat.mul_div_le (n + 1) 2; omega
      have hekr : layerCount n k ℱ ≤ (n - 1).choose (k - 1) :=
        layerCount_le_choose_pred_of_intersecting (by omega) hk2n.le hℱ
      have hcoeff : 0 ≤ ((n - 1).choose (k - 1) : ℝ) - (layerCount n k ℱ : ℝ) := by
        have : (layerCount n k ℱ : ℝ) ≤ ((n - 1).choose (k - 1) : ℝ) := by exact_mod_cast hekr
        linarith
      exact mul_nonneg hcoeff (gainFn_nonneg hk2n hp0.le hp1.le)
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hdiff.symm
    have h2 : 2 ∈ Finset.Ico 2 ((n + 1) / 2) := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
    have hterm2 := hzero 2 h2
    have hg2 : gainFn n 2 p ≠ 0 := (gainFn_pos (by omega) hp0 hp1).ne'
    have hdiff2 : ((n - 1).choose 1 : ℝ) - (layerCount n 2 ℱ : ℝ) = 0 :=
      (mul_eq_zero.mp hterm2).resolve_right hg2
    have hf2 : layerCount n 2 ℱ = n - 1 := by
      have hcast : (layerCount n 2 ℱ : ℝ) = ((n - 1).choose 1 : ℝ) := by linarith
      have hnat : layerCount n 2 ℱ = (n - 1).choose 1 := Nat.cast_injective hcast
      rwa [Nat.choose_one_right] at hnat
    exact exists_eq_oneFlipStar_of_layerCount_two_eq hn hM hkf hf2
  · rintro ⟨a, rfl⟩
    rw [maxNontrivialMu_eq (by omega) hp0 hp1.le, mu_p_oneFlipStar (by omega : 2 ≤ n)]

/-- On `Fin 4`, no one-flip star equals any triangle system. -/
theorem oneFlipStar_four_ne_triangleSystem (a : Fin 4) {B : Finset (Fin 4)} (hB : #B = 3) :
    oneFlipStar 4 a ≠ triangleSystem B := by
  intro hEq
  have hsub : ∀ S ∈ B.powersetCard 2, a ∈ S := by
    intro S hS
    have hSt : S ∈ triangleSystem B := by rw [triangleSystem_eq_union hB]; simp [hS]
    rw [← hEq, mem_oneFlipStar_iff] at hSt
    rcases hSt with hcompl | ⟨ha, _⟩
    · have hc := congrArg Finset.card hcompl
      rw [(Finset.mem_powersetCard.mp hS).2, Finset.card_compl, Finset.card_singleton,
        Fintype.card_fin] at hc
      omega
    · exact ha
  by_cases haB : a ∈ B
  · have hmem : B.erase a ∈ B.powersetCard 2 :=
      Finset.mem_powersetCard.mpr
        ⟨Finset.erase_subset a B, by rw [Finset.card_erase_of_mem haB, hB]⟩
    exact Finset.notMem_erase a B (hsub (B.erase a) hmem)
  · obtain ⟨P, hP_sub, hP_card⟩ := Finset.exists_subset_card_eq (s := B) (n := 2) (by omega)
    exact haB (hP_sub (hsub P (Finset.mem_powersetCard.mpr ⟨hP_sub, hP_card⟩)))

/-- On `Fin 4`, `triangleSystem` is injective on $3$-element subsets. -/
theorem triangleSystem_injOn :
    Set.InjOn triangleSystem {B : Finset (Fin 4) | #B = 3} := by
  intro B₁ hB₁ B₂ hB₂ hEq
  change #B₁ = 3 at hB₁
  change #B₂ = 3 at hB₂
  ext x
  suffices hsub : ∀ {C D : Finset (Fin 4)}, #C = 3 → #D = 3 →
      triangleSystem C = triangleSystem D → C ⊆ D by
    exact ⟨fun hx ↦ hsub hB₁ hB₂ hEq hx, fun hx ↦ hsub hB₂ hB₁ hEq.symm hx⟩
  intro C D hC hD hCD y hyC
  have hCer : #(C.erase y) = 2 := by rw [Finset.card_erase_of_mem hyC, hC]
  obtain ⟨z, hz_mem⟩ := Finset.card_pos.mp (by omega : 0 < #(C.erase y))
  have hzy : z ≠ y := (Finset.mem_erase.mp hz_mem).1
  have hzC : z ∈ C := (Finset.mem_erase.mp hz_mem).2
  have hpair_sub : ({y, z} : Finset (Fin 4)) ⊆ C := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> assumption
  have hpair_mem : ({y, z} : Finset (Fin 4)) ∈ triangleSystem C := by
    rw [triangleSystem_eq_union hC]
    simp [Finset.mem_powersetCard, hpair_sub, Finset.card_pair hzy.symm]
  rw [hCD, mem_triangleSystem_iff] at hpair_mem
  have hle : #(({y, z} : Finset (Fin 4)) ∩ D) ≤ #({y, z} : Finset (Fin 4)) :=
    Finset.card_le_card Finset.inter_subset_left
  rw [Finset.card_pair hzy.symm] at hle
  have hinter_eq : ({y, z} : Finset (Fin 4)) ∩ D = {y, z} :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_left
      (by rw [Finset.card_pair hzy.symm]; omega)
  have hy_in : y ∈ ({y, z} : Finset (Fin 4)) ∩ D := by
    rw [hinter_eq]
    exact Finset.mem_insert_self y {z}
  exact (Finset.mem_inter.mp hy_in).2

/-- Classification of all kernel-free MLS on `Fin 4`: precisely the four one-flip stars and the
four triangle systems. -/
theorem isMLS_four_isKernelFree_iff {M : Finset (Finset (Fin 4))} :
    (IsMLS 4 M ∧ IsKernelFree 4 M) ↔
      (∃ a : Fin 4, M = oneFlipStar 4 a) ∨
        (∃ B : Finset (Fin 4), #B = 3 ∧ M = triangleSystem B) := by
  constructor
  · rintro ⟨hM, hkf⟩
    let 𝒢 : Finset (Finset (Fin 4)) := M.filter fun S ↦ #S = 2
    have hsz : ∀ S ∈ 𝒢, #S = 2 := fun S hS ↦ (Finset.mem_filter.mp hS).2
    have hint : (𝒢 : Set (Finset (Fin 4))).Intersecting :=
      hM.intersecting.mono (Finset.filter_subset _ _)
    have hcomp := layerCount_add_compl_of_isMLS_of_le (n := 4) (k := 2)
      (by decide) (by decide) hM
    rw [show (4 - 2 : ℕ) = 2 by rfl, layerCount_def, show Nat.choose 4 2 = 6 by decide] at hcomp
    have h𝒢_card : #𝒢 = 3 := by change #𝒢 + #𝒢 = 6 at hcomp; omega
    rcases sized_two_intersecting_dichotomy (by decide) hsz hint with
      ⟨a, ha⟩ | ⟨B, hB, hsub⟩
    · left
      refine ⟨a, ?_⟩
      have h𝒢_eq : 𝒢 = (Finset.univ.erase a).image ({a, ·}) :=
        Finset.eq_of_subset_of_card_le (subset_starTwo_of_forall_mem hsz ha)
          (by rw [card_starTwo, h𝒢_card])
      refine (hM.2 (oneFlipStar 4 a) (oneFlipStar_mem_intFam (by decide) a) ?_).symm
      intro S hS
      rw [mem_oneFlipStar_iff]
      by_cases haS : a ∈ S
      · refine Or.inr ⟨haS, fun hEq ↦ hM.singleton_notMem_of_isKernelFree hkf a (hEq ▸ hS)⟩
      · left
        ext b
        simp only [Finset.mem_compl, Finset.mem_singleton]
        refine ⟨fun hb hba ↦ haS (hba ▸ hb), fun hba ↦ ?_⟩
        have hpair : ({a, b} : Finset (Fin 4)) ∈ 𝒢 := by
          rw [h𝒢_eq]
          exact Finset.mem_image.mpr ⟨b, Finset.mem_erase.mpr ⟨hba, Finset.mem_univ b⟩, rfl⟩
        obtain ⟨x, hxS, hxab⟩ := Finset.not_disjoint_iff.mp
          (hM.intersecting hS (Finset.mem_filter.mp hpair).1)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxab
        rcases hxab with rfl | rfl
        · exact False.elim (haS hxS)
        · exact hxS
    · right
      refine ⟨B, hB, ?_⟩
      have h𝒢_eq : 𝒢 = B.powersetCard 2 :=
        eq_powersetCard_two_of_subset_card_three hB hsub h𝒢_card
      refine (hM.2 (triangleSystem B) (triangleSystem_mem_intFam hB) ?_).symm
      intro S hS
      rw [mem_triangleSystem_iff]
      by_contra hlt
      have hle1 : #(S ∩ B) ≤ 1 := by omega
      have hdiff_card := Finset.card_sdiff_add_card_inter B S
      rw [Finset.inter_comm, hB] at hdiff_card
      have hge2 : 2 ≤ #(B \ S) := by omega
      obtain ⟨P, hP_sub, hP_card⟩ := Finset.exists_subset_card_eq hge2
      have hPB : P ∈ B.powersetCard 2 :=
        Finset.mem_powersetCard.mpr ⟨hP_sub.trans Finset.sdiff_subset, hP_card⟩
      rw [← h𝒢_eq] at hPB
      have hPM : P ∈ M := (Finset.mem_filter.mp hPB).1
      have hdisj : Disjoint S P := Finset.disjoint_left.mpr fun x hxS hxP ↦
        (Finset.mem_sdiff.mp (hP_sub hxP)).2 hxS
      exact hM.intersecting hS hPM hdisj
  · rintro (⟨a, rfl⟩ | ⟨B, hB, rfl⟩)
    · exact ⟨isMLS_oneFlipStar (by decide) a, isKernelFree_oneFlipStar (by decide) a⟩
    · exact ⟨isMLS_triangleSystem hB, isKernelFree_triangleSystem hB⟩

/-- Equality characterization in Theorem `thm:main-mu`(ii) for $n = 4$ and $0 < p < 1 / 2$. -/
theorem mu_p_eq_maxNontrivialMu_iff_of_four {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    {ℱ : Finset (Finset (Fin 4))} (hℱ : ℱ ∈ intFam 4) (hkf : IsKernelFree 4 ℱ) :
    mu_p 4 p ℱ = maxNontrivialMu 4 p ↔
      (∃ a : Fin 4, ℱ = oneFlipStar 4 a) ∨
        (∃ B : Finset (Fin 4), #B = 3 ∧ ℱ = triangleSystem B) := by
  constructor
  · intro hEq
    have hM := isMLS_of_mu_p_eq_maxNontrivialMu hp0 (by linarith) hℱ hkf hEq
    exact isMLS_four_isKernelFree_iff.mp ⟨hM, hkf⟩
  · intro hmem
    have ⟨hM, hMkf⟩ := isMLS_four_isKernelFree_iff.mpr hmem
    have hdiff := mu_p_oneFlipStar_sub_mu_p_of_isMLS (n := 4) (by decide) p hM hMkf 0
    rw [show (4 + 1) / 2 = 2 by decide, Finset.Ico_self, Finset.sum_empty] at hdiff
    rw [maxNontrivialMu_eq (by decide) hp0 hp1.le, ← mu_p_oneFlipStar (n := 4) (by decide) p 0]
    linarith

/-- For $0 < p < 1 / 2$, there are exactly $8$ maximisers at $n = 4$: the $4$ one-flip stars and
the $4$ triangle systems. -/
theorem card_maximisers_four {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    #((kernelFreeIntFam 4).filter fun ℱ ↦ mu_p 4 p ℱ = maxNontrivialMu 4 p) = 8 := by
  let stars : Finset (Finset (Finset (Fin 4))) := Finset.univ.image (oneFlipStar 4)
  let tris : Finset (Finset (Finset (Fin 4))) :=
    (Finset.univ.powersetCard 3).image triangleSystem
  have hEq : ((kernelFreeIntFam 4).filter fun ℱ ↦ mu_p 4 p ℱ = maxNontrivialMu 4 p) =
      stars ∪ tris := by
    ext ℱ
    simp only [Finset.mem_filter, mem_kernelFreeIntFam_iff, Finset.mem_union, stars, tris,
      Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_powersetCard, Finset.subset_univ]
    constructor
    · rintro ⟨⟨hℱ, hkf⟩, hmax⟩
      simpa [eq_comm] using (mu_p_eq_maxNontrivialMu_iff_of_four hp0 hp1 hℱ hkf).mp hmax
    · rintro (⟨a, rfl⟩ | ⟨B, hB, rfl⟩)
      · have hkf := isKernelFree_oneFlipStar (n := 4) (by decide) a
        have hmem := oneFlipStar_mem_intFam (n := 4) (by decide) a
        exact ⟨⟨hmem, hkf⟩,
          (mu_p_eq_maxNontrivialMu_iff_of_four hp0 hp1 hmem hkf).mpr (Or.inl ⟨a, rfl⟩)⟩
      · have hkf := isKernelFree_triangleSystem hB
        have hmem := triangleSystem_mem_intFam hB
        exact ⟨⟨hmem, hkf⟩,
          (mu_p_eq_maxNontrivialMu_iff_of_four hp0 hp1 hmem hkf).mpr (Or.inr ⟨B, hB, rfl⟩)⟩
  have hdisj : Disjoint stars tris := by
    rw [Finset.disjoint_left]
    intro ℱ h1 h2
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨B, hB, hEqB⟩ := Finset.mem_image.mp h2
    exact oneFlipStar_four_ne_triangleSystem a (Finset.mem_powersetCard.mp hB).2 hEqB.symm
  have hcard_stars : #stars = 4 := by
    rw [Finset.card_image_of_injective _ (oneFlipStar_injective (by decide)), Finset.card_univ,
      Fintype.card_fin]
  have hcard_tris : #tris = 4 := by
    rw [Finset.card_image_of_injOn]
    · rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]; decide
    · intro B₁ hB₁ B₂ hB₂ hEqB
      exact triangleSystem_injOn (Finset.mem_powersetCard.mp hB₁).2
        (Finset.mem_powersetCard.mp hB₂).2 hEqB
  rw [hEq, Finset.card_union_of_disjoint hdisj, hcard_stars, hcard_tris]

/-- On `Fin 3`, every one-flip star coincides with `akBall 3 Finset.univ 2`. -/
theorem oneFlipStar_three_eq_akBall (a : Fin 3) :
    oneFlipStar 3 a = akBall 3 Finset.univ 2 := by
  ext S
  rw [mem_oneFlipStar_iff, mem_akBall_iff, Finset.inter_univ]
  fin_cases a <;> revert S <;> decide

/-- On `Fin 3`, the unique kernel-free MLS is `akBall 3 Finset.univ 2`. -/
theorem isMLS_three_isKernelFree_iff {M : Finset (Finset (Fin 3))} :
    (IsMLS 3 M ∧ IsKernelFree 3 M) ↔ M = akBall 3 Finset.univ 2 := by
  constructor
  · rintro ⟨hM, hkf⟩
    have hBall : M ⊆ akBall 3 Finset.univ 2 := by
      intro S hS
      rw [mem_akBall_iff, Finset.inter_univ]
      by_contra hlt
      have hle : #S ≤ 1 := by omega
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
      · exact hM.empty_notMem ((Finset.card_eq_zero.mp h0) ▸ hS)
      · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
        exact hM.singleton_notMem_of_isKernelFree hkf i hS
    rw [← oneFlipStar_three_eq_akBall 0] at hBall ⊢
    exact (hM.2 (oneFlipStar 3 0) (oneFlipStar_mem_intFam (by decide) 0) hBall).symm
  · rintro rfl
    rw [← oneFlipStar_three_eq_akBall 0]
    exact ⟨isMLS_oneFlipStar (by decide) 0, isKernelFree_oneFlipStar (by decide) 0⟩

/-- Equality characterization in Theorem `thm:main-mu`(iii) for $n = 3$ and $0 < p < 1 / 2$. -/
theorem mu_p_eq_maxNontrivialMu_iff_of_three {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    {ℱ : Finset (Finset (Fin 3))} (hℱ : ℱ ∈ intFam 3) (hkf : IsKernelFree 3 ℱ) :
    mu_p 3 p ℱ = maxNontrivialMu 3 p ↔ ℱ = akBall 3 Finset.univ 2 := by
  constructor
  · intro hEq
    have hM := isMLS_of_mu_p_eq_maxNontrivialMu hp0 (by linarith) hℱ hkf hEq
    exact isMLS_three_isKernelFree_iff.mp ⟨hM, hkf⟩
  · rintro rfl
    rw [← oneFlipStar_three_eq_akBall 0, maxNontrivialMu_eq (by decide) hp0 hp1.le,
      mu_p_oneFlipStar (by decide)]

/-- At criticality $p = 1 / 2$, `maxNontrivialMu n (1 / 2) = 1 / 2` for $3 \le n$. -/
theorem maxNontrivialMu_half {n : ℕ} (hn : 3 ≤ n) :
    maxNontrivialMu n (1 / 2 : ℝ) = 1 / 2 := by
  rw [maxNontrivialMu_eq hn (by norm_num) le_rfl]
  norm_num

/-- At criticality $p = 1 / 2$, a kernel-free intersecting family attains $1 / 2$ iff it is an
MLS. -/
theorem mu_p_half_eq_iff_isMLS {n : ℕ} (hn : 3 ≤ n) {ℱ : Finset (Finset (Fin n))}
    (hℱ : ℱ ∈ intFam n) (hkf : IsKernelFree n ℱ) :
    mu_p n (1 / 2 : ℝ) ℱ = 1 / 2 ↔ IsMLS n ℱ := by
  constructor
  · intro hEq
    exact isMLS_of_mu_p_eq_maxNontrivialMu (by norm_num) (by norm_num) hℱ hkf
      (hEq.trans (maxNontrivialMu_half hn).symm)
  · intro hM
    let a : Fin n := ⟨0, by omega⟩
    have hdiff := mu_p_star_sub_mu_p_of_isMLS (by omega : 2 ≤ n) (1 / 2 : ℝ) hM hkf a
    have hstar : mu_p n (1 / 2 : ℝ) (Star n a) = 1 / 2 := mu_p_star n (1 / 2 : ℝ) a
    have hgain : ∀ k ∈ Finset.Ico 2 ((n + 1) / 2),
        (((n - 1).choose (k - 1) : ℝ) - (layerCount n k ℱ : ℝ)) * gainFn n k (1 / 2 : ℝ) = 0 := by
      intro k _
      rw [gainFn_half, mul_zero]
    rw [Finset.sum_eq_zero hgain, add_zero, hstar] at hdiff
    linarith

end MainExtremalTheorem

/-! ### 4. Corollary `cor:qary` and the $\Phi_Q$ Embedding -/

section QaryAndEmbedding

/-- Exact value of $\Lambda_Q(\mathcal{F}_a^*)$ for $2 \le n$ and $1 \le Q$. -/
theorem Lambda_Q_oneFlipStar {n Q : ℕ} (hn : 2 ≤ n) (hQ : 1 ≤ Q) (a : Fin n) :
    Lambda_Q n Q (oneFlipStar n a) = Q ^ (n - 1) - (Q - 1) ^ (n - 1) + (Q - 1) := by
  obtain ⟨B, rfl⟩ := Nat.exists_eq_add_of_le' hQ
  rw [← Lambda_B_eq_Lambda_Q, Lambda_B_oneFlipStar hn a, M_star_B_def]
  simp [add_comm]

/-- $Q$-ary weight exponent bound: for $3 \le n$, $2 \le Q$, and any
kernel-free intersecting family $\mathcal{F}$,
$\Lambda_Q(\mathcal{F}) \le Q^{n - 1} - (Q - 1)^{n - 1} + (Q - 1)$. -/
theorem Lambda_Q_le_of_isKernelFree {n Q : ℕ} (hn : 3 ≤ n) (hQ : 2 ≤ Q)
    {ℱ : Finset (Finset (Fin n))} (hℱ : ℱ ∈ intFam n) (hkf : IsKernelFree n ℱ) :
    Lambda_Q n Q ℱ ≤ Q ^ (n - 1) - (Q - 1) ^ (n - 1) + (Q - 1) := by
  have hQ1 : 1 ≤ Q := by omega
  have hp0 : (0 : ℝ) < 1 / (Q : ℝ) := by positivity
  have hp1 : 1 / (Q : ℝ) ≤ 1 / 2 := by
    have hQ2 : (2 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
    exact one_div_le_one_div_of_le (by norm_num) hQ2
  let a : Fin n := ⟨0, by omega⟩
  have hmu := mu_p_le_extremal_of_isKernelFree hn hp0 hp1 hℱ hkf
  rw [← mu_p_oneFlipStar (by omega : 2 ≤ n) (1 / (Q : ℝ)) a] at hmu
  have hQpow : (0 : ℝ) < (Q : ℝ) ^ n := by positivity
  have hreal : (Lambda_Q n Q ℱ : ℝ) ≤ (Lambda_Q n Q (oneFlipStar n a) : ℝ) := by
    rw [Lambda_Q_eq_cast_mul_mu_p hQ1 ℱ, Lambda_Q_eq_cast_mul_mu_p hQ1 (oneFlipStar n a)]
    exact mul_le_mul_of_nonneg_left hmu hQpow.le
  have hnat : Lambda_Q n Q ℱ ≤ Lambda_Q n Q (oneFlipStar n a) := Nat.cast_le.mp hreal
  rwa [Lambda_Q_oneFlipStar (by omega : 2 ≤ n) hQ1 a] at hnat

private lemma Lambda_Q_eq_iff_mu_p_eq_max {n Q : ℕ} (hn : 3 ≤ n) (hQ : 3 ≤ Q)
    {ℱ : Finset (Finset (Fin n))} :
    Lambda_Q n Q ℱ = Q ^ (n - 1) - (Q - 1) ^ (n - 1) + (Q - 1) ↔
      mu_p n (1 / (Q : ℝ)) ℱ = maxNontrivialMu n (1 / (Q : ℝ)) := by
  have hQ1 : 1 ≤ Q := by omega
  have hp0 : (0 : ℝ) < 1 / (Q : ℝ) := by positivity
  have hp1 : 1 / (Q : ℝ) < 1 / 2 := by
    have hQ3 : (2 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 2 < Q)
    exact one_div_lt_one_div_of_lt (by norm_num) hQ3
  let a : Fin n := ⟨0, by omega⟩
  have hQpow : (Q : ℝ) ^ n ≠ 0 := by positivity
  rw [← Lambda_Q_oneFlipStar (by omega : 2 ≤ n) hQ1 a, ← @Nat.cast_inj ℝ,
    Lambda_Q_eq_cast_mul_mu_p hQ1 ℱ, Lambda_Q_eq_cast_mul_mu_p hQ1 (oneFlipStar n a),
    mul_right_inj' hQpow, maxNontrivialMu_eq hn hp0 hp1.le,
    mu_p_oneFlipStar (by omega : 2 ≤ n)]

/-- Equality classification in Corollary `cor:qary` for $5 \le n$ and $3 \le Q$. -/
theorem Lambda_Q_eq_iff_of_five_le {n Q : ℕ} (hn : 5 ≤ n) (hQ : 3 ≤ Q)
    {ℱ : Finset (Finset (Fin n))} (hℱ : ℱ ∈ intFam n) (hkf : IsKernelFree n ℱ) :
    Lambda_Q n Q ℱ = Q ^ (n - 1) - (Q - 1) ^ (n - 1) + (Q - 1) ↔
      ∃ a : Fin n, ℱ = oneFlipStar n a := by
  have hp0 : (0 : ℝ) < 1 / (Q : ℝ) := by positivity
  have hp1 : 1 / (Q : ℝ) < 1 / 2 := by
    have hQ3 : (2 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 2 < Q)
    exact one_div_lt_one_div_of_lt (by norm_num) hQ3
  rw [Lambda_Q_eq_iff_mu_p_eq_max (by omega) hQ,
    mu_p_eq_maxNontrivialMu_iff_of_five_le hn hp0 hp1 hℱ hkf]

/-- Equality classification in Corollary `cor:qary` for $n = 4$ and $3 \le Q$. -/
theorem Lambda_Q_eq_iff_of_four {Q : ℕ} (hQ : 3 ≤ Q) {ℱ : Finset (Finset (Fin 4))}
    (hℱ : ℱ ∈ intFam 4) (hkf : IsKernelFree 4 ℱ) :
    Lambda_Q 4 Q ℱ = Q ^ 3 - (Q - 1) ^ 3 + (Q - 1) ↔
      (∃ a : Fin 4, ℱ = oneFlipStar 4 a) ∨
        (∃ B : Finset (Fin 4), #B = 3 ∧ ℱ = triangleSystem B) := by
  have hp0 : (0 : ℝ) < 1 / (Q : ℝ) := by positivity
  have hp1 : 1 / (Q : ℝ) < 1 / 2 := by
    have hQ3 : (2 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 2 < Q)
    exact one_div_lt_one_div_of_lt (by norm_num) hQ3
  rw [Lambda_Q_eq_iff_mu_p_eq_max (by decide) hQ,
    mu_p_eq_maxNontrivialMu_iff_of_four hp0 hp1 hℱ hkf]

/-- Equality classification in Corollary `cor:qary` for $n = 3$ and $3 \le Q$. -/
theorem Lambda_Q_eq_iff_of_three {Q : ℕ} (hQ : 3 ≤ Q) {ℱ : Finset (Finset (Fin 3))}
    (hℱ : ℱ ∈ intFam 3) (hkf : IsKernelFree 3 ℱ) :
    Lambda_Q 3 Q ℱ = Q ^ 2 - (Q - 1) ^ 2 + (Q - 1) ↔ ℱ = akBall 3 Finset.univ 2 := by
  have hp0 : (0 : ℝ) < 1 / (Q : ℝ) := by positivity
  have hp1 : 1 / (Q : ℝ) < 1 / 2 := by
    have hQ3 : (2 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 2 < Q)
    exact one_div_lt_one_div_of_lt (by norm_num) hQ3
  rw [Lambda_Q_eq_iff_mu_p_eq_max (by decide) hQ,
    mu_p_eq_maxNontrivialMu_iff_of_three hp0 hp1 hℱ hkf]

/-- At $Q = 2$, $\Lambda_2(\mathcal{F}) = 2^{n - 1}$ iff $\mathcal{F}$ is a kernel-free MLS. -/
theorem Lambda_Q_two_eq_iff_isMLS {n : ℕ} (hn : 3 ≤ n) {ℱ : Finset (Finset (Fin n))}
    (hℱ : ℱ ∈ intFam n) (hkf : IsKernelFree n ℱ) :
    Lambda_Q n 2 ℱ = 2 ^ (n - 1) ↔ IsMLS n ℱ := by
  rw [← @Nat.cast_inj ℝ, Lambda_Q_eq_cast_mul_mu_p (by decide)]
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  have h2pow : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - 1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have h2ne : (2 : ℝ) ^ (n - 1) ≠ 0 := by positivity
  rw [show (1 : ℝ) / (2 : ℝ) = 1 / 2 by rfl, h2pow, mul_assoc]
  conv_rhs => rw [← mu_p_half_eq_iff_isMLS hn hℱ hkf]
  constructor
  · intro h
    have hm : 2 * mu_p n (1 / 2) ℱ = 1 := by
      have h' : (2 : ℝ) ^ (n - 1) * (2 * mu_p n (1 / 2) ℱ) = (2 : ℝ) ^ (n - 1) * 1 := by
        simpa using h
      exact mul_left_cancel₀ h2ne h'
    linarith
  · intro h
    rw [h]
    ring

/-- Specialisation at $Q = 3$: $\Lambda(\mathcal{F}) \le M_n^*$ for every kernel-free intersecting
family ($3 \le n$). -/
theorem Lambda_le_M_star_of_isKernelFree {n : ℕ} (hn : 3 ≤ n) {ℱ : Finset (Finset (Fin n))}
    (hℱ : ℱ ∈ intFam n) (hkf : IsKernelFree n ℱ) : Lambda n ℱ ≤ M_star n := by
  rw [Lambda_def, Lambda_B_eq_Lambda_Q, M_star_eq]
  exact Lambda_Q_le_of_isKernelFree hn (by decide) hℱ hkf

/-- Equality classification for $\Lambda(\mathcal{F}) = M_n^*$ when $5 \le n$. -/
theorem Lambda_eq_M_star_iff_of_five_le {n : ℕ} (hn : 5 ≤ n) {ℱ : Finset (Finset (Fin n))}
    (hℱ : ℱ ∈ intFam n) (hkf : IsKernelFree n ℱ) :
    Lambda n ℱ = M_star n ↔ ∃ a : Fin n, ℱ = oneFlipStar n a := by
  rw [Lambda_def, Lambda_B_eq_Lambda_Q, M_star_eq]
  exact Lambda_Q_eq_iff_of_five_le hn (by decide) hℱ hkf

/-- Equality classification for $\Lambda(\mathcal{F}) = M_4^*$ when $n = 4$. -/
theorem Lambda_eq_M_star_iff_of_four {ℱ : Finset (Finset (Fin 4))} (hℱ : ℱ ∈ intFam 4)
    (hkf : IsKernelFree 4 ℱ) :
    Lambda 4 ℱ = M_star 4 ↔
      (∃ a : Fin 4, ℱ = oneFlipStar 4 a) ∨
        (∃ B : Finset (Fin 4), #B = 3 ∧ ℱ = triangleSystem B) := by
  rw [Lambda_def, Lambda_B_eq_Lambda_Q, M_star_eq]
  exact Lambda_Q_eq_iff_of_four (by decide) hℱ hkf

/-- Equality classification for $\Lambda(\mathcal{F}) = M_3^*$ when $n = 3$. -/
theorem Lambda_eq_M_star_iff_of_three {ℱ : Finset (Finset (Fin 3))} (hℱ : ℱ ∈ intFam 3)
    (hkf : IsKernelFree 3 ℱ) :
    Lambda 3 ℱ = M_star 3 ↔ ℱ = akBall 3 Finset.univ 2 := by
  rw [Lambda_def, Lambda_B_eq_Lambda_Q, M_star_eq]
  exact Lambda_Q_eq_iff_of_three (by decide) hℱ hkf

/-- Borg's product embedding
$\Phi_Q(\mathcal{F}) = \{x \in [Q]^n : \{i : x_i = 0\} \in \mathcal{F}\}$. -/
def phiQ (n Q : ℕ) (ℱ : Finset (Finset (Fin n))) : Finset (Fin n → Fin Q) :=
  Finset.univ.filter fun x ↦ (Finset.univ.filter fun i ↦ (x i).val = 0) ∈ ℱ

/-- Definitional unfolding of `phiQ`. -/
lemma phiQ_def (n Q : ℕ) (ℱ : Finset (Finset (Fin n))) :
    phiQ n Q ℱ = Finset.univ.filter fun x ↦ (Finset.univ.filter fun i ↦ (x i).val = 0) ∈ ℱ :=
  rfl

/-- Membership characterization for `phiQ`. -/
@[simp, grind =]
lemma mem_phiQ_iff {n Q : ℕ} {ℱ : Finset (Finset (Fin n))} {x : Fin n → Fin Q} :
    x ∈ phiQ n Q ℱ ↔ (Finset.univ.filter fun i ↦ (x i).val = 0) ∈ ℱ := by
  simp [phiQ_def]

/-- Membership characterization for `phiQ` using `0 : Fin Q` when `[NeZero Q]`. -/
lemma mem_phiQ_iff_zero {n Q : ℕ} [NeZero Q] {ℱ : Finset (Finset (Fin n))} {x : Fin n → Fin Q} :
    x ∈ phiQ n Q ℱ ↔ (Finset.univ.filter fun i ↦ x i = 0) ∈ ℱ := by
  rw [mem_phiQ_iff]
  simp only [Fin.val_eq_zero_iff]

/-- Empty family maps to `∅` under `phiQ`. -/
@[simp]
lemma phiQ_empty (n Q : ℕ) : phiQ n Q ∅ = ∅ := by ext x; simp

/-- Monotonicity of `phiQ`. -/
lemma phiQ_mono (n Q : ℕ) {ℱ 𝒢 : Finset (Finset (Fin n))} (h : ℱ ⊆ 𝒢) :
    phiQ n Q ℱ ⊆ phiQ n Q 𝒢 := fun _ hx ↦
  mem_phiQ_iff.mpr (h (mem_phiQ_iff.mp hx))

/-- Cardinality of the embedded family: $|\Phi_Q(\mathcal{F})| = \Lambda_Q(\mathcal{F})$ for
$1 \le Q$. -/
theorem card_phiQ {n Q : ℕ} (hQ : 1 ≤ Q) (ℱ : Finset (Finset (Fin n))) :
    #(phiQ n Q ℱ) = Lambda_Q n Q ℱ := by
  let z : (Fin n → Fin Q) → Finset (Fin n) := fun x ↦ Finset.univ.filter fun i ↦ (x i).val = 0
  have hmaps : ∀ x ∈ phiQ n Q ℱ, z x ∈ ℱ := fun x hx ↦ mem_phiQ_iff.mp hx
  rw [Finset.card_eq_sum_card_fiberwise hmaps, Lambda_Q_def]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hfilt : (phiQ n Q ℱ).filter (fun x ↦ z x = S) = Finset.univ.filter (fun x ↦ z x = S) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_phiQ_iff]
    exact ⟨fun ⟨_, hz⟩ ↦ hz, fun hz ↦ ⟨by change z x ∈ ℱ; rw [hz]; exact hS, hz⟩⟩
  rw [hfilt, ← Fintype.card_coe]
  let equivFiber : {x : Fin n → Fin Q // x ∈ Finset.univ.filter (fun x ↦ z x = S)} ≃
      ({i : Fin n // i ∉ S} → {q : Fin Q // q.val ≠ 0}) :=
    { toFun := fun ⟨x, hx⟩ i ↦ ⟨x i.1, fun h0 ↦ by
        have hzx : z x = S := (Finset.mem_filter.mp hx).2
        have hi_mem : i.1 ∈ z x := Finset.mem_filter.mpr ⟨Finset.mem_univ i.1, h0⟩
        exact i.2 (hzx ▸ hi_mem)⟩
      invFun := fun f ↦
        ⟨fun i ↦ if hi : i ∈ S then ⟨0, hQ⟩ else (f ⟨i, hi⟩).1, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by
            ext i
            simp only [z, Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases hi : i ∈ S
            · simp [hi]
            · simp [hi, (f ⟨i, hi⟩).2]⟩⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        ext i
        dsimp only
        have hzx : z x = S := (Finset.mem_filter.mp hx).2
        by_cases hi : i ∈ S
        · have hiz : i ∈ z x := hzx ▸ hi
          simp [hi, (Finset.mem_filter.mp hiz).2]
        · simp [hi]
      right_inv := fun f ↦ by
        ext ⟨i, hi⟩
        simp [hi] }
  have heqNZ : {q : Fin Q // q.val ≠ 0} ≃ Fin (Q - 1) :=
    { toFun := fun ⟨q, hq⟩ ↦ ⟨q.val - 1, by omega⟩
      invFun := fun r ↦ ⟨⟨r.val + 1, by omega⟩, by simp⟩
      left_inv := fun ⟨q, hq⟩ ↦ Subtype.ext (Fin.ext (by dsimp; omega))
      right_inv := fun r ↦ Fin.ext (Nat.add_sub_cancel r.val 1) }
  have heqDom : {i : Fin n // i ∉ S} ≃ {i : Fin n // i ∈ Sᶜ} :=
    ⟨fun ⟨i, hi⟩ ↦ ⟨i, Finset.mem_compl.mpr hi⟩, fun ⟨i, hi⟩ ↦ ⟨i, Finset.mem_compl.mp hi⟩,
      fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  rw [Fintype.card_congr equivFiber, Fintype.card_fun, Fintype.card_congr heqNZ,
    Fintype.card_congr heqDom, Fintype.card_fin, Fintype.card_coe, Finset.card_compl,
    Fintype.card_fin]

/-- For an intersecting family $\mathcal{F}$, $\Phi_Q(\mathcal{F})$ is coordinate-intersecting:
any two vectors agree in at least one coordinate. -/
theorem phiQ_coordIntersecting {n Q : ℕ} {ℱ : Finset (Finset (Fin n))} (hℱ : ℱ ∈ intFam n) :
    ∀ x ∈ phiQ n Q ℱ, ∀ y ∈ phiQ n Q ℱ, ∃ i : Fin n, x i = y i := by
  intro x hx y hy
  rw [mem_phiQ_iff] at hx hy
  have hnd := (mem_intFam_iff.mp hℱ).2 hx hy
  obtain ⟨i, hi1, hi2⟩ := Finset.not_disjoint_iff.mp hnd
  have hx0 : (x i).val = 0 := (Finset.mem_filter.mp hi1).2
  have hy0 : (y i).val = 0 := (Finset.mem_filter.mp hi2).2
  exact ⟨i, Fin.ext (hx0.trans hy0.symm)⟩

/-- For $3 \le Q$ and a kernel-free intersecting family $\mathcal{F}$, $\Phi_Q(\mathcal{F})$ is
coordinate-nontrivial: no coordinate is fixed to a constant across the family. -/
theorem phiQ_coordNontrivial {n Q : ℕ} (hQ : 3 ≤ Q) {ℱ : Finset (Finset (Fin n))}
    (hkf : IsKernelFree n ℱ) :
    ∀ (i : Fin n) (q : Fin Q), ∃ x ∈ phiQ n Q ℱ, x i ≠ q := by
  intro i q
  obtain ⟨S, hS, hiS⟩ := isKernelFree_iff_forall.mp hkf i
  let c : Fin Q := if q.val = 1 then ⟨2, by omega⟩ else ⟨1, by omega⟩
  have hc0 : c.val ≠ 0 := by
    by_cases hq : q.val = 1 <;> simp [c, hq]
  have hcq : c ≠ q := by
    intro hEq
    have hval := congrArg Fin.val hEq
    by_cases hq : q.val = 1
    · simp only [c, hq, ↓reduceIte] at hval; omega
    · simp only [c, hq, ↓reduceIte] at hval; exact hq hval.symm
  let x : Fin n → Fin Q := fun j ↦
    if j ∈ S then ⟨0, by omega⟩ else if j = i then c else ⟨1, by omega⟩
  refine ⟨x, mem_phiQ_iff.mpr ?_, ?_⟩
  · convert hS
    ext j
    simp only [x, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with hjS hji
    · simp [hjS]
    · simp [hjS, hc0]
    · simp [hjS]
  · simp [x, hiS, hcq]

end QaryAndEmbedding

/-! ### 5. Ahlswede--Khachatrian Odd Balls -/

section AKOddBall

/-- The odd-window Ahlswede--Khachatrian ball
$\mathcal{S}_i = \{A \subseteq [n] : |A \cap [1 + 2i]| \ge 1 + i\}$. -/
def akOddBall (n i : ℕ) : Finset (Finset (Fin n)) :=
  akBall n (Finset.univ.filter fun j : Fin n ↦ j.val < 1 + 2 * i) (1 + i)

/-- Definitional unfolding of `akOddBall`. -/
lemma akOddBall_def (n i : ℕ) :
    akOddBall n i = akBall n (Finset.univ.filter fun j : Fin n ↦ j.val < 1 + 2 * i) (1 + i) :=
  rfl

/-- Membership characterization for `akOddBall`. -/
@[simp, grind =]
lemma mem_akOddBall_iff {n i : ℕ} {S : Finset (Fin n)} :
    S ∈ akOddBall n i ↔
      1 + i ≤ #(S ∩ Finset.univ.filter fun j : Fin n ↦ j.val < 1 + 2 * i) := by
  simp [akOddBall_def]

private lemma card_initWindow {n m : ℕ} (hm : m ≤ n) :
    #(Finset.univ.filter fun j : Fin n ↦ j.val < m) = m := by
  have hbij : #(Finset.univ.filter fun j : Fin n ↦ j.val < m) =
      #(Finset.univ : Finset (Fin m)) := by
    refine Finset.card_bij (fun j hj ↦ (⟨j.val, (Finset.mem_filter.mp hj).2⟩ : Fin m))
      ?_ ?_ ?_
    · intro j _; exact Finset.mem_univ _
    · intro j₁ _ j₂ _ hEq; exact Fin.ext (Fin.mk.inj hEq)
    · intro k _
      exact ⟨⟨k.val, k.isLt.trans_le hm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, rfl⟩
  rw [hbij, Finset.card_univ, Fintype.card_fin]

/-- For $1 \le i$ and $1 + 2i \le n$, `akOddBall n i` is an MLS. -/
theorem isMLS_akOddBall {n i : ℕ} (hi : 1 ≤ i) (hin : 1 + 2 * i ≤ n) :
    IsMLS n (akOddBall n i) := by
  let W : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ j.val < 1 + 2 * i
  have hW : #W = 1 + 2 * i := card_initWindow hin
  have hn : 1 ≤ n := by omega
  rw [isMLS_iff_compl_all hn, mem_intFam_iff]
  refine ⟨⟨?_, fun S hS T hT hdisj ↦ ?_⟩, fun S ↦ ?_⟩
  · rw [mem_akOddBall_iff]
    simp only [Finset.empty_inter, Finset.card_empty]
    omega
  · rw [Finset.mem_coe, mem_akOddBall_iff] at hS hT
    have hd : Disjoint (S ∩ W) (T ∩ W) :=
      hdisj.mono Finset.inter_subset_left Finset.inter_subset_left
    have hsub : (S ∩ W) ∪ (T ∩ W) ⊆ W :=
      Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hd, hW] at hle
    change 1 + i ≤ #(S ∩ W) at hS
    change 1 + i ≤ #(T ∩ W) at hT
    omega
  · rw [mem_akOddBall_iff, mem_akOddBall_iff]
    have hsplit : #(S ∩ W) + #(Sᶜ ∩ W) = #W := by
      have hd : Disjoint (S ∩ W) (Sᶜ ∩ W) :=
        disjoint_compl_right.mono Finset.inter_subset_left Finset.inter_subset_left
      have hu : (S ∩ W) ∪ (Sᶜ ∩ W) = W := by
        ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]; tauto
      rw [← Finset.card_union_of_disjoint hd, hu]
    change 1 + i ≤ #(S ∩ W) ↔ ¬ (1 + i ≤ #(Sᶜ ∩ W))
    rw [hW] at hsplit
    omega

/-- For $1 \le i$ and $1 + 2i \le n$, `akOddBall n i` is kernel-free. -/
theorem isKernelFree_akOddBall {n i : ℕ} (hi : 1 ≤ i) (hin : 1 + 2 * i ≤ n) :
    IsKernelFree n (akOddBall n i) := by
  let W : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ j.val < 1 + 2 * i
  have hW : #W = 1 + 2 * i := card_initWindow hin
  rw [isKernelFree_iff_forall]
  intro x
  by_cases hx : x ∈ W
  · refine ⟨W.erase x, mem_akOddBall_iff.mpr ?_, Finset.notMem_erase x W⟩
    change 1 + i ≤ #((W.erase x) ∩ W)
    rw [Finset.inter_eq_left.mpr (Finset.erase_subset x W), Finset.card_erase_of_mem hx, hW]
    omega
  · refine ⟨W, mem_akOddBall_iff.mpr ?_, hx⟩
    change 1 + i ≤ #(W ∩ W)
    rw [Finset.inter_self, hW]
    omega

/-- At $n = 4$ and $i = 1$, $\mu_p(\mathcal{S}_1) = p - p(1 - p)^3 + (1 - p) p^3$ for all
$p \in \mathbb{R}$. -/
theorem mu_p_akOddBall_four (p : ℝ) :
    mu_p 4 p (akOddBall 4 1) = p - p * (1 - p) ^ 3 + (1 - p) * p ^ 3 := by
  have hM := isMLS_akOddBall (n := 4) (i := 1) le_rfl (by decide)
  have hkf := isKernelFree_akOddBall (n := 4) (i := 1) le_rfl (by decide)
  have hdiff := mu_p_oneFlipStar_sub_mu_p_of_isMLS (n := 4) (by decide) p hM hkf 0
  rw [show (4 + 1) / 2 = 2 by decide, Finset.Ico_self, Finset.sum_empty] at hdiff
  rw [← mu_p_oneFlipStar (n := 4) (by decide) p 0]
  linarith

/-- For $5 \le n$, $1 \le i$, $1 + 2i \le n$, and $0 < p < 1 / 2$, the odd ball `akOddBall n i`
has measure strictly smaller than any one-flip star `oneFlipStar n a`. -/
theorem mu_p_akOddBall_lt_oneFlipStar {n i : ℕ} (hn : 5 ≤ n) (hi : 1 ≤ i) (hin : 1 + 2 * i ≤ n)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) (a : Fin n) :
    mu_p n p (akOddBall n i) < mu_p n p (oneFlipStar n a) := by
  have hM := isMLS_akOddBall hi hin
  have hkf := isKernelFree_akOddBall hi hin
  have hdiff := mu_p_oneFlipStar_sub_mu_p_of_isMLS (by omega : 2 ≤ n) p hM hkf a
  have hf2_lt : layerCount n 2 (akOddBall n i) < n - 1 := by
    let W : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ j.val < 1 + 2 * i
    have hW : #W = 1 + 2 * i := card_initWindow hin
    by_cases hi1 : i = 1
    · subst hi1
      have hsub : (akOddBall n 1).filter (fun S ↦ #S = 2) ⊆ W.powersetCard 2 := by
        intro S hS
        obtain ⟨hSm, hSc⟩ := Finset.mem_filter.mp hS
        rw [mem_akOddBall_iff] at hSm
        change 1 + 1 ≤ #(S ∩ W) at hSm
        have hSW : S ∩ W = S := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
        exact Finset.mem_powersetCard.mpr ⟨hSW ▸ Finset.inter_subset_right, hSc⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_powersetCard, hW, ← layerCount_def] at hle
      norm_num at hle
      omega
    · have h0 : layerCount n 2 (akOddBall n i) = 0 := by
        rw [layerCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro S hS hSc
        rw [mem_akOddBall_iff] at hS
        have hle : #(S ∩ Finset.univ.filter fun j : Fin n ↦ j.val < 1 + 2 * i) ≤ #S :=
          Finset.card_le_card Finset.inter_subset_left
        omega
      omega
  have hterm_nonneg : ∀ k ∈ Finset.Ico 2 ((n + 1) / 2),
      0 ≤ (((n - 1).choose (k - 1) : ℝ) - (layerCount n k (akOddBall n i) : ℝ)) *
        gainFn n k p := by
    intro k hk
    have hk_bd := Finset.mem_Ico.mp hk
    have hk2n : 2 * k < n := by have := Nat.mul_div_le (n + 1) 2; omega
    have hekr : layerCount n k (akOddBall n i) ≤ (n - 1).choose (k - 1) :=
      layerCount_le_choose_pred_of_intersecting (by omega) hk2n.le hM.mem_intFam
    have hcoeff : 0 ≤ ((n - 1).choose (k - 1) : ℝ) - (layerCount n k (akOddBall n i) : ℝ) := by
      have : (layerCount n k (akOddBall n i) : ℝ) ≤ ((n - 1).choose (k - 1) : ℝ) := by
        exact_mod_cast hekr
      linarith
    exact mul_nonneg hcoeff (gainFn_nonneg hk2n hp0.le hp1.le)
  have h2 : 2 ∈ Finset.Ico 2 ((n + 1) / 2) := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
  have hpos2 : 0 < (((n - 1).choose (2 - 1) : ℝ) - (layerCount n 2 (akOddBall n i) : ℝ)) *
      gainFn n 2 p := by
    have hcoeff2 : 0 < ((n - 1).choose (2 - 1) : ℝ) - (layerCount n 2 (akOddBall n i) : ℝ) := by
      rw [show 2 - 1 = 1 by rfl, Nat.choose_one_right]
      have hcast : (layerCount n 2 (akOddBall n i) : ℝ) < ((n - 1 : ℕ) : ℝ) := by
        exact_mod_cast hf2_lt
      linarith
    exact mul_pos hcoeff2 (gainFn_pos (by omega) hp0 hp1)
  have hsum_pos : 0 < ∑ k ∈ Finset.Ico 2 ((n + 1) / 2),
      (((n - 1).choose (k - 1) : ℝ) - (layerCount n k (akOddBall n i) : ℝ)) * gainFn n k p :=
    Finset.sum_pos' hterm_nonneg ⟨2, h2, hpos2⟩
  linarith

end AKOddBall

end Papers.arxiv_2607_16040

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alper Ferudun, "Equilibria of
   Inverse-Square Repulsion on the Line Are Arithmetic Progressions", arXiv:2610.06944 (v1),
   https://arxiv.org/abs/2610.06944. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_06944.Cutoff
public import Papers.arxiv_2610_06944.Networks

import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Quantitative Energy Estimate and Classification of $s$-Equilibria ($1 < s \le 2$)

This module proves the quantitative Dirichlet energy bound for the Doob-transformed network of
consecutive gaps and deduces the main classification theorem
(`arithmetic_progression_of_isSEquilibrium`, together with its converse
`isSEquilibrium_arithmetic_progression`) under standard Lean axioms.

For any strictly increasing sequence $a : \mathbb{Z} \to \mathbb{R}$ whose consecutive gaps
satisfy the ratio bound $r_s^{-1} g_{n-1} \le g_n \le r_s g_{n-1}$ (and, when $s = 2$, the
quadratic point-density bound $\#\{n : |a_n| < 3 R\} \le 1 + 16 R^2 (F_0^- + F_0^+)$), the cutoff
test function $f_R(n) = \varphi_R(a_n)$ satisfies the explicit quantitative energy decay bounds of
`prop:energy` against the $K_s |a_j - a_n|^{-s-1}$ comparison weights, so
$\mathcal{E}_{c^*}(f_R) \to 0$ as $R \to \infty$ (`rem:doob`, `prop:energy`). Combined with the
Dirichlet principle, the Liouville property, and the Doob transform from `Networks`, this proves
that every $s$-equilibrium $X \subseteq \mathbb{R}$ with $1 < s \le 2$ is an arithmetic
progression (`thm:main`).

## Main declarations

* `Papers.«arxiv-2610.06944».gapNetwork_isNetwork`: the divided-difference network
  `gapConductance s a` associated with an $s$-equilibrium ($s > 1$), its irreducibility
  (`gapNetwork_isIrreducible`), and harmonicity of `gapSeq` (`isNetworkHarmonic_gapSeq`).
* `Papers.«arxiv-2610.06944».energy_doob_cutoff_le_of_ratio_bound_lt_two`,
  `Papers.«arxiv-2610.06944».energy_doob_cutoff_le_of_ratio_bound_two_of_ncard_le`,
  `Papers.«arxiv-2610.06944».energy_doob_cutoff_le_of_ratio_bound_two`: quantitative energy
  estimates for `gapConductance s a` on any strictly increasing configuration satisfying the
  consecutive gap-ratio bound (and point-count or $F_0^- + F_0^+ < \infty$ bound at $s = 2$),
  matching `rem:doob` and `prop:energy`.
* `Papers.«arxiv-2610.06944».energy_doob_cutoff_le_lt_two`,
  `Papers.«arxiv-2610.06944».energy_doob_cutoff_le_two`,
  `Papers.«arxiv-2610.06944».tendsto_energy_doob_cutoff_zero`: `prop:energy` for $s$-equilibria.
* `Papers.«arxiv-2610.06944».arithmetic_progression_of_isSEquilibrium`,
  `Papers.«arxiv-2610.06944».isSEquilibrium_arithmetic_progression`,
  `Papers.«arxiv-2610.06944».isSEquilibrium_iff_arithmetic_progression`: `thm:main` and converse.
* `Papers.«arxiv-2610.06944».isRecurrentWalk_gapNetwork`,
  `Papers.«arxiv-2610.06944».one_div_gapSeq_eq_const_of_isSEquilibrium`: recurrence of both `c`
  and `c^*`, and constancy of $1 / g_n$.
* `Papers.«arxiv-2610.06944».arithmetic_progression_not_isSEquilibrium_of_le_one`: `rem:scope`(c).

## Source correspondence

* `sec:energy` setup: `gapNetwork_isNetwork`, `gapNetwork_isIrreducible`,
  `isNetworkHarmonic_gapSeq`.
* `prop:energy` (`eq:split`, `eq:count`) and `rem:doob`:
  `energy_doob_cutoff_le_of_ratio_bound_lt_two`,
  `energy_doob_cutoff_le_of_ratio_bound_two_of_ncard_le`,
  `energy_doob_cutoff_le_of_ratio_bound_two`, `energy_doob_cutoff_le_lt_two`,
  `energy_doob_cutoff_le_two`, `tendsto_energy_doob_cutoff_zero`.
* `thm:main` and `rem:scope`: `isRecurrentWalk_gapNetwork`,
  `one_div_gapSeq_eq_const_of_isSEquilibrium`, `gapSeq_eq_const_of_isSEquilibrium`,
  `increasing_enumeration_arithmetic_progression_of_isSEquilibrium`,
  `arithmetic_progression_of_isSEquilibrium`, `isSEquilibrium_arithmetic_progression`,
  `isSEquilibrium_iff_arithmetic_progression`,
  `arithmetic_progression_not_isSEquilibrium_of_le_one`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace Papers.arxiv_2610_06944

/-! ### Networks associated with an $s$-equilibrium and Doob-transformed energy bounds -/

/-- The gap network `c(n, j) = gapConductance s a n j` for an $s$-equilibrium ($s > 1$). -/
theorem gapNetwork_isNetwork {s : ℝ} {X : Set ℝ} {a : ℤ → ℝ}
    (hs : 1 < s) (hX : IsSEquilibrium s X) (ha : IsIncreasingEnumeration X a) :
    IsNetwork (gapConductance s a) :=
  (isNetwork_def (gapConductance s a)).mpr
    ⟨gapConductance_symm s a,
     gapConductance_nonneg (zero_lt_one.trans hs).le ha.strictMono,
     gapConductance_self s a,
     summable_gapConductance hs hX ha,
     pos_tsum_gapConductance hs hX ha⟩

/-- Irreducibility of the gap network random walk on $\mathbb{Z}$ for $s > 1$. -/
theorem gapNetwork_isIrreducible {s : ℝ} {X : Set ℝ} {a : ℤ → ℝ}
    (hs : 1 < s) (hX : IsSEquilibrium s X) (ha : IsIncreasingEnumeration X a) :
    Kernel.IsIrreducible Measure.count (networkKernel (gapConductance s a)) :=
  isIrreducible_networkKernel_of_pos_of_ne (gapNetwork_isNetwork hs hX ha)
    fun _ _ hne ↦ gapConductance_pos_of_ne (zero_lt_one.trans hs) ha.strictMono hne

/-- The gap sequence `gapSeq a` is a positive harmonic function on the gap network
`gapConductance s a` for every $s$-equilibrium ($s > 1$). -/
theorem isNetworkHarmonic_gapSeq {s : ℝ} {X : Set ℝ} {a : ℤ → ℝ}
    (hs : 1 < s) (hX : IsSEquilibrium s X) (ha : IsIncreasingEnumeration X a) :
    IsNetworkHarmonic (gapConductance s a) (gapSeq a) :=
  isNetworkHarmonic_of_pos_tsum_eq (gapNetwork_isNetwork hs hX ha)
    (gapSeq_pos ha.strictMono) (fun x ↦ by
      rw [networkWeight_def]
      exact tsum_gapConductance_mul_gapSeq hs hX ha x)

private lemma finset_sum_union_le {α : Type*} [DecidableEq α] (s₁ s₂ : Finset α)
    (f : α → ℝ) (hf : ∀ x ∈ s₁ ∪ s₂, 0 ≤ f x) :
    ∑ x ∈ s₁ ∪ s₂, f x ≤ ∑ x ∈ s₁, f x + ∑ x ∈ s₂, f x := by
  have hdisj : Disjoint s₁ (s₂ \ s₁) := disjoint_sdiff_self_right
  rw [← Finset.union_sdiff_self_eq_union, Finset.sum_union hdisj]
  refine add_le_add le_rfl ?_
  refine Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun x hx _ ↦ ?_
  exact hf x (Finset.mem_union_right s₁ hx)

private lemma summable_and_networkEnergyReal_le_of_finset_lt {w : ℤ → ℤ → ℝ} {f : ℤ → ℝ}
    {B : ℝ} (hw_symm : ∀ n j : ℤ, w n j = w j n) (hw_nonneg : ∀ n j : ℤ, 0 ≤ w n j)
    (hlt_bound : ∀ F : Finset (ℤ × ℤ), (∀ p ∈ F, p.1 < p.2) →
      ∑ p ∈ F, w p.1 p.2 * (f p.1 - f p.2) ^ 2 ≤ B) :
    (Summable fun p : ℤ × ℤ ↦ w p.1 p.2 * (f p.1 - f p.2) ^ 2) ∧
      networkEnergyReal w f ≤ B := by
  classical
  let term : ℤ × ℤ → ℝ := fun p ↦ w p.1 p.2 * (f p.1 - f p.2) ^ 2
  have hterm_nonneg : ∀ p : ℤ × ℤ, 0 ≤ term p := fun p ↦
    mul_nonneg (hw_nonneg p.1 p.2) (sq_nonneg _)
  have hterm_symm : ∀ p : ℤ × ℤ, term p.swap = term p := fun p ↦ by
    simp only [term, Prod.fst_swap, Prod.snd_swap, hw_symm p.2 p.1]
    ring
  have hterm_diag : ∀ n : ℤ, term (n, n) = 0 := fun n ↦ by simp [term]
  have hsum_all_fin : ∀ G : Finset (ℤ × ℤ), ∑ p ∈ G, term p ≤ 2 * B := by
    intro G
    let G_lt := G.filter fun p ↦ p.1 < p.2
    let G_gt := G.filter fun p ↦ p.2 < p.1
    let G_eq := G.filter fun p ↦ p.1 = p.2
    have hsplit : ∑ p ∈ G, term p ≤
        ∑ p ∈ G_lt, term p + ∑ p ∈ G_gt, term p + ∑ p ∈ G_eq, term p := by
      have hG_sub : G ⊆ G_lt ∪ G_gt ∪ G_eq := fun p hp ↦ by
        rcases lt_trichotomy p.1 p.2 with h1 | h2 | h3
        · exact Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h1⟩))
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, h2⟩)
        · exact Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, h3⟩))
      calc
        ∑ p ∈ G, term p ≤ ∑ p ∈ G_lt ∪ G_gt ∪ G_eq, term p :=
            Finset.sum_le_sum_of_subset_of_nonneg hG_sub (fun p _ _ ↦ hterm_nonneg p)
        _ ≤ ∑ p ∈ G_lt ∪ G_gt, term p + ∑ p ∈ G_eq, term p :=
            finset_sum_union_le (G_lt ∪ G_gt) G_eq term (fun p _ ↦ hterm_nonneg p)
        _ ≤ (∑ p ∈ G_lt, term p + ∑ p ∈ G_gt, term p) + ∑ p ∈ G_eq, term p := by
            gcongr; exact finset_sum_union_le G_lt G_gt term (fun p _ ↦ hterm_nonneg p)
    have h1 := hlt_bound G_lt fun p hp ↦ (Finset.mem_filter.mp hp).2
    have h2 : ∑ p ∈ G_gt, term p ≤ B := by
      have hmap : ∑ p ∈ G_gt, term p =
          ∑ p ∈ G_gt.map ⟨Prod.swap, Prod.swap_injective⟩, term p := by
        rw [Finset.sum_map]
        exact Finset.sum_congr rfl fun p _ ↦ (hterm_symm p).symm
      rw [hmap]
      refine hlt_bound _ fun p hp ↦ ?_
      obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hp
      exact (Finset.mem_filter.mp hq).2
    have h3 : ∑ p ∈ G_eq, term p = 0 := Finset.sum_eq_zero fun p hp ↦ by
      rcases p with ⟨x, y⟩
      have heq : x = y := (Finset.mem_filter.mp hp).2
      subst heq; exact hterm_diag x
    linarith
  have hsummable : Summable term := summable_of_sum_le hterm_nonneg hsum_all_fin
  have htsum_le : ∑' p : ℤ × ℤ, term p ≤ 2 * B := hsummable.tsum_le_of_sum_le hsum_all_fin
  refine ⟨hsummable, ?_⟩
  rw [networkEnergyReal_def]
  change (1 / 2 : ℝ) * ∑' p : ℤ × ℤ, term p ≤ B
  linarith

private lemma far_sum_le_of_pair_abs_lt {a : ℤ → ℝ} {s r R : ℝ}
    (ha : StrictMono a) (hs : 1 < s) (hr_pos : 0 < r) (hR_pos : 0 < R)
    (hratio : ∀ k : ℤ, r⁻¹ * gapSeq a (k - 1) ≤ gapSeq a k ∧ gapSeq a k ≤ r * gapSeq a (k - 1))
    {m M : ℤ} (hmM : m ≠ M) (hmR : |a m| < 2 * R) (hMR : |a M| < 2 * R)
    {P : Finset (ℤ × ℤ)}
    (hP : ∀ p ∈ P, p.1 < p.2 ∧ R < a p.2 - a p.1 ∧
      cutoffSeq a R p.1 ≠ cutoffSeq a R p.2) :
    ∑ p ∈ P, gapSeq a p.1 * gapSeq a p.2 *
        (cutoffSeq a R p.1 - cutoffSeq a R p.2) ^ 2 * |a p.2 - a p.1| ^ (-s - 1) ≤
      4 * (1 + r) ^ (s + 3) / s * R ^ (1 - s) := by
  classical
  let S₁ := (P.image Prod.fst).filter fun n ↦ |a n| < 2 * R
  let S₂ := (P.image Prod.snd).filter fun j ↦ |a j| < 2 * R
  let S : Finset ℤ := ({m, M} : Finset ℤ) ∪ S₁ ∪ S₂
  have hS : ∀ n ∈ S, |a n| < 2 * R := fun n hn ↦ by
    rcases Finset.mem_union.mp hn with h1 | h2
    · rcases Finset.mem_union.mp h1 with hpair | hS₁
      · rcases Finset.mem_insert.mp hpair with rfl | hM
        · exact hmR
        · rw [Finset.mem_singleton.mp hM]; exact hMR
      · exact (Finset.mem_filter.mp hS₁).2
    · exact (Finset.mem_filter.mp h2).2
  have hS_card : 2 ≤ S.card := by
    have hsub : ({m, M} : Finset ℤ) ⊆ S := fun x hx ↦
      Finset.mem_union_left _ (Finset.mem_union_left _ hx)
    exact (by rw [Finset.card_pair hmM] : ({m, M} : Finset ℤ).card = 2) ▸
      Finset.card_le_card hsub
  refine far_sum_le_of_ratio_bound ha hs hr_pos hR_pos hratio hS hS_card hP fun p hp ↦ ?_
  rcases cutoffSeq_ne_loc ha hR_pos (hP p hp).1 (hP p hp).2.2 with h1 | h2
  · exact Or.inl (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem Prod.fst hp, h1⟩)))
  · exact Or.inr (Finset.mem_union_right _
      (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem Prod.snd hp, h2⟩))

private lemma energy_doob_cutoff_le_of_conductance_bound_lt_two {c : ℤ → ℤ → ℝ} {a : ℤ → ℝ}
    {s r K R : ℝ} (hc_symm : ∀ n j : ℤ, c n j = c j n)
    (hc_nonneg : ∀ n j : ℤ, 0 ≤ c n j) (ha : StrictMono a)
    (hs1 : 1 < s) (hs2 : s < 2) (hr_pos : 0 < r) (hK_nonneg : 0 ≤ K) (hR_pos : 0 < R)
    (hratio : ∀ k : ℤ, r⁻¹ * gapSeq a (k - 1) ≤ gapSeq a k ∧ gapSeq a k ≤ r * gapSeq a (k - 1))
    (hc_bound : ∀ {n j : ℤ}, n ≠ j → c n j ≤ K * |a j - a n| ^ (-s - 1))
    {m M : ℤ} (hmM : m ≠ M) (hmR : |a m| < 2 * R) (hMR : |a M| < 2 * R) :
    (Summable fun p : ℤ × ℤ ↦
      doobNetwork c (gapSeq a) p.1 p.2 * (cutoffSeq a R p.1 - cutoffSeq a R p.2) ^ 2) ∧
      networkEnergyReal (doobNetwork c (gapSeq a)) (cutoffSeq a R) ≤
        K * (7 * (1 + r) / (2 - s) + 4 * (1 + r) ^ (s + 3) / s) * R ^ (1 - s) := by
  classical
  let w := doobNetwork c (gapSeq a)
  let term : ℤ × ℤ → ℝ := fun p ↦ w p.1 p.2 * (cutoffSeq a R p.1 - cutoffSeq a R p.2) ^ 2
  have hw_symm : ∀ n j : ℤ, w n j = w j n := fun n j ↦ by
    simp only [w, doobNetwork_apply, hc_symm n j]; ring
  have hw_nonneg : ∀ n j : ℤ, 0 ≤ w n j := fun n j ↦ by
    dsimp only [w]; rw [doobNetwork_apply]
    exact mul_nonneg (mul_nonneg (hc_nonneg n j) (gapSeq_nonneg ha n)) (gapSeq_nonneg ha j)
  refine summable_and_networkEnergyReal_le_of_finset_lt hw_symm hw_nonneg fun F hF_lt ↦ ?_
  let F_ne := F.filter fun p ↦ cutoffSeq a R p.1 ≠ cutoffSeq a R p.2
  have hsum_F_eq : ∑ p ∈ F, term p = ∑ p ∈ F_ne, term p := by
    rw [← Finset.sum_filter_add_sum_filter_not F (fun p ↦ cutoffSeq a R p.1 ≠ cutoffSeq a R p.2)
      term]
    have hzero : ∑ p ∈ F.filter (fun p ↦ ¬ cutoffSeq a R p.1 ≠ cutoffSeq a R p.2), term p = 0 :=
      Finset.sum_eq_zero fun p hp ↦ by
        have heq : cutoffSeq a R p.1 = cutoffSeq a R p.2 := not_not.mp (Finset.mem_filter.mp hp).2
        dsimp only [term]
        rw [heq, sub_self, sq, mul_zero, mul_zero]
    linarith
  let P_near := F_ne.filter fun p ↦ a p.2 - a p.1 ≤ R
  let P_far := F_ne.filter fun p ↦ R < a p.2 - a p.1
  have hF_split : ∑ p ∈ F_ne, term p = ∑ p ∈ P_near, term p + ∑ p ∈ P_far, term p := by
    have hsub := Finset.sum_filter_add_sum_filter_not F_ne (fun p ↦ a p.2 - a p.1 ≤ R) term
    have hfar_eq : F_ne.filter (fun p ↦ ¬ a p.2 - a p.1 ≤ R) = P_far := by
      ext p; simp only [Finset.mem_filter, P_far, not_le]
    rw [← hfar_eq]; exact hsub.symm
  have hterm_le_K : ∀ p ∈ F_ne,
      term p ≤ K * (gapSeq a p.1 * gapSeq a p.2 *
        (cutoffSeq a R p.1 - cutoffSeq a R p.2) ^ 2 * |a p.2 - a p.1| ^ (-s - 1)) := by
    intro p hp
    have hpF := (Finset.mem_filter.mp hp).1
    have hcb := hc_bound (hF_lt p hpF).ne
    have hfac : 0 ≤ gapSeq a p.1 * gapSeq a p.2 * (cutoffSeq a R p.1 - cutoffSeq a R p.2) ^ 2 :=
      mul_nonneg (mul_nonneg (gapSeq_nonneg ha p.1) (gapSeq_nonneg ha p.2)) (sq_nonneg _)
    calc
      term p = c p.1 p.2 * (gapSeq a p.1 * gapSeq a p.2 *
            (cutoffSeq a R p.1 - cutoffSeq a R p.2) ^ 2) := by
          simp only [term, w, doobNetwork_apply]; ring
      _ ≤ (K * |a p.2 - a p.1| ^ (-s - 1)) * (gapSeq a p.1 * gapSeq a p.2 *
            (cutoffSeq a R p.1 - cutoffSeq a R p.2) ^ 2) :=
          mul_le_mul_of_nonneg_right hcb hfac
      _ = K * (gapSeq a p.1 * gapSeq a p.2 *
            (cutoffSeq a R p.1 - cutoffSeq a R p.2) ^ 2 * |a p.2 - a p.1| ^ (-s - 1)) := by
          ring
  have hP_near : ∑ p ∈ P_near, term p ≤ K * (7 * (1 + r) / (2 - s) * R ^ (1 - s)) := by
    have h1 : ∑ p ∈ P_near, term p ≤ K * ∑ p ∈ P_near, gapSeq a p.1 * gapSeq a p.2 *
        (cutoffSeq a R p.1 - cutoffSeq a R p.2) ^ 2 * |a p.2 - a p.1| ^ (-s - 1) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun p hp ↦ hterm_le_K p (Finset.mem_filter.mp hp).1
    have h2 := near_sum_le_of_ratio_bound_lt_two ha hs1 hs2 hr_pos hR_pos
      (fun k ↦ (hratio k).2) (P := P_near) fun p hp ↦ by
      obtain ⟨hp_ne, hle⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpF, hne⟩ := Finset.mem_filter.mp hp_ne
      exact ⟨hF_lt p hpF, hle, hne⟩
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hK_nonneg)
  have hP_far : ∑ p ∈ P_far, term p ≤ K * (4 * (1 + r) ^ (s + 3) / s * R ^ (1 - s)) := by
    have h1 : ∑ p ∈ P_far, term p ≤ K * ∑ p ∈ P_far, gapSeq a p.1 * gapSeq a p.2 *
        (cutoffSeq a R p.1 - cutoffSeq a R p.2) ^ 2 * |a p.2 - a p.1| ^ (-s - 1) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun p hp ↦ hterm_le_K p (Finset.mem_filter.mp hp).1
    have h2 := far_sum_le_of_pair_abs_lt ha hs1 hr_pos hR_pos hratio hmM hmR hMR (P := P_far)
      fun p hp ↦ by
        obtain ⟨hp_ne, hgt⟩ := Finset.mem_filter.mp hp
        obtain ⟨hpF, hne⟩ := Finset.mem_filter.mp hp_ne
        exact ⟨hF_lt p hpF, hgt, hne⟩
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hK_nonneg)
  change ∑ p ∈ F, term p ≤ _
  rw [hsum_F_eq, hF_split]
  calc
    ∑ p ∈ P_near, term p + ∑ p ∈ P_far, term p
        ≤ K * (7 * (1 + r) / (2 - s) * R ^ (1 - s)) +
            K * (4 * (1 + r) ^ (s + 3) / s * R ^ (1 - s)) := add_le_add hP_near hP_far
    _ = K * (7 * (1 + r) / (2 - s) + 4 * (1 + r) ^ (s + 3) / s) * R ^ (1 - s) := by ring

private lemma energy_doob_cutoff_le_of_conductance_bound_two {c : ℤ → ℤ → ℝ} {a : ℤ → ℝ}
    {r K R N_bound : ℝ} (hc_symm : ∀ n j : ℤ, c n j = c j n)
    (hc_nonneg : ∀ n j : ℤ, 0 ≤ c n j) (ha : StrictMono a)
    (hr_pos : 0 < r) (hK_nonneg : 0 ≤ K) (hR_pos : 0 < R)
    (hratio : ∀ k : ℤ, r⁻¹ * gapSeq a (k - 1) ≤ gapSeq a k ∧ gapSeq a k ≤ r * gapSeq a (k - 1))
    (hc_bound : ∀ {n j : ℤ}, n ≠ j → c n j ≤ K * |a j - a n| ^ (-2 - 1 : ℝ))
    {m M : ℤ} (hmM : m ≠ M) (hmR : |a m| < 2 * R) (hMR : |a M| < 2 * R)
    {I₃ : Finset ℤ} (hI₃_iff : ∀ n : ℤ, n ∈ I₃ ↔ |a n| < 3 * R)
    (hN_bound : (I₃.card : ℝ) ≤ N_bound) :
    (Summable fun p : ℤ × ℤ ↦
      doobNetwork c (gapSeq a) p.1 p.2 * (cutoffSeq a R p.1 - cutoffSeq a R p.2) ^ 2) ∧
      networkEnergyReal (doobNetwork c (gapSeq a)) (cutoffSeq a R) ≤
        K / R * (7 * (1 + r) * max 1 (Real.log ((1 + r) * N_bound / 7)) +
          2 * (1 + r) ^ (5 : ℝ)) := by
  classical
  let w := doobNetwork c (gapSeq a)
  let term : ℤ × ℤ → ℝ := fun p ↦ w p.1 p.2 * (cutoffSeq a R p.1 - cutoffSeq a R p.2) ^ 2
  have hw_symm : ∀ n j : ℤ, w n j = w j n := fun n j ↦ by
    simp only [w, doobNetwork_apply, hc_symm n j]; ring
  have hw_nonneg : ∀ n j : ℤ, 0 ≤ w n j := fun n j ↦ by
    dsimp only [w]; rw [doobNetwork_apply]
    exact mul_nonneg (mul_nonneg (hc_nonneg n j) (gapSeq_nonneg ha n)) (gapSeq_nonneg ha j)
  refine summable_and_networkEnergyReal_le_of_finset_lt hw_symm hw_nonneg fun F hF_lt ↦ ?_
  let F_ne := F.filter fun p ↦ cutoffSeq a R p.1 ≠ cutoffSeq a R p.2
  have hsum_F_eq : ∑ p ∈ F, term p = ∑ p ∈ F_ne, term p := by
    rw [← Finset.sum_filter_add_sum_filter_not F (fun p ↦ cutoffSeq a R p.1 ≠ cutoffSeq a R p.2)
      term]
    have hzero : ∑ p ∈ F.filter (fun p ↦ ¬ cutoffSeq a R p.1 ≠ cutoffSeq a R p.2), term p = 0 :=
      Finset.sum_eq_zero fun p hp ↦ by
        have heq : cutoffSeq a R p.1 = cutoffSeq a R p.2 := not_not.mp (Finset.mem_filter.mp hp).2
        dsimp only [term]
        rw [heq, sub_self, sq, mul_zero, mul_zero]
    linarith
  let P_near := F_ne.filter fun p ↦ a p.2 - a p.1 ≤ R
  let P_far := F_ne.filter fun p ↦ R < a p.2 - a p.1
  have hF_split : ∑ p ∈ F_ne, term p = ∑ p ∈ P_near, term p + ∑ p ∈ P_far, term p := by
    have hsub := Finset.sum_filter_add_sum_filter_not F_ne (fun p ↦ a p.2 - a p.1 ≤ R) term
    have hfar_eq : F_ne.filter (fun p ↦ ¬ a p.2 - a p.1 ≤ R) = P_far := by
      ext p; simp only [Finset.mem_filter, P_far, not_le]
    rw [← hfar_eq]; exact hsub.symm
  have hterm_le_K : ∀ p ∈ F_ne,
      term p ≤ K * (gapSeq a p.1 * gapSeq a p.2 *
        (cutoffSeq a R p.1 - cutoffSeq a R p.2) ^ 2 * |a p.2 - a p.1| ^ (-2 - 1 : ℝ)) := by
    intro p hp
    have hpF := (Finset.mem_filter.mp hp).1
    have hcb := hc_bound (hF_lt p hpF).ne
    have hfac : 0 ≤ gapSeq a p.1 * gapSeq a p.2 * (cutoffSeq a R p.1 - cutoffSeq a R p.2) ^ 2 :=
      mul_nonneg (mul_nonneg (gapSeq_nonneg ha p.1) (gapSeq_nonneg ha p.2)) (sq_nonneg _)
    calc
      term p = c p.1 p.2 * (gapSeq a p.1 * gapSeq a p.2 *
            (cutoffSeq a R p.1 - cutoffSeq a R p.2) ^ 2) := by
          simp only [term, w, doobNetwork_apply]; ring
      _ ≤ (K * |a p.2 - a p.1| ^ (-2 - 1 : ℝ)) * (gapSeq a p.1 * gapSeq a p.2 *
            (cutoffSeq a R p.1 - cutoffSeq a R p.2) ^ 2) :=
          mul_le_mul_of_nonneg_right hcb hfac
      _ = K * (gapSeq a p.1 * gapSeq a p.2 *
            (cutoffSeq a R p.1 - cutoffSeq a R p.2) ^ 2 * |a p.2 - a p.1| ^ (-2 - 1 : ℝ)) := by
          ring
  have hI_card : ((P_near.image Prod.fst).card : ℝ) ≤ N_bound := by
    have hsub : P_near.image Prod.fst ⊆ I₃ := by
      intro n hn
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hn
      obtain ⟨hp_ne, hle⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpF, hne⟩ := Finset.mem_filter.mp hp_ne
      exact (hI₃_iff p.1).mpr (cutoffSeq_ne_near_loc ha hR_pos (hF_lt p hpF) hne hle)
    exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans hN_bound
  have hP_near : ∑ p ∈ P_near, term p ≤
      K * (7 * (1 + r) / R * max 1 (Real.log ((1 + r) * N_bound / 7))) := by
    have h1 : ∑ p ∈ P_near, term p ≤ K * ∑ p ∈ P_near, gapSeq a p.1 * gapSeq a p.2 *
        (cutoffSeq a R p.1 - cutoffSeq a R p.2) ^ 2 * |a p.2 - a p.1| ^ (-2 - 1 : ℝ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun p hp ↦ hterm_le_K p (Finset.mem_filter.mp hp).1
    have h2 := near_sum_le_of_ratio_bound_two ha hr_pos hR_pos (fun k ↦ (hratio k).2)
      (P := P_near) (fun p hp ↦ by
        obtain ⟨hp_ne, hle⟩ := Finset.mem_filter.mp hp
        obtain ⟨hpF, hne⟩ := Finset.mem_filter.mp hp_ne
        exact ⟨hF_lt p hpF, hle, hne⟩) hI_card
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hK_nonneg)
  have hP_far : ∑ p ∈ P_far, term p ≤ K * (4 * (1 + r) ^ (2 + 3 : ℝ) / 2 * R ^ (1 - 2 : ℝ)) := by
    have h1 : ∑ p ∈ P_far, term p ≤ K * ∑ p ∈ P_far, gapSeq a p.1 * gapSeq a p.2 *
        (cutoffSeq a R p.1 - cutoffSeq a R p.2) ^ 2 * |a p.2 - a p.1| ^ (-2 - 1 : ℝ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun p hp ↦ hterm_le_K p (Finset.mem_filter.mp hp).1
    have h2 := far_sum_le_of_pair_abs_lt ha one_lt_two hr_pos hR_pos hratio hmM hmR hMR
      (P := P_far) fun p hp ↦ by
        obtain ⟨hp_ne, hgt⟩ := Finset.mem_filter.mp hp
        obtain ⟨hpF, hne⟩ := Finset.mem_filter.mp hp_ne
        exact ⟨hF_lt p hpF, hgt, hne⟩
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hK_nonneg)
  have hRinv : R ^ (1 - 2 : ℝ) = R⁻¹ := by
    rw [show (1 - 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
  have h5 : (2 + 3 : ℝ) = 5 := by norm_num
  change ∑ p ∈ F, term p ≤ _
  rw [hsum_F_eq, hF_split]
  calc
    ∑ p ∈ P_near, term p + ∑ p ∈ P_far, term p
        ≤ K * (7 * (1 + r) / R * max 1 (Real.log ((1 + r) * N_bound / 7))) +
            K * (4 * (1 + r) ^ (2 + 3 : ℝ) / 2 * R ^ (1 - 2 : ℝ)) :=
          add_le_add hP_near hP_far
    _ = K / R * (7 * (1 + r) * max 1 (Real.log ((1 + r) * N_bound / 7)) +
          2 * (1 + r) ^ (5 : ℝ)) := by rw [hRinv, h5]; ring

private lemma exists_pair_abs_lt_of_nontrivial_range {a : ℤ → ℝ} {R₁ : ℝ}
    (h : (Set.range a ∩ Set.Ioo (-2 * R₁) (2 * R₁)).Nontrivial) :
    ∃ m M : ℤ, m ≠ M ∧ |a m| < 2 * R₁ ∧ |a M| < 2 * R₁ := by
  obtain ⟨x, ⟨⟨m, rfl⟩, hxI⟩, y, ⟨⟨M, rfl⟩, hyI⟩, hxy⟩ := h
  refine ⟨m, M, fun hmM ↦ hxy (congrArg a hmM), ?_, ?_⟩
  · exact abs_lt.mpr ⟨by linarith [hxI.1], hxI.2⟩
  · exact abs_lt.mpr ⟨by linarith [hyI.1], hyI.2⟩

private lemma exists_two_points_radius {X : Set ℝ} {a : ℤ → ℝ}
    (ha : IsIncreasingEnumeration X a) :
    ∃ R₁ : ℝ, |a 0| < R₁ ∧ (X ∩ Set.Ioo (-2 * R₁) (2 * R₁)).Nontrivial := by
  let R₁ : ℝ := max |a 0| |a 1| + 1
  have ha0 : |a 0| < R₁ := lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
  have ha1 : |a 1| < R₁ := lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
  refine ⟨R₁, ha0, a 0, ⟨ha.mem 0, ?_⟩, a 1, ⟨ha.mem 1, ?_⟩,
    ha.strictMono.injective.ne zero_ne_one⟩
  · rw [abs_lt] at ha0; exact ⟨by linarith [abs_nonneg (a 0)], by linarith [abs_nonneg (a 0)]⟩
  · rw [abs_lt] at ha1; exact ⟨by linarith [abs_nonneg (a 1)], by linarith [abs_nonneg (a 1)]⟩

private noncomputable def neZeroRangeDiffEquiv {a : ℤ → ℝ} (ha : StrictMono a) :
    {j : ℤ // j ≠ 0} ≃ ↑(Set.range a \ {a 0}) where
  toFun j := ⟨a j.1, ⟨j.1, rfl⟩, fun h ↦
    j.2 (ha.injective (Set.mem_singleton_iff.mp h))⟩
  invFun y :=
    ⟨y.2.1.choose, fun h ↦ y.2.2 (Set.mem_singleton_iff.mpr (by rw [← y.2.1.choose_spec, h]))⟩
  left_inv j := Subtype.ext <|
    ha.injective (show ∃ k : ℤ, a k = a j.1 from ⟨j.1, rfl⟩).choose_spec
  right_inv y := Subtype.ext y.2.1.choose_spec

private lemma summable_and_tsum_range_diff_zero {s : ℝ} {a : ℤ → ℝ} (ha : StrictMono a)
    (hsumL : Summable fun i : {i : ℤ // i < 0} ↦ (a 0 - a i.1) ^ (-s))
    (hsumR : Summable fun i : {i : ℤ // 0 < i} ↦ (a i.1 - a 0) ^ (-s)) :
    (Summable fun y : ↑(Set.range a \ {a 0}) ↦ |(y : ℝ) - a 0| ^ (-s)) ∧
      (∑' y : ↑(Set.range a \ {a 0}), |(y : ℝ) - a 0| ^ (-s)) =
        leftForce s a 0 + rightForce s a 0 := by
  let ψ : ({i : ℤ // i < 0} ⊕ {i : ℤ // 0 < i}) → ℝ :=
    fun x ↦ |a (neEquivLtSumGt 0 x).1 - a 0| ^ (-s)
  have hL : Summable (ψ ∘ Sum.inl) := hsumL.congr fun i ↦ by
    simp only [Function.comp_apply, ψ, neEquivLtSumGt_inl]
    rw [abs_sub_comm, abs_of_pos (sub_pos.mpr (ha i.2))]
  have hR : Summable (ψ ∘ Sum.inr) := hsumR.congr fun i ↦ by
    simp only [Function.comp_apply, ψ, neEquivLtSumGt_inr]
    rw [abs_of_pos (sub_pos.mpr (ha i.2))]
  have hne : Summable fun j : {j : ℤ // j ≠ 0} ↦ |a j.1 - a 0| ^ (-s) :=
    (neEquivLtSumGt 0).summable_iff.mp (Summable.sum ψ hL hR)
  have hsum_range : Summable fun y : ↑(Set.range a \ {a 0}) ↦ |(y : ℝ) - a 0| ^ (-s) :=
    (neZeroRangeDiffEquiv ha).summable_iff.mp hne
  refine ⟨hsum_range, ?_⟩
  rw [← (neZeroRangeDiffEquiv ha).tsum_eq]
  change (∑' j : {j : ℤ // j ≠ 0}, |a j.1 - a 0| ^ (-s)) = leftForce s a 0 + rightForce s a 0
  rw [← (neEquivLtSumGt 0).tsum_eq]
  change ∑' x, ψ x = leftForce s a 0 + rightForce s a 0
  rw [hL.tsum_sum hR]
  congr 1
  · refine tsum_congr fun i ↦ ?_
    simp only [ψ, neEquivLtSumGt_inl]
    rw [abs_sub_comm, abs_of_pos (sub_pos.mpr (ha i.2))]
  · refine tsum_congr fun i ↦ ?_
    simp only [ψ, neEquivLtSumGt_inr]
    rw [abs_of_pos (sub_pos.mpr (ha i.2))]

private lemma finite_and_ncard_abs_lt_three_R_le {s : ℝ} {a : ℤ → ℝ}
    (hs : 0 < s) (ha : StrictMono a)
    (hsumL : Summable fun i : {i : ℤ // i < 0} ↦ (a 0 - a i.1) ^ (-s))
    (hsumR : Summable fun i : {i : ℤ // 0 < i} ↦ (a i.1 - a 0) ^ (-s))
    {R : ℝ} (ha0 : |a 0| ≤ R) :
    IsLocallyFiniteSet (Set.range a) ∧
      ({n : ℤ | |a n| < 3 * R}).Finite ∧
      (({n : ℤ | |a n| < 3 * R}).ncard : ℝ) ≤
        1 + (4 * R) ^ s * (leftForce s a 0 + rightForce s a 0) := by
  obtain ⟨hsum_range, htsum_eq⟩ := summable_and_tsum_range_diff_zero ha hsumL hsumR
  have hloc := isLocallyFiniteSet_of_summable_at_one_point hs hsum_range
  have hR : 0 ≤ R := (abs_nonneg (a 0)).trans ha0
  obtain ⟨hfin_Icc, hbound⟩ :=
    finite_Icc_and_ncard_le_of_summable_at_one_point hs hsum_range (by linarith : 0 ≤ 4 * R)
  let A : Set ℤ := {n : ℤ | |a n| < 3 * R}
  have himg_sub : a '' A ⊆ Set.range a ∩ Set.Icc (a 0 - 4 * R) (a 0 + 4 * R) := by
    rintro _ ⟨n, hn, rfl⟩
    have hn3 : |a n| < 3 * R := hn
    rw [abs_lt] at hn3
    rw [abs_le] at ha0
    exact ⟨⟨n, rfl⟩, by linarith, by linarith⟩
  have hfin_A : A.Finite :=
    (hfin_Icc.subset himg_sub).of_finite_image ha.injective.injOn
  have hcard_le : (A.ncard : ℝ) ≤
      ((Set.range a ∩ Set.Icc (a 0 - 4 * R) (a 0 + 4 * R)).ncard : ℝ) := by
    have h1 : A.ncard = (a '' A).ncard :=
      (Set.ncard_image_of_injective A ha.injective).symm
    exact_mod_cast h1 ▸ Set.ncard_le_ncard himg_sub hfin_Icc
  refine ⟨hloc, hfin_A, ?_⟩
  rw [htsum_eq] at hbound
  linarith

/-- General-sequence quantitative energy bound (case $1 < s < 2$): for any strictly increasing
sequence $a : \mathbb{Z} \to \mathbb{R}$ whose consecutive gap ratios lie in $[r_s^{-1}, r_s]$,
if $R_1 \ge |a_0|$ is chosen so that $(-2 R_1, 2 R_1)$ contains at least two points of
$\mathrm{range}(a)$, then for every $R \ge R_1$ we have $f_R(0) = 1$, summability of the
$c^*$-energy series, and $\mathcal{E}_{c^*}(f_R) \le C_s R^{1-s}$. -/
theorem energy_doob_cutoff_le_of_ratio_bound_lt_two {s : ℝ} {a : ℤ → ℝ}
    (hs1 : 1 < s) (hs2 : s < 2) (ha : StrictMono a)
    (hratio : ∀ k : ℤ,
      (gapRatioBound s)⁻¹ * gapSeq a (k - 1) ≤ gapSeq a k ∧
        gapSeq a k ≤ gapRatioBound s * gapSeq a (k - 1))
    {R₁ R : ℝ} (hR₁_a0 : |a 0| ≤ R₁)
    (hR₁_two : (Set.range a ∩ Set.Ioo (-2 * R₁) (2 * R₁)).Nontrivial) (hR : R₁ ≤ R) :
    cutoffSeq a R 0 = 1 ∧
      (Summable fun p : ℤ × ℤ ↦
        doobNetwork (gapConductance s a) (gapSeq a) p.1 p.2 *
          (cutoffSeq a R p.1 - cutoffSeq a R p.2) ^ 2) ∧
      networkEnergyReal (doobNetwork (gapConductance s a) (gapSeq a)) (cutoffSeq a R) ≤
        gapConductanceConst s *
          (7 * (1 + gapRatioBound s) / (2 - s) +
            4 * (1 + gapRatioBound s) ^ (s + 3) / s) * R ^ (1 - s) := by
  have hs0 : 0 < s := zero_lt_one.trans hs1
  obtain ⟨m, M, hmM, hmR₁, hMR₁⟩ := exists_pair_abs_lt_of_nontrivial_range hR₁_two
  have hR₁_pos : 0 < R₁ := by linarith [abs_nonneg (a m)]
  have hR_pos : 0 < R := hR₁_pos.trans_le hR
  refine ⟨cutoffSeq_zero_eq_one hR_pos (hR₁_a0.trans hR), ?_⟩
  exact energy_doob_cutoff_le_of_conductance_bound_lt_two
    (gapConductance_symm s a) (gapConductance_nonneg hs0.le ha) ha hs1 hs2
    (gapRatioBound_pos hs0) (gapConductanceConst_pos hs0).le hR_pos hratio
    (fun {n j} hnj ↦ by
      rw [gapConductanceConst_apply]
      exact gapConductance_le_of_ratio_bound hs0 (gapRatioBound_pos hs0) ha
        (fun k ↦ (hratio k).1) hnj)
    hmM (by linarith) (by linarith)

/-- General-sequence quantitative energy bound (case $s = 2$, general point-count form): for any
strictly increasing sequence $a : \mathbb{Z} \to \mathbb{R}$ whose consecutive gap ratios lie in
$[r_2^{-1}, r_2]$, if $R_1 \ge |a_0|$ is chosen so that $(-2 R_1, 2 R_1)$ contains at least two
points of $\mathrm{range}(a)$, $R \ge R_1$, and $\{n : |a_n| < 3 R\}$ is finite with cardinality
at most $N$, then $f_R(0) = 1$, the $c^*$-energy series is summable, and $\mathcal{E}_{c^*}(f_R)$
satisfies the $(1 / R) \log N$ upper bound. -/
theorem energy_doob_cutoff_le_of_ratio_bound_two_of_ncard_le {a : ℤ → ℝ}
    (ha : StrictMono a)
    (hratio : ∀ k : ℤ,
      (gapRatioBound 2)⁻¹ * gapSeq a (k - 1) ≤ gapSeq a k ∧
        gapSeq a k ≤ gapRatioBound 2 * gapSeq a (k - 1))
    {R₁ R N_bound : ℝ} (hR₁_a0 : |a 0| ≤ R₁)
    (hR₁_two : (Set.range a ∩ Set.Ioo (-2 * R₁) (2 * R₁)).Nontrivial) (hR : R₁ ≤ R)
    (hfin₃ : ({n : ℤ | |a n| < 3 * R}).Finite)
    (hcount : (({n : ℤ | |a n| < 3 * R}).ncard : ℝ) ≤ N_bound) :
    cutoffSeq a R 0 = 1 ∧
      (Summable fun p : ℤ × ℤ ↦
        doobNetwork (gapConductance 2 a) (gapSeq a) p.1 p.2 *
          (cutoffSeq a R p.1 - cutoffSeq a R p.2) ^ 2) ∧
      networkEnergyReal (doobNetwork (gapConductance 2 a) (gapSeq a)) (cutoffSeq a R) ≤
        gapConductanceConst 2 / R *
          (7 * (1 + gapRatioBound 2) *
              max 1 (Real.log ((1 + gapRatioBound 2) * N_bound / 7)) +
            2 * (1 + gapRatioBound 2) ^ (5 : ℝ)) := by
  obtain ⟨m, M, hmM, hmR₁, hMR₁⟩ := exists_pair_abs_lt_of_nontrivial_range hR₁_two
  have hR₁_pos : 0 < R₁ := by linarith [abs_nonneg (a m)]
  have hR_pos : 0 < R := hR₁_pos.trans_le hR
  refine ⟨cutoffSeq_zero_eq_one hR_pos (hR₁_a0.trans hR), ?_⟩
  have hcard : (hfin₃.toFinset.card : ℝ) ≤ N_bound := by
    rwa [← Set.ncard_eq_toFinset_card _ hfin₃]
  exact energy_doob_cutoff_le_of_conductance_bound_two
    (gapConductance_symm 2 a) (gapConductance_nonneg zero_lt_two.le ha) ha
    (gapRatioBound_pos zero_lt_two) (gapConductanceConst_pos zero_lt_two).le hR_pos hratio
    (fun {n j} hnj ↦ by
      rw [gapConductanceConst_apply]
      simpa only [show (-2 - 1 : ℝ) = (-2 : ℝ) - 1 by norm_num] using
        gapConductance_le_of_ratio_bound zero_lt_two (gapRatioBound_pos zero_lt_two) ha
          (fun k ↦ (hratio k).1) hnj)
    hmM (by linarith) (by linarith) (fun n ↦ hfin₃.mem_toFinset) hcard

/-- General-sequence quantitative energy bound (case $s = 2$, finite $F_0^- + F_0^+$ form): for
any strictly increasing sequence $a : \mathbb{Z} \to \mathbb{R}$ whose consecutive gap ratios lie
in $[r_2^{-1}, r_2]$ and whose one-sided inverse-square forces $F_0^-$ and $F_0^+$ at $a_0$ are
summable, if $R_1 \ge |a_0|$ is chosen so that $(-2 R_1, 2 R_1)$ contains at least two points of
$\mathrm{range}(a)$, then for every $R \ge R_1$ the cutoff $f_R$ is finitely supported with
$f_R(0) = 1$, the $c^*$-energy series is summable, and $\mathcal{E}_{c^*}(f_R)$ satisfies the
$(1 / R) \log R$ upper bound. -/
theorem energy_doob_cutoff_le_of_ratio_bound_two {a : ℤ → ℝ}
    (ha : StrictMono a)
    (hratio : ∀ k : ℤ,
      (gapRatioBound 2)⁻¹ * gapSeq a (k - 1) ≤ gapSeq a k ∧
        gapSeq a k ≤ gapRatioBound 2 * gapSeq a (k - 1))
    (hsumL : Summable fun i : {i : ℤ // i < 0} ↦ (a 0 - a i.1) ^ (-2 : ℝ))
    (hsumR : Summable fun i : {i : ℤ // 0 < i} ↦ (a i.1 - a 0) ^ (-2 : ℝ))
    {R₁ R : ℝ} (hR₁_a0 : |a 0| ≤ R₁)
    (hR₁_two : (Set.range a ∩ Set.Ioo (-2 * R₁) (2 * R₁)).Nontrivial) (hR : R₁ ≤ R) :
    (Function.support (cutoffSeq a R)).Finite ∧ cutoffSeq a R 0 = 1 ∧
      (Summable fun p : ℤ × ℤ ↦
        doobNetwork (gapConductance 2 a) (gapSeq a) p.1 p.2 *
          (cutoffSeq a R p.1 - cutoffSeq a R p.2) ^ 2) ∧
      networkEnergyReal (doobNetwork (gapConductance 2 a) (gapSeq a)) (cutoffSeq a R) ≤
        gapConductanceConst 2 / R *
          (7 * (1 + gapRatioBound 2) *
              max 1 (Real.log ((1 + gapRatioBound 2) *
                (1 + 16 * R ^ 2 * (leftForce 2 a 0 + rightForce 2 a 0)) / 7)) +
            2 * (1 + gapRatioBound 2) ^ (5 : ℝ)) := by
  obtain ⟨m, _, _, hmR₁, _⟩ := exists_pair_abs_lt_of_nontrivial_range hR₁_two
  have hR₁_pos : 0 < R₁ := by linarith [abs_nonneg (a m)]
  have hR_pos : 0 < R := hR₁_pos.trans_le hR
  obtain ⟨hloc, hfin₃, hcount⟩ :=
    finite_and_ncard_abs_lt_three_R_le zero_lt_two ha hsumL hsumR (hR₁_a0.trans hR)
  have ha_enum : IsIncreasingEnumeration (Set.range a) a :=
    (isIncreasingEnumeration_iff).mpr ⟨ha, rfl⟩
  have h4R2 : (4 * R) ^ (2 : ℝ) = 16 * R ^ 2 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
  rw [h4R2] at hcount
  exact ⟨cutoffSeq_finite_support_of_locallyFinite hloc ha_enum hR_pos,
    energy_doob_cutoff_le_of_ratio_bound_two_of_ncard_le ha hratio hR₁_a0 hR₁_two hR hfin₃ hcount⟩

/-- Quantitative energy bound on an $s$-equilibrium (case $1 < s < 2$): if $R_1 \ge |a_0|$ is
chosen so that $(-2 R_1, 2 R_1)$ contains at least two points of $X$, then for every $R \ge R_1$
the cutoff $f_R$ is finitely supported with $f_R(0) = 1$ and $\mathcal{E}_{c^*}(f_R) \le C_s
R^{1-s}$. -/
theorem energy_doob_cutoff_le_lt_two {s : ℝ} {X : Set ℝ} {a : ℤ → ℝ}
    (hs1 : 1 < s) (hs2 : s < 2) (hX : IsSEquilibrium s X) (ha : IsIncreasingEnumeration X a)
    {R₁ R : ℝ} (hR₁_a0 : |a 0| ≤ R₁)
    (hR₁_two : (X ∩ Set.Ioo (-2 * R₁) (2 * R₁)).Nontrivial) (hR : R₁ ≤ R) :
    (Function.support (cutoffSeq a R)).Finite ∧ cutoffSeq a R 0 = 1 ∧
      networkEnergyReal (doobNetwork (gapConductance s a) (gapSeq a)) (cutoffSeq a R) ≤
        gapConductanceConst s *
          (7 * (1 + gapRatioBound s) / (2 - s) +
            4 * (1 + gapRatioBound s) ^ (s + 3) / s) * R ^ (1 - s) := by
  have hR₁_range : (Set.range a ∩ Set.Ioo (-2 * R₁) (2 * R₁)).Nontrivial := by
    rwa [ha.range_eq]
  obtain ⟨m, _, _, hmR₁, _⟩ := exists_pair_abs_lt_of_nontrivial_range hR₁_range
  have hR_pos : 0 < R := (by linarith [abs_nonneg (a m)] : 0 < R₁).trans_le hR
  obtain ⟨hf0, _, hle⟩ := energy_doob_cutoff_le_of_ratio_bound_lt_two hs1 hs2 ha.strictMono
    (gapSeq_ratio_bounds hs1 hX ha) hR₁_a0 hR₁_range hR
  exact ⟨cutoffSeq_finite_support_of_locallyFinite hX.locallyFinite ha hR_pos, hf0, hle⟩

/-- Quantitative energy bound on an $s$-equilibrium (case $s = 2$): if $R_1 \ge |a_0|$ is chosen
so that $(-2 R_1, 2 R_1)$ contains at least two points of $X$, then for every $R \ge R_1$ the
cutoff $f_R$ is finitely supported with $f_R(0) = 1$ and $\mathcal{E}_{c^*}(f_R)$ satisfies the
logarithmic $R^{-1} \log R$ bound. -/
theorem energy_doob_cutoff_le_two {X : Set ℝ} {a : ℤ → ℝ}
    (hX : IsSEquilibrium 2 X) (ha : IsIncreasingEnumeration X a)
    {R₁ R : ℝ} (hR₁_a0 : |a 0| ≤ R₁)
    (hR₁_two : (X ∩ Set.Ioo (-2 * R₁) (2 * R₁)).Nontrivial) (hR : R₁ ≤ R) :
    (Function.support (cutoffSeq a R)).Finite ∧ cutoffSeq a R 0 = 1 ∧
      networkEnergyReal (doobNetwork (gapConductance 2 a) (gapSeq a)) (cutoffSeq a R) ≤
        gapConductanceConst 2 / R *
          (7 * (1 + gapRatioBound 2) *
              max 1 (Real.log ((1 + gapRatioBound 2) *
                (1 + 16 * R ^ 2 * (leftForce 2 a 0 + rightForce 2 a 0)) / 7)) +
            2 * (1 + gapRatioBound 2) ^ (5 : ℝ)) := by
  have hR₁_range : (Set.range a ∩ Set.Ioo (-2 * R₁) (2 * R₁)).Nontrivial := by
    rwa [ha.range_eq]
  obtain ⟨hfin, hf0, _, hle⟩ := energy_doob_cutoff_le_of_ratio_bound_two ha.strictMono
    (gapSeq_ratio_bounds one_lt_two hX ha) (summable_leftForce hX ha 0)
    (summable_rightForce hX ha 0) hR₁_a0 hR₁_range hR
  exact ⟨hfin, hf0, hle⟩

/-- The Doob-transformed Dirichlet energy $\mathcal{E}_{c^*}(f_R)$ vanishes as $R \to \infty$ for
every $s$-equilibrium with $1 < s \le 2$. -/
theorem tendsto_energy_doob_cutoff_zero {s : ℝ} {X : Set ℝ} {a : ℤ → ℝ}
    (hs1 : 1 < s) (hs2 : s ≤ 2) (hX : IsSEquilibrium s X) (ha : IsIncreasingEnumeration X a) :
    Tendsto (fun R ↦ networkEnergyReal (doobNetwork (gapConductance s a) (gapSeq a))
      (cutoffSeq a R)) atTop (𝓝 0) := by
  obtain ⟨R₁, hR₁_a0, hR₁_two⟩ := exists_two_points_radius ha
  have hnonneg : ∀ R, 0 ≤ networkEnergyReal (doobNetwork (gapConductance s a) (gapSeq a))
      (cutoffSeq a R) := fun R ↦
    networkEnergyReal_nonneg (isNetwork_doobNetwork (gapNetwork_isNetwork hs1 hX ha)
      (gapSeq_pos ha.strictMono) (isNetworkHarmonic_gapSeq hs1 hX ha)) _
  rcases hs2.eq_or_lt with rfl | hs_lt
  · let C := gapConductanceConst 2
    let r := gapRatioBound 2
    let F₀ := leftForce 2 a 0 + rightForce 2 a 0
    have hF₀_nonneg : 0 ≤ F₀ :=
      add_nonneg (leftForce_nonneg ha.strictMono 2 0) (rightForce_nonneg ha.strictMono 2 0)
    let rhs : ℝ → ℝ := fun R ↦
      C / R * (7 * (1 + r) * max 1 (Real.log ((1 + r) * (1 + 16 * R ^ 2 * F₀) / 7)) +
        2 * (1 + r) ^ (5 : ℝ))
    have hlim_rhs : Tendsto rhs atTop (𝓝 0) := by
      let A : ℝ := C * 7 * (1 + r)
      let Bconst : ℝ := C * 2 * (1 + r) ^ (5 : ℝ)
      let k₀ : ℝ := (1 + r) / 7
      have hk₀_pos : 0 < k₀ := by positivity [gapRatioBound_pos zero_lt_two]
      have hconst_lim : Tendsto (fun R : ℝ ↦ Bconst / R) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have h1_lim : Tendsto (fun R : ℝ ↦ A / R) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have hlogR_lim : Tendsto (fun R : ℝ ↦ Real.log R / R) atTop (𝓝 0) := by
        have hsqrt_inv : Tendsto (fun R : ℝ ↦ 2 * R ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
          simpa only [mul_zero] using
            tendsto_const_nhds.mul (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2))
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsqrt_inv ?_ ?_
        · filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR1
          exact div_nonneg (Real.log_nonneg hR1) (by linarith)
        · filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR1
          have hR_pos : 0 < R := by linarith
          have hsqrt_pos : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR_pos
          have hlog_sq : Real.log R ≤ 2 * Real.sqrt R := by
            have h1 := Real.log_le_sub_one_of_pos hsqrt_pos
            have h2 : Real.log R = 2 * Real.log (Real.sqrt R) := by
              rw [Real.log_sqrt hR_pos.le]; ring
            linarith
          have hdiv_sqrt : Real.sqrt R / R = R ^ (-(1 / 2 : ℝ)) := by
            rw [Real.sqrt_eq_rpow, show -(1 / 2 : ℝ) = 1 / 2 - 1 by norm_num,
              Real.rpow_sub hR_pos, Real.rpow_one]
          calc
            Real.log R / R ≤ (2 * Real.sqrt R) / R :=
                div_le_div_of_nonneg_right hlog_sq hR_pos.le
            _ = 2 * (Real.sqrt R / R) := by ring
            _ = 2 * R ^ (-(1 / 2 : ℝ)) := by rw [hdiv_sqrt]
      let C₁ : ℝ := k₀ * (1 + 16 * F₀)
      have hC₁_pos : 0 < C₁ := by positivity
      let Mconst : ℝ := max (|Real.log k₀|) (|Real.log C₁|)
      have hbound_top : Tendsto (fun R : ℝ ↦
          |A| * (max 1 Mconst / R + 2 * (Real.log R / R)) + Bconst / R) atTop (𝓝 0) := by
        have h1 : Tendsto (fun R : ℝ ↦ |A| * (max 1 Mconst / R + 2 * (Real.log R / R)))
            atTop (𝓝 0) := by
          have h1a : Tendsto (fun R : ℝ ↦ max 1 Mconst / R) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop tendsto_id
          have h1b : Tendsto (fun R : ℝ ↦ 2 * (Real.log R / R)) atTop (𝓝 0) := by
            simpa only [mul_zero] using tendsto_const_nhds.mul hlogR_lim
          simpa only [mul_zero, add_zero] using tendsto_const_nhds.mul (h1a.add h1b)
        simpa only [add_zero] using h1.add hconst_lim
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound_top ?_ ?_
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR1
        have hC_nonneg : 0 ≤ C := (gapConductanceConst_pos zero_lt_two).le
        have h1r_nonneg : 0 ≤ 1 + r := by linarith [gapRatioBound_pos zero_lt_two]
        have hmax_nonneg : 0 ≤ max 1 (Real.log ((1 + r) * (1 + 16 * R ^ 2 * F₀) / 7)) :=
          le_max_of_le_left zero_le_one
        dsimp [rhs]
        positivity
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR1
        have hR_pos : 0 < R := by linarith
        have hpos1 : 0 < k₀ * (1 + 16 * R ^ 2 * F₀) := by positivity
        have hpos2 : k₀ * (1 + 16 * R ^ 2 * F₀) ≤ C₁ * R ^ 2 := by
          have h1R2 : (1 : ℝ) ≤ R ^ 2 := by nlinarith
          dsimp [C₁]; nlinarith
        have hlog_ub : Real.log (k₀ * (1 + 16 * R ^ 2 * F₀)) ≤
            Mconst + 2 * Real.log R := by
          have h1 : Real.log (k₀ * (1 + 16 * R ^ 2 * F₀)) ≤ Real.log (C₁ * R ^ 2) :=
            Real.log_le_log hpos1 hpos2
          have h2 : Real.log (C₁ * R ^ 2) = Real.log C₁ + 2 * Real.log R := by
            rw [Real.log_mul hC₁_pos.ne' (pow_ne_zero 2 hR_pos.ne'), Real.log_pow]; ring
          linarith [le_abs_self (Real.log C₁), le_max_right (|Real.log k₀|) (|Real.log C₁|)]
        have hmax_le : max 1 (Real.log (k₀ * (1 + 16 * R ^ 2 * F₀))) ≤
            max 1 Mconst + 2 * Real.log R := by
          refine max_le ?_ ?_
          · linarith [le_max_left (1 : ℝ) Mconst, Real.log_nonneg hR1]
          · linarith [le_max_right (1 : ℝ) Mconst]
        have hA_nonneg : 0 ≤ A := by
          have hC_nonneg : 0 ≤ C := (gapConductanceConst_pos zero_lt_two).le
          have h1r_nonneg : 0 ≤ 1 + r := by linarith [gapRatioBound_pos zero_lt_two]
          positivity
        have hlog_eq : (1 + r) * (1 + 16 * R ^ 2 * F₀) / 7 = k₀ * (1 + 16 * R ^ 2 * F₀) := by
          dsimp [k₀]; ring
        have hrhs_eq : rhs R = A * max 1 (Real.log (k₀ * (1 + 16 * R ^ 2 * F₀))) / R +
            Bconst / R := by
          dsimp [rhs, A, Bconst]; rw [hlog_eq]; ring
        rw [hrhs_eq, abs_of_nonneg hA_nonneg]
        have hmul1 : A * max 1 (Real.log (k₀ * (1 + 16 * R ^ 2 * F₀))) / R ≤
            A * (max 1 Mconst / R + 2 * (Real.log R / R)) := by
          calc
            A * max 1 (Real.log (k₀ * (1 + 16 * R ^ 2 * F₀))) / R
                ≤ A * (max 1 Mconst + 2 * Real.log R) / R := by
                  gcongr
            _ = A * (max 1 Mconst / R + 2 * (Real.log R / R)) := by ring
        linarith
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs
      (Eventually.of_forall hnonneg) ?_
    filter_upwards [eventually_ge_atTop R₁] with R hR
    exact (energy_doob_cutoff_le_two hX ha hR₁_a0.le hR₁_two hR).2.2
  · let C_const := gapConductanceConst s *
      (7 * (1 + gapRatioBound s) / (2 - s) + 4 * (1 + gapRatioBound s) ^ (s + 3) / s)
    have hpow_lim : Tendsto (fun R : ℝ ↦ C_const * R ^ (1 - s)) atTop (𝓝 0) := by
      have hcongr : (fun R : ℝ ↦ C_const * R ^ (1 - s)) =
          fun R : ℝ ↦ C_const * R ^ (-(s - 1)) := by
        ext R; rw [show -(s - 1) = 1 - s by ring]
      rw [hcongr]
      simpa only [mul_zero] using tendsto_const_nhds.mul (tendsto_rpow_neg_atTop (sub_pos.mpr hs1))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow_lim
      (Eventually.of_forall hnonneg) ?_
    filter_upwards [eventually_ge_atTop R₁] with R hR
    exact (energy_doob_cutoff_le_lt_two hs1 hs_lt hX ha hR₁_a0.le hR₁_two hR).2.2

/-! ### Main Theorem (`thm:main`) and Converse -/

/-- Recurrence of both the gap network $c$ and its Doob transform $c^*$ for $1 < s \le 2$. -/
theorem isRecurrentWalk_gapNetwork {s : ℝ} {X : Set ℝ} {a : ℤ → ℝ}
    (hs1 : 1 < s) (hs2 : s ≤ 2) (hX : IsSEquilibrium s X) (ha : IsIncreasingEnumeration X a) :
    IsRecurrentWalk (gapConductance s a) ∧
      IsRecurrentWalk (doobNetwork (gapConductance s a) (gapSeq a)) := by
  have hc := gapNetwork_isNetwork hs1 hX ha
  have hpos := gapSeq_pos ha.strictMono
  have hh := isNetworkHarmonic_gapSeq hs1 hX ha
  have : Kernel.IsIrreducible Measure.count (networkKernel (gapConductance s a)) :=
    gapNetwork_isIrreducible hs1 hX ha
  have : Kernel.IsIrreducible Measure.count
      (networkKernel (doobNetwork (gapConductance s a) (gapSeq a))) :=
    isIrreducible_doobNetwork hc hpos hh
  have hdoob := isNetwork_doobNetwork hc hpos hh
  have hrec_star : IsRecurrentWalk (doobNetwork (gapConductance s a) (gapSeq a)) := by
    refine isRecurrentWalk_of_forall_pos_exists_energyReal_lt hdoob 0 fun ε hε ↦ ?_
    obtain ⟨R₁, hR₁_a0, _⟩ := exists_two_points_radius ha
    obtain ⟨R₂, hR₂⟩ := (Metric.tendsto_atTop.mp (tendsto_energy_doob_cutoff_zero hs1 hs2 hX ha)
      ε hε)
    let R := max R₁ R₂
    have hR₁_pos : 0 < R₁ := (abs_nonneg (a 0)).trans_lt hR₁_a0
    have hR_pos : 0 < R := hR₁_pos.trans_le (le_max_left R₁ R₂)
    refine ⟨cutoffSeq a R,
      cutoffSeq_finite_support_of_locallyFinite hX.locallyFinite ha hR_pos,
      cutoffSeq_zero_eq_one hR_pos (hR₁_a0.le.trans (le_max_left R₁ R₂)), ?_⟩
    have hlt := hR₂ R (le_max_right R₁ R₂)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (networkEnergyReal_nonneg hdoob _)] at hlt
    exact hlt
  exact ⟨(isRecurrentWalk_doobNetwork_iff hc hpos hh).mp hrec_star, hrec_star⟩

/-- For every $s$-equilibrium with $1 < s \le 2$, the inverse consecutive gaps satisfy
$(g_n)^{-1} = (g_0)^{-1}$ for all $n \in \mathbb{Z}$. -/
theorem one_div_gapSeq_eq_const_of_isSEquilibrium {s : ℝ} {X : Set ℝ} {a : ℤ → ℝ}
    (hs1 : 1 < s) (hs2 : s ≤ 2) (hX : IsSEquilibrium s X) (ha : IsIncreasingEnumeration X a)
    (n : ℤ) :
    (gapSeq a n)⁻¹ = (gapSeq a 0)⁻¹ := by
  have hc := gapNetwork_isNetwork hs1 hX ha
  have hpos := gapSeq_pos ha.strictMono
  have hh := isNetworkHarmonic_gapSeq hs1 hX ha
  have : Kernel.IsIrreducible Measure.count (networkKernel (gapConductance s a)) :=
    gapNetwork_isIrreducible hs1 hX ha
  have : Kernel.IsIrreducible Measure.count
      (networkKernel (doobNetwork (gapConductance s a) (gapSeq a))) :=
    isIrreducible_doobNetwork hc hpos hh
  have hdoob := isNetwork_doobNetwork hc hpos hh
  have hrec_star := (isRecurrentWalk_gapNetwork hs1 hs2 hX ha).2
  have hinv_harm : IsNetworkHarmonic (doobNetwork (gapConductance s a) (gapSeq a))
      (fun k ↦ 1 / gapSeq a k) := isNetworkHarmonic_inv_doobNetwork hc hpos hh
  have hinv_pos : ∀ k : ℤ, 0 < 1 / gapSeq a k := fun k ↦ one_div_pos.mpr (hpos k)
  simpa only [one_div] using eq_of_isRecurrentWalk_of_isNetworkHarmonic hdoob hrec_star
    hinv_harm hinv_pos n 0

/-- All consecutive gaps of an $s$-equilibrium ($1 < s \le 2$) are equal. -/
theorem gapSeq_eq_const_of_isSEquilibrium {s : ℝ} {X : Set ℝ} {a : ℤ → ℝ}
    (hs1 : 1 < s) (hs2 : s ≤ 2) (hX : IsSEquilibrium s X) (ha : IsIncreasingEnumeration X a)
    (n : ℤ) :
    gapSeq a n = gapSeq a 0 :=
  inv_injective (one_div_gapSeq_eq_const_of_isSEquilibrium hs1 hs2 hX ha n)

/-- For $1 < s \le 2$, the increasing enumeration $(a_n)_{n \in \mathbb{Z}}$ of every
$s$-equilibrium satisfies $a_n = \alpha n + \beta$ for all $n \in \mathbb{Z}$, with
$\alpha = a_1 - a_0 > 0$ and $\beta = a_0$. -/
theorem increasing_enumeration_arithmetic_progression_of_isSEquilibrium
    {s : ℝ} {X : Set ℝ} {a : ℤ → ℝ} (hs1 : 1 < s) (hs2 : s ≤ 2)
    (hX : IsSEquilibrium s X) (ha : IsIncreasingEnumeration X a) :
    ∃ α > 0, ∃ β : ℝ, ∀ n : ℤ, a n = α * n + β := by
  refine ⟨gapSeq a 0, gapSeq_pos ha.strictMono 0, a 0, fun n ↦ ?_⟩
  have hstep : ∀ k : ℤ, a (k + 1) = a k + gapSeq a 0 := fun k ↦ by
    have hg := gapSeq_eq_const_of_isSEquilibrium hs1 hs2 hX ha k
    rw [gapSeq_apply] at hg; linarith
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih => rw [hstep k, ih]; push_cast; ring
  | pred k ih =>
    have hk := hstep (-(k : ℤ) - 1)
    rw [show -(k : ℤ) - 1 + 1 = -(k : ℤ) by omega] at hk
    push_cast at ih ⊢; linarith

/-- Every $s$-equilibrium $X \subseteq \mathbb{R}$ with $1 < s \le 2$ is an arithmetic progression
$\{\alpha n + \beta : n \in \mathbb{Z}\}$ for some $\alpha > 0$ and $\beta \in \mathbb{R}$. -/
theorem arithmetic_progression_of_isSEquilibrium {s : ℝ} {X : Set ℝ}
    (hs1 : 1 < s) (hs2 : s ≤ 2) (hX : IsSEquilibrium s X) :
    ∃ α > 0, ∃ β : ℝ, X = Set.range (fun n : ℤ ↦ α * n + β) := by
  obtain ⟨a, ha, -, -⟩ := hX.exists_increasing_enumeration
  obtain ⟨α, hα, β, ha_eq⟩ :=
    increasing_enumeration_arithmetic_progression_of_isSEquilibrium hs1 hs2 hX ha
  refine ⟨α, hα, β, ?_⟩
  rw [← ha.range_eq]
  ext x
  simp only [Set.mem_range, ha_eq]

private noncomputable def shiftEquivDiff {α β : ℝ} (hα : 0 < α) (m : ℤ) :
    {k : ℤ // k ≠ 0} ≃ ↑((Set.range fun n : ℤ ↦ α * n + β) \ {α * m + β}) :=
  let a : ℤ → ℝ := fun n ↦ α * n + β
  have ha_inj : Function.Injective a := fun i j hij ↦ by
    have h1 : (i : ℝ) = (j : ℝ) := by dsimp only [a] at hij; nlinarith
    exact Int.cast_injective h1
  { toFun := fun k ↦ ⟨a (m + k.1), Set.mem_range_self _, fun h ↦ by
      have h1 : a (m + k.1) = a m := Set.mem_singleton_iff.mp h
      have h2 := ha_inj h1
      exact k.2 (by omega)⟩
    invFun := fun y ↦
      ⟨(Set.mem_range.mp y.2.1).choose - m, fun h ↦ y.2.2 (Set.mem_singleton_iff.mpr (by
        have hn := (Set.mem_range.mp y.2.1).choose_spec
        have hnm : (Set.mem_range.mp y.2.1).choose = m := sub_eq_zero.mp h
        change a (Set.mem_range.mp y.2.1).choose = (y : ℝ) at hn
        rw [← hn, hnm]))⟩
    left_inv := fun k ↦ Subtype.ext (by
      have h1 : a (Set.mem_range.mp (Set.mem_range_self (m + k.1))).choose = a (m + k.1) :=
        (Set.mem_range.mp (Set.mem_range_self (m + k.1))).choose_spec
      have h2 := ha_inj h1
      dsimp only
      omega)
    right_inv := fun y ↦ Subtype.ext (by
      have hn := (Set.mem_range.mp y.2.1).choose_spec
      dsimp only
      rw [show m + ((Set.mem_range.mp y.2.1).choose - m) =
        (Set.mem_range.mp y.2.1).choose by omega]
      exact hn) }

/-- Every arithmetic progression $\{\alpha n + \beta : n \in \mathbb{Z}\}$ with $\alpha > 0$ and
$\beta \in \mathbb{R}$ is an $s$-equilibrium for every $s > 1$. -/
theorem isSEquilibrium_arithmetic_progression {s α β : ℝ} (hs : 1 < s) (hα : 0 < α) :
    IsSEquilibrium s (Set.range fun n : ℤ ↦ α * n + β) := by
  let a : ℤ → ℝ := fun n ↦ α * n + β
  have ha_mono : StrictMono a := fun m n hmn ↦ by
    dsimp [a]; have : (m : ℝ) < (n : ℝ) := Int.cast_lt.mpr hmn; nlinarith
  have ha_inj : Function.Injective a := ha_mono.injective
  refine ⟨⟨a 0, Set.mem_range_self 0, a 1, Set.mem_range_self 1, ha_inj.ne zero_ne_one⟩,
    ?_, ?_, ?_⟩
  · intro u v
    have hfin : ({n : ℤ | α * n + β ∈ Set.Icc u v}).Finite := by
      refine (Finset.finite_toSet (Finset.Icc (Int.floor ((u - β) / α))
        (Int.ceil ((v - β) / α)))).subset fun n hn ↦ ?_
      rw [Finset.mem_coe, Finset.mem_Icc]
      rw [Set.mem_ofPred_eq, Set.mem_Icc] at hn
      exact ⟨Int.floor_le_iff.mpr ((div_lt_iff₀ hα).mpr (by
          have : (u - β) ≤ (n : ℝ) * α := by linarith [hn.1]
          linarith)),
        Int.le_ceil_iff.mpr ((lt_div_iff₀ hα).mpr (by
          have : (n : ℝ) * α ≤ (v - β) := by linarith [hn.2]
          linarith))⟩
    have himg : Set.range a ∩ Set.Icc u v ⊆ a '' {n : ℤ | α * n + β ∈ Set.Icc u v} := by
      rintro _ ⟨⟨n, rfl⟩, hn⟩; exact ⟨n, hn, rfl⟩
    exact (hfin.image a).subset himg
  · intro x hx
    obtain ⟨m, rfl⟩ := Set.mem_range.mp hx
    let e := shiftEquivDiff (β := β) hα m
    rw [← e.summable_iff]
    have hcongr : ((fun y : ↑((Set.range fun n : ℤ ↦ α * n + β) \ {α * m + β}) ↦
          |(y : ℝ) - (α * m + β)| ^ (-s)) ∘ e) =
        fun k : {k : ℤ // k ≠ 0} ↦ α ^ (-s) * |(k.1 : ℝ)| ^ (-s) := by
      ext k
      have hdiff : (e k : ℝ) - (α * m + β) = α * (k.1 : ℝ) := by
        change (α * ((m + k.1 : ℤ) : ℝ) + β) - (α * (m : ℝ) + β) = α * (k.1 : ℝ)
        push_cast; ring
      change |(e k : ℝ) - (α * m + β)| ^ (-s) = _
      rw [hdiff, abs_mul, abs_of_pos hα, Real.mul_rpow hα.le (abs_nonneg _)]
    rw [hcongr]
    have hsum_int : Summable fun k : ℤ ↦ |(k : ℝ)| ^ (-s) := by
      simpa only [← Real.rpow_neg (abs_nonneg _)] using
        (Real.summable_abs_int_rpow hs)
    exact (hsum_int.subtype _).mul_left (α ^ (-s))
  · intro x hx
    obtain ⟨m, rfl⟩ := Set.mem_range.mp hx
    let e := shiftEquivDiff (β := β) hα m
    rw [← e.tsum_eq]
    let negInv : {k : ℤ // k ≠ 0} ≃ {k : ℤ // k ≠ 0} :=
      { toFun := fun k ↦ ⟨-k.1, neg_ne_zero.mpr k.2⟩
        invFun := fun k ↦ ⟨-k.1, neg_ne_zero.mpr k.2⟩
        left_inv := fun k ↦ Subtype.ext (neg_neg _)
        right_inv := fun k ↦ Subtype.ext (neg_neg _) }
    let φ : {k : ℤ // k ≠ 0} → ℝ := fun k ↦
      Real.sign ((e k : ℝ) - (α * m + β)) * |(e k : ℝ) - (α * m + β)| ^ (-s)
    have hodd : ∀ k : {k : ℤ // k ≠ 0}, φ (negInv k) = -φ k := fun k ↦ by
      have h1 : (e (negInv k) : ℝ) - (α * m + β) = -((e k : ℝ) - (α * m + β)) := by
        change (α * ((m + -k.1 : ℤ) : ℝ) + β) - (α * (m : ℝ) + β) =
          -((α * ((m + k.1 : ℤ) : ℝ) + β) - (α * (m : ℝ) + β))
        push_cast; ring
      simp only [φ, h1, Real.sign_neg, abs_neg, neg_mul]
    have heq_neg : ∑' k, φ k = -∑' k, φ k := by
      calc
        ∑' k, φ k = ∑' k, φ (negInv k) := (negInv.tsum_eq φ).symm
        _ = ∑' k, -φ k := tsum_congr hodd
        _ = -∑' k, φ k := tsum_neg
    linarith

/-- For $1 < s \le 2$, a subset $X \subseteq \mathbb{R}$ is an $s$-equilibrium if and only if
$X = \{\alpha n + \beta : n \in \mathbb{Z}\}$ for some $\alpha > 0$ and $\beta \in \mathbb{R}$. -/
theorem isSEquilibrium_iff_arithmetic_progression {s : ℝ} {X : Set ℝ}
    (hs1 : 1 < s) (hs2 : s ≤ 2) :
    IsSEquilibrium s X ↔ ∃ α > 0, ∃ β : ℝ, X = Set.range (fun n : ℤ ↦ α * n + β) :=
  ⟨fun hX ↦ arithmetic_progression_of_isSEquilibrium hs1 hs2 hX,
   fun ⟨_, hα, _, hX⟩ ↦ hX ▸ isSEquilibrium_arithmetic_progression hs1 hα⟩

/-- Divergence scope boundary: for $s \le 1$, no arithmetic progression is an $s$-equilibrium
because the total force diverges. -/
theorem arithmetic_progression_not_isSEquilibrium_of_le_one {s α β : ℝ}
    (hs : s ≤ 1) (hα : 0 < α) :
    ¬ IsSEquilibrium s (Set.range fun n : ℤ ↦ α * n + β) := by
  intro hX
  have hsum := hX.summable_total_force (Set.mem_range_self (0 : ℤ))
  let toPos : ℕ → ↑((Set.range fun n : ℤ ↦ α * n + β) \ {α * (0 : ℤ) + β}) := fun k ↦
    ⟨α * ((k + 1 : ℕ) : ℤ) + β, Set.mem_range_self _, fun h ↦ by
      have h1 : α * (((k + 1 : ℕ) : ℤ) : ℝ) + β = α * (0 : ℝ) + β := by
        simpa using Set.mem_singleton_iff.mp h
      have h2 : (((k + 1 : ℕ) : ℤ) : ℝ) = 0 := by nlinarith
      have h3 : (k + 1 : ℕ) = 0 := by exact_mod_cast h2
      omega⟩
  have hinj : Function.Injective toPos := fun i j hij ↦ by
    have h1 : α * (((i + 1 : ℕ) : ℤ) : ℝ) + β = α * (((j + 1 : ℕ) : ℤ) : ℝ) + β :=
      congrArg Subtype.val hij
    have h2 : (((i + 1 : ℕ) : ℤ) : ℝ) = (((j + 1 : ℕ) : ℤ) : ℝ) := by nlinarith
    have h3 : (i + 1 : ℕ) = (j + 1 : ℕ) := by exact_mod_cast h2
    omega
  have hsum_nat := hsum.comp_injective hinj
  have hcongr : ((fun y : ↑((Set.range fun n : ℤ ↦ α * n + β) \ {α * (0 : ℤ) + β}) ↦
        |(y : ℝ) - (α * ((0 : ℤ) : ℝ) + β)| ^ (-s)) ∘ toPos) =
      fun k : ℕ ↦ α ^ (-s) * ((k + 1 : ℕ) : ℝ) ^ (-s) := by
    ext k
    have hd : (toPos k : ℝ) - (α * ((0 : ℤ) : ℝ) + β) = α * ((k + 1 : ℕ) : ℝ) := by
      dsimp only [toPos]; push_cast; ring
    change |(toPos k : ℝ) - (α * ((0 : ℤ) : ℝ) + β)| ^ (-s) = _
    rw [hd, abs_mul, abs_of_pos hα, abs_of_nonneg (Nat.cast_nonneg _),
      Real.mul_rpow hα.le (Nat.cast_nonneg _)]
  rw [hcongr] at hsum_nat
  have hsum_k : Summable fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ (-s) := by
    have h1 := hsum_nat.mul_left (α ^ s)
    simpa only [← mul_assoc, ← Real.rpow_add hα, add_neg_cancel, Real.rpow_zero, one_mul] using h1
  have hsum_shifted : Summable fun k : ℕ ↦ (k : ℝ) ^ (-s) :=
    (summable_nat_add_iff 1).mp hsum_k
  rw [Real.summable_nat_rpow] at hsum_shifted
  linarith

end Papers.arxiv_2610_06944

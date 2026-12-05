module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Snellman, "Hilbert functions over the
   exterior algebra and f-vectors in higher rank II: Generalizing Linusson's count to sumsets of
   f-vectors", arXiv:2610.14985, https://arxiv.org/abs/2610.14985. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_14985.Basic
public import Mathlib.Data.Int.Interval

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith

/-!
# Shift Invariance, Alexander Duality, Joint Distribution, and the Water-Filling Inverse

This module establishes the purely combinatorial results of Jan Snellman's paper
*"Hilbert functions over the exterior algebra and $f$-vectors in higher rank II: Generalizing
Linusson's count to sumsets of $f$-vectors"* (`arXiv:2610.14985`):

1. Global shift invariance of $\mathrm{FF}^{(p)}(n; \boldsymbol{d})$ and
   $\mathrm{FF}_{\mathrm{pr}}^{(p)}(n; \boldsymbol{d})$ (`rem-shift-only-gaps`).
2. Alexander duality on order ideals, the binomial box $\mathcal{B}_n$, and $\mathcal{F}_n$,
   conjugating $\mathrm{top}$ and $\mathrm{indeg}$ (`lem-alexander`).
3. Identification of $A_n^{(p)}[\tau][\rho]$ as $E^p(\tau, \rho - 1) - E^p(\tau - 1, \rho - 1)$
   and its column/row marginals (`lem-joint`, `eq:Ap`, `eq:colsum-is-E`).
4. Persymmetry of $A_n$ about its antidiagonal (`cor-persymmetry`).
5. Proper counts via Alexander duality ($|S_n| = F^n(n - 2)$ for $n \ge 1$, sharp at $n = 0$)
   and Linusson counts (`prop-fnn2`, `rem-fnn2-sharp`, `obs-fnn2`, `eq:card-Snp`).
6. Structural entries of $A_n^{(p)}$ and $A_n$ (`lem-A-structure`).
7. Gap-reversal symmetry on chained tuples (`rem-gap-reversal`) and the explicit water-filling
   left inverse $\Phi_{\boldsymbol{d}}$ of $\Sigma_{\boldsymbol{d}}$ with gap-reversal
   equivariance (`lem-explicit-inverse`).

## Main declarations

- `FFSetGen_shift_eq_image`, `FFProperGen_shift_eq_image`, `shift_card_FFSetGen`,
  `shift_card_FFProperGen`: global shift invariance.
- `dualOrderIdeal_involutive`, `faceCount_dualOrderIdeal`, `fVec_dualOrderIdeal`,
  `dualBoxMap_mem_FSet`, `dualBoxMap_mem_binomialBox`, `dualBoxMap_involutive`,
  `dualBoxMap_lt_choose_iff`, `dualBoxMap_pos_iff`, `indegStat_dualBoxMap`, `topStat_dualBoxMap`:
  Alexander duality and statistic conjugation.
- `jointDistGen_eq_sub_linussonE`, `jointDist_eq_sub_linussonE`,
  `sum_jointDistGen_tau_eq_linussonE`, `sum_jointDistGen_rho_eq_card`: joint distribution.
- `jointDist_persymmetry`: antidiagonal symmetry of $A_n$.
- `card_SProper_eq_linussonF`, `card_SProper_zero_ne_linussonF`,
  `card_SProperGen_eq_sub_linussonF`, `card_SProper_eq_sub_linussonF`,
  `card_SProperGen_eq_sum_linussonE`: proper counts.
- `jointDistGen_superdiag`, `jointDist_superdiag`, `jointDistGen_diag`, `jointDist_diag`,
  `jointDistGen_neg_one`, `jointDist_neg_one`, `jointDistGen_zero`, `jointDist_zero_zero`:
  structural entries of $A_n^{(p)}$ and $A_n$.
- `reflectShifts`, `gapReversalMap`, `card_CTSet_reflectShifts`: gap-reversal symmetry.
- `binomZ`, `waterFillQ`, `waterFillPhi`, `waterFillPhi_sumsetMap_of_isChained`,
  `sumsetMap_injOn_CTSetGen`, `card_CTSetGen_le_card_FFSetGen`, `sumDual`,
  `waterFillPhi_sumDual_eq`, `waterFillPhi_sumDual`: water-filling inverse and equivariance.

## Source correspondence

- Compiled TeX: `exterior-convex_article2_arxiv.tex`
  (`arXiv:2610.14985`).
- : `FFSetGen_shift_eq_image`, `FFProperGen_shift_eq_image`,
  `shift_card_FFSetGen`, `shift_card_FFProperGen`.
-  (`eq:alexander-f`, `eq:alexander-indeg`, `eq:alexander-top`,
  `eq:D-below`, `eq:D-above`, `eq:D-involution`): `dualOrderIdeal_involutive`,
  `faceCount_dualOrderIdeal`, `fVec_dualOrderIdeal`, `dualBoxMap_mem_FSet`,
  `dualBoxMap_mem_binomialBox`, `dualBoxMap_involutive`, `dualBoxMap_lt_choose_iff`,
  `dualBoxMap_pos_iff`, `indegStat_dualBoxMap`, `topStat_dualBoxMap`.
- , , :
  `jointDistGen_eq_sub_linussonE`, `jointDist_eq_sub_linussonE`,
  `sum_jointDistGen_tau_eq_linussonE`, `sum_jointDistGen_rho_eq_card`.
- : `jointDist_persymmetry`.
- , , , :
  `card_SProper_eq_linussonF`, `card_SProper_zero_ne_linussonF`,
  `card_SProperGen_eq_sub_linussonF`, `card_SProper_eq_sub_linussonF`,
  `card_SProperGen_eq_sum_linussonE`.
- : `jointDistGen_superdiag`, `jointDist_superdiag`, `jointDistGen_diag`,
  `jointDist_diag`, `jointDistGen_neg_one`, `jointDist_neg_one`, `jointDistGen_zero`,
  `jointDist_zero_zero`.
- : `reflectShifts`, `gapReversalMap`, `card_CTSet_reflectShifts`.
-  (`eq:def-Q`, `eq:water-filling`, `eq:water-filling-component`):
  `waterFillQ`, `waterFillPhi`, `waterFillPhi_sumsetMap_of_isChained`, `sumsetMap_injOn_CTSetGen`,
  `sumDual`, `waterFillPhi_sumDual_eq`, `waterFillPhi_sumDual`.
-/

public section

namespace Papers.arxiv_2610_14985

/-! ### Global Shift Invariance (`rem-shift-only-gaps`) -/

/-- Adding a constant `c` to every component of `d` composes `sumsetMap d` with `shift c`. -/
lemma sumsetMap_add_const {r : ℕ} (d : Fin r → ℤ) (c : ℤ) (t : Fin r → (ℤ →₀ ℤ)) :
    sumsetMap (fun i ↦ d i + c) t = shift c (sumsetMap d t) := by
  ext j; simp only [sumsetMap_apply, shift_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by congr 1; omega

/-- Shifting `d` by `c` maps `FFSetGen n p d` onto `FFSetGen n p (d + c)` via `shift c`
(`rem-shift-only-gaps`). -/
lemma FFSetGen_shift_eq_image (n p r : ℕ) (d : Fin r → ℤ) (c : ℤ) :
    FFSetGen n p (fun i ↦ d i + c) = (FFSetGen n p d).image (shift c) := by
  ext x; simp only [mem_FFSetGen_iff, Finset.mem_image]
  exact ⟨fun ⟨t, ht, h⟩ ↦ ⟨sumsetMap d t, ⟨t, ht, rfl⟩, h ▸ (sumsetMap_add_const d c t).symm⟩,
    fun ⟨_, ⟨t, ht, rfl⟩, h⟩ ↦ ⟨t, ht, h ▸ sumsetMap_add_const d c t⟩⟩

/-- Shifting `d` by `c` maps `FFProperGen n p d` onto `FFProperGen n p (d + c)` via `shift c`
(`rem-shift-only-gaps`). -/
lemma FFProperGen_shift_eq_image (n p r : ℕ) (d : Fin r → ℤ) (c : ℤ) :
    FFProperGen n p (fun i ↦ d i + c) = (FFProperGen n p d).image (shift c) := by
  ext x; simp only [mem_FFProperGen_iff, Finset.mem_image]
  exact ⟨fun ⟨t, ht, h⟩ ↦ ⟨sumsetMap d t, ⟨t, ht, rfl⟩, h ▸ (sumsetMap_add_const d c t).symm⟩,
    fun ⟨_, ⟨t, ht, rfl⟩, h⟩ ↦ ⟨t, ht, h ▸ sumsetMap_add_const d c t⟩⟩

/-- Global shift invariance of $|\mathrm{FF}^{(p)}(n; \boldsymbol{d})|$ (`rem-shift-only-gaps`). -/
theorem shift_card_FFSetGen (n p r : ℕ) (d : Fin r → ℤ) (c : ℤ) :
    (FFSetGen n p (fun i ↦ d i + c)).card = (FFSetGen n p d).card := by
  rw [FFSetGen_shift_eq_image, Finset.card_image_of_injective _ (shift c).injective]

/-- Global shift invariance of $|\mathrm{FF}_{\mathrm{pr}}^{(p)}(n; \boldsymbol{d})|$
(`rem-shift-only-gaps`). -/
theorem shift_card_FFProperGen (n p r : ℕ) (d : Fin r → ℤ) (c : ℤ) :
    (FFProperGen n p (fun i ↦ d i + c)).card = (FFProperGen n p d).card := by
  rw [FFProperGen_shift_eq_image, Finset.card_image_of_injective _ (shift c).injective]

/-! ### Alexander Duality on Order Ideals and the Binomial Box (`lem-alexander`) -/

/-- Alexander duality on order ideals is an involution (`lem-alexander`). -/
theorem dualOrderIdeal_involutive {n : ℕ} (Δ : LowerSet (Finset (Fin n))) :
    dualOrderIdeal (dualOrderIdeal Δ) = Δ := by
  ext σ; simp [mem_dualOrderIdeal_iff]

/-- Face counts of the Alexander dual: $f_j(\Delta^\vee) = \binom{n}{j} - f_{n - j}(\Delta)$
(`eq:alexander-f`). -/
theorem faceCount_dualOrderIdeal {n : ℕ} (Δ : LowerSet (Finset (Fin n))) {j : ℕ} (hj : j ≤ n) :
    (dualOrderIdeal Δ).faceCount j = n.choose j - Δ.faceCount (n - j) := by
  classical
  let U : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard j
  have hU_card : U.card = n.choose j := by simp [U, Finset.card_powersetCard]
  have hdual : (dualOrderIdeal Δ).facesOfCard j = U.filter (fun σ ↦ ¬(σᶜ ∈ Δ)) := by
    ext σ; simp only [LowerSet.mem_facesOfCard, mem_dualOrderIdeal_iff, Finset.mem_filter,
      Finset.mem_powersetCard, Finset.subset_univ, true_and, U]; tauto
  have hcomp : (U.filter (fun σ ↦ σᶜ ∈ Δ)).card = Δ.faceCount (n - j) := by
    rw [LowerSet.faceCount_def]
    refine Finset.card_bij (fun σ _ ↦ σᶜ) ?_ (fun _ _ _ _ h ↦ compl_injective h) ?_
    · intro σ hσ; rw [Finset.mem_filter, Finset.mem_powersetCard] at hσ
      rw [LowerSet.mem_facesOfCard, Finset.card_compl, Fintype.card_fin]
      exact ⟨hσ.2, by rw [hσ.1.2]⟩
    · intro τ hτ; rw [LowerSet.mem_facesOfCard] at hτ
      refine ⟨τᶜ, ?_, compl_compl τ⟩
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.subset_univ _, ?_⟩, by simpa using hτ.1⟩
      rw [Finset.card_compl, Fintype.card_fin, hτ.2]; omega
  have hsplit := Finset.card_filter_add_card_filter_not (s := U) (p := fun σ ↦ σᶜ ∈ Δ)
  rw [LowerSet.faceCount_def, hdual]; omega

/-- The $f$-vector of $\Delta^\vee$ equals $D_n(\mathrm{fVec}\,\Delta)$ (`lem-alexander`). -/
theorem fVec_dualOrderIdeal {n : ℕ} (Δ : LowerSet (Finset (Fin n))) :
    fVec (dualOrderIdeal Δ) = dualBoxMap n (fVec Δ) := by
  ext j
  by_cases hj : 0 ≤ j ∧ j ≤ (n : ℤ)
  · set k : ℕ := j.toNat
    have hk_eq : (k : ℤ) = j := Int.toNat_of_nonneg hj.1
    have hkn : k ≤ n := by omega
    rw [← hk_eq, fVec_apply_natCast, dualBoxMap_apply_natCast hkn, fVec_apply_natCast,
      faceCount_dualOrderIdeal Δ hkn]
    have hle : Δ.faceCount (n - k) ≤ n.choose k := by
      have h1 := fVec_le_choose Δ (n - k)
      rw [fVec_apply_natCast, Nat.choose_symm hkn] at h1; exact_mod_cast h1
    exact Nat.cast_sub hle
  · have hout : j < 0 ∨ (n : ℤ) < j := by omega
    rw [dualBoxMap_apply_of_outside n (fVec Δ) hout]
    rcases hout with hneg | hgt
    · exact fVec_apply_of_neg _ hneg
    · exact fVec_apply_of_gt _ hgt

/-- $D_n$ maps $\mathcal{F}_n$ into itself (`lem-alexander`). -/
theorem dualBoxMap_mem_FSet {n : ℕ} {s : ℤ →₀ ℤ} (hs : s ∈ FSet n) :
    dualBoxMap n s ∈ FSet n := by
  obtain ⟨Δ, rfl⟩ := mem_FSet_iff.mp hs
  exact mem_FSet_iff.mpr ⟨dualOrderIdeal Δ, fVec_dualOrderIdeal Δ⟩

/-- $D_n$ maps the binomial box $\mathcal{B}_n$ into itself (`lem-alexander`). -/
theorem dualBoxMap_mem_binomialBox {n : ℕ} {s : ℤ →₀ ℤ} (hs : IsInBinomialBox n s) :
    IsInBinomialBox n (dualBoxMap n s) := by
  rw [isInBinomialBox_def] at hs ⊢
  refine ⟨fun j hj ↦ dualBoxMap_apply_of_outside n s hj, fun j hj ↦ ?_⟩
  rw [dualBoxMap_apply_natCast hj]
  have h := hs.2 (n - j) (Nat.sub_le n j); rw [Nat.choose_symm hj] at h; omega

/-- $D_n$ is an involution on vectors supported in $\{0, \dots, n\}$ (`eq:D-involution`). -/
theorem dualBoxMap_involutive {n : ℕ} {s : ℤ →₀ ℤ}
    (hsupp : ∀ j : ℤ, j < 0 ∨ (n : ℤ) < j → s j = 0) :
    dualBoxMap n (dualBoxMap n s) = s := by
  ext j
  by_cases hj : 0 ≤ j ∧ j ≤ (n : ℤ)
  · set k : ℕ := j.toNat
    have hk_eq : (k : ℤ) = j := Int.toNat_of_nonneg hj.1
    have hkn : k ≤ n := by omega
    rw [← hk_eq, dualBoxMap_apply_natCast hkn, dualBoxMap_apply_natCast (Nat.sub_le n k),
      Nat.sub_sub_self hkn, Nat.choose_symm hkn]; omega
  · have hout : j < 0 ∨ (n : ℤ) < j := by omega
    rw [dualBoxMap_apply_of_outside n _ hout, hsupp j hout]

private lemma dualBoxMap_involutive_of_mem_FSet {n : ℕ} {s : ℤ →₀ ℤ} (hs : s ∈ FSet n) :
    dualBoxMap n (dualBoxMap n s) = s :=
  dualBoxMap_involutive ((isInBinomialBox_def n s).mp (isInBinomialBox_of_mem_FSet hs)).1

/-- Deficiency characterization under $D_n$ (`eq:D-below`). -/
lemma dualBoxMap_lt_choose_iff {n j : ℕ} (hj : j ≤ n) (s : ℤ →₀ ℤ) :
    dualBoxMap n s (j : ℤ) < (n.choose j : ℤ) ↔ 0 < s ((n - j : ℕ) : ℤ) := by
  rw [dualBoxMap_apply_natCast hj]; omega

/-- Positivity characterization under $D_n$ (`eq:D-above`). -/
lemma dualBoxMap_pos_iff {n j : ℕ} (hj : j ≤ n) (s : ℤ →₀ ℤ) :
    0 < dualBoxMap n s (j : ℤ) ↔ s ((n - j : ℕ) : ℤ) < (n.choose (n - j) : ℤ) := by
  rw [dualBoxMap_apply_natCast hj, Nat.choose_symm hj]; omega

/-- Alexander duality conjugates $\mathrm{top}$ to $\mathrm{indeg}$ on $\mathcal{B}_n$
(`eq:alexander-indeg`). -/
theorem indegStat_dualBoxMap {n : ℕ} {s : ℤ →₀ ℤ} (hs : IsInBinomialBox n s) :
    (indegStat n (dualBoxMap n s) : ℤ) = (n : ℤ) - topStat s := by
  have hsupp := ((isInBinomialBox_def n s).mp hs).1
  have hneg := neg_one_le_topStat s
  have htop_le : topStat s ≤ (n : ℤ) :=
    (topStat_le_iff (by omega)).mpr fun j hj _ ↦ (hsupp j (Or.inr hj)).le
  by_cases h1 : topStat s = -1
  · have hzero : ∀ j : ℤ, 0 ≤ j → s j = 0 := fun j hj ↦
      le_antisymm ((topStat_eq_neg_one_iff.mp h1) j hj) (nonneg_of_isInBinomialBox hs j)
    have hind : indegStat n (dualBoxMap n s) = n + 1 :=
      indegStat_eq_succ_iff.mpr fun j hj ↦ by
        rw [dualBoxMap_apply_natCast hj, hzero _ (Nat.cast_nonneg _), sub_zero]
    rw [hind, h1]; omega
  · set t : ℕ := (topStat s).toNat
    have ht_eq : (t : ℤ) = topStat s := Int.toNat_of_nonneg (by omega)
    have htn : t ≤ n := by omega
    have hteq := (topStat_eq_iff (Nat.cast_nonneg t)).mp ht_eq.symm
    have hind : indegStat n (dualBoxMap n s) = n - t := by
      rw [indegStat_eq_iff (Nat.sub_le n t)]
      refine ⟨fun i hi ↦ ?_, ?_⟩
      · rw [dualBoxMap_apply_natCast (by omega : i ≤ n)]
        have := hteq.2 ((n - i : ℕ) : ℤ) (by omega); omega
      · rw [dualBoxMap_lt_choose_iff (Nat.sub_le n t), Nat.sub_sub_self htn]; exact hteq.1
    rw [hind]; omega

/-- Alexander duality conjugates $\mathrm{indeg}$ to $\mathrm{top}$ on $\mathcal{B}_n$
(`eq:alexander-top`). -/
theorem topStat_dualBoxMap {n : ℕ} {s : ℤ →₀ ℤ} (hs : IsInBinomialBox n s) :
    topStat (dualBoxMap n s) = (n : ℤ) - (indegStat n s : ℤ) := by
  have h1 := indegStat_dualBoxMap (dualBoxMap_mem_binomialBox hs)
  rw [dualBoxMap_involutive ((isInBinomialBox_def n s).mp hs).1] at h1; omega

/-! ### Joint Distribution as Differences of Linusson Counts (`lem-joint`, `eq:Ap`) -/

/-- Monotonicity of Linusson's count $E^p(m, k)$ in the face-size bound $m$. -/
lemma linussonE_mono_left {p : ℕ} {m₁ m₂ : ℤ} (h : m₁ ≤ m₂) (k : ℤ) :
    linussonE p m₁ k ≤ linussonE p m₂ k := by
  by_cases hm₁ : -1 ≤ m₁
  · by_cases hk : -1 ≤ k
    · rw [linussonE_of_ge p hm₁ hk, linussonE_of_ge p (hm₁.trans h) hk]
      exact Finset.card_le_card (Finset.filter_subset_filter _ (FSetGenInt_mono_left h))
    · rw [linussonE_def]; simp [hk]
  · rw [linussonE_of_lt_neg_one_left p (by omega)]; exact Nat.zero_le _

/-- Two-parameter joint distribution as a first difference of Linusson's refined counts
(`eq:Ap`, `lem-joint`). -/
theorem jointDistGen_eq_sub_linussonE {n p : ℕ} {τ ρ : ℤ} (hτ1 : -1 ≤ τ) (hτ2 : τ ≤ (n : ℤ))
    (hρ : 0 ≤ ρ) :
    jointDistGen n p τ ρ = linussonE p τ (ρ - 1) - linussonE p (τ - 1) (ρ - 1) := by
  have hρ1 : -1 ≤ ρ - 1 := by omega
  by_cases hτneg : τ = -1
  · subst hτneg
    rw [show (-1 : ℤ) - 1 = -2 by omega, linussonE_neg_two, Nat.sub_zero, jointDistGen_def,
      linussonE_of_ge p le_rfl hρ1]
    congr 1; ext s; simp only [Finset.mem_filter, mem_FSetGen_iff, mem_FSetGenInt_iff]
    refine ⟨fun ⟨⟨hs, _⟩, htop, hind⟩ ↦
      ⟨⟨hs, (topStat_le_iff_of_mem_FSet hs le_rfl).mp htop.le⟩, by omega⟩,
      fun ⟨⟨hs, hlt⟩, hind⟩ ↦ ?_⟩
    have hle := (topStat_le_iff_of_mem_FSet hs le_rfl).mpr hlt
    have hge := neg_one_le_topStat s
    exact ⟨⟨hs, fun j hj ↦ hlt j (by omega)⟩, le_antisymm hle hge, by omega⟩
  · have hτ0 : -1 ≤ τ - 1 := by omega
    rw [jointDistGen_def, linussonE_of_ge p hτ1 hρ1, linussonE_of_ge p hτ0 hρ1]
    set A := (FSetGenInt τ p).filter (fun s ↦ (indegStat p s : ℤ) = ρ - 1 + 1)
    set B := (FSetGenInt (τ - 1) p).filter (fun s ↦ (indegStat p s : ℤ) = ρ - 1 + 1)
    have hBA : B ⊆ A := Finset.filter_subset_filter _ (FSetGenInt_mono_left (by omega))
    have hdiff : A \ B = (FSetGen n p).filter
        (fun s ↦ topStat s = τ ∧ (indegStat p s : ℤ) = ρ) := by
      ext s; simp only [A, B, Finset.mem_sdiff, Finset.mem_filter, mem_FSetGenInt_iff,
        mem_FSetGen_iff]
      constructor
      · rintro ⟨⟨⟨hs, hlt⟩, hind⟩, hnot⟩
        have hle := (topStat_le_iff_of_mem_FSet hs hτ1).mpr hlt
        have hgt : ¬(topStat s ≤ τ - 1) := fun h' ↦
          hnot ⟨⟨hs, (topStat_le_iff_of_mem_FSet hs hτ0).mp h'⟩, hind⟩
        exact ⟨⟨hs, fun j hj ↦ hlt j (by omega)⟩, by omega, by omega⟩
      · rintro ⟨⟨hs, _⟩, htop, hind⟩
        refine ⟨⟨⟨hs, (topStat_le_iff_of_mem_FSet hs hτ1).mp htop.le⟩, by omega⟩,
          fun ⟨⟨_, hlt'⟩, _⟩ ↦ ?_⟩
        have := (topStat_le_iff_of_mem_FSet hs hτ0).mpr hlt'; omega
    have hcard := Finset.card_sdiff_add_card_eq_card hBA
    rw [hdiff] at hcard; omega

/-- Untruncated joint distribution as a first difference of Linusson's refined counts
(`lem-joint`). -/
theorem jointDist_eq_sub_linussonE {n : ℕ} {τ ρ : ℤ} (hτ1 : -1 ≤ τ) (hτ2 : τ ≤ (n : ℤ))
    (hρ : 0 ≤ ρ) :
    jointDist n τ ρ = linussonE n τ (ρ - 1) - linussonE n (τ - 1) (ρ - 1) := by
  rw [jointDist_def]; exact jointDistGen_eq_sub_linussonE hτ1 hτ2 hρ

private lemma sum_range_sub_nat {f : ℕ → ℕ} (hmono : ∀ k, f k ≤ f (k + 1)) (h0 : f 0 = 0)
    (m : ℕ) : ∑ k ∈ Finset.range m, (f (k + 1) - f k) = f m := by
  induction m with
  | zero => simp [h0]
  | succ m ih => rw [Finset.sum_range_succ, ih]; have := hmono m; omega

/-- Telescoping column sum of $A_n^{(p)}$ equals Linusson's count $E^p(n, \rho - 1)$
(`eq:colsum-is-E`). -/
theorem sum_jointDistGen_tau_eq_linussonE {n p : ℕ} {ρ : ℤ} (hρ : 0 ≤ ρ) :
    ∑ τ ∈ Finset.Icc (-1 : ℤ) (n : ℤ), jointDistGen n p τ ρ = linussonE p (n : ℤ) (ρ - 1) := by
  let g : ℕ → ℕ := fun k ↦ linussonE p ((k : ℤ) - 2) (ρ - 1)
  have hg_mono : ∀ k, g k ≤ g (k + 1) := fun k ↦ linussonE_mono_left (by omega) (ρ - 1)
  have hg0 : g 0 = 0 := by change linussonE p ((0 : ℕ) - 2) (ρ - 1) = 0; simp
  have hbij : ∑ τ ∈ Finset.Icc (-1 : ℤ) (n : ℤ), jointDistGen n p τ ρ =
      ∑ k ∈ Finset.range (n + 2), (g (k + 1) - g k) := by
    refine Finset.sum_bij (fun τ _ ↦ (τ + 1).toNat)
      (fun τ hτ ↦ by rw [Finset.mem_Icc] at hτ; rw [Finset.mem_range]; omega)
      (fun τ₁ hτ₁ τ₂ hτ₂ _ ↦ by rw [Finset.mem_Icc] at hτ₁ hτ₂; omega)
      (fun k hk ↦ ⟨(k : ℤ) - 1,
        Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hk; omega⟩, by omega⟩)
      (fun τ hτ ↦ ?_)
    rw [Finset.mem_Icc] at hτ
    rw [jointDistGen_eq_sub_linussonE hτ.1 hτ.2 hρ]
    dsimp only [g]
    rw [show (((τ + 1).toNat + 1 : ℕ) : ℤ) - 2 = τ by omega,
      show (((τ + 1).toNat : ℕ) : ℤ) - 2 = τ - 1 by omega]
  rw [hbij, sum_range_sub_nat hg_mono hg0 (n + 2)]
  dsimp only [g]; rw [show (((n + 2 : ℕ) : ℤ) - 2) = (n : ℤ) by omega]

/-- Row sum of $A_n^{(p)}$ counts the elements of $\mathcal{F}_n^{(p)}$ with $\mathrm{top} = \tau$
(`def-A`, `def-uT`). -/
theorem sum_jointDistGen_rho_eq_card (n p : ℕ) (τ : ℤ) :
    ∑ ρ ∈ Finset.Icc (0 : ℤ) ((n : ℤ) + 1), jointDistGen n p τ ρ =
      ((FSetGen n p).filter (fun s ↦ topStat s = τ)).card := by
  have hmaps : ∀ s ∈ (FSetGen n p).filter (fun s ↦ topStat s = τ),
      (indegStat p s : ℤ) ∈ Finset.Icc (0 : ℤ) ((n : ℤ) + 1) := fun s hs ↦ by
    have hle := indegStat_le_of_mem_FSetGen (Finset.mem_filter.mp hs).1
    exact Finset.mem_Icc.mpr ⟨Nat.cast_nonneg _, by omega⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  rw [jointDistGen_def]; congr 1; ext s; simp [Finset.mem_filter, and_assoc]

/-! ### Persymmetry of $A_n$ (`cor-persymmetry`) -/

/-- The joint-distribution matrix $A_n$ is persymmetric on all of $\mathbb{Z}^2$:
$A_n[\tau][\rho] = A_n[n - \rho][n - \tau]$ (`cor-persymmetry`). -/
theorem jointDist_persymmetry (n : ℕ) (τ ρ : ℤ) :
    jointDist n τ ρ = jointDist n ((n : ℤ) - ρ) ((n : ℤ) - τ) := by
  rw [jointDist_def, jointDist_def, jointDistGen_def, jointDistGen_def, FSetGen_self]
  refine Finset.card_bij (fun s _ ↦ dualBoxMap n s) ?_ ?_ ?_
  · intro s hs; rw [Finset.mem_filter] at hs ⊢
    have hbox := isInBinomialBox_of_mem_FSet hs.1
    exact ⟨dualBoxMap_mem_FSet hs.1, by rw [topStat_dualBoxMap hbox, hs.2.2],
      by rw [indegStat_dualBoxMap hbox, hs.2.1]⟩
  · intro s₁ hs₁ s₂ hs₂ heq
    have := congrArg (dualBoxMap n) heq
    rwa [dualBoxMap_involutive_of_mem_FSet (Finset.mem_filter.mp hs₁).1,
      dualBoxMap_involutive_of_mem_FSet (Finset.mem_filter.mp hs₂).1] at this
  · intro t ht; rw [Finset.mem_filter] at ht
    have hbox := isInBinomialBox_of_mem_FSet ht.1
    refine ⟨dualBoxMap n t, ?_, dualBoxMap_involutive_of_mem_FSet ht.1⟩
    rw [Finset.mem_filter]
    exact ⟨dualBoxMap_mem_FSet ht.1, by rw [topStat_dualBoxMap hbox, ht.2.2]; omega,
      by rw [indegStat_dualBoxMap hbox, ht.2.1]; omega⟩

/-! ### Proper Counts via Alexander Duality and Linusson Counts (`prop-fnn2`, `eq:card-Snp`) -/

/-- For every $n \ge 1$, Alexander duality gives a bijection $S_n \xrightarrow{\sim}
\{\boldsymbol{g} \in \mathcal{F}_n : \mathrm{top}(\boldsymbol{g}) \le n - 2\}$, whence
$|S_n| = F^n(n - 2)$ (`prop-fnn2`). -/
theorem card_SProper_eq_linussonF {n : ℕ} (hn : 1 ≤ n) :
    (SProper n).card = linussonF n ((n : ℤ) - 2) := by
  rw [linussonF_of_ge_neg_one n (by omega)]
  refine Finset.card_bij (fun s _ ↦ dualBoxMap n s) ?_ ?_ ?_
  · intro s hs; rw [mem_SProper_iff] at hs; rw [mem_FSetGenInt_iff]
    refine ⟨dualBoxMap_mem_FSet hs.1, fun j hj ↦ ?_⟩
    by_cases hgt : (n : ℤ) < j
    · exact dualBoxMap_apply_of_outside n s (Or.inr hgt)
    · rcases (show j = (n : ℤ) ∨ j = ((n - 1 : ℕ) : ℤ) by omega) with rfl | rfl
      · rw [dualBoxMap_apply_natCast le_rfl, Nat.choose_self, Nat.sub_self, Nat.cast_zero, hs.2.1]
        omega
      · rw [dualBoxMap_apply_natCast (Nat.sub_le n 1), Nat.sub_sub_self hn,
          ← Nat.choose_symm (Nat.sub_le n 1), Nat.sub_sub_self hn, Nat.choose_one_right,
          Nat.cast_one, hs.2.2]
        omega
  · intro s₁ hs₁ s₂ hs₂ heq
    have := congrArg (dualBoxMap n) heq
    rwa [dualBoxMap_involutive_of_mem_FSet (mem_SProper_iff.mp hs₁).1,
      dualBoxMap_involutive_of_mem_FSet (mem_SProper_iff.mp hs₂).1] at this
  · intro g hg; rw [mem_FSetGenInt_iff] at hg
    refine ⟨dualBoxMap n g, ?_, dualBoxMap_involutive_of_mem_FSet hg.1⟩
    rw [mem_SProper_iff]
    refine ⟨dualBoxMap_mem_FSet hg.1, ?_, ?_⟩
    · have h0 := dualBoxMap_apply_natCast (Nat.zero_le n) g
      have hgn : g (n : ℤ) = 0 := hg.2 (n : ℤ) (by omega)
      simpa [hgn] using h0
    · have h1 := dualBoxMap_apply_natCast hn g
      have hgn1 : g ((n - 1 : ℕ) : ℤ) = 0 := hg.2 ((n - 1 : ℕ) : ℤ) (by omega)
      simpa [Nat.choose_one_right, hgn1] using h1

/-- Sharpness of $n \ge 1$ in `card_SProper_eq_linussonF`: $|S_0| = 1$ while $F^0(-2) = 0$
(`rem-fnn2-sharp`). -/
theorem card_SProper_zero_ne_linussonF :
    (SProper 0).card = 1 ∧ linussonF 0 (-2) = 0 := by
  refine ⟨?_, linussonF_of_lt_neg_one 0 (by omega)⟩
  let s₀ : ℤ →₀ ℤ := fVec (LowerSet.Iic (∅ : Finset (Fin 0)))
  have heq : SProper 0 = {s₀} := by
    ext s; simp only [mem_SProper_iff, Finset.mem_singleton]
    refine ⟨fun ⟨hs, h0, _⟩ ↦ ?_, fun h ↦ h ▸ ⟨mem_FSet_iff.mpr ⟨LowerSet.Iic ∅, rfl⟩,
      by simp [s₀, fVec_Iic_empty_apply], by simp [s₀, fVec_Iic_empty_apply]⟩⟩
    obtain ⟨Δ, rfl⟩ := mem_FSet_iff.mp hs
    ext j; rw [fVec_Iic_empty_apply]
    by_cases hj : j = 0
    · subst hj; simpa using h0
    · simp only [hj, ↓reduceIte]
      rcases lt_or_gt_of_ne hj with hneg | hpos
      · exact fVec_apply_of_neg Δ hneg
      · exact fVec_apply_of_gt Δ hpos
  rw [heq, Finset.card_singleton]

/-- Monotonicity of Linusson's count $F^p(m)$ in the vertex bound $p$. -/
lemma linussonF_mono_left {p₁ p₂ : ℕ} (h : p₁ ≤ p₂) (m : ℤ) :
    linussonF p₁ m ≤ linussonF p₂ m := by
  by_cases hm : -1 ≤ m
  · rw [linussonF_of_ge_neg_one p₁ hm, linussonF_of_ge_neg_one p₂ hm]
    exact Finset.card_le_card fun s hs ↦
      mem_FSetGenInt_iff.mpr ⟨FSet_mono h (mem_FSetGenInt_iff.mp hs).1,
        (mem_FSetGenInt_iff.mp hs).2⟩
  · rw [linussonF_of_lt_neg_one p₁ (by omega)]; exact Nat.zero_le _

/-- Proper count as the difference of two Linusson counts: $|S_n^{(p)}| = F^p(n) - F^{p-1}(n)$
(`eq:card-Snp`). -/
theorem card_SProperGen_eq_sub_linussonF {n p : ℕ} (hp : 1 ≤ p) :
    (SProperGen n p).card = linussonF p (n : ℤ) - linussonF (p - 1) (n : ℤ) := by
  rw [linussonF_natCast, linussonF_natCast]
  have hsub : FSetGen n (p - 1) ⊆ FSetGen n p := fun s hs ↦
    mem_FSetGen_iff.mpr ⟨FSet_mono (Nat.sub_le p 1) (mem_FSetGen_iff.mp hs).1,
      (mem_FSetGen_iff.mp hs).2⟩
  have hdiff : FSetGen n p \ FSetGen n (p - 1) = SProperGen n p := by
    ext s; rw [Finset.mem_sdiff, mem_SProperGen_iff]
    refine ⟨fun ⟨hsp, hnot⟩ ↦ ?_, fun ⟨hsp, _, h1⟩ ↦ ⟨hsp, fun hmem ↦ by
      have := (mem_FSetGen_iff_exists_faceCount_one_le.mp hmem).2.1; omega⟩⟩
    have hchar := mem_FSetGen_iff_exists_faceCount_one_le.mp hsp
    have h1_eq : s 1 = (p : ℤ) := by
      by_contra hne
      exact hnot (mem_FSetGen_iff_exists_faceCount_one_le.mpr ⟨hchar.1, by omega, hchar.2.2⟩)
    obtain ⟨Δ, hΔ⟩ := mem_FSet_iff.mp (mem_FSetGen_iff.mp hsp).1
    have h0_le : s 0 ≤ 1 := by rw [← hΔ]; simpa using fVec_le_choose Δ 0
    have h0_nn : 0 ≤ s 0 := by rw [← hΔ]; exact fVec_nonneg Δ 0
    have h0_eq : s 0 = 1 := by
      by_contra hne0
      have hΔ0 : Δ.faceCount 0 = 0 := by
        have hcast : s 0 = (Δ.faceCount 0 : ℤ) := by simpa [hΔ] using fVec_apply_natCast Δ 0
        omega
      have hs0 : s = 0 := by rw [← hΔ, LowerSet.faceCount_zero_eq_zero_iff.mp hΔ0, fVec_bot]
      rw [hs0, Finsupp.coe_zero, Pi.zero_apply] at h1_eq; omega
    exact ⟨hsp, h0_eq, h1_eq⟩
  have hcard := Finset.card_sdiff_add_card_eq_card hsub
  rw [hdiff] at hcard; omega

/-- Untruncated proper count as $|S_n| = F^n(n) - F^{n-1}(n - 1)$ for $n \ge 1$ (`obs-fnn2`). -/
theorem card_SProper_eq_sub_linussonF {n : ℕ} (hn : 1 ≤ n) :
    (SProper n).card = linussonF n (n : ℤ) - linussonF (n - 1) ((n - 1 : ℕ) : ℤ) := by
  rw [SProper_def, card_SProperGen_eq_sub_linussonF hn]
  congr 1
  rw [linussonF_natCast, FSetGen_eq_FSet_of_le (Nat.sub_le n 1), ← linussonF_self]

/-- Proper count as a sum of Linusson's refined counts:
$|S_n^{(p)}| = \sum_{k=1}^{n} E^p(n, k)$ (`eq:card-Snp`). -/
theorem card_SProperGen_eq_sum_linussonE {n p : ℕ} (hp : 1 ≤ p) :
    (SProperGen n p).card = ∑ k ∈ Finset.Icc (1 : ℤ) (n : ℤ), linussonE p (n : ℤ) k := by
  have hmaps : ∀ s ∈ SProperGen n p,
      (indegStat p s : ℤ) - 1 ∈ Finset.Icc (1 : ℤ) (n : ℤ) := fun s hs ↦ by
    rw [mem_SProperGen_iff_two_le_indeg hp] at hs
    have hle := indegStat_le_of_mem_FSetGen hs.1
    rw [Finset.mem_Icc]; omega
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk; rw [linussonE_of_ge p (by omega) (by omega)]
  congr 1; ext s; simp only [Finset.mem_filter, mem_SProperGen_iff_two_le_indeg hp, FSetGen_def]
  exact ⟨fun ⟨⟨hs, _⟩, heq⟩ ↦ ⟨hs, by omega⟩, fun ⟨hs, heq⟩ ↦ ⟨⟨hs, by omega⟩, by omega⟩⟩

/-! ### Structural Entries of $A_n^{(p)}$ and $A_n$ (`lem-A-structure`) -/

/-- Superdiagonal entries of $A_n^{(p)}$ equal $1$ for $0 \le j \le n \le p$ (`lem-A-structure`). -/
theorem jointDistGen_superdiag {n p j : ℕ} (hnp : n ≤ p) (hj : j ≤ n) :
    jointDistGen n p (j : ℤ) ((j + 1 : ℕ) : ℤ) = 1 := by
  rw [jointDistGen_def]
  have hjp : j ≤ p := hj.trans hnp
  let s₀ : ℤ →₀ ℤ := fVec (fullSkeleton p j)
  have heq : (FSetGen n p).filter
      (fun s ↦ topStat s = (j : ℤ) ∧ (indegStat p s : ℤ) = ((j + 1 : ℕ) : ℤ)) = {s₀} := by
    ext s; simp only [Finset.mem_filter, Finset.mem_singleton]
    refine ⟨fun ⟨hs, htop, hind⟩ ↦ ?_, fun h ↦ h ▸ ⟨mem_FSetGen_iff.mpr
      ⟨mem_FSet_iff.mpr ⟨fullSkeleton p j, rfl⟩, fun m hm ↦ by
        rw [← Int.toNat_of_nonneg (by omega : 0 ≤ m), fVec_fullSkeleton_apply_natCast]
        simp [show ¬(m.toNat ≤ j) by omega]⟩,
      topStat_fVec_fullSkeleton hjp, by rw [indegStat_fVec_fullSkeleton hjp]⟩⟩
    obtain ⟨Δ, hΔ⟩ := mem_FSet_iff.mp (mem_FSetGen_iff.mp hs).1
    have hind' : j + 1 ≤ indegStat p s := by omega
    ext m
    by_cases hm0 : m < 0
    · rw [← hΔ, fVec_apply_of_neg Δ hm0, fVec_apply_of_neg _ hm0]
    · set k : ℕ := m.toNat
      have hk_eq : (k : ℤ) = m := Int.toNat_of_nonneg (by omega)
      rw [← hk_eq, fVec_fullSkeleton_apply_natCast]
      split_ifs with hkj
      · have hge := (le_indegStat_iff (by omega : j + 1 ≤ p + 1)).mp hind' k (by omega)
        have hle : s (k : ℤ) ≤ (p.choose k : ℤ) := by rw [← hΔ]; exact fVec_le_choose Δ k
        exact le_antisymm hle hge
      · exact (topStat_le_iff_of_mem_FSet (mem_FSetGen_iff.mp hs).1 (by omega)).mp
          htop.le (k : ℤ) (by omega)
  rw [heq, Finset.card_singleton]

/-- Superdiagonal entries of $A_n$: $A_n[j][j+1] = 1$ for $0 \le j \le n$ (`lem-A-structure`). -/
theorem jointDist_superdiag {n j : ℕ} (hj : j ≤ n) :
    jointDist n (j : ℤ) ((j + 1 : ℕ) : ℤ) = 1 := by
  rw [jointDist_def]; exact jointDistGen_superdiag le_rfl hj

/-- Diagonal entries of $A_n^{(p)}$: $A_n^{(p)}[j][j] = \binom{p}{j} - 1$ for $0 \le j \le n \le p$
(`lem-A-structure`). -/
theorem jointDistGen_diag {n p j : ℕ} (hnp : n ≤ p) (hj2 : j ≤ n) :
    jointDistGen n p (j : ℤ) (j : ℤ) = p.choose j - 1 := by
  classical
  have hjp : j ≤ p := hj2.trans hnp
  rw [jointDistGen_def]
  have hbij : ((FSetGen n p).filter
      (fun s ↦ topStat s = (j : ℤ) ∧ (indegStat p s : ℤ) = (j : ℤ))).card =
      (Finset.range (p.choose j - 1)).card := by
    refine Finset.card_bij (fun s _ ↦ (s (j : ℤ)).toNat - 1) ?_ ?_ ?_
    · intro s hs; rw [Finset.mem_filter] at hs
      have hpos := ((topStat_eq_iff (Nat.cast_nonneg j)).mp hs.2.1).1
      have hlt := ((indegStat_eq_iff hjp).mp (by omega : indegStat p s = j)).2
      rw [Finset.mem_range]; omega
    · intro s₁ hs₁ s₂ hs₂ heq; rw [Finset.mem_filter] at hs₁ hs₂
      have hpos₁ := ((topStat_eq_iff (Nat.cast_nonneg j)).mp hs₁.2.1).1
      have hpos₂ := ((topStat_eq_iff (Nat.cast_nonneg j)).mp hs₂.2.1).1
      have hind₁ : indegStat p s₁ = j := by omega
      have hind₂ : indegStat p s₂ = j := by omega
      obtain ⟨Δ₁, hΔ₁⟩ := mem_FSet_iff.mp (mem_FSetGen_iff.mp hs₁.1).1
      obtain ⟨Δ₂, hΔ₂⟩ := mem_FSet_iff.mp (mem_FSetGen_iff.mp hs₂.1).1
      ext m
      by_cases hm0 : m < 0
      · rw [← hΔ₁, ← hΔ₂, fVec_apply_of_neg _ hm0, fVec_apply_of_neg _ hm0]
      · by_cases hlt : m < (j : ℤ)
        · set k : ℕ := m.toNat
          have hk_eq : (k : ℤ) = m := Int.toNat_of_nonneg (by omega)
          have hge₁ := ((indegStat_eq_iff hjp).mp hind₁).1 k (by omega)
          have hge₂ := ((indegStat_eq_iff hjp).mp hind₂).1 k (by omega)
          have hle₁ : s₁ (k : ℤ) ≤ (p.choose k : ℤ) := by rw [← hΔ₁]; exact fVec_le_choose Δ₁ k
          have hle₂ : s₂ (k : ℤ) ≤ (p.choose k : ℤ) := by rw [← hΔ₂]; exact fVec_le_choose Δ₂ k
          rw [← hk_eq]; omega
        · by_cases hmj : m = (j : ℤ)
          · subst hmj; omega
          · rw [(topStat_le_iff_of_mem_FSet (mem_FSetGen_iff.mp hs₁.1).1 (by omega)).mp
                hs₁.2.1.le m (by omega),
              (topStat_le_iff_of_mem_FSet (mem_FSetGen_iff.mp hs₂.1).1 (by omega)).mp
                hs₂.2.1.le m (by omega)]
    · intro m hm; rw [Finset.mem_range] at hm
      let U : Finset (Finset (Fin p)) := (Finset.univ : Finset (Fin p)).powersetCard j
      have hU_card : U.card = p.choose j := by simp [U, Finset.card_powersetCard]
      obtain ⟨A, hAU, hA_card⟩ := Finset.exists_subset_card_eq (show m + 1 ≤ U.card by omega)
      let Δ : LowerSet (Finset (Fin p)) :=
        ⟨{σ : Finset (Fin p) | σ.card < j ∨ σ ∈ A}, by
          rintro σ τ hle (hσ | hσ)
          · exact Or.inl ((Finset.card_le_card hle).trans_lt hσ)
          · by_cases heq' : τ = σ
            · exact Or.inr (heq' ▸ hσ)
            · have hc : σ.card = j := (Finset.mem_powersetCard.mp (hAU hσ)).2
              exact Or.inl (hc ▸ Finset.card_lt_card (lt_of_le_of_ne hle heq'))⟩
      have hfc_lt : ∀ i < j, Δ.faceCount i = p.choose i := fun i hi ↦ by
        rw [LowerSet.faceCount_def]
        have hfaces : Δ.facesOfCard i = (Finset.univ : Finset (Fin p)).powersetCard i := by
          ext σ; simp only [LowerSet.mem_facesOfCard, Finset.mem_powersetCard,
            Finset.subset_univ, true_and]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨Or.inl (h ▸ hi), h⟩⟩
        rw [hfaces, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      have hfc_eq : Δ.faceCount j = m + 1 := by
        rw [LowerSet.faceCount_def]
        have hfaces : Δ.facesOfCard j = A := by
          ext σ; simp only [LowerSet.mem_facesOfCard]
          exact ⟨fun ⟨h, hc⟩ ↦ h.elim (fun hlt ↦ by omega) id,
            fun hσ ↦ ⟨Or.inr hσ, (Finset.mem_powersetCard.mp (hAU hσ)).2⟩⟩
        rw [hfaces, hA_card]
      have hfc_gt : ∀ i, j < i → Δ.faceCount i = 0 := fun i hi ↦ by
        rw [LowerSet.faceCount_def, Finset.card_eq_zero]; ext σ
        simp only [LowerSet.mem_facesOfCard, Finset.notMem_empty, iff_false, not_and]
        rintro (hσ | hσ) hc
        · omega
        · have := (Finset.mem_powersetCard.mp (hAU hσ)).2; omega
      refine ⟨fVec Δ, ?_, by rw [fVec_apply_natCast, hfc_eq]; simp⟩
      rw [Finset.mem_filter, mem_FSetGen_iff]
      refine ⟨⟨mem_FSet_iff.mpr ⟨Δ, rfl⟩, fun k hk ↦ by
        rw [← Int.toNat_of_nonneg (by omega : 0 ≤ k), fVec_apply_natCast,
          hfc_gt k.toNat (by omega), Nat.cast_zero]⟩, ?_, ?_⟩
      · rw [topStat_eq_iff (Nat.cast_nonneg j)]
        exact ⟨by rw [fVec_apply_natCast, hfc_eq]; omega, fun k hk ↦ by
          rw [← Int.toNat_of_nonneg (by omega : 0 ≤ k), fVec_apply_natCast,
            hfc_gt k.toNat (by omega)]; simp⟩
      · have hind : indegStat p (fVec Δ) = j := (indegStat_eq_iff hjp).mpr
          ⟨fun i hi ↦ by rw [fVec_apply_natCast, hfc_lt i hi],
            by rw [fVec_apply_natCast, hfc_eq]; exact_mod_cast (by omega : m + 1 < p.choose j)⟩
        rw [hind]
  rw [hbij, Finset.card_range]

/-- Diagonal entries of $A_n$: $A_n[j][j] = \binom{n}{j} - 1$ for $0 \le j \le n$
(`lem-A-structure`). -/
theorem jointDist_diag {n j : ℕ} (hj2 : j ≤ n) :
    jointDist n (j : ℤ) (j : ℤ) = n.choose j - 1 := by
  rw [jointDist_def]; exact jointDistGen_diag le_rfl hj2

/-- Row $\tau = -1$ of $A_n^{(p)}$ has single entry $1$ at $\rho = 0$ (`lem-A-structure`). -/
theorem jointDistGen_neg_one (n p : ℕ) (ρ : ℤ) :
    jointDistGen n p (-1) ρ = if ρ = 0 then 1 else 0 := by
  rw [jointDistGen_def]
  split_ifs with hρ
  · subst hρ
    have heq : (FSetGen n p).filter
        (fun s ↦ topStat s = -1 ∧ (indegStat p s : ℤ) = 0) = {0} := by
      ext s; simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun ⟨hs, htop, _⟩ ↦ (topStat_eq_neg_one_iff_eq_zero (mem_FSetGen_iff.mp hs).1).mp htop,
        fun h ↦ h ▸ ⟨mem_FSetGen_iff.mpr ⟨mem_FSet_iff.mpr ⟨⊥, fVec_bot p⟩, fun _ _ ↦ rfl⟩,
          topStat_zero, by simp⟩⟩
    rw [heq, Finset.card_singleton]
  · rw [Finset.card_eq_zero]; ext s
    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro hs htop hind
    have hs0 := (topStat_eq_neg_one_iff_eq_zero (mem_FSetGen_iff.mp hs).1).mp htop
    rw [hs0, indegStat_zero, Nat.cast_zero] at hind; exact hρ hind.symm

/-- Row $\tau = -1$ of $A_n$ has single entry $1$ at $\rho = 0$ (`lem-A-structure`). -/
theorem jointDist_neg_one (n : ℕ) (ρ : ℤ) :
    jointDist n (-1) ρ = if ρ = 0 then 1 else 0 := by
  rw [jointDist_def]; exact jointDistGen_neg_one n n ρ

/-- Row $\tau = 0$ of $A_n^{(p)}$ has single entry $1$ at $\rho = 1$ (`lem-A-structure`). -/
theorem jointDistGen_zero (n p : ℕ) (ρ : ℤ) :
    jointDistGen n p 0 ρ = if ρ = 1 then 1 else 0 := by
  rw [jointDistGen_def]
  let s₀ : ℤ →₀ ℤ := fVec (fullSkeleton p 0)
  have hs₀_mem : s₀ ∈ FSetGen n p := mem_FSetGen_iff.mpr
    ⟨mem_FSet_iff.mpr ⟨fullSkeleton p 0, rfl⟩, fun j hj ↦ by
      rw [← Int.toNat_of_nonneg (by omega : 0 ≤ j), fVec_fullSkeleton_apply_natCast]
      simp [show ¬(j.toNat ≤ 0) by omega]⟩
  have hs₀_top : topStat s₀ = 0 := topStat_fVec_fullSkeleton (Nat.zero_le p)
  have hs₀_ind : (indegStat p s₀ : ℤ) = 1 := by
    rw [indegStat_fVec_fullSkeleton (Nat.zero_le p)]; simp
  have huniq : ∀ s ∈ FSetGen n p, topStat s = 0 → s = s₀ := fun s hs htop ↦ by
    obtain ⟨Δ, hΔ⟩ := mem_FSet_iff.mp (mem_FSetGen_iff.mp hs).1
    have h0_pos := ((topStat_eq_iff le_rfl).mp htop).1
    have h0_le : s 0 ≤ 1 := by rw [← hΔ]; simpa using fVec_le_choose Δ 0
    ext j
    by_cases hj0 : j < 0
    · rw [← hΔ, fVec_apply_of_neg Δ hj0, fVec_apply_of_neg _ hj0]
    · by_cases hj : j = 0
      · subst hj
        have h0_eq : s₀ 0 = 1 := by simpa using fVec_fullSkeleton_apply_natCast p 0 0
        omega
      · rw [(topStat_le_iff_of_mem_FSet (mem_FSetGen_iff.mp hs).1 (by omega)).mp
          htop.le j (by omega), ← Int.toNat_of_nonneg (by omega : 0 ≤ j),
          fVec_fullSkeleton_apply_natCast]
        simp [show ¬(j.toNat ≤ 0) by omega]
  split_ifs with hρ
  · subst hρ
    have heq : (FSetGen n p).filter
        (fun s ↦ topStat s = 0 ∧ (indegStat p s : ℤ) = 1) = {s₀} := by
      ext s; simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun ⟨hs, htop, _⟩ ↦ huniq s hs htop, fun h ↦ h ▸ ⟨hs₀_mem, hs₀_top, hs₀_ind⟩⟩
    rw [heq, Finset.card_singleton]
  · rw [Finset.card_eq_zero]; ext s
    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro hs htop hind; rw [huniq s hs htop, hs₀_ind] at hind; exact hρ hind.symm

/-- The diagonal entry $A_n[0][0]$ vanishes (`lem-A-structure`). -/
theorem jointDist_zero_zero (n : ℕ) : jointDist n 0 0 = 0 := by
  rw [jointDist_def, jointDistGen_zero]; simp

/-! ### Gap-Reversal Symmetry (`rem-gap-reversal`) -/

/-- The reflected shift vector $d'_i = d_1 + d_r - d_{r+1-i}$ (`lem-explicit-inverse`). -/
def reflectShifts {r : ℕ} (hr : 1 ≤ r) (d : Fin r → ℤ) : Fin r → ℤ :=
  fun i ↦ d ⟨0, hr⟩ + d ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ - d i.rev

/-- Evaluation formula for `reflectShifts`. -/
lemma reflectShifts_apply {r : ℕ} (hr : 1 ≤ r) (d : Fin r → ℤ) (i : Fin r) :
    reflectShifts hr d i = d ⟨0, hr⟩ + d ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ - d i.rev := by rfl

/-- The reflected shift vector preserves the initial shift: $d'_0 = d_0$. -/
lemma reflectShifts_zero {r : ℕ} (hr : 1 ≤ r) (d : Fin r → ℤ) :
    reflectShifts hr d ⟨0, hr⟩ = d ⟨0, hr⟩ := by
  rw [reflectShifts_apply]
  have hrev : (⟨0, hr⟩ : Fin r).rev = ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ := by
    ext; simp [Fin.rev]
  rw [hrev]; omega

/-- Reflection preserves monotonicity of shift vectors (`lem-explicit-inverse`). -/
lemma reflectShifts_monotone {r : ℕ} (hr : 1 ≤ r) {d : Fin r → ℤ} (hd : Monotone d) :
    Monotone (reflectShifts hr d) := fun i j hij ↦ by
  rw [reflectShifts_apply, reflectShifts_apply]
  have hrev : j.rev ≤ i.rev := by
    rw [Fin.le_iff_val_le_val] at hij ⊢; simp only [Fin.val_rev]; omega
  have := hd hrev; omega

/-- Consecutive gaps of `reflectShifts hr d` are the reversed gaps of `d`. -/
lemma reflectShifts_gaps {r : ℕ} (hr : 1 ≤ r) (d : Fin r → ℤ) (i : Fin r) (h : i.val + 1 < r) :
    reflectShifts hr d ⟨i.val + 1, h⟩ - reflectShifts hr d i =
      d i.rev - d (⟨i.val + 1, h⟩ : Fin r).rev := by
  rw [reflectShifts_apply, reflectShifts_apply]; omega

/-- Reflecting shifts twice recovers `d`. -/
lemma reflectShifts_involutive {r : ℕ} (hr : 1 ≤ r) (d : Fin r → ℤ) :
    reflectShifts hr (reflectShifts hr d) = d := by
  funext i
  rw [reflectShifts_apply, reflectShifts_zero, reflectShifts_apply, reflectShifts_apply,
    Fin.rev_rev]
  have hrev : (⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ : Fin r).rev = ⟨0, hr⟩ := by
    ext; simp [Fin.rev]; omega
  rw [hrev]; omega

/-- The gap-reversal map $(s_1, \dots, s_r) \mapsto (D_n(s_r), \dots, D_n(s_1))$
(`eq:gap-reversal-map`). -/
noncomputable def gapReversalMap (n : ℕ) {r : ℕ} (t : Fin r → (ℤ →₀ ℤ)) : Fin r → (ℤ →₀ ℤ) :=
  fun i ↦ dualBoxMap n (t i.rev)

/-- Evaluation formula for `gapReversalMap`. -/
lemma gapReversalMap_apply (n : ℕ) {r : ℕ} (t : Fin r → (ℤ →₀ ℤ)) (i : Fin r) :
    gapReversalMap n t i = dualBoxMap n (t i.rev) := by rfl

/-- `gapReversalMap` is an involution on tuples supported in $\{0, \dots, n\}$. -/
lemma gapReversalMap_involutive {n r : ℕ} {t : Fin r → (ℤ →₀ ℤ)}
    (hsupp : ∀ i (j : ℤ), j < 0 ∨ (n : ℤ) < j → t i j = 0) :
    gapReversalMap n (gapReversalMap n t) = t := by
  funext i; rw [gapReversalMap_apply, gapReversalMap_apply, Fin.rev_rev]
  exact dualBoxMap_involutive (hsupp i)

/-- `gapReversalMap` sends tuples chained for `d` to tuples chained for `reflectShifts hr d`
(`rem-gap-reversal`). -/
lemma isChainedGen_gapReversalMap {n r : ℕ} (hr : 1 ≤ r) {d : Fin r → ℤ}
    {t : Fin r → (ℤ →₀ ℤ)} (hbox : ∀ i, IsInBinomialBox n (t i))
    (hchain : IsChainedGen n d t) :
    IsChainedGen n (reflectShifts hr d) (gapReversalMap n t) := by
  rw [isChainedGen_def] at hchain ⊢
  intro i h
  set k : Fin r := (⟨i.val + 1, h⟩ : Fin r).rev
  have hk : k.val + 1 < r := by simp [k, Fin.val_rev]; omega
  have hrev_eq : (⟨k.val + 1, hk⟩ : Fin r) = i.rev := by ext; simp [k, Fin.val_rev]; omega
  rw [gapReversalMap_apply, gapReversalMap_apply, topStat_dualBoxMap (hbox i.rev),
    indegStat_dualBoxMap (hbox k), reflectShifts_apply, reflectShifts_apply]
  have hk_def : (⟨i.val + 1, h⟩ : Fin r).rev = k := rfl
  have hc := hchain k hk; rw [hrev_eq] at hc; rw [hk_def]; omega

/-- Gap-reversal symmetry for chained tuples: $|\mathrm{CT}(n; \boldsymbol{d}')| =
|\mathrm{CT}(n; \boldsymbol{d})|$ (`rem-gap-reversal`). -/
theorem card_CTSet_reflectShifts {n r : ℕ} (hr : 1 ≤ r) (d : Fin r → ℤ) :
    (CTSet n (reflectShifts hr d)).card = (CTSet n d).card := by
  symm
  refine Finset.card_bij (fun t _ ↦ gapReversalMap n t) ?_ ?_ ?_
  · intro t ht; rw [mem_CTSet_iff] at ht ⊢
    exact ⟨fun i ↦ dualBoxMap_mem_FSet (ht.1 i.rev),
      isChainedGen_gapReversalMap hr (fun i ↦ isInBinomialBox_of_mem_FSet (ht.1 i)) ht.2⟩
  · intro t₁ ht₁ t₂ ht₂ heq
    have h1 : gapReversalMap n (gapReversalMap n t₁) = t₁ := funext fun i ↦ by
      rw [gapReversalMap_apply, gapReversalMap_apply, Fin.rev_rev]
      exact dualBoxMap_involutive_of_mem_FSet ((mem_CTSet_iff.mp ht₁).1 i)
    have h2 : gapReversalMap n (gapReversalMap n t₂) = t₂ := funext fun i ↦ by
      rw [gapReversalMap_apply, gapReversalMap_apply, Fin.rev_rev]
      exact dualBoxMap_involutive_of_mem_FSet ((mem_CTSet_iff.mp ht₂).1 i)
    rw [← h1, ← h2, heq]
  · intro u hu; rw [mem_CTSet_iff] at hu
    have hbox : ∀ i, IsInBinomialBox n (u i) := fun i ↦ isInBinomialBox_of_mem_FSet (hu.1 i)
    refine ⟨gapReversalMap n u, ?_, funext fun i ↦ by
      rw [gapReversalMap_apply, gapReversalMap_apply, Fin.rev_rev]
      exact dualBoxMap_involutive_of_mem_FSet (hu.1 i)⟩
    rw [mem_CTSet_iff]
    exact ⟨fun i ↦ dualBoxMap_mem_FSet (hu.1 i.rev),
      reflectShifts_involutive hr d ▸ isChainedGen_gapReversalMap hr hbox hu.2⟩

/-! ### Explicit Water-Filling Inverse and Equivariance (`lem-explicit-inverse`) -/

/-- Integer-indexed binomial coefficient $\binom{p}{m}$, vanishing for $m < 0$ or $m > p$. -/
def binomZ (p : ℕ) (m : ℤ) : ℤ :=
  if 0 ≤ m then (p.choose m.toNat : ℤ) else 0

/-- Definitional formula for `binomZ`. -/
lemma binomZ_def (p : ℕ) (m : ℤ) :
    binomZ p m = if 0 ≤ m then (p.choose m.toNat : ℤ) else 0 := by rfl

/-- Evaluation of `binomZ` on natural-number indices. -/
@[simp]
lemma binomZ_natCast (p m : ℕ) : binomZ p (m : ℤ) = (p.choose m : ℤ) := by
  simp [binomZ_def]

/-- `binomZ` vanishes at negative indices. -/
lemma binomZ_of_neg (p : ℕ) {m : ℤ} (hm : m < 0) : binomZ p m = 0 := by
  rw [binomZ_def, ite_eq_right_iff]; intro h; omega

/-- `binomZ` vanishes above `p`. -/
lemma binomZ_of_gt (p : ℕ) {m : ℤ} (hm : (p : ℤ) < m) : binomZ p m = 0 := by
  rw [binomZ_def, ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h)]
  exact_mod_cast Nat.choose_eq_zero_of_lt (by omega : p < m.toNat)

/-- `binomZ` is everywhere nonnegative. -/
lemma binomZ_nonneg (p : ℕ) (m : ℤ) : 0 ≤ binomZ p m := by
  rw [binomZ_def]
  split_ifs
  · exact Nat.cast_nonneg _
  · exact le_rfl

/-- Symmetry $\binom{p}{p - m} = \binom{p}{m}$ for all $m \in \mathbb{Z}$. -/
lemma binomZ_symm (p : ℕ) (m : ℤ) : binomZ p ((p : ℤ) - m) = binomZ p m := by
  by_cases hm : 0 ≤ m ∧ m ≤ (p : ℤ)
  · set k : ℕ := m.toNat
    have hk_eq : (k : ℤ) = m := Int.toNat_of_nonneg hm.1
    have hkp : k ≤ p := by omega
    rw [← hk_eq, show (p : ℤ) - (k : ℤ) = ((p - k : ℕ) : ℤ) from (Int.ofNat_sub hkp).symm,
      binomZ_natCast, binomZ_natCast, Nat.choose_symm hkp]
  · rcases (show m < 0 ∨ (p : ℤ) < m by omega) with hneg | hgt
    · rw [binomZ_of_neg p hneg, binomZ_of_gt p (by omega)]
    · rw [binomZ_of_gt p hgt, binomZ_of_neg p (by omega)]

/-- The water-filling overflow function $Q_i(j) = \max(0, x(j) - \sum_{k \ge i} \binom{p}{j - d_k})$
(`eq:def-Q`, $0$-based on `Fin r`: $Q_0$ subtracts all capacities, $Q_r(j) = \max(0, x(j))$). -/
def waterFillQ (p : ℕ) {r : ℕ} (d : Fin r → ℤ) (x : ℤ →₀ ℤ) (i : ℕ) (j : ℤ) : ℤ :=
  max 0 (x j - ∑ k ∈ Finset.univ.filter (fun k : Fin r ↦ i ≤ k.val), binomZ p (j - d k))

/-- Definitional formula for `waterFillQ`. -/
lemma waterFillQ_def (p : ℕ) {r : ℕ} (d : Fin r → ℤ) (x : ℤ →₀ ℤ) (i : ℕ) (j : ℤ) :
    waterFillQ p d x i j =
      max 0 (x j - ∑ k ∈ Finset.univ.filter (fun k : Fin r ↦ i ≤ k.val),
        binomZ p (j - d k)) := by rfl

/-- The explicit water-filling inverse map $\Phi_{\boldsymbol{d}}$ (`eq:water-filling`,
`eq:water-filling-component`). -/
noncomputable def waterFillPhi (p : ℕ) {r : ℕ} (d : Fin r → ℤ) (x : ℤ →₀ ℤ) :
    Fin r → (ℤ →₀ ℤ) :=
  fun k ↦ Finsupp.onFinset
    (x.support.image (fun j ↦ j - d k))
    (fun m ↦ waterFillQ p d x (k.val + 1) (m + d k) - waterFillQ p d x k.val (m + d k))
    (fun m hm ↦ by
      simp only [Finset.mem_image, Finsupp.mem_support_iff]
      refine ⟨m + d k, fun hx0 ↦ hm ?_, by omega⟩
      have hq : ∀ i, waterFillQ p d x i (m + d k) = 0 := fun i ↦ by
        rw [waterFillQ_def, hx0, zero_sub, max_eq_left]
        exact neg_nonpos.mpr (Finset.sum_nonneg fun _ _ ↦ binomZ_nonneg p _)
      rw [hq, hq, sub_self])

/-- Evaluation formula for `waterFillPhi` (`eq:water-filling-component`). -/
lemma waterFillPhi_apply (p : ℕ) {r : ℕ} (d : Fin r → ℤ) (x : ℤ →₀ ℤ) (k : Fin r) (m : ℤ) :
    waterFillPhi p d x k m =
      waterFillQ p d x (k.val + 1) (m + d k) - waterFillQ p d x k.val (m + d k) := by rfl

private lemma filter_ge_eq_insert {r : ℕ} (k : Fin r) :
    Finset.univ.filter (fun l : Fin r ↦ k.val ≤ l.val) =
      insert k (Finset.univ.filter (fun l : Fin r ↦ k.val + 1 ≤ l.val)) := by
  ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
  omega

private lemma sum_filter_lt_add_ge {r : ℕ} (i : ℕ) (f : Fin r → ℤ) :
    (∑ a ∈ Finset.univ.filter (fun a : Fin r ↦ a.val < i), f a) +
      (∑ a ∈ Finset.univ.filter (fun a : Fin r ↦ i ≤ a.val), f a) = ∑ a : Fin r, f a := by
  have h := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin r))
    (fun a : Fin r ↦ a.val < i) f
  simpa only [not_lt] using h

private lemma waterFillPhi_bounds (p : ℕ) {r : ℕ} (d : Fin r → ℤ) (x : ℤ →₀ ℤ) (k : Fin r)
    (m : ℤ) : 0 ≤ waterFillPhi p d x k m ∧ waterFillPhi p d x k m ≤ binomZ p m := by
  rw [waterFillPhi_apply, waterFillQ_def, waterFillQ_def, filter_ge_eq_insert k,
    Finset.sum_insert (by simp), show m + d k - d k = m by omega]
  have hnn := binomZ_nonneg p m; omega

/-- Every component produced by `waterFillPhi p d x` lies in the binomial box $\mathcal{B}_p$. -/
lemma waterFillPhi_isInBinomialBox (p : ℕ) {r : ℕ} (d : Fin r → ℤ) (x : ℤ →₀ ℤ) (k : Fin r) :
    IsInBinomialBox p (waterFillPhi p d x k) := by
  rw [isInBinomialBox_def]
  refine ⟨fun m hm ↦ ?_, fun m _ ↦ by simpa [binomZ_natCast] using waterFillPhi_bounds p d x k m⟩
  have hb := waterFillPhi_bounds p d x k m
  have hz : binomZ p m = 0 := hm.elim (binomZ_of_neg p) (binomZ_of_gt p)
  omega

private lemma box_eq_binomZ_of_lt_indeg {p : ℕ} {s : ℤ →₀ ℤ} (hs : IsInBinomialBox p s)
    {m : ℤ} (hm : m < (indegStat p s : ℤ)) : s m = binomZ p m := by
  by_cases h0 : m < 0
  · rw [((isInBinomialBox_def p s).mp hs).1 m (Or.inl h0), binomZ_of_neg p h0]
  · set k : ℕ := m.toNat
    have hk_eq : (k : ℤ) = m := Int.toNat_of_nonneg (by omega)
    rw [← hk_eq, binomZ_natCast]
    exact le_antisymm (le_choose_of_isInBinomialBox hs k)
      ((le_indegStat_iff (indegStat_le p s)).mp le_rfl k (by omega))

private lemma box_eq_zero_of_top_lt {p : ℕ} {s : ℤ →₀ ℤ} (hs : IsInBinomialBox p s)
    {m : ℤ} (hm : topStat s < m) : s m = 0 := by
  by_cases h0 : m < 0
  · exact ((isInBinomialBox_def p s).mp hs).1 m (Or.inl h0)
  · exact le_antisymm ((topStat_le_iff (neg_one_le_topStat s)).mp le_rfl m hm (by omega))
      (nonneg_of_isInBinomialBox hs m)

private lemma box_le_binomZ {p : ℕ} {s : ℤ →₀ ℤ} (hs : IsInBinomialBox p s) (m : ℤ) :
    s m ≤ binomZ p m := by
  by_cases hm : 0 ≤ m ∧ m ≤ (p : ℤ)
  · rw [← Int.toNat_of_nonneg hm.1, binomZ_natCast]
    exact le_choose_of_isInBinomialBox hs m.toNat
  · rw [((isInBinomialBox_def p s).mp hs).1 m (by omega)]; exact binomZ_nonneg p m

/-- Explicit water-filling left inverse (`lem-explicit-inverse` (1)): for any chained tuple in
$\mathcal{B}_p^r$ obeying $\mathrm{indeg}_p \le \mathrm{top} + 1$,
$\Phi_{\boldsymbol{d}}(\Sigma_{\boldsymbol{d}}(\boldsymbol{t})) = \boldsymbol{t}$.
No sortedness of $\boldsymbol{d}$ is assumed. -/
theorem waterFillPhi_sumsetMap_of_isChained {p r : ℕ} {d : Fin r → ℤ}
    {t : Fin r → (ℤ →₀ ℤ)} (hbox : ∀ i, IsInBinomialBox p (t i))
    (hindeg : ∀ i, (indegStat p (t i) : ℤ) ≤ topStat (t i) + 1)
    (hchain : IsChainedGen p d t) :
    waterFillPhi p d (sumsetMap d t) = t := by
  let ι : Fin r → ℤ := fun a ↦ (indegStat p (t a) : ℤ) + d a
  have hstep : ∀ (a : Fin r) (ha : a.val + 1 < r), ι a ≤ ι ⟨a.val + 1, ha⟩ := fun a ha ↦ by
    have h1 := hindeg a; have h2 := (isChainedGen_def p d t).mp hchain a ha
    dsimp only [ι]; omega
  have hι_mono : ∀ a b : Fin r, a.val ≤ b.val → ι a ≤ ι b := by
    intro a b hab
    induction h : b.val generalizing b with
    | zero => exact (Fin.ext (by omega) : a = b) ▸ le_rfl
    | succ m ih =>
      rcases eq_or_lt_of_le hab with heq | hlt
      · exact (Fin.ext heq : a = b) ▸ le_rfl
      · have hm : m < r := by omega
        have hm1 : m + 1 < r := by omega
        have hb : (⟨m + 1, hm1⟩ : Fin r) = b := Fin.ext h.symm
        exact (ih ⟨m, hm⟩ (show a.val ≤ m by omega) rfl).trans (hb ▸ hstep ⟨m, hm⟩ hm1)
  funext k; ext m
  set j : ℤ := m + d k
  have hjm : j - d k = m := by omega
  rw [waterFillPhi_apply]; conv_rhs => rw [← hjm]
  set S : Finset (Fin r) := Finset.univ.filter (fun a : Fin r ↦ ι a ≤ j)
  by_cases hS : S.Nonempty
  · set a₀ : Fin r := S.max' hS
    have ha₀_le : ι a₀ ≤ j := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
    have hgt_full : ∀ a : Fin r, a₀.val < a.val → t a (j - d a) = binomZ p (j - d a) :=
      fun a ha ↦ by
      have hnot : a ∉ S := fun hmem ↦ by
        have := Finset.le_max' S a hmem; rw [Fin.le_iff_val_le_val] at this; omega
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
      exact box_eq_binomZ_of_lt_indeg (hbox a) (by dsimp only [ι] at hnot; omega)
    have hlt_zero : ∀ a : Fin r, a.val < a₀.val → t a (j - d a) = 0 := fun a ha ↦ by
      have ha1 : a.val + 1 < r := by omega
      have h1 := lt_of_lt_of_le ((isChainedGen_def p d t).mp hchain a ha1)
        ((hι_mono ⟨a.val + 1, ha1⟩ a₀ (show a.val + 1 ≤ a₀.val by omega)).trans ha₀_le)
      exact box_eq_zero_of_top_lt (hbox a) (by omega)
    have hx : sumsetMap d t j = t a₀ (j - d a₀) +
        ∑ a ∈ Finset.univ.filter (fun a : Fin r ↦ a₀.val < a.val), binomZ p (j - d a) := by
      rw [sumsetMap_apply, ← sum_filter_lt_add_ge a₀.val (fun a ↦ t a (j - d a))]
      have hsum0 : ∑ a ∈ Finset.univ.filter (fun a : Fin r ↦ a.val < a₀.val),
          t a (j - d a) = 0 := Finset.sum_eq_zero fun a ha ↦ hlt_zero a (Finset.mem_filter.mp ha).2
      rw [hsum0, zero_add, filter_ge_eq_insert a₀, Finset.sum_insert (by simp)]
      congr 1
      refine Finset.sum_congr (by ext a; simp; omega) fun a ha ↦
        hgt_full a (by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha; omega)
    have hQ_le : ∀ i : ℕ, i ≤ a₀.val → waterFillQ p d (sumsetMap d t) i j = 0 := fun i hi ↦ by
      rw [waterFillQ_def, hx, max_eq_left]
      have hsub : insert a₀ (Finset.univ.filter (fun a : Fin r ↦ a₀.val < a.val)) ⊆
          Finset.univ.filter (fun a : Fin r ↦ i ≤ a.val) := fun a ha ↦ by
        simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
        rcases ha with rfl | ha <;> omega
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (f := fun a : Fin r ↦ binomZ p (j - d a)) (fun a _ _ ↦ binomZ_nonneg p _)
      rw [Finset.sum_insert (by simp)] at hle
      have := box_le_binomZ (hbox a₀) (j - d a₀); omega
    have hQ_gt : ∀ i : ℕ, a₀.val < i → waterFillQ p d (sumsetMap d t) i j = t a₀ (j - d a₀) +
        ∑ a ∈ Finset.univ.filter (fun a : Fin r ↦ a₀.val < a.val ∧ a.val < i),
          binomZ p (j - d a) := fun i hi ↦ by
      rw [waterFillQ_def, hx]
      have hpart := Finset.sum_filter_add_sum_filter_not
        (Finset.univ.filter (fun a : Fin r ↦ a₀.val < a.val)) (fun a : Fin r ↦ a.val < i)
        (fun a ↦ binomZ p (j - d a))
      have h1 : (Finset.univ.filter (fun a : Fin r ↦ a₀.val < a.val)).filter
          (fun a : Fin r ↦ a.val < i) =
          Finset.univ.filter (fun a : Fin r ↦ a₀.val < a.val ∧ a.val < i) := by
        ext a; simp
      have h2 : (Finset.univ.filter (fun a : Fin r ↦ a₀.val < a.val)).filter
          (fun a : Fin r ↦ ¬a.val < i) =
          Finset.univ.filter (fun a : Fin r ↦ i ≤ a.val) := by
        ext a; simp; omega
      rw [h1, h2] at hpart
      have hnn : 0 ≤ t a₀ (j - d a₀) +
          ∑ a ∈ Finset.univ.filter (fun a : Fin r ↦ a₀.val < a.val ∧ a.val < i),
            binomZ p (j - d a) :=
        add_nonneg (nonneg_of_isInBinomialBox (hbox a₀) (j - d a₀))
          (Finset.sum_nonneg fun _ _ ↦ binomZ_nonneg p _)
      omega
    rcases lt_trichotomy k.val a₀.val with hlt | heq | hgt
    · rw [hQ_le (k.val + 1) (by omega), hQ_le k.val (by omega), sub_self, hlt_zero k hlt]
    · have hka : a₀ = k := Fin.ext heq.symm
      rw [hQ_gt (k.val + 1) (by omega), hQ_le k.val (by omega), sub_zero, hka]
      have hemp : Finset.univ.filter (fun a : Fin r ↦ k.val < a.val ∧ a.val < k.val + 1) = ∅ := by
        ext a; simp; omega
      rw [hemp, Finset.sum_empty, add_zero]
    · rw [hQ_gt (k.val + 1) (by omega), hQ_gt k.val hgt]
      have hins : Finset.univ.filter (fun a : Fin r ↦ a₀.val < a.val ∧ a.val < k.val + 1) =
          insert k (Finset.univ.filter (fun a : Fin r ↦ a₀.val < a.val ∧ a.val < k.val)) := by
        ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      rw [hins, Finset.sum_insert (by simp), hgt_full k hgt]; omega
  · have hall_full : ∀ a : Fin r, t a (j - d a) = binomZ p (j - d a) := fun a ↦ by
      have hnot : a ∉ S := fun hmem ↦ hS ⟨a, hmem⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
      exact box_eq_binomZ_of_lt_indeg (hbox a) (by dsimp only [ι] at hnot; omega)
    have hQ : ∀ i : ℕ, waterFillQ p d (sumsetMap d t) i j =
        ∑ a ∈ Finset.univ.filter (fun a : Fin r ↦ a.val < i), binomZ p (j - d a) := fun i ↦ by
      rw [waterFillQ_def, sumsetMap_apply,
        Finset.sum_congr rfl fun a _ ↦ hall_full a,
        ← sum_filter_lt_add_ge i (fun a ↦ binomZ p (j - d a)), add_sub_cancel_right, max_eq_right]
      exact Finset.sum_nonneg fun _ _ ↦ binomZ_nonneg p _
    rw [hQ (k.val + 1), hQ k.val]
    have hins : Finset.univ.filter (fun a : Fin r ↦ a.val < k.val + 1) =
        insert k (Finset.univ.filter (fun a : Fin r ↦ a.val < k.val)) := by
      ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    rw [hins, Finset.sum_insert (by simp), add_sub_cancel_right, hall_full k]

/-- The summation map $\Sigma_{\boldsymbol{d}}$ is injective on
$\mathrm{CT}^{(p)}(n; \boldsymbol{d})$ (`lem-explicit-inverse` (1)). -/
theorem sumsetMap_injOn_CTSetGen {n p r : ℕ} (d : Fin r → ℤ) :
    Set.InjOn (sumsetMap d) (CTSetGen n p d : Set (Fin r → (ℤ →₀ ℤ))) := by
  intro t₁ ht₁ t₂ ht₂ heq
  rw [Finset.mem_coe, mem_CTSetGen_iff] at ht₁ ht₂
  have h1 := waterFillPhi_sumsetMap_of_isChained
    (fun i ↦ isInBinomialBox_of_mem_FSet (mem_FSetGen_iff.mp (ht₁.1 i)).1)
    (fun i ↦ indegStat_le_topStat_add_one (mem_FSetGen_iff.mp (ht₁.1 i)).1) ht₁.2
  have h2 := waterFillPhi_sumsetMap_of_isChained
    (fun i ↦ isInBinomialBox_of_mem_FSet (mem_FSetGen_iff.mp (ht₂.1 i)).1)
    (fun i ↦ indegStat_le_topStat_add_one (mem_FSetGen_iff.mp (ht₂.1 i)).1) ht₂.2
  rw [← h1, heq, h2]

/-- Cardinality lower bound $|\mathrm{CT}^{(p)}(n; \boldsymbol{d})| \le
|\mathrm{FF}^{(p)}(n; \boldsymbol{d})|$ (`lem-explicit-inverse`). -/
theorem card_CTSetGen_le_card_FFSetGen (n p r : ℕ) (d : Fin r → ℤ) :
    (CTSetGen n p d).card ≤ (FFSetGen n p d).card := by
  have hsub : (CTSetGen n p d).image (sumsetMap d) ⊆ FFSetGen n p d := fun x hx ↦ by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
    exact mem_FFSetGen_iff.mpr ⟨t, (mem_CTSetGen_iff.mp ht).1, rfl⟩
  rw [← Finset.card_image_of_injOn (sumsetMap_injOn_CTSetGen d)]
  exact Finset.card_le_card hsub

/-- The dual sum $x^\vee(j') = \sum_k \binom{n}{j' - d'_k} - x(d_0 + d_{r-1} + n - j')$
(`lem-explicit-inverse` (2)). -/
noncomputable def sumDual (n : ℕ) {r : ℕ} (hr : 1 ≤ r) (d : Fin r → ℤ) (x : ℤ →₀ ℤ) : ℤ →₀ ℤ :=
  let J : ℤ := d ⟨0, hr⟩ + d ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ + (n : ℤ)
  let d' : Fin r → ℤ := reflectShifts hr d
  Finsupp.onFinset
    ((Finset.univ.biUnion fun k : Fin r ↦
        (Finset.range (n + 1)).image fun m : ℕ ↦ (m : ℤ) + d' k) ∪
      x.support.image (fun j ↦ J - j))
    (fun j' ↦ (∑ k : Fin r, binomZ n (j' - d' k)) - x (J - j'))
    (fun j' hj' ↦ by
      rw [Finset.mem_union]
      by_cases hx : x (J - j') = 0
      · rw [hx, sub_zero] at hj'
        obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj'
        refine Or.inl (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, ?_⟩)
        have hnn : 0 ≤ j' - d' k := by by_contra h; exact hk (binomZ_of_neg n (by omega))
        have hle : j' - d' k ≤ (n : ℤ) := by by_contra h; exact hk (binomZ_of_gt n (by omega))
        exact Finset.mem_image.mpr
          ⟨(j' - d' k).toNat, Finset.mem_range.mpr (by omega), by omega⟩
      · exact Or.inr (Finset.mem_image.mpr ⟨J - j', Finsupp.mem_support_iff.mpr hx, by omega⟩))

/-- Evaluation formula for `sumDual`. -/
lemma sumDual_apply (n : ℕ) {r : ℕ} (hr : 1 ≤ r) (d : Fin r → ℤ) (x : ℤ →₀ ℤ) (j' : ℤ) :
    sumDual n hr d x j' =
      (∑ k : Fin r, binomZ n (j' - reflectShifts hr d k)) -
        x (d ⟨0, hr⟩ + d ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ + (n : ℤ) - j') := by rfl

/-- `sumDual` intertwines `sumsetMap` with `gapReversalMap` on tuples supported in $\{0, \dots, n\}$
(`lem-explicit-inverse` (2)). -/
lemma sumDual_sumsetMap {n r : ℕ} (hr : 1 ≤ r) (d : Fin r → ℤ) {t : Fin r → (ℤ →₀ ℤ)}
    (hsupp : ∀ k (j : ℤ), j < 0 ∨ (n : ℤ) < j → t k j = 0) :
    sumDual n hr d (sumsetMap d t) = sumsetMap (reflectShifts hr d) (gapReversalMap n t) := by
  ext j'
  rw [sumDual_apply, sumsetMap_apply, sumsetMap_apply]
  have hrev : ∑ l : Fin r, t l (d ⟨0, hr⟩ + d ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ + (n : ℤ) -
      j' - d l) =
      ∑ k : Fin r, t k.rev ((n : ℤ) - (j' - reflectShifts hr d k)) :=
    (Fintype.sum_equiv Fin.revPerm _ _ fun k ↦ by
      congr 1; rw [reflectShifts_apply]; simp [Fin.revPerm]; omega).symm
  rw [hrev, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [gapReversalMap_apply, dualBoxMap_apply]
  set u : ℤ := j' - reflectShifts hr d k
  by_cases hu : 0 ≤ u ∧ u ≤ (n : ℤ)
  · simp only [hu, and_self, ↓reduceIte, binomZ_def]
  · simp only [hu, ↓reduceIte]
    have hout : u < 0 ∨ (n : ℤ) < u := by omega
    rw [hsupp k.rev ((n : ℤ) - u) (by omega), sub_zero]
    exact hout.elim (binomZ_of_neg n) (binomZ_of_gt n)

/-- Coordinatewise equivariance of the water-filling inverse $\Phi_{\boldsymbol{d}}$ under gap
reversal (`lem-explicit-inverse` (2)). -/
theorem waterFillPhi_sumDual {n r : ℕ} (hr : 1 ≤ r) (d : Fin r → ℤ) (x : ℤ →₀ ℤ)
    (i : Fin r) (m : ℤ) (hm0 : 0 ≤ m) (hmn : m ≤ (n : ℤ)) :
    waterFillPhi n (reflectShifts hr d) (sumDual n hr d x) i m =
      dualBoxMap n (waterFillPhi n d x i.rev) m := by
  let J : ℤ := d ⟨0, hr⟩ + d ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ + (n : ℤ)
  let d' : Fin r → ℤ := reflectShifts hr d
  have hQ_dual : ∀ (q : ℕ), q ≤ r → ∀ j' : ℤ,
      waterFillQ n d' (sumDual n hr d x) q j' =
        (∑ l ∈ Finset.univ.filter (fun l : Fin r ↦ r - q ≤ l.val), binomZ n (J - j' - d l)) -
          x (J - j') + waterFillQ n d x (r - q) (J - j') := fun q hq j' ↦ by
    rw [waterFillQ_def, sumDual_apply, waterFillQ_def]
    have hcap := sum_filter_lt_add_ge q (fun k : Fin r ↦ binomZ n (j' - d' k))
    have hrev_sum : ∑ k ∈ Finset.univ.filter (fun k : Fin r ↦ k.val < q), binomZ n (j' - d' k) =
        ∑ l ∈ Finset.univ.filter (fun l : Fin r ↦ r - q ≤ l.val), binomZ n (J - j' - d l) := by
      refine Finset.sum_bij (fun k _ ↦ k.rev)
        (fun k hk ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_rev] at hk ⊢; omega)
        (fun _ _ _ _ h ↦ Fin.rev_injective h)
        (fun l hl ↦ ⟨l.rev, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
          simp [Fin.val_rev]; omega⟩, Fin.rev_rev l⟩)
        (fun k _ ↦ by
          rw [← binomZ_symm n (J - j' - d k.rev)]; congr 1
          dsimp only [J, d']; rw [reflectShifts_apply]; omega)
    dsimp only [J, d'] at hcap hrev_sum ⊢
    omega
  rw [waterFillPhi_apply, hQ_dual (i.val + 1) i.isLt, hQ_dual i.val (Nat.le_of_lt i.isLt)]
  have h1 : r - (i.val + 1) = i.rev.val := by simp [Fin.val_rev]
  have h2 : r - i.val = i.rev.val + 1 := by simp [Fin.val_rev]; omega
  have hJ : J - (m + d' i) = ((n : ℤ) - m) + d i.rev := by
    dsimp only [J, d']; rw [reflectShifts_apply]; omega
  rw [h1, h2, hJ, filter_ge_eq_insert i.rev, Finset.sum_insert (by simp),
    show (n : ℤ) - m + d i.rev - d i.rev = (n : ℤ) - m by omega, binomZ_symm,
    dualBoxMap_apply, waterFillPhi_apply]
  have hm : 0 ≤ m ∧ m ≤ (n : ℤ) := ⟨hm0, hmn⟩
  simp only [hm, and_self, ↓reduceIte, binomZ_def]; omega

/-- Tuple-level equivariance of the water-filling inverse $\Phi_{\boldsymbol{d}}$ under gap
reversal (`lem-explicit-inverse` (2)). -/
theorem waterFillPhi_sumDual_eq {n r : ℕ} (hr : 1 ≤ r) (d : Fin r → ℤ) (x : ℤ →₀ ℤ) :
    waterFillPhi n (reflectShifts hr d) (sumDual n hr d x) =
      gapReversalMap n (waterFillPhi n d x) := by
  funext i; ext m
  rw [gapReversalMap_apply]
  by_cases hm : 0 ≤ m ∧ m ≤ (n : ℤ)
  · exact waterFillPhi_sumDual hr d x i m hm.1 hm.2
  · have hout : m < 0 ∨ (n : ℤ) < m := by omega
    rw [dualBoxMap_apply_of_outside n _ hout]
    exact ((isInBinomialBox_def n _).mp
      (waterFillPhi_isInBinomialBox n (reflectShifts hr d) (sumDual n hr d x) i)).1 m hout

end Papers.arxiv_2610_14985

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Dougherty-Bliss, Alejandro B.
   Galván, Michaela A. Polley, David Shuster, "Enumerating separable derangements",
   arXiv:2608.27583, https://arxiv.org/abs/2608.27583. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_27583.Defs
public import PaperLib.Combinatorics.Analytic.LargeSchroder
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Asymptotics and Open Conjecture Consequences for Separable Derangements

Asymptotic lower and upper bounds, exponential growth rate, and conditional consequences of open
asymptotic conjectures for separable derangements, proved under standard Lean axioms:

- Combinatorial bounds: `b_{2n} ≥ s_n^2`, `b_{2n+1} ≥ s_n (s_{n+1} - s_n)`, and
  `b_n ≤ s_n - 2 s_{n-1} + s_{n-2}`.
- Large Schröder asymptotic equivalence: `s_n ~ (C / λ) * λ^n * n^{-3/2}`.
- Proportion bounds: `∃ β > 0` with `β n^{-3/2} ≤ b_n / s_n ≤ 0.69` for large `n`.
- Exponential growth rate: `lim b_n^{1/n} = lim s_n^{1/n} = λ = 3 + 2√2`.
- Conditional consequences of `PatternPerm.SeparableDerangementAsympConjecture`:
  `b_n / s_n = Θ(n^{3/2 - α})`, `b_n / s_n → 0`
  (`PatternPerm.SeparableDerangementRatioZeroConjecture`), `b_{2n} / b_n ~ λ^n 2^{-α}`, and
  convergence of the estimator `n log_2 λ - log_2 (b_{2n} / b_n) → α`.

## Source correspondence

Formalization of `paper_draft_2.tex` (`arXiv:2608.27583`),
Sections 6–7 (`\label{sec:asymptotics}`, `\label{sec:conclusion}`):
- `\label{lemma:bound}`: `sepCount_sq_le_sepDerCount_two_mul`,
  `sepCount_mul_sub_le_sepDerCount_two_mul_add_one`, `sepDerCount_le_second_diff`,
  `sepDerCount_le_second_diff_real`.
- `\label{eq:schroder}` and Section 6 proportion/growth theorems: `sepCount_isEquivalent`,
  `sepCount_sq_div_sepCount_two_mul_isEquivalent`,
  `sepCount_mul_sub_div_sepCount_two_mul_add_one_isEquivalent`, `sepDerCount_div_sepCount_bounds`,
  `tendsto_rpow_sepDerCount_and_sepCount`, `eventually_pow_lt_sepDerCount`.
- `\label{conjecture-asym}`, `\label{eq:estimator}`, and Section 7 conjecture:
  `sepDerCount_div_sepCount_isTheta_of_asymp`, `sepDerCount_div_sepCount_isTheta_of_conjecture`,
  `tendsto_sepDerCount_div_sepCount_zero_of_conjecture`,
  `separableDerangementRatioZeroConjecture_of_asymp`,
  `sepDerCount_double_ratio_isEquivalent_of_conjecture`,
  `tendsto_log_double_ratio_residual_of_conjecture`, `tendsto_alpha_estimator_of_conjecture`.
-/

public section

namespace Papers.arxiv_2608_27583

open Asymptotics Filter PatternPerm
open scoped Topology Asymptotics

/-! ### Combinatorial bounds on separable derangements -/

section CombinatorialBounds

private lemma eq_of_skewSum_eq_of_size_eq {σ₁ τ₁ σ₂ τ₂ : PatternPerm}
    (h : σ₁.skewSum τ₁ = σ₂.skewSum τ₂) (hsz : σ₁.size = σ₂.size) :
    σ₁ = σ₂ ∧ τ₁ = τ₂ := by
  obtain ⟨htot, hval⟩ := PatternPerm.ext_iff.mp h
  have hszτ : τ₁.size = τ₂.size := by
    simp only [size_skewSum] at htot
    omega
  refine ⟨eq_of_size_eq hsz fun i ↦ ?_, eq_of_size_eq hszτ fun j ↦ ?_⟩
  · have hv := hval (Fin.castAdd τ₁.size i)
    have hc : (Fin.castAdd τ₁.size i).cast htot = Fin.castAdd τ₂.size (i.cast hsz) := Fin.ext rfl
    rw [hc, perm_skewSum_castAdd, perm_skewSum_castAdd] at hv
    simp only [Fin.val_addNat, hszτ] at hv
    omega
  · have hv := hval (Fin.natAdd σ₁.size j)
    have hc : (Fin.natAdd σ₁.size j).cast htot = Fin.natAdd σ₂.size (j.cast hszτ) :=
      Fin.ext (by change σ₁.size + j.val = σ₂.size + j.val; rw [hsz])
    rw [hc, perm_skewSum_natAdd, perm_skewSum_natAdd] at hv
    exact hv

private lemma eq_of_directSum_eq_of_size_eq {σ₁ τ₁ σ₂ τ₂ : PatternPerm}
    (h : σ₁.directSum τ₁ = σ₂.directSum τ₂) (hsz : σ₁.size = σ₂.size) :
    σ₁ = σ₂ ∧ τ₁ = τ₂ := by
  have hc : σ₁.complement.skewSum τ₁.complement = σ₂.complement.skewSum τ₂.complement := by
    rw [← complement_directSum, ← complement_directSum, h]
  obtain ⟨h1, h2⟩ := eq_of_skewSum_eq_of_size_eq hc (by simpa only [size_complement] using hsz)
  exact ⟨by simpa only [complement_complement] using congrArg complement h1,
    by simpa only [complement_complement] using congrArg complement h2⟩

/-- The skew sum `σ ⊖ τ` of two permutations of equal length is always a derangement. -/
theorem isDerangement_skewSum_of_size_eq {σ τ : PatternPerm} (hsz : σ.size = τ.size) :
    (σ.skewSum τ).IsDerangement := by
  rw [← not_not (a := (σ.skewSum τ).IsDerangement), ← hasOccupiedDiag_zero_iff_not_isDerangement,
    hasOccupiedDiag_skewSum_iff]
  rintro (hσ | hτ)
  · have hlt := abs_lt.mp (abs_lt_size_of_hasOccupiedDiag hσ)
    omega
  · have hlt := abs_lt.mp (abs_lt_size_of_hasOccupiedDiag hτ)
    omega

/-- Lower bound for even sizes: `s_n^2 ≤ b_{2n}` for `n ≥ 1`. -/
theorem sepCount_sq_le_sepDerCount_two_mul {n : ℕ} (hn : 1 ≤ n) :
    sepCount n ^ 2 ≤ sepDerCount (2 * n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [sepCount_def, sepDerCount_def, sq, ← Finset.card_product]
  refine Finset.card_le_card_of_injOn (fun p ↦ p.1.skewSum p.2) ?_ ?_
  · rintro ⟨σ, τ⟩ hp
    simp only [Finset.mem_coe, Finset.mem_product, mem_separablePermsOfSize] at hp
    rw [Finset.mem_coe, mem_separableDerangementsOfSize]
    exact ⟨by rw [size_skewSum, hp.1.1, hp.2.1]; omega,
      (isSeparablePerm_skewSum_iff σ τ).mpr ⟨hp.1.2, hp.2.2⟩,
      isDerangement_skewSum_of_size_eq (hp.1.1.trans hp.2.1.symm)⟩
  · rintro ⟨σ₁, τ₁⟩ h1 ⟨σ₂, τ₂⟩ h2 heq
    simp only [Finset.mem_coe, Finset.mem_product, mem_separablePermsOfSize] at h1 h2
    obtain ⟨rfl, rfl⟩ := eq_of_skewSum_eq_of_size_eq heq (h1.1.1.trans h2.1.1.symm)
    rfl

/-- For `σ` of size `n` and `τ` of size `n + 1`, `σ ⊖ τ` is a derangement iff `τ` does not start
with its maximal value `n` (in `0`-based indexing). -/
theorem isDerangement_skewSum_iff_of_size_succ {n : ℕ} {σ τ : PatternPerm}
    (hσ : σ.size = n) (hτ : τ.size = n + 1) :
    (σ.skewSum τ).IsDerangement ↔ (τ.perm ⟨0, τ.size_pos⟩).val ≠ n := by
  rw [← not_iff_not, not_not, ← hasOccupiedDiag_zero_iff_not_isDerangement,
    hasOccupiedDiag_skewSum_iff]
  constructor
  · rintro (h1 | h2)
    · have hlt := abs_lt.mp (abs_lt_size_of_hasOccupiedDiag h1)
      omega
    · rw [hasOccupiedDiag_iff] at h2
      rcases h2 with ⟨j, hj⟩
      have hjlt : (τ.perm j).val < n + 1 := hτ ▸ (τ.perm j).isLt
      have hj0 : j.val = 0 := by omega
      have hj_eq : j = ⟨0, τ.size_pos⟩ := Fin.ext hj0
      rw [← hj_eq]
      omega
  · intro h0
    refine Or.inr ?_
    rw [hasOccupiedDiag_iff]
    exact ⟨⟨0, τ.size_pos⟩, by dsimp only; omega⟩

private lemma card_filter_first_eq_size_pred {n : ℕ} (hn : 1 ≤ n) :
    ((separablePermsOfSize (n + 1)).filter
      fun τ ↦ (τ.perm ⟨0, τ.size_pos⟩).val = n).card = sepCount n := by
  rw [sepCount_def]
  symm
  refine Finset.card_bij (fun τ' _ ↦ perm1.skewSum τ') (fun τ' hτ' ↦ ?_)
    (fun τ₁ _ τ₂ _ heq ↦ ?_) (fun τ hτ ↦ ?_)
  · rw [mem_separablePermsOfSize] at hτ'
    rw [Finset.mem_filter, mem_separablePermsOfSize]
    refine ⟨⟨by rw [size_skewSum, size_perm1, hτ'.1]; omega,
        (isSeparablePerm_skewSum_iff perm1 τ').mpr ⟨by decide, hτ'.2⟩⟩, ?_⟩
    have h0 : (⟨0, (perm1.skewSum τ').size_pos⟩ : Fin (perm1.skewSum τ').size) =
        Fin.castAdd τ'.size ⟨0, perm1.size_pos⟩ := Fin.ext rfl
    rw [h0, perm_skewSum_castAdd, Fin.val_addNat, hτ'.1]
    have hp0 : (perm1.perm ⟨0, perm1.size_pos⟩).val = 0 := by decide
    omega
  · exact (eq_of_skewSum_eq_of_size_eq heq rfl).2
  · rw [Finset.mem_filter, mem_separablePermsOfSize] at hτ
    rcases hτ with ⟨⟨hsz, hsep⟩, hfirst⟩
    have hrev_sz : 1 < τ.reverse.size := by rw [size_reverse, hsz]; omega
    have hfix : τ.reverse.perm ⟨τ.reverse.size - 1, by omega⟩ =
        ⟨τ.reverse.size - 1, by omega⟩ := by
      ext
      let idx : Fin τ.size := ⟨τ.size - 1, by omega⟩
      have hpr := congrArg Fin.val (perm_reverse_apply τ idx)
      have hrev0 : idx.rev = ⟨0, τ.size_pos⟩ := by
        ext
        rw [Fin.val_rev]
        dsimp only [idx]
        omega
      rw [hrev0, hfirst] at hpr
      exact hpr.trans (by dsimp only; rw [size_reverse, hsz]; omega)
    let σ := τ.reverse.dropTop hrev_sz hfix
    have hσ_app : σ.directSum perm1 = τ.reverse := by
      rw [directSum_perm1_eq_appendTop]
      exact appendTop_dropTop τ.reverse hrev_sz hfix
    have hσ_sep : σ.IsSeparablePerm := by
      have hsep_app : (σ.directSum perm1).IsSeparablePerm := by
        rw [hσ_app]
        exact (isSeparablePerm_reverse_iff τ).mpr hsep
      exact ((isSeparablePerm_directSum_iff σ perm1).mp hsep_app).1
    refine ⟨σ.reverse, mem_separablePermsOfSize.mpr
      ⟨by rw [size_reverse, size_dropTop, size_reverse, hsz]; omega,
        (isSeparablePerm_reverse_iff σ).mpr hσ_sep⟩, ?_⟩
    have hrev_eq : (perm1.skewSum σ.reverse).reverse = τ.reverse := by
      rw [reverse_skewSum, reverse_reverse, reverse_perm1, hσ_app]
    simpa only [reverse_reverse] using congrArg reverse hrev_eq

/-- Lower bound for odd sizes: `s_n (s_{n+1} - s_n) ≤ b_{2n+1}` for `n ≥ 1`. -/
theorem sepCount_mul_sub_le_sepDerCount_two_mul_add_one {n : ℕ} (hn : 1 ≤ n) :
    sepCount n * (sepCount (n + 1) - sepCount n) ≤ sepDerCount (2 * n + 1) := by
  let goodRight := (separablePermsOfSize (n + 1)).filter
    fun τ ↦ (τ.perm ⟨0, τ.size_pos⟩).val ≠ n
  let badRight := (separablePermsOfSize (n + 1)).filter
    fun τ ↦ (τ.perm ⟨0, τ.size_pos⟩).val = n
  have hpart := (separablePermsOfSize (n + 1)).card_filter_add_card_filter_not
    (fun τ ↦ (τ.perm ⟨0, τ.size_pos⟩).val = n)
  have hbad : badRight.card = sepCount n := card_filter_first_eq_size_pred hn
  dsimp only [badRight] at hbad
  have hgood_eq : goodRight.card = sepCount (n + 1) - sepCount n := by
    have hsame : goodRight = (separablePermsOfSize (n + 1)).filter
        (fun τ ↦ ¬ (τ.perm ⟨0, τ.size_pos⟩).val = n) := rfl
    rw [hsame, sepCount_def, sepCount_def]
    rw [sepCount_def] at hbad
    omega
  rw [← hgood_eq, sepCount_def, sepDerCount_def, ← Finset.card_product]
  refine Finset.card_le_card_of_injOn (fun p ↦ p.1.skewSum p.2) ?_ ?_
  · rintro ⟨σ, τ⟩ hp
    rw [Finset.mem_coe, Finset.mem_product, mem_separablePermsOfSize] at hp
    have hτ := Finset.mem_filter.mp hp.2
    rw [mem_separablePermsOfSize] at hτ
    rw [Finset.mem_coe, mem_separableDerangementsOfSize]
    exact ⟨by rw [size_skewSum, hp.1.1, hτ.1.1]; omega,
      (isSeparablePerm_skewSum_iff σ τ).mpr ⟨hp.1.2, hτ.1.2⟩,
      (isDerangement_skewSum_iff_of_size_succ hp.1.1 hτ.1.1).mpr hτ.2⟩
  · rintro ⟨σ₁, τ₁⟩ h1 ⟨σ₂, τ₂⟩ h2 heq
    rw [Finset.mem_coe, Finset.mem_product, mem_separablePermsOfSize] at h1 h2
    obtain ⟨rfl, rfl⟩ := eq_of_skewSum_eq_of_size_eq heq (h1.1.1.trans h2.1.1.symm)
    rfl

private lemma card_filter_last_eq_pred {n : ℕ} (hn : 2 ≤ n) :
    ((separablePermsOfSize n).filter
      fun π ↦ (π.perm ⟨π.size - 1, Nat.sub_lt π.size_pos zero_lt_one⟩).val = π.size - 1).card =
      sepCount (n - 1) := by
  rw [sepCount_def]
  symm
  refine Finset.card_bij (fun τ _ ↦ τ.appendTop) (fun τ hτ ↦ ?_)
    (fun _ _ _ _ heq ↦ appendTop_injective heq) (fun π hπ ↦ ?_)
  · rw [mem_separablePermsOfSize] at hτ
    rw [Finset.mem_filter, mem_separablePermsOfSize, ← directSum_perm1_eq_appendTop]
    refine ⟨⟨by rw [size_directSum, hτ.1, size_perm1]; omega,
        (isSeparablePerm_directSum_iff τ perm1).mpr ⟨hτ.2, by decide⟩⟩, ?_⟩
    rw [directSum_perm1_eq_appendTop]
    have hlast : (⟨τ.appendTop.size - 1, Nat.sub_lt τ.appendTop.size_pos zero_lt_one⟩ :
        Fin τ.appendTop.size) = Fin.last τ.size := Fin.ext rfl
    rw [hlast, perm_appendTop_last]
    rfl
  · rw [Finset.mem_filter, mem_separablePermsOfSize] at hπ
    rcases hπ with ⟨⟨hsz, hsep⟩, hlast⟩
    have hgt : 1 < π.size := by omega
    have hfix : π.perm ⟨π.size - 1, by omega⟩ = ⟨π.size - 1, by omega⟩ := Fin.ext hlast
    let τ := π.dropTop hgt hfix
    have happ : τ.directSum perm1 = π := by
      rw [directSum_perm1_eq_appendTop]
      exact appendTop_dropTop π hgt hfix
    have hτsep : τ.IsSeparablePerm :=
      ((isSeparablePerm_directSum_iff τ perm1).mp (happ.symm ▸ hsep)).1
    exact ⟨τ, mem_separablePermsOfSize.mpr ⟨by simp [τ, hsz], hτsep⟩,
      appendTop_dropTop π hgt hfix⟩

private lemma card_filter_first_eq_zero {n : ℕ} (hn : 2 ≤ n) :
    ((separablePermsOfSize n).filter
      fun π ↦ (π.perm ⟨0, π.size_pos⟩).val = 0).card = sepCount (n - 1) := by
  rw [← card_filter_last_eq_pred hn]
  refine Finset.card_bij (fun π _ ↦ π.revComplement) (fun π hπ ↦ ?_)
    (fun a _ b _ hab ↦ by
      simpa only [revComplement_revComplement] using congrArg revComplement hab)
    (fun ρ hρ ↦ ?_)
  · rw [Finset.mem_filter, mem_separablePermsOfSize] at hπ ⊢
    refine ⟨⟨by rw [size_revComplement, hπ.1.1],
        (isSeparablePerm_revComplement_iff π).mpr hπ.1.2⟩, ?_⟩
    let idx : Fin π.size := ⟨π.size - 1, Nat.sub_lt π.size_pos zero_lt_one⟩
    have hrev : idx.rev = ⟨0, π.size_pos⟩ := by
      ext
      rw [Fin.val_rev]
      dsimp only [idx]
      omega
    have hval : (π.perm idx.rev).rev.val = π.revComplement.size - 1 := by
      rw [hrev, Fin.val_rev, hπ.2, size_revComplement]
    exact (congrArg Fin.val (perm_revComplement_apply π idx)).trans hval
  · rw [Finset.mem_filter, mem_separablePermsOfSize] at hρ
    refine ⟨ρ.revComplement, Finset.mem_filter.mpr ⟨mem_separablePermsOfSize.mpr
        ⟨by rw [size_revComplement, hρ.1.1],
          (isSeparablePerm_revComplement_iff ρ).mpr hρ.1.2⟩, ?_⟩,
      revComplement_revComplement ρ⟩
    let idx0 : Fin ρ.size := ⟨0, ρ.size_pos⟩
    have hrev0 : idx0.rev = ⟨ρ.size - 1, Nat.sub_lt ρ.size_pos zero_lt_one⟩ := by
      ext
      rw [Fin.val_rev]
      dsimp only [idx0]
      omega
    have hval0 : (ρ.perm idx0.rev).rev.val = 0 := by
      rw [hrev0, Fin.val_rev, hρ.2]
      omega
    exact (congrArg Fin.val (perm_revComplement_apply ρ idx0)).trans hval0

private lemma card_filter_first_and_last {n : ℕ} (hn : 3 ≤ n) :
    (((separablePermsOfSize n).filter fun π ↦ (π.perm ⟨0, π.size_pos⟩).val = 0) ∩
      ((separablePermsOfSize n).filter
        fun π ↦ (π.perm ⟨π.size - 1, Nat.sub_lt π.size_pos zero_lt_one⟩).val = π.size - 1)).card =
      sepCount (n - 2) := by
  have hn1 : 2 ≤ n - 1 := by omega
  rw [show n - 2 = (n - 1) - 1 by omega, ← card_filter_first_eq_zero hn1]
  symm
  refine Finset.card_bij (fun τ _ ↦ τ.appendTop) (fun τ hτ ↦ ?_)
    (fun _ _ _ _ heq ↦ appendTop_injective heq) (fun π hπ ↦ ?_)
  · rw [Finset.mem_filter, mem_separablePermsOfSize] at hτ
    rw [Finset.mem_inter, Finset.mem_filter, Finset.mem_filter, mem_separablePermsOfSize]
    have happ_sep : τ.appendTop.IsSeparablePerm := by
      rw [← directSum_perm1_eq_appendTop]
      exact (isSeparablePerm_directSum_iff τ perm1).mpr ⟨hτ.1.2, by decide⟩
    have happ_sz : τ.appendTop.size = n := by rw [size_appendTop, hτ.1.1]; omega
    have h0 : (τ.appendTop.perm ⟨0, τ.appendTop.size_pos⟩).val = 0 := by
      have hc : (⟨0, τ.appendTop.size_pos⟩ : Fin τ.appendTop.size) =
          Fin.castSucc ⟨0, τ.size_pos⟩ := Fin.ext rfl
      rw [hc, perm_appendTop_castSucc, Fin.val_castSucc, hτ.2]
    have hlast : (τ.appendTop.perm
        ⟨τ.appendTop.size - 1, Nat.sub_lt τ.appendTop.size_pos zero_lt_one⟩).val =
        τ.appendTop.size - 1 := by
      have hl : (⟨τ.appendTop.size - 1, Nat.sub_lt τ.appendTop.size_pos zero_lt_one⟩ :
          Fin τ.appendTop.size) = Fin.last τ.size := Fin.ext rfl
      rw [hl, perm_appendTop_last]
      rfl
    exact ⟨⟨⟨happ_sz, happ_sep⟩, h0⟩, ⟨⟨happ_sz, happ_sep⟩, hlast⟩⟩
  · rw [Finset.mem_inter, Finset.mem_filter, Finset.mem_filter,
      mem_separablePermsOfSize] at hπ
    rcases hπ with ⟨⟨⟨hsz, hsep⟩, hfirst⟩, ⟨_, hlast⟩⟩
    have hgt : 1 < π.size := by omega
    have hfix : π.perm ⟨π.size - 1, by omega⟩ = ⟨π.size - 1, by omega⟩ := Fin.ext hlast
    let τ := π.dropTop hgt hfix
    have happ : τ.directSum perm1 = π := by
      rw [directSum_perm1_eq_appendTop]
      exact appendTop_dropTop π hgt hfix
    have hτsep : τ.IsSeparablePerm :=
      ((isSeparablePerm_directSum_iff τ perm1).mp (happ.symm ▸ hsep)).1
    have hτ0 : (τ.perm ⟨0, τ.size_pos⟩).val = 0 := by
      rw [show (τ.perm ⟨0, τ.size_pos⟩).val = (π.perm ⟨0, π.size_pos⟩).val from rfl, hfirst]
    exact ⟨τ, Finset.mem_filter.mpr ⟨mem_separablePermsOfSize.mpr
        ⟨by simp [τ, hsz], hτsep⟩, hτ0⟩, appendTop_dropTop π hgt hfix⟩

private lemma two_mul_sepCount_pred_le {n : ℕ} (hn : 2 ≤ n) :
    2 * sepCount (n - 1) ≤ sepCount n := by
  rw [sepCount_eq_largeSchroder_pred (by omega : 1 ≤ n - 1),
    sepCount_eq_largeSchroder_pred (by omega : 1 ≤ n),
    show n - 1 = (n - 2) + 1 by omega]
  exact Nat.two_mul_largeSchroder_le_succ (n - 2)

/-- Upper bound on separable derangements: `b_n ≤ s_n - 2 s_{n-1} + s_{n-2}` for `n ≥ 3`. -/
theorem sepDerCount_le_second_diff {n : ℕ} (hn : 3 ≤ n) :
    sepDerCount n ≤ sepCount n - 2 * sepCount (n - 1) + sepCount (n - 2) := by
  let A := (separablePermsOfSize n).filter fun π ↦ (π.perm ⟨0, π.size_pos⟩).val = 0
  let B := (separablePermsOfSize n).filter
    fun π ↦ (π.perm ⟨π.size - 1, Nat.sub_lt π.size_pos zero_lt_one⟩).val = π.size - 1
  have hsub : separableDerangementsOfSize n ⊆ separablePermsOfSize n \ (A ∪ B) := by
    intro π hπ
    rw [mem_separableDerangementsOfSize] at hπ
    rw [Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    refine ⟨mem_separablePermsOfSize.mpr ⟨hπ.1, hπ.2.1⟩, ?_⟩
    rintro (⟨_, h0⟩ | ⟨_, hlast⟩)
    · exact (isDerangement_iff π).mp hπ.2.2 ⟨0, π.size_pos⟩ (Fin.ext h0)
    · exact (isDerangement_iff π).mp hπ.2.2
        ⟨π.size - 1, Nat.sub_lt π.size_pos zero_lt_one⟩ (Fin.ext hlast)
  have hA : A.card = sepCount (n - 1) := card_filter_first_eq_zero (by omega)
  have hB : B.card = sepCount (n - 1) := card_filter_last_eq_pred (by omega)
  have hAB : (A ∩ B).card = sepCount (n - 2) := card_filter_first_and_last hn
  have hinc := Finset.card_union_add_card_inter A B
  have hAB_sub : A ∪ B ⊆ separablePermsOfSize n :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hsdiff := Finset.card_sdiff_of_subset hAB_sub
  have hcard : sepDerCount n ≤ (separablePermsOfSize n \ (A ∪ B)).card := by
    rw [sepDerCount_def]
    exact Finset.card_le_card hsub
  have h2le : 2 * sepCount (n - 1) ≤ sepCount n := two_mul_sepCount_pred_le (by omega)
  simp only [sepCount_def] at hA hB hAB h2le ⊢
  omega

/-- Real-cast version of `sepDerCount_le_second_diff` for `n ≥ 3`. -/
theorem sepDerCount_le_second_diff_real {n : ℕ} (hn : 3 ≤ n) :
    (sepDerCount n : ℝ) ≤
      (sepCount n : ℝ) - 2 * (sepCount (n - 1) : ℝ) + (sepCount (n - 2) : ℝ) := by
  have hnat := sepDerCount_le_second_diff hn
  have h2le := two_mul_sepCount_pred_le (by omega : 2 ≤ n)
  have hcast : ((sepCount n - 2 * sepCount (n - 1) + sepCount (n - 2) : ℕ) : ℝ) =
      (sepCount n : ℝ) - 2 * (sepCount (n - 1) : ℝ) + (sepCount (n - 2) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_sub h2le, Nat.cast_mul, Nat.cast_ofNat]
  exact (Nat.cast_le (α := ℝ).mpr hnat).trans_eq hcast

end CombinatorialBounds

/-! ### Asymptotics of `s_n` and `b_n / s_n` -/

section ProportionBounds

/-- Large Schröder asymptotic equivalence for `s_n`: `s_n ~ (C / λ) * λ^n * n^{-3/2}`. -/
theorem sepCount_isEquivalent :
    (fun n : ℕ ↦ (sepCount n : ℝ)) ~[atTop]
      (fun n : ℕ ↦ (Nat.largeSchroderAsympConst / Nat.largeSchroderGrowthRate) *
        Nat.largeSchroderGrowthRate ^ n * (n : ℝ) ^ (-(3 / 2 : ℝ))) := by
  refine Nat.isEquivalent_largeSchroder_pred.congr_left ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [sepCount_eq_largeSchroder_pred hn]

private lemma sepCount_pos_of_pos {n : ℕ} (hn : 1 ≤ n) : 0 < sepCount n := by
  rw [sepCount_eq_largeSchroder_pred hn]
  exact Nat.largeSchroder_pos (n - 1)

private lemma tendsto_two_mul_atTop : Tendsto (fun m : ℕ ↦ 2 * m) atTop atTop :=
  tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun _ hm ↦ by omega⟩

private lemma tendsto_two_mul_add_one_atTop : Tendsto (fun m : ℕ ↦ 2 * m + 1) atTop atTop :=
  tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun _ hm ↦ by omega⟩

/-- Even lower-bound asymptotic: `s_n^2 / s_{2n} ~ (C / λ) * (2 / n)^{3/2}`. -/
theorem sepCount_sq_div_sepCount_two_mul_isEquivalent :
    (fun m : ℕ ↦ (sepCount m : ℝ) ^ 2 / (sepCount (2 * m) : ℝ)) ~[atTop]
      (fun m : ℕ ↦ (Nat.largeSchroderAsympConst / Nat.largeSchroderGrowthRate) *
        ((2 : ℝ) / (m : ℝ)) ^ (3 / 2 : ℝ)) := by
  let Cs := Nat.largeSchroderAsympConst / Nat.largeSchroderGrowthRate
  let lam := Nat.largeSchroderGrowthRate
  let u : ℕ → ℝ := fun n ↦ Cs * lam ^ n * (n : ℝ) ^ (-(3 / 2 : ℝ))
  have hsq : (fun m : ℕ ↦ (sepCount m : ℝ) ^ 2) ~[atTop] (fun m : ℕ ↦ u m ^ 2) :=
    ((sepCount_isEquivalent.mul sepCount_isEquivalent).congr_left
      (Eventually.of_forall fun _ ↦ (sq _).symm)).congr_right
      (Eventually.of_forall fun _ ↦ (sq _).symm)
  have h2m : (fun m : ℕ ↦ (sepCount (2 * m) : ℝ)) ~[atTop] (fun m ↦ u (2 * m)) :=
    sepCount_isEquivalent.comp_tendsto tendsto_two_mul_atTop
  refine (hsq.div h2m).congr_right ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hCs_ne : Cs ≠ 0 :=
    (div_pos Nat.largeSchroderAsympConst_pos Nat.largeSchroderGrowthRate_pos).ne'
  have hlam_ne : lam ≠ 0 := Nat.largeSchroderGrowthRate_pos.ne'
  have h2m_rpow : ((2 * m : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) =
      (2 : ℝ) ^ (-(3 / 2 : ℝ)) * (m : ℝ) ^ (-(3 / 2 : ℝ)) := by
    push_cast
    exact Real.mul_rpow (by norm_num) hm_pos.le
  have hrpow_sq : ((m : ℝ) ^ (-(3 / 2 : ℝ))) ^ 2 / (m : ℝ) ^ (-(3 / 2 : ℝ)) =
      (m : ℝ) ^ (-(3 / 2 : ℝ)) := by
    rw [sq, mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hm_pos _).ne']
  have h2_div : ((2 : ℝ) / (m : ℝ)) ^ (3 / 2 : ℝ) =
      ((2 : ℝ) ^ (-(3 / 2 : ℝ)))⁻¹ * (m : ℝ) ^ (-(3 / 2 : ℝ)) := by
    rw [Real.div_rpow (by norm_num) hm_pos.le, Real.rpow_neg (by norm_num), _root_.inv_inv,
      Real.rpow_neg hm_pos.le, div_eq_mul_inv]
  dsimp only [u, Pi.div_apply]
  rw [h2m_rpow, h2_div]
  have hpow2 : lam ^ (2 * m) = lam ^ m * lam ^ m := by
    rw [two_mul, pow_add]
  rw [hpow2]
  calc (Cs * lam ^ m * (m : ℝ) ^ (-(3 / 2 : ℝ))) ^ 2 /
        (Cs * (lam ^ m * lam ^ m) * ((2 : ℝ) ^ (-(3 / 2 : ℝ)) * (m : ℝ) ^ (-(3 / 2 : ℝ))))
      = Cs * ((2 : ℝ) ^ (-(3 / 2 : ℝ)))⁻¹ *
          (((m : ℝ) ^ (-(3 / 2 : ℝ))) ^ 2 / (m : ℝ) ^ (-(3 / 2 : ℝ))) := by
        field_simp [hCs_ne, pow_ne_zero m hlam_ne,
          (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).ne',
          (Real.rpow_pos_of_pos hm_pos _).ne']
    _ = Cs * ((2 : ℝ) ^ (-(3 / 2 : ℝ)))⁻¹ * (m : ℝ) ^ (-(3 / 2 : ℝ)) := by rw [hrpow_sq]
    _ = Cs * (((2 : ℝ) ^ (-(3 / 2 : ℝ)))⁻¹ * (m : ℝ) ^ (-(3 / 2 : ℝ))) := by ring

/-- Odd lower-bound asymptotic:
`s_n (s_{n+1} - s_n) / s_{2n+1} ~ (C / λ) * (2 / n)^{3/2} * (1 - λ⁻¹)`. -/
theorem sepCount_mul_sub_div_sepCount_two_mul_add_one_isEquivalent :
    (fun m : ℕ ↦ (sepCount m : ℝ) * ((sepCount (m + 1) : ℝ) - (sepCount m : ℝ)) /
        (sepCount (2 * m + 1) : ℝ)) ~[atTop]
      (fun m : ℕ ↦ (Nat.largeSchroderAsympConst / Nat.largeSchroderGrowthRate) *
        ((2 : ℝ) / (m : ℝ)) ^ (3 / 2 : ℝ) * (1 - Nat.largeSchroderGrowthRate⁻¹)) := by
  let Cs := Nat.largeSchroderAsympConst / Nat.largeSchroderGrowthRate
  let lam := Nat.largeSchroderGrowthRate
  let u : ℕ → ℝ := fun n ↦ Cs * lam ^ n * (n : ℝ) ^ (-(3 / 2 : ℝ))
  have hratio_sub : Tendsto (fun m : ℕ ↦ 1 - (sepCount m : ℝ) / (sepCount (m + 1) : ℝ))
      atTop (𝓝 (1 - lam⁻¹)) := by
    have h1 : Tendsto (fun m : ℕ ↦ (sepCount m : ℝ) / (sepCount (m + 1) : ℝ))
        atTop (𝓝 lam⁻¹) := by
      have hsch := Nat.tendsto_largeSchroder_ratio.comp (tendsto_sub_atTop_nat 1)
      rw [← Nat.inv_largeSchroderGrowthRate] at hsch
      refine hsch.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with m hm
      rw [Function.comp_apply, sepCount_eq_largeSchroder_pred hm,
        sepCount_eq_largeSchroder_pred (by omega : 1 ≤ m + 1)]
      simp [Nat.sub_add_cancel hm]
    simpa using tendsto_const_nhds.sub h1
  have h1lam_pos : 0 < 1 - lam⁻¹ := by
    dsimp only [lam]
    rw [Nat.inv_largeSchroderGrowthRate]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hlt1 : (2 : ℝ) < 2 * Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
    linarith
  have heq_fac : (fun m : ℕ ↦ 1 - (sepCount m : ℝ) / (sepCount (m + 1) : ℝ)) ~[atTop]
      (fun _ : ℕ ↦ 1 - lam⁻¹) :=
    (isEquivalent_const_iff_tendsto h1lam_pos.ne').mpr hratio_sub
  have hm1 : (fun m : ℕ ↦ (sepCount (m + 1) : ℝ)) ~[atTop] (fun m ↦ u (m + 1)) :=
    sepCount_isEquivalent.comp_tendsto (tendsto_add_atTop_nat 1)
  have h2m1 : (fun m : ℕ ↦ (sepCount (2 * m + 1) : ℝ)) ~[atTop] (fun m ↦ u (2 * m + 1)) :=
    sepCount_isEquivalent.comp_tendsto tendsto_two_mul_add_one_atTop
  have hmain : (fun m : ℕ ↦ (sepCount m : ℝ) * (sepCount (m + 1) : ℝ) /
      (sepCount (2 * m + 1) : ℝ)) ~[atTop]
      (fun m : ℕ ↦ Cs * ((2 : ℝ) / (m : ℝ)) ^ (3 / 2 : ℝ)) := by
    have hquot := (sepCount_isEquivalent.mul hm1).div h2m1
    have hlim2 : Tendsto (fun m : ℕ ↦ (((2 * m + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ (3 / 2 : ℝ))
        atTop (𝓝 ((2 : ℝ) ^ (3 / 2 : ℝ))) := by
      have hbase : Tendsto (fun m : ℕ ↦ ((2 * m + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ))
          atTop (𝓝 2) := by
        have hden : Tendsto (fun m : ℕ ↦ (m : ℝ) + 1) atTop atTop :=
          tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))
        have hlim' : Tendsto (fun m : ℕ ↦ (2 : ℝ) - 1 / ((m : ℝ) + 1)) atTop (𝓝 2) := by
          simpa using (tendsto_const_nhds (x := (2 : ℝ))).sub
            ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hden)
        refine hlim'.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with m hm
        have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        push_cast
        field_simp [hm1_pos.ne']
        ring
      have hcont : ContinuousAt (fun x : ℝ ↦ x ^ (3 / 2 : ℝ)) 2 :=
        Real.continuousAt_rpow_const _ _ (Or.inl (by norm_num))
      simpa [Function.comp_def] using hcont.tendsto.comp hbase
    have heq_pow :
        (fun m : ℕ ↦ (((2 * m + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ (3 / 2 : ℝ)) ~[atTop]
          (fun _ : ℕ ↦ (2 : ℝ) ^ (3 / 2 : ℝ)) :=
      (isEquivalent_const_iff_tendsto (Real.rpow_pos_of_pos (by norm_num) _).ne').mpr hlim2
    have heq_target := (IsEquivalent.refl (u := fun m : ℕ ↦ Cs * (m : ℝ) ^ (-(3 / 2 : ℝ)))).mul
      heq_pow
    have hmatch1 : (fun m : ℕ ↦ u m * u (m + 1) / u (2 * m + 1)) =ᶠ[atTop]
        (fun m : ℕ ↦ Cs * (m : ℝ) ^ (-(3 / 2 : ℝ)) *
          ((((2 * m + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ (3 / 2 : ℝ))) := by
      filter_upwards [eventually_ge_atTop 1] with m hm
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have h2m1_pos : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) := by positivity
      have hCs_ne : Cs ≠ 0 :=
        (div_pos Nat.largeSchroderAsympConst_pos Nat.largeSchroderGrowthRate_pos).ne'
      have hlam_ne : lam ≠ 0 := Nat.largeSchroderGrowthRate_pos.ne'
      dsimp only [u, Pi.div_apply, Pi.mul_apply]
      rw [Real.div_rpow h2m1_pos.le hm1_pos.le,
        Real.rpow_neg h2m1_pos.le, Real.rpow_neg hm1_pos.le]
      have hpow : lam ^ m * lam ^ (m + 1) = lam ^ (2 * m + 1) := by
        rw [← pow_add]
        congr 1
        omega
      rw [← hpow]
      field_simp [hCs_ne, pow_ne_zero m hlam_ne, pow_ne_zero (m + 1) hlam_ne,
        (Real.rpow_pos_of_pos hm1_pos _).ne', (Real.rpow_pos_of_pos h2m1_pos _).ne']
    have hmatch2 : (fun m : ℕ ↦ Cs * (m : ℝ) ^ (-(3 / 2 : ℝ)) * (2 : ℝ) ^ (3 / 2 : ℝ)) =ᶠ[atTop]
        (fun m : ℕ ↦ Cs * ((2 : ℝ) / (m : ℝ)) ^ (3 / 2 : ℝ)) := by
      filter_upwards [eventually_ge_atTop 1] with m hm
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      rw [Real.div_rpow (by norm_num) hm_pos.le, Real.rpow_neg hm_pos.le, div_eq_mul_inv]
      ring
    exact ((hquot.trans (heq_target.congr_left hmatch1.symm)).congr_right hmatch2)
  have hprod := hmain.mul heq_fac
  refine hprod.congr_left ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hpos : (0 : ℝ) < (sepCount (m + 1) : ℝ) :=
    Nat.cast_pos.mpr (sepCount_pos_of_pos (by omega))
  simp only [Pi.mul_apply]
  field_simp [hpos.ne']

private lemma tendsto_sepCount_second_diff_div :
    Tendsto (fun n : ℕ ↦
        1 - 2 * ((sepCount (n - 1) : ℝ) / (sepCount n : ℝ)) +
          ((sepCount (n - 2) : ℝ) / (sepCount n : ℝ)))
      atTop (𝓝 (12 - 8 * Real.sqrt 2)) := by
  let ρ := 3 - 2 * Real.sqrt 2
  have hratio1 : Tendsto (fun n : ℕ ↦ (sepCount (n - 1) : ℝ) / (sepCount n : ℝ))
      atTop (𝓝 ρ) := by
    refine (Nat.tendsto_largeSchroder_ratio.comp (tendsto_sub_atTop_nat 2)).congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    rw [Function.comp_apply, sepCount_eq_largeSchroder_pred (by omega : 1 ≤ n - 1),
      sepCount_eq_largeSchroder_pred (by omega : 1 ≤ n),
      show n - 2 + 1 = n - 1 by omega, show n - 1 - 1 = n - 2 by omega]
  have hratio2 : Tendsto (fun n : ℕ ↦ (sepCount (n - 2) : ℝ) / (sepCount (n - 1) : ℝ))
      atTop (𝓝 ρ) := by
    refine (Nat.tendsto_largeSchroder_ratio.comp (tendsto_sub_atTop_nat 3)).congr' ?_
    filter_upwards [eventually_ge_atTop 3] with n hn
    rw [Function.comp_apply, sepCount_eq_largeSchroder_pred (by omega : 1 ≤ n - 2),
      sepCount_eq_largeSchroder_pred (by omega : 1 ≤ n - 1),
      show n - 3 + 1 = n - 2 by omega, show n - 2 - 1 = n - 3 by omega,
      show n - 1 - 1 = n - 2 by omega]
  have hlim : Tendsto (fun n : ℕ ↦
      1 - 2 * ((sepCount (n - 1) : ℝ) / (sepCount n : ℝ)) +
        ((sepCount (n - 2) : ℝ) / (sepCount (n - 1) : ℝ)) *
          ((sepCount (n - 1) : ℝ) / (sepCount n : ℝ)))
      atTop (𝓝 (1 - 2 * ρ + ρ * ρ)) :=
    (tendsto_const_nhds.sub (tendsto_const_nhds.mul hratio1)).add (hratio2.mul hratio1)
  have hval : 1 - 2 * ρ + ρ * ρ = 12 - 8 * Real.sqrt 2 := by
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    dsimp only [ρ]
    linear_combination 4 * hsq
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hne : (sepCount (n - 1) : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (sepCount_pos_of_pos (by omega))).ne'
  rw [div_mul_div_cancel₀ hne]

private lemma twelve_sub_eight_sqrt2_lt : 12 - 8 * Real.sqrt 2 < (0.69 : ℝ) := by
  have hsq : (11.31 : ℝ) ^ 2 < (8 * Real.sqrt 2) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hlt : (11.31 : ℝ) < 8 * Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
  linarith

/-- Asymptotic proportion bounds: there exists `β > 0` such that
`β * n^(-3/2) ≤ b_n / s_n ≤ 0.69` for sufficiently large `n`. -/
theorem sepDerCount_div_sepCount_bounds :
    ∃ β : ℝ, 0 < β ∧ ∀ᶠ n : ℕ in atTop,
      β * (n : ℝ) ^ (-(3 / 2 : ℝ)) ≤ (sepDerCount n : ℝ) / (sepCount n : ℝ) ∧
        (sepDerCount n : ℝ) / (sepCount n : ℝ) ≤ 0.69 := by
  let Cs := Nat.largeSchroderAsympConst / Nat.largeSchroderGrowthRate
  have hCs_pos : 0 < Cs := div_pos Nat.largeSchroderAsympConst_pos Nat.largeSchroderGrowthRate_pos
  have hlam_pos : 0 < Nat.largeSchroderGrowthRate := Nat.largeSchroderGrowthRate_pos
  have h1lam_pos : 0 < 1 - Nat.largeSchroderGrowthRate⁻¹ := by
    rw [Nat.inv_largeSchroderGrowthRate]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have : (2 : ℝ) < 2 * Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
    linarith
  have heven_lim : Tendsto (fun m : ℕ ↦
      ((sepCount m : ℝ) ^ 2 / (sepCount (2 * m) : ℝ)) /
        ((2 * m : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) atTop (𝓝 (8 * Cs)) := by
    have hv_ne : ∀ᶠ m : ℕ in atTop, Cs * ((2 : ℝ) / (m : ℝ)) ^ (3 / 2 : ℝ) ≠ 0 := by
      filter_upwards [eventually_ge_atTop 1] with m hm
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      exact mul_ne_zero hCs_pos.ne' (Real.rpow_pos_of_pos (div_pos (by norm_num) hm_pos) _).ne'
    have hr :=
      (isEquivalent_iff_tendsto_one hv_ne).mp sepCount_sq_div_sepCount_two_mul_isEquivalent
    have hmul := hr.mul tendsto_const_nhds (b := 8 * Cs)
    rw [one_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have h2m_rpow : ((2 * m : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) =
        (2 : ℝ) ^ (-(3 / 2 : ℝ)) * (m : ℝ) ^ (-(3 / 2 : ℝ)) := by
      push_cast
      exact Real.mul_rpow (by norm_num) hm_pos.le
    have h23 : (2 : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (3 / 2 : ℝ) = 8 := by
      rw [← Real.rpow_add (by norm_num)]
      norm_num
    simp only [Pi.div_apply]
    rw [h2m_rpow, Real.div_rpow (by norm_num) hm_pos.le, Real.rpow_neg hm_pos.le,
      Real.rpow_neg (by norm_num)]
    have hrpow2 : (2 : ℝ) ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
    have hrpowm : (m : ℝ) ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hm_pos _).ne'
    calc ((sepCount m : ℝ) ^ 2 / (sepCount (2 * m) : ℝ)) /
          (Cs * ((2 : ℝ) ^ (3 / 2 : ℝ) / (m : ℝ) ^ (3 / 2 : ℝ))) * (8 * Cs)
        = ((sepCount m : ℝ) ^ 2 / (sepCount (2 * m) : ℝ)) *
            ((m : ℝ) ^ (3 / 2 : ℝ) * ((2 : ℝ) ^ (3 / 2 : ℝ))⁻¹) *
            ((2 : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (3 / 2 : ℝ)) := by
          rw [← h23]
          field_simp [hCs_pos.ne', hrpow2, hrpowm]
      _ = ((sepCount m : ℝ) ^ 2 / (sepCount (2 * m) : ℝ)) /
            (((2 : ℝ) ^ (3 / 2 : ℝ))⁻¹ * ((m : ℝ) ^ (3 / 2 : ℝ))⁻¹) := by
          field_simp [hrpow2, hrpowm]
  have hodd_lim : Tendsto (fun m : ℕ ↦
      ((sepCount m : ℝ) * ((sepCount (m + 1) : ℝ) - (sepCount m : ℝ)) /
          (sepCount (2 * m + 1) : ℝ)) /
        ((2 * m + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)))
      atTop (𝓝 (8 * Cs * (1 - Nat.largeSchroderGrowthRate⁻¹))) := by
    have hv_ne : ∀ᶠ m : ℕ in atTop,
        Cs * ((2 : ℝ) / (m : ℝ)) ^ (3 / 2 : ℝ) * (1 - Nat.largeSchroderGrowthRate⁻¹) ≠ 0 := by
      filter_upwards [eventually_ge_atTop 1] with m hm
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      exact mul_ne_zero (mul_ne_zero hCs_pos.ne'
        (Real.rpow_pos_of_pos (div_pos (by norm_num) hm_pos) _).ne') h1lam_pos.ne'
    have hr := (isEquivalent_iff_tendsto_one hv_ne).mp
      sepCount_mul_sub_div_sepCount_two_mul_add_one_isEquivalent
    have hratio_m : Tendsto (fun m : ℕ ↦ (((2 * m + 1 : ℕ) : ℝ) / (m : ℝ)) ^ (3 / 2 : ℝ))
        atTop (𝓝 ((2 : ℝ) ^ (3 / 2 : ℝ))) := by
      have hbase : Tendsto (fun m : ℕ ↦ ((2 * m + 1 : ℕ) : ℝ) / (m : ℝ)) atTop (𝓝 2) := by
        have hlim' : Tendsto (fun m : ℕ ↦ 2 + 1 / (m : ℝ)) atTop (𝓝 2) := by
          simpa using (tendsto_const_nhds (x := (2 : ℝ))).add
            ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
        refine hlim'.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with m hm
        have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
        push_cast
        field_simp [hm_pos.ne']
      have hcont : ContinuousAt (fun x : ℝ ↦ x ^ (3 / 2 : ℝ)) 2 :=
        Real.continuousAt_rpow_const _ _ (Or.inl (by norm_num))
      simpa [Function.comp_def] using hcont.tendsto.comp hbase
    have hmul := (hr.mul hratio_m).mul
      (tendsto_const_nhds (x := (2 : ℝ) ^ (3 / 2 : ℝ) * Cs * (1 - Nat.largeSchroderGrowthRate⁻¹)))
    have hconst_eq : 1 * (2 : ℝ) ^ (3 / 2 : ℝ) *
        ((2 : ℝ) ^ (3 / 2 : ℝ) * Cs * (1 - Nat.largeSchroderGrowthRate⁻¹)) =
        8 * Cs * (1 - Nat.largeSchroderGrowthRate⁻¹) := by
      have h23 : (2 : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (3 / 2 : ℝ) = 8 := by
        rw [← Real.rpow_add (by norm_num)]
        norm_num
      calc 1 * (2 : ℝ) ^ (3 / 2 : ℝ) *
            ((2 : ℝ) ^ (3 / 2 : ℝ) * Cs * (1 - Nat.largeSchroderGrowthRate⁻¹))
          = ((2 : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (3 / 2 : ℝ)) * Cs *
              (1 - Nat.largeSchroderGrowthRate⁻¹) := by ring
        _ = 8 * Cs * (1 - Nat.largeSchroderGrowthRate⁻¹) := by rw [h23]
    rw [hconst_eq] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have h2m1_pos : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) := by positivity
    simp only [Pi.div_apply]
    rw [Real.div_rpow h2m1_pos.le hm_pos.le, Real.div_rpow (by norm_num) hm_pos.le,
      Real.rpow_neg h2m1_pos.le]
    have h2_ne : (2 : ℝ) ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
    have hm_ne : (m : ℝ) ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hm_pos _).ne'
    have h2m1_ne : ((2 * m + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) ≠ 0 :=
      (Real.rpow_pos_of_pos h2m1_pos _).ne'
    have hlam_sub_ne : Nat.largeSchroderGrowthRate - 1 ≠ 0 := by
      rw [Nat.largeSchroderGrowthRate_def]
      have : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
      linarith
    field_simp [hCs_pos.ne', hlam_pos.ne', hlam_sub_ne, h2_ne, hm_ne, h2m1_ne]
  let c₁ : ℝ := 4 * Cs
  let c₂ : ℝ := 4 * Cs * (1 - Nat.largeSchroderGrowthRate⁻¹)
  let β : ℝ := min c₁ c₂
  have hβ_pos : 0 < β := lt_min (by positivity) (by positivity)
  have hev_even : ∀ᶠ m : ℕ in atTop,
      β * ((2 * m : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) ≤
        (sepDerCount (2 * m) : ℝ) / (sepCount (2 * m) : ℝ) := by
    have hge := heven_lim.eventually (Ici_mem_nhds (by linarith : c₁ < 8 * Cs))
    filter_upwards [eventually_ge_atTop 1, hge] with m hm hlim
    have h2m_pos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by positivity
    have hpow_pos : 0 < ((2 * m : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := Real.rpow_pos_of_pos h2m_pos _
    have hle1 : β * ((2 * m : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) ≤
        c₁ * ((2 * m : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) hpow_pos.le
    have hle2 : c₁ * ((2 * m : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) ≤
        (sepCount m : ℝ) ^ 2 / (sepCount (2 * m) : ℝ) :=
      (le_div_iff₀ hpow_pos).mp hlim
    have hle3 : (sepCount m : ℝ) ^ 2 / (sepCount (2 * m) : ℝ) ≤
        (sepDerCount (2 * m) : ℝ) / (sepCount (2 * m) : ℝ) := by
      gcongr
      exact_mod_cast sepCount_sq_le_sepDerCount_two_mul hm
    exact hle1.trans (hle2.trans hle3)
  have hev_odd : ∀ᶠ m : ℕ in atTop,
      β * ((2 * m + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) ≤
        (sepDerCount (2 * m + 1) : ℝ) / (sepCount (2 * m + 1) : ℝ) := by
    have hc2_lt : c₂ < 8 * Cs * (1 - Nat.largeSchroderGrowthRate⁻¹) := by
      have hpos : 0 < Cs * (1 - Nat.largeSchroderGrowthRate⁻¹) := mul_pos hCs_pos h1lam_pos
      dsimp only [c₂]
      linarith
    have hge := hodd_lim.eventually (Ici_mem_nhds hc2_lt)
    filter_upwards [eventually_ge_atTop 1, hge] with m hm hlim
    have h2m1_pos : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) := by positivity
    have hpow_pos : 0 < ((2 * m + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) :=
      Real.rpow_pos_of_pos h2m1_pos _
    have hle1 : β * ((2 * m + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) ≤
        c₂ * ((2 * m + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) hpow_pos.le
    have hle2 : c₂ * ((2 * m + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) ≤
        (sepCount m : ℝ) * ((sepCount (m + 1) : ℝ) - (sepCount m : ℝ)) /
          (sepCount (2 * m + 1) : ℝ) :=
      (le_div_iff₀ hpow_pos).mp hlim
    have hle3 : (sepCount m : ℝ) * ((sepCount (m + 1) : ℝ) - (sepCount m : ℝ)) /
          (sepCount (2 * m + 1) : ℝ) ≤
        (sepDerCount (2 * m + 1) : ℝ) / (sepCount (2 * m + 1) : ℝ) := by
      have h2s : 2 * sepCount m ≤ sepCount (m + 1) := by
        simpa [Nat.add_sub_cancel] using two_mul_sepCount_pred_le (by omega : 2 ≤ m + 1)
      have hnat := sepCount_mul_sub_le_sepDerCount_two_mul_add_one hm
      have hreal : (sepCount m : ℝ) * ((sepCount (m + 1) : ℝ) - (sepCount m : ℝ)) ≤
          (sepDerCount (2 * m + 1) : ℝ) := by
        have hcast : ((sepCount m * (sepCount (m + 1) - sepCount m) : ℕ) : ℝ) =
            (sepCount m : ℝ) * ((sepCount (m + 1) : ℝ) - (sepCount m : ℝ)) := by
          rw [Nat.cast_mul, Nat.cast_sub (by omega)]
        exact (Nat.cast_le (α := ℝ).mpr hnat).trans_eq' hcast
      gcongr
    exact hle1.trans (hle2.trans hle3)
  rw [eventually_atTop] at hev_even hev_odd
  rcases hev_even with ⟨M₁, hM₁⟩
  rcases hev_odd with ⟨M₂, hM₂⟩
  have hev_lower : ∀ᶠ n : ℕ in atTop,
      β * (n : ℝ) ^ (-(3 / 2 : ℝ)) ≤ (sepDerCount n : ℝ) / (sepCount n : ℝ) := by
    rw [eventually_atTop]
    refine ⟨2 * max M₁ M₂ + 1, fun n hn ↦ ?_⟩
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · exact hM₁ m (by omega)
    · exact hM₂ m (by omega)
  have hev_upper : ∀ᶠ n : ℕ in atTop, (sepDerCount n : ℝ) / (sepCount n : ℝ) ≤ 0.69 := by
    have hlt := tendsto_sepCount_second_diff_div.eventually
      (Iic_mem_nhds twelve_sub_eight_sqrt2_lt)
    filter_upwards [eventually_ge_atTop 3, hlt] with n hn hdiff
    have hsn_pos : (0 : ℝ) < (sepCount n : ℝ) :=
      Nat.cast_pos.mpr (sepCount_pos_of_pos (by omega))
    have hbound := div_le_div_of_nonneg_right (sepDerCount_le_second_diff_real hn) hsn_pos.le
    have hrew : ((sepCount n : ℝ) - 2 * (sepCount (n - 1) : ℝ) + (sepCount (n - 2) : ℝ)) /
        (sepCount n : ℝ) =
        1 - 2 * ((sepCount (n - 1) : ℝ) / (sepCount n : ℝ)) +
          ((sepCount (n - 2) : ℝ) / (sepCount n : ℝ)) := by
      field_simp [hsn_pos.ne']
    exact hbound.trans (hrew.le.trans hdiff)
  exact ⟨β, hβ_pos, hev_lower.and hev_upper⟩

end ProportionBounds

/-! ### Exponential growth rate of `b_n` and `s_n` -/

section ExponentialGrowth

private lemma tendsto_atTop_of_even_odd {f : ℕ → ℝ} {L : ℝ}
    (heven : Tendsto (fun m : ℕ ↦ f (2 * m)) atTop (𝓝 L))
    (hodd : Tendsto (fun m : ℕ ↦ f (2 * m + 1)) atTop (𝓝 L)) :
    Tendsto f atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop] at heven hodd ⊢
  intro ε hε
  obtain ⟨M₁, hM₁⟩ := heven ε hε
  obtain ⟨M₂, hM₂⟩ := hodd ε hε
  refine ⟨2 * max M₁ M₂ + 1, fun n hn ↦ ?_⟩
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · exact hM₁ m (by omega)
  · exact hM₂ m (by omega)

/-- Exponential growth rate: `b_n^{1/n} → λ` and `s_n^{1/n} → λ` where `λ = 3 + 2√2`. -/
theorem tendsto_rpow_sepDerCount_and_sepCount :
    let lam := Nat.largeSchroderGrowthRate
    Tendsto (fun n : ℕ ↦ (sepDerCount n : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 lam) ∧
      Tendsto (fun n : ℕ ↦ (sepCount n : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 lam) := by
  intro lam
  have hlam_pos : 0 < lam := Nat.largeSchroderGrowthRate_pos
  have hs_lim : Tendsto (fun n : ℕ ↦ (sepCount n : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 lam) := by
    have hbase : Tendsto
        (fun n : ℕ ↦ (Nat.largeSchroder (n - 1) : ℝ) ^ (1 / ((n - 1 : ℕ) : ℝ)))
        atTop (𝓝 lam) :=
      Nat.tendsto_rpow_largeSchroder.comp (tendsto_sub_atTop_nat 1)
    have hexp : Tendsto (fun n : ℕ ↦ ((n - 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun n : ℕ ↦ 1 - 1 / (n : ℝ)) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      rw [Nat.cast_sub hn, Nat.cast_one]
      field_simp [hn_pos.ne']
    have hrpow := hbase.rpow hexp (Or.inl hlam_pos.ne')
    rw [Real.rpow_one] at hrpow
    refine hrpow.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hm_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [← Real.rpow_mul (Nat.cast_nonneg _), sepCount_eq_largeSchroder_pred (by omega)]
    congr 1
    field_simp [hm_pos.ne']
  have heven : Tendsto (fun m : ℕ ↦ (sepDerCount (2 * m) : ℝ) ^ (1 / ((2 * m : ℕ) : ℝ)))
      atTop (𝓝 lam) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hs_lim
      (hs_lim.comp tendsto_two_mul_atTop) ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with m hm
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      have hrew : (sepCount m : ℝ) ^ (1 / (m : ℝ)) =
          ((sepCount m : ℝ) ^ (2 : ℕ)) ^ (1 / ((2 * m : ℕ) : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
        congr 1
        push_cast
        field_simp [hm_pos.ne']
      rw [hrew]
      exact Real.rpow_le_rpow (by positivity)
        (by exact_mod_cast sepCount_sq_le_sepDerCount_two_mul hm) (by positivity)
    · filter_upwards with m
      exact Real.rpow_le_rpow (Nat.cast_nonneg _)
        (Nat.cast_le.mpr (sepDerCount_le_sepCount (2 * m))) (by positivity)
  have hodd : Tendsto (fun m : ℕ ↦ (sepDerCount (2 * m + 1) : ℝ) ^ (1 / ((2 * m + 1 : ℕ) : ℝ)))
      atTop (𝓝 lam) := by
    have hexp : Tendsto (fun m : ℕ ↦ ((2 * m : ℕ) : ℝ) / ((2 * m + 1 : ℕ) : ℝ))
        atTop (𝓝 1) := by
      have h1 : Tendsto (fun m : ℕ ↦ (1 + 1 / (2 * (m : ℝ)))⁻¹) atTop (𝓝 1) := by
        have hlim := (tendsto_const_nhds (x := (1 : ℝ))).add
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
            (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)))
        simpa using hlim.inv₀ (by norm_num)
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with m hm
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      push_cast
      field_simp [hm_pos.ne']
    have hlow := hs_lim.rpow hexp (Or.inl hlam_pos.ne')
    rw [Real.rpow_one] at hlow
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow
      (hs_lim.comp tendsto_two_mul_add_one_atTop) ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with m hm
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      have h2s : 2 * sepCount m ≤ sepCount (m + 1) := by
        simpa [Nat.add_sub_cancel] using two_mul_sepCount_pred_le (by omega : 2 ≤ m + 1)
      have hsq_le : sepCount m ^ 2 ≤ sepDerCount (2 * m + 1) := by
        calc sepCount m ^ 2 = sepCount m * sepCount m := sq _
          _ ≤ sepCount m * (sepCount (m + 1) - sepCount m) := Nat.mul_le_mul_left _ (by omega)
          _ ≤ sepDerCount (2 * m + 1) := sepCount_mul_sub_le_sepDerCount_two_mul_add_one hm
      have hrew : ((sepCount m : ℝ) ^ (1 / (m : ℝ))) ^
            (((2 * m : ℕ) : ℝ) / ((2 * m + 1 : ℕ) : ℝ)) =
          ((sepCount m : ℝ) ^ (2 : ℕ)) ^ (1 / ((2 * m + 1 : ℕ) : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
          ← Real.rpow_mul (Nat.cast_nonneg _)]
        congr 1
        push_cast
        field_simp [hm_pos.ne']
      rw [hrew]
      exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hsq_le) (by positivity)
    · filter_upwards with m
      exact Real.rpow_le_rpow (Nat.cast_nonneg _)
        (Nat.cast_le.mpr (sepDerCount_le_sepCount (2 * m + 1))) (by positivity)
  exact ⟨tendsto_atTop_of_even_odd heven hodd, hs_lim⟩

/-- For every `ε ∈ (0, λ)`, `(λ - ε)^n < b_n` for all sufficiently large `n`. -/
theorem eventually_pow_lt_sepDerCount {ε : ℝ} (hε0 : 0 < ε)
    (hεlam : ε < Nat.largeSchroderGrowthRate) :
    ∀ᶠ n : ℕ in atTop, (Nat.largeSchroderGrowthRate - ε) ^ n < (sepDerCount n : ℝ) := by
  have hlim := tendsto_rpow_sepDerCount_and_sepCount.1
  have hev := hlim.eventually (Ioi_mem_nhds (sub_lt_self _ hε0))
  filter_upwards [eventually_ge_atTop 1, hev] with n hn hlt
  have hbase_nn : 0 ≤ Nat.largeSchroderGrowthRate - ε := sub_nonneg.mpr hεlam.le
  have hpow := Real.rpow_lt_rpow hbase_nn hlt (Nat.cast_pos.mpr hn)
  have hrhs : ((sepDerCount n : ℝ) ^ (1 / (n : ℝ))) ^ (n : ℝ) = (sepDerCount n : ℝ) := by
    rw [← Real.rpow_mul (Nat.cast_nonneg _), one_div_mul_cancel (Nat.cast_pos.mpr hn).ne',
      Real.rpow_one]
  rwa [Real.rpow_natCast, hrhs] at hpow

end ExponentialGrowth

/-! ### Conditional consequences of the asymptotic conjecture and estimator -/

section ConjectureConsequences

private lemma sepDerCount_div_sepCount_isEquivalent_of_asymp {C' α : ℝ} (hC' : 0 < C')
    (hasymp : (fun n : ℕ ↦ (sepDerCount n : ℝ)) ~[atTop]
      (fun n : ℕ ↦ C' * Nat.largeSchroderGrowthRate ^ n / (n : ℝ) ^ α)) :
    (fun n : ℕ ↦ (sepDerCount n : ℝ) / (sepCount n : ℝ)) ~[atTop]
      (fun n : ℕ ↦
        (C' / (Nat.largeSchroderAsympConst / Nat.largeSchroderGrowthRate)) *
          (n : ℝ) ^ ((3 / 2 : ℝ) - α)) := by
  let Cs := Nat.largeSchroderAsympConst / Nat.largeSchroderGrowthRate
  have hCs_ne : Cs ≠ 0 :=
    (div_pos Nat.largeSchroderAsympConst_pos Nat.largeSchroderGrowthRate_pos).ne'
  have hlam_ne : Nat.largeSchroderGrowthRate ≠ 0 := Nat.largeSchroderGrowthRate_pos.ne'
  refine (hasymp.div sepCount_isEquivalent).congr_right ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hrpow_sub : (n : ℝ) ^ ((3 / 2 : ℝ) - α) =
      (n : ℝ) ^ (3 / 2 : ℝ) * ((n : ℝ) ^ α)⁻¹ := by
    rw [sub_eq_add_neg, Real.rpow_add hn_pos, Real.rpow_neg hn_pos.le]
  dsimp only [Pi.div_apply, Cs]
  rw [hrpow_sub, Real.rpow_neg hn_pos.le]
  field_simp [hC'.ne', hCs_ne, pow_ne_zero n hlam_ne,
    (Real.rpow_pos_of_pos hn_pos (3 / 2 : ℝ)).ne', (Real.rpow_pos_of_pos hn_pos α).ne']

/-- Conditional `Θ`-order of `b_n / s_n`: if `b_n ~ C' * λ^n / n^α` with `C' > 0`, then
`b_n / s_n = Θ(n^{3/2 - α})`. -/
theorem sepDerCount_div_sepCount_isTheta_of_asymp {C' α : ℝ} (hC' : 0 < C')
    (hasymp : (fun n : ℕ ↦ (sepDerCount n : ℝ)) ~[atTop]
      (fun n : ℕ ↦ C' * Nat.largeSchroderGrowthRate ^ n / (n : ℝ) ^ α)) :
    (fun n : ℕ ↦ (sepDerCount n : ℝ) / (sepCount n : ℝ)) =Θ[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ ((3 / 2 : ℝ) - α)) := by
  let Cs := Nat.largeSchroderAsympConst / Nat.largeSchroderGrowthRate
  have hc_ne : C' / Cs ≠ 0 :=
    (div_pos hC' (div_pos Nat.largeSchroderAsympConst_pos Nat.largeSchroderGrowthRate_pos)).ne'
  have htheta1 := (sepDerCount_div_sepCount_isEquivalent_of_asymp hC' hasymp).isTheta
  have htheta2 : (fun n : ℕ ↦ (C' / Cs) * (n : ℝ) ^ ((3 / 2 : ℝ) - α)) =Θ[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ ((3 / 2 : ℝ) - α)) :=
    (Asymptotics.isTheta_const_mul_left hc_ne).mpr
      (Asymptotics.isTheta_refl (fun n : ℕ ↦ (n : ℝ) ^ ((3 / 2 : ℝ) - α)) atTop)
  exact htheta1.trans htheta2

/-- Conditional `Θ`-order from `PatternPerm.SeparableDerangementAsympConjecture`:
`b_n / s_n = Θ(n^{3/2 - α})` for the conjectured exponent `α ∈ (3/2, 3]`. -/
theorem sepDerCount_div_sepCount_isTheta_of_conjecture
    (h : SeparableDerangementAsympConjecture) :
    ∃ α : ℝ, (3 / 2 : ℝ) < α ∧ α ≤ 3 ∧
      (fun n : ℕ ↦ (sepDerCount n : ℝ) / (sepCount n : ℝ)) =Θ[atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ ((3 / 2 : ℝ) - α)) := by
  rcases separableDerangementAsympConjecture_def.mp h with ⟨C', hC', α, hα1, hα2, hasymp⟩
  have hasymp' : (fun n : ℕ ↦ (sepDerCount n : ℝ)) ~[atTop]
      (fun n : ℕ ↦ C' * Nat.largeSchroderGrowthRate ^ n / (n : ℝ) ^ α) := by
    simpa only [sepDerCount_def, Nat.largeSchroderGrowthRate_def] using hasymp
  exact ⟨α, hα1, hα2, sepDerCount_div_sepCount_isTheta_of_asymp hC' hasymp'⟩

/-- `PatternPerm.SeparableDerangementAsympConjecture` implies `b_n / s_n → 0`. -/
theorem tendsto_sepDerCount_div_sepCount_zero_of_conjecture
    (h : SeparableDerangementAsympConjecture) :
    Tendsto (fun n : ℕ ↦ (sepDerCount n : ℝ) / (sepCount n : ℝ)) atTop (𝓝 0) := by
  rcases separableDerangementAsympConjecture_def.mp h with ⟨C', hC', α, hα1, _, hasymp⟩
  have hasymp' : (fun n : ℕ ↦ (sepDerCount n : ℝ)) ~[atTop]
      (fun n : ℕ ↦ C' * Nat.largeSchroderGrowthRate ^ n / (n : ℝ) ^ α) := by
    simpa only [sepDerCount_def, Nat.largeSchroderGrowthRate_def] using hasymp
  have htheta := sepDerCount_div_sepCount_isTheta_of_asymp hC' hasymp'
  have hzero : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((3 / 2 : ℝ) - α)) atTop (𝓝 0) :=
    ((tendsto_rpow_neg_atTop (by linarith : (0 : ℝ) < -((3 / 2 : ℝ) - α))).comp
      tendsto_natCast_atTop_atTop).congr (fun n ↦ by simp)
  exact htheta.isBigO.trans_tendsto hzero

/-- `PatternPerm.SeparableDerangementAsympConjecture` implies
`PatternPerm.SeparableDerangementRatioZeroConjecture`. -/
theorem separableDerangementRatioZeroConjecture_of_asymp
    (h : SeparableDerangementAsympConjecture) :
    SeparableDerangementRatioZeroConjecture := by
  rw [separableDerangementRatioZeroConjecture_def]
  simpa only [sepDerCount_def, sepCount_def] using
    tendsto_sepDerCount_div_sepCount_zero_of_conjecture h

/-- Doubling ratio asymptotic: given `C' > 0` and `α` witnessing `b_n ~ C' * λ^n / n^α`,
`b_{2n} / b_n ~ λ^n * 2^{-α}`. -/
theorem sepDerCount_double_ratio_isEquivalent_of_conjecture {C' α : ℝ} (hC' : 0 < C')
    (hasymp : (fun n : ℕ ↦ (sepDerCount n : ℝ)) ~[atTop]
      (fun n : ℕ ↦ C' * Nat.largeSchroderGrowthRate ^ n / (n : ℝ) ^ α)) :
    (fun n : ℕ ↦ (sepDerCount (2 * n) : ℝ) / (sepDerCount n : ℝ)) ~[atTop]
      (fun n : ℕ ↦ Nat.largeSchroderGrowthRate ^ n * (2 : ℝ) ^ (-α)) := by
  have h2n := hasymp.comp_tendsto tendsto_two_mul_atTop
  refine (h2n.div hasymp).congr_right ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlam_ne : Nat.largeSchroderGrowthRate ≠ 0 := Nat.largeSchroderGrowthRate_pos.ne'
  have h2n_rpow : ((2 * n : ℕ) : ℝ) ^ α = (2 : ℝ) ^ α * (n : ℝ) ^ α := by
    push_cast
    exact Real.mul_rpow (by norm_num) hn_pos.le
  have hpow : Nat.largeSchroderGrowthRate ^ (2 * n) =
      Nat.largeSchroderGrowthRate ^ n * Nat.largeSchroderGrowthRate ^ n := by
    rw [two_mul, pow_add]
  simp only [Pi.div_apply, Function.comp_def]
  rw [h2n_rpow, hpow, Real.rpow_neg (by norm_num)]
  field_simp [hC'.ne', pow_ne_zero n hlam_ne,
    (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) α).ne',
    (Real.rpow_pos_of_pos hn_pos α).ne']

/-- Natural-logarithm residual for the doubling ratio:
`log (b_{2n} / b_n) - (n log λ - α log 2) → 0`. -/
theorem tendsto_log_double_ratio_residual_of_conjecture {C' α : ℝ} (hC' : 0 < C')
    (hasymp : (fun n : ℕ ↦ (sepDerCount n : ℝ)) ~[atTop]
      (fun n : ℕ ↦ C' * Nat.largeSchroderGrowthRate ^ n / (n : ℝ) ^ α)) :
    Tendsto (fun n : ℕ ↦
        Real.log ((sepDerCount (2 * n) : ℝ) / (sepDerCount n : ℝ)) -
          ((n : ℝ) * Real.log Nat.largeSchroderGrowthRate - α * Real.log 2))
      atTop (𝓝 0) := by
  let w : ℕ → ℝ := fun n ↦ Nat.largeSchroderGrowthRate ^ n * (2 : ℝ) ^ (-α)
  have hw_pos : ∀ n : ℕ, 0 < w n := fun n ↦
    mul_pos (pow_pos Nat.largeSchroderGrowthRate_pos n) (Real.rpow_pos_of_pos (by norm_num) _)
  have heq := sepDerCount_double_ratio_isEquivalent_of_conjecture hC' hasymp
  have hratio : Tendsto (fun n : ℕ ↦ ((sepDerCount (2 * n) : ℝ) / (sepDerCount n : ℝ)) / w n)
      atTop (𝓝 1) :=
    (isEquivalent_iff_tendsto_one (Eventually.of_forall fun n ↦ (hw_pos n).ne')).mp heq
  have hlog : Tendsto
      (fun n : ℕ ↦ Real.log (((sepDerCount (2 * n) : ℝ) / (sepDerCount n : ℝ)) / w n))
      atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp hratio
  have hr_pos : ∀ᶠ n : ℕ in atTop, 0 < (sepDerCount (2 * n) : ℝ) / (sepDerCount n : ℝ) := by
    have hq_pos := hratio.eventually (Ioi_mem_nhds zero_lt_one)
    filter_upwards [hq_pos] with n hqn
    have hmul := mul_pos hqn (hw_pos n)
    rwa [div_mul_cancel₀ _ (hw_pos n).ne'] at hmul
  refine hlog.congr' ?_
  filter_upwards [hr_pos] with n hnr
  have hlog_w : Real.log (w n) =
      (n : ℝ) * Real.log Nat.largeSchroderGrowthRate - α * Real.log 2 := by
    dsimp only [w]
    rw [Real.log_mul (pow_pos Nat.largeSchroderGrowthRate_pos n).ne'
        (Real.rpow_pos_of_pos (by norm_num) _).ne',
      Real.log_pow, Real.log_rpow (by norm_num)]
    ring
  rw [Real.log_div hnr.ne' (hw_pos n).ne', hlog_w]

/-- Estimator convergence: given `C' > 0` and `α` witnessing `b_n ~ C' * λ^n / n^α`, the base-2
logarithmic estimator `n log_2 λ - log_2 (b_{2n} / b_n)` converges to `α`. -/
theorem tendsto_alpha_estimator_of_conjecture {C' α : ℝ} (hC' : 0 < C')
    (hasymp : (fun n : ℕ ↦ (sepDerCount n : ℝ)) ~[atTop]
      (fun n : ℕ ↦ C' * Nat.largeSchroderGrowthRate ^ n / (n : ℝ) ^ α)) :
    Tendsto (fun n : ℕ ↦
        (n : ℝ) * Real.logb 2 Nat.largeSchroderGrowthRate -
          Real.logb 2 ((sepDerCount (2 * n) : ℝ) / (sepDerCount n : ℝ)))
      atTop (𝓝 α) := by
  have hres := tendsto_log_double_ratio_residual_of_conjecture hC' hasymp
  have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  have hlim : Tendsto (fun n : ℕ ↦
      -(Real.log ((sepDerCount (2 * n) : ℝ) / (sepDerCount n : ℝ)) -
          ((n : ℝ) * Real.log Nat.largeSchroderGrowthRate - α * Real.log 2)) /
        Real.log 2 + α)
      atTop (𝓝 α) := by
    have h0 := (hres.neg.div_const (Real.log 2)).add tendsto_const_nhds (b := α)
    simpa only [neg_zero, zero_div, zero_add] using h0
  refine hlim.congr (fun n ↦ ?_)
  simp only [Real.logb]
  field_simp [hlog2_ne]
  ring

end ConjectureConsequences

end Papers.arxiv_2608_27583

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengyang Lu, Yanyong Hong, "On $q$-pre-Lie
   algebras", arXiv:2607.08389v3, https://arxiv.org/abs/2607.08389. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_08389/README.md.
-/

public import Papers.arxiv_2607_08389.WittModuleStructure

import Mathlib.Tactic.LinearCombination

/-!
# Classification of Graded $q$-Pre-Lie Algebra Structures on the Witt Algebra (Section 3.1)

This module completes the classification of graded compatible $q$-pre-Lie algebra structures on
`WittAlgebra ℂ` (`q ≠ 0, 1`, with `q ≠ 0` from Definition 2.1) in Section 3.1 of Chengyang Lu and
Yanyong Hong, "On $q$-pre-Lie algebras" (`arXiv:2607.08389v3`), proved directly over standard Lean
axioms.

## Main declarations

* `not_iso_vAlpha`, `not_iso_vBeta`, `beta_eq_one_sub_of_iso_vAlphaBeta`,
  `not_iso_vAlphaBeta_of_ne`: Lemma `\ref{keylem}` ruling out `V_α`, `V^β`, and `V_{α,β}`
  (`β ≠ 1 - q`).
* `wittParamMul`, `isGradedWittQPreLie_wittParamMul`, `exists_lambda_of_isGradedWittQPreLie`,
  `isGradedWittQPreLie_iff_exists_wittParamMul`: Theorem `\ref{thm-gra-q}` classifying all graded
  compatible $q$-pre-Lie structures on `WittAlgebra ℂ` (`q ≠ 0, 1`) as `(S, ∘_λ)` (matching the
  `q ≠ 0` definition directly).
* `IsQPreLieAlgEquiv`, `isQPreLieAlgEquiv_wittGradedMul_iff`,
  `isQPreLieAlgEquiv_wittParamMul_iff`: Proposition `\ref{pro-isom-iff}` and Theorem L1363–1365
  (`(S, ∘_{λ₁}) ≅ (S, ∘_{λ₂}) ↔ λ₁ = λ₂ ∨ λ₁ = -λ₂`).

## Source correspondence

* `q-pre-Lie_algebras-11-13-Final-1.tex`: Section 3.1
  (`arXiv:2607.08389v3`, lines 1188–1365 within lines 1044–1365), labels `\label{keylem}`, and
  Theorem L1363–1365.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_08389

open LieAlgebra LieModule LinearMap

section ExcludeStandardFamilies

private lemma lieModuleEquiv_map_lie' {R L M N : Type*} [CommRing R] [LieRing L]
    [AddCommGroup M] [Module R M] [LieRingModule L M]
    [AddCommGroup N] [Module R N] [LieRingModule L N]
    (e : M ≃ₗ⁅R,L⁆ N) (x : L) (m : M) : e ⁅x, m⁆ = ⁅x, e m⁆ :=
  e.toLieModuleHom.map_lie x m

private abbrev wittScaledBasis {q : ℂ} {φ : ℤ → ℤ → ℂ}
    (hcompat : IsCompatibleQPreLie q (wittGradedMul φ)) (k : ℤ) : WittScaledRep hcompat :=
  WittScaledRep.ofWitt hcompat (W k : WittAlgebra ℂ)

private lemma wittScaledBasis_ne_zero {q : ℂ} {φ : ℤ → ℤ → ℂ}
    (hcompat : IsCompatibleQPreLie q (wittGradedMul φ)) (k : ℤ) :
    wittScaledBasis hcompat k ≠ 0 := fun h0 ↦
  W_ne_zero k ((WittScaledRep.ofWitt hcompat).injective (h0.trans (map_zero _).symm))

private lemma lie_W0_wittScaledBasis_zero {q : ℂ} {φ : ℤ → ℤ → ℂ}
    (hcompat : IsCompatibleQPreLie q (wittGradedMul φ)) :
    ⁅(W 0 : WittAlgebra ℂ), wittScaledBasis hcompat 0⁆ =
      (q * φ 0 0) • wittScaledBasis hcompat 0 := by
  rw [wittScaledRep_lie_W hcompat 0 0, zero_add]

private lemma wittScaledBasis_zero_support {q : ℂ} {φ : ℤ → ℤ → ℂ}
    (hcompat : IsCompatibleQPreLie q (wittGradedMul φ))
    {M : Type*} [AddCommGroup M] [Module ℂ M] [LieRingModule (WittAlgebra ℂ) M]
    (toFinsupp : M → ℤ →₀ ℂ) (hinj : Function.Injective toFinsupp)
    (hzero : toFinsupp 0 = 0)
    (hsmul : ∀ (c : ℂ) (v : M) (i : ℤ), toFinsupp (c • v) i = c * toFinsupp v i)
    (hW0 : ∀ (v : M) (i : ℤ), toFinsupp ⁅(W 0 : WittAlgebra ℂ), v⁆ i = (i : ℂ) * toFinsupp v i)
    (basis : ℤ → M) (hbasis : ∀ t : ℤ, ∀ c : ℂ, toFinsupp (c • basis t) = Finsupp.single t c)
    (f : WittScaledRep hcompat ≃ₗ⁅ℂ,WittAlgebra ℂ⁆ M) :
    ∃ t : ℤ, q * φ 0 0 = (t : ℂ) ∧
      toFinsupp (f (wittScaledBasis hcompat 0)) t ≠ 0 ∧
      f (wittScaledBasis hcompat 0) = toFinsupp (f (wittScaledBasis hcompat 0)) t • basis t := by
  set e0 := wittScaledBasis hcompat 0
  set lam := q * φ 0 0
  have hf0_ne : f e0 ≠ 0 := fun h0 ↦
    wittScaledBasis_ne_zero hcompat 0 (f.injective (h0.trans (map_zero f).symm))
  have hweight : ∀ i : ℤ, (i : ℂ) * toFinsupp (f e0) i = lam * toFinsupp (f e0) i := fun i ↦ by
    have hbr := lieModuleEquiv_map_lie' f (W 0 : WittAlgebra ℂ) e0
    rw [lie_W0_wittScaledBasis_zero hcompat, map_smul] at hbr
    have hc := congrArg (fun v : M ↦ toFinsupp v i) hbr
    rw [hW0 (f e0) i, hsmul] at hc
    exact hc.symm
  obtain ⟨t, ht⟩ : ∃ t : ℤ, toFinsupp (f e0) t ≠ 0 := by
    by_contra hcon; push Not at hcon
    exact hf0_ne (hinj ((Finsupp.ext fun i ↦ hcon i).trans hzero.symm))
  have hlam_t : lam = (t : ℂ) := mul_right_cancel₀ ht (hweight t).symm
  refine ⟨t, hlam_t, ht, hinj (Finsupp.ext fun i ↦ ?_)⟩
  rw [hbasis t (toFinsupp (f e0) t)]
  by_cases hi : i = t
  · subst hi; simp
  · have hw := hweight i
    rw [hlam_t] at hw
    have hdiff : ((i - t : ℤ) : ℂ) * toFinsupp (f e0) i = 0 := by
      push_cast; linear_combination hw
    have hi0 := (mul_eq_zero.mp hdiff).resolve_left (Int.cast_ne_zero.mpr (sub_ne_zero.mpr hi))
    simp [hi, hi0]

private lemma add_ne_zero_of_gt_abs {N : ℕ} {t k : ℤ}
    (hNt : ((|t| : ℤ) : ℝ) ≤ (N : ℝ)) (hk : (N : ℤ) < k) : k + t ≠ 0 := by
  have h1 : (N : ℝ) < (k : ℝ) := by exact_mod_cast hk
  intro h0
  have h3 : (k : ℝ) ≤ ((|t| : ℤ) : ℝ) := by
    exact_mod_cast (show k ≤ |t| by rw [show k = -t by omega]; exact neg_le_abs t)
  linarith

/-- Lemma `\ref{keylem}` (part 1): `WittScaledRep hcompat` is not isomorphic to `V_α` for any
`α : ℂ`. -/
theorem not_iso_vAlpha {q : ℂ} (hq0 : q ≠ 0) (hq1 : q ≠ 1) {φ : ℤ → ℤ → ℂ}
    (hcompat : IsCompatibleQPreLie q (wittGradedMul φ)) (α : ℂ) :
    IsEmpty (WittScaledRep hcompat ≃ₗ⁅ℂ,WittAlgebra ℂ⁆ WittVAlpha ℂ α) := by
  refine ⟨fun f ↦ ?_⟩
  let lam : ℂ := q * φ 0 0
  have hlam_def : lam = q * φ 0 0 := rfl
  let eW := wittScaledBasis hcompat
  have heW_ne := wittScaledBasis_ne_zero hcompat
  obtain ⟨t, hlam_t, ht, hf0_single⟩ := wittScaledBasis_zero_support hcompat
    (fun v : WittVAlpha ℂ α ↦ v.toFinsupp) (fun _ _ h ↦ WittVAlpha.ext h) (by simp)
    (fun c v i ↦ by simp) lie_W_zero_vAlpha_toFinsupp vAlpha (fun t c ↦ by ext i; simp) f
  change lam = (t : ℂ) at hlam_t
  by_cases ht0 : t = 0
  · subst ht0
    simp only [Int.cast_zero] at hlam_t
    have hphi00 : φ 0 0 = 0 := (mul_eq_zero.mp (hlam_def.symm.trans hlam_t)).resolve_left hq0
    have hf_m : ∀ m : ℤ, m ≠ 0 →
        f (eW m) = ((1 - q)⁻¹ * (α + (m : ℂ)) * (f (eW 0)).toFinsupp 0) • vAlpha m := by
      intro m hm
      have hbr := lieModuleEquiv_map_lie' f (W m : WittAlgebra ℂ) (eW 0)
      dsimp only [eW] at hbr ⊢
      rw [wittScaledRep_lie_W hcompat m 0, add_zero, map_smul, hf0_single, lie_smul,
        lie_vAlpha_zero] at hbr
      have hqm : q * φ m 0 = (1 - q) * (m : ℂ) := by
        have hf := wittGraded_formula hq1 hcompat m
        rw [hphi00, mul_zero, zero_add] at hf
        exact hf.symm
      rw [hqm, smul_smul] at hbr
      have hne : (1 - q) * (m : ℂ) ≠ 0 :=
        mul_ne_zero (sub_ne_zero.mpr hq1.symm) (Int.cast_ne_zero.mpr hm)
      have hbr' := congrArg (((1 - q) * (m : ℂ))⁻¹ • ·) hbr
      rw [smul_smul, inv_mul_cancel₀ hne, one_smul, smul_smul] at hbr'
      rw [hbr']
      refine congrArg (· • vAlpha m) ?_
      field_simp [sub_ne_zero.mpr hq1.symm, Int.cast_ne_zero.mpr hm]
    have hphi_eq : ∀ m n : ℤ, m ≠ 0 → n ≠ 0 → m + n ≠ 0 → α + ((m + n : ℤ) : ℂ) ≠ 0 →
        q * φ n m = ((α + (m : ℂ)) * ((m + n : ℤ) : ℂ)) / (α + ((m + n : ℤ) : ℂ)) := by
      intro m n hm hn hmn hamn
      have hbr := lieModuleEquiv_map_lie' f (W n : WittAlgebra ℂ) (eW m)
      have hbr_lhs : ⁅(W n : WittAlgebra ℂ), eW m⁆ = (q * φ n m) • eW (m + n) := by
        dsimp only [eW]; rw [wittScaledRep_lie_W hcompat n m, add_comm n m]
      rw [hbr_lhs, map_smul, hf_m (m + n) hmn, hf_m m hm, lie_smul, lie_vAlpha_of_ne_zero n hm,
        add_comm n m, smul_smul, smul_smul] at hbr
      have hc := congrArg (fun v : WittVAlpha ℂ α ↦ v.toFinsupp (m + n)) hbr
      simp only [WittVAlpha.toFinsupp_smul, toFinsupp_vAlpha, Finsupp.smul_single, smul_eq_mul,
        mul_one, Finsupp.single_eq_same] at hc
      have h1q : (1 - q)⁻¹ ≠ 0 := inv_ne_zero (sub_ne_zero.mpr hq1.symm)
      have hc1 : (1 - q)⁻¹ * (f (eW 0)).toFinsupp 0 *
          (q * φ n m * (α + ((m + n : ℤ) : ℂ))) =
          (1 - q)⁻¹ * (f (eW 0)).toFinsupp 0 * ((α + (m : ℂ)) * ((m + n : ℤ) : ℂ)) := by
        field_simp [hamn] at hc ⊢
        push_cast at hc ⊢
        linear_combination hc
      have hcancel := mul_left_cancel₀ (mul_ne_zero h1q ht) hc1
      field_simp [hamn]
      exact hcancel
    obtain ⟨N, hN⟩ := exists_nat_gt ‖α‖
    have hpair : ∀ k : ℕ, N < k →
        q * ((α + ((k + 1 : ℤ) : ℂ)) * (((k : ℤ) - 1) : ℂ)) =
          (((k + 1 : ℤ) : ℂ)) * (((k : ℤ) - 1) : ℂ) := by
      intro k hk
      have hk_pos : (k : ℤ) ≠ 0 := by omega
      have h1_ne : (1 : ℤ) ≠ 0 := by decide
      have hkp1_ne : (k : ℤ) + 1 ≠ 0 := by omega
      have hakp1 : α + (((k : ℤ) + 1 : ℤ) : ℂ) ≠ 0 := by
        intro h0
        have habs : (k : ℝ) + 1 ≤ ‖-(((k : ℤ) + 1 : ℤ) : ℂ)‖ := by
          rw [norm_neg, Complex.norm_intCast]
          exact_mod_cast le_abs_self ((k : ℤ) + 1)
        rw [← eq_neg_of_add_eq_zero_left h0] at habs
        have hlt : (N : ℝ) < (k : ℝ) := Nat.cast_lt.mpr hk
        linarith
      have h1 := hphi_eq (k : ℤ) 1 hk_pos h1_ne hkp1_ne hakp1
      have h2 := hphi_eq 1 (k : ℤ) h1_ne hk_pos (by omega)
        (by rw [add_comm (1 : ℤ) (k : ℤ)]; exact hakp1)
      have hdiff := (isCompatibleQPreLie_wittGradedMul_iff hq0 φ).mp hcompat |>.1 (k : ℤ) 1
      have hqdiff : q * φ (k : ℤ) 1 - q * φ 1 (k : ℤ) = q * ((1 - (k : ℤ) : ℤ) : ℂ) := by
        linear_combination q * hdiff
      rw [h1, h2, add_comm (1 : ℤ) (k : ℤ)] at hqdiff
      have hc' := congrArg (· * (α + (((k : ℤ) + 1 : ℤ) : ℂ))) hqdiff
      rw [sub_mul, div_mul_cancel₀ _ hakp1, div_mul_cancel₀ _ hakp1] at hc'
      push_cast at hc' ⊢
      linear_combination hc'
    have hp1 := hpair (N + 2) (by omega)
    have hp2 := hpair (N + 3) (by omega)
    have hk1_ne : ((((N + 2 : ℕ) : ℤ) - 1 : ℤ) : ℂ) ≠ 0 := by
      exact_mod_cast (by omega : ((N + 2 : ℕ) : ℤ) - 1 ≠ 0)
    have hk2_ne : ((((N + 3 : ℕ) : ℤ) - 1 : ℤ) : ℂ) ≠ 0 := by
      exact_mod_cast (by omega : ((N + 3 : ℕ) : ℤ) - 1 ≠ 0)
    rw [← mul_assoc] at hp1 hp2
    push_cast at hp1 hp2 hk1_ne hk2_ne
    have heq1 : q * (α + (((N + 2 : ℕ) : ℤ) + 1 : ℤ)) = (((N + 2 : ℕ) : ℤ) + 1 : ℤ) := by
      push_cast; exact mul_right_cancel₀ hk1_ne hp1
    have heq2 : q * (α + (((N + 3 : ℕ) : ℤ) + 1 : ℤ)) = (((N + 3 : ℕ) : ℤ) + 1 : ℤ) := by
      push_cast; exact mul_right_cancel₀ hk2_ne hp2
    have hsub : q * 1 = 1 := by
      push_cast at heq1 heq2
      linear_combination heq2 - heq1
    rw [mul_one] at hsub
    exact hq1 hsub
  · have hbr := lieModuleEquiv_map_lie' f (W (-t) : WittAlgebra ℂ) (eW 0)
    have hbr_lhs : ⁅(W (-t) : WittAlgebra ℂ), eW 0⁆ = (q * φ (-t) 0) • eW (-t) := by
      dsimp only [eW]; rw [wittScaledRep_lie_W hcompat (-t) 0, add_zero]
    rw [hbr_lhs, map_smul, hf0_single, lie_smul,
      lie_vAlpha_of_ne_zero (-t) ht0, neg_add_cancel, Int.cast_zero, zero_smul, smul_zero] at hbr
    have hqt : q * φ (-t) 0 = (q * t : ℂ) := by
      have hf := wittGraded_formula hq1 hcompat (-t)
      rw [← hlam_def, hlam_t] at hf
      push_cast at hf ⊢
      linear_combination hf.symm
    rw [hqt] at hbr
    have hqt_ne : (q * (t : ℂ)) ≠ 0 := mul_ne_zero hq0 (Int.cast_ne_zero.mpr ht0)
    have hf_mt0 : f (eW (-t)) = 0 := (smul_eq_zero.mp hbr).resolve_left hqt_ne
    exact heW_ne (-t) (f.injective (hf_mt0.trans (map_zero f).symm))

/-- Lemma `\ref{keylem}` (part 2): `WittScaledRep hcompat` is not isomorphic to `V^β` for any
`β : ℂ`. -/
theorem not_iso_vBeta {q : ℂ} (hq0 : q ≠ 0) (hq1 : q ≠ 1) {φ : ℤ → ℤ → ℂ}
    (hcompat : IsCompatibleQPreLie q (wittGradedMul φ)) (β : ℂ) :
    IsEmpty (WittScaledRep hcompat ≃ₗ⁅ℂ,WittAlgebra ℂ⁆ WittVBeta ℂ β) := by
  refine ⟨fun f ↦ ?_⟩
  let lam : ℂ := q * φ 0 0
  have hlam_def : lam = q * φ 0 0 := rfl
  let eW := wittScaledBasis hcompat
  have heW_ne := wittScaledBasis_ne_zero hcompat
  obtain ⟨t, hlam_t, ht, hf0_single⟩ := wittScaledBasis_zero_support hcompat
    (fun v : WittVBeta ℂ β ↦ v.toFinsupp) (fun _ _ h ↦ WittVBeta.ext h) (by simp)
    (fun c v i ↦ by simp) lie_W_zero_vBeta_toFinsupp vBeta (fun t c ↦ by ext i; simp) f
  change lam = (t : ℂ) at hlam_t
  by_cases ht0 : t = 0
  · subst ht0
    simp only [Int.cast_zero] at hlam_t
    have hphi00 : φ 0 0 = 0 := (mul_eq_zero.mp (hlam_def.symm.trans hlam_t)).resolve_left hq0
    have hbr := lieModuleEquiv_map_lie' f (W 1 : WittAlgebra ℂ) (eW 0)
    have hbr_lhs : ⁅(W 1 : WittAlgebra ℂ), eW 0⁆ = (q * φ 1 0) • eW 1 := by
      dsimp only [eW]; rw [wittScaledRep_lie_W hcompat 1 0, add_zero]
    rw [hbr_lhs, map_smul, hf0_single, lie_smul,
      lie_vBeta_of_add_ne_zero (by decide), Int.cast_zero, zero_smul, smul_zero] at hbr
    have hq1_eq : q * φ 1 0 = 1 - q := by
      have hf := wittGraded_formula hq1 hcompat 1
      rw [hphi00, mul_zero, zero_add, Int.cast_one, mul_one] at hf
      exact hf.symm
    rw [hq1_eq] at hbr
    have hf1_0 : f (eW 1) = 0 :=
      (smul_eq_zero.mp hbr).resolve_left (sub_ne_zero.mpr hq1.symm)
    exact heW_ne 1 (f.injective (hf1_0.trans (map_zero f).symm))
  · have ht_ne : (t : ℂ) ≠ 0 := Int.cast_ne_zero.mpr ht0
    have hf_m : ∀ m : ℤ, m + t ≠ 0 → (t : ℂ) + (1 - q) * (m : ℂ) ≠ 0 →
        f (eW m) = (((t : ℂ) * (f (eW 0)).toFinsupp t) / ((t : ℂ) + (1 - q) * (m : ℂ))) •
            vBeta (m + t) := by
      intro m hmt hden
      have hbr := lieModuleEquiv_map_lie' f (W m : WittAlgebra ℂ) (eW 0)
      have hbr_lhs : ⁅(W m : WittAlgebra ℂ), eW 0⁆ = (q * φ m 0) • eW m := by
        dsimp only [eW]; rw [wittScaledRep_lie_W hcompat m 0, add_zero]
      rw [hbr_lhs, map_smul, hf0_single, lie_smul,
        lie_vBeta_of_add_ne_zero hmt, smul_smul] at hbr
      have hqm : q * φ m 0 = (t : ℂ) + (1 - q) * (m : ℂ) := by
        have hf := wittGraded_formula hq1 hcompat m
        rw [← hlam_def, hlam_t] at hf
        exact hf.symm
      rw [hqm] at hbr
      have hbr' := congrArg (((t : ℂ) + (1 - q) * (m : ℂ))⁻¹ • ·) hbr
      rw [smul_smul, inv_mul_cancel₀ hden, one_smul, smul_smul] at hbr'
      rw [hbr']
      refine congrArg (· • vBeta (m + t)) ?_
      rw [mul_comm ((f (eW 0)).toFinsupp t) (t : ℂ), inv_mul_eq_div]
    have hphi_eq : ∀ m n : ℤ, m + t ≠ 0 → n + t ≠ 0 → m + n + t ≠ 0 →
        (t : ℂ) + (1 - q) * (m : ℂ) ≠ 0 →
        (t : ℂ) + (1 - q) * (n : ℂ) ≠ 0 →
        (t : ℂ) + (1 - q) * ((m + n : ℤ) : ℂ) ≠ 0 →
        q * φ n m = (((m + t : ℤ) : ℂ) * ((t : ℂ) + (1 - q) * ((m + n : ℤ) : ℂ))) /
          ((t : ℂ) + (1 - q) * (m : ℂ)) := by
      intro m n hmt hnt hmnt hdm _hdn hdmn
      have hbr := lieModuleEquiv_map_lie' f (W n : WittAlgebra ℂ) (eW m)
      have hbr_lhs : ⁅(W n : WittAlgebra ℂ), eW m⁆ = (q * φ n m) • eW (m + n) := by
        dsimp only [eW]; rw [wittScaledRep_lie_W hcompat n m, add_comm n m]
      rw [hbr_lhs, map_smul, hf_m (m + n) hmnt hdmn, hf_m m hmt hdm, lie_smul,
        lie_vBeta_of_add_ne_zero (by omega), show n + (m + t) = m + n + t by omega,
        smul_smul, smul_smul] at hbr
      have hc := congrArg (fun v : WittVBeta ℂ β ↦ v.toFinsupp (m + n + t)) hbr
      simp only [WittVBeta.toFinsupp_smul, toFinsupp_vBeta, Finsupp.smul_single, smul_eq_mul,
        mul_one, Finsupp.single_eq_same] at hc
      have hmul_eq :
          (q * φ n m * ((t : ℂ) + (1 - q) * (m : ℂ))) *
            ((t : ℂ) * (f (eW 0)).toFinsupp t) =
          (((m + t : ℤ) : ℂ) * ((t : ℂ) + (1 - q) * ((m + n : ℤ) : ℂ))) *
            ((t : ℂ) * (f (eW 0)).toFinsupp t) := by
        have hc' := congrArg (· * (((t : ℂ) + (1 - q) * ((m + n : ℤ) : ℂ)) *
          ((t : ℂ) + (1 - q) * (m : ℂ)))) hc
        have h1 :
            (q * φ n m * (((t : ℂ) * (f (eW 0)).toFinsupp t) /
              ((t : ℂ) + (1 - q) * ((m + n : ℤ) : ℂ)))) *
              (((t : ℂ) + (1 - q) * ((m + n : ℤ) : ℂ)) *
                ((t : ℂ) + (1 - q) * (m : ℂ))) =
            (q * φ n m * ((t : ℂ) + (1 - q) * (m : ℂ))) *
              ((t : ℂ) * (f (eW 0)).toFinsupp t) := by
          calc
            _ = q * φ n m * ((((t : ℂ) * (f (eW 0)).toFinsupp t) /
                  ((t : ℂ) + (1 - q) * ((m + n : ℤ) : ℂ))) *
                  ((t : ℂ) + (1 - q) * ((m + n : ℤ) : ℂ))) *
                  ((t : ℂ) + (1 - q) * (m : ℂ)) := by ring
            _ = q * φ n m * ((t : ℂ) * (f (eW 0)).toFinsupp t) *
                  ((t : ℂ) + (1 - q) * (m : ℂ)) := by rw [div_mul_cancel₀ _ hdmn]
            _ = _ := by ring
        have h2 :
            ((((t : ℂ) * (f (eW 0)).toFinsupp t) / ((t : ℂ) + (1 - q) * (m : ℂ))) *
              ((m + t : ℤ) : ℂ)) *
              (((t : ℂ) + (1 - q) * ((m + n : ℤ) : ℂ)) *
                ((t : ℂ) + (1 - q) * (m : ℂ))) =
            (((m + t : ℤ) : ℂ) * ((t : ℂ) + (1 - q) * ((m + n : ℤ) : ℂ))) *
              ((t : ℂ) * (f (eW 0)).toFinsupp t) := by
          calc
            _ = ((((t : ℂ) * (f (eW 0)).toFinsupp t) / ((t : ℂ) + (1 - q) * (m : ℂ))) *
                  ((t : ℂ) + (1 - q) * (m : ℂ))) *
                  ((m + t : ℤ) : ℂ) * ((t : ℂ) + (1 - q) * ((m + n : ℤ) : ℂ)) := by ring
            _ = ((t : ℂ) * (f (eW 0)).toFinsupp t) *
                  ((m + t : ℤ) : ℂ) * ((t : ℂ) + (1 - q) * ((m + n : ℤ) : ℂ)) := by
                rw [div_mul_cancel₀ _ hdm]
            _ = _ := by ring
        rwa [h1, h2] at hc'
      have hprod_eq :
          q * φ n m * ((t : ℂ) + (1 - q) * (m : ℂ)) =
          ((m + t : ℤ) : ℂ) * ((t : ℂ) + (1 - q) * ((m + n : ℤ) : ℂ)) :=
        mul_right_cancel₀ (mul_ne_zero ht_ne ht) hmul_eq
      exact (eq_div_iff hdm).mpr hprod_eq
    obtain ⟨N, hN⟩ := exists_nat_gt (‖(t : ℂ) / (1 - q)‖ + ((|t| : ℤ) : ℝ))
    let m : ℤ := (N : ℤ) + 1
    let n : ℤ := (N : ℤ) + 2
    have hden_ne : ∀ k : ℤ, (N : ℤ) < k → (t : ℂ) + (1 - q) * (k : ℂ) ≠ 0 := fun k hk h0 ↦ by
      have h1q_ne : (1 - q : ℂ) ≠ 0 := sub_ne_zero.mpr hq1.symm
      have hk_eq : (k : ℂ) = -((t : ℂ) / (1 - q)) := by
        field_simp [h1q_ne]
        linear_combination h0
      have habs : (k : ℝ) ≤ ‖(k : ℂ)‖ := by
        rw [Complex.norm_intCast]; exact le_abs_self (k : ℝ)
      rw [hk_eq, norm_neg] at habs
      have hlt : (N : ℝ) < (k : ℝ) := by exact_mod_cast hk
      have hnonneg : (0 : ℝ) ≤ ((|t| : ℤ) : ℝ) := by exact_mod_cast abs_nonneg t
      linarith
    have hNt : ((|t| : ℤ) : ℝ) ≤ (N : ℝ) := by
      have := norm_nonneg ((t : ℂ) / (1 - q))
      linarith
    have hmt : m + t ≠ 0 := add_ne_zero_of_gt_abs hNt (by omega)
    have hnt : n + t ≠ 0 := add_ne_zero_of_gt_abs hNt (by omega)
    have hmnt : m + n + t ≠ 0 := add_ne_zero_of_gt_abs hNt (by omega)
    have hdm := hden_ne m (by omega)
    have hdn := hden_ne n (by omega)
    have hdmn := hden_ne (m + n) (by omega)
    have h1 := hphi_eq m n hmt hnt hmnt hdm hdn hdmn
    have h2 := hphi_eq n m hnt hmt (by omega) hdn hdm (by rw [add_comm n m]; exact hdmn)
    have hdiff := (isCompatibleQPreLie_wittGradedMul_iff hq0 φ).mp hcompat |>.1 m n
    have hqdiff : q * φ m n - q * φ n m = q * ((n - m : ℤ) : ℂ) := by
      linear_combination q * hdiff
    rw [h1, h2, add_comm n m] at hqdiff
    have hcross : ((t : ℂ) + (1 - q) * ((m + n : ℤ) : ℂ)) *
        (((n + t : ℤ) : ℂ) * ((t : ℂ) + (1 - q) * (m : ℂ)) -
          ((m + t : ℤ) : ℂ) * ((t : ℂ) + (1 - q) * (n : ℂ))) =
        q * ((n - m : ℤ) : ℂ) * ((t : ℂ) + (1 - q) * (n : ℂ)) *
          ((t : ℂ) + (1 - q) * (m : ℂ)) := by
      have hc' := congrArg (((t : ℂ) + (1 - q) * (m : ℂ)) *
        ((t : ℂ) + (1 - q) * (n : ℂ)) * ·) hqdiff
      have hlhs :
          (((t : ℂ) + (1 - q) * (m : ℂ)) * ((t : ℂ) + (1 - q) * (n : ℂ))) *
            ((((n + t : ℤ) : ℂ) * ((t : ℂ) + (1 - q) * ((m + n : ℤ) : ℂ))) /
                ((t : ℂ) + (1 - q) * (n : ℂ)) -
              (((m + t : ℤ) : ℂ) * ((t : ℂ) + (1 - q) * ((m + n : ℤ) : ℂ))) /
                ((t : ℂ) + (1 - q) * (m : ℂ))) =
          ((t : ℂ) + (1 - q) * ((m + n : ℤ) : ℂ)) *
            (((n + t : ℤ) : ℂ) * ((t : ℂ) + (1 - q) * (m : ℂ)) -
              ((m + t : ℤ) : ℂ) * ((t : ℂ) + (1 - q) * (n : ℂ))) := by
        calc
          _ = (((((n + t : ℤ) : ℂ) * ((t : ℂ) + (1 - q) * ((m + n : ℤ) : ℂ))) /
                  ((t : ℂ) + (1 - q) * (n : ℂ))) * ((t : ℂ) + (1 - q) * (n : ℂ))) *
                  ((t : ℂ) + (1 - q) * (m : ℂ)) -
                (((((m + t : ℤ) : ℂ) * ((t : ℂ) + (1 - q) * ((m + n : ℤ) : ℂ))) /
                  ((t : ℂ) + (1 - q) * (m : ℂ))) * ((t : ℂ) + (1 - q) * (m : ℂ))) *
                  ((t : ℂ) + (1 - q) * (n : ℂ)) := by ring
          _ = (((n + t : ℤ) : ℂ) * ((t : ℂ) + (1 - q) * ((m + n : ℤ) : ℂ))) *
                  ((t : ℂ) + (1 - q) * (m : ℂ)) -
                (((m + t : ℤ) : ℂ) * ((t : ℂ) + (1 - q) * ((m + n : ℤ) : ℂ))) *
                  ((t : ℂ) + (1 - q) * (n : ℂ)) := by
              rw [div_mul_cancel₀ _ hdn, div_mul_cancel₀ _ hdm]
          _ = _ := by ring
      rw [hlhs] at hc'
      linear_combination hc'
    have hpoly : (t : ℂ) * ((t : ℂ) + (1 - q) * ((m + n : ℤ) : ℂ)) =
        ((t : ℂ) + (1 - q) * (n : ℂ)) * ((t : ℂ) + (1 - q) * (m : ℂ)) := by
      have hfac : q * ((n - m : ℤ) : ℂ) *
          ((t : ℂ) * ((t : ℂ) + (1 - q) * ((m + n : ℤ) : ℂ)) -
            ((t : ℂ) + (1 - q) * (n : ℂ)) * ((t : ℂ) + (1 - q) * (m : ℂ))) = 0 := by
        push_cast at hcross ⊢
        linear_combination hcross
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left
        (mul_ne_zero hq0 (Int.cast_ne_zero.mpr (by omega))))
    have hmn0 : (1 - q) ^ 2 * (m : ℂ) * (n : ℂ) = 0 := by
      push_cast at hpoly ⊢
      linear_combination -hpoly
    have hm_ne : (m : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
    have hn_ne : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
    have h1q_sq : (1 - q) ^ 2 = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp hmn0).resolve_right hn_ne)).resolve_right hm_ne
    exact hq1 (sub_eq_zero.mp (sq_eq_zero_iff.mp h1q_sq)).symm

/-- Lemma `\ref{keylem}` (part 3): if `WittScaledRep hcompat` is isomorphic to `V_{α,β}`, then
`β = 1 - q`. -/
theorem beta_eq_one_sub_of_iso_vAlphaBeta {q : ℂ} (hq0 : q ≠ 0) (hq1 : q ≠ 1) {φ : ℤ → ℤ → ℂ}
    (hcompat : IsCompatibleQPreLie q (wittGradedMul φ)) {α β : ℂ}
    (f : WittScaledRep hcompat ≃ₗ⁅ℂ,WittAlgebra ℂ⁆ WittVAlphaBeta ℂ α β) :
    β = 1 - q := by
  let lam : ℂ := q * φ 0 0
  have hlam_def : lam = q * φ 0 0 := rfl
  let eW := wittScaledBasis hcompat
  have heW_ne := wittScaledBasis_ne_zero hcompat
  have hW0_eq : ⁅(W 0 : WittAlgebra ℂ), eW 0⁆ = lam • eW 0 :=
    lie_W0_wittScaledBasis_zero hcompat
  have hf0_ne : f (eW 0) ≠ 0 := fun h0 ↦
    heW_ne 0 (f.injective (h0.trans (map_zero f).symm))
  have hweight0 : ∀ i : ℤ,
      (α + (i : ℂ)) * (f (eW 0)).toFinsupp i = lam * (f (eW 0)).toFinsupp i := fun i ↦ by
    have hbr := lieModuleEquiv_map_lie' f (W 0 : WittAlgebra ℂ) (eW 0)
    rw [hW0_eq, map_smul] at hbr
    have hc := congrArg (fun v : WittVAlphaBeta ℂ α β ↦ v.toFinsupp i) hbr
    simpa [lie_W_zero_vAlphaBeta_toFinsupp, smul_eq_mul] using hc.symm
  obtain ⟨t, ht⟩ : ∃ t : ℤ, (f (eW 0)).toFinsupp t ≠ 0 := by
    by_contra hcon; push Not at hcon
    exact hf0_ne (WittVAlphaBeta.ext (by ext i; simp [hcon i]))
  have hlam_t : lam = α + (t : ℂ) :=
    mul_right_cancel₀ ht (hweight0 t).symm
  have hf_m_single : ∀ m : ℤ, ∃ c : ℂ, c ≠ 0 ∧ f (eW m) = c • vAlphaBeta (m + t) := by
    intro m
    have hWm_ne : f (eW m) ≠ 0 := fun h0 ↦
      heW_ne m (f.injective (h0.trans (map_zero f).symm))
    have hWm0 : ⁅(W 0 : WittAlgebra ℂ), eW m⁆ = (lam + (m : ℂ)) • eW m := by
      dsimp only [eW]
      rw [wittScaledRep_lie_W hcompat 0 m, zero_add]
      have hd := (isCompatibleQPreLie_wittGradedMul_iff hq0 φ).mp hcompat |>.1 0 m
      have hf := wittGraded_formula hq1 hcompat m
      refine congrArg (· • WittScaledRep.ofWitt hcompat (W m : WittAlgebra ℂ)) ?_
      rw [← hlam_def] at hf
      push_cast at hd ⊢; linear_combination q * hd - hf
    have hwm : ∀ i : ℤ,
        (α + (i : ℂ)) * (f (eW m)).toFinsupp i = (lam + (m : ℂ)) * (f (eW m)).toFinsupp i :=
      fun i ↦ by
        have hbr := lieModuleEquiv_map_lie' f (W 0 : WittAlgebra ℂ) (eW m)
        rw [hWm0, map_smul] at hbr
        have hc := congrArg (fun v : WittVAlphaBeta ℂ α β ↦ v.toFinsupp i) hbr
        simpa [lie_W_zero_vAlphaBeta_toFinsupp, smul_eq_mul] using hc.symm
    refine ⟨(f (eW m)).toFinsupp (m + t), ?_, ?_⟩
    · intro h0
      apply hWm_ne
      apply WittVAlphaBeta.ext; ext i
      by_cases hi : i = m + t
      · subst hi; simp [h0]
      · have hw := hwm i
        rw [hlam_t] at hw
        have hdiff : ((i - (m + t) : ℤ) : ℂ) * (f (eW m)).toFinsupp i = 0 := by
          push_cast at hw ⊢; linear_combination hw
        simp [(mul_eq_zero.mp hdiff).resolve_left (Int.cast_ne_zero.mpr (sub_ne_zero.mpr hi))]
    · apply WittVAlphaBeta.ext; ext i
      by_cases hi : i = m + t
      · subst hi; simp
      · have hw := hwm i
        rw [hlam_t] at hw
        have hdiff : ((i - (m + t) : ℤ) : ℂ) * (f (eW m)).toFinsupp i = 0 := by
          push_cast at hw ⊢; linear_combination hw
        simp [hi, (mul_eq_zero.mp hdiff).resolve_left (Int.cast_ne_zero.mpr (sub_ne_zero.mpr hi))]
  choose c hc_ne hc_eq using hf_m_single
  have hrel0 : ∀ m : ℤ, (lam + (1 - q) * (m : ℂ)) * c m = (lam + (m : ℂ) * β) * c 0 := fun m ↦ by
    have hbr := lieModuleEquiv_map_lie' f (W m : WittAlgebra ℂ) (eW 0)
    have hbr_lhs : ⁅(W m : WittAlgebra ℂ), eW 0⁆ = (q * φ m 0) • eW m := by
      dsimp only [eW]; rw [wittScaledRep_lie_W hcompat m 0, add_zero]
    rw [hbr_lhs, map_smul, hc_eq m, hc_eq 0, zero_add,
      lie_smul, lie_vAlphaBeta, ← hlam_t, smul_smul, smul_smul] at hbr
    have hqm : q * φ m 0 = lam + (1 - q) * (m : ℂ) := by
      rw [hlam_def]
      exact (wittGraded_formula hq1 hcompat m).symm
    rw [hqm] at hbr
    have hc_pt := congrArg (fun v : WittVAlphaBeta ℂ α β ↦ v.toFinsupp (m + t)) hbr
    simpa [smul_eq_mul, mul_comm (c 0)] using hc_pt
  have hrel : ∀ m n : ℤ,
      q * φ m n * c (m + n) = (lam + (n : ℂ) + (m : ℂ) * β) * c n := fun m n ↦ by
    have hbr := lieModuleEquiv_map_lie' f (W m : WittAlgebra ℂ) (eW n)
    have hbr_lhs : ⁅(W m : WittAlgebra ℂ), eW n⁆ = (q * φ m n) • eW (m + n) := by
      dsimp only [eW]; rw [wittScaledRep_lie_W hcompat m n]
    rw [hbr_lhs, map_smul, hc_eq (m + n), hc_eq n, lie_smul,
      lie_vAlphaBeta, show m + (n + t) = m + n + t by omega, smul_smul, smul_smul] at hbr
    have hpt := congrArg (fun v : WittVAlphaBeta ℂ α β ↦ v.toFinsupp (m + n + t)) hbr
    simp only [WittVAlphaBeta.toFinsupp_smul, toFinsupp_vAlphaBeta, Finsupp.smul_single,
      smul_eq_mul, mul_one, Finsupp.single_eq_same] at hpt
    have hαt : α + ((n + t : ℤ) : ℂ) + (m : ℂ) * β = lam + (n : ℂ) + (m : ℂ) * β := by
      rw [hlam_t]; push_cast; ring
    rw [hαt, mul_comm (c n)] at hpt
    exact hpt
  by_contra hbeta
  have hbpq : β + q - 1 ≠ 0 := fun h ↦ hbeta (by linear_combination h)
  have hphi_expr : ∀ m n : ℤ,
      lam + (1 - q) * (m : ℂ) ≠ 0 →
      lam + (1 - q) * (n : ℂ) ≠ 0 →
      lam + (m + n : ℂ) * β ≠ 0 →
      q * φ m n = (lam + (n : ℂ) + (m : ℂ) * β) * (lam + (n : ℂ) * β) *
        (lam + (1 - q) * ((m + n : ℤ) : ℂ)) /
        ((lam + (1 - q) * (n : ℂ)) * (lam + (m + n : ℂ) * β)) := by
    intro m n _hdm hdn hmn_beta
    have h1 := hrel m n
    have hn0 := hrel0 n
    have hmn0 := hrel0 (m + n)
    have hc0_ne : c 0 ≠ 0 := hc_ne 0
    have hdmn : lam + (1 - q) * ((m + n : ℤ) : ℂ) ≠ 0 := fun h0 ↦ by
      rw [h0, zero_mul] at hmn0
      push_cast at hmn0
      exact mul_ne_zero hmn_beta hc0_ne hmn0.symm
    have hswap : (lam + (1 - q) * ((m + n : ℤ) : ℂ)) * c (m + n) =
        c 0 * (lam + (m + n : ℂ) * β) := by
      simpa [Int.cast_add, mul_comm (c 0)] using hmn0
    have hmul_eq :
        (q * φ m n * ((lam + (1 - q) * (n : ℂ)) * (lam + (m + n : ℂ) * β))) *
          (c 0 * (lam + (1 - q) * ((m + n : ℤ) : ℂ))) =
        ((lam + (n : ℂ) + (m : ℂ) * β) * (lam + (n : ℂ) * β) *
          (lam + (1 - q) * ((m + n : ℤ) : ℂ))) *
          (c 0 * (lam + (1 - q) * ((m + n : ℤ) : ℂ))) := by
      calc
        (q * φ m n * ((lam + (1 - q) * (n : ℂ)) * (lam + (m + n : ℂ) * β))) *
            (c 0 * (lam + (1 - q) * ((m + n : ℤ) : ℂ))) =
            (q * φ m n * (c 0 * (lam + (m + n : ℂ) * β))) *
              ((lam + (1 - q) * (n : ℂ)) * (lam + (1 - q) * ((m + n : ℤ) : ℂ))) := by ring
        _ = (q * φ m n * ((lam + (1 - q) * ((m + n : ℤ) : ℂ)) * c (m + n))) *
              ((lam + (1 - q) * (n : ℂ)) * (lam + (1 - q) * ((m + n : ℤ) : ℂ))) := by
            rw [hswap]
        _ = ((lam + (1 - q) * ((m + n : ℤ) : ℂ)) * (q * φ m n * c (m + n))) *
              ((lam + (1 - q) * (n : ℂ)) * (lam + (1 - q) * ((m + n : ℤ) : ℂ))) := by ring
        _ = ((lam + (1 - q) * ((m + n : ℤ) : ℂ)) *
              ((lam + (n : ℂ) + (m : ℂ) * β) * c n)) *
              ((lam + (1 - q) * (n : ℂ)) * (lam + (1 - q) * ((m + n : ℤ) : ℂ))) := by rw [h1]
        _ = ((lam + (1 - q) * ((m + n : ℤ) : ℂ)) ^ 2 * (lam + (n : ℂ) + (m : ℂ) * β)) *
              ((lam + (1 - q) * (n : ℂ)) * c n) := by ring
        _ = ((lam + (1 - q) * ((m + n : ℤ) : ℂ)) ^ 2 * (lam + (n : ℂ) + (m : ℂ) * β)) *
              ((lam + (n : ℂ) * β) * c 0) := by rw [hn0]
        _ = ((lam + (n : ℂ) + (m : ℂ) * β) * (lam + (n : ℂ) * β) *
              (lam + (1 - q) * ((m + n : ℤ) : ℂ))) *
              (c 0 * (lam + (1 - q) * ((m + n : ℤ) : ℂ))) := by ring
    have hprod_eq :
        q * φ m n * ((lam + (1 - q) * (n : ℂ)) * (lam + (m + n : ℂ) * β)) =
        (lam + (n : ℂ) + (m : ℂ) * β) * (lam + (n : ℂ) * β) *
          (lam + (1 - q) * ((m + n : ℤ) : ℂ)) :=
      mul_right_cancel₀ (mul_ne_zero hc0_ne hdmn) hmul_eq
    exact (eq_div_iff (mul_ne_zero hdn hmn_beta)).mpr hprod_eq
  have hvanish : ∀ m n : ℤ, m ≠ 0 → n ≠ 0 → m ≠ n →
      lam + (1 - q) * (m : ℂ) ≠ 0 →
      lam + (1 - q) * (n : ℂ) ≠ 0 →
      lam + (m + n : ℂ) * β ≠ 0 →
      -β * lam + lam * q + β * (q - 1) * (m + n : ℂ) = 0 := by
    intro m n hm hn hmn hdm hdn hmn_beta
    have e1 := hphi_expr m n hdm hdn hmn_beta
    have e2 := hphi_expr n m hdn hdm (by rw [add_comm (n : ℂ) (m : ℂ)]; exact hmn_beta)
    have hdiff := (isCompatibleQPreLie_wittGradedMul_iff hq0 φ).mp hcompat |>.1 m n
    have hqdiff : q * φ m n - q * φ n m = q * ((n - m : ℤ) : ℂ) := by
      linear_combination q * hdiff
    let D : ℂ :=
      (lam + (1 - q) * (n : ℂ)) * (lam + (1 - q) * (m : ℂ)) * (lam + (m + n : ℂ) * β)
    have hterm1 : D * (q * φ m n) =
        (lam + (n : ℂ) + (m : ℂ) * β) * (lam + (n : ℂ) * β) *
          (lam + (1 - q) * ((m + n : ℤ) : ℂ)) * (lam + (1 - q) * (m : ℂ)) := by
      rw [e1]
      have hden12 : (lam + (1 - q) * (n : ℂ)) * (lam + (m + n : ℂ) * β) ≠ 0 :=
        mul_ne_zero hdn hmn_beta
      have hD1 : D = (lam + (1 - q) * (m : ℂ)) *
          ((lam + (1 - q) * (n : ℂ)) * (lam + (m + n : ℂ) * β)) := by ring
      rw [hD1, mul_assoc, mul_div_cancel₀ _ hden12]
      ring
    have hterm2 : D * (q * φ n m) =
        (lam + (m : ℂ) + (n : ℂ) * β) * (lam + (m : ℂ) * β) *
          (lam + (1 - q) * ((m + n : ℤ) : ℂ)) * (lam + (1 - q) * (n : ℂ)) := by
      rw [e2, add_comm (n : ℂ) (m : ℂ), add_comm n m]
      have hden22 : (lam + (1 - q) * (m : ℂ)) * (lam + (m + n : ℂ) * β) ≠ 0 :=
        mul_ne_zero hdm hmn_beta
      have hD2 : D = (lam + (1 - q) * (n : ℂ)) *
          ((lam + (1 - q) * (m : ℂ)) * (lam + (m + n : ℂ) * β)) := by ring
      rw [hD2, mul_assoc, mul_div_cancel₀ _ hden22]
      ring
    have hcross :
        ((lam + (n : ℂ) + (m : ℂ) * β) * (lam + (n : ℂ) * β) *
          (lam + (1 - q) * ((m + n : ℤ) : ℂ)) * (lam + (1 - q) * (m : ℂ)) -
          (lam + (m : ℂ) + (n : ℂ) * β) * (lam + (m : ℂ) * β) *
          (lam + (1 - q) * ((m + n : ℤ) : ℂ)) * (lam + (1 - q) * (n : ℂ))) =
        q * ((n - m : ℤ) : ℂ) * (lam + (1 - q) * (n : ℂ)) * (lam + (1 - q) * (m : ℂ)) *
          (lam + (m + n : ℂ) * β) := by
      rw [← hterm1, ← hterm2, ← mul_sub, hqdiff]
      dsimp only [D]
      ring
    have hfac : (m : ℂ) * (n : ℂ) * ((m - n : ℤ) : ℂ) * (q - 1) * (β + q - 1) *
        (-β * lam + lam * q + β * (q - 1) * (m + n : ℂ)) = 0 := by
      push_cast at hcross ⊢
      linear_combination hcross
    have hm_ne : (m : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hm
    have hn_ne : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
    have hmn_ne : ((m - n : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (sub_ne_zero.mpr hmn)
    have hq1_ne : (q - 1 : ℂ) ≠ 0 := sub_ne_zero.mpr hq1
    exact (mul_eq_zero.mp hfac).resolve_left
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hm_ne hn_ne) hmn_ne) hq1_ne) hbpq)
  by_cases hbeta0 : β = 0
  · subst hbeta0
    by_cases hlam0 : lam = 0
    · have h1 := hrel0 1
      rw [hlam0] at h1
      simp only [zero_add, Int.cast_one, mul_one, mul_zero, zero_mul] at h1
      exact hc_ne 1 ((mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr hq1.symm))
    · obtain ⟨N, hN⟩ := exists_nat_gt ‖lam / (1 - q)‖
      let m : ℤ := (N : ℤ) + 1
      let n : ℤ := (N : ℤ) + 2
      have hden : ∀ k : ℤ, (N : ℤ) < k → lam + (1 - q) * (k : ℂ) ≠ 0 := fun k hk h0 ↦ by
        have h1q_ne : (1 - q : ℂ) ≠ 0 := sub_ne_zero.mpr hq1.symm
        have hk_eq : (k : ℂ) = -(lam / (1 - q)) := by
          field_simp [h1q_ne]; linear_combination h0
        have habs : (k : ℝ) ≤ ‖(k : ℂ)‖ := by
          rw [Complex.norm_intCast]; exact le_abs_self (k : ℝ)
        rw [hk_eq, norm_neg] at habs
        have hlt : (N : ℝ) < (k : ℝ) := by exact_mod_cast hk
        linarith
      have hv := hvanish m n (by omega) (by omega) (by omega)
        (hden m (by omega)) (hden n (by omega)) (by simpa using hlam0)
      simp only [zero_mul, neg_zero, zero_add, add_zero] at hv
      exact mul_ne_zero hlam0 hq0 hv
  · obtain ⟨N, hN⟩ := exists_nat_gt
        (‖lam / (1 - q)‖ + ‖lam / β‖ + ‖(β * lam - lam * q) / (β * (q - 1))‖)
    have hden1 : ∀ k : ℤ, (N : ℤ) < k → lam + (1 - q) * (k : ℂ) ≠ 0 := fun k hk h0 ↦ by
      have h1q_ne : (1 - q : ℂ) ≠ 0 := sub_ne_zero.mpr hq1.symm
      have hk_eq : (k : ℂ) = -(lam / (1 - q)) := by
        field_simp [h1q_ne]; linear_combination h0
      have habs : (k : ℝ) ≤ ‖(k : ℂ)‖ := by
        rw [Complex.norm_intCast]; exact le_abs_self (k : ℝ)
      rw [hk_eq, norm_neg] at habs
      have hlt : (N : ℝ) < (k : ℝ) := by exact_mod_cast hk
      have h2 := norm_nonneg (lam / β)
      have h3 := norm_nonneg ((β * lam - lam * q) / (β * (q - 1)))
      linarith
    have hden2 : ∀ k : ℤ, (N : ℤ) < k → lam + (k : ℂ) * β ≠ 0 := fun k hk h0 ↦ by
      have hk_eq : (k : ℂ) = -(lam / β) := by
        field_simp [hbeta0]; linear_combination h0
      have habs : (k : ℝ) ≤ ‖(k : ℂ)‖ := by
        rw [Complex.norm_intCast]; exact le_abs_self (k : ℝ)
      rw [hk_eq, norm_neg] at habs
      have hlt : (N : ℝ) < (k : ℝ) := by exact_mod_cast hk
      have h1 := norm_nonneg (lam / (1 - q))
      have h3 := norm_nonneg ((β * lam - lam * q) / (β * (q - 1)))
      linarith
    have hden3 : ∀ k : ℤ, (N : ℤ) < k →
        -β * lam + lam * q + β * (q - 1) * (k : ℂ) ≠ 0 := fun k hk h0 ↦ by
      have hbq_ne : β * (q - 1) ≠ 0 := mul_ne_zero hbeta0 (sub_ne_zero.mpr hq1)
      have hk_eq : (k : ℂ) = (β * lam - lam * q) / (β * (q - 1)) := by
        field_simp [hbq_ne]; linear_combination h0
      have habs : (k : ℝ) ≤ ‖(k : ℂ)‖ := by
        rw [Complex.norm_intCast]; exact le_abs_self (k : ℝ)
      rw [hk_eq] at habs
      have hlt : (N : ℝ) < (k : ℝ) := by exact_mod_cast hk
      have h1 := norm_nonneg (lam / (1 - q))
      have h2 := norm_nonneg (lam / β)
      linarith
    let m : ℤ := (N : ℤ) + 1
    let n : ℤ := (N : ℤ) + 2
    exact hden3 (m + n) (by omega)
      (by
        simpa [Int.cast_add] using
          hvanish m n (by omega) (by omega) (by omega)
            (hden1 m (by omega)) (hden1 n (by omega))
            (by simpa [Int.cast_add] using hden2 (m + n) (by omega)))

/-- Lemma `\ref{keylem}` (part 4): if `β ≠ 1 - q`, then `WittScaledRep hcompat` is not isomorphic to
`V_{α,β}`. -/
theorem not_iso_vAlphaBeta_of_ne {q : ℂ} (hq0 : q ≠ 0) (hq1 : q ≠ 1) {φ : ℤ → ℤ → ℂ}
    (hcompat : IsCompatibleQPreLie q (wittGradedMul φ)) {α β : ℂ} (hbeta : β ≠ 1 - q) :
    IsEmpty (WittScaledRep hcompat ≃ₗ⁅ℂ,WittAlgebra ℂ⁆ WittVAlphaBeta ℂ α β) :=
  ⟨fun f ↦ hbeta (beta_eq_one_sub_of_iso_vAlphaBeta hq0 hq1 hcompat f)⟩

end ExcludeStandardFamilies

section MainWittTheorems

/-- The 1-parameter family `(S, ∘_λ)` of graded compatible $q$-pre-Lie algebra structures on
`WittAlgebra k`: `W_n ∘_λ W_m = q⁻¹ * (λ + m + (1 - q) * n) • W_{m + n}`. -/
def wittParamMul {k : Type*} [Field k] (q lam : k) :
    WittAlgebra k →ₗ[k] WittAlgebra k →ₗ[k] WittAlgebra k :=
  wittGradedMul fun n m ↦ q⁻¹ * (lam + (m : k) + (1 - q) * (n : k))

/-- Definitional unfolding of `wittParamMul`. -/
theorem wittParamMul_def {k : Type*} [Field k] (q lam : k) :
    wittParamMul q lam = wittGradedMul fun n m ↦ q⁻¹ * (lam + (m : k) + (1 - q) * (n : k)) := by
  unfold wittParamMul
  rfl

/-- Evaluation of `wittParamMul q lam` on Witt basis generators `W n` and `W m`. -/
@[simp] theorem wittParamMul_W {k : Type*} [Field k] (q lam : k) (n m : ℤ) :
    wittParamMul q lam (W n : WittAlgebra k) (W m : WittAlgebra k) =
      (q⁻¹ * (lam + (m : k) + (1 - q) * (n : k))) • W (m + n) := by
  rw [wittParamMul_def, wittGradedMul_W, add_comm n m]

/-- Theorem `\ref{thm-gra-q}` (converse part): for any `q ≠ 0` and any `lam : k` over a field `k`,
`wittParamMul q lam` is a graded compatible $q$-pre-Lie algebra structure on `WittAlgebra k`. -/
theorem isGradedWittQPreLie_wittParamMul {k : Type*} [Field k] {q : k} (hq0 : q ≠ 0) (lam : k) :
    IsGradedWittQPreLie q (wittParamMul q lam) := by
  rw [wittParamMul_def, isGradedWittQPreLie_wittGradedMul_iff,
    isCompatibleQPreLie_wittGradedMul_iff hq0]
  refine ⟨fun n m ↦ ?_, fun m n l ↦ ?_⟩
  · field_simp [hq0]
    push_cast
    ring
  · field_simp [hq0]
    push_cast
    ring

/-- Theorem `\ref{thm-gra-q}` (forward part): for `q ≠ 0, 1`, every graded compatible $q$-pre-Lie
algebra structure on `WittAlgebra ℂ` equals `wittParamMul q lam` for some `lam : ℂ`. -/
theorem exists_lambda_of_isGradedWittQPreLie {q : ℂ} (hq0 : q ≠ 0) (hq1 : q ≠ 1)
    {mul : WittAlgebra ℂ →ₗ[ℂ] WittAlgebra ℂ →ₗ[ℂ] WittAlgebra ℂ}
    (hmul : IsGradedWittQPreLie q mul) :
    ∃ lam : ℂ, mul = wittParamMul q lam := by
  obtain ⟨φ, rfl⟩ := exists_wittGradedMul_of_isGradedWittQPreLie hmul
  have hcompat : IsCompatibleQPreLie q (wittGradedMul φ) :=
    ((isGradedWittQPreLie_def q (wittGradedMul φ)).mp hmul).1
  let eW : ℤ → WittScaledRep hcompat := fun k ↦ WittScaledRep.ofWitt hcompat (W k : WittAlgebra ℂ)
  have heW_ne : ∀ k : ℤ, eW k ≠ 0 := fun k h0 ↦
    W_ne_zero k ((WittScaledRep.ofWitt hcompat).injective (h0.trans (map_zero _).symm))
  have hphi_eq : ∀ n m : ℤ,
      φ n m = q⁻¹ * (q * φ 0 0 + (m : ℂ) + (1 - q) * (n : ℂ)) := by
    rcases exists_iso_standard_of_wittGraded hq0 hq1 hcompat with
      ⟨α, ⟨f⟩⟩ | ⟨β, ⟨f⟩⟩ | ⟨α, β, _, _, ⟨f⟩⟩
    · exact False.elim ((not_iso_vAlpha hq0 hq1 hcompat α).false f)
    · exact False.elim ((not_iso_vBeta hq0 hq1 hcompat β).false f)
    · have hbeta : β = 1 - q := beta_eq_one_sub_of_iso_vAlphaBeta hq0 hq1 hcompat f
      subst hbeta
      obtain ⟨lam, hlam_def⟩ : ∃ lam : ℂ, lam = q * φ 0 0 := ⟨_, rfl⟩
      have hW0_eq : ⁅(W 0 : WittAlgebra ℂ), eW 0⁆ = lam • eW 0 := by
        dsimp only [eW]; rw [wittScaledRep_lie_W hcompat 0 0, zero_add, ← hlam_def]
      have hf0_ne : f (eW 0) ≠ 0 := fun h0 ↦
        heW_ne 0 (f.injective (h0.trans (map_zero f).symm))
      have hweight0 : ∀ i : ℤ,
          (α + (i : ℂ)) * (f (eW 0)).toFinsupp i = lam * (f (eW 0)).toFinsupp i := fun i ↦ by
        have hbr := lieModuleEquiv_map_lie' f (W 0 : WittAlgebra ℂ) (eW 0)
        rw [hW0_eq, map_smul] at hbr
        have hc := congrArg (fun v : WittVAlphaBeta ℂ α (1 - q) ↦ v.toFinsupp i) hbr
        simpa [lie_W_zero_vAlphaBeta_toFinsupp, smul_eq_mul] using hc.symm
      obtain ⟨t, ht⟩ : ∃ t : ℤ, (f (eW 0)).toFinsupp t ≠ 0 := by
        by_contra hcon; push Not at hcon
        exact hf0_ne (WittVAlphaBeta.ext (by ext i; simp [hcon i]))
      have hlam_t : lam = α + (t : ℂ) :=
        mul_right_cancel₀ ht (hweight0 t).symm
      have hf_m_single : ∀ m : ℤ, ∃ c : ℂ, c ≠ 0 ∧ f (eW m) = c • vAlphaBeta (m + t) := by
        intro m
        have hWm_ne : f (eW m) ≠ 0 := fun h0 ↦
          heW_ne m (f.injective (h0.trans (map_zero f).symm))
        have hWm0 : ⁅(W 0 : WittAlgebra ℂ), eW m⁆ = (lam + (m : ℂ)) • eW m := by
          dsimp only [eW]
          rw [wittScaledRep_lie_W hcompat 0 m, zero_add]
          have hd := (isCompatibleQPreLie_wittGradedMul_iff hq0 φ).mp hcompat |>.1 0 m
          have hf := wittGraded_formula hq1 hcompat m
          refine congrArg (· • WittScaledRep.ofWitt hcompat (W m : WittAlgebra ℂ)) ?_
          rw [← hlam_def] at hf
          push_cast at hd ⊢; linear_combination q * hd - hf
        have hwm : ∀ i : ℤ,
            (α + (i : ℂ)) * (f (eW m)).toFinsupp i =
              (lam + (m : ℂ)) * (f (eW m)).toFinsupp i := fun i ↦ by
          have hbr := lieModuleEquiv_map_lie' f (W 0 : WittAlgebra ℂ) (eW m)
          rw [hWm0, map_smul] at hbr
          have hc := congrArg (fun v : WittVAlphaBeta ℂ α (1 - q) ↦ v.toFinsupp i) hbr
          simpa [lie_W_zero_vAlphaBeta_toFinsupp, smul_eq_mul] using hc.symm
        refine ⟨(f (eW m)).toFinsupp (m + t), ?_, ?_⟩
        · intro h0
          apply hWm_ne
          apply WittVAlphaBeta.ext; ext i
          by_cases hi : i = m + t
          · subst hi; simp [h0]
          · have hw := hwm i
            rw [hlam_t] at hw
            have hdiff : ((i - (m + t) : ℤ) : ℂ) * (f (eW m)).toFinsupp i = 0 := by
              push_cast at hw ⊢; linear_combination hw
            simp [(mul_eq_zero.mp hdiff).resolve_left
              (Int.cast_ne_zero.mpr (sub_ne_zero.mpr hi))]
        · apply WittVAlphaBeta.ext; ext i
          by_cases hi : i = m + t
          · subst hi; simp
          · have hw := hwm i
            rw [hlam_t] at hw
            have hdiff : ((i - (m + t) : ℤ) : ℂ) * (f (eW m)).toFinsupp i = 0 := by
              push_cast at hw ⊢; linear_combination hw
            simp [hi, (mul_eq_zero.mp hdiff).resolve_left
              (Int.cast_ne_zero.mpr (sub_ne_zero.mpr hi))]
      choose c hc_ne hc_eq using hf_m_single
      have hrel : ∀ n m : ℤ,
          q * φ n m * c (n + m) = (lam + (m : ℂ) + (1 - q) * (n : ℂ)) * c m := fun n m ↦ by
        have hbr := lieModuleEquiv_map_lie' f (W n : WittAlgebra ℂ) (eW m)
        have hbr_lhs : ⁅(W n : WittAlgebra ℂ), eW m⁆ = (q * φ n m) • eW (n + m) := by
          dsimp only [eW]; rw [wittScaledRep_lie_W hcompat n m]
        rw [hbr_lhs, map_smul, hc_eq (n + m), hc_eq m, lie_smul,
          lie_vAlphaBeta, show n + (m + t) = n + m + t by omega, smul_smul, smul_smul] at hbr
        have hpt := congrArg (fun v : WittVAlphaBeta ℂ α (1 - q) ↦ v.toFinsupp (n + m + t)) hbr
        simp only [WittVAlphaBeta.toFinsupp_smul, toFinsupp_vAlphaBeta, Finsupp.smul_single,
          smul_eq_mul, mul_one, Finsupp.single_eq_same] at hpt
        have hαt : α + ((m + t : ℤ) : ℂ) + (n : ℂ) * (1 - q) =
            lam + (m : ℂ) + (1 - q) * (n : ℂ) := by
          rw [hlam_t]; push_cast; ring
        rw [hαt, mul_comm (c m)] at hpt
        exact hpt
      have hcm_eq : ∀ m : ℤ, lam + (1 - q) * (m : ℂ) ≠ 0 → c m = c 0 := fun m hdm ↦ by
        have h0 := hrel m 0
        rw [add_zero] at h0
        have hqm : q * φ m 0 = lam + (1 - q) * (m : ℂ) := by
          rw [hlam_def]
          exact (wittGraded_formula hq1 hcompat m).symm
        rw [hqm, Int.cast_zero, add_zero] at h0
        exact mul_left_cancel₀ hdm h0
      have hc_all : ∀ m : ℤ, c m = c 0 := by
        intro m
        by_cases hdm : lam + (1 - q) * (m : ℂ) = 0
        · obtain ⟨k, hk_def⟩ : ∃ k : ℤ, k = |m| + 2 := ⟨|m| + 2, rfl⟩
          have hk_ge2 : 2 ≤ k := by have := abs_nonneg m; omega
          have hmk_ne : m - k ≠ 0 := by have := le_abs_self m; omega
          have h2km_ne : 2 * k - m ≠ 0 := by have := le_abs_self m; omega
          have hk1 : lam + (1 - q) * ((m - k : ℤ) : ℂ) ≠ 0 := fun h0 ↦ by
            have hk_eq : (k : ℂ) = 0 := by
              have h1q : (1 - q : ℂ) ≠ 0 := sub_ne_zero.mpr hq1.symm
              have hsub : (1 - q) * (k : ℂ) = 0 := by
                push_cast at h0; linear_combination hdm - h0
              exact (mul_eq_zero.mp hsub).resolve_left h1q
            exact Int.cast_ne_zero.mpr (by omega) hk_eq
          have hk2 : lam + (1 - q) * ((m - k + 1 : ℤ) : ℂ) ≠ 0 := fun h0 ↦ by
            have hk_eq : (k - 1 : ℂ) = 0 := by
              have h1q : (1 - q : ℂ) ≠ 0 := sub_ne_zero.mpr hq1.symm
              have hsub : (1 - q) * (k - 1 : ℂ) = 0 := by
                push_cast at h0; linear_combination hdm - h0
              exact (mul_eq_zero.mp hsub).resolve_left h1q
            have hk1' : ((k - 1 : ℤ) : ℂ) = 0 := by push_cast; exact hk_eq
            exact Int.cast_ne_zero.mpr (by omega) hk1'
          have hcmk : c (m - k) = c 0 := hcm_eq (m - k) hk1
          have hcmk1 : c (m - k + 1) = c 0 := hcm_eq (m - k + 1) hk2
          have hphi_1 : q * φ 1 (m - k) = lam + ((m - k : ℤ) : ℂ) + (1 - q) := by
            have hr := hrel 1 (m - k)
            rw [show 1 + (m - k) = m - k + 1 by omega, hcmk, hcmk1] at hr
            simpa using mul_right_cancel₀ (hc_ne 0) hr
          have hphi_k : q * φ k (m - k) = lam + ((m - k : ℤ) : ℂ) + (1 - q) * (k : ℂ) := by
            have hr := hrel k (m - k)
            rw [show k + (m - k) = m by omega, hcmk] at hr
            have hphi_km : q * φ (m - k) k =
                q * φ k (m - k) + q * ((k - (m - k) : ℤ) : ℂ) := by
              have hd := (isCompatibleQPreLie_wittGradedMul_iff hq0 φ).mp hcompat |>.1 (m - k) k
              linear_combination q * hd
            have hr' := hrel (m - k) k
            rw [show (m - k) + k = m by omega, hphi_km] at hr'
            have hck_eq : c k = c 0 := hcm_eq k fun h0 ↦ by
              have hsub : (1 - q) * ((m - k : ℤ) : ℂ) = 0 := by
                push_cast; linear_combination hdm - h0
              have hmk0 : ((m - k : ℤ) : ℂ) = 0 :=
                (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hq1.symm)
              exact hmk_ne (Int.cast_injective (by simpa using hmk0))
            rw [hck_eq] at hr'
            have hsub_c : (q * ((2 * k - m : ℤ) : ℂ)) * c m =
                (q * ((2 * k - m : ℤ) : ℂ)) * c 0 := by
              push_cast at hr hr' ⊢
              linear_combination hr' - hr
            have hne_coeff : q * ((2 * k - m : ℤ) : ℂ) ≠ 0 :=
              mul_ne_zero hq0 (Int.cast_ne_zero.mpr h2km_ne)
            have hcm_eq0 : c m = c 0 := mul_left_cancel₀ hne_coeff hsub_c
            rw [hcm_eq0] at hr
            exact mul_right_cancel₀ (hc_ne 0) hr
          have hphi_jm : ∀ j : ℤ, j ≠ 0 → j < k →
              q * φ j m = lam + (m : ℂ) + (1 - q) * (j : ℂ) := by
            intro j hj_ne hjk
            have hjk_ne : j - k ≠ 0 := by omega
            have hkj_ne : k - j ≠ 0 := by omega
            have hjmk_den : lam + (1 - q) * ((j + (m - k) : ℤ) : ℂ) ≠ 0 := fun h0 ↦ by
              have hsub : (1 - q) * ((j - k : ℤ) : ℂ) = 0 := by
                push_cast at h0 ⊢; linear_combination h0 - hdm
              have hjmk0 : ((j - k : ℤ) : ℂ) = 0 :=
                (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hq1.symm)
              exact hjk_ne (Int.cast_injective (hjmk0.trans Int.cast_zero.symm))
            have hcjmk : c (j + (m - k)) = c 0 := hcm_eq (j + (m - k)) hjmk_den
            have hphi_j_mk : q * φ j (m - k) =
                lam + ((m - k : ℤ) : ℂ) + (1 - q) * (j : ℂ) := by
              have hr := hrel j (m - k)
              rw [hcjmk, hcmk] at hr
              simpa using mul_right_cancel₀ (hc_ne 0) hr
            have hjm_den : lam + (1 - q) * ((j + m : ℤ) : ℂ) ≠ 0 := fun h0 ↦ by
              have hsub : (1 - q) * (j : ℂ) = 0 := by
                push_cast at h0; linear_combination h0 - hdm
              have hj0 : (j : ℂ) = 0 :=
                (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hq1.symm)
              exact hj_ne (Int.cast_injective (hj0.trans Int.cast_zero.symm))
            have hjm_eq : c (j + m) = c 0 := hcm_eq (j + m) hjm_den
            have hphi_kmj : q * φ (k + j) (m - k) =
                lam + ((m - k : ℤ) : ℂ) + (1 - q) * ((k + j : ℤ) : ℂ) := by
              have hr := hrel (k + j) (m - k)
              have hsum_eq : k + j + (m - k) = j + m := by omega
              rw [hsum_eq, hjm_eq, hcmk] at hr
              exact mul_right_cancel₀ (hc_ne 0) hr
            have hphi_k_jmk : q * φ k (j + (m - k)) =
                lam + ((j + (m - k) : ℤ) : ℂ) + (1 - q) * (k : ℂ) := by
              have hr := hrel k (j + (m - k))
              have hsum_eq : k + (j + (m - k)) = j + m := by omega
              rw [hsum_eq, hjm_eq, hcjmk] at hr
              exact mul_right_cancel₀ (hc_ne 0) hr
            have h2 := (isCompatibleQPreLie_wittGradedMul_iff hq0 φ).mp hcompat |>.2 j k (m - k)
            rw [show j + k = k + j by omega, show k + (m - k) = m by omega] at h2
            have hq2 := congrArg (q * ·) h2
            have hq2' : ((k - j : ℤ) : ℂ) * (q * φ (k + j) (m - k)) =
                (q * φ k (m - k)) * (q * φ j m) -
                  (q * φ j (m - k)) * (q * φ k (j + (m - k))) := by
              linear_combination hq2
            rw [hphi_kmj, hphi_k, hphi_j_mk, hphi_k_jmk] at hq2'
            have hlam_val : lam = (q - 1) * (m : ℂ) := by linear_combination hdm
            have hcoeff_phikm : q * φ k (m - k) ≠ 0 := by
              rw [hphi_k, hlam_val]
              have heq : (q - 1) * (m : ℂ) + ((m - k : ℤ) : ℂ) + (1 - q) * (k : ℂ) =
                  q * (((m - k : ℤ) : ℂ)) := by push_cast; ring
              rw [heq]
              exact mul_ne_zero hq0 (Int.cast_ne_zero.mpr hmk_ne)
            rw [hlam_val] at hq2' ⊢
            have hdiff_id : (q * φ k (m - k)) *
                (q * φ j m - ((q - 1) * (m : ℂ) + (m : ℂ) + (1 - q) * (j : ℂ))) = 0 := by
              rw [hphi_k, hlam_val]
              push_cast at hq2' ⊢
              linear_combination -hq2'
            exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff_id).resolve_left hcoeff_phikm)
          have hj_exists : ∃ j : ℤ, (j = 1 ∨ j = -1) ∧
              lam + (m : ℂ) + (1 - q) * (j : ℂ) ≠ 0 := by
            by_cases h1 : lam + (m : ℂ) + (1 - q) * (1 : ℤ) = 0
            · refine ⟨-1, Or.inr rfl, fun hm1 ↦ ?_⟩
              have h2q : (2 : ℂ) * (1 - q) = 0 := by
                push_cast at h1 hm1
                linear_combination h1 - hm1
              exact sub_ne_zero.mpr hq1.symm ((mul_eq_zero.mp h2q).resolve_left two_ne_zero)
            · exact ⟨1, Or.inl rfl, h1⟩
          obtain ⟨j, hj_cases, hjm_ne⟩ := hj_exists
          have hj_ne0 : j ≠ 0 := by rcases hj_cases with rfl | rfl <;> decide
          have hjk : j < k := by rcases hj_cases with rfl | rfl <;> omega
          have hphijm_val := hphi_jm j hj_ne0 hjk
          have hrjm := hrel j m
          rw [hphijm_val] at hrjm
          have hcmj_eq : c (j + m) = c m := mul_left_cancel₀ hjm_ne hrjm
          have hjm_eq0 : c (j + m) = c 0 := hcm_eq (j + m) fun h0 ↦ by
            have hsub : (1 - q) * (j : ℂ) = 0 := by
              push_cast at h0; linear_combination h0 - hdm
            have hj0_c : (j : ℂ) = 0 :=
              (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hq1.symm)
            exact hj_ne0 (Int.cast_injective (hj0_c.trans Int.cast_zero.symm))
          exact hcmj_eq.symm.trans hjm_eq0
        · exact hcm_eq m hdm
      intro n m
      have hr := hrel n m
      rw [hc_all (n + m), hc_all m] at hr
      have hqφ : q * φ n m = lam + (m : ℂ) + (1 - q) * (n : ℂ) :=
        mul_right_cancel₀ (hc_ne 0) hr
      have hres := congrArg (q⁻¹ * ·) hqφ
      rwa [← mul_assoc, inv_mul_cancel₀ hq0, one_mul, hlam_def] at hres
  refine ⟨q * φ 0 0, witt_bilinear_ext fun n m ↦ ?_⟩
  rw [wittGradedMul_W, wittParamMul_W, hphi_eq n m, add_comm m n]

/-- Theorem `\ref{thm-gra-q}` (full classification for `q ≠ 1`): `mul` is a graded compatible
$q$-pre-Lie algebra structure on `WittAlgebra ℂ` if and only if `q ≠ 0` and
`mul = wittParamMul q lam` for some `lam : ℂ`. -/
theorem isGradedWittQPreLie_iff_exists_wittParamMul {q : ℂ} (hq1 : q ≠ 1)
    (mul : WittAlgebra ℂ →ₗ[ℂ] WittAlgebra ℂ →ₗ[ℂ] WittAlgebra ℂ) :
    IsGradedWittQPreLie q mul ↔ q ≠ 0 ∧ ∃ lam : ℂ, mul = wittParamMul q lam := by
  constructor
  · intro hmul
    have hq0 : q ≠ 0 := ((isGradedWittQPreLie_def q mul).mp hmul).1.ne_zero
    exact ⟨hq0, exists_lambda_of_isGradedWittQPreLie hq0 hq1 hmul⟩
  · rintro ⟨hq0, lam, rfl⟩
    exact isGradedWittQPreLie_wittParamMul hq0 lam

/-- Proposition `\ref{pro-isom-iff}`: two graded compatible $q$-pre-Lie algebra structures
`wittGradedMul φ₁` and `wittGradedMul φ₂` on `WittAlgebra ℂ` are isomorphic if and only if
`φ₁(n, m) = φ₂(n, m)` for all `m, n : ℤ` or `φ₁(n, m) = -φ₂(-n, -m)` for all `m, n : ℤ`. -/
theorem isQPreLieAlgEquiv_wittGradedMul_iff {q : ℂ} {φ₁ φ₂ : ℤ → ℤ → ℂ}
    (h₁ : IsCompatibleQPreLie q (wittGradedMul φ₁))
    (h₂ : IsCompatibleQPreLie q (wittGradedMul φ₂)) :
    IsQPreLieAlgEquiv (wittGradedMul φ₁) (wittGradedMul φ₂) ↔
      (∀ m n : ℤ, φ₁ n m = φ₂ n m) ∨ (∀ m n : ℤ, φ₁ n m = -φ₂ (-n) (-m)) := by
  have hcomm₁ := ((isCompatibleQPreLie_def q (wittGradedMul φ₁)).mp h₁).2
  have hcomm₂ := ((isCompatibleQPreLie_def q (wittGradedMul φ₂)).mp h₂).2
  rw [isQPreLieAlgEquiv_iff]
  constructor
  · rintro ⟨e, he⟩
    let σ : WittAlgebra ℂ ≃ₗ⁅ℂ⁆ WittAlgebra ℂ :=
      { toFun := e
        invFun := e.symm
        left_inv := e.left_inv
        right_inv := e.right_inv
        map_add' := e.map_add
        map_smul' := e.map_smul
        map_lie' := fun {x y} ↦ by
          rw [← hcomm₁ x y, ← hcomm₂ (e x) (e y), commBracket_apply, commBracket_apply,
            map_sub, he x y, he y x] }
    obtain ⟨a, ha | ha⟩ := witt_lieEquiv_classification σ
    · left
      intro m n
      have hmul := he (W n) (W m)
      change σ (wittGradedMul φ₁ (W n) (W m)) = wittGradedMul φ₂ (σ (W n)) (σ (W m)) at hmul
      rw [wittGradedMul_W, map_smul, ha (n + m), ha n, ha m, map_smul, map_smul,
        LinearMap.smul_apply, wittGradedMul_W, smul_smul, smul_smul, smul_smul] at hmul
      have hpow : (a : ℂ) ^ (n + m) = (a : ℂ) ^ n * (a : ℂ) ^ m :=
        zpow_add₀ (Units.ne_zero a) n m
      have hcoeff := congrArg (fun z : WittAlgebra ℂ ↦ (wittBasis ℂ).repr z (m + n)) hmul
      simp only [map_smul, wittBasis_repr_W, Finsupp.smul_single, smul_eq_mul,
        mul_one, Finsupp.single_eq_same, add_comm m n] at hcoeff
      rw [hpow] at hcoeff
      exact mul_right_cancel₀
        (mul_ne_zero (zpow_ne_zero n (Units.ne_zero a)) (zpow_ne_zero m (Units.ne_zero a)))
        (by linear_combination hcoeff)
    · right
      intro m n
      have hmul := he (W n) (W m)
      change σ (wittGradedMul φ₁ (W n) (W m)) = wittGradedMul φ₂ (σ (W n)) (σ (W m)) at hmul
      rw [wittGradedMul_W, map_smul, ha (n + m), ha n, ha m, smul_smul, map_smul, map_smul,
        LinearMap.smul_apply, wittGradedMul_W, smul_smul, smul_smul,
        show -(n + m) = -n + -m by omega] at hmul
      have hcoeff := congrArg (fun z : WittAlgebra ℂ ↦ (wittBasis ℂ).repr z (-n + -m)) hmul
      simp only [map_smul, wittBasis_repr_W, Finsupp.smul_single, smul_eq_mul,
        mul_one, Finsupp.single_eq_same] at hcoeff
      have hpow : (a : ℂ) ^ (n + m) = (a : ℂ) ^ n * (a : ℂ) ^ m :=
        zpow_add₀ (Units.ne_zero a) n m
      rw [hpow] at hcoeff
      have hprod_ne : (a : ℂ) ^ n * (a : ℂ) ^ m ≠ 0 :=
        mul_ne_zero (zpow_ne_zero n (Units.ne_zero a)) (zpow_ne_zero m (Units.ne_zero a))
      have hsum0 : (φ₁ n m + φ₂ (-n) (-m)) * ((a : ℂ) ^ n * (a : ℂ) ^ m) = 0 := by
        linear_combination -hcoeff
      exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hsum0).resolve_right hprod_ne)
  · rintro (heq | heq)
    · refine ⟨LinearEquiv.refl ℂ (WittAlgebra ℂ), fun x y ↦ ?_⟩
      exact LinearMap.congr_fun (LinearMap.congr_fun (witt_bilinear_ext fun n m ↦ by
        rw [wittGradedMul_W, wittGradedMul_W, heq m n]) x) y
    · let τ : WittAlgebra ℂ ≃ₗ⁅ℂ⁆ WittAlgebra ℂ := wittNegFlipLieEquiv (1 : ℂˣ)
      refine ⟨τ.toLinearEquiv, fun x y ↦ ?_⟩
      let F : WittAlgebra ℂ →ₗ[ℂ] WittAlgebra ℂ →ₗ[ℂ] WittAlgebra ℂ :=
        { toFun := fun u ↦
            { toFun := fun v ↦ τ (wittGradedMul φ₁ u v) - wittGradedMul φ₂ (τ u) (τ v)
              map_add' := fun v₁ v₂ ↦ by
                simp only [map_add]; abel
              map_smul' := fun r v ↦ by
                simp only [RingHom.id_apply, map_smul, smul_sub] }
          map_add' := fun u₁ u₂ ↦ by
            ext v
            simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add]
            abel
          map_smul' := fun r u ↦ by
            ext v
            simp only [RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
              map_smul, smul_sub] }
      have hnegL : ∀ u v : WittAlgebra ℂ, wittGradedMul φ₂ (-u) v = -wittGradedMul φ₂ u v :=
        fun u v ↦ by rw [map_neg, LinearMap.neg_apply]
      have hnegR : ∀ u v : WittAlgebra ℂ, wittGradedMul φ₂ u (-v) = -wittGradedMul φ₂ u v :=
        fun u v ↦ map_neg (wittGradedMul φ₂ u) v
      have hF : F = 0 := witt_bilinear_ext fun n m ↦ by
        change τ (wittGradedMul φ₁ (W n) (W m)) - wittGradedMul φ₂ (τ (W n)) (τ (W m)) = 0
        have hτW : ∀ k : ℤ, τ (W k : WittAlgebra ℂ) = -W (-k) := fun k ↦ by simp [τ]
        rw [wittGradedMul_W, map_smul, hτW (n + m), hτW n, hτW m, hnegL, hnegR, neg_neg,
          wittGradedMul_W, smul_neg, show -(n + m) = -n + -m by omega, heq m n, neg_smul,
          neg_neg, sub_self]
      exact sub_eq_zero.mp (LinearMap.congr_fun (LinearMap.congr_fun hF x) y)

/-- Theorem (L1363–1365): for `q ≠ 0` and `lam₁, lam₂ : ℂ`, `(S, ∘_{lam₁}) ≅ (S, ∘_{lam₂})`
as graded $q$-pre-Lie algebras if and only if `lam₁ = lam₂` or `lam₁ = -lam₂`. -/
theorem isQPreLieAlgEquiv_wittParamMul_iff {q : ℂ} (hq0 : q ≠ 0) (lam₁ lam₂ : ℂ) :
    IsQPreLieAlgEquiv (wittParamMul q lam₁) (wittParamMul q lam₂) ↔
      lam₁ = lam₂ ∨ lam₁ = -lam₂ := by
  let φ₁ : ℤ → ℤ → ℂ := fun n m ↦ q⁻¹ * (lam₁ + (m : ℂ) + (1 - q) * (n : ℂ))
  let φ₂ : ℤ → ℤ → ℂ := fun n m ↦ q⁻¹ * (lam₂ + (m : ℂ) + (1 - q) * (n : ℂ))
  have h₁ : IsCompatibleQPreLie q (wittGradedMul φ₁) :=
    ((isGradedWittQPreLie_def q _).mp (by
      rw [← wittParamMul_def]; exact isGradedWittQPreLie_wittParamMul hq0 lam₁)).1
  have h₂ : IsCompatibleQPreLie q (wittGradedMul φ₂) :=
    ((isGradedWittQPreLie_def q _).mp (by
      rw [← wittParamMul_def]; exact isGradedWittQPreLie_wittParamMul hq0 lam₂)).1
  rw [wittParamMul_def, wittParamMul_def, isQPreLieAlgEquiv_wittGradedMul_iff h₁ h₂]
  constructor
  · rintro (h | h)
    · left
      have h00 := h 0 0
      dsimp only [φ₁, φ₂] at h00
      simp only [Int.cast_zero, add_zero, mul_zero] at h00
      exact mul_left_cancel₀ (inv_ne_zero hq0) h00
    · right
      have h00 := h 0 0
      dsimp only [φ₁, φ₂] at h00
      simp only [Int.cast_zero, add_zero, mul_zero, neg_zero, ← mul_neg] at h00
      exact mul_left_cancel₀ (inv_ne_zero hq0) h00
  · rintro (rfl | rfl)
    · left; intro m n; rfl
    · right; intro m n; dsimp only [φ₁, φ₂]; push_cast; ring

end MainWittTheorems

section NonVacuity

/-- Unconditional witness showing `wittParamMul (2 : ℂ) (1 : ℂ)` satisfies
`IsGradedWittQPreLie (2 : ℂ)`. -/
theorem nonvacuity_isGradedWittQPreLie :
    IsGradedWittQPreLie (2 : ℂ) (wittParamMul (2 : ℂ) (1 : ℂ)) :=
  isGradedWittQPreLie_wittParamMul (by norm_num) 1

/-- Unconditional joint-hypothesis witness for the Kaplansky–Santharoubane weight-module
classification (`witt_indecomposable_weight_rep_classification`), realized by
`WittScaledRep isCompatibleQPreLie_wittGradedMul_two_one` at `lam = 1`. -/
theorem nonvacuity_witt_indecomposable_weight_rep :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
      (_ : LieRingModule (WittAlgebra ℂ) V) (_ : LieModule ℂ (WittAlgebra ℂ) V) (lam : ℂ),
      IsIndecomposableLieModule ℂ (WittAlgebra ℂ) V ∧
        (⨆ i : ℤ, wittWeightSpace ℂ V (lam + (i : ℂ)) = ⊤) ∧
        (∀ i : ℤ, Module.finrank ℂ (wittWeightSpace ℂ V (lam + (i : ℂ))) = 1) := by
  obtain ⟨_, hind, hdim, hspan⟩ := nonvacuity_wittScaledRep_graded
  exact ⟨WittScaledRep isCompatibleQPreLie_wittGradedMul_two_one, inferInstance, inferInstance,
    inferInstance, inferInstance, 1, hind, hspan, hdim⟩

end NonVacuity

end Papers.arxiv_2607_08389

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tarik Anowar, Ripan Saha, Sayan Thokdar,
   "Nilpotency and Engel-Type Theorems for Lie Affgebras", arXiv:2608.15190,
   https://arxiv.org/abs/2608.15190. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.Abelian
public import Mathlib.Algebra.Lie.IdealOperations
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2608_15190.Quotient
public import TauCeti.Algebra.Lie.Heisenberg.Basic

import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-!
# Model Ideaf Criteria, Center, Quotient Example, and Product of Ideafs

Formalization of Sections 3, 4, and 5 of T. Anowar, R. Saha, and S. Thokdar,
*Affine Nilpotency and Engel's Theorem for Lie Affgebras* (`arXiv:2608.15190`):
- Section 3 criteria characterizing left, right, and two-sided ideafs in model Lie affgebras
  `Affgebra.Model K g κ lam hpair s`, with invariance remarks and Heisenberg sanity checks.
- Section 4 center characterization (`κ = 2 • lam`), ideaf theorem for the center (`IsUnit (2 : K)`,
  `[x, lam y] = 0`, `ad s = 0`), quotient-by-center construction, and Erratum 1 counterexamples
  and sharp repairs for the compiled abelian-center proposition.
- Section 5 product ideaf `ideafProduct K A B`, coset expansion, containment in `A ⊓ B`,
  Erratum 2 counterexamples, and sharp repaired theorems (`model_sup_isIdeaf`,
  `model_ideafProduct_isIdeaf_of_zero_params`).

All declarations rely only on standard Lean axioms.

## Main declarations

- `model_isLeftIdeaf_iff`, `model_isRightIdeaf_iff`, `model_isIdeaf_iff`: Section 3 criteria.
- `mem_model_centerSubspace_iff_of_kappa_eq`, `mem_model_centerSubspace_iff_mem_center`,
  `model_centerSubspace_isIdeaf`, `centerSubspace_isIdeaf`, `centerQuotientAffgebra`: Section 4
  center and quotient-by-center results.
- `model_mem_center_and_eq_diag_iff`, `model_sub_mem_center_of_eq_diag`,
  `model_abelian_and_eq_diag_iff`, `erratum_prop4_sign_counterexample`,
  `erratum_prop4_abelian_converse_counterexample`: Section 4 Erratum 1 counterexamples and repairs.
- `ideafProduct`, `ideafProduct_le_inf`, `isIdeaf_inf`, `model_ibracket_coset_expand`,
  `erratum_product_ideaf_not_ideaf_counterexample`, `erratum_product_ideaf_not_sum_counterexample`,
  `model_sup_isIdeaf`, `model_ideafProduct_isIdeaf_of_zero_params`: Section 5 product of ideafs,
  Erratum 2 counterexamples, and sharp repairs.

## Source correspondence

`Affine_version_of_Engel_theorem_14-08-26.tex`:
- Section 3 (Prop. 3.1 `\label{1}`, Remark 3.1, Prop. 3.2 `\label{2}`, Remark 3.2, Cor. 3.1.1):
  `model_isLeftIdeaf_iff`, `model_isLeftIdeaf_kappa_lam_ad_invt`, `model_isRightIdeaf_iff`,
  `model_isRightIdeaf_lam_ad_invt`, `model_isIdeaf_iff`.
- Section 4 (Prop. 4.1 on `Z(a) = Z(g)`, Thm. 4.2 on center ideaf, Prop. 4.3 on abelian center,
  Example 4.5 on `a / Z(a)`): `mem_model_centerSubspace_iff_mem_center`,
  `model_centerSubspace_isIdeaf`, `centerSubspace_isIdeaf`, `model_mem_center_and_eq_diag_iff`,
  `centerQuotientAffgebra`.
- Section 5 (Product of ideafs, Eq. `\label{eq15}`): `ideafProduct`,
  `model_ibracket_coset_expand`, `ideafProduct_le_inf`, `isIdeaf_inf`, `model_sup_isIdeaf`,
  `model_ideafProduct_isIdeaf_of_zero_params`.

## Formalization Notes

Two compiled-source discrepancies are formalized with genuine-carrier counterexamples and sharp
repairs (see `README.md#formalization-notes`):
1. Section 4, Proposition 4.3 (`erratum_prop4_sign_counterexample`,
   `erratum_prop4_abelian_converse_counterexample`): the sign is `lam = -ad b` rather than
   `lam = ad b`, and `κ = 0 ∧ lam = -ad b` characterizes `b ∈ Z(a)` with `{a, b} = {a, a}` rather
   than global abelianness of `a`.
2. Section 5 product of ideafs (`erratum_product_ideaf_not_ideaf_counterexample`,
   `erratum_product_ideaf_not_sum_counterexample`): `{A, B}` need not equal `s + (U + V)` and need
   not be an ideaf in general; instead `{A, B} ≤ A ⊓ B ≤ s + (U + V)` where `A ⊓ B` and
   `s + (U + V)` are ideafs, and `{A, B}` is an ideaf with direction `⁅U, V⁆` when `κ = lam = 0`
   and `s = 0`.
-/

public section

namespace Papers.arxiv_2608_15190

open LieAlgebra
open scoped Affine

/-! ### Section 1: Model Ideaf Criteria (Paper Section 3) -/

section ModelIdeafs

variable {K g : Type*} [CommRing K] [LieRing g] [LieAlgebra K g]
  {κ lam : g →ₗ[K] g} {hpair : Affgebra.IsGenDerivPair K κ lam} {s : g}

private theorem model_left_expand (a x y : g) :
    Affgebra.Model.val
        (Affgebra.ibracket (K := K)
          (Affgebra.Model.ofVal x : Affgebra.Model K g κ lam hpair s)
          (Affgebra.Model.ofVal (a + y))) - a =
      ⁅x, y⁆ + (κ - lam - (LieAlgebra.ad K g a : g →ₗ[K] g)) x + lam y + (lam a + s - a) := by
  rw [Affgebra.Model.ibracket_apply]
  have hsub : a + y - x = a + y + -x := by abel
  simp only [LinearMap.sub_apply, LieAlgebra.ad_apply, lie_add, hsub, map_add, map_neg,
    ← lie_skew a x]
  abel

private theorem model_right_expand (a x y : g) :
    Affgebra.Model.val
        (Affgebra.ibracket (K := K)
          (Affgebra.Model.ofVal (a + y) : Affgebra.Model K g κ lam hpair s)
          (Affgebra.Model.ofVal x)) - a =
      ⁅y, x⁆ + (lam + (LieAlgebra.ad K g a : g →ₗ[K] g)) x + (κ - lam) y +
        ((κ - lam) a + s - a) := by
  rw [Affgebra.Model.ibracket_apply]
  have hsub : x - (a + y) = x + -a + -y := by abel
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LieAlgebra.ad_apply, add_lie, hsub,
    map_add, map_neg]
  abel

/-- Characterization of nonempty left ideafs of a model Lie affgebra
`Affgebra.Model K g κ lam hpair s`. -/
theorem model_isLeftIdeaf_iff
    (B : AffineSubspace K (Affgebra.Model K g κ lam hpair s)) [Nonempty B] :
    IsLeftIdeaf K B ↔
      ∃ (a : g) (h : LieIdeal K g),
        B = AffineSubspace.mk' (Affgebra.Model.ofVal a) h.toSubmodule ∧
        lam a + s - a ∈ h ∧
        (∀ x : g, (κ - lam - (LieAlgebra.ad K g a : g →ₗ[K] g)) x ∈ h) ∧
        (∀ x ∈ h, lam x ∈ h) := by
  rw [isLeftIdeaf_iff]
  constructor
  · intro hB
    obtain ⟨p₀, hp₀⟩ := ‹Nonempty B›
    let a : g := Affgebra.Model.val p₀
    have haB : (Affgebra.Model.ofVal a : Affgebra.Model K g κ lam hpair s) ∈ B := by
      simpa [a] using hp₀
    have hstep : ∀ (x : g) {y : g}, y ∈ B.direction →
        ⁅x, y⁆ + (κ - lam - (LieAlgebra.ad K g a : g →ₗ[K] g)) x + lam y +
          (lam a + s - a) ∈ B.direction := fun x {y} hy ↦ by
      have hay : (Affgebra.Model.ofVal (a + y) : Affgebra.Model K g κ lam hpair s) ∈ B := by
        rw [← AffineSubspace.mk'_eq haB, AffineSubspace.mem_mk']
        simp [Affgebra.Model.vsub_eq, hy]
      have h1 := hB (Affgebra.Model.ofVal x) (Affgebra.Model.ofVal (a + y)) hay
      rw [← AffineSubspace.mk'_eq haB, AffineSubspace.mem_mk', Affgebra.Model.vsub_eq,
        Affgebra.Model.val_ofVal, model_left_expand] at h1
      exact h1
    have h1 : lam a + s - a ∈ B.direction := by
      simpa only [zero_lie, map_zero, add_zero, zero_add] using hstep 0 B.direction.zero_mem
    have h2 : ∀ x : g, (κ - lam - (LieAlgebra.ad K g a : g →ₗ[K] g)) x ∈ B.direction := fun x ↦ by
      have hx := hstep x B.direction.zero_mem
      simp only [lie_zero, zero_add, map_zero, add_zero] at hx
      simpa only [add_sub_cancel_right] using B.direction.sub_mem hx h1
    have h3 : ∀ y ∈ B.direction, lam y ∈ B.direction := fun y hy ↦ by
      have hy' := hstep 0 hy
      simp only [zero_lie, map_zero, zero_add] at hy'
      simpa only [add_sub_cancel_right] using B.direction.sub_mem hy' h1
    have hlie : ∀ {x y : g}, y ∈ B.direction → ⁅x, y⁆ ∈ B.direction := fun {x y} hy ↦ by
      have hsub := B.direction.sub_mem (hstep x hy)
        (B.direction.add_mem (B.direction.add_mem (h2 x) (h3 y hy)) h1)
      have heq : ⁅x, y⁆ + (κ - lam - (LieAlgebra.ad K g a : g →ₗ[K] g)) x + lam y +
          (lam a + s - a) - ((κ - lam - (LieAlgebra.ad K g a : g →ₗ[K] g)) x + lam y +
          (lam a + s - a)) = ⁅x, y⁆ := by abel
      rwa [heq] at hsub
    exact ⟨a, { B.direction with lie_mem := hlie }, (AffineSubspace.mk'_eq haB).symm, h1, h2, h3⟩
  · rintro ⟨a, h, hB, h1, h2, h3⟩ p q hq
    rw [hB, AffineSubspace.mem_mk', Affgebra.Model.vsub_eq, Affgebra.Model.val_ofVal] at hq ⊢
    have hq' : Affgebra.Model.val q = a + (Affgebra.Model.val q - a) := by abel
    rw [← Affgebra.Model.ofVal_val p, ← Affgebra.Model.ofVal_val q, hq', model_left_expand]
    exact h.add_mem (h.add_mem (h.add_mem (h.lie_mem hq) (h2 _)) (h3 _ hq)) h1

/-- When `(κ - lam - ad a)(g) ⊆ h`, the ideal `h` is invariant under `κ - lam - ad a`. -/
theorem model_isLeftIdeaf_kappa_lam_ad_invt {a : g} {h : LieIdeal K g}
    (h2 : ∀ x : g, (κ - lam - (LieAlgebra.ad K g a : g →ₗ[K] g)) x ∈ h) :
    ∀ y ∈ h, (κ - lam - (LieAlgebra.ad K g a : g →ₗ[K] g)) y ∈ h :=
  fun y _ ↦ h2 y

/-- Characterization of nonempty right ideafs of a model Lie affgebra
`Affgebra.Model K g κ lam hpair s`. -/
theorem model_isRightIdeaf_iff
    (B : AffineSubspace K (Affgebra.Model K g κ lam hpair s)) [Nonempty B] :
    IsRightIdeaf K B ↔
      ∃ (a : g) (h : LieIdeal K g),
        B = AffineSubspace.mk' (Affgebra.Model.ofVal a) h.toSubmodule ∧
        (κ - lam) a + s - a ∈ h ∧
        (∀ x : g, (lam + (LieAlgebra.ad K g a : g →ₗ[K] g)) x ∈ h) ∧
        (∀ x ∈ h, (κ - lam) x ∈ h) := by
  rw [isRightIdeaf_iff]
  constructor
  · intro hB
    obtain ⟨p₀, hp₀⟩ := ‹Nonempty B›
    let a : g := Affgebra.Model.val p₀
    have haB : (Affgebra.Model.ofVal a : Affgebra.Model K g κ lam hpair s) ∈ B := by
      simpa [a] using hp₀
    have hstep : ∀ (x : g) {y : g}, y ∈ B.direction →
        ⁅y, x⁆ + (lam + (LieAlgebra.ad K g a : g →ₗ[K] g)) x + (κ - lam) y +
          ((κ - lam) a + s - a) ∈ B.direction := fun x {y} hy ↦ by
      have hay : (Affgebra.Model.ofVal (a + y) : Affgebra.Model K g κ lam hpair s) ∈ B := by
        rw [← AffineSubspace.mk'_eq haB, AffineSubspace.mem_mk']
        simp [Affgebra.Model.vsub_eq, hy]
      have h1 := hB (Affgebra.Model.ofVal x) (Affgebra.Model.ofVal (a + y)) hay
      rw [← AffineSubspace.mk'_eq haB, AffineSubspace.mem_mk', Affgebra.Model.vsub_eq,
        Affgebra.Model.val_ofVal, model_right_expand] at h1
      exact h1
    have h1 : (κ - lam) a + s - a ∈ B.direction := by
      simpa only [zero_lie, map_zero, add_zero, zero_add] using hstep 0 B.direction.zero_mem
    have h2 : ∀ x : g, (lam + (LieAlgebra.ad K g a : g →ₗ[K] g)) x ∈ B.direction := fun x ↦ by
      have hx := hstep x B.direction.zero_mem
      simp only [zero_lie, zero_add, map_zero, add_zero] at hx
      simpa only [add_sub_cancel_right] using B.direction.sub_mem hx h1
    have h3 : ∀ y ∈ B.direction, (κ - lam) y ∈ B.direction := fun y hy ↦ by
      have hy' := hstep 0 hy
      simp only [lie_zero, map_zero, zero_add] at hy'
      simpa only [add_sub_cancel_right] using B.direction.sub_mem hy' h1
    have hlie : ∀ {x y : g}, y ∈ B.direction → ⁅x, y⁆ ∈ B.direction := fun {x y} hy ↦ by
      have hsub := B.direction.sub_mem (hstep x hy)
        (B.direction.add_mem (B.direction.add_mem (h2 x) (h3 y hy)) h1)
      have heq : ⁅y, x⁆ + (lam + (LieAlgebra.ad K g a : g →ₗ[K] g)) x + (κ - lam) y +
          ((κ - lam) a + s - a) - ((lam + (LieAlgebra.ad K g a : g →ₗ[K] g)) x +
          (κ - lam) y + ((κ - lam) a + s - a)) = ⁅y, x⁆ := by abel
      rw [heq] at hsub
      rw [← lie_skew x y]
      exact B.direction.neg_mem hsub
    exact ⟨a, { B.direction with lie_mem := hlie }, (AffineSubspace.mk'_eq haB).symm, h1, h2, h3⟩
  · rintro ⟨a, h, hB, h1, h2, h3⟩ p q hq
    rw [hB, AffineSubspace.mem_mk', Affgebra.Model.vsub_eq, Affgebra.Model.val_ofVal] at hq ⊢
    have hq' : Affgebra.Model.val q = a + (Affgebra.Model.val q - a) := by abel
    rw [← Affgebra.Model.ofVal_val p, ← Affgebra.Model.ofVal_val q, hq', model_right_expand]
    have hyx : ⁅Affgebra.Model.val q - a, Affgebra.Model.val p⁆ ∈ h := by
      rw [← lie_skew (Affgebra.Model.val q - a) (Affgebra.Model.val p)]
      exact h.neg_mem (h.lie_mem hq)
    exact h.add_mem (h.add_mem (h.add_mem hyx (h2 _)) (h3 _ hq)) h1

/-- When `(lam + ad a)(g) ⊆ h`, the ideal `h` is invariant under `lam + ad a`. -/
theorem model_isRightIdeaf_lam_ad_invt {a : g} {h : LieIdeal K g}
    (h2 : ∀ x : g, (lam + (LieAlgebra.ad K g a : g →ₗ[K] g)) x ∈ h) :
    ∀ y ∈ h, (lam + (LieAlgebra.ad K g a : g →ₗ[K] g)) y ∈ h :=
  fun y _ ↦ h2 y

private theorem lieIdeal_eq_of_mk' {a a' : g} {h h' : LieIdeal K g}
    (heq : (AffineSubspace.mk' (Affgebra.Model.ofVal a : Affgebra.Model K g κ lam hpair s)
        h.toSubmodule) =
      AffineSubspace.mk' (Affgebra.Model.ofVal a') h'.toSubmodule) :
    h.toSubmodule = h'.toSubmodule ∧ a - a' ∈ h' := by
  have hdir : h.toSubmodule = h'.toSubmodule := by
    have h1 := congrArg AffineSubspace.direction heq
    simpa only [AffineSubspace.direction_mk'] using h1
  have haB : (Affgebra.Model.ofVal a : Affgebra.Model K g κ lam hpair s) ∈
      AffineSubspace.mk' (Affgebra.Model.ofVal a') h'.toSubmodule := by
    rw [← heq]; exact AffineSubspace.self_mem_mk' _ _
  rw [AffineSubspace.mem_mk', Affgebra.Model.vsub_eq, Affgebra.Model.val_ofVal,
    Affgebra.Model.val_ofVal] at haB
  exact ⟨hdir, haB⟩

/-- Characterization of nonempty two-sided ideafs of a model Lie affgebra
`Affgebra.Model K g κ lam hpair s`. -/
theorem model_isIdeaf_iff
    (B : AffineSubspace K (Affgebra.Model K g κ lam hpair s)) [Nonempty B] :
    IsIdeaf K B ↔
      ∃ (a : g) (h : LieIdeal K g),
        B = AffineSubspace.mk' (Affgebra.Model.ofVal a) h.toSubmodule ∧
        lam a + s - a ∈ h ∧
        (∀ x : g, (κ - lam - (LieAlgebra.ad K g a : g →ₗ[K] g)) x ∈ h) ∧
        (∀ x ∈ h, lam x ∈ h) ∧
        (κ - lam) a + s - a ∈ h ∧
        (∀ x : g, (lam + (LieAlgebra.ad K g a : g →ₗ[K] g)) x ∈ h) ∧
        (∀ x ∈ h, (κ - lam) x ∈ h) := by
  rw [isIdeaf_iff_left_right, model_isLeftIdeaf_iff, model_isRightIdeaf_iff]
  constructor
  · rintro ⟨⟨a, h, hB, hl1, hl2, hl3⟩, ⟨a', h', hB', hr1, hr2, hr3⟩⟩
    obtain ⟨hdir, ha_sub'⟩ := lieIdeal_eq_of_mk' (hB.symm.trans hB')
    have hmem_iff : ∀ v : g, v ∈ h ↔ v ∈ h' := fun v ↦ by
      change v ∈ h.toSubmodule ↔ v ∈ h'.toSubmodule; rw [hdir]
    have ha_sub : a - a' ∈ h := (hmem_iff _).mpr ha_sub'
    have hr3' : ∀ x ∈ h, (κ - lam) x ∈ h := fun x hx ↦
      (hmem_iff _).mpr (hr3 x ((hmem_iff x).mp hx))
    have hr1' : (κ - lam) a + s - a ∈ h := by
      have hdiff : (κ - lam) a + s - a =
          ((κ - lam) a' + s - a') + (κ - lam) (a - a') - (a - a') := by rw [map_sub]; abel
      rw [hdiff]
      exact h.sub_mem (h.add_mem ((hmem_iff _).mpr hr1) (hr3' _ ha_sub)) ha_sub
    have hr2' : ∀ x : g, (lam + (LieAlgebra.ad K g a : g →ₗ[K] g)) x ∈ h := fun x ↦ by
      have hdiff : (lam + (LieAlgebra.ad K g a : g →ₗ[K] g)) x =
          (lam + (LieAlgebra.ad K g a' : g →ₗ[K] g)) x + ⁅a - a', x⁆ := by
        simp only [LinearMap.add_apply, LieAlgebra.ad_apply, sub_lie]; abel
      have hlie : ⁅a - a', x⁆ ∈ h := by
        rw [← lie_skew (a - a') x]; exact h.neg_mem (h.lie_mem ha_sub)
      rw [hdiff]; exact h.add_mem ((hmem_iff _).mpr (hr2 x)) hlie
    exact ⟨a, h, hB, hl1, hl2, hl3, hr1', hr2', hr3'⟩
  · rintro ⟨a, h, hB, hl1, hl2, hl3, hr1, hr2, hr3⟩
    exact ⟨⟨a, h, hB, hl1, hl2, hl3⟩, ⟨a, h, hB, hr1, hr2, hr3⟩⟩

/-- Every nonempty two-sided ideaf `B = a + h` of `Affgebra.Model K g κ lam hpair s` contains the
constant `Affgebra.Model.ofVal s`, so `s - a ∈ h` and `B = s + h`. -/
theorem model_isIdeaf_s_sub_mem {a : g} {h : LieIdeal K g}
    (hB : IsIdeaf K
      (AffineSubspace.mk' (Affgebra.Model.ofVal a : Affgebra.Model K g κ lam hpair s)
        h.toSubmodule)) :
    s - a ∈ h := by
  have : Nonempty (AffineSubspace.mk'
      (Affgebra.Model.ofVal a : Affgebra.Model K g κ lam hpair s) h.toSubmodule) :=
    ⟨⟨Affgebra.Model.ofVal a, AffineSubspace.self_mem_mk' _ _⟩⟩
  obtain ⟨a', h', heq, hl1, _, _, _, hr2, _⟩ := (model_isIdeaf_iff _).mp hB
  obtain ⟨hdir, haa'⟩ := lieIdeal_eq_of_mk' heq
  have hmem_iff : ∀ v : g, v ∈ h ↔ v ∈ h' := fun v ↦ by
    change v ∈ h.toSubmodule ↔ v ∈ h'.toSubmodule; rw [hdir]
  have hlama' : lam a' ∈ h' := by
    simpa only [LinearMap.add_apply, LieAlgebra.ad_apply, lie_self, add_zero] using hr2 a'
  have hsa' : s - a' ∈ h' := by
    have hsub := h'.sub_mem hl1 hlama'
    have heq' : lam a' + s - a' - lam a' = s - a' := by abel
    rwa [heq'] at hsub
  have hsa : s - a ∈ h' := by
    have heq' : s - a = (s - a') - (a - a') := by abel
    rw [heq']; exact h'.sub_mem hsa' haa'
  exact (hmem_iff _).mpr hsa

/-- Every nonempty two-sided ideaf `B = a + h` of `Affgebra.Model K g κ lam hpair s` can be
re-centered at `Affgebra.Model.ofVal s`. -/
theorem model_isIdeaf_eq_mk'_s {a : g} {h : LieIdeal K g}
    (hB : IsIdeaf K
      (AffineSubspace.mk' (Affgebra.Model.ofVal a : Affgebra.Model K g κ lam hpair s)
        h.toSubmodule)) :
    AffineSubspace.mk' (Affgebra.Model.ofVal a : Affgebra.Model K g κ lam hpair s) h.toSubmodule =
      AffineSubspace.mk' (Affgebra.Model.ofVal s) h.toSubmodule := by
  have hs_mem : (Affgebra.Model.ofVal s : Affgebra.Model K g κ lam hpair s) ∈
      AffineSubspace.mk' (Affgebra.Model.ofVal a) h.toSubmodule := by
    rw [AffineSubspace.mem_mk', Affgebra.Model.vsub_eq, Affgebra.Model.val_ofVal,
      Affgebra.Model.val_ofVal]
    exact model_isIdeaf_s_sub_mem hB
  have h1 := AffineSubspace.mk'_eq hs_mem
  rw [AffineSubspace.direction_mk'] at h1
  exact h1.symm

private theorem model_ibracket_zero_zero :
    Affgebra.ibracket (K := K)
        (Affgebra.Model.ofVal (0 : g) : Affgebra.Model K g κ lam hpair 0)
        (Affgebra.Model.ofVal 0) =
      Affgebra.Model.ofVal 0 := by
  apply Affgebra.Model.ext
  rw [Affgebra.Model.ibracket_apply]
  simp only [lie_self, sub_self, map_zero, add_zero, Affgebra.Model.val_ofVal]

private theorem model_zero_params_isIdeaf
    {hpair0 : Affgebra.IsGenDerivPair K (0 : g →ₗ[K] g) 0} (h : LieIdeal K g) :
    IsIdeaf K
      (AffineSubspace.mk' (Affgebra.Model.ofVal (0 : g) : Affgebra.Model K g 0 0 hpair0 0)
        h.toSubmodule) := by
  have : Nonempty (AffineSubspace.mk'
      (Affgebra.Model.ofVal (0 : g) : Affgebra.Model K g 0 0 hpair0 0) h.toSubmodule) :=
    ⟨⟨Affgebra.Model.ofVal 0, AffineSubspace.self_mem_mk' _ _⟩⟩
  rw [model_isIdeaf_iff]
  refine ⟨0, h, rfl, ?_, fun x ↦ ?_, fun x _ ↦ ?_, ?_, fun x ↦ ?_, fun x _ ↦ ?_⟩ <;> simp

end ModelIdeafs

section ModelIdeafExamples

/-- The zero pair `(0, 0)` is a generalized derivation pair on any Lie algebra `g`. -/
theorem isGenDerivPair_zero (K g : Type*) [CommRing K] [LieRing g] [LieAlgebra K g] :
    Affgebra.IsGenDerivPair K (0 : g →ₗ[K] g) 0 := by
  rw [Affgebra.isGenDerivPair_iff]
  intro a b
  simp only [LinearMap.zero_apply, zero_lie, lie_zero, add_zero, sub_zero]

/-- Positive sanity check on `TauCeti.heisenberg ℝ`: with `κ = 0`, `lam = 0`, `s = 0`, the center
`ℝ ∙ heisenbergZ ℝ` through `0` is a proper nonempty two-sided ideaf. -/
theorem heisenberg_center_model_isIdeaf :
    let hpair := isGenDerivPair_zero ℝ (TauCeti.heisenberg ℝ)
    let B : AffineSubspace ℝ (Affgebra.Model ℝ (TauCeti.heisenberg ℝ) 0 0 hpair 0) :=
      AffineSubspace.mk' (Affgebra.Model.ofVal 0)
        (LieAlgebra.center ℝ (TauCeti.heisenberg ℝ)).toSubmodule
    IsIdeaf ℝ B ∧ B ≠ ⊥ ∧ B ≠ ⊤ := by
  intro hpair B
  refine ⟨model_zero_params_isIdeaf (LieAlgebra.center ℝ (TauCeti.heisenberg ℝ)), ?_, ?_⟩
  · intro hbot
    have h0 : (Affgebra.Model.ofVal 0 :
        Affgebra.Model ℝ (TauCeti.heisenberg ℝ) 0 0 hpair 0) ∈ B :=
      AffineSubspace.self_mem_mk' _ _
    rw [hbot] at h0
    exact h0
  · intro htop
    have hx : (Affgebra.Model.ofVal (TauCeti.heisenbergX ℝ) :
        Affgebra.Model ℝ (TauCeti.heisenberg ℝ) 0 0 hpair 0) ∈ B := by
      rw [htop]; trivial
    rw [AffineSubspace.mem_mk', Affgebra.Model.vsub_eq, Affgebra.Model.val_ofVal,
      Affgebra.Model.val_ofVal, sub_zero] at hx
    have hxy := (LieModule.mem_maxTrivSubmodule _ _ _ _).mp hx (TauCeti.heisenbergY ℝ)
    rw [TauCeti.lie_heisenbergY_heisenbergX, neg_eq_zero] at hxy
    exact TauCeti.heisenbergZ_ne_zero hxy

/-- Negative sanity check on `TauCeti.heisenberg ℝ`: translating the center by `heisenbergX ℝ`
fails `s - a ∈ h` and is not a left ideaf (hence not an ideaf). -/
theorem heisenberg_shifted_center_model_not_isIdeaf :
    let hpair := isGenDerivPair_zero ℝ (TauCeti.heisenberg ℝ)
    let B : AffineSubspace ℝ (Affgebra.Model ℝ (TauCeti.heisenberg ℝ) 0 0 hpair 0) :=
      AffineSubspace.mk' (Affgebra.Model.ofVal (TauCeti.heisenbergX ℝ))
        (LieAlgebra.center ℝ (TauCeti.heisenberg ℝ)).toSubmodule
    ¬ IsLeftIdeaf ℝ B ∧ ¬ IsIdeaf ℝ B := by
  intro hpair B
  have hnotL : ¬ IsLeftIdeaf ℝ B := by
    intro hL
    rw [isLeftIdeaf_iff] at hL
    have hmem := hL (Affgebra.Model.ofVal 0) (Affgebra.Model.ofVal (TauCeti.heisenbergX ℝ))
      (AffineSubspace.self_mem_mk' _ _)
    rw [AffineSubspace.mem_mk', Affgebra.Model.vsub_eq, Affgebra.Model.ibracket_apply,
      Affgebra.Model.val_ofVal] at hmem
    simp only [zero_lie, LinearMap.zero_apply, add_zero, zero_sub] at hmem
    have hxy := (LieModule.mem_maxTrivSubmodule _ _ _ _).mp hmem (TauCeti.heisenbergY ℝ)
    rw [lie_neg, TauCeti.lie_heisenbergY_heisenbergX, neg_neg] at hxy
    exact TauCeti.heisenbergZ_ne_zero hxy
  exact ⟨hnotL, fun h ↦ hnotL ((isIdeaf_iff_left_right ℝ).mp h).1⟩

end ModelIdeafExamples

/-! ### Section 2: Center, Ideaf Theorem, Quotient Example, and Erratum 1 (Paper Section 4) -/

section CenterResults

variable {K g : Type*} [CommRing K] [LieRing g] [LieAlgebra K g]

private theorem two_smul_cancel {M : Type*} [AddCommGroup M] [Module K M]
    (h2 : IsUnit (2 : K)) {v : M} (hv : (2 : K) • v = 0) : v = 0 := by
  obtain ⟨u, hu⟩ := h2
  have hu' : (u : K) • v = 0 := by rwa [hu]
  have h := congrArg (fun x : M ↦ ((u⁻¹ : Kˣ) : K) • x) hu'
  simpa [← mul_smul] using h

/-- When `κ = 2 • lam`, an element `ofVal b` belongs to the center of
`Affgebra.Model K g (2 • lam) lam hpair s` iff `⁅a, b⁆ = ⁅b, a⁆` for all `a : g`. -/
theorem mem_model_centerSubspace_iff_of_kappa_eq
    {lam : g →ₗ[K] g} {hpair : Affgebra.IsGenDerivPair K ((2 : K) • lam) lam} {s b : g} :
    (Affgebra.Model.ofVal b : Affgebra.Model K g ((2 : K) • lam) lam hpair s) ∈
      centerSubspace K ↔ ∀ a : g, ⁅a, b⁆ = ⁅b, a⁆ := by
  rw [mem_centerSubspace_iff]
  constructor
  · intro h a
    have ha := congrArg Affgebra.Model.val (h (Affgebra.Model.ofVal a))
    rw [Affgebra.Model.ibracket_apply, Affgebra.Model.ibracket_apply] at ha
    simp only [two_smul, LinearMap.add_apply, map_sub] at ha
    rw [← sub_eq_zero]
    calc ⁅a, b⁆ - ⁅b, a⁆
      _ = (⁅a, b⁆ + (lam a + lam a) + (lam b - lam a) + s) -
          (⁅b, a⁆ + (lam b + lam b) + (lam a - lam b) + s) := by abel
      _ = 0 := by rw [ha, sub_self]
  · intro h p
    apply Affgebra.Model.ext
    rw [← Affgebra.Model.ofVal_val p, Affgebra.Model.ibracket_apply,
      Affgebra.Model.ibracket_apply]
    simp only [two_smul, LinearMap.add_apply, map_sub, h (Affgebra.Model.val p)]
    abel

/-- When `IsUnit (2 : K)` and `κ = 2 • lam`, membership in the affgebra center `centerSubspace K`
coincides with membership in `LieAlgebra.center K g`. -/
theorem mem_model_centerSubspace_iff_mem_center
    (h2 : IsUnit (2 : K))
    {lam : g →ₗ[K] g} {hpair : Affgebra.IsGenDerivPair K ((2 : K) • lam) lam} {s b : g} :
    (Affgebra.Model.ofVal b : Affgebra.Model K g ((2 : K) • lam) lam hpair s) ∈
      centerSubspace K ↔ b ∈ LieAlgebra.center K g := by
  rw [mem_model_centerSubspace_iff_of_kappa_eq, LieModule.mem_maxTrivSubmodule]
  constructor
  · intro h a
    have ha : (2 : K) • ⁅a, b⁆ = 0 := by
      rw [two_smul]
      calc ⁅a, b⁆ + ⁅a, b⁆ = ⁅a, b⁆ + ⁅b, a⁆ := by rw [h a]
        _ = ⁅a, b⁆ + -⁅a, b⁆ := by rw [← lie_skew b a]
        _ = 0 := add_neg_cancel _
    exact two_smul_cancel h2 ha
  · intro h a
    rw [h a, ← lie_skew b a, h a, neg_zero]

/-- When `IsUnit (2 : K)` and `κ = 2 • lam`, `centerSubspace K` equals `0 + LieAlgebra.center K g`
as an affine subspace of `Affgebra.Model K g (2 • lam) lam hpair s`. -/
theorem model_centerSubspace_eq_center
    (h2 : IsUnit (2 : K))
    {lam : g →ₗ[K] g} {hpair : Affgebra.IsGenDerivPair K ((2 : K) • lam) lam} {s : g} :
    centerSubspace K (P := Affgebra.Model K g ((2 : K) • lam) lam hpair s) =
      AffineSubspace.mk' (Affgebra.Model.ofVal (0 : g))
        (LieAlgebra.center K g).toSubmodule := by
  ext p
  rw [← Affgebra.Model.ofVal_val p, mem_model_centerSubspace_iff_mem_center h2,
    AffineSubspace.mem_mk', Affgebra.Model.vsub_eq, Affgebra.Model.val_ofVal,
    Affgebra.Model.val_ofVal, sub_zero]
  rfl

/-- When `κ = 2 • lam`, `centerSubspace K` of `Affgebra.Model K g (2 • lam) lam hpair s` is
nonempty (contains `Affgebra.Model.ofVal 0`). -/
theorem model_centerSubspace_nonempty
    {lam : g →ₗ[K] g} {hpair : Affgebra.IsGenDerivPair K ((2 : K) • lam) lam} {s : g} :
    (centerSubspace K (P := Affgebra.Model K g ((2 : K) • lam) lam hpair s) :
      Set (Affgebra.Model K g ((2 : K) • lam) lam hpair s)).Nonempty := by
  refine ⟨Affgebra.Model.ofVal 0, ?_⟩
  rw [SetLike.mem_coe, mem_model_centerSubspace_iff_of_kappa_eq]
  intro a
  rw [lie_zero, zero_lie]

/-- When `IsUnit (2 : K)`, `κ = 2 • lam`, `[x, lam y] = 0` for all `x, y`, and `ad s = 0`, the
center `centerSubspace K` is a two-sided ideaf of `Affgebra.Model K g (2 • lam) lam hpair s`. -/
theorem model_centerSubspace_isIdeaf
    (h2 : IsUnit (2 : K))
    {lam : g →ₗ[K] g} {hpair : Affgebra.IsGenDerivPair K ((2 : K) • lam) lam} {s : g}
    (hlam : ∀ x y : g, ⁅x, lam y⁆ = 0) (hs : ∀ x : g, ⁅x, s⁆ = 0) :
    IsIdeaf K (centerSubspace K (P := Affgebra.Model K g ((2 : K) • lam) lam hpair s)) := by
  have hL : IsLeftIdeaf K
      (centerSubspace K (P := Affgebra.Model K g ((2 : K) • lam) lam hpair s)) := by
    rw [isLeftIdeaf_iff]
    intro c b hb
    rw [← Affgebra.Model.ofVal_val b, mem_model_centerSubspace_iff_mem_center h2] at hb
    rw [← Affgebra.Model.ofVal_val (Affgebra.ibracket (K := K) c b),
      mem_model_centerSubspace_iff_mem_center h2, LieModule.mem_maxTrivSubmodule]
    intro a
    rw [← Affgebra.Model.ofVal_val c, ← Affgebra.Model.ofVal_val b,
      Affgebra.Model.ibracket_apply]
    have hcb : ⁅Affgebra.Model.val c, Affgebra.Model.val b⁆ = 0 :=
      (LieModule.mem_maxTrivSubmodule _ _ _ _).mp hb (Affgebra.Model.val c)
    rw [hcb, zero_add]
    simp only [two_smul, LinearMap.add_apply, map_sub]
    have hsimp : lam (Affgebra.Model.val c) + lam (Affgebra.Model.val c) +
        (lam (Affgebra.Model.val b) - lam (Affgebra.Model.val c)) + s =
        lam (Affgebra.Model.val c) + lam (Affgebra.Model.val b) + s := by abel
    rw [hsimp, lie_add, lie_add, hlam, hlam, hs, add_zero, add_zero]
  rw [isIdeaf_iff_left_right]
  refine ⟨hL, ?_⟩
  rw [isRightIdeaf_iff]
  intro c b hb
  rw [← (mem_centerSubspace_iff K).mp hb c]
  exact (isLeftIdeaf_iff K).mp hL c b hb

/-- Coordinate-free center-ideaf theorem for an arbitrary `Affgebra K P` via
`Affgebra.reconstructEquiv o`. -/
theorem centerSubspace_isIdeaf {V P : Type*} [AddCommGroup V] [Module K V] [AffineSpace V P]
    [Affgebra K P] (o : P) (h2 : IsUnit (2 : K))
    (hκ : Affgebra.reconstructKappa (K := K) o = (2 : K) • Affgebra.reconstructLam (K := K) o)
    (hlam : ∀ x y : Affgebra.TangentFibre K P o,
      ⁅x, Affgebra.reconstructLam (K := K) o y⁆ = 0)
    (hs : ∀ x : Affgebra.TangentFibre K P o, ⁅x, Affgebra.reconstructS (K := K) o⁆ = 0) :
    IsIdeaf K (centerSubspace K (P := P)) := by
  let e := Affgebra.reconstructEquiv (K := K) o
  have hpair' : Affgebra.IsGenDerivPair K
      ((2 : K) • Affgebra.reconstructLam (K := K) o) (Affgebra.reconstructLam (K := K) o) := by
    rw [← hκ]; exact Affgebra.reconstruct_isGenDerivPair (K := K) o
  let e' : Affgebra.Equiv K P
      (Affgebra.Model K (Affgebra.TangentFibre K P o)
        ((2 : K) • Affgebra.reconstructLam (K := K) o)
        (Affgebra.reconstructLam (K := K) o) hpair' (Affgebra.reconstructS (K := K) o)) :=
    { toFun := fun p ↦ Affgebra.Model.ofVal (Affgebra.toTangent o p)
      invFun := fun x ↦ Affgebra.ofTangent o (Affgebra.Model.val x)
      left_inv := fun p ↦ by simp
      right_inv := fun x ↦ by simp
      linear := (Affgebra.TangentFibre.toVectorLinearEquiv o).symm
      map_vadd' := fun p v ↦ by
        apply Affgebra.Model.ext
        simp only [Affgebra.Model.val_vadd]
        apply (Affgebra.TangentFibre.toVectorLinearEquiv (K := K) o).injective
        simp [vadd_vsub_assoc]
      map_ibracket' := fun a b ↦ by
        apply Affgebra.Model.ext
        have h := congrArg Affgebra.Model.val (e.map_ibracket a b)
        simpa only [e, Affgebra.reconstructEquiv_apply, Affgebra.Model.ibracket_apply,
          Affgebra.Model.val_ofVal, hκ] using h }
  have hM := model_centerSubspace_isIdeaf h2 (hpair := hpair') hlam hs
  have hmem_iff : ∀ p : P, p ∈ centerSubspace K ↔ e' p ∈ centerSubspace K := fun p ↦ by
    simp only [mem_centerSubspace_iff]
    constructor
    · intro hp q
      rw [← e'.apply_symm_apply q, ← e'.map_ibracket, ← e'.map_ibracket, hp (e'.symm q)]
    · intro hp a
      exact e'.toAffineEquiv.injective (by
        rw [Affgebra.Equiv.coe_toAffineEquiv, e'.map_ibracket, e'.map_ibracket, hp (e' a)])
  rw [isIdeaf_iff_left_right, isLeftIdeaf_iff, isRightIdeaf_iff]
  have hML := (isLeftIdeaf_iff K).mp ((isIdeaf_iff_left_right K).mp hM).1
  have hMR := (isRightIdeaf_iff K).mp ((isIdeaf_iff_left_right K).mp hM).2
  refine ⟨fun a b hb ↦ ?_, fun a b hb ↦ ?_⟩
  · rw [hmem_iff, e'.map_ibracket]; exact hML (e' a) (e' b) ((hmem_iff b).mp hb)
  · rw [hmem_iff, e'.map_ibracket]; exact hMR (e' a) (e' b) ((hmem_iff b).mp hb)

/-- Whenever `centerSubspace K (P := P)` is nonempty and an ideaf, the quotient
`IdeafQuotient K (centerSubspace K (P := P)) hne` is a Lie affgebra. -/
@[instance_reducible]
def centerQuotientAffgebra {V P : Type*} [AddCommGroup V] [Module K V] [AffineSpace V P]
    [Affgebra K P]
    (hne : (centerSubspace K (P := P) : Set P).Nonempty)
    (hi : IsIdeaf K (centerSubspace K (P := P))) :
    Affgebra K (IdeafQuotient K (centerSubspace K (P := P)) hne) :=
  quotientAffgebra K hne hi

/-- Quotient Lie affgebra of `Affgebra.Model K g (2 • lam) lam hpair s` by `centerSubspace K`
when `IsUnit (2 : K)`, `[x, lam y] = 0`, and `ad s = 0`. -/
@[instance_reducible]
def modelCenterQuotientAffgebra (h2 : IsUnit (2 : K))
    {lam : g →ₗ[K] g} {hpair : Affgebra.IsGenDerivPair K ((2 : K) • lam) lam} {s : g}
    (hlam : ∀ x y : g, ⁅x, lam y⁆ = 0) (hs : ∀ x : g, ⁅x, s⁆ = 0) :
    Affgebra K
      (IdeafQuotient K
        (centerSubspace K (P := Affgebra.Model K g ((2 : K) • lam) lam hpair s))
        model_centerSubspace_nonempty) :=
  centerQuotientAffgebra model_centerSubspace_nonempty
    (model_centerSubspace_isIdeaf h2 hlam hs)

end CenterResults

section CenterCounterexamples

attribute [local instance] LieRing.ofAssociativeRing

/-- Every pair `(κ, lam)` of `ℝ`-linear maps on `ℝ` is a generalized derivation pair because `ℝ`
is an abelian Lie algebra. -/
theorem isGenDerivPair_abelian_real (κ lam : ℝ →ₗ[ℝ] ℝ) :
    Affgebra.IsGenDerivPair ℝ κ lam := by
  rw [Affgebra.isGenDerivPair_iff]
  intro a b
  have h0 : ∀ x y : ℝ, ⁅x, y⁆ = 0 := fun x y ↦ by change x * y - y * x = 0; ring
  simp only [h0, map_zero, add_zero, sub_zero]

/-- Sharpness witness showing that without `κ = 2 • lam`, `centerSubspace` need not equal
`LieAlgebra.center`: on `g = ℝ` with `κ = 0, lam = id, s = 0`, `centerSubspace ℝ = ⊥` while
`LieAlgebra.center ℝ ℝ = ⊤`. -/
theorem centerSubspace_ne_center_of_kappa_ne :
    let hpair := isGenDerivPair_abelian_real 0 LinearMap.id
    centerSubspace ℝ (P := Affgebra.Model ℝ ℝ 0 LinearMap.id hpair 0) = ⊥ ∧
      LieAlgebra.center ℝ ℝ = ⊤ := by
  intro hpair
  refine ⟨?_, ?_⟩
  · ext p
    simp only [AffineSubspace.notMem_bot, iff_false, mem_centerSubspace_iff]
    intro h
    have h1 := congrArg Affgebra.Model.val
      (h (Affgebra.Model.ofVal (Affgebra.Model.val p + 1)))
    rw [← Affgebra.Model.ofVal_val p, Affgebra.Model.ibracket_apply,
      Affgebra.Model.ibracket_apply] at h1
    have hlie : ∀ x y : ℝ, ⁅x, y⁆ = 0 := fun x y ↦ by change x * y - y * x = 0; ring
    simp only [hlie, LinearMap.zero_apply, LinearMap.id_apply, Affgebra.Model.val_ofVal,
      zero_add, add_zero] at h1
    linarith
  · ext x
    simp only [LieSubmodule.mem_top, iff_true, LieModule.mem_maxTrivSubmodule]
    intro y
    change y * x - x * y = 0
    ring

/-- Sharpness witness showing that dropping `ad s = 0` allows `centerSubspace` to fail to be an
ideaf (`TauCeti.heisenberg ℝ`, `κ = lam = 0`, `s = heisenbergX ℝ`). -/
theorem centerSubspace_not_isIdeaf_of_s_not_central :
    let hpair : Affgebra.IsGenDerivPair ℝ
        ((2 : ℝ) • (0 : TauCeti.heisenberg ℝ →ₗ[ℝ] TauCeti.heisenberg ℝ)) 0 := by
      simpa only [smul_zero] using isGenDerivPair_zero ℝ (TauCeti.heisenberg ℝ)
    ¬ IsIdeaf ℝ
        (centerSubspace ℝ (P := Affgebra.Model ℝ (TauCeti.heisenberg ℝ)
          ((2 : ℝ) • 0) 0 hpair (TauCeti.heisenbergX ℝ))) := by
  intro hpair hi
  have h0 : (Affgebra.Model.ofVal (0 : TauCeti.heisenberg ℝ) :
      Affgebra.Model ℝ (TauCeti.heisenberg ℝ) ((2 : ℝ) • 0) 0 hpair
        (TauCeti.heisenbergX ℝ)) ∈ centerSubspace ℝ := by
    rw [mem_model_centerSubspace_iff_of_kappa_eq]
    intro a; rw [lie_zero, zero_lie]
  have hiL := (isLeftIdeaf_iff ℝ).mp ((isIdeaf_iff_left_right ℝ).mp hi).1
  have hbr := hiL (Affgebra.Model.ofVal 0) (Affgebra.Model.ofVal 0) h0
  rw [← Affgebra.Model.ofVal_val (Affgebra.ibracket (K := ℝ) _ _),
    mem_model_centerSubspace_iff_mem_center (isUnit_iff_ne_zero.mpr (by norm_num : (2 : ℝ) ≠ 0)),
    Affgebra.Model.ibracket_apply] at hbr
  simp only [lie_self, smul_zero, LinearMap.zero_apply, zero_add] at hbr
  have hxy := (LieModule.mem_maxTrivSubmodule _ _ _ _).mp hbr (TauCeti.heisenbergY ℝ)
  rw [TauCeti.lie_heisenbergY_heisenbergX, neg_eq_zero] at hxy
  exact TauCeti.heisenbergZ_ne_zero hxy

/-- Linear projection of `TauCeti.heisenberg ℝ` onto `span {X, Y}` along `Z`. -/
@[expose] noncomputable def heisenbergXYProj :
    TauCeti.heisenberg ℝ →ₗ[ℝ] TauCeti.heisenberg ℝ where
  toFun A :=
    (A : Matrix (Fin 3) (Fin 3) ℝ) 0 1 • TauCeti.heisenbergX ℝ +
      (A : Matrix (Fin 3) (Fin 3) ℝ) 1 2 • TauCeti.heisenbergY ℝ
  map_add' A B := by
    have hcoe : (↑(A + B) : Matrix (Fin 3) (Fin 3) ℝ) =
        (A : Matrix (Fin 3) (Fin 3) ℝ) + (B : Matrix (Fin 3) (Fin 3) ℝ) := rfl
    rw [hcoe]
    simp only [Matrix.add_apply, add_smul]
    abel
  map_smul' c A := by
    have hcoe : (↑(c • A) : Matrix (Fin 3) (Fin 3) ℝ) =
        c • (A : Matrix (Fin 3) (Fin 3) ℝ) := rfl
    rw [hcoe]
    simp only [Matrix.smul_apply, smul_eq_mul, smul_add, smul_smul, RingHom.id_apply]

@[simp] theorem heisenbergXYProj_apply (A : TauCeti.heisenberg ℝ) :
    heisenbergXYProj A =
      (A : Matrix (Fin 3) (Fin 3) ℝ) 0 1 • TauCeti.heisenbergX ℝ +
        (A : Matrix (Fin 3) (Fin 3) ℝ) 1 2 • TauCeti.heisenbergY ℝ := rfl

private theorem heisenbergXYProj_eq_sub_Z (A : TauCeti.heisenberg ℝ) :
    heisenbergXYProj A = A - (A : Matrix (Fin 3) (Fin 3) ℝ) 0 2 • TauCeti.heisenbergZ ℝ := by
  have h := TauCeti.eq_smul_heisenbergX_add_smul_heisenbergY_add_smul_heisenbergZ A
  rw [heisenbergXYProj_apply]
  exact eq_sub_of_add_eq h.symm

/-- `(2 • heisenbergXYProj, heisenbergXYProj)` is a generalized derivation pair on
`TauCeti.heisenberg ℝ`. -/
theorem heisenbergXYProj_isGenDerivPair :
    Affgebra.IsGenDerivPair ℝ ((2 : ℝ) • heisenbergXYProj) heisenbergXYProj := by
  rw [Affgebra.isGenDerivPair_iff]
  intro a b
  have hlab : heisenbergXYProj ⁅a, b⁆ = 0 := by
    rw [TauCeti.lie_eq_smul_heisenbergZ, map_smul, heisenbergXYProj_apply,
      TauCeti.coe_heisenbergZ]
    simp
  have h1 : ⁅heisenbergXYProj a, b⁆ = ⁅a, b⁆ := by
    rw [heisenbergXYProj_eq_sub_Z, sub_lie, smul_lie, TauCeti.heisenbergZ_lie, smul_zero,
      sub_zero]
  have h2 : ⁅a, heisenbergXYProj b⁆ = ⁅a, b⁆ := by
    rw [heisenbergXYProj_eq_sub_Z, lie_sub, lie_smul, TauCeti.lie_heisenbergZ, smul_zero,
      sub_zero]
  rw [LinearMap.smul_apply, lie_smul, two_smul, hlab, h1, h2]
  abel

/-- Sharpness witness showing that dropping `∀ x y, ⁅x, lam y⁆ = 0` allows `centerSubspace` to
fail to be an ideaf (`TauCeti.heisenberg ℝ`, `lam` = projection onto `span {X, Y}`,
`κ = 2 • lam`, `s = 0`). -/
theorem centerSubspace_not_isIdeaf_of_lam_not_central :
    ¬ IsIdeaf ℝ
        (centerSubspace ℝ (P := Affgebra.Model ℝ (TauCeti.heisenberg ℝ)
          ((2 : ℝ) • heisenbergXYProj) heisenbergXYProj heisenbergXYProj_isGenDerivPair 0)) := by
  intro hi
  have h0 : (Affgebra.Model.ofVal (0 : TauCeti.heisenberg ℝ) :
      Affgebra.Model ℝ (TauCeti.heisenberg ℝ) ((2 : ℝ) • heisenbergXYProj)
        heisenbergXYProj heisenbergXYProj_isGenDerivPair 0) ∈ centerSubspace ℝ := by
    rw [mem_model_centerSubspace_iff_of_kappa_eq]
    intro a; rw [lie_zero, zero_lie]
  have hiL := (isLeftIdeaf_iff ℝ).mp ((isIdeaf_iff_left_right ℝ).mp hi).1
  have hbr := hiL (Affgebra.Model.ofVal (TauCeti.heisenbergX ℝ)) (Affgebra.Model.ofVal 0) h0
  rw [← Affgebra.Model.ofVal_val (Affgebra.ibracket (K := ℝ) _ _),
    mem_model_centerSubspace_iff_mem_center (isUnit_iff_ne_zero.mpr (by norm_num : (2 : ℝ) ≠ 0)),
    Affgebra.Model.ibracket_apply] at hbr
  have hX : heisenbergXYProj (TauCeti.heisenbergX ℝ) = TauCeti.heisenbergX ℝ := by
    rw [heisenbergXYProj_apply, TauCeti.coe_heisenbergX]
    simp
  simp only [lie_zero, two_smul, LinearMap.add_apply, zero_sub, map_neg, hX, zero_add,
    add_zero] at hbr
  have hsimp : TauCeti.heisenbergX ℝ + TauCeti.heisenbergX ℝ + -TauCeti.heisenbergX ℝ =
      TauCeti.heisenbergX ℝ := by abel
  rw [hsimp] at hbr
  have hxy := (LieModule.mem_maxTrivSubmodule _ _ _ _).mp hbr (TauCeti.heisenbergY ℝ)
  rw [TauCeti.lie_heisenbergY_heisenbergX, neg_eq_zero] at hxy
  exact TauCeti.heisenbergZ_ne_zero hxy

end CenterCounterexamples

section Erratum1Prop4

variable {K g : Type*} [CommRing K] [LieRing g] [LieAlgebra K g]

/-- For any `b : g`, `ofVal b ∈ centerSubspace K` together with
`∀ a, {ofVal a, ofVal b} = {ofVal a, ofVal a}` is equivalent to `κ = 0 ∧ lam = -ad b`. -/
theorem model_mem_center_and_eq_diag_iff
    {κ lam : g →ₗ[K] g} {hpair : Affgebra.IsGenDerivPair K κ lam} {s b : g} :
    ((Affgebra.Model.ofVal b : Affgebra.Model K g κ lam hpair s) ∈ centerSubspace K ∧
      ∀ a : g,
        Affgebra.ibracket (K := K) (Affgebra.Model.ofVal a : Affgebra.Model K g κ lam hpair s)
          (Affgebra.Model.ofVal b) =
        Affgebra.ibracket (K := K) (Affgebra.Model.ofVal a) (Affgebra.Model.ofVal a)) ↔
      κ = 0 ∧ lam = -(LieAlgebra.ad K g b : g →ₗ[K] g) := by
  constructor
  · rintro ⟨hbZ, hdiag⟩
    have hlam_sub : ∀ a : g, ⁅a, b⁆ + lam (b - a) = 0 := fun a ↦ by
      have ha := congrArg Affgebra.Model.val (hdiag a)
      rw [Affgebra.Model.ibracket_apply, Affgebra.Model.ibracket_apply] at ha
      simp only [lie_self, sub_self, map_zero, zero_add, add_zero] at ha
      rw [← sub_eq_zero]
      calc (⁅a, b⁆ + lam (b - a)) - 0
        _ = (⁅a, b⁆ + κ a + lam (b - a) + s) - (κ a + s) := by abel
        _ = 0 := by rw [ha, sub_self]
    have hlamb : lam b = 0 := by
      simpa only [zero_lie, sub_zero, zero_add] using hlam_sub 0
    have hlam : lam = -(LieAlgebra.ad K g b : g →ₗ[K] g) := by
      ext a
      have ha := hlam_sub a
      rw [map_sub, hlamb, zero_sub] at ha
      have hneg : lam a = ⁅a, b⁆ := by
        rw [← sub_eq_zero]
        calc lam a - ⁅a, b⁆ = -(⁅a, b⁆ + -lam a) := by abel
          _ = -0 := by rw [ha]
          _ = 0 := neg_zero
      simp only [LinearMap.neg_apply, LieAlgebra.ad_apply, hneg, ← lie_skew a b]
    have hκ : κ = 0 := by
      have hκ_eq : ∀ a : g, κ b = κ a := fun a ↦ by
        have hba : Affgebra.ibracket (K := K)
            (Affgebra.Model.ofVal b : Affgebra.Model K g κ lam hpair s)
            (Affgebra.Model.ofVal a) =
            Affgebra.ibracket (K := K) (Affgebra.Model.ofVal a) (Affgebra.Model.ofVal a) :=
          ((mem_centerSubspace_iff K).mp hbZ (Affgebra.Model.ofVal a)).symm.trans (hdiag a)
        have hba' := congrArg Affgebra.Model.val hba
        rw [Affgebra.Model.ibracket_apply, Affgebra.Model.ibracket_apply] at hba'
        simp only [lie_self, sub_self, sub_zero, map_zero, zero_add, add_zero, hlam,
          LinearMap.neg_apply, LieAlgebra.ad_apply, lie_sub] at hba'
        rw [← sub_eq_zero]
        calc κ b - κ a
          _ = (⁅b, a⁆ + κ b + -⁅b, a⁆ + s) - (κ a + s) := by abel
          _ = 0 := by rw [hba', sub_self]
      ext a
      exact (hκ_eq a).symm.trans ((hκ_eq 0).trans (map_zero κ))
    exact ⟨hκ, hlam⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [mem_centerSubspace_iff]
      intro p
      apply Affgebra.Model.ext
      rw [← Affgebra.Model.ofVal_val p, Affgebra.Model.ibracket_apply,
        Affgebra.Model.ibracket_apply]
      simp only [LinearMap.zero_apply, LinearMap.neg_apply, LieAlgebra.ad_apply, lie_sub,
        lie_self, zero_sub, sub_zero, neg_neg, add_zero, ← lie_skew (Affgebra.Model.val p) b]
      abel
    · intro a
      apply Affgebra.Model.ext
      rw [Affgebra.Model.ibracket_apply, Affgebra.Model.ibracket_apply]
      simp only [LinearMap.zero_apply, LinearMap.neg_apply, LieAlgebra.ad_apply, lie_sub,
        lie_self, lie_zero, zero_sub, sub_self, neg_neg, add_zero, zero_add, ← lie_skew a b]
      abel

/-- If `b` and `b'` both lie in `centerSubspace K` and satisfy
`∀ a, {ofVal a, ofVal x} = {ofVal a, ofVal a}`, then `b - b' ∈ LieAlgebra.center K g`. -/
theorem model_sub_mem_center_of_eq_diag
    {κ lam : g →ₗ[K] g} {hpair : Affgebra.IsGenDerivPair K κ lam} {s b b' : g}
    (hb : (Affgebra.Model.ofVal b : Affgebra.Model K g κ lam hpair s) ∈ centerSubspace K ∧
      ∀ a : g,
        Affgebra.ibracket (K := K) (Affgebra.Model.ofVal a : Affgebra.Model K g κ lam hpair s)
          (Affgebra.Model.ofVal b) =
        Affgebra.ibracket (K := K) (Affgebra.Model.ofVal a) (Affgebra.Model.ofVal a))
    (hb' : (Affgebra.Model.ofVal b' : Affgebra.Model K g κ lam hpair s) ∈ centerSubspace K ∧
      ∀ a : g,
        Affgebra.ibracket (K := K) (Affgebra.Model.ofVal a : Affgebra.Model K g κ lam hpair s)
          (Affgebra.Model.ofVal b') =
        Affgebra.ibracket (K := K) (Affgebra.Model.ofVal a) (Affgebra.Model.ofVal a)) :
    b - b' ∈ LieAlgebra.center K g := by
  have h1 := (model_mem_center_and_eq_diag_iff.mp hb).2
  have h2 := (model_mem_center_and_eq_diag_iff.mp hb').2
  have had : (LieAlgebra.ad K g b : g →ₗ[K] g) = (LieAlgebra.ad K g b' : g →ₗ[K] g) :=
    neg_inj.mp (h1.symm.trans h2)
  rw [LieModule.mem_maxTrivSubmodule]
  intro a
  have ha := LinearMap.congr_fun had a
  simp only [LieAlgebra.ad_apply] at ha
  rw [← lie_skew a (b - b'), sub_lie, ha, sub_self, neg_zero]

/-- Under `IsUnit (2 : K)`, global abelianness of `Affgebra.Model K g κ lam hpair s` together
with `∀ a, {ofVal a, ofVal b} = {ofVal a, ofVal a}` is equivalent to `κ = 0`, `lam = 0`, and
`IsLieAbelian g`. -/
theorem model_abelian_and_eq_diag_iff
    (h2 : IsUnit (2 : K))
    {κ lam : g →ₗ[K] g} {hpair : Affgebra.IsGenDerivPair K κ lam} {s b : g} :
    (IsAbelian K (Affgebra.Model K g κ lam hpair s) ∧
      ∀ a : g,
        Affgebra.ibracket (K := K) (Affgebra.Model.ofVal a : Affgebra.Model K g κ lam hpair s)
          (Affgebra.Model.ofVal b) =
        Affgebra.ibracket (K := K) (Affgebra.Model.ofVal a) (Affgebra.Model.ofVal a)) ↔
      κ = 0 ∧ lam = 0 ∧ IsLieAbelian g := by
  constructor
  · rintro ⟨hab, hdiag⟩
    have hbZ : (Affgebra.Model.ofVal b : Affgebra.Model K g κ lam hpair s) ∈
        centerSubspace K :=
      (mem_centerSubspace_iff K).mpr fun p ↦ (isAbelian_iff K).mp hab p (Affgebra.Model.ofVal b)
    obtain ⟨rfl, rfl⟩ := model_mem_center_and_eq_diag_iff.mp ⟨hbZ, hdiag⟩
    have hcomm : ∀ a c : g, ⁅a, c⁆ = ⁅b, c - a⁆ := fun a c ↦ by
      have hac := congrArg Affgebra.Model.val
        ((isAbelian_iff K).mp hab (Affgebra.Model.ofVal a) (Affgebra.Model.ofVal c))
      rw [Affgebra.Model.ibracket_apply, Affgebra.Model.ibracket_apply] at hac
      simp only [LinearMap.zero_apply, LinearMap.neg_apply, LieAlgebra.ad_apply, add_zero,
        lie_sub] at hac
      rw [← lie_skew c a] at hac
      have h2eq : (2 : K) • (⁅a, c⁆ - (⁅b, c⁆ - ⁅b, a⁆)) = 0 := by
        rw [two_smul]
        calc (⁅a, c⁆ - (⁅b, c⁆ - ⁅b, a⁆)) + (⁅a, c⁆ - (⁅b, c⁆ - ⁅b, a⁆))
          _ = (⁅a, c⁆ + -(⁅b, c⁆ - ⁅b, a⁆) + s) - (-⁅a, c⁆ + -(⁅b, a⁆ - ⁅b, c⁆) + s) := by abel
          _ = 0 := by rw [hac, sub_self]
      rw [lie_sub]
      exact sub_eq_zero.mp (two_smul_cancel h2 h2eq)
    have hbc : ∀ c : g, ⁅b, c⁆ = 0 := fun c ↦ by
      simpa only [zero_lie, sub_zero] using (hcomm 0 c).symm
    have had0 : -(LieAlgebra.ad K g b : g →ₗ[K] g) = 0 := by
      ext c
      simp only [LinearMap.neg_apply, LieAlgebra.ad_apply, hbc c, neg_zero, LinearMap.zero_apply]
    exact ⟨rfl, had0, ⟨fun a c ↦ by rw [hcomm a c, lie_sub, hbc c, hbc a, sub_self]⟩⟩
  · rintro ⟨rfl, rfl, htriv⟩
    have htriv' : ∀ x y : g, ⁅x, y⁆ = 0 := htriv.trivial
    rw [isAbelian_iff]
    refine ⟨fun p q ↦ ?_, fun a ↦ ?_⟩
    · apply Affgebra.Model.ext
      rw [← Affgebra.Model.ofVal_val p, ← Affgebra.Model.ofVal_val q,
        Affgebra.Model.ibracket_apply, Affgebra.Model.ibracket_apply]
      simp only [htriv', LinearMap.zero_apply, add_zero, zero_add]
    · apply Affgebra.Model.ext
      rw [Affgebra.Model.ibracket_apply, Affgebra.Model.ibracket_apply]
      simp only [htriv', LinearMap.zero_apply, add_zero, zero_add]

/-- Counterexample on `TauCeti.heisenberg ℝ` with `b = heisenbergX ℝ`, `κ = 0`, `lam = +ad b`,
and `s = 0`: `(0, ad b)` is a valid generalized derivation pair, yet `{Y, X} = -2Z ≠ 0 = {Y, Y}`
at `a = heisenbergY ℝ`. -/
theorem erratum_prop4_sign_counterexample :
    let b := TauCeti.heisenbergX ℝ
    let lam : TauCeti.heisenberg ℝ →ₗ[ℝ] TauCeti.heisenberg ℝ :=
      (LieAlgebra.ad ℝ (TauCeti.heisenberg ℝ) b : _ →ₗ[ℝ] _)
    let hpair : Affgebra.IsGenDerivPair ℝ 0 lam := by
      have h := (isGenDerivPair_zero ℝ (TauCeti.heisenberg ℝ)).add_ad b
      simpa only [zero_add] using h
    ∃ a : TauCeti.heisenberg ℝ,
      Affgebra.ibracket (K := ℝ)
          (Affgebra.Model.ofVal a : Affgebra.Model ℝ (TauCeti.heisenberg ℝ) 0 lam hpair 0)
          (Affgebra.Model.ofVal b) ≠
        Affgebra.ibracket (K := ℝ) (Affgebra.Model.ofVal a) (Affgebra.Model.ofVal a) := by
  intro b lam hpair
  refine ⟨TauCeti.heisenbergY ℝ, fun heq ↦ ?_⟩
  have hval := congrArg Affgebra.Model.val heq
  rw [Affgebra.Model.ibracket_apply, Affgebra.Model.ibracket_apply] at hval
  simp only [lam, b, LinearMap.zero_apply, LieAlgebra.ad_apply, lie_sub, lie_self, lie_zero,
    zero_sub, sub_self, add_zero, TauCeti.lie_heisenbergY_heisenbergX,
    TauCeti.lie_heisenbergX_heisenbergY] at hval
  have h2z : (2 : ℝ) • TauCeti.heisenbergZ ℝ = 0 := by
    rw [two_smul]
    calc TauCeti.heisenbergZ ℝ + TauCeti.heisenbergZ ℝ
      _ = -(-TauCeti.heisenbergZ ℝ + -TauCeti.heisenbergZ ℝ) := by abel
      _ = -0 := by rw [hval]
      _ = 0 := neg_zero
  have h2zero : (2 : ℝ) = 0 := TauCeti.smul_heisenbergZ_eq_zero_iff.mp h2z
  norm_num at h2zero

/-- Counterexample on `TauCeti.heisenberg ℝ` with `b = heisenbergX ℝ`, `κ = 0`, `lam = -ad b`,
and `s = 0`: `ofVal b ∈ centerSubspace ℝ` and `∀ a, {ofVal a, ofVal b} = {ofVal a, ofVal a}`
hold, yet `Affgebra.Model ℝ (TauCeti.heisenberg ℝ) 0 lam hpair 0` is not abelian. -/
theorem erratum_prop4_abelian_converse_counterexample :
    let b := TauCeti.heisenbergX ℝ
    let lam : TauCeti.heisenberg ℝ →ₗ[ℝ] TauCeti.heisenberg ℝ :=
      -(LieAlgebra.ad ℝ (TauCeti.heisenberg ℝ) b : _ →ₗ[ℝ] _)
    let hpair : Affgebra.IsGenDerivPair ℝ 0 lam := by
      have h := (isGenDerivPair_zero ℝ (TauCeti.heisenberg ℝ)).sub_ad b
      simpa only [zero_sub] using h
    (Affgebra.Model.ofVal b : Affgebra.Model ℝ (TauCeti.heisenberg ℝ) 0 lam hpair 0) ∈
        centerSubspace ℝ (P := Affgebra.Model ℝ (TauCeti.heisenberg ℝ) 0 lam hpair 0) ∧
      (∀ a : TauCeti.heisenberg ℝ,
        Affgebra.ibracket (K := ℝ)
            (Affgebra.Model.ofVal a : Affgebra.Model ℝ (TauCeti.heisenberg ℝ) 0 lam hpair 0)
            (Affgebra.Model.ofVal b) =
          Affgebra.ibracket (K := ℝ) (Affgebra.Model.ofVal a) (Affgebra.Model.ofVal a)) ∧
      ¬ IsAbelian ℝ (Affgebra.Model ℝ (TauCeti.heisenberg ℝ) 0 lam hpair 0) := by
  intro b lam hpair
  have hgood := (model_mem_center_and_eq_diag_iff
    (κ := (0 : TauCeti.heisenberg ℝ →ₗ[ℝ] TauCeti.heisenberg ℝ)) (lam := lam)
    (hpair := hpair) (s := 0) (b := b)).mpr ⟨rfl, rfl⟩
  refine ⟨hgood.1, hgood.2, fun hab ↦ ?_⟩
  rw [isAbelian_iff] at hab
  have h0y := congrArg Affgebra.Model.val
    (hab (Affgebra.Model.ofVal 0) (Affgebra.Model.ofVal (TauCeti.heisenbergY ℝ)))
  rw [Affgebra.Model.ibracket_apply, Affgebra.Model.ibracket_apply] at h0y
  simp only [lam, b, zero_lie, lie_zero, LinearMap.zero_apply, LinearMap.neg_apply,
    LieAlgebra.ad_apply, sub_zero, zero_sub, lie_neg, neg_neg, zero_add, add_zero,
    TauCeti.lie_heisenbergX_heisenbergY] at h0y
  have h2z : (2 : ℝ) • TauCeti.heisenbergZ ℝ = 0 := by
    rw [two_smul]
    calc TauCeti.heisenbergZ ℝ + TauCeti.heisenbergZ ℝ
      _ = TauCeti.heisenbergZ ℝ - -TauCeti.heisenbergZ ℝ := by abel
      _ = 0 := sub_eq_zero.mpr h0y.symm
  have h2zero : (2 : ℝ) = 0 := TauCeti.smul_heisenbergZ_eq_zero_iff.mp h2z
  norm_num at h2zero

end Erratum1Prop4

/-! ### Section 3: Product of Ideafs and Erratum 2 (Paper Section 5) -/

section ProductOfIdeafs

variable (K : Type*) {V P : Type*} [CommRing K] [AddCommGroup V] [Module K V] [AffineSpace V P]
  [Affgebra K P]

/-- Product ideaf `{A, B}` of two affine subspaces `A, B` of a Lie affgebra `P`, defined as the
smallest affine subspace containing all brackets `{x, z}` with `x ∈ A` and `z ∈ B`. -/
noncomputable def ideafProduct (A B : AffineSubspace K P) : AffineSubspace K P :=
  affineSpan K {y : P | ∃ x ∈ A, ∃ z ∈ B, y = Affgebra.ibracket (K := K) x z}

/-- Unfolding characterization of `ideafProduct`. -/
theorem ideafProduct_def (A B : AffineSubspace K P) :
    ideafProduct K A B =
      affineSpan K {y : P | ∃ x ∈ A, ∃ z ∈ B, y = Affgebra.ibracket (K := K) x z} := by rfl

variable {K}

/-- Every bracket `{x, z}` with `x ∈ A` and `z ∈ B` belongs to `ideafProduct K A B`. -/
theorem ibracket_mem_ideafProduct {A B : AffineSubspace K P} {x z : P} (hx : x ∈ A) (hz : z ∈ B) :
    Affgebra.ibracket (K := K) x z ∈ ideafProduct K A B :=
  subset_affineSpan K _ ⟨x, hx, z, hz, rfl⟩

/-- `ideafProduct K A B ≤ C` iff every bracket `{x, z}` with `x ∈ A` and `z ∈ B` lies in `C`. -/
theorem ideafProduct_le_iff {A B C : AffineSubspace K P} :
    ideafProduct K A B ≤ C ↔
      ∀ x ∈ A, ∀ z ∈ B, Affgebra.ibracket (K := K) x z ∈ C := by
  rw [ideafProduct_def, affineSpan_le]
  exact ⟨fun h x hx z hz ↦ h ⟨x, hx, z, hz, rfl⟩, fun h _ ⟨x, hx, z, hz, hy⟩ ↦ hy ▸ h x hx z hz⟩

/-- For any right ideaf `A` and left ideaf `B`, the product `{A, B}` is contained in `A ⊓ B`. -/
theorem ideafProduct_le_inf {A B : AffineSubspace K P} (hA : IsRightIdeaf K A)
    (hB : IsLeftIdeaf K B) :
    ideafProduct K A B ≤ A ⊓ B := by
  rw [isRightIdeaf_iff] at hA
  rw [isLeftIdeaf_iff] at hB
  exact ideafProduct_le_iff.mpr fun x hx z hz ↦ ⟨hA z x hx, hB x z hz⟩

/-- The intersection of two left ideafs is a left ideaf. -/
theorem isLeftIdeaf_inf {A B : AffineSubspace K P} (hA : IsLeftIdeaf K A) (hB : IsLeftIdeaf K B) :
    IsLeftIdeaf K (A ⊓ B) := by
  rw [isLeftIdeaf_iff] at hA hB ⊢
  exact fun a b hb ↦ ⟨hA a b hb.1, hB a b hb.2⟩

/-- The intersection of two right ideafs is a right ideaf. -/
theorem isRightIdeaf_inf {A B : AffineSubspace K P} (hA : IsRightIdeaf K A)
    (hB : IsRightIdeaf K B) :
    IsRightIdeaf K (A ⊓ B) := by
  rw [isRightIdeaf_iff] at hA hB ⊢
  exact fun a b hb ↦ ⟨hA a b hb.1, hB a b hb.2⟩

/-- The intersection of two ideafs is an ideaf. -/
theorem isIdeaf_inf {A B : AffineSubspace K P} (hA : IsIdeaf K A) (hB : IsIdeaf K B) :
    IsIdeaf K (A ⊓ B) := by
  rw [isIdeaf_iff_left_right] at hA hB ⊢
  exact ⟨isLeftIdeaf_inf hA.1 hB.1, isRightIdeaf_inf hA.2 hB.2⟩

end ProductOfIdeafs

section ModelProductOfIdeafs

variable {K g : Type*} [CommRing K] [LieRing g] [LieAlgebra K g]
  {κ lam : g →ₗ[K] g} {hpair : Affgebra.IsGenDerivPair K κ lam} {s : g}

/-- Coset expansion of `{a + u, b + v}` in `Affgebra.Model K g κ lam hpair s`. -/
theorem model_ibracket_coset_expand (a b u v : g) :
    Affgebra.Model.val
        (Affgebra.ibracket (K := K)
          (Affgebra.Model.ofVal (a + u) : Affgebra.Model K g κ lam hpair s)
          (Affgebra.Model.ofVal (b + v))) =
      ⁅a, b⁆ + (lam + (LieAlgebra.ad K g a : g →ₗ[K] g)) v +
        (κ - lam - (LieAlgebra.ad K g b : g →ₗ[K] g)) u + ⁅u, v⁆ +
        (κ - lam) a + lam b + s := by
  rw [Affgebra.Model.ibracket_apply]
  have hsub : b + v - (a + u) = b + v + -a + -u := by abel
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LieAlgebra.ad_apply, add_lie, lie_add,
    hsub, map_add, map_neg, ← lie_skew b u]
  abel

private theorem model_isIdeaf_at_s_conditions {a : g} {U : LieIdeal K g}
    (hA : IsIdeaf K
      (AffineSubspace.mk' (Affgebra.Model.ofVal a : Affgebra.Model K g κ lam hpair s)
        U.toSubmodule)) :
    lam s ∈ U ∧
      (∀ x : g, (κ - lam - (LieAlgebra.ad K g s : g →ₗ[K] g)) x ∈ U) ∧
      (∀ x ∈ U, lam x ∈ U) ∧
      (κ - lam) s ∈ U ∧
      (∀ x : g, (lam + (LieAlgebra.ad K g s : g →ₗ[K] g)) x ∈ U) ∧
      (∀ x ∈ U, (κ - lam) x ∈ U) := by
  rw [model_isIdeaf_eq_mk'_s hA] at hA
  have : Nonempty (AffineSubspace.mk'
      (Affgebra.Model.ofVal s : Affgebra.Model K g κ lam hpair s) U.toSubmodule) :=
    ⟨⟨Affgebra.Model.ofVal s, AffineSubspace.self_mem_mk' _ _⟩⟩
  obtain ⟨a', h', hB', hl1, hl2, hl3, hr1, hr2, hr3⟩ := (model_isIdeaf_iff _).mp hA
  obtain ⟨hdir, hs_sub'⟩ := lieIdeal_eq_of_mk' hB'
  have hmem_iff : ∀ v : g, v ∈ U ↔ v ∈ h' := fun v ↦ by
    change v ∈ U.toSubmodule ↔ v ∈ h'.toSubmodule; rw [hdir]
  have hs_sub : s - a' ∈ U := (hmem_iff _).mpr hs_sub'
  have hlam_inv : ∀ x ∈ U, lam x ∈ U := fun x hx ↦ (hmem_iff _).mpr (hl3 x ((hmem_iff x).mp hx))
  have hklam_inv : ∀ x ∈ U, (κ - lam) x ∈ U := fun x hx ↦
    (hmem_iff _).mpr (hr3 x ((hmem_iff x).mp hx))
  refine ⟨?_, ?_, hlam_inv, ?_, ?_, hklam_inv⟩
  · have hEq : lam s = (lam a' + s - a') + lam (s - a') - (s - a') := by rw [map_sub]; abel
    rw [hEq]; exact U.sub_mem (U.add_mem ((hmem_iff _).mpr hl1) (hlam_inv _ hs_sub)) hs_sub
  · intro x
    have hEq : (κ - lam - (LieAlgebra.ad K g s : g →ₗ[K] g)) x =
        (κ - lam - (LieAlgebra.ad K g a' : g →ₗ[K] g)) x - ⁅s - a', x⁆ := by
      simp only [LinearMap.sub_apply, LieAlgebra.ad_apply, sub_lie]; abel
    have hlie : ⁅s - a', x⁆ ∈ U := by
      rw [← lie_skew (s - a') x]; exact U.neg_mem (U.lie_mem hs_sub)
    rw [hEq]; exact U.sub_mem ((hmem_iff _).mpr (hl2 x)) hlie
  · have hEq : (κ - lam) s = ((κ - lam) a' + s - a') + (κ - lam) (s - a') - (s - a') := by
      rw [map_sub]; abel
    rw [hEq]; exact U.sub_mem (U.add_mem ((hmem_iff _).mpr hr1) (hklam_inv _ hs_sub)) hs_sub
  · intro x
    have hEq : (lam + (LieAlgebra.ad K g s : g →ₗ[K] g)) x =
        (lam + (LieAlgebra.ad K g a' : g →ₗ[K] g)) x + ⁅s - a', x⁆ := by
      simp only [LinearMap.add_apply, LieAlgebra.ad_apply, sub_lie]; abel
    have hlie : ⁅s - a', x⁆ ∈ U := by
      rw [← lie_skew (s - a') x]; exact U.neg_mem (U.lie_mem hs_sub)
    rw [hEq]; exact U.add_mem ((hmem_iff _).mpr (hr2 x)) hlie

/-- If `A = a + U` and `B = b + V` are nonempty two-sided ideafs of
`Affgebra.Model K g κ lam hpair s`, then `s + (U ⊔ V)` is a two-sided ideaf containing
`ideafProduct K A B`. -/
theorem model_sup_isIdeaf {a b : g} {U V : LieIdeal K g}
    (hA : IsIdeaf K
      (AffineSubspace.mk' (Affgebra.Model.ofVal a : Affgebra.Model K g κ lam hpair s)
        U.toSubmodule))
    (hB : IsIdeaf K
      (AffineSubspace.mk' (Affgebra.Model.ofVal b : Affgebra.Model K g κ lam hpair s)
        V.toSubmodule)) :
    IsIdeaf K
        (AffineSubspace.mk' (Affgebra.Model.ofVal s : Affgebra.Model K g κ lam hpair s)
          (U.toSubmodule ⊔ V.toSubmodule)) ∧
      ideafProduct K
          (AffineSubspace.mk' (Affgebra.Model.ofVal a : Affgebra.Model K g κ lam hpair s)
            U.toSubmodule)
          (AffineSubspace.mk' (Affgebra.Model.ofVal b) V.toSubmodule) ≤
        AffineSubspace.mk' (Affgebra.Model.ofVal s) (U.toSubmodule ⊔ V.toSubmodule) := by
  obtain ⟨hA_l1, hA_l2, hA_l3, hA_r1, hA_r2, hA_r3⟩ := model_isIdeaf_at_s_conditions hA
  obtain ⟨_, _, hB_l3, _, _, hB_r3⟩ := model_isIdeaf_at_s_conditions hB
  let W : LieIdeal K g := U ⊔ V
  have hU_le : ∀ x ∈ U, x ∈ W := fun x hx ↦
    Submodule.mem_sup_left (show x ∈ U.toSubmodule from hx)
  have hV_le : ∀ x ∈ V, x ∈ W := fun x hx ↦
    Submodule.mem_sup_right (show x ∈ V.toSubmodule from hx)
  have : Nonempty (AffineSubspace.mk'
      (Affgebra.Model.ofVal s : Affgebra.Model K g κ lam hpair s)
      (U.toSubmodule ⊔ V.toSubmodule)) :=
    ⟨⟨Affgebra.Model.ofVal s, AffineSubspace.self_mem_mk' _ _⟩⟩
  refine ⟨?_, ?_⟩
  · rw [model_isIdeaf_iff]
    refine ⟨s, W, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [add_sub_cancel_right] using hU_le _ hA_l1
    · exact fun x ↦ hU_le _ (hA_l2 x)
    · intro x hx
      rcases Submodule.mem_sup.mp hx with ⟨u, hu, v, hv, rfl⟩
      rw [map_add]; exact W.add_mem (hU_le _ (hA_l3 u hu)) (hV_le _ (hB_l3 v hv))
    · simpa only [add_sub_cancel_right] using hU_le _ hA_r1
    · exact fun x ↦ hU_le _ (hA_r2 x)
    · intro x hx
      rcases Submodule.mem_sup.mp hx with ⟨u, hu, v, hv, rfl⟩
      rw [map_add]; exact W.add_mem (hU_le _ (hA_r3 u hu)) (hV_le _ (hB_r3 v hv))
  · have hA_eq := model_isIdeaf_eq_mk'_s hA
    have hleA : ideafProduct K
        (AffineSubspace.mk' (Affgebra.Model.ofVal a : Affgebra.Model K g κ lam hpair s)
          U.toSubmodule)
        (AffineSubspace.mk' (Affgebra.Model.ofVal b) V.toSubmodule) ≤
        AffineSubspace.mk' (Affgebra.Model.ofVal a) U.toSubmodule :=
      (ideafProduct_le_inf ((isIdeaf_iff_left_right K).mp hA).2
        ((isIdeaf_iff_left_right K).mp hB).1).trans inf_le_left
    refine hleA.trans fun p hp ↦ ?_
    rw [hA_eq, AffineSubspace.mem_mk'] at hp
    rw [AffineSubspace.mem_mk']; exact Submodule.mem_sup_left hp

/-- Whenever `ideafProduct K A B` equals `s + (U ⊔ V)` for two nonempty two-sided ideafs
`A = a + U` and `B = b + V` of `Affgebra.Model K g κ lam hpair s`, it is a two-sided ideaf. -/
theorem model_ideafProduct_isIdeaf_of_eq {a b : g} {U V : LieIdeal K g}
    (hA : IsIdeaf K
      (AffineSubspace.mk' (Affgebra.Model.ofVal a : Affgebra.Model K g κ lam hpair s)
        U.toSubmodule))
    (hB : IsIdeaf K
      (AffineSubspace.mk' (Affgebra.Model.ofVal b : Affgebra.Model K g κ lam hpair s)
        V.toSubmodule))
    (heq : ideafProduct K
        (AffineSubspace.mk' (Affgebra.Model.ofVal a : Affgebra.Model K g κ lam hpair s)
          U.toSubmodule)
        (AffineSubspace.mk' (Affgebra.Model.ofVal b) V.toSubmodule) =
      AffineSubspace.mk' (Affgebra.Model.ofVal s) (U.toSubmodule ⊔ V.toSubmodule)) :
    IsIdeaf K
      (ideafProduct K
        (AffineSubspace.mk' (Affgebra.Model.ofVal a : Affgebra.Model K g κ lam hpair s)
          U.toSubmodule)
        (AffineSubspace.mk' (Affgebra.Model.ofVal b) V.toSubmodule)) := by
  rw [heq]; exact (model_sup_isIdeaf hA hB).1

/-- In the zero-parameter model `Affgebra.Model K g 0 0 hpair 0`, for any nonempty two-sided
ideafs `A = a + U` and `B = b + V`, `ideafProduct K A B` equals `0 + ⁅U, V⁆` and is a two-sided
ideaf. -/
theorem model_ideafProduct_isIdeaf_of_zero_params
    {hpair0 : Affgebra.IsGenDerivPair K (0 : g →ₗ[K] g) 0} {a b : g} {U V : LieIdeal K g}
    (hA : IsIdeaf K
      (AffineSubspace.mk' (Affgebra.Model.ofVal a : Affgebra.Model K g 0 0 hpair0 0)
        U.toSubmodule))
    (hB : IsIdeaf K
      (AffineSubspace.mk' (Affgebra.Model.ofVal b : Affgebra.Model K g 0 0 hpair0 0)
        V.toSubmodule)) :
    let A : AffineSubspace K (Affgebra.Model K g 0 0 hpair0 0) :=
      AffineSubspace.mk' (Affgebra.Model.ofVal a) U.toSubmodule
    let B : AffineSubspace K (Affgebra.Model K g 0 0 hpair0 0) :=
      AffineSubspace.mk' (Affgebra.Model.ofVal b) V.toSubmodule
    ideafProduct K A B =
        AffineSubspace.mk' (Affgebra.Model.ofVal (0 : g)) (⁅U, V⁆ : LieIdeal K g).toSubmodule ∧
      IsIdeaf K (ideafProduct K A B) := by
  intro A B
  have hA0 : A = AffineSubspace.mk' (Affgebra.Model.ofVal (0 : g)) U.toSubmodule :=
    model_isIdeaf_eq_mk'_s hA
  have hB0 : B = AffineSubspace.mk' (Affgebra.Model.ofVal (0 : g)) V.toSubmodule :=
    model_isIdeaf_eq_mk'_s hB
  have hprod_eq : ideafProduct K A B =
      AffineSubspace.mk' (Affgebra.Model.ofVal (0 : g)) (⁅U, V⁆ : LieIdeal K g).toSubmodule := by
    apply le_antisymm
    · refine ideafProduct_le_iff.mpr fun p hp q hq ↦ ?_
      rw [hA0, AffineSubspace.mem_mk', Affgebra.Model.vsub_eq, Affgebra.Model.val_ofVal,
        sub_zero] at hp
      rw [hB0, AffineSubspace.mem_mk', Affgebra.Model.vsub_eq, Affgebra.Model.val_ofVal,
        sub_zero] at hq
      rw [AffineSubspace.mem_mk', Affgebra.Model.vsub_eq, Affgebra.Model.val_ofVal, sub_zero,
        ← Affgebra.Model.ofVal_val p, ← Affgebra.Model.ofVal_val q,
        Affgebra.Model.ibracket_apply]
      simp only [LinearMap.zero_apply, add_zero]
      exact LieSubmodule.lie_mem_lie hp hq
    · have h0A : (Affgebra.Model.ofVal (0 : g) : Affgebra.Model K g 0 0 hpair0 0) ∈ A := by
        rw [hA0]; exact AffineSubspace.self_mem_mk' _ _
      have h0B : (Affgebra.Model.ofVal (0 : g) : Affgebra.Model K g 0 0 hpair0 0) ∈ B := by
        rw [hB0]; exact AffineSubspace.self_mem_mk' _ _
      have h0P : (Affgebra.Model.ofVal (0 : g) : Affgebra.Model K g 0 0 hpair0 0) ∈
          ideafProduct K A B := by
        have hbr := ibracket_mem_ideafProduct h0A h0B
        rwa [model_ibracket_zero_zero] at hbr
      have hdir_le : (⁅U, V⁆ : LieIdeal K g).toSubmodule ≤ (ideafProduct K A B).direction := by
        rw [LieSubmodule.lieIdeal_oper_eq_linear_span, Submodule.span_le]
        rintro _ ⟨u, v, rfl⟩
        have huA : (Affgebra.Model.ofVal (u : g) : Affgebra.Model K g 0 0 hpair0 0) ∈ A := by
          rw [hA0, AffineSubspace.mem_mk', Affgebra.Model.vsub_eq, Affgebra.Model.val_ofVal,
            Affgebra.Model.val_ofVal, sub_zero]; exact u.2
        have hvB : (Affgebra.Model.ofVal (v : g) : Affgebra.Model K g 0 0 hpair0 0) ∈ B := by
          rw [hB0, AffineSubspace.mem_mk', Affgebra.Model.vsub_eq, Affgebra.Model.val_ofVal,
            Affgebra.Model.val_ofVal, sub_zero]; exact v.2
        have hsub := (ideafProduct K A B).vsub_mem_direction
          (ibracket_mem_ideafProduct huA hvB) h0P
        rw [Affgebra.Model.vsub_eq, Affgebra.Model.ibracket_apply, Affgebra.Model.val_ofVal,
          LinearMap.zero_apply, LinearMap.zero_apply, add_zero, add_zero, add_zero, sub_zero]
          at hsub
        exact hsub
      intro p hp
      rw [AffineSubspace.mem_mk', Affgebra.Model.vsub_eq, Affgebra.Model.val_ofVal,
        sub_zero] at hp
      rw [← AffineSubspace.mk'_eq h0P, AffineSubspace.mem_mk', Affgebra.Model.vsub_eq,
        Affgebra.Model.val_ofVal, sub_zero]
      exact hdir_le hp
  refine ⟨hprod_eq, ?_⟩
  rw [hprod_eq]
  exact model_zero_params_isIdeaf ⁅U, V⁆

end ModelProductOfIdeafs

section Erratum2Counterexamples

attribute [local instance] LieRing.ofAssociativeRing

/-- Linear nilpotent shift `(x₀, x₁) ↦ (0, x₀)` on `Fin 2 → ℝ`. -/
@[expose] def shift2Lam : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) where
  toFun x := ![0, x 0]
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' c x := by ext i; fin_cases i <;> simp

@[simp] theorem shift2Lam_apply (x : Fin 2 → ℝ) : shift2Lam x = ![0, x 0] := rfl

private theorem fin2_lie_zero (x y : Fin 2 → ℝ) : ⁅x, y⁆ = 0 := by
  ext i; change x i * y i - y i * x i = 0; ring

/-- `(0, shift2Lam)` is a generalized derivation pair on the abelian Lie algebra `Fin 2 → ℝ`. -/
theorem shift2Lam_isGenDerivPair :
    Affgebra.IsGenDerivPair ℝ (0 : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) shift2Lam := by
  rw [Affgebra.isGenDerivPair_iff]; intro a b
  simp only [fin2_lie_zero, map_zero, add_zero, sub_zero]

/-- Counterexample on the abelian Lie algebra `Fin 2 → ℝ` with `κ = 0`,
`lam(x₀, x₁) = (0, x₀)`, and `s = 0`: `A = {(0, t) | t ∈ ℝ}` is a two-sided ideaf, yet
`ideafProduct ℝ A A = {0}` is neither a left ideaf nor a right ideaf nor equal to `A`. -/
theorem erratum_product_ideaf_not_ideaf_counterexample :
    let U : Submodule ℝ (Fin 2 → ℝ) := LinearMap.ker (LinearMap.proj (R := ℝ) (0 : Fin 2))
    let A : AffineSubspace ℝ
        (Affgebra.Model ℝ (Fin 2 → ℝ) 0 shift2Lam shift2Lam_isGenDerivPair 0) :=
      AffineSubspace.mk' (Affgebra.Model.ofVal 0) U
    IsIdeaf ℝ A ∧
      ¬ IsLeftIdeaf ℝ (ideafProduct ℝ A A) ∧
      ¬ IsRightIdeaf ℝ (ideafProduct ℝ A A) ∧
      ¬ IsIdeaf ℝ (ideafProduct ℝ A A) ∧
      ideafProduct ℝ A A ≠ AffineSubspace.mk' (Affgebra.Model.ofVal 0) (U ⊔ U) := by
  intro U A
  have hmemA : ∀ p : Affgebra.Model ℝ (Fin 2 → ℝ) 0 shift2Lam shift2Lam_isGenDerivPair 0,
      p ∈ A ↔ Affgebra.Model.val p 0 = 0 := fun p ↦ by
    rw [AffineSubspace.mem_mk', Affgebra.Model.vsub_eq, Affgebra.Model.val_ofVal, sub_zero]; rfl
  have hA : IsIdeaf ℝ A := by
    rw [isIdeaf_iff_left_right, isLeftIdeaf_iff, isRightIdeaf_iff]
    refine ⟨fun x u _ ↦ ?_, fun x u _ ↦ ?_⟩ <;>
      · rw [hmemA, ← Affgebra.Model.ofVal_val x, ← Affgebra.Model.ofVal_val u,
          Affgebra.Model.ibracket_apply]
        simp only [fin2_lie_zero, LinearMap.zero_apply, shift2Lam_apply, zero_add, add_zero,
          Matrix.cons_val_zero]
  have hprod_le_bot : ideafProduct ℝ A A ≤
      AffineSubspace.mk' (Affgebra.Model.ofVal (0 : Fin 2 → ℝ)) ⊥ := by
    refine ideafProduct_le_iff.mpr fun u hu v hv ↦ ?_
    rw [hmemA] at hu hv
    rw [AffineSubspace.mem_mk', Affgebra.Model.vsub_eq, Affgebra.Model.val_ofVal, sub_zero,
      Submodule.mem_bot, ← Affgebra.Model.ofVal_val u, ← Affgebra.Model.ofVal_val v,
      Affgebra.Model.ibracket_apply]
    simp only [fin2_lie_zero, LinearMap.zero_apply, shift2Lam_apply, Pi.sub_apply, hu, hv,
      sub_self, zero_add, add_zero]
    ext i; fin_cases i <;> simp
  have h0_mem : (Affgebra.Model.ofVal (0 : Fin 2 → ℝ) :
      Affgebra.Model ℝ (Fin 2 → ℝ) 0 shift2Lam shift2Lam_isGenDerivPair 0) ∈
      ideafProduct ℝ A A := by
    have h0A : (Affgebra.Model.ofVal (0 : Fin 2 → ℝ) :
        Affgebra.Model ℝ (Fin 2 → ℝ) 0 shift2Lam shift2Lam_isGenDerivPair 0) ∈ A :=
      AffineSubspace.self_mem_mk' _ _
    have hbr := ibracket_mem_ideafProduct h0A h0A
    rwa [model_ibracket_zero_zero] at hbr
  have hnotL : ¬ IsLeftIdeaf ℝ (ideafProduct ℝ A A) := by
    intro hL; rw [isLeftIdeaf_iff] at hL
    have hmem := hprod_le_bot (hL (Affgebra.Model.ofVal ![1, 0]) (Affgebra.Model.ofVal 0) h0_mem)
    rw [AffineSubspace.mem_mk', Affgebra.Model.vsub_eq, Affgebra.Model.ibracket_apply,
      Affgebra.Model.val_ofVal, sub_zero, Submodule.mem_bot] at hmem
    simp only [fin2_lie_zero, LinearMap.zero_apply, shift2Lam_apply, zero_add, add_zero,
      zero_sub, Pi.neg_apply, Matrix.cons_val_zero] at hmem
    have h1 := congrFun hmem 1
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.zero_apply, neg_eq_zero] at h1
    norm_num at h1
  have hnotR : ¬ IsRightIdeaf ℝ (ideafProduct ℝ A A) := by
    intro hR; rw [isRightIdeaf_iff] at hR
    have hmem := hprod_le_bot (hR (Affgebra.Model.ofVal ![1, 0]) (Affgebra.Model.ofVal 0) h0_mem)
    rw [AffineSubspace.mem_mk', Affgebra.Model.vsub_eq, Affgebra.Model.ibracket_apply,
      Affgebra.Model.val_ofVal, sub_zero, Submodule.mem_bot] at hmem
    simp only [fin2_lie_zero, LinearMap.zero_apply, shift2Lam_apply, zero_add, add_zero,
      sub_zero, Matrix.cons_val_zero] at hmem
    have h1 := congrFun hmem 1
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.zero_apply] at h1
    norm_num at h1
  have hne_sum : ideafProduct ℝ A A ≠ AffineSubspace.mk' (Affgebra.Model.ofVal 0) (U ⊔ U) := by
    intro heq
    have he1 : (Affgebra.Model.ofVal ![0, 1] :
        Affgebra.Model ℝ (Fin 2 → ℝ) 0 shift2Lam shift2Lam_isGenDerivPair 0) ∈
        AffineSubspace.mk' (Affgebra.Model.ofVal 0) (U ⊔ U) := by
      rw [sup_idem, AffineSubspace.mem_mk', Affgebra.Model.vsub_eq, Affgebra.Model.val_ofVal,
        Affgebra.Model.val_ofVal, sub_zero]
      change (![0, 1] : Fin 2 → ℝ) 0 = 0; simp
    rw [← heq] at he1
    have hbot := hprod_le_bot he1
    rw [AffineSubspace.mem_mk', Affgebra.Model.vsub_eq, Affgebra.Model.val_ofVal,
      Affgebra.Model.val_ofVal, sub_zero, Submodule.mem_bot] at hbot
    have h1 := congrFun hbot 1
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.zero_apply] at h1
    norm_num at h1
  exact ⟨hA, hnotL, hnotR, fun h ↦ hnotL ((isIdeaf_iff_left_right ℝ).mp h).1, hne_sum⟩

/-- Counterexample in 1-dimensional abelian `g = ℝ` with `κ = lam = 0`, `s = 0`, and `A = B = ⊤`:
`ideafProduct ℝ ⊤ ⊤ = {0} ≠ ⊤`. -/
theorem erratum_product_ideaf_not_sum_counterexample :
    let hpair := isGenDerivPair_zero ℝ ℝ
    let T : AffineSubspace ℝ (Affgebra.Model ℝ ℝ 0 0 hpair 0) := ⊤
    IsIdeaf ℝ T ∧
      ideafProduct ℝ T T = AffineSubspace.mk' (Affgebra.Model.ofVal (0 : ℝ)) ⊥ ∧
      ideafProduct ℝ T T ≠ AffineSubspace.mk' (Affgebra.Model.ofVal (0 : ℝ)) (⊤ ⊔ ⊤) := by
  intro hpair T
  have hT : IsIdeaf ℝ T := isIdeaf_top ℝ
  have hprod : ideafProduct ℝ T T = AffineSubspace.mk' (Affgebra.Model.ofVal (0 : ℝ)) ⊥ := by
    apply le_antisymm
    · refine ideafProduct_le_iff.mpr fun x _ y _ ↦ ?_
      rw [AffineSubspace.mem_mk', Affgebra.Model.vsub_eq, Affgebra.Model.val_ofVal, sub_zero,
        Submodule.mem_bot, ← Affgebra.Model.ofVal_val x, ← Affgebra.Model.ofVal_val y,
        Affgebra.Model.ibracket_apply]
      have h0 : ⁅Affgebra.Model.val x, Affgebra.Model.val y⁆ = 0 := by
        change Affgebra.Model.val x * Affgebra.Model.val y -
          Affgebra.Model.val y * Affgebra.Model.val x = 0; ring
      simp only [h0, LinearMap.zero_apply, add_zero]
    · intro p hp
      rw [AffineSubspace.mem_mk', Affgebra.Model.vsub_eq, Affgebra.Model.val_ofVal, sub_zero,
        Submodule.mem_bot] at hp
      rw [Affgebra.Model.ext (hp.trans (Affgebra.Model.val_ofVal 0).symm)]
      have hbr := ibracket_mem_ideafProduct
        (show (Affgebra.Model.ofVal (0 : ℝ) : Affgebra.Model ℝ ℝ 0 0 hpair 0) ∈ T from trivial)
        (show (Affgebra.Model.ofVal (0 : ℝ) : Affgebra.Model ℝ ℝ 0 0 hpair 0) ∈ T from trivial)
      rwa [model_ibracket_zero_zero] at hbr
  refine ⟨hT, hprod, fun heq ↦ ?_⟩
  rw [hprod] at heq
  have h1 : (Affgebra.Model.ofVal (1 : ℝ) : Affgebra.Model ℝ ℝ 0 0 hpair 0) ∈
      AffineSubspace.mk' (Affgebra.Model.ofVal (0 : ℝ)) (⊤ ⊔ ⊤ : Submodule ℝ ℝ) := by
    rw [AffineSubspace.mem_mk', sup_idem]; trivial
  rw [← heq, AffineSubspace.mem_mk', Affgebra.Model.vsub_eq, Affgebra.Model.val_ofVal,
    Affgebra.Model.val_ofVal, sub_zero, Submodule.mem_bot] at h1
  norm_num at h1

end Erratum2Counterexamples

end Papers.arxiv_2608_15190

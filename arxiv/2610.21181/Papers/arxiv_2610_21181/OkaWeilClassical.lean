module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duong Thi Thuy Van, Kieu Phuong Chi,
   "Oka-Weil approximation theorem for polynomials with exponents in compact convex sets in
   $\mathbb R^n$", arXiv:2610.21181, https://arxiv.org/abs/2610.21181. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.CStarAlgebra.GelfandDuality
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Convex.Cone.Basic
public import Mathlib.Topology.ContinuousMap.Algebra
public import Papers.arxiv_2610_21181.Defs
public import TauCeti.Analysis.Complex.PolynomialHull.Basic

import PaperLib.Analysis.SeveralComplexVariablesDbar.CompactSupport
import PaperLib.Analysis.SeveralComplexVariablesDbar.GlobalDolbeault
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.ContinuousMap.Compact
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.PowerSeries.Polydisc
import TauCeti.Analysis.Complex.Wirtinger.Holomorphic
import TauCeti.Data.Finset.Basic

/-!
# Commutative Banach Algebra Characters and Classical Oka--Weil Theorems

This module establishes the elementary Gelfand character properties `(G1)`--`(G3)` and the
classical polynomial and rational Oka--Weil approximation theorems on $\mathbb{C}^N$ invoked in
Section 3 of Duong Thi Thuy Van and Kieu Phuong Chi, *Oka-Weil approximation theorem for
polynomials with exponents in compact convex sets in $\mathbb{R}^n$* (`arXiv:2610.21181`):

* `(G1)`--`(G3)` for commutative complex Banach algebras: every character $\varphi$ satisfies
  $\|\varphi(a)\| \le \|a\|$, every non-unit lies in the kernel of some character, and any finite
  family $f_1, \dots, f_r$ with no common character zero generates the unit ideal;
* the classical polynomial Oka--Weil theorem (`oka_weil_polynomial`): every holomorphic function on
  an open neighbourhood of a compact polynomially convex set $L \subset \mathbb{C}^N$ is a
  uniform limit on $L$ of polynomials in $\mathbb{C}[z_1, \dots, z_N]$;
* the classical rational Oka--Weil theorem (`oka_weil_rational`): every holomorphic function on an
  open neighbourhood of a compact rationally convex set $L \subset \mathbb{C}^N$ is a uniform
  limit on $L$ of rational quotients $P / Q$ with $P, Q \in \mathbb{C}[z_1, \dots, z_N]$ and $Q$
  nonvanishing on $L$.

## Main declarations

* `Papers.arxiv_2610_21181.characterSpace_norm_apply_le`: norm bound $\|\varphi(a)\| \le \|a\|$
  for characters of commutative complex Banach algebras (`(G1)`).
* `Papers.arxiv_2610_21181.exists_characterSpace_apply_eq_zero_of_not_isUnit`: non-units vanish
  at some character (`(G2)`).
* `Papers.arxiv_2610_21181.exists_sum_mul_eq_one_of_forall_characterSpace_ne_zero` and
  `Papers.arxiv_2610_21181.isUnit_of_forall_characterSpace_ne_zero`: generation of the unit
  ideal and invertibility from absence of common character zeros (`(G3)`).
* `Papers.arxiv_2610_21181.oka_weil_polynomial`: classical polynomial Oka--Weil approximation on
  compact polynomially convex sets in $\mathbb{C}^N$.
* `Papers.arxiv_2610_21181.oka_weil_rational`: classical rational Oka--Weil approximation on
  compact rationally convex sets in $\mathbb{C}^N$.

## Source correspondence

* Section 3 (`\label{sec:chart}`, properties `(G1)`--`(G3)` and the classical polynomial and
  rational Oka--Weil theorems used in the proof of `\label{thm:chart}`):
  `characterSpace_norm_apply_le`, `exists_characterSpace_apply_eq_zero_of_not_isUnit`,
  `exists_sum_mul_eq_one_of_forall_characterSpace_ne_zero`,
  `isUnit_of_forall_characterSpace_ne_zero`, `oka_weil_polynomial`, `oka_weil_rational`.

## Formalization Notes

None.
-/

@[expose] public section

open Complex Filter Finset Metric MvPolynomial Set Topology
open scoped ContDiff ENNReal

namespace Papers.arxiv_2610_21181

/-! ### Elementary Commutative Complex Banach Algebra Character Facts (`(G1)`--`(G3)`) -/

section GelfandCharacters

variable {A : Type*} [NormedCommRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

/-- Property `(G1)`: every character `φ : WeakDual.characterSpace ℂ A` of a commutative complex
Banach algebra satisfies `‖φ a‖ ≤ ‖a‖`. -/
theorem characterSpace_norm_apply_le (φ : WeakDual.characterSpace ℂ A) (a : A) :
    ‖φ a‖ ≤ ‖a‖ := by
  by_contra! hlt
  have hφa : φ a ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hlt
    exact (norm_nonneg a).not_gt hlt
  set b : A := (φ a)⁻¹ • a
  have hb : ‖b‖ < 1 := by
    calc ‖b‖ ≤ ‖(φ a)⁻¹‖ * ‖a‖ := norm_smul_le _ _
      _ = ‖φ a‖⁻¹ * ‖a‖ := by rw [norm_inv]
      _ < ‖φ a‖⁻¹ * ‖φ a‖ := mul_lt_mul_of_pos_left hlt (inv_pos.mpr (norm_pos_iff.mpr hφa))
      _ = 1 := inv_mul_cancel₀ (norm_ne_zero_iff.mpr hφa)
  have hu : IsUnit (1 - b) := isUnit_one_sub_of_norm_lt_one hb
  have hφu : WeakDual.CharacterSpace.toAlgHom φ (1 - b) ≠ 0 :=
    ((WeakDual.CharacterSpace.toAlgHom φ).isUnit_map hu).ne_zero
  apply hφu
  simp only [map_sub, map_one, map_smul, smul_eq_mul, b]
  change 1 - (φ a)⁻¹ * φ a = 0
  rw [inv_mul_cancel₀ hφa, sub_self]

/-- Property `(G2)`: every non-unit in a commutative complex Banach algebra vanishes at some
character. -/
theorem exists_characterSpace_apply_eq_zero_of_not_isUnit {a : A} (ha : ¬IsUnit a) :
    ∃ φ : WeakDual.characterSpace ℂ A, φ a = 0 :=
  WeakDual.CharacterSpace.exists_apply_eq_zero ha

/-- Property `(G3)`: if no character of a commutative complex Banach algebra vanishes
simultaneously on `f 0, ..., f (r - 1)`, then `∑ k, f k * h k = 1` for some `h : Fin r → A`. -/
theorem exists_sum_mul_eq_one_of_forall_characterSpace_ne_zero {r : ℕ} {f : Fin r → A}
    (hf : ∀ φ : WeakDual.characterSpace ℂ A, ∃ k : Fin r, φ (f k) ≠ 0) :
    ∃ h : Fin r → A, ∑ k, f k * h k = 1 := by
  have htop : Ideal.span (Set.range f) = ⊤ := by
    by_contra hne
    obtain ⟨M, hM, hIM⟩ := Ideal.exists_le_maximal (Ideal.span (Set.range f)) hne
    have : M.IsMaximal := hM
    obtain ⟨k, hk⟩ := hf M.toCharacterSpace
    exact hk (M.toCharacterSpace_apply_eq_zero_of_mem (hIM (Ideal.subset_span ⟨k, rfl⟩)))
  have hmem : (1 : A) ∈ Ideal.span (Set.range f) := by
    rw [htop]
    exact Submodule.mem_top
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp hmem
  refine ⟨c, ?_⟩
  rw [← hc]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_comm]

/-- Consequence of `(G3)`: an element of a commutative complex Banach algebra on which no
character vanishes is a unit. -/
theorem isUnit_of_forall_characterSpace_ne_zero {a : A}
    (ha : ∀ φ : WeakDual.characterSpace ℂ A, φ a ≠ 0) :
    IsUnit a := by
  by_contra hnu
  obtain ⟨φ, hφ⟩ := exists_characterSpace_apply_eq_zero_of_not_isUnit hnu
  exact ha φ hφ

end GelfandCharacters

/-! ### Koszul Complex, Partitions of Unity, and Classical Polynomial Oka--Weil -/

section OkaWeilPolynomial

private noncomputable def koszulBoundary {M m : ℕ} (h : Fin m → (Fin M → ℂ) → ℂ)
    (u : Finset (Fin M) → (Fin M → ℂ) → Finset (Fin m) → ℂ)
    (I : Finset (Fin M)) (w : Fin M → ℂ) (S : Finset (Fin m)) : ℂ :=
  ∑ j ∈ Sᶜ, (-1 : ℂ) ^ #{a ∈ S | a < j} * h j w * u I w (insert j S)

private noncomputable def koszulHomotopy {M m : ℕ} (h : Fin m → (Fin M → ℂ) → ℂ) (j₀ : Fin m)
    (v : Finset (Fin M) → (Fin M → ℂ) → Finset (Fin m) → ℂ)
    (I : Finset (Fin M)) (w : Fin M → ℂ) (S : Finset (Fin m)) : ℂ :=
  if j₀ ∈ S then (-1 : ℂ) ^ #{a ∈ S | a < j₀} * (h j₀ w)⁻¹ * v I w (S.erase j₀) else 0

private lemma koszulBoundary_eq_zero_of_forall_eq_zero {M m : ℕ} {h : Fin m → (Fin M → ℂ) → ℂ}
    (u : Finset (Fin M) → (Fin M → ℂ) → Finset (Fin m) → ℂ)
    (I : Finset (Fin M)) {w : Fin M → ℂ} (hw : ∀ j : Fin m, h j w = 0)
    (S : Finset (Fin m)) :
    koszulBoundary h u I w S = 0 := by
  simp only [koszulBoundary]
  exact Finset.sum_eq_zero fun j _ ↦ by simp [hw j]

private lemma koszulBoundary_koszulBoundary {M m : ℕ} (h : Fin m → (Fin M → ℂ) → ℂ)
    (u : Finset (Fin M) → (Fin M → ℂ) → Finset (Fin m) → ℂ)
    (I : Finset (Fin M)) (w : Fin M → ℂ) (S : Finset (Fin m)) :
    koszulBoundary h (koszulBoundary h u) I w S = 0 := by
  simp only [koszulBoundary, Finset.mul_sum]
  rw [Finset.sum_sigma']
  let T := (Sᶜ).sigma fun j ↦ (insert j S)ᶜ
  have hinv : ∀ p ∈ T, (⟨p.2, p.1⟩ : Σ _ : Fin m, Fin m) ∈ T := by
    rintro ⟨j, k⟩ hp
    simp only [T, Finset.mem_sigma, Finset.mem_compl, Finset.mem_insert, not_or] at hp ⊢
    exact ⟨hp.2.2, Ne.symm hp.2.1, hp.1⟩
  have hanti : ∀ p ∈ T,
      (-1 : ℂ) ^ #{a ∈ S | a < p.1} * h p.1 w *
          ((-1 : ℂ) ^ #{a ∈ insert p.1 S | a < p.2} * h p.2 w * u I w (insert p.2 (insert p.1 S))) +
        (-1 : ℂ) ^ #{a ∈ S | a < p.2} * h p.2 w *
          ((-1 : ℂ) ^ #{a ∈ insert p.2 S | a < p.1} * h p.1 w *
            u I w (insert p.1 (insert p.2 S))) = 0 := by
    rintro ⟨j, k⟩ hp
    simp only [T, Finset.mem_sigma, Finset.mem_compl, Finset.mem_insert, not_or] at hp
    have hsign :=
      Finset.neg_one_pow_card_filter_lt_mul_insert_insert (R := ℂ) hp.1 hp.2.2
        (fun h ↦ hp.2.1 h.symm)
    rw [Finset.insert_comm k j S]
    calc (-1 : ℂ) ^ #{a ∈ S | a < j} * h j w *
            ((-1 : ℂ) ^ #{a ∈ insert j S | a < k} * h k w * u I w (insert j (insert k S))) +
          (-1 : ℂ) ^ #{a ∈ S | a < k} * h k w *
            ((-1 : ℂ) ^ #{a ∈ insert k S | a < j} * h j w * u I w (insert j (insert k S)))
        = ((-1 : ℂ) ^ #{a ∈ S | a < j} * (-1 : ℂ) ^ #{a ∈ insert j S | a < k} +
            (-1 : ℂ) ^ #{a ∈ S | a < k} * (-1 : ℂ) ^ #{a ∈ insert k S | a < j}) *
            (h j w * h k w * u I w (insert j (insert k S))) := by ring
      _ = 0 := by rw [hsign, neg_add_cancel, zero_mul]
  have h2 : (2 : ℂ) * ∑ p ∈ T,
      (-1 : ℂ) ^ #{a ∈ S | a < p.1} * h p.1 w *
        ((-1 : ℂ) ^ #{a ∈ insert p.1 S | a < p.2} * h p.2 w *
          u I w (insert p.2 (insert p.1 S))) = 0 := by
    rw [two_mul]
    nth_rewrite 2 [← Finset.sum_bijective (fun p : Σ _ : Fin m, Fin m ↦ ⟨p.2, p.1⟩)
      ⟨fun a b h ↦ by cases a; cases b; cases h; rfl,
       fun p ↦ ⟨⟨p.2, p.1⟩, by cases p; rfl⟩⟩
      (fun p ↦ ⟨fun hp ↦ hinv p hp, fun hp ↦ hinv _ hp⟩)
      (fun _ _ ↦ rfl)]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero hanti
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

private lemma koszulBoundary_homotopy_add_homotopy_koszulBoundary {M m : ℕ}
    {h : Fin m → (Fin M → ℂ) → ℂ} {j₀ : Fin m} {w : Fin M → ℂ} (hw : h j₀ w ≠ 0)
    (v : Finset (Fin M) → (Fin M → ℂ) → Finset (Fin m) → ℂ)
    (I : Finset (Fin M)) (S : Finset (Fin m)) :
    koszulBoundary h (koszulHomotopy h j₀ v) I w S +
      koszulHomotopy h j₀ (koszulBoundary h v) I w S = v I w S := by
  by_cases hj₀ : j₀ ∈ S
  · simp only [koszulHomotopy, hj₀, ite_true, koszulBoundary, Finset.mul_sum]
    have hcomp : (S.erase j₀)ᶜ = insert j₀ Sᶜ := by
      ext j
      simp [eq_comm]
    rw [hcomp, Finset.sum_insert (by simp [hj₀])]
    have hfilt : #{a ∈ S.erase j₀ | a < j₀} = #{a ∈ S | a < j₀} := by
      congr 1
      ext a
      simp only [Finset.mem_filter, Finset.mem_erase, and_assoc]
      exact ⟨fun h ↦ ⟨h.2.1, h.2.2⟩, fun h ↦ ⟨ne_of_lt h.2, h.1, h.2⟩⟩
    have hdiag :
        (-1 : ℂ) ^ #{a ∈ S | a < j₀} * (h j₀ w)⁻¹ *
          ((-1 : ℂ) ^ #{a ∈ S.erase j₀ | a < j₀} * h j₀ w * v I w (insert j₀ (S.erase j₀))) =
        v I w S := by
      rw [hfilt, Finset.insert_erase hj₀]
      have hsq : (-1 : ℂ) ^ #{a ∈ S | a < j₀} * (-1 : ℂ) ^ #{a ∈ S | a < j₀} = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      calc (-1 : ℂ) ^ #{a ∈ S | a < j₀} * (h j₀ w)⁻¹ *
              ((-1 : ℂ) ^ #{a ∈ S | a < j₀} * h j₀ w * v I w S)
          = ((-1 : ℂ) ^ #{a ∈ S | a < j₀} * (-1 : ℂ) ^ #{a ∈ S | a < j₀}) *
              ((h j₀ w)⁻¹ * h j₀ w) * v I w S := by ring
        _ = v I w S := by rw [hsq, inv_mul_cancel₀ hw, one_mul, one_mul]
    have hcancel :
        (∑ j ∈ Sᶜ, (-1 : ℂ) ^ #{a ∈ S | a < j} * h j w *
            (if j₀ ∈ insert j S then
              (-1 : ℂ) ^ #{a ∈ insert j S | a < j₀} * (h j₀ w)⁻¹ * v I w ((insert j S).erase j₀)
            else 0)) +
          ∑ j ∈ Sᶜ, (-1 : ℂ) ^ #{a ∈ S | a < j₀} * (h j₀ w)⁻¹ *
            ((-1 : ℂ) ^ #{a ∈ S.erase j₀ | a < j} * h j w * v I w (insert j (S.erase j₀))) = 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjS : j ∉ S := Finset.mem_compl.mp hj
      have hjne : j ≠ j₀ := fun h ↦ hjS (h ▸ hj₀)
      have hj₀ins : j₀ ∈ insert j S := Finset.mem_insert_of_mem hj₀
      simp only [hj₀ins, ite_true, Finset.erase_insert_of_ne hjne]
      have hsign := Finset.neg_one_pow_card_filter_lt_mul_insert (R := ℂ) hjS hj₀
      have ht1 :
          (-1 : ℂ) ^ #{a ∈ S | a < j} * h j w *
            ((-1 : ℂ) ^ #{a ∈ insert j S | a < j₀} * (h j₀ w)⁻¹ * v I w (insert j (S.erase j₀))) =
          ((-1 : ℂ) ^ #{a ∈ S | a < j} * (-1 : ℂ) ^ #{a ∈ insert j S | a < j₀}) *
            (h j w * (h j₀ w)⁻¹ * v I w (insert j (S.erase j₀))) := by ring
      have ht2 :
          (-1 : ℂ) ^ #{a ∈ S | a < j₀} * (h j₀ w)⁻¹ *
            ((-1 : ℂ) ^ #{a ∈ S.erase j₀ | a < j} * h j w * v I w (insert j (S.erase j₀))) =
          ((-1 : ℂ) ^ #{a ∈ S | a < j₀} * (-1 : ℂ) ^ #{a ∈ S.erase j₀ | a < j}) *
            (h j w * (h j₀ w)⁻¹ * v I w (insert j (S.erase j₀))) := by ring
      rw [ht1, ht2, ← add_mul, hsign, neg_add_cancel, zero_mul]
    rw [← add_assoc, add_right_comm _ _ (∑ j ∈ Sᶜ, _), hcancel, zero_add, hdiag]
  · simp only [koszulHomotopy, hj₀, ite_false, add_zero, koszulBoundary]
    have hj₀c : j₀ ∈ Sᶜ := Finset.mem_compl.mpr hj₀
    rw [Finset.sum_eq_single j₀]
    · simp only [Finset.mem_insert_self, ite_true, Finset.erase_insert hj₀]
      have hfilt : #{a ∈ insert j₀ S | a < j₀} = #{a ∈ S | a < j₀} := by
        congr 1
        ext a
        simp only [Finset.mem_filter, Finset.mem_insert]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.resolve_left (ne_of_lt h2), h2⟩,
          fun ⟨h1, h2⟩ ↦ ⟨Or.inr h1, h2⟩⟩
      rw [hfilt]
      have hsq : (-1 : ℂ) ^ #{a ∈ S | a < j₀} * (-1 : ℂ) ^ #{a ∈ S | a < j₀} = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]
        norm_num
      calc
        (-1 : ℂ) ^ #{a ∈ S | a < j₀} * h j₀ w *
            ((-1 : ℂ) ^ #{a ∈ S | a < j₀} * (h j₀ w)⁻¹ * v I w S)
          = ((-1 : ℂ) ^ #{a ∈ S | a < j₀} * (-1 : ℂ) ^ #{a ∈ S | a < j₀}) *
              (h j₀ w * (h j₀ w)⁻¹) * v I w S := by ring
        _ = 1 * 1 * v I w S := by rw [hsq, mul_inv_cancel₀ hw]
        _ = v I w S := by ring
    · intro j _ hjne
      have hj₀ins : j₀ ∉ insert j S := by
        simp [hj₀, hjne.symm]
      simp [hj₀ins]
    · intro hnot
      exact absurd hj₀c hnot

private lemma delBarCoeff_koszulBoundary {M m : ℕ} {h : Fin m → (Fin M → ℂ) → ℂ}
    (hh : ∀ j, Differentiable ℂ (h j))
    {u : Finset (Fin M) → (Fin M → ℂ) → Finset (Fin m) → ℂ}
    {I : Finset (Fin M)} {w : Fin M → ℂ} {S : Finset (Fin m)}
    (hu : ∀ j ∈ Sᶜ, ∀ i ∈ I, DifferentiableAt ℝ (fun y ↦ u (I.erase i) y (insert j S)) w) :
    TauCeti.delBarCoeff (fun K y ↦ koszulBoundary h u K y S) I w =
      koszulBoundary h (fun K y S' ↦ TauCeti.delBarCoeff (fun L z ↦ u L z S') K y) I w S := by
  simp only [TauCeti.delBarCoeff_def, koszulBoundary]
  have hsum (i : Fin M) (hi : i ∈ I) :
      TauCeti.conjWirtingerDeriv
          (fun y ↦ ∑ j ∈ Sᶜ, (-1 : ℂ) ^ #{a ∈ S | a < j} * h j y * u (I.erase i) y (insert j S))
          w (Pi.single i 1) =
        ∑ j ∈ Sᶜ, (-1 : ℂ) ^ #{a ∈ S | a < j} * h j w *
          TauCeti.conjWirtingerDeriv (fun y ↦ u (I.erase i) y (insert j S)) w (Pi.single i 1) := by
    have hd (j : Fin m) (hj : j ∈ Sᶜ) :
        DifferentiableAt ℝ
          (fun y ↦ (-1 : ℂ) ^ #{a ∈ S | a < j} * h j y * u (I.erase i) y (insert j S)) w :=
      ((((hh j) w).const_mul _).restrictScalars ℝ).mul (hu j hj i hi)
    rw [TauCeti.conjWirtingerDeriv_fun_sum hd, sum_apply]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hsm :
        (fun y ↦ (-1 : ℂ) ^ #{a ∈ S | a < j} * h j y * u (I.erase i) y (insert j S)) =
          (fun y ↦ ((-1 : ℂ) ^ #{a ∈ S | a < j} * h j y) • u (I.erase i) y (insert j S)) := by
      ext y
      simp [smul_eq_mul]
    have hc_holo : DifferentiableAt ℂ (fun y ↦ (-1 : ℂ) ^ #{a ∈ S | a < j} * h j y) w :=
      ((hh j) w).const_mul _
    rw [hsm, TauCeti.conjWirtingerDeriv_smul_apply (hc_holo.restrictScalars ℝ) (hu j hj i hi),
      hc_holo.conjWirtingerDeriv_eq_zero, zero_apply, zero_smul, add_zero, smul_eq_mul]
  calc _ = ∑ i ∈ I, (-1 : ℂ) ^ #{a ∈ I | a < i} • ∑ j ∈ Sᶜ, (-1 : ℂ) ^ #{a ∈ S | a < j} * h j w *
            TauCeti.conjWirtingerDeriv (fun y ↦ u (I.erase i) y (insert j S)) w
              (Pi.single i 1) := Finset.sum_congr rfl fun i hi ↦ by rw [hsum i hi]
    _ = ∑ j ∈ Sᶜ, (-1 : ℂ) ^ #{a ∈ S | a < j} * h j w * ∑ i ∈ I, (-1 : ℂ) ^ #{a ∈ I | a < i} •
          TauCeti.conjWirtingerDeriv (fun y ↦ u (I.erase i) y (insert j S)) w
            (Pi.single i 1) := by
      simp only [smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

private lemma exists_smooth_partition_of_compact {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι]
    {K : Set E} (hK : IsCompact K) {U : ι → Set E} (hU : ∀ i, IsOpen (U i))
    (hKU : K ⊆ ⋃ i, U i) :
    ∃ (N : Set E) (ρ : ι → E → ℝ),
      IsOpen N ∧ K ⊆ N ∧
      (∀ i, ContDiffOn ℝ ∞ (ρ i) N) ∧
      (∀ i, tsupport (ρ i) ∩ N ⊆ U i) ∧
      (∀ x ∈ N, ∑ i, ρ i x = 1) := by
  classical
  have hex (x : K) : ∃ (i : ι) (r : ℝ), 0 < r ∧ closedBall x.1 r ⊆ U i := by
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hKU x.2)
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (hU i) x.1 hi
    exact ⟨i, r / 2, half_pos hr, (closedBall_subset_ball (half_lt_self hr)).trans hball⟩
  choose ix rx hrx hballx using hex
  obtain ⟨T, hT⟩ := hK.elim_finite_subcover (fun x : K ↦ ball x.1 (rx x))
    (fun _ ↦ isOpen_ball)
    (fun y hy ↦ mem_iUnion.mpr ⟨⟨y, hy⟩, mem_ball_self (hrx ⟨y, hy⟩)⟩)
  let C : ι → Set E := fun i ↦ ⋃ x ∈ T.filter (fun x ↦ ix x = i), closedBall x.1 (rx x)
  have hC_cpt (i : ι) : IsCompact (C i) :=
    (T.filter (fun x ↦ ix x = i)).isCompact_biUnion fun x _ ↦ isCompact_closedBall x.1 (rx x)
  have hCU (i : ι) : C i ⊆ U i := by
    refine iUnion₂_subset fun x hx ↦ ?_
    exact (Finset.mem_filter.mp hx).2 ▸ hballx x
  choose θ hθ_sm hθ_rng hθ_one _ hθ_ts using fun i ↦
    (hC_cpt i).exists_contDiff_cutoff_eventuallyEq_one (hU i) (hCU i)
  let S : E → ℝ := fun x ↦ ∑ i, θ i x
  have hS_sm : ContDiff ℝ ∞ S := ContDiff.sum fun i _ ↦ hθ_sm i
  refine ⟨{x | 0 < S x}, fun i x ↦ θ i x / S x, isOpen_lt continuous_const hS_sm.continuous,
    fun y hy ↦ ?_, fun i ↦ (hθ_sm i).contDiffOn.div hS_sm.contDiffOn fun _ hx ↦ hx.ne',
    fun i ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨x, hxT, hyx⟩ := mem_iUnion₂.mp (hT hy)
    have hyC : y ∈ C (ix x) :=
      mem_iUnion₂.mpr ⟨x, Finset.mem_filter.mpr ⟨hxT, rfl⟩, ball_subset_closedBall hyx⟩
    have hθ1 : θ (ix x) y = 1 := (hθ_one (ix x) y hyC).self_of_nhds
    have hle : θ (ix x) y ≤ S y :=
      Finset.single_le_sum (fun i _ ↦ (hθ_rng i (mem_range_self y)).1) (Finset.mem_univ (ix x))
    change 0 < S y
    linarith
  · have hsupp : Function.support (fun x ↦ θ i x / S x) ⊆ Function.support (θ i) := by
      intro x hx
      simp only [Function.mem_support, div_ne_zero_iff] at hx ⊢
      exact hx.1
    exact inter_subset_left.trans ((closure_mono hsupp).trans (hθ_ts i))
  · simp only [← Finset.sum_div]
    exact div_self hx.ne'

private lemma exists_koszulBoundary_eq_of_ball_pi {M m : ℕ} {r r' : Fin M → ℝ}
    (hrr' : ∀ a, r' a < r a)
    {h : Fin m → (Fin M → ℂ) → ℂ} (hh : ∀ j, Differentiable ℂ (h j))
    {W_Z : Set (Fin M → ℂ)} (hWZ_open : IsOpen W_Z)
    (hWZ_cover : {w ∈ univ.pi fun a ↦ closedBall (0 : ℂ) (r' a) | ∀ j, h j w = 0} ⊆ W_Z)
    {v : Finset (Fin M) → (Fin M → ℂ) → Finset (Fin m) → ℂ}
    (hv_sm : ∀ I S, ContDiffOn ℝ ∞ (fun w ↦ v I w S) (univ.pi fun a ↦ ball (0 : ℂ) (r a)))
    (hv_closed : ∀ I w S, w ∈ univ.pi (fun a ↦ ball (0 : ℂ) (r a)) →
      koszulBoundary h v I w S = 0)
    (hv_zero : ∀ I w S, w ∈ W_Z → v I w S = 0) :
    ∃ u : Finset (Fin M) → (Fin M → ℂ) → Finset (Fin m) → ℂ,
      (∀ I S, ContDiffOn ℝ ∞ (fun w ↦ u I w S) (univ.pi fun a ↦ ball (0 : ℂ) (r' a))) ∧
      (∀ I w S, w ∈ univ.pi (fun a ↦ ball (0 : ℂ) (r' a)) →
        koszulBoundary h u I w S = v I w S) ∧
      (∀ I w S, w ∈ W_Z ∩ univ.pi (fun a ↦ ball (0 : ℂ) (r' a)) → u I w S = 0) := by
  let B : Set (Fin M → ℂ) := univ.pi fun a ↦ ball (0 : ℂ) (r a)
  let B' : Set (Fin M → ℂ) := univ.pi fun a ↦ ball (0 : ℂ) (r' a)
  let K' : Set (Fin M → ℂ) := univ.pi fun a ↦ closedBall (0 : ℂ) (r' a)
  have hB_open : IsOpen B := isOpen_set_pi finite_univ fun _ _ ↦ isOpen_ball
  have hK'_cpt : IsCompact K' := isCompact_univ_pi fun _ ↦ isCompact_closedBall 0 _
  have hK'B : K' ⊆ B := pi_mono fun a _ ↦ closedBall_subset_ball (hrr' a)
  have hB'K' : B' ⊆ K' := pi_mono fun a _ ↦ ball_subset_closedBall
  let U : Option (Fin m) → Set (Fin M → ℂ) := fun α ↦ match α with
    | none => W_Z
    | some j₀ => {w ∈ B | h j₀ w ≠ 0}
  have hU_open (α : Option (Fin m)) : IsOpen (U α) := by
    cases α with
    | none => exact hWZ_open
    | some j₀ => exact hB_open.inter (isOpen_ne.preimage (hh j₀).continuous)
  have hKU : K' ⊆ ⋃ α, U α := by
    intro w hw
    by_cases hall : ∀ j : Fin m, h j w = 0
    · exact mem_iUnion.mpr ⟨none, hWZ_cover ⟨hw, hall⟩⟩
    · push Not at hall
      obtain ⟨j₀, hj₀⟩ := hall
      exact mem_iUnion.mpr ⟨some j₀, ⟨hK'B hw, hj₀⟩⟩
  obtain ⟨N, ρ, hN_open, hK'N, hρ_sm, hρ_ts, hρ_sum⟩ :=
    exists_smooth_partition_of_compact hK'_cpt hU_open hKU
  let u : Finset (Fin M) → (Fin M → ℂ) → Finset (Fin m) → ℂ := fun I w S ↦
    ∑ j₀ : Fin m, ρ (some j₀) w • koszulHomotopy h j₀ v I w S
  have hu_sm (I : Finset (Fin M)) (S : Finset (Fin m)) : ContDiffOn ℝ ∞ (fun w ↦ u I w S) N := by
    refine ContDiffOn.sum fun j₀ _ ↦ contDiffOn_of_locally_contDiffOn fun w hwN ↦ ?_
    by_cases hwU : w ∈ U (some j₀)
    · refine ⟨U (some j₀), hU_open (some j₀), hwU, ?_⟩
      have hhom : ContDiffOn ℝ ∞ (fun y ↦ koszulHomotopy h j₀ v I y S) (N ∩ U (some j₀)) := by
        simp only [koszulHomotopy]
        split_ifs with hj₀S
        · have hj₀_sm : ContDiff ℝ ∞ (h j₀) :=
            ((hh j₀).contDiff_of_finiteDimensional).restrict_scalars ℝ
          have hinv : ContDiffOn ℝ ∞ (fun y ↦ (h j₀ y)⁻¹) (N ∩ U (some j₀)) :=
            ContDiffOn.inv hj₀_sm.contDiffOn fun y hy ↦ hy.2.2
          exact ((contDiffOn_const.mul hinv).mul
            ((hv_sm I (S.erase j₀)).mono fun _ hy ↦ hy.2.1))
        · exact contDiffOn_const
      have hρ_loc : ContDiffOn ℝ ∞ (ρ (some j₀)) (N ∩ U (some j₀)) :=
        (hρ_sm (some j₀)).mono inter_subset_left
      exact hρ_loc.smul hhom
    · have hnot_ts : w ∉ tsupport (ρ (some j₀)) := fun h ↦ hwU (hρ_ts (some j₀) ⟨h, hwN⟩)
      obtain ⟨V, hV0, hV_open, hwV⟩ := _root_.eventually_nhds_iff.mp
        (notMem_tsupport_iff_eventuallyEq.mp hnot_ts)
      refine ⟨V, hV_open, hwV, ?_⟩
      exact (contDiffOn_const (c := (0 : ℂ))).congr fun y hy ↦ by simp [hV0 y hy.2]
  refine ⟨u, fun I S ↦ (hu_sm I S).mono (hB'K'.trans hK'N), fun I w S hwB' ↦ ?_,
    fun I w S ⟨hwZ, _⟩ ↦ ?_⟩
  · have hwK' : w ∈ K' := hB'K' hwB'
    have hwB : w ∈ B := hK'B hwK'
    have hwN : w ∈ N := hK'N hwK'
    have hlin :
        koszulBoundary h u I w S =
          ∑ j₀ : Fin m, ρ (some j₀) w • koszulBoundary h (koszulHomotopy h j₀ v) I w S := by
      simp only [koszulBoundary, u, Finset.mul_sum, Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j₀ _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Complex.real_smul]; ring
    rw [hlin]
    have hterm (j₀ : Fin m) :
        ρ (some j₀) w • koszulBoundary h (koszulHomotopy h j₀ v) I w S =
          ρ (some j₀) w • v I w S := by
      by_cases hwU : w ∈ U (some j₀)
      · have hid := koszulBoundary_homotopy_add_homotopy_koszulBoundary hwU.2 v I S
        have h0 : koszulHomotopy h j₀ (koszulBoundary h v) I w S = 0 := by
          simp [koszulHomotopy, hv_closed I w (S.erase j₀) hwB]
        rw [h0, add_zero] at hid
        rw [hid]
      · have hnot_ts : w ∉ tsupport (ρ (some j₀)) := fun h ↦ hwU (hρ_ts (some j₀) ⟨h, hwN⟩)
        have h0 : ρ (some j₀) w = 0 := notMem_tsupport_iff_eventuallyEq.mp hnot_ts |>.self_of_nhds
        simp [h0]
    simp only [hterm, ← Finset.sum_smul]
    by_cases hwZ : w ∈ W_Z
    · simp [hv_zero I w S hwZ]
    · have hnot_ts : w ∉ tsupport (ρ none) := fun h ↦ hwZ (hρ_ts none ⟨h, hwN⟩)
      have h0 : ρ none w = 0 := notMem_tsupport_iff_eventuallyEq.mp hnot_ts |>.self_of_nhds
      have hsum1 := hρ_sum w hwN
      rw [Fintype.sum_option, h0, zero_add] at hsum1
      rw [hsum1, one_smul]
  · refine Finset.sum_eq_zero fun j₀ _ ↦ ?_
    simp only [koszulHomotopy]
    split_ifs <;> simp [hv_zero I w (S.erase j₀) hwZ]

private lemma exists_holomorphic_extension_of_polynomialPolyhedron {N m : ℕ} {R : ℝ}
    (hR : 0 < R) (q : Fin m → MvPolynomial (Fin N) ℂ) {L Ω : Set (Fin N → ℂ)}
    (hL : IsCompact L) (hLs : L ⊆ ball 0 R ∩ ⋂ j : Fin m, {z | ‖eval z (q j)‖ < 1})
    (hΩ : IsOpen Ω)
    (hPΩ : closedBall 0 R ∩ ⋂ j : Fin m, {z | ‖eval z (q j)‖ ≤ 1} ⊆ Ω)
    {f : (Fin N → ℂ) → ℂ} (hf : DifferentiableOn ℂ f Ω) :
    ∃ (F : (Fin (N + m) → ℂ) → ℂ) (R' ρ' : ℝ),
      0 < R' ∧ 0 < ρ' ∧
      L ⊆ ball 0 R' ∩ ⋂ j : Fin m, {z | ‖eval z (q j)‖ < ρ'} ∧
      DifferentiableOn ℂ F
        (univ.pi fun a : Fin (N + m) ↦ ball (0 : ℂ) (Fin.addCases (fun _ ↦ R') (fun _ ↦ ρ') a)) ∧
      ∀ z ∈ L, F (Fin.addCases z (fun j ↦ eval z (q j))) = f z := by
  classical
  obtain ⟨R', ρ', hR'_pos, hρ'_pos, hR'R, hρ'1, hLs'⟩ :
      ∃ R' ρ' : ℝ, 0 < R' ∧ 0 < ρ' ∧ R' < R ∧ ρ' < 1 ∧
        L ⊆ ball 0 R' ∩ ⋂ j : Fin m, {z | ‖eval z (q j)‖ < ρ'} := by
    rcases L.eq_empty_or_nonempty with rfl | hLne
    · exact ⟨R / 2, 1 / 2, half_pos hR, by norm_num, half_lt_self hR, by norm_num, empty_subset _⟩
    · obtain ⟨z₀, hz₀L, hz₀max⟩ := hL.exists_isMaxOn hLne continuous_norm.continuousOn
      have hz₀R : ‖z₀‖ < R := by
        simpa [mem_ball, dist_zero_right] using (hLs hz₀L).1
      have hqmax (j : Fin m) : ∃ rj : ℝ, 0 < rj ∧ rj < 1 ∧ ∀ z ∈ L, ‖eval z (q j)‖ < rj := by
        obtain ⟨zj, hzjL, hzjmax⟩ :=
          hL.exists_isMaxOn hLne (continuous_eval (q j)).norm.continuousOn
        have hzj1 : ‖eval zj (q j)‖ < 1 := mem_iInter.mp (hLs hzjL).2 j
        refine ⟨(‖eval zj (q j)‖ + 1) / 2, by positivity, by linarith, fun z hz ↦ ?_⟩
        have hle : ‖eval z (q j)‖ ≤ ‖eval zj (q j)‖ := hzjmax hz
        linarith
      choose rj hrj_pos hrj_lt hrj_bound using hqmax
      let S_rad : Finset ℝ := insert (1 / 2) (Finset.univ.image rj)
      let ρ' : ℝ := S_rad.max' (Finset.insert_nonempty _ _)
      have hρ'_lt : ρ' < 1 := by
        rw [Finset.max'_lt_iff]
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · norm_num
        · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx'
          exact hrj_lt j
      have hρ'_pos : 0 < ρ' :=
        lt_of_lt_of_le (by norm_num) (Finset.le_max' S_rad _ (Finset.mem_insert_self _ _))
      refine ⟨(‖z₀‖ + R) / 2, ρ', by positivity, hρ'_pos,
        by linarith, hρ'_lt, fun z hz ↦ ⟨?_, mem_iInter.mpr fun j ↦ ?_⟩⟩
      · rw [mem_ball, dist_zero_right]
        have hle : ‖z‖ ≤ ‖z₀‖ := hz₀max hz
        linarith
      · exact (hrj_bound j z hz).trans_le (Finset.le_max' S_rad (rj j)
          (Finset.mem_insert_of_mem (Finset.mem_image_of_mem rj (Finset.mem_univ j))))
  let M := N + m
  let r_step : ℕ → Fin M → ℝ := fun t ↦
    Fin.addCases (fun _ ↦ R' + (t : ℝ) / (m + 2 : ℝ) * (R - R'))
      (fun _ ↦ ρ' + (t : ℝ) / (m + 2 : ℝ) * (1 - ρ'))
  have hr_pos (t : ℕ) (a : Fin M) : 0 < r_step t a := by
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) a
    · simp only [r_step, Fin.addCases_left]
      have : 0 ≤ (t : ℝ) / (m + 2 : ℝ) * (R - R') :=
        mul_nonneg (by positivity) (sub_nonneg.mpr hR'R.le)
      linarith
    · simp only [r_step, Fin.addCases_right]
      have : 0 ≤ (t : ℝ) / (m + 2 : ℝ) * (1 - ρ') :=
        mul_nonneg (by positivity) (sub_nonneg.mpr hρ'1.le)
      linarith
  have hr_lt_succ (t : ℕ) (a : Fin M) : r_step t a < r_step (t + 1) a := by
    have hden : (0 : ℝ) < (m + 2 : ℝ) := by positivity
    have hnum : (t : ℝ) / (m + 2 : ℝ) < ((t + 1 : ℕ) : ℝ) / (m + 2 : ℝ) := by
      gcongr
      exact Nat.cast_lt.mpr (Nat.lt_succ_self t)
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) a
    · simp only [r_step, Fin.addCases_left]
      have : (t : ℝ) / (m + 2 : ℝ) * (R - R') < ((t + 1 : ℕ) : ℝ) / (m + 2 : ℝ) * (R - R') :=
        mul_lt_mul_of_pos_right hnum (sub_pos.mpr hR'R)
      linarith
    · simp only [r_step, Fin.addCases_right]
      have : (t : ℝ) / (m + 2 : ℝ) * (1 - ρ') < ((t + 1 : ℕ) : ℝ) / (m + 2 : ℝ) * (1 - ρ') :=
        mul_lt_mul_of_pos_right hnum (sub_pos.mpr hρ'1)
      linarith
  have hr_lt_max (t : ℕ) (ht : t ≤ m + 1) (a : Fin M) :
      r_step t a < Fin.addCases (fun _ ↦ R) (fun _ ↦ 1) a := by
    have hfrac : (t : ℝ) / (m + 2 : ℝ) < 1 := by
      rw [div_lt_one (by positivity)]
      have : (t : ℝ) ≤ (m + 1 : ℕ) := Nat.cast_le.mpr ht
      push_cast at this
      linarith
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) a
    · simp only [r_step, Fin.addCases_left]
      have : (t : ℝ) / (m + 2 : ℝ) * (R - R') < 1 * (R - R') :=
        mul_lt_mul_of_pos_right hfrac (sub_pos.mpr hR'R)
      linarith
    · simp only [r_step, Fin.addCases_right]
      have : (t : ℝ) / (m + 2 : ℝ) * (1 - ρ') < 1 * (1 - ρ') :=
        mul_lt_mul_of_pos_right hfrac (sub_pos.mpr hρ'1)
      linarith
  let B : ℕ → Set (Fin M → ℂ) := fun t ↦ univ.pi fun a ↦ ball (0 : ℂ) (r_step t a)
  let K : ℕ → Set (Fin M → ℂ) := fun t ↦ univ.pi fun a ↦ closedBall (0 : ℂ) (r_step t a)
  have hB_open (t : ℕ) : IsOpen (B t) := isOpen_set_pi finite_univ fun _ _ ↦ isOpen_ball
  have hK_cpt (t : ℕ) : IsCompact (K t) := isCompact_univ_pi fun _ ↦ isCompact_closedBall 0 _
  let proj : (Fin M → ℂ) → (Fin N → ℂ) := fun w i ↦ w (Fin.castAdd m i)
  have hproj_holo : Differentiable ℂ proj := differentiable_pi.mpr fun _ ↦ by fun_prop
  let h : Fin m → (Fin M → ℂ) → ℂ := fun j w ↦ w (Fin.natAdd N j) - eval (proj w) (q j)
  have heval_holo (p : MvPolynomial (Fin N) ℂ) :
      Differentiable ℂ (fun z : Fin N → ℂ ↦ eval z p) := by
    induction p using MvPolynomial.induction_on with
    | C c => simp only [eval_C]; exact differentiable_const c
    | add p₁ p₂ ih₁ ih₂ => simp only [map_add]; exact ih₁.add ih₂
    | mul_X p i ih =>
      simp only [map_mul, eval_X]
      exact ih.mul (differentiable_apply i)
  have hh (j : Fin m) : Differentiable ℂ (h j) :=
    (differentiable_apply (Fin.natAdd N j)).sub ((heval_holo (q j)).comp hproj_holo)
  let Z : Set (Fin M → ℂ) := {w | ∀ j : Fin m, h j w = 0}
  have hZ_closed : IsClosed Z := by
    rw [show Z = ⋂ j : Fin m, {w | h j w = 0} by ext w; simp [Z]]
    exact isClosed_iInter fun j ↦ isClosed_eq (hh j).continuous continuous_const
  let B_max : Set (Fin M → ℂ) :=
    univ.pi fun a ↦ ball (0 : ℂ) (Fin.addCases (fun _ ↦ R) (fun _ ↦ 1) a)
  let Ω_M : Set (Fin M → ℂ) := B_max ∩ proj ⁻¹' Ω
  have hΩ_M_open : IsOpen Ω_M :=
    (isOpen_set_pi finite_univ fun _ _ ↦ isOpen_ball).inter (hΩ.preimage hproj_holo.continuous)
  have hZK_sub : Z ∩ K (m + 1) ⊆ Ω_M := by
    rintro w ⟨hwZ, hwK⟩
    have hwB : w ∈ B_max := by
      intro a _
      have hle : ‖w a‖ ≤ r_step (m + 1) a := by
        simpa [K, mem_closedBall, dist_zero_right] using hwK a trivial
      have hlt := hle.trans_lt (hr_lt_max (m + 1) le_rfl a)
      exact mem_ball.mpr (by simpa [dist_zero_right] using hlt)
    refine ⟨hwB, hPΩ ⟨?_, mem_iInter.mpr fun j ↦ ?_⟩⟩
    · rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR.le]
      intro i
      have hlt := mem_ball.mp (hwB (Fin.castAdd m i) trivial)
      simpa [proj, dist_zero_right] using hlt.le
    · have hhj : w (Fin.natAdd N j) = eval (proj w) (q j) := sub_eq_zero.mp (hwZ j)
      have hlt := mem_ball.mp (hwB (Fin.natAdd N j) trivial)
      simpa [hhj, dist_zero_right] using hlt.le
  obtain ⟨ψ, hψ_sm, _, hψ_one, _, hψ_ts⟩ :=
    ((hK_cpt (m + 1)).inter_left hZ_closed).exists_contDiff_cutoff_eventuallyEq_one
      hΩ_M_open hZK_sub
  let F₀ : (Fin M → ℂ) → ℂ := fun w ↦ if w ∈ Ω_M then (ψ w : ℂ) * f (proj w) else 0
  have hF₀_sm : ContDiff ℝ ∞ F₀ := by
    refine contDiff_iff_contDiffAt.mpr fun w ↦ ?_
    by_cases hw_ts : w ∈ tsupport ψ
    · have hwΩ : w ∈ Ω_M := hψ_ts hw_ts
      have hcomp_holo : DifferentiableOn ℂ (f ∘ proj) Ω_M :=
        hf.comp hproj_holo.differentiableOn fun _ hy ↦ hy.2
      have hf_sm : ContDiffOn ℝ ∞ (fun y ↦ (ψ y : ℂ) * f (proj y)) Ω_M :=
        (Complex.ofRealCLM.contDiff.comp hψ_sm).contDiffOn.mul
          ((hcomp_holo.contDiffOn_of_finiteDimensional hΩ_M_open).restrict_scalars ℝ)
      have hev : F₀ =ᶠ[𝓝 w] fun y ↦ (ψ y : ℂ) * f (proj y) :=
        Filter.eventuallyEq_of_mem (hΩ_M_open.mem_nhds hwΩ) fun y hy ↦
          ite_eq_left_iff.mpr fun h ↦ absurd hy h
      exact (hf_sm.contDiffAt (hΩ_M_open.mem_nhds hwΩ)).congr_of_eventuallyEq hev
    · have hψ0 : ψ =ᶠ[𝓝 w] 0 := notMem_tsupport_iff_eventuallyEq.mp hw_ts
      have hev : F₀ =ᶠ[𝓝 w] 0 := hψ0.mono fun y hy ↦ by simp [F₀, hy]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  let W₀ : Set (Fin M → ℂ) := interior (ψ ⁻¹' {1}) ∩ Ω_M
  have hW₀_open : IsOpen W₀ := isOpen_interior.inter hΩ_M_open
  have hZK_W₀ : Z ∩ K (m + 1) ⊆ W₀ := fun w hw ↦
    ⟨mem_interior_iff_mem_nhds.mpr (hψ_one w hw), hZK_sub hw⟩
  have hF₀_holo_W₀ : ∀ w ∈ W₀, DifferentiableAt ℂ F₀ w := by
    intro w ⟨hw1, hwΩ⟩
    have hev : F₀ =ᶠ[𝓝 w] fun y ↦ f (proj y) := by
      filter_upwards [mem_interior_iff_mem_nhds.mp hw1, hΩ_M_open.mem_nhds hwΩ] with y hy1 hyΩ
      have hψ1 : ψ y = 1 := hy1
      simp [F₀, hyΩ, hψ1]
    have hd : DifferentiableAt ℂ (fun y ↦ f (proj y)) w :=
      (hf.differentiableAt (hΩ.mem_nhds hwΩ.2)).comp w (hproj_holo w)
    exact hd.congr_of_eventuallyEq hev
  have hr0_eq :
      (univ.pi fun a : Fin M ↦ ball (0 : ℂ) (Fin.addCases (fun _ ↦ R') (fun _ ↦ ρ') a)) = B 0 := by
    ext w
    simp [B, r_step]
  have hΦ_mem (z : Fin N → ℂ) (hz : z ∈ L) : Fin.addCases z (fun j ↦ eval z (q j)) ∈ Z ∩ B 0 := by
    refine ⟨fun j ↦ ?_, fun a _ ↦ ?_⟩
    · simp [h, proj]
    · refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) a
      · have hzi : ‖z i‖ ≤ ‖z‖ := norm_le_pi_norm z i
        have hzR' : ‖z‖ < R' := by simpa [mem_ball, dist_zero_right] using (hLs' hz).1
        simp only [r_step, Nat.cast_zero, zero_div, zero_mul, add_zero, Fin.addCases_left,
          mem_ball, dist_zero_right]
        exact hzi.trans_lt hzR'
      · have hzj : ‖eval z (q j)‖ < ρ' := mem_iInter.mp (hLs' hz).2 j
        simp only [r_step, Nat.cast_zero, zero_div, zero_mul, add_zero, Fin.addCases_right,
          mem_ball, dist_zero_right]
        exact hzj
  have hB0_K1 : B 0 ⊆ K 1 := pi_mono fun a _ ↦
    (ball_subset_ball (hr_lt_succ 0 a).le).trans ball_subset_closedBall
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · refine ⟨F₀, R', ρ', hR'_pos, hρ'_pos, hLs', ?_, fun z hz ↦ ?_⟩
    · rw [hr0_eq]
      intro w hw
      have hwK1 : w ∈ Z ∩ K 1 := ⟨fun j ↦ Fin.elim0 j, hB0_K1 hw⟩
      exact (hF₀_holo_W₀ w (hZK_W₀ hwK1)).differentiableWithinAt
    · have hwK1 : Fin.addCases z (fun j : Fin 0 ↦ eval z (q j)) ∈ Z ∩ K 1 :=
        ⟨(hΦ_mem z hz).1, hB0_K1 (hΦ_mem z hz).2⟩
      have hwW₀ := hZK_W₀ hwK1
      have hψ1 : ψ (Fin.addCases z (fun j : Fin 0 ↦ eval z (q j))) = 1 :=
        mem_of_mem_nhds (mem_interior_iff_mem_nhds.mp hwW₀.1)
      simp only [F₀, hwW₀.2, ↓reduceIte, hψ1, Complex.ofReal_one, one_mul, proj,
        Fin.addCases_left]
  -- For `m ≥ 1`, ascend via the Koszul complex and descend via global Dolbeault on polydiscs.
  have hK_mono {a b : ℕ} (hab : a ≤ b) : K a ⊆ K b := by
    induction hab with
    | refl => exact Subset.rfl
    | @step k _ ih =>
      exact ih.trans (pi_mono fun i _ ↦ closedBall_subset_closedBall (hr_lt_succ k i).le)
  have hB_sub_K {a b : ℕ} (hab : a < b) : B a ⊆ K b :=
    (pi_mono fun i _ ↦ ball_subset_closedBall).trans (hK_mono hab.le)
  let u₀ : Finset (Fin M) → (Fin M → ℂ) → Finset (Fin m) → ℂ := fun I w S ↦
    if I = ∅ ∧ S = ∅ then F₀ w else 0
  have hu₀_sm (I : Finset (Fin M)) (S : Finset (Fin m)) : ContDiff ℝ ∞ (fun w ↦ u₀ I w S) := by
    dsimp [u₀]
    split_ifs
    · exact hF₀_sm
    · exact contDiff_const
  let StepData (p : ℕ) (up : Finset (Fin M) → (Fin M → ℂ) → Finset (Fin m) → ℂ) : Prop :=
    (∀ I S, ContDiffOn ℝ ∞ (fun w ↦ up I w S) (B (m + 1 - p))) ∧
    (∀ I w S, (#I ≠ p ∨ #S ≠ p) → up I w S = 0) ∧
    (∀ I w S, w ∈ W₀ ∩ B (m + 1 - p) →
      TauCeti.delBarCoeff (fun L z ↦ up L z S) I w = 0) ∧
    (∀ I w S, w ∈ B (m + 1 - p) →
      koszulBoundary h (fun L z S' ↦ TauCeti.delBarCoeff (fun K y ↦ up K y S') L z) I w S = 0)
  have hstep0 : StepData 0 u₀ := by
    refine ⟨fun I S ↦ (hu₀_sm I S).contDiffOn, fun I w S hne ↦ ?_, fun I w S ⟨hwW₀, _⟩ ↦ ?_,
      fun I w S _ ↦ ?_⟩
    · have hnot : ¬(I = ∅ ∧ S = ∅) := by
        rintro ⟨rfl, rfl⟩
        rcases hne with h1 | h2
        · simp at h1
        · simp at h2
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot
    · simp only [TauCeti.delBarCoeff_def]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hIe : I.erase i ≠ ∅ → u₀ (I.erase i) = 0 := fun hne ↦ by
        ext y S'
        simp [u₀, hne]
      by_cases hIe0 : I.erase i = ∅
      · by_cases hS0 : S = ∅
        · have heq : (fun y ↦ u₀ (I.erase i) y S) = F₀ := by
            ext y
            simp [u₀, hIe0, hS0]
          rw [heq, (hF₀_holo_W₀ w hwW₀).conjWirtingerDeriv_eq_zero, zero_apply, smul_zero]
        · have heq : (fun y ↦ u₀ (I.erase i) y S) = 0 := by
            ext y
            simp [u₀, hS0]
          simp [heq]
      · simp [hIe hIe0]
    · rw [← delBarCoeff_koszulBoundary hh fun j _ i _ ↦
        (hu₀_sm (I.erase i) (insert j S)).contDiffAt.differentiableAt (by simp)]
      have hzero : (fun L y ↦ koszulBoundary h u₀ L y S) = 0 := by
        ext L y
        simp only [koszulBoundary, u₀, Finset.insert_ne_empty, and_false, ite_false, mul_zero,
          Finset.sum_const_zero, Pi.zero_apply]
      simp [hzero]
  have hstep_u (p : ℕ) (hp : p < m)
      (up : Finset (Fin M) → (Fin M → ℂ) → Finset (Fin m) → ℂ) (hup : StepData p up) :
      ∃ up1 : Finset (Fin M) → (Fin M → ℂ) → Finset (Fin m) → ℂ,
        StepData (p + 1) up1 ∧
        ∀ I w S, w ∈ B (m + 1 - (p + 1)) →
          koszulBoundary h up1 I w S = TauCeti.delBarCoeff (fun L z ↦ up L z S) I w := by
    let idx := m + 1 - (p + 1)
    have hidx_succ : idx + 1 = m + 1 - p := by dsimp [idx]; omega
    let v : Finset (Fin M) → (Fin M → ℂ) → Finset (Fin m) → ℂ := fun I w S ↦
      TauCeti.delBarCoeff (fun L z ↦ up L z S) I w
    have hv_sm (I : Finset (Fin M)) (S : Finset (Fin m)) :
        ContDiffOn ℝ ∞ (fun w ↦ v I w S) (univ.pi fun a ↦ ball (0 : ℂ) (r_step (idx + 1) a)) := by
      have heq : (univ.pi fun a ↦ ball (0 : ℂ) (r_step (idx + 1) a)) = B (m + 1 - p) := by
        simp [B, hidx_succ]
      rw [heq]
      refine contDiffOn_of_locally_contDiffOn fun w hw ↦ ⟨B (m + 1 - p), hB_open _, hw, ?_⟩
      intro y hy
      have hnhds := (hB_open (m + 1 - p)).mem_nhds hy.1
      exact (TauCeti.contDiffAt_delBarCoeff
        (fun i _ ↦ (hup.1 (I.erase i) S).contDiffAt hnhds) (by simp)).contDiffWithinAt
    have hv_cl (I : Finset (Fin M)) (w : Fin M → ℂ) (S : Finset (Fin m))
        (hw : w ∈ univ.pi fun a ↦ ball (0 : ℂ) (r_step (idx + 1) a)) :
        koszulBoundary h v I w S = 0 := by
      have hw' : w ∈ B (m + 1 - p) := by simpa [B, hidx_succ] using hw
      exact hup.2.2.2 I w S hw'
    have hWZ_cov :
        {w ∈ univ.pi fun a ↦ closedBall (0 : ℂ) (r_step idx a) | ∀ j, h j w = 0} ⊆
          W₀ ∩ B (m + 1 - p) := by
      rintro w ⟨hwK, hwZ⟩
      have hwK' : w ∈ K idx := hwK
      have hle : idx ≤ m + 1 := by dsimp [idx]; omega
      have hKB : K idx ⊆ B (m + 1 - p) := by
        rw [← hidx_succ]
        exact pi_mono fun a _ ↦ closedBall_subset_ball (hr_lt_succ idx a)
      exact ⟨hZK_W₀ ⟨hwZ, hK_mono hle hwK'⟩, hKB hwK'⟩
    obtain ⟨u_raw, hur_sm, hur_eq, hur_zero⟩ :=
      exists_koszulBoundary_eq_of_ball_pi (hr_lt_succ idx) hh
        (hW₀_open.inter (hB_open _)) hWZ_cov hv_sm hv_cl hup.2.2.1
    let up1 : Finset (Fin M) → (Fin M → ℂ) → Finset (Fin m) → ℂ := fun I w S ↦
      if #I = p + 1 ∧ #S = p + 1 then u_raw I w S else 0
    have hkb_eq (I : Finset (Fin M)) (w : Fin M → ℂ) (S : Finset (Fin m))
        (hw : w ∈ B idx) :
        koszulBoundary h up1 I w S = koszulBoundary h u_raw I w S := by
      by_cases hdeg : #I = p + 1 ∧ #S = p
      · simp only [koszulBoundary, up1]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjS : j ∉ S := Finset.mem_compl.mp hj
        have hcard : #(insert j S) = p + 1 := by rw [Finset.card_insert_of_notMem hjS, hdeg.2]
        simp [hdeg.1, hcard]
      · have hkb1 : koszulBoundary h up1 I w S = 0 := by
          simp only [koszulBoundary, up1]
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          have hjS : j ∉ S := Finset.mem_compl.mp hj
          have hnot : ¬(#I = p + 1 ∧ #(insert j S) = p + 1) := by
            rw [Finset.card_insert_of_notMem hjS]
            omega
          simp [hnot]
        have hv0 : v I w S = 0 := by
          simp only [v, TauCeti.delBarCoeff_def]
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          have heq : (fun y ↦ up (I.erase i) y S) = 0 := by
            ext y
            apply hup.2.1
            have hci : #(I.erase i) = #I - 1 := Finset.card_erase_of_mem hi
            have hpos : 0 < #I := Finset.card_pos.mpr ⟨i, hi⟩
            omega
          simp [heq]
        rw [hkb1, hur_eq I w S hw, hv0]
    refine ⟨up1, ⟨?_, ?_, ?_, ?_⟩, fun I w S hwB ↦ (hkb_eq I w S hwB).trans (hur_eq I w S hwB)⟩
    · intro I S
      dsimp [up1]
      split_ifs
      · exact hur_sm I S
      · exact contDiffOn_const
    · intro I w S hne
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (by tauto)
    · intro I w S ⟨hwW₀, hwB⟩
      have hB_sub_prev : B idx ⊆ B (m + 1 - p) := by
        rw [← hidx_succ]
        exact pi_mono fun a _ ↦ ball_subset_ball (hr_lt_succ idx a).le
      have hopenW : IsOpen ((W₀ ∩ B (m + 1 - p)) ∩ B idx) :=
        (hW₀_open.inter (hB_open _)).inter (hB_open _)
      have hmemW : w ∈ (W₀ ∩ B (m + 1 - p)) ∩ B idx := ⟨⟨hwW₀, hB_sub_prev hwB⟩, hwB⟩
      simp only [TauCeti.delBarCoeff_def]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hev : (fun y ↦ up1 (I.erase i) y S) =ᶠ[𝓝 w] 0 := by
        filter_upwards [hopenW.mem_nhds hmemW] with y hy
        dsimp [up1]
        split_ifs
        · exact hur_zero (I.erase i) y S hy
        · rfl
      rw [hev.conjWirtingerDeriv_eq]
      simp
    · intro I w S hwB
      have hnhds := (hB_open idx).mem_nhds hwB
      have hB_sub_prev : B idx ⊆ B (m + 1 - p) := by
        rw [← hidx_succ]
        exact pi_mono fun a _ ↦ ball_subset_ball (hr_lt_succ idx a).le
      have hsm_up1 : ∀ J S', ContDiffOn ℝ ∞ (fun y ↦ up1 J y S') (B idx) := by
        intro J S'
        dsimp [up1]
        split_ifs
        · exact hur_sm J S'
        · exact contDiffOn_const
      rw [← delBarCoeff_koszulBoundary hh fun j _ i _ ↦
        ((hsm_up1 (I.erase i) (insert j S)).contDiffAt hnhds).differentiableAt (by simp)]
      have hcongr :
          TauCeti.delBarCoeff (fun L z ↦ koszulBoundary h up1 L z S) I w =
            TauCeti.delBarCoeff (fun L z ↦ TauCeti.delBarCoeff (fun K y ↦ up K y S) L z) I w :=
        TauCeti.delBarCoeff_congr fun i _ ↦ Filter.eventuallyEq_of_mem hnhds fun y hy ↦
          (hkb_eq (I.erase i) y S hy).trans (hur_eq _ y S hy)
      rw [hcongr]
      exact TauCeti.delBarCoeff_delBarCoeff fun j _ i _ ↦
        ((hup.1 ((I.erase j).erase i) S).contDiffAt
          ((hB_open (m + 1 - p)).mem_nhds (hB_sub_prev hwB))).of_le (by simp)
  let u : ℕ → Finset (Fin M) → (Fin M → ℂ) → Finset (Fin m) → ℂ := by
    classical
    exact fun p ↦ Nat.rec u₀ (fun k uk ↦ if hk : k < m then
      if h : StepData k uk then Classical.choose (hstep_u k hk uk h) else 0 else 0) p
  have hu_data : ∀ p ≤ m, StepData p (u p) := by
    intro p hp
    induction p with
    | zero => exact hstep0
    | succ k ih =>
      have hk : k < m := Nat.lt_of_succ_le hp
      have hdk : StepData k (u k) := ih hk.le
      have hu_eq : u (k + 1) = Classical.choose (hstep_u k hk (u k) hdk) := by
        dsimp only [u]; split_ifs; rfl
      rw [hu_eq]
      exact (Classical.choose_spec (hstep_u k hk (u k) hdk)).1
  have hu_kb : ∀ p (hp : p < m) I w S, w ∈ B (m + 1 - (p + 1)) →
      koszulBoundary h (u (p + 1)) I w S = TauCeti.delBarCoeff (fun L z ↦ u p L z S) I w := by
    intro p hp I w S hw
    have hdk : StepData p (u p) := hu_data p hp.le
    have hu_eq : u (p + 1) = Classical.choose (hstep_u p hp (u p) hdk) := by
      dsimp only [u]; split_ifs; rfl
    rw [hu_eq]
    exact (Classical.choose_spec (hstep_u p hp (u p) hdk)).2 I w S hw
  have hB1_sub : ∀ p ≤ m, B 1 ⊆ B (m + 1 - p) := by
    intro p hp
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ m + 1 - p)
    have hstep_d : ∀ k, B 1 ⊆ B (1 + k) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [← Nat.add_assoc]
        exact ih.trans (pi_mono fun a _ ↦ ball_subset_ball (hr_lt_succ (1 + k) a).le)
    rw [hd]
    exact hstep_d d
  -- Show `∂̄ (u m) = 0` on `B 1`, then descend via `exists_contDiffOn_delBarCoeff_eq_of_eball_pi`.
  have hum_closed (I : Finset (Fin M)) (w : Fin M → ℂ) (S : Finset (Fin m)) (hw : w ∈ B 1) :
      TauCeti.delBarCoeff (fun L z ↦ u m L z S) I w = 0 := by
    by_cases hS : S = Finset.univ
    · subst hS
      by_cases hwW₀ : w ∈ W₀
      · exact (hu_data m le_rfl).2.2.1 I w Finset.univ ⟨hwW₀, hB1_sub m le_rfl hw⟩
      · have hw_notZ : w ∉ Z := fun hwZ ↦
          hwW₀ (hZK_W₀ ⟨hwZ, hB_sub_K (by omega : 1 < m + 1) hw⟩)
        simp only [Z, mem_ofPred_eq, not_forall] at hw_notZ
        obtain ⟨j₀, hj₀⟩ := hw_notZ
        have hkb0 := (hu_data m le_rfl).2.2.2 I w (Finset.univ.erase j₀) (hB1_sub m le_rfl hw)
        have hcomp : (Finset.univ.erase j₀)ᶜ = ({j₀} : Finset (Fin m)) := by ext j; simp
        simp only [koszulBoundary, hcomp, Finset.sum_singleton,
          Finset.insert_erase (Finset.mem_univ j₀), mul_eq_zero] at hkb0
        rcases hkb0 with h1 | h2
        · exfalso
          rcases h1 with hpow | hh0
          · exact pow_ne_zero _ (by norm_num) hpow
          · exact hj₀ hh0
        · exact h2
    · have hScard : #S ≠ m := fun hcard ↦
        hS (Finset.eq_univ_of_card S (hcard.trans (Fintype.card_fin m).symm))
      simp only [TauCeti.delBarCoeff_def]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have heq : (fun y ↦ u m (I.erase i) y S) = 0 := by
        ext y
        exact (hu_data m le_rfl).2.1 (I.erase i) y S (Or.inr hScard)
      simp [heq]
  have heball1 : (univ.pi fun a : Fin M ↦ eball (0 : ℂ) (ENNReal.ofReal (r_step 1 a))) = B 1 := by
    ext y; simp [B, Metric.eball_ofReal]
  let SolStep (p : ℕ) (ζprev ζcur : Finset (Fin M) → (Fin M → ℂ) → Finset (Fin m) → ℂ) : Prop :=
    (∀ I S, ContDiffOn ℝ ∞ (fun w ↦ ζcur I w S) (B 1)) ∧
    (∀ I w S, (#I ≠ p - 1 ∨ #S ≠ p) → ζcur I w S = 0) ∧
    ∀ I w S, w ∈ B 1 →
      TauCeti.delBarCoeff (fun L z ↦ ζcur L z S) I w = u p I w S - koszulBoundary h ζprev I w S
  have hex_sol0 : ∃ ζ₀, SolStep m 0 ζ₀ := by
    have hm_sub : m + 1 - m = 1 := by omega
    obtain ⟨η, hη_sm, hη_eq⟩ :=
      _root_.Complex.exists_contDiffOn_delBarCoeff_eq_of_eball_pi (q := m - 1) (c := 0)
        (R := fun a ↦ ENNReal.ofReal (r_step 1 a)) (f := fun I w ↦ u m I w Finset.univ)
        (fun I _ ↦ heball1.symm ▸ hm_sub ▸ (hu_data m le_rfl).1 I Finset.univ)
        (fun w hw I _ ↦ hum_closed I w Finset.univ (heball1 ▸ hw))
    refine ⟨fun I w S ↦ if #I = m - 1 ∧ S = Finset.univ then η I w else 0, ?_, ?_, ?_⟩
    · intro I S
      dsimp only; split_ifs
      · exact heball1 ▸ hη_sm I
      · exact contDiffOn_const
    · intro I w S hne
      have hnot : ¬(#I = m - 1 ∧ S = Finset.univ) := by
        rintro ⟨hI, rfl⟩
        rcases hne with h1 | h2
        · exact h1 (by simpa using hI)
        · exact h2 (by simp)
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot
    · intro I w S hw
      by_cases hdeg : #I = m ∧ S = Finset.univ
      · rcases hdeg with ⟨hI, rfl⟩
        have hI' : #I = (m - 1) + 1 := by omega
        have hcongr :
            TauCeti.delBarCoeff
                (fun L z ↦ if #L = m - 1 ∧ (Finset.univ : Finset (Fin m)) = Finset.univ then
                  η L z else 0) I w =
              TauCeti.delBarCoeff η I w :=
          TauCeti.delBarCoeff_congr fun i hi ↦ Filter.Eventually.of_forall fun y ↦ by
            have hci : #(I.erase i) = m - 1 := by rw [Finset.card_erase_of_mem hi, hI]
            simp [hci]
        rw [hcongr, hη_eq w (heball1.symm ▸ hw) I hI']
        simp [koszulBoundary]
      · have h0_lhs :
            TauCeti.delBarCoeff
                (fun L z ↦ if #L = m - 1 ∧ S = Finset.univ then η L z else 0) I w = 0 := by
          simp only [TauCeti.delBarCoeff_def]
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          have hnot : ¬(#(I.erase i) = m - 1 ∧ S = Finset.univ) := by
            rintro ⟨hci, rfl⟩
            have := Finset.card_erase_add_one hi
            exact hdeg ⟨by omega, rfl⟩
          have hev :
              (fun y ↦ if #(I.erase i) = m - 1 ∧ S = Finset.univ then η (I.erase i) y else 0) =
                0 := funext fun _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hnot
          simp [hev]
        have h0_rhs : u m I w S = 0 := by
          apply (hu_data m le_rfl).2.1
          by_cases hS : S = Finset.univ
          · subst hS; exact Or.inl fun hI ↦ hdeg ⟨hI, rfl⟩
          · exact Or.inr fun hcard ↦
              hS (Finset.eq_univ_of_card S (hcard.trans (Fintype.card_fin m).symm))
        have h0_kb : koszulBoundary h 0 I w S = 0 := by simp [koszulBoundary]
        rw [h0_lhs, h0_rhs, h0_kb, sub_zero]
  have hex_sol_step (d : ℕ) (hd : d + 1 < m)
      (ζprev ζd : Finset (Fin M) → (Fin M → ℂ) → Finset (Fin m) → ℂ)
      (hζd : SolStep (m - d) ζprev ζd) :
      ∃ ζd1 : Finset (Fin M) → (Fin M → ℂ) → Finset (Fin m) → ℂ, SolStep (m - (d + 1)) ζd ζd1 := by
    let p := m - (d + 1)
    have hp_pos : 1 ≤ p := by omega
    have hkb_sm (I : Finset (Fin M)) (S : Finset (Fin m)) :
        ContDiffOn ℝ ∞ (fun w ↦ koszulBoundary h ζd I w S) (B 1) := by
      simp only [koszulBoundary]
      refine ContDiffOn.sum fun j _ ↦ ?_
      have hj_sm : ContDiffOn ℝ ∞ (h j) (B 1) :=
        (((hh j).contDiff_of_finiteDimensional).restrict_scalars ℝ).contDiffOn
      exact (contDiffOn_const.mul hj_sm).mul (hζd.1 I (insert j S))
    let rhs : Finset (Fin M) → (Fin M → ℂ) → Finset (Fin m) → ℂ := fun I w S ↦
      u p I w S - koszulBoundary h ζd I w S
    have hrhs_sm (I : Finset (Fin M)) (S : Finset (Fin m)) :
        ContDiffOn ℝ ∞ (fun w ↦ rhs I w S) (B 1) :=
      ((hu_data p (by omega)).1 I S |>.mono (hB1_sub p (by omega))).sub (hkb_sm I S)
    have hrhs_closed (S : Finset (Fin m)) (w : Fin M → ℂ) (hw : w ∈ B 1) (I : Finset (Fin M)) :
        TauCeti.delBarCoeff (fun L z ↦ rhs L z S) I w = 0 := by
      have hnhds := (hB_open 1).mem_nhds hw
      have hrhs_eq : (fun L z ↦ rhs L z S) =
          (fun L z ↦ u p L z S) - (fun L z ↦ koszulBoundary h ζd L z S) := rfl
      rw [hrhs_eq, TauCeti.delBarCoeff_sub
        (u := fun L z ↦ u p L z S) (w := fun L z ↦ koszulBoundary h ζd L z S)
        (fun i _ ↦ (((hu_data p (by omega)).1 (I.erase i) S |>.mono
          (hB1_sub p (by omega))).contDiffAt hnhds).differentiableAt (by simp))
        (fun i _ ↦ ((hkb_sm (I.erase i) S).contDiffAt hnhds).differentiableAt (by simp))]
      rw [delBarCoeff_koszulBoundary hh fun j _ i _ ↦
        ((hζd.1 (I.erase i) (insert j S)).contDiffAt hnhds).differentiableAt (by simp)]
      have hcongr : koszulBoundary h
          (fun L z S' ↦ TauCeti.delBarCoeff (fun K y ↦ ζd K y S') L z) I w S =
            koszulBoundary h (u (m - d)) I w S := by
        simp only [koszulBoundary]
        have hsplit :
            ∑ j ∈ Sᶜ, (-1 : ℂ) ^ #{a ∈ S | a < j} * h j w *
                TauCeti.delBarCoeff (fun K y ↦ ζd K y (insert j S)) I w =
              (∑ j ∈ Sᶜ, (-1 : ℂ) ^ #{a ∈ S | a < j} * h j w * u (m - d) I w (insert j S)) -
                (∑ j ∈ Sᶜ, (-1 : ℂ) ^ #{a ∈ S | a < j} * h j w *
                  koszulBoundary h ζprev I w (insert j S)) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hζd.2.2 I w (insert j S) hw, mul_sub]
        have hkb2 :
            (∑ j ∈ Sᶜ, (-1 : ℂ) ^ #{a ∈ S | a < j} * h j w *
              koszulBoundary h ζprev I w (insert j S)) = 0 := by
          simpa only [koszulBoundary] using koszulBoundary_koszulBoundary h ζprev I w S
        rw [hsplit, hkb2, sub_zero]
      rw [hcongr]
      have hmd : m - d = p + 1 := by omega
      rw [hmd, hu_kb p (by omega) I w S (hB1_sub (p + 1) (by omega) hw), sub_self]
    have hsolS (S : Finset (Fin m)) :
        ∃ ηS : Finset (Fin M) → (Fin M → ℂ) → ℂ,
          (∀ I, ContDiffOn ℝ ∞ (ηS I) (B 1)) ∧
          ∀ w ∈ B 1, ∀ I, #I = p → TauCeti.delBarCoeff ηS I w = rhs I w S := by
      obtain ⟨ηS, hηS_sm, hηS_eq⟩ :=
        _root_.Complex.exists_contDiffOn_delBarCoeff_eq_of_eball_pi (q := p - 1) (c := 0)
          (R := fun a ↦ ENNReal.ofReal (r_step 1 a)) (f := fun I w ↦ rhs I w S)
          (fun I _ ↦ heball1.symm ▸ hrhs_sm I S)
          (fun w hw I _ ↦ hrhs_closed S w (heball1 ▸ hw) I)
      exact ⟨ηS, fun I ↦ heball1 ▸ hηS_sm I,
        fun w hw I hI ↦ hηS_eq w (heball1.symm ▸ hw) I (by omega)⟩
    choose ηS hηS_sm hηS_eq using hsolS
    refine ⟨fun I w S ↦ if #I = p - 1 ∧ #S = p then ηS S I w else 0, ?_, ?_, ?_⟩
    · intro I S
      dsimp only; split_ifs
      · exact hηS_sm S I
      · exact contDiffOn_const
    · intro I w S hne
      have hnot : ¬(#I = p - 1 ∧ #S = p) := by
        rintro ⟨hI, hS⟩
        rcases hne with h1 | h2
        · exact h1 (by omega)
        · exact h2 (by omega)
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot
    · intro I w S hw
      by_cases hdeg : #I = p ∧ #S = p
      · rcases hdeg with ⟨hI, hS⟩
        have hcongr :
            TauCeti.delBarCoeff (fun L z ↦ if #L = p - 1 ∧ #S = p then ηS S L z else 0) I w =
              TauCeti.delBarCoeff (ηS S) I w :=
          TauCeti.delBarCoeff_congr fun i hi ↦ Filter.Eventually.of_forall fun y ↦ by
            have hci : #(I.erase i) = p - 1 := by rw [Finset.card_erase_of_mem hi, hI]
            simp [hci, hS]
        rw [hcongr, hηS_eq S w hw I hI]
      · have h0_lhs :
            TauCeti.delBarCoeff (fun L z ↦ if #L = p - 1 ∧ #S = p then ηS S L z else 0) I w =
              0 := by
          simp only [TauCeti.delBarCoeff_def]
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          have hnot : ¬(#(I.erase i) = p - 1 ∧ #S = p) := by
            rintro ⟨hci, hS⟩
            have := Finset.card_erase_add_one hi
            exact hdeg ⟨by omega, hS⟩
          have hev :
              (fun y ↦ if #(I.erase i) = p - 1 ∧ #S = p then ηS S (I.erase i) y else 0) = 0 :=
            funext fun _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hnot
          simp [hev]
        have h0_rhs : u p I w S = 0 := (hu_data p (by omega)).2.1 I w S (by tauto)
        have h0_kb : koszulBoundary h ζd I w S = 0 := by
          simp only [koszulBoundary]
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          have hjS : j ∉ S := Finset.mem_compl.mp hj
          have hcard : #(insert j S) = #S + 1 := Finset.card_insert_of_notMem hjS
          have hzero : ζd I w (insert j S) = 0 := by
            apply hζd.2.1
            by_cases hI : #I = p
            · have hS : #S ≠ p := fun hS ↦ hdeg ⟨hI, hS⟩; exact Or.inr (by omega)
            · exact Or.inl (by omega)
          simp [hzero]
        rw [h0_lhs, h0_rhs, h0_kb, sub_zero]
  choose ζ₀ hζ₀ using hex_sol0
  let ζpair : ℕ →
      (Finset (Fin M) → (Fin M → ℂ) → Finset (Fin m) → ℂ) ×
      (Finset (Fin M) → (Fin M → ℂ) → Finset (Fin m) → ℂ) := by
    classical
    exact Nat.rec (0, ζ₀) fun k p ↦ if hk : k + 1 < m then
      if h : SolStep (m - k) p.1 p.2 then
        (p.2, Classical.choose (hex_sol_step k hk p.1 p.2 h)) else (0, 0) else (0, 0)
  let ζ : ℕ → Finset (Fin M) → (Fin M → ℂ) → Finset (Fin m) → ℂ := fun d ↦ (ζpair d).2
  have hζ_sol : ∀ d < m, SolStep (m - d) (ζpair d).1 (ζpair d).2 := by
    intro d hd
    induction d with
    | zero => exact hζ₀
    | succ k ih =>
      have hk : k + 1 < m := hd
      have hsk : SolStep (m - k) (ζpair k).1 (ζpair k).2 := ih (Nat.lt_of_succ_lt hd)
      have hpair_eq : ζpair (k + 1) =
          ((ζpair k).2, Classical.choose (hex_sol_step k hk (ζpair k).1 (ζpair k).2 hsk)) := by
        dsimp only [ζpair]; split_ifs; rfl
      rw [hpair_eq]
      exact Classical.choose_spec (hex_sol_step k hk (ζpair k).1 (ζpair k).2 hsk)
  have hm1_lt : m - 1 < m := Nat.sub_lt hm_pos Nat.one_pos
  have hζ_last := hζ_sol (m - 1) hm1_lt
  have hsub_last : m - (m - 1) = 1 := by omega
  let F : (Fin M → ℂ) → ℂ := fun w ↦ F₀ w - koszulBoundary h (ζ (m - 1)) ∅ w ∅
  refine ⟨F, R', ρ', hR'_pos, hρ'_pos, hLs', ?_, fun z hz ↦ ?_⟩
  · rw [hr0_eq]
    have hkb_sm : ContDiffOn ℝ ∞ (fun y ↦ koszulBoundary h (ζ (m - 1)) ∅ y ∅) (B 1) := by
      simp only [koszulBoundary]
      refine ContDiffOn.sum fun j _ ↦ ?_
      have hj_sm : ContDiffOn ℝ ∞ (h j) (B 1) :=
        (((hh j).contDiff_of_finiteDimensional).restrict_scalars ℝ).contDiffOn
      exact (contDiffOn_const.mul hj_sm).mul (hζ_last.1 ∅ (insert j ∅))
    have hF_sm : ContDiffOn ℝ ∞ F (B 1) := hF₀_sm.contDiffOn.sub hkb_sm
    intro w hw0
    have hw1 : w ∈ B 1 := (pi_mono fun a _ ↦ ball_subset_ball (hr_lt_succ 0 a).le) hw0
    have hnhds1 := (hB_open 1).mem_nhds hw1
    have hF_diffR : DifferentiableAt ℝ F w := (hF_sm.contDiffAt hnhds1).differentiableAt (by simp)
    refine (Complex.differentiableAt_of_conjWirtingerDeriv_single_eq_zero hF_diffR
      fun a ↦ ?_).differentiableWithinAt
    have hd_F₀ : DifferentiableAt ℝ F₀ w := hF₀_sm.differentiable (by simp) w
    have hd_kb : DifferentiableAt ℝ (fun y ↦ koszulBoundary h (ζ (m - 1)) ∅ y ∅) w :=
      (hkb_sm.contDiffAt hnhds1).differentiableAt (by simp)
    have hF_eq_sub : F = F₀ - fun y ↦ koszulBoundary h (ζ (m - 1)) ∅ y ∅ := rfl
    rw [hF_eq_sub, TauCeti.conjWirtingerDeriv_sub hd_F₀ hd_kb, sub_apply]
    have hF₀_a : TauCeti.conjWirtingerDeriv F₀ w (Pi.single a 1) =
        TauCeti.delBarCoeff (fun L z ↦ u₀ L z ∅) {a} w := by
      simp [TauCeti.delBarCoeff_singleton, u₀]
    have hkb_a : TauCeti.conjWirtingerDeriv (fun y ↦ koszulBoundary h (ζ (m - 1)) ∅ y ∅) w
        (Pi.single a 1) = TauCeti.delBarCoeff (fun L z ↦ u₀ L z ∅) {a} w := by
      have heq_s : TauCeti.conjWirtingerDeriv (fun y ↦ koszulBoundary h (ζ (m - 1)) ∅ y ∅) w
          (Pi.single a 1) =
            TauCeti.delBarCoeff (fun L z ↦ koszulBoundary h (ζ (m - 1)) L z ∅) {a} w := by
        simp [TauCeti.delBarCoeff_singleton]
      rw [heq_s, delBarCoeff_koszulBoundary hh fun j _ i hi ↦ ?_]
      · have hcongr : koszulBoundary h
            (fun L z S' ↦ TauCeti.delBarCoeff (fun K y ↦ ζ (m - 1) K y S') L z) {a} w ∅ =
              koszulBoundary h (u 1) {a} w ∅ := by
          simp only [koszulBoundary]
          have hsplit :
              ∑ j ∈ (∅ : Finset (Fin m))ᶜ, (-1 : ℂ) ^ #{b ∈ (∅ : Finset (Fin m)) | b < j} *
                  h j w * TauCeti.delBarCoeff (fun K y ↦ ζ (m - 1) K y (insert j ∅)) {a} w =
                (∑ j ∈ (∅ : Finset (Fin m))ᶜ, (-1 : ℂ) ^ #{b ∈ (∅ : Finset (Fin m)) | b < j} *
                  h j w * u 1 {a} w (insert j ∅)) -
                (∑ j ∈ (∅ : Finset (Fin m))ᶜ, (-1 : ℂ) ^ #{b ∈ (∅ : Finset (Fin m)) | b < j} *
                  h j w * koszulBoundary h (ζpair (m - 1)).1 {a} w (insert j ∅)) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hstep := hζ_last.2.2 {a} w (insert j ∅) hw1
            dsimp only [ζ]; rw [hstep, hsub_last, mul_sub]
          have hkb2 :
              (∑ j ∈ (∅ : Finset (Fin m))ᶜ, (-1 : ℂ) ^ #{b ∈ (∅ : Finset (Fin m)) | b < j} *
                h j w * koszulBoundary h (ζpair (m - 1)).1 {a} w (insert j ∅)) = 0 := by
            simpa only [koszulBoundary] using
              koszulBoundary_koszulBoundary h (ζpair (m - 1)).1 {a} w ∅
          rw [hsplit, hkb2, sub_zero]
        rw [hcongr]
        exact hu_kb 0 hm_pos {a} w ∅ (hB1_sub 1 hm_pos hw1)
      · simp only [Finset.mem_singleton] at hi; subst hi; simp only [Finset.erase_singleton]
        exact ((hζ_last.1 ∅ (insert j ∅)).contDiffAt hnhds1).differentiableAt (by simp)
    rw [hF₀_a, hkb_a, sub_self]
  · have hΦz := hΦ_mem z hz
    have hwK_top : Fin.addCases z (fun j ↦ eval z (q j)) ∈ Z ∩ K (m + 1) :=
      ⟨hΦz.1, hB_sub_K (Nat.zero_lt_succ m) hΦz.2⟩
    have hwW₀ := hZK_W₀ hwK_top
    have hkb0 := koszulBoundary_eq_zero_of_forall_eq_zero (ζ (m - 1)) ∅ hΦz.1 ∅
    have hψ1 : ψ (Fin.addCases z (fun j ↦ eval z (q j))) = 1 :=
      mem_of_mem_nhds (mem_interior_iff_mem_nhds.mp hwW₀.1)
    simp only [F, F₀, hkb0, sub_zero, hwW₀.2, ↓reduceIte, hψ1, Complex.ofReal_one, one_mul, proj,
      Fin.addCases_left]

private lemma exists_mvPolynomial_approx_on_closedBall {M : ℕ} {r s : Fin M → ℝ}
    (hr : ∀ a, 0 < r a) (hrs : ∀ a, r a < s a) {F : (Fin M → ℂ) → ℂ}
    (hF : DifferentiableOn ℂ F (univ.pi fun a ↦ ball (0 : ℂ) (s a)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : MvPolynomial (Fin M) ℂ,
      ∀ w ∈ univ.pi (fun a ↦ closedBall (0 : ℂ) (r a)), ‖eval w Q - F w‖ < ε := by
  let R : Fin M → ℝ := fun a ↦ (r a + s a) / 2
  have hrR (a : Fin M) : r a < R a := by dsimp [R]; linarith [hrs a]
  have hRs (a : Fin M) : R a < s a := by dsimp [R]; linarith [hrs a]
  have hR_pos (a : Fin M) : 0 < R a := (hr a).trans (hrR a)
  have hsub : (univ.pi fun a ↦ closedBall (0 : ℂ) (R a)) ⊆ univ.pi fun a ↦ ball (0 : ℂ) (s a) :=
    pi_mono fun a _ ↦ closedBall_subset_ball (hRs a)
  have hF_closed : DifferentiableOn ℂ F (univ.pi fun a ↦ closedBall (0 : ℂ) (R a)) :=
    hF.mono hsub
  obtain ⟨B, hB⟩ :=
    (isCompact_univ_pi fun a ↦ isCompact_sphere (0 : ℂ) (R a)).exists_bound_of_continuousOn
      (hF_closed.continuousOn.mono (pi_mono fun _ _ ↦ sphere_subset_closedBall))
  have hsep : ∀ w ∈ univ.pi (fun a ↦ closedBall (0 : ℂ) (R a)), ∀ a,
      w a ∈ ball (0 : ℂ) (R a) →
        DifferentiableAt ℂ (fun t ↦ F (Function.update w a t)) (w a) := by
    intro w hw a _
    have hd_F : DifferentiableAt ℂ F (Function.update w a (w a)) := by
      simpa only [Function.update_eq_self] using hF.differentiableAt
        ((isOpen_set_pi finite_univ fun _ _ ↦ isOpen_ball).mem_nhds (hsub hw))
    have hupd : Differentiable ℂ (fun t : ℂ ↦ Function.update w a t) := by
      refine differentiable_pi.mpr fun b ↦ ?_
      by_cases hba : b = a
      · subst hba; simp only [Function.update_self]; fun_prop
      · simp only [Function.update_of_ne hba]; fun_prop
    exact hd_F.fun_comp' (w a) (hupd (w a))
  have hq_lt (a : Fin M) : ‖r a / R a‖ < 1 := by
    rw [Real.norm_of_nonneg (div_nonneg (hr a).le (hR_pos a).le), div_lt_one (hR_pos a)]
    exact hrR a
  let coeff (α : Fin M → ℕ) : ℂ :=
    (2 * Real.pi * I : ℂ)⁻¹ ^ M •
      ∯ ζ in T((0 : Fin M → ℂ), R), (∏ a, (ζ a - 0) ^ (α a + 1))⁻¹ • F ζ
  have hunif : TendstoUniformlyOn
      (fun A : Finset (Fin M → ℕ) ↦ fun w : Fin M → ℂ ↦ ∑ α ∈ A, (∏ a, w a ^ α a) • coeff α)
      (fun w ↦ F (0 + w)) atTop (univ.pi fun a ↦ closedBall (0 : ℂ) (r a)) := by
    refine (tendstoUniformlyOn_tsum
      ((TauCeti.hasSum_prod_geometric_of_norm_lt_one hq_lt).summable.mul_left B)
      fun α w hw ↦ ?_).congr_right fun w hw ↦ ?_
    · rw [norm_smul, norm_prod]
      refine (mul_le_mul (b := ∏ a, r a ^ α a)
        (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun a _ ↦ ?_)
        (TauCeti.norm_torusIntegral_cauchyCoeff_le hR_pos hB α) (norm_nonneg _)
        (Finset.prod_nonneg fun a _ ↦ pow_nonneg (hr a).le (α a))).trans_eq ?_
      · rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _)
          (by simpa only [mem_closedBall, dist_zero_right] using hw a trivial) _
      · rw [mul_left_comm, ← Finset.prod_mul_distrib]
        simp only [← mul_pow, div_eq_mul_inv]
    · exact (hF_closed.continuousOn.hasSum_torusIntegral_cauchyCoeff hsep fun a ↦ by
        have hw_le : ‖w a‖ ≤ r a := by
          simpa only [mem_closedBall, dist_zero_right] using hw a trivial
        exact hw_le.trans_lt (hrR a)).tsum_eq
  obtain ⟨A, hA⟩ := (Metric.tendstoUniformlyOn_iff.mp hunif ε hε).exists
  refine ⟨∑ α ∈ A, monomial (Finsupp.equivFunOnFinite.symm α) (coeff α), fun w hw ↦ ?_⟩
  have hdist := hA w hw
  rw [dist_comm, dist_eq_norm, zero_add] at hdist
  have heval :
      eval w (∑ α ∈ A, monomial (Finsupp.equivFunOnFinite.symm α) (coeff α)) =
        ∑ α ∈ A, (∏ a, w a ^ α a) • coeff α := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), smul_eq_mul, mul_comm]
    congr 1
  rwa [heval]

/-- **Classical Polynomial Oka--Weil Approximation Theorem.** Every holomorphic function on an
open neighbourhood `Ω` of a compact polynomially convex set `L ⊆ ℂⁿ` can be approximated
uniformly on `L` by complex polynomials in `MvPolynomial (Fin N) ℂ`. -/
theorem oka_weil_polynomial {N : ℕ} {L Ω : Set (Fin N → ℂ)}
    (hL : IsCompact L) (hLconv : TauCeti.IsPolynomiallyConvex L)
    (hΩ : IsOpen Ω) (hLΩ : L ⊆ Ω) {f : (Fin N → ℂ) → ℂ} (hf : DifferentiableOn ℂ f Ω)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ p : MvPolynomial (Fin N) ℂ, ∀ z ∈ L, ‖MvPolynomial.eval z p - f z‖ < ε := by
  rcases L.eq_empty_or_nonempty with rfl | hLne
  · exact ⟨0, by simp⟩
  obtain ⟨R, s, hR, _, hLs, hsΩ⟩ :=
    hLconv.exists_polynomialPolyhedron_subset_of_nonempty hL hLne hΩ hLΩ
  let m := s.card
  let e := s.equivFin
  let q : Fin m → MvPolynomial (Fin N) ℂ := fun j ↦ (e.symm j).1
  have hLs' : L ⊆ ball 0 R ∩ ⋂ j : Fin m, {z | ‖eval z (q j)‖ < 1} := fun z hz ↦
    ⟨(hLs hz).1, mem_iInter.mpr fun j ↦ mem_iInter₂.mp (hLs hz).2 (q j) (e.symm j).2⟩
  have hPΩ' : closedBall 0 R ∩ ⋂ j : Fin m, {z | ‖eval z (q j)‖ ≤ 1} ⊆ Ω := by
    refine fun z ⟨hzR, hzq⟩ ↦ hsΩ (TauCeti.mem_polynomialPolyhedron_iff.mpr ⟨?_, fun p hp ↦ ?_⟩)
    · simpa [mem_closedBall, dist_zero_right] using hzR
    · have hpq : q (e ⟨p, hp⟩) = p := by simp [q]
      rw [← hpq]
      exact mem_iInter.mp hzq (e ⟨p, hp⟩)
  obtain ⟨F, R', ρ', hR'_pos, hρ'_pos, hLs'', hF_diff, hF_eq⟩ :=
    exists_holomorphic_extension_of_polynomialPolyhedron hR q hL hLs' hΩ hPΩ' hf
  obtain ⟨z₀, hz₀L, hz₀max⟩ := hL.exists_isMaxOn hLne continuous_norm.continuousOn
  have hz₀R' : ‖z₀‖ < R' := by simpa [mem_ball, dist_zero_right] using (hLs'' hz₀L).1
  let r_coord := (‖z₀‖ + R') / 2
  have hr_coord_pos : 0 < r_coord := by positivity
  have hr_coord_lt : r_coord < R' := by dsimp [r_coord]; linarith
  have hqmax (j : Fin m) : ∃ rj : ℝ, 0 < rj ∧ rj < ρ' ∧ ∀ z ∈ L, ‖eval z (q j)‖ ≤ rj := by
    obtain ⟨zj, hzjL, hzjmax⟩ := hL.exists_isMaxOn hLne (continuous_eval (q j)).norm.continuousOn
    have hzjρ : ‖eval zj (q j)‖ < ρ' := mem_iInter.mp (hLs'' hzjL).2 j
    refine ⟨(‖eval zj (q j)‖ + ρ') / 2, by positivity, by linarith, fun z hz ↦ ?_⟩
    have hle : ‖eval z (q j)‖ ≤ ‖eval zj (q j)‖ := hzjmax hz
    linarith
  choose r_poly hr_poly_pos hr_poly_lt hr_poly_bound using hqmax
  let r_in : Fin (N + m) → ℝ := Fin.addCases (fun _ ↦ r_coord) r_poly
  let r_full : Fin (N + m) → ℝ := Fin.addCases (fun _ ↦ R') (fun _ ↦ ρ')
  have hr_in_pos (a : Fin (N + m)) : 0 < r_in a := by
    refine Fin.addCases (motive := fun a ↦ 0 < r_in a) (fun _ ↦ ?_) (fun j ↦ ?_) a
    · simp [r_in, hr_coord_pos]
    · simp [r_in, hr_poly_pos j]
  have hr_in_lt (a : Fin (N + m)) : r_in a < r_full a := by
    refine Fin.addCases (motive := fun a ↦ r_in a < r_full a) (fun _ ↦ ?_) (fun j ↦ ?_) a
    · simp [r_in, r_full, hr_coord_lt]
    · simp [r_in, r_full, hr_poly_lt j]
  obtain ⟨Q, hQ⟩ :=
    exists_mvPolynomial_approx_on_closedBall hr_in_pos hr_in_lt hF_diff hε
  let subst : Fin (N + m) → MvPolynomial (Fin N) ℂ := Fin.addCases X q
  refine ⟨MvPolynomial.aeval subst Q, fun z hz ↦ ?_⟩
  let Φz : Fin (N + m) → ℂ := Fin.addCases z (fun j ↦ eval z (q j))
  have heval_subst : eval z (MvPolynomial.aeval subst Q) = eval Φz Q := by
    clear hQ
    induction Q using MvPolynomial.induction_on with
    | C c => simp
    | add p₁ p₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
    | mul_X p a ih =>
      simp only [map_mul, aeval_X, eval_X, ih]
      congr 1
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) a <;> simp [subst, Φz]
  have hΦz_mem : Φz ∈ univ.pi fun a : Fin (N + m) ↦ closedBall (0 : ℂ) (r_in a) := by
    intro a _
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) a
    · simp only [Φz, r_in, Fin.addCases_left, mem_closedBall, dist_zero_right]
      have hzi : ‖z i‖ ≤ ‖z‖ := norm_le_pi_norm z i
      have hz_le : ‖z‖ ≤ ‖z₀‖ := hz₀max hz
      have hle_r : ‖z₀‖ ≤ r_coord := by dsimp [r_coord]; linarith
      exact hzi.trans (hz_le.trans hle_r)
    · simp only [Φz, r_in, Fin.addCases_right, mem_closedBall, dist_zero_right]
      exact hr_poly_bound j z hz
  rw [heval_subst, ← hF_eq z hz]
  exact hQ Φz hΦz_mem

end OkaWeilPolynomial

/-! ### Classical Rational Oka--Weil Approximation Theorem -/

section OkaWeilRational

/-- **Classical Rational Oka--Weil Approximation Theorem.** Every holomorphic function on an
open neighbourhood `Ω` of a compact rationally convex set `L ⊆ ℂⁿ` can be approximated
uniformly on `L` by rational quotients `P / Q` of complex polynomials with `Q` nonvanishing on
`L`. -/
theorem oka_weil_rational {N : ℕ} {L Ω : Set (Fin N → ℂ)}
    (hL : IsCompact L) (hLrat : IsRationallyConvex L)
    (hΩ : IsOpen Ω) (hLΩ : L ⊆ Ω) {f : (Fin N → ℂ) → ℂ} (hf : DifferentiableOn ℂ f Ω)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ P Q : MvPolynomial (Fin N) ℂ,
      (∀ z ∈ L, MvPolynomial.eval z Q ≠ 0) ∧
      ∀ z ∈ L, ‖MvPolynomial.eval z P / MvPolynomial.eval z Q - f z‖ < ε := by
  rcases L.eq_empty_or_nonempty with rfl | hLne
  · exact ⟨0, 1, by simp, by simp⟩
  obtain ⟨R₀, hR₀⟩ := hL.isBounded.subset_ball 0
  set R : ℝ := max R₀ 1
  have hR : 0 < R := zero_lt_one.trans_le (le_max_right _ _)
  have hLR : L ⊆ ball 0 R := hR₀.trans (ball_subset_ball (le_max_left _ _))
  let Sep := {q : MvPolynomial (Fin N) ℂ // ∀ w ∈ L, 1 ≤ ‖eval w q‖}
  have hsep_exists : ∀ ζ ∈ closedBall (0 : Fin N → ℂ) R \ Ω, ∃ q : Sep, ‖eval ζ q.1‖ < 1 := by
    rintro ζ ⟨_, hζΩ⟩
    have hζ_hull : ζ ∉ algRationalHull ⊤ L := by
      have hL_eq : algRationalHull ⊤ L = L := hLrat
      rw [hL_eq]
      exact fun h ↦ hζΩ (hLΩ h)
    obtain ⟨p₀, _, hp₀ζ, hp₀L⟩ := notMem_algRationalHull_iff.mp hζ_hull
    obtain ⟨w₀, hw₀L, hw₀min⟩ := hL.exists_isMinOn hLne (continuous_eval p₀).norm.continuousOn
    set δ : ℝ := ‖eval w₀ p₀‖
    have hδ : 0 < δ := norm_pos_iff.mpr (hp₀L w₀ hw₀L)
    refine ⟨⟨C ((δ⁻¹ : ℝ) : ℂ) * p₀, fun w hw ↦ ?_⟩, by simp [hp₀ζ]⟩
    rw [map_mul, eval_C, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hδ.le)]
    calc 1 = δ⁻¹ * δ := (inv_mul_cancel₀ hδ.ne').symm
      _ ≤ δ⁻¹ * ‖eval w p₀‖ := mul_le_mul_of_nonneg_left (hw₀min hw) (inv_nonneg.mpr hδ.le)
  obtain ⟨t, ht⟩ := ((isCompact_closedBall (0 : Fin N → ℂ) R).diff hΩ).elim_finite_subcover
    (fun q : Sep ↦ {w | ‖eval w q.1‖ < 1})
    (fun q ↦ isOpen_lt (continuous_eval q.1).norm continuous_const)
    (fun ζ hζ ↦ mem_iUnion.mpr (hsep_exists ζ hζ))
  let m := t.card
  let e := t.equivFin
  let q : Fin m → MvPolynomial (Fin N) ℂ := fun j ↦ (e.symm j).1.1
  have hq_ge (j : Fin m) (w : Fin N → ℂ) (hw : w ∈ L) : 1 ≤ ‖eval w (q j)‖ :=
    (e.symm j).1.2 w hw
  have hq_ne (j : Fin m) (w : Fin N → ℂ) (hw : w ∈ L) : eval w (q j) ≠ 0 :=
    norm_pos_iff.mp (zero_lt_one.trans_le (hq_ge j w hw))
  have hq_cover : ∀ ζ ∈ closedBall (0 : Fin N → ℂ) R \ Ω, ∃ j : Fin m, ‖eval ζ (q j)‖ < 1 := by
    intro ζ hζ
    obtain ⟨s₀, hs₀t, hζs₀⟩ := mem_iUnion₂.mp (ht hζ)
    exact ⟨e ⟨s₀, hs₀t⟩, by simpa [q] using hζs₀⟩
  let Φ : (Fin N → ℂ) → (Fin (N + m) → ℂ) := fun z ↦
    Fin.addCases z (fun j : Fin m ↦ (eval z (q j))⁻¹)
  have hΦ_cont : ContinuousOn Φ {z | ∀ j : Fin m, eval z (q j) ≠ 0} := by
    refine continuousOn_pi.mpr fun a ↦ Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) a
    · simp only [Φ, Fin.addCases_left]; exact (continuous_apply i).continuousOn
    · simp only [Φ, Fin.addCases_right]
      exact (continuous_eval (q j)).continuousOn.inv₀ fun z hz ↦ hz j
  have hΦL_cpt : IsCompact (Φ '' L) :=
    hL.image_of_continuousOn (hΦ_cont.mono fun z hz j ↦ hq_ne j z hz)
  set M_rad : ℝ := max R 1
  have hM_rad : 0 < M_rad := zero_lt_one.trans_le (le_max_right _ _)
  have hΦL_ball : Φ '' L ⊆ closedBall (0 : Fin (N + m) → ℂ) M_rad := by
    rintro _ ⟨z, hz, rfl⟩
    rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hM_rad.le]
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_)
    · simp only [Φ, Fin.addCases_left]
      have hzR : ‖z‖ < R := by simpa [mem_ball, dist_zero_right] using hLR hz
      exact (norm_le_pi_norm z i).trans (hzR.le.trans (le_max_left _ _))
    · simp only [Φ, Fin.addCases_right, norm_inv]
      exact (inv_le_one_of_one_le₀ (hq_ge j z hz)).trans (le_max_right _ _)
  let K_hat : Set (Fin (N + m) → ℂ) := TauCeti.polynomialHull (Φ '' L)
  have hK_hat_cpt : IsCompact K_hat :=
    (isCompact_closedBall (0 : Fin (N + m) → ℂ) M_rad).of_isClosed_subset
      (TauCeti.isClosed_polynomialHull _) ((TauCeti.polynomialHull_mono hΦL_ball).trans
        (TauCeti.isPolynomiallyConvex_iff.mp
          (TauCeti.isPolynomiallyConvex_closedBall (0 : Fin (N + m) → ℂ) M_rad)))
  let proj : (Fin (N + m) → ℂ) → (Fin N → ℂ) := fun w i ↦ w (Fin.castAdd m i)
  have hproj_holo : Differentiable ℂ proj := differentiable_pi.mpr fun _ ↦ by fun_prop
  have hK_hat_Ω' : K_hat ⊆ proj ⁻¹' Ω := by
    intro w hw
    have hwR : proj w ∈ closedBall (0 : Fin N → ℂ) R := by
      rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR.le]
      intro i
      have hbound : ∀ y ∈ Φ '' L, ‖eval y (X (Fin.castAdd m i))‖ ≤ R := by
        rintro _ ⟨x, hx, rfl⟩
        simp only [eval_X, Φ, Fin.addCases_left]
        have hxR : ‖x‖ < R := by simpa [mem_ball, dist_zero_right] using hLR hx
        exact (norm_le_pi_norm x i).trans hxR.le
      simpa [proj] using TauCeti.mem_polynomialHull_iff.mp hw (X (Fin.castAdd m i)) R hbound
    have hw_ge (j : Fin m) : 1 ≤ ‖eval (proj w) (q j)‖ := by
      have hζ_le : ‖w (Fin.natAdd N j)‖ ≤ 1 := by
        have hbound : ∀ y ∈ Φ '' L, ‖eval y (X (Fin.natAdd N j))‖ ≤ 1 := by
          rintro _ ⟨x, hx, rfl⟩
          simp only [eval_X, Φ, Fin.addCases_right, norm_inv]
          exact inv_le_one_of_one_le₀ (hq_ge j x hx)
        simpa using TauCeti.mem_polynomialHull_iff.mp hw (X (Fin.natAdd N j)) 1 hbound
      let Rj : MvPolynomial (Fin (N + m)) ℂ :=
        1 - MvPolynomial.rename (Fin.castAdd m) (q j) * X (Fin.natAdd N j)
      have hRj_zero : eval w Rj = 0 := by
        have hbound : ∀ y ∈ Φ '' L, ‖eval y Rj‖ ≤ 0 := by
          rintro _ ⟨x, hx, rfl⟩
          have hΦ_proj : Φ x ∘ Fin.castAdd m = x := funext fun i ↦ by simp [Φ]
          have hren : eval (Φ x) (MvPolynomial.rename (Fin.castAdd m) (q j)) = eval x (q j) := by
            rw [eval_rename, hΦ_proj]
          simp only [Rj, map_sub, map_one, map_mul, hren, eval_X, Φ, Fin.addCases_right,
            mul_inv_cancel₀ (hq_ne j x hx), sub_self, norm_zero, le_rfl]
        exact norm_le_zero_iff.mp (TauCeti.mem_polynomialHull_iff.mp hw Rj 0 hbound)
      have hren_w : eval w (MvPolynomial.rename (Fin.castAdd m) (q j)) = eval (proj w) (q j) := by
        rw [eval_rename]; rfl
      have hprod1 : eval (proj w) (q j) * w (Fin.natAdd N j) = 1 :=
        (sub_eq_zero.mp (by simpa [Rj, hren_w] using hRj_zero)).symm
      have hnorm_prod : ‖eval (proj w) (q j)‖ * ‖w (Fin.natAdd N j)‖ = 1 := by
        rw [← norm_mul, hprod1, norm_one]
      have hnonneg : 0 ≤ ‖eval (proj w) (q j)‖ := norm_nonneg _
      nlinarith
    by_contra hwΩ'
    obtain ⟨j, hj⟩ := hq_cover (proj w) ⟨hwR, hwΩ'⟩
    linarith [hw_ge j]
  obtain ⟨P_tilde, hP_tilde⟩ :=
    oka_weil_polynomial hK_hat_cpt (TauCeti.isPolynomiallyConvex_polynomialHull (Φ '' L))
      (hΩ.preimage hproj_holo.continuous) hK_hat_Ω'
      (hf.comp hproj_holo.differentiableOn fun _ hw ↦ hw) hε
  let D : ℕ := P_tilde.totalDegree
  let Q : MvPolynomial (Fin N) ℂ := (∏ j : Fin m, q j) ^ D
  let term : (Fin (N + m) →₀ ℕ) → MvPolynomial (Fin N) ℂ := fun α ↦
    C (P_tilde.coeff α) * (∏ i : Fin N, X i ^ α (Fin.castAdd m i)) *
      (∏ j : Fin m, q j ^ (D - α (Fin.natAdd N j)))
  let P : MvPolynomial (Fin N) ℂ := ∑ α ∈ P_tilde.support, term α
  have hQ_ne_of_mem : ∀ z ∈ L, eval z Q ≠ 0 := fun z hz ↦ by
    simp only [Q, map_pow, map_prod]
    exact pow_ne_zero D (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hq_ne j z hz)
  refine ⟨P, Q, hQ_ne_of_mem, fun z hz ↦ ?_⟩
  have hPQ : eval z P = eval z Q * eval (Φ z) P_tilde := by
    rw [MvPolynomial.eval_eq' (Φ z) P_tilde, Finset.mul_sum]
    simp only [P, map_sum]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    have hdeg_le (j : Fin m) : α (Fin.natAdd N j) ≤ D := by
      by_cases h0 : α (Fin.natAdd N j) = 0
      · simp [h0]
      · exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
          (Finsupp.mem_support_iff.mpr h0)).trans (MvPolynomial.le_totalDegree hα)
    have hprod_split : (∏ a : Fin (N + m), Φ z a ^ α a) =
        (∏ i : Fin N, z i ^ α (Fin.castAdd m i)) *
          (∏ j : Fin m, ((eval z (q j))⁻¹) ^ α (Fin.natAdd N j)) := by
      rw [Fin.prod_univ_add]; simp [Φ]
    have hprod_cancel : (∏ j : Fin m, eval z (q j) ^ D) *
        (∏ j : Fin m, ((eval z (q j))⁻¹) ^ α (Fin.natAdd N j)) =
          ∏ j : Fin m, eval z (q j) ^ (D - α (Fin.natAdd N j)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hpow_sub : eval z (q j) ^ (D - α (Fin.natAdd N j)) * eval z (q j) ^ α (Fin.natAdd N j) =
          eval z (q j) ^ D := by rw [← pow_add, Nat.sub_add_cancel (hdeg_le j)]
      rw [← hpow_sub, inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (hq_ne j z hz)), mul_one]
    simp only [term, Q, map_mul, map_pow, map_prod, eval_C, eval_X, hprod_split]
    rw [← hprod_cancel, Finset.prod_pow]
    ring
  rw [hPQ, mul_div_cancel_left₀ _ (hQ_ne_of_mem z hz)]
  have hproj_Φz : proj (Φ z) = z := funext fun i ↦ by simp [proj, Φ]
  simpa [hproj_Φz] using hP_tilde (Φ z) (TauCeti.subset_polynomialHull (Φ '' L) ⟨z, hz, rfl⟩)

end OkaWeilRational
end Papers.arxiv_2610_21181

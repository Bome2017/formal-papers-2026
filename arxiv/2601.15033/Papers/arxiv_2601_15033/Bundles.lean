/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fernando De Terán, Froilán M. Dopico,
   "Generic real Jordan canonical forms", arXiv:2601.15033, https://arxiv.org/abs/2601.15033.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_15033.Defs

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Real Similarity Bundles and Generic Real Jordan Canonical Forms

Formalizes the structural bundle theory from Section 2 and the spectral
and codimension properties of generic real Jordan canonical forms from Section 3 of De Terán and
Dopico, *Generic real Jordan canonical forms*
(`arXiv:2601.15033`).

1. **Existence and fixed-structure characterization of real bundles**:
   `exists_groupedRJCFMatrix`, `mem_realBundle_self`, `mem_realBundle_iff_fixed`, and
   `mem_realBundle_of_mem_genericRJCFMatrix` (without distinctness assumptions on seeds).
2. **Generic bundles and simple spectrum**:
   `mem_realBundle_genericRJCFMatrix_iff`, `realBundle_genericRJCFMatrix_eq`, the eigenvalue
   counts `charpoly_roots_card_of_mem_realBundle_generic`,
   `distinctRealEigCount_of_mem_realBundle_generic`,
   `distinctConjPairCount_of_mem_realBundle_generic`,
   `nodup_roots_charpoly_map_complex_of_mem_realBundle_generic`, and the converse
   `exists_genericRJCFMatrix_of_nodup`.
3. **Centralizer splitting and bundle codimension**:
   `finrank_centralizerSubspace_realModalBlock`, `finrank_centralizerSubspace_diagonal_fin_one`,
   `centralizerSubspace_genericRJCFMatrix_equiv`, `orbitCodim_genericRJCFMatrix`,
   `bundleCodim_genericRJCFMatrix`, and `bundleCodim_eq_zero_of_mem_realBundle_generic`.

## Main declarations

* `Papers.arxiv_2601_15033.exists_groupedRJCFMatrix`
* `Papers.arxiv_2601_15033.mem_realBundle_self`
* `Papers.arxiv_2601_15033.mem_realBundle_iff_fixed`
* `Papers.arxiv_2601_15033.mem_realBundle_of_mem_genericRJCFMatrix`
* `Papers.arxiv_2601_15033.mem_realBundle_genericRJCFMatrix_iff`
* `Papers.arxiv_2601_15033.realBundle_genericRJCFMatrix_eq`
* `Papers.arxiv_2601_15033.exists_genericRJCFMatrix_of_nodup`
* `Papers.arxiv_2601_15033.centralizerSubspace_genericRJCFMatrix_equiv`
* `Papers.arxiv_2601_15033.orbitCodim_genericRJCFMatrix`
* `Papers.arxiv_2601_15033.bundleCodim_genericRJCFMatrix`
* `Papers.arxiv_2601_15033.bundleCodim_eq_zero_of_mem_realBundle_generic`
-/

public section

noncomputable section

open Finset Polynomial

namespace Papers.arxiv_2601_15033

/-! ### 1. Grouping Real Jordan Blocks and Fixed-Structure Real Bundles -/

section GroupedBundles

private lemma sum_ones_add_two_ones (n t : ℕ) (ht : 2 * t ≤ n) :
    (∑ _ : Fin (n - 2 * t), 1) + (∑ _ : Fin t, 2 * 1) = n := by
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  omega

private def equiv_fin_sigma_fin_one (m : ℕ) : Fin (∑ _ : Fin m, 1) ≃ Fin m :=
  finSigmaFinEquiv.symm.trans
    { toFun := Sigma.fst
      invFun := fun i ↦ ⟨i, 0⟩
      left_inv := fun ⟨_, j⟩ ↦ by fin_cases j; rfl
      right_inv := fun _ ↦ rfl }

private lemma isSimilar_genericRJCFMatrix_realJordanNormalMatrix {n t : ℕ} (ht : 2 * t ≤ n)
    (a b : Fin t → ℝ) (c : Fin (n - 2 * t) → ℝ) :
    Matrix.IsSimilar (genericRJCFMatrix ht a b c)
      (Matrix.realJordanNormalMatrix (fun _ : Fin (n - 2 * t) ↦ 1) c
        (fun _ : Fin t ↦ 1) a b (sum_ones_add_two_ones n t ht)) := by
  have h1 := isSimilar_genericRJCFMatrix_groupedRJCFMatrix ht a b c
  have h2 := isSimilar_groupedRJCFMatrix_realJordanNormalMatrix
    (fun _ : Fin t ↦ 1) (fun _ _ ↦ 1) a b
    (fun _ : Fin (n - 2 * t) ↦ 1) (fun _ _ ↦ 1) c (genericRJCFMatrix_sum_eq ht)
  have hsum_flat : (∑ _ : Fin (∑ _ : Fin (n - 2 * t), 1), 1) +
      (∑ _ : Fin (∑ _ : Fin t, 1), 2 * 1) = n := by simp [mul_comm]; omega
  have h3 := Matrix.isSimilar_realJordanNormalMatrix_equiv
    (r₁ := fun _ ↦ 1) (lam₁ := fun u ↦ c (finSigmaFinEquiv.symm u).1)
    (s₁ := fun _ ↦ 1) (α₁ := fun v ↦ a (finSigmaFinEquiv.symm v).1)
    (β₁ := fun v ↦ b (finSigmaFinEquiv.symm v).1)
    (r₂ := fun _ ↦ 1) (lam₂ := c) (s₂ := fun _ ↦ 1) (α₂ := a) (β₂ := b)
    hsum_flat (sum_ones_add_two_ones n t ht)
    (equiv_fin_sigma_fin_one (n - 2 * t)) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (equiv_fin_sigma_fin_one t) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
  exact h1.trans (h2.trans h3)

private lemma groupedRJCF_flat_sum {r s n : ℕ} (d : Fin r → ℕ) (ℓ : ∀ i, Fin (d i) → ℕ)
    (e : Fin s → ℕ) (k : ∀ i, Fin (e i) → ℕ)
    (hsum : (∑ i, ∑ j, 2 * ℓ i j) + (∑ i, ∑ j, k i j) = n) :
    (∑ u, k (finSigmaFinEquiv.symm u).1 (finSigmaFinEquiv.symm u).2) +
      (∑ v, 2 * ℓ (finSigmaFinEquiv.symm v).1 (finSigmaFinEquiv.symm v).2) = n := by
  have h1 : (∑ u, k (finSigmaFinEquiv.symm u).1 (finSigmaFinEquiv.symm u).2) =
      ∑ i, ∑ j, k i j := by
    rw [Equiv.sum_comp finSigmaFinEquiv.symm (fun p : Σ i, Fin (e i) ↦ k p.1 p.2),
      Fintype.sum_sigma]
  have h2 : (∑ v, 2 * ℓ (finSigmaFinEquiv.symm v).1 (finSigmaFinEquiv.symm v).2) =
      ∑ i, ∑ j, 2 * ℓ i j := by
    rw [Equiv.sum_comp finSigmaFinEquiv.symm (fun p : Σ i, Fin (d i) ↦ 2 * ℓ p.1 p.2),
      Fintype.sum_sigma]
  omega

private lemma group_fin_fibers {α : Type*} {m : ℕ} (f : Fin m → α) :
    ∃ (p : ℕ) (g : Fin p → α) (d : Fin p → ℕ) (e : (Σ i, Fin (d i)) ≃ Fin m),
      Function.Injective g ∧ (∀ i, 0 < d i) ∧ (∀ i j, f (e ⟨i, j⟩) = g i) := by
  classical
  let S : Finset α := Finset.univ.image f
  let eq_S : S ≃ Fin S.card := S.equivFin
  let g : Fin S.card → α := fun i ↦ (eq_S.symm i).1
  let fib : Fin S.card → Finset (Fin m) := fun i ↦ Finset.univ.filter (fun u ↦ f u = g i)
  let eq_fib : ∀ i, fib i ≃ Fin (fib i).card := fun i ↦ (fib i).equivFin
  have hg_inj : Function.Injective g := Subtype.val_injective.comp eq_S.symm.injective
  have hd_pos : ∀ i, 0 < (fib i).card := fun i ↦ by
    obtain ⟨u, _, hu⟩ := Finset.mem_image.mp (eq_S.symm i).2
    exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩⟩
  let e : (Σ i : Fin S.card, Fin (fib i).card) ≃ Fin m :=
    { toFun := fun ⟨i, j⟩ ↦ ((eq_fib i).symm j).1
      invFun := fun u ↦
        let img : S := ⟨f u, Finset.mem_image_of_mem f (Finset.mem_univ u)⟩
        ⟨eq_S img, eq_fib (eq_S img) ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u,
          (congrArg Subtype.val (eq_S.symm_apply_apply img)).symm⟩⟩⟩
      left_inv := fun ⟨i, j⟩ ↦ by
        let u := ((eq_fib i).symm j).1
        have hf : f u = g i := (Finset.mem_filter.mp ((eq_fib i).symm j).2).2
        have hi : eq_S ⟨f u, Finset.mem_image_of_mem f (Finset.mem_univ u)⟩ = i :=
          eq_S.symm.injective (Subtype.ext ((congrArg Subtype.val
            (eq_S.symm_apply_apply _)).trans hf))
        have aux : ∀ i' : Fin S.card, i' = i → ∀ hu' : u ∈ fib i',
            (⟨i', eq_fib i' ⟨u, hu'⟩⟩ : Σ q, Fin (fib q).card) = ⟨i, j⟩ := by
          rintro i' rfl hu'; congr 1
          have hsub : (⟨u, hu'⟩ : fib i') = (eq_fib i').symm j := Subtype.ext rfl
          rw [hsub, Equiv.apply_symm_apply]
        exact aux _ hi _
      right_inv := fun u ↦ congrArg Subtype.val ((eq_fib _).symm_apply_apply _) }
  exact ⟨S.card, g, fun i ↦ (fib i).card, e, hg_inj, hd_pos,
    fun i j ↦ (Finset.mem_filter.mp ((eq_fib i).symm j).2).2⟩

private lemma group_realJordanNormalMatrix {p_r p_c n : ℕ}
    (r₀ : Fin p_r → ℕ) (lam : Fin p_r → ℝ) (s₀ : Fin p_c → ℕ) (α β : Fin p_c → ℝ)
    (hsum₀ : (∑ i, r₀ i) + (∑ j, 2 * s₀ j) = n)
    (hr₀ : ∀ i, 0 < r₀ i) (hs₀ : ∀ j, 0 < s₀ j) (hβ₀ : ∀ j, 0 < β j) :
    ∃ (r s : ℕ) (d : Fin r → ℕ) (ℓ : ∀ i, Fin (d i) → ℕ)
      (e : Fin s → ℕ) (k : ∀ i, Fin (e i) → ℕ)
      (hsum : (∑ i, ∑ j, 2 * ℓ i j) + (∑ i, ∑ j, k i j) = n)
      (a b : Fin r → ℝ) (c : Fin s → ℝ)
      (e_r : (Σ i, Fin (e i)) ≃ Fin p_r) (e_c : (Σ i, Fin (d i)) ≃ Fin p_c),
      (∀ i, 0 < d i) ∧ (∀ i j, 0 < ℓ i j) ∧ (∀ i, 0 < e i) ∧ (∀ i j, 0 < k i j) ∧
      (∀ i, 0 < b i) ∧ Function.Injective (fun i ↦ (a i, b i)) ∧ Function.Injective c ∧
      (∀ i j, k i j = r₀ (e_r ⟨i, j⟩)) ∧ (∀ i j, c i = lam (e_r ⟨i, j⟩)) ∧
      (∀ i j, ℓ i j = s₀ (e_c ⟨i, j⟩)) ∧ (∀ i j, a i = α (e_c ⟨i, j⟩)) ∧
      (∀ i j, b i = β (e_c ⟨i, j⟩)) ∧
      Matrix.IsSimilar (Matrix.realJordanNormalMatrix r₀ lam s₀ α β hsum₀)
        (groupedRJCFMatrix d ℓ a b e k c hsum) := by
  classical
  obtain ⟨s, c, e, e_r, hc_inj, he_pos, hcr⟩ := group_fin_fibers lam
  obtain ⟨r, ab, d, e_c, hab_inj_p, hd_pos, habc⟩ := group_fin_fibers (fun j ↦ (α j, β j))
  let a : Fin r → ℝ := fun i ↦ (ab i).1
  let b : Fin r → ℝ := fun i ↦ (ab i).2
  let k : ∀ i, Fin (e i) → ℕ := fun i j ↦ r₀ (e_r ⟨i, j⟩)
  let ℓ : ∀ i, Fin (d i) → ℕ := fun i j ↦ s₀ (e_c ⟨i, j⟩)
  have hb_pos : ∀ i, 0 < b i := fun i ↦ by
    have hb_eq : b i = β (e_c ⟨i, ⟨0, hd_pos i⟩⟩) :=
      (congrArg Prod.snd (habc i ⟨0, hd_pos i⟩)).symm
    rw [hb_eq]; exact hβ₀ _
  have hr_sum : (∑ i, ∑ j, k i j) = ∑ i, r₀ i := by
    rw [← Fintype.sum_sigma (f := fun p : Σ i, Fin (e i) ↦ k p.1 p.2), ← e_r.sum_comp]
  have hc_sum : (∑ i, ∑ j, 2 * ℓ i j) = ∑ j, 2 * s₀ j := by
    rw [← Fintype.sum_sigma (f := fun p : Σ i, Fin (d i) ↦ 2 * ℓ p.1 p.2), ← e_c.sum_comp]
  have hsum : (∑ i, ∑ j, 2 * ℓ i j) + (∑ i, ∑ j, k i j) = n := by omega
  have hflat := isSimilar_groupedRJCFMatrix_realJordanNormalMatrix d ℓ a b e k c hsum
  have hperm := Matrix.isSimilar_realJordanNormalMatrix_equiv
    (r₁ := fun u ↦ k (finSigmaFinEquiv.symm u).1 (finSigmaFinEquiv.symm u).2)
    (lam₁ := fun u ↦ c (finSigmaFinEquiv.symm u).1)
    (s₁ := fun v ↦ ℓ (finSigmaFinEquiv.symm v).1 (finSigmaFinEquiv.symm v).2)
    (α₁ := fun v ↦ a (finSigmaFinEquiv.symm v).1) (β₁ := fun v ↦ b (finSigmaFinEquiv.symm v).1)
    (r₂ := r₀) (lam₂ := lam) (s₂ := s₀) (α₂ := α) (β₂ := β)
    (groupedRJCF_flat_sum d ℓ e k hsum) hsum₀ (finSigmaFinEquiv.symm.trans e_r)
    (fun _ ↦ rfl) (fun u ↦ hcr _ _) (finSigmaFinEquiv.symm.trans e_c) (fun _ ↦ rfl)
    (fun v ↦ congrArg Prod.fst (habc _ _)) (fun v ↦ congrArg Prod.snd (habc _ _))
  exact ⟨r, s, d, ℓ, e, k, hsum, a, b, c, e_r, e_c, hd_pos, fun _ _ ↦ hs₀ _, he_pos,
    fun _ _ ↦ hr₀ _, hb_pos, hab_inj_p, hc_inj, fun _ _ ↦ rfl, fun i j ↦ (hcr i j).symm,
    fun _ _ ↦ rfl, fun i j ↦ (congrArg Prod.fst (habc i j)).symm,
    fun i j ↦ (congrArg Prod.snd (habc i j)).symm, hperm.symm.trans hflat.symm⟩

/-- Every real square matrix lies in the real similarity orbit of a grouped real Jordan
canonical form with distinct eigenvalues and positive block sizes and imaginary parts. -/
theorem exists_groupedRJCFMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ∃ (r s : ℕ) (d : Fin r → ℕ) (ℓ : ∀ i, Fin (d i) → ℕ)
      (e : Fin s → ℕ) (k : ∀ i, Fin (e i) → ℕ)
      (hsum : (∑ i, ∑ j, 2 * ℓ i j) + (∑ i, ∑ j, k i j) = n)
      (a b : Fin r → ℝ) (c : Fin s → ℝ),
      (∀ i, 0 < d i) ∧ (∀ i j, 0 < ℓ i j) ∧ (∀ i, 0 < e i) ∧ (∀ i j, 0 < k i j) ∧
      (∀ i, 0 < b i) ∧ Function.Injective (fun i ↦ (a i, b i)) ∧ Function.Injective c ∧
      A ∈ realOrbit (groupedRJCFMatrix d ℓ a b e k c hsum) := by
  obtain ⟨p_r, p_c, r₀, lam, s₀, α, β, hsum₀, hr₀, hs₀, hβ₀, hsim⟩ :=
    Matrix.exists_isSimilar_realJordanNormalMatrix A
  obtain ⟨r, s, d, ℓ, e, k, hsum, a, b, c, _, _,
      hd, hℓ, he, hk, hb, hab, hc, _, _, _, _, _, hgrp⟩ :=
    group_realJordanNormalMatrix r₀ lam s₀ α β hsum₀ hr₀ hs₀ hβ₀
  exact ⟨r, s, d, ℓ, e, k, hsum, a, b, c, hd, hℓ, he, hk, hb, hab, hc,
    (mem_realOrbit_iff _ _).mpr (hsim.trans hgrp).symm⟩

/-- Every real square matrix lies in its own real similarity bundle. -/
theorem mem_realBundle_self {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : A ∈ realBundle A := by
  obtain ⟨r, s, d, ℓ, e, k, hsum, a, b, c, hd, hℓ, he, hk, hb, hab, hc, hA⟩ :=
    exists_groupedRJCFMatrix A
  rw [mem_realBundle_iff]
  exact ⟨r, s, d, ℓ, e, k, hsum, a, b, c, a, b, c,
    hd, hℓ, he, hk, hb, hab, hc, hA, hb, hab, hc, hA⟩

private lemma fiber_equiv_fst {α : Type*} {s s' : ℕ} {e : Fin s → ℕ} {e' : Fin s' → ℕ}
    (E : (Σ i : Fin s, Fin (e i)) ≃ (Σ i' : Fin s', Fin (e' i')))
    (he : ∀ i, 0 < e i) (he' : ∀ i', 0 < e' i')
    {f : Fin s → α} {f' : Fin s' → α} (hf : Function.Injective f) (hf' : Function.Injective f')
    (h_eq : ∀ p, f' (E p).1 = f p.1) :
    ∃ φ : Fin s ≃ Fin s', ∀ i j, (E ⟨i, j⟩).1 = φ i := by
  have h_symm : ∀ p', f (E.symm p').1 = f' p'.1 := fun p' ↦ by
    have h := h_eq (E.symm p'); rw [E.apply_symm_apply] at h; exact h.symm
  let φ : Fin s ≃ Fin s' :=
    { toFun := fun i ↦ (E ⟨i, ⟨0, he i⟩⟩).1
      invFun := fun i' ↦ (E.symm ⟨i', ⟨0, he' i'⟩⟩).1
      left_inv := fun i ↦ hf ((h_symm _).trans (h_eq _))
      right_inv := fun i' ↦ hf' ((h_eq _).trans (h_symm _)) }
  exact ⟨φ, fun i j ↦ hf' ((h_eq ⟨i, j⟩).trans (h_eq ⟨i, ⟨0, he i⟩⟩).symm)⟩

/-- Characterization of membership in `realBundle A` relative to any fixed valid grouped RJCF
representation of `A`. -/
theorem mem_realBundle_iff_fixed {n r s : ℕ}
    {d : Fin r → ℕ} {ℓ : ∀ i, Fin (d i) → ℕ}
    {e : Fin s → ℕ} {k : ∀ i, Fin (e i) → ℕ}
    {hsum : (∑ i, ∑ j, 2 * ℓ i j) + (∑ i, ∑ j, k i j) = n}
    {a_tilde b_tilde : Fin r → ℝ} {c_tilde : Fin s → ℝ}
    (hd : ∀ i, 0 < d i) (hℓ : ∀ i j, 0 < ℓ i j)
    (he : ∀ i, 0 < e i) (hk : ∀ i j, 0 < k i j)
    (hb_tilde : ∀ i, 0 < b_tilde i)
    (hab_tilde : Function.Injective (fun i ↦ (a_tilde i, b_tilde i)))
    (hc_tilde : Function.Injective c_tilde)
    {A M : Matrix (Fin n) (Fin n) ℝ}
    (hA : A ∈ realOrbit (groupedRJCFMatrix d ℓ a_tilde b_tilde e k c_tilde hsum)) :
    M ∈ realBundle A ↔
      ∃ (a b : Fin r → ℝ) (c : Fin s → ℝ),
        (∀ i, 0 < b i) ∧ Function.Injective (fun i ↦ (a i, b i)) ∧ Function.Injective c ∧
        M ∈ realOrbit (groupedRJCFMatrix d ℓ a b e k c hsum) := by
  constructor
  · intro hM
    rw [mem_realBundle_iff] at hM
    obtain ⟨r', s', d', ℓ', e', k', hsum', a_t', b_t', c_t', a', b', c',
      hd', hℓ', he', hk', hb_t', hab_t', hc_t', hA', hb', hab', hc', hM'⟩ := hM
    have hsimA : Matrix.IsSimilar (groupedRJCFMatrix d ℓ a_tilde b_tilde e k c_tilde hsum)
        (groupedRJCFMatrix d' ℓ' a_t' b_t' e' k' c_t' hsum') :=
      ((mem_realOrbit_iff _ _).mp hA).trans ((mem_realOrbit_iff _ _).mp hA').symm
    have hf1 := isSimilar_groupedRJCFMatrix_realJordanNormalMatrix
      d ℓ a_tilde b_tilde e k c_tilde hsum
    have hf2 := isSimilar_groupedRJCFMatrix_realJordanNormalMatrix
      d' ℓ' a_t' b_t' e' k' c_t' hsum'
    obtain ⟨⟨eq_r, heq_r⟩, ⟨eq_c, heq_c⟩⟩ :=
      (Matrix.isSimilar_realJordanNormalMatrix_iff_exists_equiv _ _
        (fun _ ↦ hk _ _) (fun _ ↦ hk' _ _) (fun _ ↦ hℓ _ _) (fun _ ↦ hℓ' _ _)
        (fun _ ↦ hb_tilde _) (fun _ ↦ hb_t' _)).mp (hf1.symm.trans (hsimA.trans hf2))
    let Er : (Σ i : Fin s, Fin (e i)) ≃ (Σ i' : Fin s', Fin (e' i')) :=
      finSigmaFinEquiv.trans (eq_r.trans finSigmaFinEquiv.symm)
    let Ec : (Σ i : Fin r, Fin (d i)) ≃ (Σ i' : Fin r', Fin (d' i')) :=
      finSigmaFinEquiv.trans (eq_c.trans finSigmaFinEquiv.symm)
    obtain ⟨φ_r, hEr_fst⟩ := fiber_equiv_fst Er he he' hc_tilde hc_t' fun p ↦ by
      simpa [Er] using (heq_r (finSigmaFinEquiv p)).2
    obtain ⟨φ_c, hEc_fst⟩ := fiber_equiv_fst Ec hd hd' hab_tilde hab_t' fun p ↦ by
      have h := (heq_c (finSigmaFinEquiv p)).2
      simp only [finSigmaFinEquiv.symm_apply_apply] at h
      exact Prod.ext h.1 h.2
    have hEr_app (u) : (finSigmaFinEquiv.symm (eq_r u)).1 = φ_r (finSigmaFinEquiv.symm u).1 := by
      simpa [Er] using hEr_fst (finSigmaFinEquiv.symm u).1 (finSigmaFinEquiv.symm u).2
    have hEc_app (v) : (finSigmaFinEquiv.symm (eq_c v)).1 = φ_c (finSigmaFinEquiv.symm v).1 := by
      simpa [Ec] using hEc_fst (finSigmaFinEquiv.symm v).1 (finSigmaFinEquiv.symm v).2
    let a : Fin r → ℝ := fun i ↦ a' (φ_c i)
    let b : Fin r → ℝ := fun i ↦ b' (φ_c i)
    let c : Fin s → ℝ := fun i ↦ c' (φ_r i)
    refine ⟨a, b, c, fun i ↦ hb' (φ_c i), hab'.comp φ_c.injective, hc'.comp φ_r.injective, ?_⟩
    have hf1_new := isSimilar_groupedRJCFMatrix_realJordanNormalMatrix d ℓ a b e k c hsum
    have hf2_new := isSimilar_groupedRJCFMatrix_realJordanNormalMatrix d' ℓ' a' b' e' k' c' hsum'
    have hsim_new := Matrix.isSimilar_realJordanNormalMatrix_equiv
      (r₁ := fun u ↦ k (finSigmaFinEquiv.symm u).1 (finSigmaFinEquiv.symm u).2)
      (lam₁ := fun u ↦ c (finSigmaFinEquiv.symm u).1)
      (s₁ := fun v ↦ ℓ (finSigmaFinEquiv.symm v).1 (finSigmaFinEquiv.symm v).2)
      (α₁ := fun v ↦ a (finSigmaFinEquiv.symm v).1) (β₁ := fun v ↦ b (finSigmaFinEquiv.symm v).1)
      (r₂ := fun u' ↦ k' (finSigmaFinEquiv.symm u').1 (finSigmaFinEquiv.symm u').2)
      (lam₂ := fun u' ↦ c' (finSigmaFinEquiv.symm u').1)
      (s₂ := fun v' ↦ ℓ' (finSigmaFinEquiv.symm v').1 (finSigmaFinEquiv.symm v').2)
      (α₂ := fun v' ↦ a' (finSigmaFinEquiv.symm v').1)
      (β₂ := fun v' ↦ b' (finSigmaFinEquiv.symm v').1)
      (groupedRJCF_flat_sum d ℓ e k hsum) (groupedRJCF_flat_sum d' ℓ' e' k' hsum') eq_r
      (fun u ↦ (heq_r u).1) (fun u ↦ congrArg c' (hEr_app u)) eq_c (fun v ↦ (heq_c v).1)
      (fun v ↦ congrArg a' (hEc_app v)) (fun v ↦ congrArg b' (hEc_app v))
    exact (mem_realOrbit_iff _ _).mpr
      ((hf1_new.trans (hsim_new.trans hf2_new.symm)).trans ((mem_realOrbit_iff _ _).mp hM'))
  · rintro ⟨a, b, c, hb, hab, hc, hM⟩
    rw [mem_realBundle_iff]
    exact ⟨r, s, d, ℓ, e, k, hsum, a_tilde, b_tilde, c_tilde, a, b, c,
      hd, hℓ, he, hk, hb_tilde, hab_tilde, hc_tilde, hA, hb, hab, hc, hM⟩

/-- Any matrix in `realBundle (genericRJCFMatrix ht a b c)` (with `0 < b i`, and without
distinctness assumptions on `(a, b)` or `c`) lies in `realOrbit (genericRJCFMatrix ht a' b' c')`
for some `a', b', c'` with `0 < b' i`. -/
theorem mem_realBundle_of_mem_genericRJCFMatrix {n t : ℕ} (ht : 2 * t ≤ n)
    {a b : Fin t → ℝ} {c : Fin (n - 2 * t) → ℝ} (hb : ∀ i, 0 < b i)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M ∈ realBundle (genericRJCFMatrix ht a b c)) :
    ∃ (a' b' : Fin t → ℝ) (c' : Fin (n - 2 * t) → ℝ),
      (∀ i, 0 < b' i) ∧ M ∈ realOrbit (genericRJCFMatrix ht a' b' c') := by
  have hsim_rjn := isSimilar_genericRJCFMatrix_realJordanNormalMatrix ht a b c
  obtain ⟨r, s, d, ℓ, e, k, hsum, a_t, b_t, c_t, e_r, e_c,
      hd, hℓ, he, hk, hb_t, hab_t, hc_t, hk_eq, _, hℓ_eq, _, _, hgrp⟩ :=
    group_realJordanNormalMatrix (n := n) (fun _ : Fin (n - 2 * t) ↦ 1) c
      (fun _ : Fin t ↦ 1) a b (sum_ones_add_two_ones n t ht)
      (fun _ ↦ Nat.one_pos) (fun _ ↦ Nat.one_pos) hb
  have hA : genericRJCFMatrix ht a b c ∈
      realOrbit (groupedRJCFMatrix d ℓ a_t b_t e k c_t hsum) :=
    (mem_realOrbit_iff _ _).mpr (hsim_rjn.trans hgrp).symm
  obtain ⟨a'', b'', c'', hb'', _, _, hM''⟩ :=
    (mem_realBundle_iff_fixed hd hℓ he hk hb_t hab_t hc_t hA).mp hM
  let a' : Fin t → ℝ := fun u ↦ a'' (e_c.symm u).1
  let b' : Fin t → ℝ := fun u ↦ b'' (e_c.symm u).1
  let c' : Fin (n - 2 * t) → ℝ := fun v ↦ c'' (e_r.symm v).1
  refine ⟨a', b', c', fun u ↦ hb'' _, ?_⟩
  have hf_grp := isSimilar_groupedRJCFMatrix_realJordanNormalMatrix d ℓ a'' b'' e k c'' hsum
  have hf_gen := isSimilar_genericRJCFMatrix_realJordanNormalMatrix ht a' b' c'
  let er_flat : Fin (∑ i, e i) ≃ Fin (n - 2 * t) := finSigmaFinEquiv.symm.trans e_r
  let ec_flat : Fin (∑ i, d i) ≃ Fin t := finSigmaFinEquiv.symm.trans e_c
  have hperm := Matrix.isSimilar_realJordanNormalMatrix_equiv
    (r₁ := fun u ↦ k (finSigmaFinEquiv.symm u).1 (finSigmaFinEquiv.symm u).2)
    (lam₁ := fun u ↦ c'' (finSigmaFinEquiv.symm u).1)
    (s₁ := fun v ↦ ℓ (finSigmaFinEquiv.symm v).1 (finSigmaFinEquiv.symm v).2)
    (α₁ := fun v ↦ a'' (finSigmaFinEquiv.symm v).1)
    (β₁ := fun v ↦ b'' (finSigmaFinEquiv.symm v).1)
    (r₂ := fun _ : Fin (n - 2 * t) ↦ 1) (lam₂ := c') (s₂ := fun _ : Fin t ↦ 1) (α₂ := a')
    (β₂ := b') (groupedRJCF_flat_sum d ℓ e k hsum) (sum_ones_add_two_ones n t ht)
    er_flat (fun u ↦ (hk_eq _ _).symm)
    (fun u ↦ by dsimp only [c', er_flat, Equiv.trans_apply]; rw [e_r.symm_apply_apply])
    ec_flat (fun v ↦ (hℓ_eq _ _).symm)
    (fun v ↦ by dsimp only [a', ec_flat, Equiv.trans_apply]; rw [e_c.symm_apply_apply])
    (fun v ↦ by dsimp only [b', ec_flat, Equiv.trans_apply]; rw [e_c.symm_apply_apply])
  exact (mem_realOrbit_iff _ _).mpr
    ((hf_gen.trans (hperm.symm.trans hf_grp.symm)).trans ((mem_realOrbit_iff _ _).mp hM''))

end GroupedBundles

/-! ### 2. Generic Bundles and Simple-Spectrum Characterization -/

section GenericBundles

/-- Membership in a generic similarity bundle `realBundle (genericRJCFMatrix ht a₀ b₀ c₀)`
with distinct seed eigenvalues. -/
theorem mem_realBundle_genericRJCFMatrix_iff {n t : ℕ} (ht : 2 * t ≤ n)
    {a₀ b₀ : Fin t → ℝ} (hb₀ : ∀ i, 0 < b₀ i)
    (hab₀ : Function.Injective (fun i ↦ (a₀ i, b₀ i)))
    {c₀ : Fin (n - 2 * t) → ℝ} (hc₀ : Function.Injective c₀)
    {M : Matrix (Fin n) (Fin n) ℝ} :
    M ∈ realBundle (genericRJCFMatrix ht a₀ b₀ c₀) ↔
      ∃ (a b : Fin t → ℝ) (c : Fin (n - 2 * t) → ℝ),
        (∀ i, 0 < b i) ∧ Function.Injective (fun i ↦ (a i, b i)) ∧
        Function.Injective c ∧ M ∈ realOrbit (genericRJCFMatrix ht a b c) := by
  have hA : genericRJCFMatrix ht a₀ b₀ c₀ ∈
      realOrbit (groupedRJCFMatrix (fun _ : Fin t ↦ 1) (fun _ _ ↦ 1) a₀ b₀
        (fun _ : Fin (n - 2 * t) ↦ 1) (fun _ _ ↦ 1) c₀ (genericRJCFMatrix_sum_eq ht)) :=
    (mem_realOrbit_iff _ _).mpr (isSimilar_genericRJCFMatrix_groupedRJCFMatrix ht a₀ b₀ c₀).symm
  rw [mem_realBundle_iff_fixed (fun _ ↦ Nat.one_pos) (fun _ _ ↦ Nat.one_pos)
    (fun _ ↦ Nat.one_pos) (fun _ _ ↦ Nat.one_pos) hb₀ hab₀ hc₀ hA]
  refine exists_congr fun a ↦ exists_congr fun b ↦ exists_congr fun c ↦ ?_
  rw [realOrbit_eq_of_isSimilar (isSimilar_genericRJCFMatrix_groupedRJCFMatrix ht a b c)]

/-- Any two admissible distinct-eigenvalue seed tuples generate the exact same generic bundle. -/
theorem realBundle_genericRJCFMatrix_eq {n t : ℕ} (ht : 2 * t ≤ n)
    {a₀ b₀ a₁ b₁ : Fin t → ℝ} {c₀ c₁ : Fin (n - 2 * t) → ℝ}
    (hb₀ : ∀ i, 0 < b₀ i) (hab₀ : Function.Injective (fun i ↦ (a₀ i, b₀ i)))
    (hc₀ : Function.Injective c₀)
    (hb₁ : ∀ i, 0 < b₁ i) (hab₁ : Function.Injective (fun i ↦ (a₁ i, b₁ i)))
    (hc₁ : Function.Injective c₁) :
    realBundle (genericRJCFMatrix ht a₀ b₀ c₀) = realBundle (genericRJCFMatrix ht a₁ b₁ c₁) := by
  ext M
  rw [mem_realBundle_genericRJCFMatrix_iff ht hb₀ hab₀ hc₀,
    mem_realBundle_genericRJCFMatrix_iff ht hb₁ hab₁ hc₁]

private lemma roots_quadratic_pos_eq_zero (a b : ℝ) (hb : 0 < b) :
    ((X - C a) ^ 2 + C (b ^ 2)).roots = 0 := by
  rw [Multiset.eq_zero_iff_forall_notMem]
  intro x hx
  have hp : (X - C a) ^ 2 + C (b ^ 2) ≠ 0 := fun h0 ↦ (sq_pos_of_pos hb).ne' <| by
    simpa using congrArg (fun p : ℝ[X] ↦ p.eval a) h0
  have hev : ((X - C a) ^ 2 + C (b ^ 2)).eval x = 0 := (Polynomial.mem_roots hp).mp hx
  simp only [eval_add, eval_pow, eval_sub, eval_X, eval_C] at hev
  nlinarith [sq_nonneg (x - a), sq_pos_of_pos hb]

private lemma roots_charpoly_genericRJCFMatrix {n t : ℕ} (ht : 2 * t ≤ n)
    {a b : Fin t → ℝ} (hb : ∀ i, 0 < b i) (c : Fin (n - 2 * t) → ℝ) :
    (genericRJCFMatrix ht a b c).charpoly.roots = Finset.univ.val.map c := by
  have hmonic : (genericRJCFMatrix ht a b c).charpoly ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  rw [charpoly_genericRJCFMatrix ht a b c] at hmonic ⊢
  have hne := mul_ne_zero_iff.mp hmonic
  have hzero : (Finset.univ.val.bind
      fun i : Fin t ↦ ((X - C (a i)) ^ 2 + C (b i ^ 2)).roots) = 0 :=
    Multiset.eq_zero_iff_forall_notMem.mpr fun x hx ↦ by
      obtain ⟨i, _, hi⟩ := Multiset.mem_bind.mp hx
      rw [roots_quadratic_pos_eq_zero (a i) (b i) (hb i)] at hi
      exact Multiset.notMem_zero x hi
  rw [Polynomial.roots_mul hmonic, Polynomial.roots_prod _ _ hne.1,
    Polynomial.roots_prod _ _ hne.2, hzero, zero_add,
    congrArg (Multiset.bind Finset.univ.val)
      (funext fun j ↦ Polynomial.roots_X_sub_C (c j)), Multiset.bind_singleton]

private lemma roots_charpoly_genericRJCFMatrix_map_complex {n t : ℕ} (ht : 2 * t ≤ n)
    (a b : Fin t → ℝ) (c : Fin (n - 2 * t) → ℝ) :
    ((genericRJCFMatrix ht a b c).map (algebraMap ℝ ℂ)).charpoly.roots =
      Finset.univ.val.map (fun i : Fin t ↦ (a i : ℂ) + (b i : ℂ) * Complex.I) +
        Finset.univ.val.map (fun i : Fin t ↦ (a i : ℂ) - (b i : ℂ) * Complex.I) +
        Finset.univ.val.map (fun j : Fin (n - 2 * t) ↦ (c j : ℂ)) := by
  have hmonic : ((genericRJCFMatrix ht a b c).map (algebraMap ℝ ℂ)).charpoly ≠ 0 :=
    (Matrix.charpoly_monic _).ne_zero
  rw [charpoly_genericRJCFMatrix_map_complex ht a b c] at hmonic ⊢
  have hne := mul_ne_zero_iff.mp hmonic
  have hsplit : ∀ i : Fin t,
      ((X - C ((a i : ℂ) + (b i : ℂ) * Complex.I)) *
        (X - C ((a i : ℂ) - (b i : ℂ) * Complex.I))).roots =
      ({(a i : ℂ) + (b i : ℂ) * Complex.I} : Multiset ℂ) +
        {(a i : ℂ) - (b i : ℂ) * Complex.I} := fun i ↦ by
    have hp := mul_ne_zero (Polynomial.X_sub_C_ne_zero ((a i : ℂ) + (b i : ℂ) * Complex.I))
      (Polynomial.X_sub_C_ne_zero ((a i : ℂ) - (b i : ℂ) * Complex.I))
    rw [Polynomial.roots_mul hp, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
  rw [Polynomial.roots_mul hmonic, Polynomial.roots_prod _ _ hne.1,
    Polynomial.roots_prod _ _ hne.2,
    congrArg (Multiset.bind Finset.univ.val) (funext hsplit), Multiset.bind_add,
    Multiset.bind_singleton, Multiset.bind_singleton,
    congrArg (Multiset.bind Finset.univ.val) (funext fun j ↦ Polynomial.roots_X_sub_C (c j : ℂ)),
    Multiset.bind_singleton]

private lemma injective_complexPair_plus {t : ℕ} {a b : Fin t → ℝ}
    (hab : Function.Injective (fun i ↦ (a i, b i))) :
    Function.Injective (fun i : Fin t ↦ (a i : ℂ) + (b i : ℂ) * Complex.I) := fun _ _ h ↦
  hab (Prod.ext (by simpa using congrArg Complex.re h) (by simpa using congrArg Complex.im h))

private lemma injective_complexPair_minus {t : ℕ} {a b : Fin t → ℝ}
    (hab : Function.Injective (fun i ↦ (a i, b i))) :
    Function.Injective (fun i : Fin t ↦ (a i : ℂ) - (b i : ℂ) * Complex.I) := fun _ _ h ↦
  hab (Prod.ext (by simpa using congrArg Complex.re h)
    (neg_inj.mp (by simpa using congrArg Complex.im h)))

/-- Every matrix in the `t`-th generic real similarity bundle has `n - 2 * t` real eigenvalues,
counted with multiplicity. -/
theorem charpoly_roots_card_of_mem_realBundle_generic {n t : ℕ} (ht : 2 * t ≤ n)
    {a₀ b₀ : Fin t → ℝ} (hb₀ : ∀ i, 0 < b₀ i)
    (hab₀ : Function.Injective (fun i ↦ (a₀ i, b₀ i)))
    {c₀ : Fin (n - 2 * t) → ℝ} (hc₀ : Function.Injective c₀)
    {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M ∈ realBundle (genericRJCFMatrix ht a₀ b₀ c₀)) :
    M.charpoly.roots.card = n - 2 * t := by
  obtain ⟨a, b, c, hb, _, _, horb⟩ :=
    (mem_realBundle_genericRJCFMatrix_iff ht hb₀ hab₀ hc₀).mp hM
  rw [mem_realOrbit_charpoly_eq horb, roots_charpoly_genericRJCFMatrix ht hb c,
    Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin]

/-- Every matrix in the `t`-th generic real similarity bundle has `n - 2 * t` distinct real
eigenvalues. -/
theorem distinctRealEigCount_of_mem_realBundle_generic {n t : ℕ} (ht : 2 * t ≤ n)
    {a₀ b₀ : Fin t → ℝ} (hb₀ : ∀ i, 0 < b₀ i)
    (hab₀ : Function.Injective (fun i ↦ (a₀ i, b₀ i)))
    {c₀ : Fin (n - 2 * t) → ℝ} (hc₀ : Function.Injective c₀)
    {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M ∈ realBundle (genericRJCFMatrix ht a₀ b₀ c₀)) :
    distinctRealEigCount M = n - 2 * t := by
  obtain ⟨a, b, c, hb, _, hc, horb⟩ :=
    (mem_realBundle_genericRJCFMatrix_iff ht hb₀ hab₀ hc₀).mp hM
  have hnodup : M.charpoly.roots.Nodup := by
    rw [mem_realOrbit_charpoly_eq horb, roots_charpoly_genericRJCFMatrix ht hb c]
    exact (Finset.univ.nodup).map hc
  rw [distinctRealEigCount_def, Multiset.toFinset_card_of_nodup hnodup]
  exact charpoly_roots_card_of_mem_realBundle_generic ht hb₀ hab₀ hc₀ hM

/-- Every matrix in the `t`-th generic real similarity bundle has `t` distinct conjugate pairs
of non-real eigenvalues. -/
theorem distinctConjPairCount_of_mem_realBundle_generic {n t : ℕ} (ht : 2 * t ≤ n)
    {a₀ b₀ : Fin t → ℝ} (hb₀ : ∀ i, 0 < b₀ i)
    (hab₀ : Function.Injective (fun i ↦ (a₀ i, b₀ i)))
    {c₀ : Fin (n - 2 * t) → ℝ} (hc₀ : Function.Injective c₀)
    {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M ∈ realBundle (genericRJCFMatrix ht a₀ b₀ c₀)) :
    distinctConjPairCount M = t := by
  classical
  obtain ⟨a, b, c, hb, hab, _, horb⟩ :=
    (mem_realBundle_genericRJCFMatrix_iff ht hb₀ hab₀ hc₀).mp hM
  rw [← distinctConjPairCount_eq_of_isSimilar ((mem_realOrbit_iff _ _).mp horb),
    distinctConjPairCount_def, roots_charpoly_genericRJCFMatrix_map_complex ht a b c]
  let p₁ : Fin t → ℂ := fun i ↦ (a i : ℂ) + (b i : ℂ) * Complex.I
  let p₂ : Fin t → ℂ := fun i ↦ (a i : ℂ) - (b i : ℂ) * Complex.I
  let p₃ : Fin (n - 2 * t) → ℂ := fun j ↦ (c j : ℂ)
  have hfilter : (@Multiset.toFinset ℂ (Classical.decEq ℂ)
        (Finset.univ.val.map p₁ + Finset.univ.val.map p₂ + Finset.univ.val.map p₃)).filter
        (fun z : ℂ ↦ 0 < z.im) = Finset.univ.image p₁ := by
    ext z
    simp only [Finset.mem_filter, Multiset.mem_toFinset, Multiset.mem_add, Multiset.mem_map,
      Finset.mem_val, Finset.mem_univ, true_and, Finset.mem_image]
    refine ⟨?_, fun ⟨i, hi⟩ ↦ ⟨Or.inl (Or.inl ⟨i, hi⟩), hi ▸ by simpa [p₁] using hb i⟩⟩
    rintro ⟨(⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨j, rfl⟩, him⟩
    · exact ⟨i, rfl⟩
    · exact absurd him (by simp [p₂]; linarith [hb i])
    · exact absurd him (by simp [p₃])
  rw [hfilter, Finset.card_image_of_injective _ (injective_complexPair_plus hab),
    Finset.card_univ, Fintype.card_fin]

/-- Every matrix in a generic real similarity bundle has simple complex spectrum (`Nodup` roots
of its complexified characteristic polynomial). -/
theorem nodup_roots_charpoly_map_complex_of_mem_realBundle_generic {n t : ℕ} (ht : 2 * t ≤ n)
    {a₀ b₀ : Fin t → ℝ} (hb₀ : ∀ i, 0 < b₀ i)
    (hab₀ : Function.Injective (fun i ↦ (a₀ i, b₀ i)))
    {c₀ : Fin (n - 2 * t) → ℝ} (hc₀ : Function.Injective c₀)
    {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M ∈ realBundle (genericRJCFMatrix ht a₀ b₀ c₀)) :
    (M.map (algebraMap ℝ ℂ)).charpoly.roots.Nodup := by
  obtain ⟨a, b, c, hb, hab, hc, horb⟩ :=
    (mem_realBundle_genericRJCFMatrix_iff ht hb₀ hab₀ hc₀).mp hM
  have hsim := (mem_realOrbit_iff _ _).mp horb
  have hchar : (M.map (algebraMap ℝ ℂ)).charpoly =
      ((genericRJCFMatrix ht a b c).map (algebraMap ℝ ℂ)).charpoly := by
    rw [Matrix.charpoly_map, Matrix.charpoly_map, hsim.charpoly_eq]
  rw [hchar, roots_charpoly_genericRJCFMatrix_map_complex ht a b c]
  let p₁ : Fin t → ℂ := fun i ↦ (a i : ℂ) + (b i : ℂ) * Complex.I
  let p₂ : Fin t → ℂ := fun i ↦ (a i : ℂ) - (b i : ℂ) * Complex.I
  let p₃ : Fin (n - 2 * t) → ℂ := fun j ↦ (c j : ℂ)
  have h12 : Disjoint (Finset.univ.val.map p₁) (Finset.univ.val.map p₂) :=
    Multiset.disjoint_left.mpr fun {z} h1 h2 ↦ by
      obtain ⟨i₁, _, rfl⟩ := Multiset.mem_map.mp h1
      obtain ⟨i₂, _, h2'⟩ := Multiset.mem_map.mp h2
      have him := congrArg Complex.im h2'
      simp only [p₁, p₂, Complex.add_im, Complex.sub_im, Complex.ofReal_im, Complex.mul_im,
        Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_sub]
        at him
      linarith [hb i₁, hb i₂]
  have h123 : Disjoint (Finset.univ.val.map p₁ + Finset.univ.val.map p₂)
      (Finset.univ.val.map p₃) := Multiset.disjoint_left.mpr fun {z} h12' h3 ↦ by
    obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp h3
    rcases Multiset.mem_add.mp h12' with h1 | h2
    · obtain ⟨i, _, h1'⟩ := Multiset.mem_map.mp h1
      have him := congrArg Complex.im h1'
      simp only [p₁, p₃, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add] at him
      linarith [hb i]
    · obtain ⟨i, _, h2'⟩ := Multiset.mem_map.mp h2
      have him := congrArg Complex.im h2'
      simp only [p₂, p₃, Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_sub] at him
      linarith [hb i]
  refine Multiset.nodup_add.mpr ⟨Multiset.nodup_add.mpr
    ⟨Finset.univ.nodup.map (injective_complexPair_plus hab),
      Finset.univ.nodup.map (injective_complexPair_minus hab), h12⟩,
    Finset.univ.nodup.map (fun _ _ h ↦ hc (by simpa [p₃] using h)), h123⟩

/-- Combined spectral invariant package for matrices in the `t`-th generic real similarity
bundle. -/
theorem mem_realBundle_genericRJCFMatrix_eigenvalues {n t : ℕ} (ht : 2 * t ≤ n)
    {a₀ b₀ : Fin t → ℝ} (hb₀ : ∀ i, 0 < b₀ i)
    (hab₀ : Function.Injective (fun i ↦ (a₀ i, b₀ i)))
    {c₀ : Fin (n - 2 * t) → ℝ} (hc₀ : Function.Injective c₀)
    {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M ∈ realBundle (genericRJCFMatrix ht a₀ b₀ c₀)) :
    M.charpoly.roots.card = n - 2 * t ∧
      distinctRealEigCount M = n - 2 * t ∧
      distinctConjPairCount M = t ∧
      (M.map (algebraMap ℝ ℂ)).charpoly.roots.Nodup :=
  ⟨charpoly_roots_card_of_mem_realBundle_generic ht hb₀ hab₀ hc₀ hM,
   distinctRealEigCount_of_mem_realBundle_generic ht hb₀ hab₀ hc₀ hM,
   distinctConjPairCount_of_mem_realBundle_generic ht hb₀ hab₀ hc₀ hM,
   nodup_roots_charpoly_map_complex_of_mem_realBundle_generic ht hb₀ hab₀ hc₀ hM⟩

/-- Any real `n × n` matrix with simple complex spectrum lies in one of the generic real
similarity bundles `realBundle (genericRJCFMatrix ht (canonicalGenericA t) ...)`. -/
theorem exists_genericRJCFMatrix_of_nodup {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hnodup : (M.map (algebraMap ℝ ℂ)).charpoly.roots.Nodup) :
    ∃ (t : ℕ) (ht : 2 * t ≤ n),
      M ∈ realBundle (genericRJCFMatrix ht (canonicalGenericA t)
        (canonicalGenericB t) (canonicalGenericC n t)) := by
  classical
  obtain ⟨p_r, p_c, r, lam, s, α, β, hsum, hr, hs, hβ, hsim⟩ :=
    Matrix.exists_isSimilar_realJordanNormalMatrix M
  have hcharC : (M.map (algebraMap ℝ ℂ)).charpoly =
      (∏ i : Fin p_r, (X - C (lam i : ℂ)) ^ r i) *
        (∏ j : Fin p_c, ((X - C ((α j : ℂ) + (β j : ℂ) * Complex.I)) *
          (X - C ((α j : ℂ) - (β j : ℂ) * Complex.I))) ^ s j) := by
    rw [Matrix.charpoly_map, hsim.charpoly_eq, Matrix.charpoly_realJordanNormalMatrix,
      Polynomial.map_mul, Polynomial.map_prod, Polynomial.map_prod]
    congr 1
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [← charpoly_realJordanBlock (s j) (α j) (β j), ← Matrix.charpoly_map,
        charpoly_realJordanBlock_map_complex]
  have hmonic : (M.map (algebraMap ℝ ℂ)).charpoly ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  rw [hcharC] at hmonic
  have hne := mul_ne_zero_iff.mp hmonic
  let tr : Fin p_r → Multiset ℂ := fun i ↦ r i • ({(lam i : ℂ)} : Multiset ℂ)
  let tc : Fin p_c → Multiset ℂ := fun j ↦
    s j • (({(α j : ℂ) + (β j : ℂ) * Complex.I} : Multiset ℂ) +
      {(α j : ℂ) - (β j : ℂ) * Complex.I})
  have hroots : (M.map (algebraMap ℝ ℂ)).charpoly.roots =
      (Finset.univ.val.bind tr) + (Finset.univ.val.bind tc) := by
    rw [hcharC, Polynomial.roots_mul hmonic, Polynomial.roots_prod _ _ hne.1,
      Polynomial.roots_prod _ _ hne.2]
    congr 1
    · exact congrArg (Multiset.bind Finset.univ.val) (funext fun i ↦ by
        rw [Polynomial.roots_pow, Polynomial.roots_X_sub_C])
    · exact congrArg (Multiset.bind Finset.univ.val) (funext fun j ↦ by
        have hp := mul_ne_zero (Polynomial.X_sub_C_ne_zero ((α j : ℂ) + (β j : ℂ) * Complex.I))
          (Polynomial.X_sub_C_ne_zero ((α j : ℂ) - (β j : ℂ) * Complex.I))
        rw [Polynomial.roots_pow, Polynomial.roots_mul hp, Polynomial.roots_X_sub_C,
          Polynomial.roots_X_sub_C])
  have hle1 := Multiset.nodup_iff_count_le_one.mp hnodup
  have hcount_r (z : ℂ) : (∑ i : Fin p_r, Multiset.count z (tr i)) ≤ 1 := by
    have h := hle1 z; rw [hroots, Multiset.count_add, Multiset.count_bind] at h
    exact le_trans (Nat.le_add_right _ _) h
  have hcount_c (z : ℂ) : (∑ j : Fin p_c, Multiset.count z (tc j)) ≤ 1 := by
    have h := hle1 z
    rw [hroots, Multiset.count_add, Multiset.count_bind, Multiset.count_bind] at h
    exact le_trans (Nat.le_add_left _ _) h
  have htr_ge : ∀ i₁ i₂, lam i₁ = lam i₂ → r i₂ ≤ Multiset.count (lam i₁ : ℂ) (tr i₂) :=
    fun i₁ i₂ h ↦ by
      rw [show tr i₂ = r i₂ • ({(lam i₂ : ℂ)} : Multiset ℂ) from rfl, Multiset.count_nsmul,
        Multiset.count_singleton,
        ite_eq_left_iff.mpr (fun heq ↦ absurd (congrArg Complex.ofReal h) heq), mul_one]
  have htc_ge : ∀ j₁ j₂, (α j₁, β j₁) = (α j₂, β j₂) →
      s j₂ ≤ Multiset.count ((α j₁ : ℂ) + (β j₁ : ℂ) * Complex.I) (tc j₂) :=
    fun j₁ j₂ h ↦ by
      have ha : α j₁ = α j₂ := congrArg Prod.fst h
      have hb : β j₁ = β j₂ := congrArg Prod.snd h
      rw [show tc j₂ = s j₂ • (({(α j₂ : ℂ) + (β j₂ : ℂ) * Complex.I} : Multiset ℂ) +
        {(α j₂ : ℂ) - (β j₂ : ℂ) * Complex.I}) from rfl,
        Multiset.count_nsmul, Multiset.count_add, Multiset.count_singleton,
        ite_eq_left_iff.mpr (fun heq ↦ absurd (by simp [ha, hb]) heq)]
      exact Nat.le_mul_of_pos_right _ (by omega)
  have hr_eq : ∀ i, r i = 1 := fun i ↦ by
    have hri := (htr_ge i i rfl).trans ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ i)).trans (hcount_r _))
    have := hr i; omega
  have hlam_inj : Function.Injective lam := fun i₁ i₂ hlam ↦ by
    by_contra hne_i
    have hle := (add_le_add (htr_ge i₁ i₁ rfl) (htr_ge i₁ i₂ hlam)).trans
      ((Finset.add_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₁) (Finset.mem_univ i₂)
        hne_i).trans (hcount_r _))
    have := hr i₁; have := hr i₂; omega
  have hs_eq : ∀ j, s j = 1 := fun j ↦ by
    have hsj := (htc_ge j j rfl).trans ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ j)).trans (hcount_c _))
    have := hs j; omega
  have hαβ_inj : Function.Injective (fun j ↦ (α j, β j)) := fun j₁ j₂ hαβ ↦ by
    by_contra hne_j
    have hle := (add_le_add (htc_ge j₁ j₁ rfl) (htc_ge j₁ j₂ hαβ)).trans
      ((Finset.add_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j₁) (Finset.mem_univ j₂)
        hne_j).trans (hcount_c _))
    have := hs j₁; have := hs j₂; omega
  have hsum_simp : p_r + 2 * p_c = n := by
    have hsr : ∑ i : Fin p_r, r i = p_r := by simp [hr_eq]
    have hsc : ∑ j : Fin p_c, 2 * s j = 2 * p_c := by simp [hs_eq, mul_comm]
    omega
  have ht : 2 * p_c ≤ n := by omega
  let e_pr : Fin (n - 2 * p_c) ≃ Fin p_r := finCongr (by omega)
  let c : Fin (n - 2 * p_c) → ℝ := fun i ↦ lam (e_pr i)
  have hsim_gen := isSimilar_genericRJCFMatrix_realJordanNormalMatrix ht α β c
  have hsim_rjn := Matrix.isSimilar_realJordanNormalMatrix_equiv
    (r₂ := fun _ : Fin (n - 2 * p_c) ↦ 1) (lam₂ := c)
    (s₂ := fun _ : Fin p_c ↦ 1) (α₂ := α) (β₂ := β)
    hsum (sum_ones_add_two_ones n p_c ht) e_pr.symm (fun i ↦ (hr_eq i).symm) (fun _ ↦ rfl)
    (Equiv.refl _) (fun j ↦ (hs_eq j).symm) (fun _ ↦ rfl) (fun _ ↦ rfl)
  refine ⟨p_c, ht, ?_⟩
  rw [mem_realBundle_genericRJCFMatrix_iff ht (canonicalGenericB_pos p_c)
    (injective_canonicalGenericAB p_c) (injective_canonicalGenericC n p_c)]
  exact ⟨α, β, c, hβ, hαβ_inj, hlam_inj.comp e_pr.injective,
    (mem_realOrbit_iff _ _).mpr (hsim.trans (hsim_rjn.trans hsim_gen.symm)).symm⟩

end GenericBundles

/-! ### 3. Blockwise Centralizer Splitting and Generic Codimension (`\eqref{eq.codimorb}`,
`\eqref{eq.codimbund}`) -/

section Codimension

private lemma realModalBlock_mul_comm_realModalBlock (p q α β : ℝ) :
    Matrix.realModalBlock p q * Matrix.realModalBlock α β =
      Matrix.realModalBlock α β * Matrix.realModalBlock p q := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private lemma eq_zero_of_realModal_linear' {α β x y : ℝ} (hsq : α ^ 2 + β ^ 2 ≠ 0)
    (h0 : α * x + β * y = 0) (h1 : -β * x + α * y = 0) : x = 0 ∧ y = 0 :=
  ⟨(mul_eq_zero.mp (by linear_combination α * h0 - β * h1 : (α ^ 2 + β ^ 2) * x = 0)).resolve_left
    hsq,
   (mul_eq_zero.mp (by linear_combination β * h0 + α * h1 : (α ^ 2 + β ^ 2) * y = 0)).resolve_left
    hsq⟩

private lemma eq_zero_of_realModal_linear {α β x y : ℝ} (hβ : β ≠ 0)
    (h0 : α * x + β * y = 0) (h1 : -β * x + α * y = 0) : x = 0 ∧ y = 0 :=
  eq_zero_of_realModal_linear' (by positivity) h0 h1

private lemma realModalBlock_intertwining_diff_diag {α₁ β₁ α₂ β₂ : ℝ} (hsum_pos : β₁ + β₂ ≠ 0)
    {Z : Matrix (Fin 2) (Fin 2) ℝ}
    (hZ : Z * Matrix.realModalBlock α₂ β₂ = Matrix.realModalBlock α₁ β₁ * Z) :
    Z 1 1 = Z 0 0 ∧ Z 1 0 = -Z 0 1 := by
  have he (i j : Fin 2) :
      (Matrix.realModalBlock α₁ β₁ * Z) i j - (Z * Matrix.realModalBlock α₂ β₂) i j = 0 :=
    sub_eq_zero.mpr (congrFun (congrFun hZ i) j).symm
  have h00 := he 0 0; have h01 := he 0 1; have h10 := he 1 0; have h11 := he 1 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.realModalBlock_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h00 h01 h10 h11
  obtain ⟨hd, hs⟩ := eq_zero_of_realModal_linear hsum_pos
    (by linear_combination h00 - h11 :
      (α₁ - α₂) * (Z 0 0 - Z 1 1) + (β₁ + β₂) * (Z 0 1 + Z 1 0) = 0)
    (by linear_combination h01 + h10 :
      -(β₁ + β₂) * (Z 0 0 - Z 1 1) + (α₁ - α₂) * (Z 0 1 + Z 1 0) = 0)
  exact ⟨by linarith, by linarith⟩

private lemma realModalBlock_intertwining_eq_zero {α₁ β₁ α₂ β₂ : ℝ}
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hne : (α₁, β₁) ≠ (α₂, β₂))
    {Z : Matrix (Fin 2) (Fin 2) ℝ}
    (hZ : Z * Matrix.realModalBlock α₂ β₂ = Matrix.realModalBlock α₁ β₁ * Z) :
    Z = 0 := by
  have hdiag := realModalBlock_intertwining_diff_diag (by linarith) hZ
  have he (i j : Fin 2) :
      (Matrix.realModalBlock α₁ β₁ * Z) i j - (Z * Matrix.realModalBlock α₂ β₂) i j = 0 :=
    sub_eq_zero.mpr (congrFun (congrFun hZ i) j).symm
  have h00 := he 0 0; have h01 := he 0 1; have h10 := he 1 0; have h11 := he 1 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.realModalBlock_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    hdiag.1, hdiag.2] at h00 h01 h10 h11
  have hsq : (α₁ - α₂) ^ 2 + (-(β₁ - β₂)) ^ 2 ≠ 0 := fun h0 ↦ hne <| Prod.ext
    (by nlinarith [sq_nonneg (α₁ - α₂), sq_nonneg (β₁ - β₂)])
    (by nlinarith [sq_nonneg (α₁ - α₂), sq_nonneg (β₁ - β₂)])
  obtain ⟨hz0, hz1⟩ := eq_zero_of_realModal_linear' hsq
    (by linear_combination h00 + h11 : (α₁ - α₂) * (2 * Z 0 0) + (-(β₁ - β₂)) * (2 * Z 0 1) = 0)
    (by linear_combination h01 - h10 :
      -(-(β₁ - β₂)) * (2 * Z 0 0) + (α₁ - α₂) * (2 * Z 0 1) = 0)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [show Z 0 0 = 0 by linarith,
    show Z 0 1 = 0 by linarith, hdiag.1, hdiag.2]

/-- The centralizer of a `2 × 2` real modal block `Matrix.realModalBlock α β` with `β ≠ 0` has
real dimension `2`. -/
theorem finrank_centralizerSubspace_realModalBlock {α β : ℝ} (hβ : β ≠ 0) :
    Module.finrank ℝ (centralizerSubspace (Matrix.realModalBlock α β)) = 2 := by
  let e : centralizerSubspace (Matrix.realModalBlock α β) ≃ₗ[ℝ] ℝ × ℝ :=
    { toFun := fun ⟨Z, _⟩ ↦ (Z 0 0, Z 0 1)
      invFun := fun ⟨p, q⟩ ↦ ⟨Matrix.realModalBlock p q, by
        rw [mem_centralizerSubspace_iff, sub_eq_zero]
        exact realModalBlock_mul_comm_realModalBlock p q α β⟩
      left_inv := fun ⟨Z, hZ⟩ ↦ by
        rw [mem_centralizerSubspace_iff, sub_eq_zero] at hZ
        have hdiag := realModalBlock_intertwining_diff_diag (by simpa [two_mul] using hβ) hZ
        apply Subtype.ext; ext i j
        fin_cases i <;> fin_cases j <;> simp [hdiag.1, hdiag.2]
      right_inv := fun ⟨p, q⟩ ↦ by simp
      map_add' := fun ⟨Z₁, _⟩ ⟨Z₂, _⟩ ↦ by simp
      map_smul' := fun c ⟨Z, _⟩ ↦ by simp }
  rw [e.finrank_eq, Module.finrank_prod, Module.finrank_self]

/-- The centralizer of a `1 × 1` diagonal matrix `Matrix.diagonal ![μ]` has real dimension `1`. -/
theorem finrank_centralizerSubspace_diagonal_fin_one (μ : ℝ) :
    Module.finrank ℝ (centralizerSubspace (Matrix.diagonal ![μ])) = 1 := by
  have htop : centralizerSubspace (Matrix.diagonal ![μ]) = ⊤ := by
    rw [eq_top_iff]; intro Z _
    rw [mem_centralizerSubspace_iff, sub_eq_zero]
    ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, mul_comm]
  rw [htop, finrank_top, Module.finrank_matrix, Fintype.card_fin, Module.finrank_self]

private lemma sigmaBlockDiag_realModal_mul_vec {t : ℕ} (hc2 : (∑ _ : Fin t, 2) = 2 * t)
    (a b : Fin t → ℝ) (i : Fin t) (u : Fin 2) (w : Fin (2 * t) → ℝ) :
    (∑ x : Fin (2 * t), Matrix.sigmaBlockDiag (fun _ : Fin t ↦ 2) hc2
        (fun k ↦ Matrix.realModalBlock (a k) (b k))
        (Fin.cast hc2 (finSigmaFinEquiv ⟨i, u⟩)) x * w x) =
      ∑ v : Fin 2, Matrix.realModalBlock (a i) (b i) u v *
        w (Fin.cast hc2 (finSigmaFinEquiv ⟨i, v⟩)) := by
  let τ : (Σ _ : Fin t, Fin 2) ≃ Fin (2 * t) := finSigmaFinEquiv.trans (finCongr hc2)
  rw [← τ.sum_comp, Fintype.sum_sigma, Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [show τ ⟨i, v⟩ = Fin.cast hc2 (finSigmaFinEquiv ⟨i, v⟩) from rfl,
      Matrix.sigmaBlockDiag_apply_same]
  · exact fun i' _ hi' ↦ Finset.sum_eq_zero fun v _ ↦ by
      rw [show τ ⟨i', v⟩ = Fin.cast hc2 (finSigmaFinEquiv ⟨i', v⟩) from rfl,
        Matrix.sigmaBlockDiag_apply_ne _ _ _ hi'.symm, zero_mul]
  · exact fun hi ↦ absurd (Finset.mem_univ i) hi

private lemma vec_mul_sigmaBlockDiag_realModal {t : ℕ} (hc2 : (∑ _ : Fin t, 2) = 2 * t)
    (a b : Fin t → ℝ) (i : Fin t) (v : Fin 2) (w : Fin (2 * t) → ℝ) :
    (∑ x : Fin (2 * t), w x * Matrix.sigmaBlockDiag (fun _ : Fin t ↦ 2) hc2
        (fun k ↦ Matrix.realModalBlock (a k) (b k))
        x (Fin.cast hc2 (finSigmaFinEquiv ⟨i, v⟩))) =
      ∑ u : Fin 2, w (Fin.cast hc2 (finSigmaFinEquiv ⟨i, u⟩)) *
        Matrix.realModalBlock (a i) (b i) u v := by
  let τ : (Σ _ : Fin t, Fin 2) ≃ Fin (2 * t) := finSigmaFinEquiv.trans (finCongr hc2)
  rw [← τ.sum_comp, Fintype.sum_sigma, Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [show τ ⟨i, u⟩ = Fin.cast hc2 (finSigmaFinEquiv ⟨i, u⟩) from rfl,
      Matrix.sigmaBlockDiag_apply_same]
  · exact fun i' _ hi' ↦ Finset.sum_eq_zero fun u _ ↦ by
      rw [show τ ⟨i', u⟩ = Fin.cast hc2 (finSigmaFinEquiv ⟨i', u⟩) from rfl,
        Matrix.sigmaBlockDiag_apply_ne _ _ _ hi', mul_zero]
  · exact fun hi ↦ absurd (Finset.mem_univ i) hi

/-- Blockwise linear equivalence splitting the centralizer of a generic real Jordan canonical form
matrix `genericRJCFMatrix ht a b c` into `2 × 2` modal-block centralizers and `1 × 1` real
centralizers. -/
def centralizerSubspace_genericRJCFMatrix_equiv {n t : ℕ} (ht : 2 * t ≤ n)
    {a b : Fin t → ℝ} {c : Fin (n - 2 * t) → ℝ}
    (hb : ∀ i, 0 < b i) (hab : Function.Injective (fun i ↦ (a i, b i)))
    (hc : Function.Injective c) :
    centralizerSubspace (genericRJCFMatrix ht a b c) ≃ₗ[ℝ]
      ((i : Fin t) → centralizerSubspace (Matrix.realModalBlock (a i) (b i))) ×
        ((j : Fin (n - 2 * t)) → centralizerSubspace (Matrix.diagonal ![c j])) :=
  let hc2 : (∑ _ : Fin t, 2) = 2 * t := by simp [mul_comm]
  let J_c := Matrix.sigmaBlockDiag (fun _ : Fin t ↦ 2) hc2
    (fun i ↦ Matrix.realModalBlock (a i) (b i))
  let J_r : Matrix (Fin (n - 2 * t)) (Fin (n - 2 * t)) ℝ := Matrix.diagonal c
  let σ : Fin (2 * t) ⊕ Fin (n - 2 * t) ≃ Fin n := finSumFinEquiv.trans (finCongr (by omega))
  let τ : (Σ _ : Fin t, Fin 2) ≃ Fin (2 * t) := finSigmaFinEquiv.trans (finCongr hc2)
  have hG : genericRJCFMatrix ht a b c =
      (Matrix.reindexRingEquiv ℝ σ) (Matrix.fromBlocks J_c 0 0 J_r) := by
    rw [genericRJCFMatrix_def]; rfl
  have hre_inv : ∀ M : Matrix (Fin (2 * t) ⊕ Fin (n - 2 * t))
      (Fin (2 * t) ⊕ Fin (n - 2 * t)) ℝ,
      ((Matrix.reindexRingEquiv ℝ σ) M).reindex σ.symm σ.symm = M := fun M ↦ by
    ext p q; simp [Matrix.reindex_apply, Matrix.submatrix_apply]
  have hcomm_to_blocks : ∀ {X : Matrix (Fin n) (Fin n) ℝ},
      X ∈ centralizerSubspace (genericRJCFMatrix ht a b c) →
      let Y := X.reindex σ.symm σ.symm
      Y.toBlocks₁₁ * J_c = J_c * Y.toBlocks₁₁ ∧ Y.toBlocks₁₂ * J_r = J_c * Y.toBlocks₁₂ ∧
        Y.toBlocks₂₁ * J_c = J_r * Y.toBlocks₂₁ ∧ Y.toBlocks₂₂ * J_r = J_r * Y.toBlocks₂₂ := by
    intro X hX Y
    rw [mem_centralizerSubspace_iff, sub_eq_zero, hG] at hX
    have hY : Y * Matrix.fromBlocks J_c 0 0 J_r = Matrix.fromBlocks J_c 0 0 J_r * Y := by
      have h1 := congrArg (Matrix.reindexRingEquiv ℝ σ).symm hX
      rwa [map_mul, map_mul, RingEquiv.symm_apply_apply] at h1
    conv_lhs at hY => rw [← Matrix.fromBlocks_toBlocks Y]
    conv_rhs at hY => rw [← Matrix.fromBlocks_toBlocks Y]
    simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      Matrix.fromBlocks_inj] at hY
    exact hY
  have hY12_zero : ∀ {Y₁₂ : Matrix (Fin (2 * t)) (Fin (n - 2 * t)) ℝ},
      Y₁₂ * J_r = J_c * Y₁₂ → Y₁₂ = 0 := by
    intro Y₁₂ h12; ext x j; obtain ⟨⟨i, u⟩, rfl⟩ := τ.surjective x
    have h0 := congrFun (congrFun h12 (τ ⟨i, 0⟩)) j
    have h1 := congrFun (congrFun h12 (τ ⟨i, 1⟩)) j
    dsimp only [J_c, J_r, τ, Equiv.trans_apply] at h0 h1
    simp only [show ∀ x, finCongr hc2 x = Fin.cast hc2 x from fun _ ↦ rfl] at h0 h1
    rw [Matrix.mul_diagonal, Matrix.mul_apply,
      sigmaBlockDiag_realModal_mul_vec hc2 a b i 0] at h0
    rw [Matrix.mul_diagonal, Matrix.mul_apply,
      sigmaBlockDiag_realModal_mul_vec hc2 a b i 1] at h1
    simp only [Fin.sum_univ_two, Matrix.realModalBlock_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
    obtain ⟨hz0, hz1⟩ := eq_zero_of_realModal_linear (hb i).ne'
      (by linarith :
        (a i - c j) * Y₁₂ (Fin.cast hc2 (finSigmaFinEquiv ⟨i, 0⟩)) j +
          b i * Y₁₂ (Fin.cast hc2 (finSigmaFinEquiv ⟨i, 1⟩)) j = 0)
      (by linarith :
        -b i * Y₁₂ (Fin.cast hc2 (finSigmaFinEquiv ⟨i, 0⟩)) j +
          (a i - c j) * Y₁₂ (Fin.cast hc2 (finSigmaFinEquiv ⟨i, 1⟩)) j = 0)
    dsimp only [τ, Equiv.trans_apply]
    simp only [show ∀ x, finCongr hc2 x = Fin.cast hc2 x from fun _ ↦ rfl]
    fin_cases u <;> simp [hz0, hz1]
  have hY21_zero : ∀ {Y₂₁ : Matrix (Fin (n - 2 * t)) (Fin (2 * t)) ℝ},
      Y₂₁ * J_c = J_r * Y₂₁ → Y₂₁ = 0 := by
    intro Y₂₁ h21; ext j x; obtain ⟨⟨i, u⟩, rfl⟩ := τ.surjective x
    have h0 := congrFun (congrFun h21 j) (τ ⟨i, 0⟩)
    have h1 := congrFun (congrFun h21 j) (τ ⟨i, 1⟩)
    dsimp only [J_c, J_r, τ, Equiv.trans_apply] at h0 h1
    simp only [show ∀ x, finCongr hc2 x = Fin.cast hc2 x from fun _ ↦ rfl] at h0 h1
    rw [Matrix.diagonal_mul, Matrix.mul_apply,
      vec_mul_sigmaBlockDiag_realModal hc2 a b i 0] at h0
    rw [Matrix.diagonal_mul, Matrix.mul_apply,
      vec_mul_sigmaBlockDiag_realModal hc2 a b i 1] at h1
    simp only [Fin.sum_univ_two, Matrix.realModalBlock_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
    obtain ⟨hz0, hz1⟩ := eq_zero_of_realModal_linear (neg_ne_zero.mpr (hb i).ne')
      (by linarith :
        (a i - c j) * Y₂₁ j (Fin.cast hc2 (finSigmaFinEquiv ⟨i, 0⟩)) +
          (-b i) * Y₂₁ j (Fin.cast hc2 (finSigmaFinEquiv ⟨i, 1⟩)) = 0)
      (by linarith :
        -(-b i) * Y₂₁ j (Fin.cast hc2 (finSigmaFinEquiv ⟨i, 0⟩)) +
          (a i - c j) * Y₂₁ j (Fin.cast hc2 (finSigmaFinEquiv ⟨i, 1⟩)) = 0)
    dsimp only [τ, Equiv.trans_apply]
    simp only [show ∀ x, finCongr hc2 x = Fin.cast hc2 x from fun _ ↦ rfl]
    fin_cases u <;> simp [hz0, hz1]
  have hY11_block : ∀ {Y₁₁ : Matrix (Fin (2 * t)) (Fin (2 * t)) ℝ},
      Y₁₁ * J_c = J_c * Y₁₁ → ∀ (i₁ i₂ : Fin t),
        (Matrix.of fun u v : Fin 2 ↦ Y₁₁ (τ ⟨i₁, u⟩) (τ ⟨i₂, v⟩)) *
            Matrix.realModalBlock (a i₂) (b i₂) =
          Matrix.realModalBlock (a i₁) (b i₁) *
            (Matrix.of fun u v : Fin 2 ↦ Y₁₁ (τ ⟨i₁, u⟩) (τ ⟨i₂, v⟩)) := by
    intro Y₁₁ h11 i₁ i₂; ext u v
    have heq := congrFun (congrFun h11 (τ ⟨i₁, u⟩)) (τ ⟨i₂, v⟩)
    simp only [Matrix.mul_apply] at heq ⊢
    dsimp only [J_c, τ, Equiv.trans_apply] at heq
    simp only [show ∀ x, finCongr hc2 x = Fin.cast hc2 x from fun _ ↦ rfl] at heq
    rw [vec_mul_sigmaBlockDiag_realModal hc2 a b i₂ v,
      sigmaBlockDiag_realModal_mul_vec hc2 a b i₁ u] at heq
    dsimp only [τ, Equiv.trans_apply]
    simp only [show ∀ x, finCongr hc2 x = Fin.cast hc2 x from fun _ ↦ rfl]
    simpa [Matrix.of_apply] using heq
  { toFun := fun ⟨X, hX⟩ ↦
      let Y := X.reindex σ.symm σ.symm
      have hblk := hcomm_to_blocks hX
      (fun i ↦ ⟨Matrix.of fun u v : Fin 2 ↦ Y.toBlocks₁₁ (τ ⟨i, u⟩) (τ ⟨i, v⟩), by
          rw [mem_centralizerSubspace_iff, sub_eq_zero]; exact hY11_block hblk.1 i i⟩,
       fun j ↦ ⟨Matrix.diagonal ![Y.toBlocks₂₂ j j], by
          rw [mem_centralizerSubspace_iff, sub_eq_zero]
          ext u v; fin_cases u; fin_cases v; simp [Matrix.mul_apply, mul_comm]⟩)
    invFun := fun ⟨f, g⟩ ↦
      let Y₁₁ := Matrix.sigmaBlockDiag (fun _ : Fin t ↦ 2) hc2 (fun i ↦ (f i).1)
      let Y₂₂ := Matrix.diagonal (fun j ↦ (g j).1 0 0)
      ⟨(Matrix.reindexRingEquiv ℝ σ) (Matrix.fromBlocks Y₁₁ 0 0 Y₂₂), by
        rw [mem_centralizerSubspace_iff, sub_eq_zero, hG]
        have h11 : Y₁₁ * J_c = J_c * Y₁₁ := by
          dsimp only [Y₁₁, J_c]; rw [← Matrix.sigmaBlockDiag_mul, ← Matrix.sigmaBlockDiag_mul]
          congr 1; ext i u v
          exact congrFun (congrFun (sub_eq_zero.mp ((mem_centralizerSubspace_iff _ _).mp (f i).2))
            u) v
        have h22 : Y₂₂ * J_r = J_r * Y₂₂ := by
          dsimp only [Y₂₂, J_r]; rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
          congr 1; ext j; exact mul_comm _ _
        rw [← map_mul, ← map_mul, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
        simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, h11, h22]⟩
    left_inv := fun ⟨X, hX⟩ ↦ by
      apply Subtype.ext
      let Y := X.reindex σ.symm σ.symm
      have hblk := hcomm_to_blocks hX
      have h12 : Y.toBlocks₁₂ = 0 := hY12_zero hblk.2.1
      have h21 : Y.toBlocks₂₁ = 0 := hY21_zero hblk.2.2.1
      have h11 : Matrix.sigmaBlockDiag (fun _ : Fin t ↦ 2) hc2
          (fun i ↦ Matrix.of fun u v : Fin 2 ↦ Y.toBlocks₁₁ (τ ⟨i, u⟩) (τ ⟨i, v⟩)) =
          Y.toBlocks₁₁ := by
        ext x y; obtain ⟨⟨i₁, u⟩, rfl⟩ := τ.surjective x
        obtain ⟨⟨i₂, v⟩, rfl⟩ := τ.surjective y
        by_cases hi : i₁ = i₂
        · subst hi; rw [show τ ⟨i₁, u⟩ = Fin.cast hc2 (finSigmaFinEquiv ⟨i₁, u⟩) from rfl,
            show τ ⟨i₁, v⟩ = Fin.cast hc2 (finSigmaFinEquiv ⟨i₁, v⟩) from rfl,
            Matrix.sigmaBlockDiag_apply_same]; rfl
        · rw [show τ ⟨i₁, u⟩ = Fin.cast hc2 (finSigmaFinEquiv ⟨i₁, u⟩) from rfl,
            show τ ⟨i₂, v⟩ = Fin.cast hc2 (finSigmaFinEquiv ⟨i₂, v⟩) from rfl,
            Matrix.sigmaBlockDiag_apply_ne _ _ _ hi]
          have hZ := realModalBlock_intertwining_eq_zero (hb i₁) (hb i₂) (fun h ↦ hi (hab h))
            (hY11_block hblk.1 i₁ i₂)
          exact (congrFun (congrFun hZ u) v).symm
      have h22 : Matrix.diagonal (fun j ↦ (Matrix.diagonal ![Y.toBlocks₂₂ j j]) 0 0) =
          Y.toBlocks₂₂ := by
        ext j₁ j₂; by_cases hj : j₁ = j₂
        · subst hj; simp
        · simp only [Matrix.diagonal_apply_ne _ hj]
          have hcomm := congrFun (congrFun hblk.2.2.2 j₁) j₂
          simp only [J_r, Matrix.mul_diagonal, Matrix.diagonal_mul] at hcomm
          have hdiff : (c j₂ - c j₁) * Y.toBlocks₂₂ j₁ j₂ = 0 := by linarith
          exact ((mul_eq_zero.mp hdiff).resolve_left
            (sub_ne_zero.mpr (fun h ↦ hj (hc h.symm)))).symm
      change (Matrix.fromBlocks _ 0 0 _).reindex σ σ = X
      rw [h11, h22, ← h12, ← h21, Matrix.fromBlocks_toBlocks]
      ext p q; simp [Y, Matrix.reindex_apply, Matrix.submatrix_apply]
    right_inv := fun ⟨f, g⟩ ↦ by
      ext1
      · ext i u v; dsimp only; rw [hre_inv, Matrix.toBlocks_fromBlocks₁₁, Matrix.of_apply,
          show τ ⟨i, u⟩ = Fin.cast hc2 (finSigmaFinEquiv ⟨i, u⟩) from rfl,
          show τ ⟨i, v⟩ = Fin.cast hc2 (finSigmaFinEquiv ⟨i, v⟩) from rfl,
          Matrix.sigmaBlockDiag_apply_same]
      · ext j u v; fin_cases u; fin_cases v; dsimp only
        rw [hre_inv, Matrix.toBlocks_fromBlocks₂₂]; simp
    map_add' := fun ⟨X₁, _⟩ ⟨X₂, _⟩ ↦ by
      ext1 <;> [ext i u v; ext j u v]
      · simp [Matrix.toBlocks₁₁, Matrix.reindex_apply, Matrix.submatrix_apply]
      · fin_cases u; fin_cases v
        simp [Matrix.toBlocks₂₂, Matrix.reindex_apply, Matrix.submatrix_apply]
    map_smul' := fun r ⟨X, _⟩ ↦ by
      ext1 <;> [ext i u v; ext j u v]
      · simp [Matrix.toBlocks₁₁, Matrix.reindex_apply, Matrix.submatrix_apply]
      · fin_cases u; fin_cases v
        simp [Matrix.toBlocks₂₂, Matrix.reindex_apply, Matrix.submatrix_apply] }

/-- The real orbit codimension of any admissible generic RJCF matrix `genericRJCFMatrix ht a b c`
is `n`. -/
theorem orbitCodim_genericRJCFMatrix {n t : ℕ} (ht : 2 * t ≤ n)
    {a b : Fin t → ℝ} {c : Fin (n - 2 * t) → ℝ}
    (hb : ∀ i, 0 < b i) (hab : Function.Injective (fun i ↦ (a i, b i)))
    (hc : Function.Injective c) :
    orbitCodim (genericRJCFMatrix ht a b c) = n := by
  rw [orbitCodim_eq_finrank_centralizer,
    (centralizerSubspace_genericRJCFMatrix_equiv ht hb hab hc).finrank_eq,
    Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_pi_fintype,
    Finset.sum_congr rfl fun i _ ↦ finrank_centralizerSubspace_realModalBlock (hb i).ne',
    Finset.sum_congr rfl fun j _ ↦ finrank_centralizerSubspace_diagonal_fin_one (c j)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  omega

/-- The real bundle codimension of any admissible generic RJCF matrix
`genericRJCFMatrix ht a b c` is `0`. -/
theorem bundleCodim_genericRJCFMatrix {n t : ℕ} (ht : 2 * t ≤ n)
    {a b : Fin t → ℝ} {c : Fin (n - 2 * t) → ℝ}
    (hb : ∀ i, 0 < b i) (hab : Function.Injective (fun i ↦ (a i, b i)))
    (hc : Function.Injective c) :
    bundleCodim (genericRJCFMatrix ht a b c) = 0 := by
  have hself : genericRJCFMatrix ht a b c ∈ realBundle (genericRJCFMatrix ht a b c) :=
    mem_realBundle_self _
  rw [bundleCodim_def, orbitCodim_genericRJCFMatrix ht hb hab hc,
    distinctConjPairCount_of_mem_realBundle_generic ht hb hab hc hself,
    distinctRealEigCount_of_mem_realBundle_generic ht hb hab hc hself]
  omega

/-- Every matrix in the `t`-th generic real similarity bundle has bundle codimension `0`. -/
theorem bundleCodim_eq_zero_of_mem_realBundle_generic {n t : ℕ} (ht : 2 * t ≤ n)
    {a₀ b₀ : Fin t → ℝ} (hb₀ : ∀ i, 0 < b₀ i)
    (hab₀ : Function.Injective (fun i ↦ (a₀ i, b₀ i)))
    {c₀ : Fin (n - 2 * t) → ℝ} (hc₀ : Function.Injective c₀)
    {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M ∈ realBundle (genericRJCFMatrix ht a₀ b₀ c₀)) :
    bundleCodim M = 0 := by
  obtain ⟨a, b, c, hb, hab, hc, horb⟩ :=
    (mem_realBundle_genericRJCFMatrix_iff ht hb₀ hab₀ hc₀).mp hM
  rw [← bundleCodim_eq_of_isSimilar ((mem_realOrbit_iff _ _).mp horb)]
  exact bundleCodim_genericRJCFMatrix ht hb hab hc

end Codimension

end Papers.arxiv_2601_15033

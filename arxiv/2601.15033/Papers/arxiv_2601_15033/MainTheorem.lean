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

public import PaperLib.Analysis.Matrix.EigenvalueContinuity
public import Papers.arxiv_2601_15033.Bundles
public import Papers.arxiv_2601_15033.Perturbation
public import Papers.arxiv_2601_15033.RealEigenvaluesLemma

/-!
# Generic Real Jordan Canonical Forms (Theorem 3.2)

Formalizes Theorem `\ref{main.th}` and the open-dense genericity corollaries from Section 3 of
De Terán and Dopico, *Generic real Jordan canonical forms* (`arXiv:2601.15033`):

- **`disjoint_realBundle_closure_genericRJCF_of_ne`** (`\ref{main.th}`(ii)): for $t \ne t'$,
  the `t`-th generic real similarity bundle has empty intersection with the closure of the `t'`-th
  generic real similarity bundle.
- **`isOpen_realBundle_genericRJCF`** (`\ref{main.th}`(iii)) and
  **`exists_l2OpNorm_ball_subset_realBundle_genericRJCF`**: every generic real similarity bundle is
  open in `Matrix (Fin n) (Fin n) ℝ`, with explicit `Matrix.l2OpNorm` neighborhoods around every
  member.
- **`isOpen_iUnion_genericRJCF`**, **`dense_iUnion_genericRJCF`**: the union of the
  $\lfloor n / 2 \rfloor + 1$ generic bundles is open and dense in `Matrix (Fin n) (Fin n) ℝ`.
- **`theorem_main`**: combined statement of `\eqref{mainid}` and parts `(i)`, `(ii)`, `(iii)` of
  Theorem `\ref{main.th}`.
- **`theorem_main_nonvacuity`**: joint non-vacuity and concrete `2 × 2` and `3 × 3` matrix
  inhabitants across distinct generic bundles.

## Main declarations

* `Papers.arxiv_2601_15033.disjoint_realBundle_closure_genericRJCF_of_ne`
* `Papers.arxiv_2601_15033.disjoint_realBundle_genericRJCF_of_ne`
* `Papers.arxiv_2601_15033.isOpen_realBundle_genericRJCF`
* `Papers.arxiv_2601_15033.exists_l2OpNorm_ball_subset_realBundle_genericRJCF`
* `Papers.arxiv_2601_15033.isOpen_iUnion_genericRJCF`
* `Papers.arxiv_2601_15033.dense_iUnion_genericRJCF`
* `Papers.arxiv_2601_15033.theorem_main`
* `Papers.arxiv_2601_15033.theorem_main_nonvacuity`
-/

public section

noncomputable section

open Finset Polynomial Topology

namespace Papers.arxiv_2601_15033

/-! ### 1. Disjointness of Generic Bundles and Closures (`\ref{main.th}`(ii)) -/

section MainParts

/-- Part `(ii)` of Theorem `\ref{main.th}`: for `t ≠ t'`, the `t`-th generic real similarity
bundle has empty intersection with the closure of the `t'`-th generic real similarity bundle. -/
theorem disjoint_realBundle_closure_genericRJCF_of_ne {n t t' : ℕ}
    (ht : t ≤ n / 2) (ht' : t' ≤ n / 2) (hne : t ≠ t')
    {a b : Fin t → ℝ} (hb : ∀ i, 0 < b i) (hab : Function.Injective (fun i ↦ (a i, b i)))
    {c : Fin (n - 2 * t) → ℝ} (hc : Function.Injective c)
    {a' b' : Fin t' → ℝ} (hb' : ∀ i, 0 < b' i) (c' : Fin (n - 2 * t') → ℝ) :
    realBundle (genericRJCFMatrix (by omega : 2 * t ≤ n) a b c) ∩
      closure (realBundle (genericRJCFMatrix (by omega : 2 * t' ≤ n) a' b' c')) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro A ⟨hA_mem, hA_clos⟩
  have hcard : A.charpoly.roots.card = n - 2 * t :=
    charpoly_roots_card_of_mem_realBundle_generic (by omega) hb hab hc hA_mem
  have hnodup : (A.map (algebraMap ℝ ℂ)).charpoly.roots.Nodup :=
    nodup_roots_charpoly_map_complex_of_mem_realBundle_generic (by omega) hb hab hc hA_mem
  have hge : n - 2 * t' ≤ A.charpoly.roots.card :=
    card_roots_charpoly_ge_of_mem_closure_generic ht' hb' c' hA_clos
  have hlt : n - 2 * t' < A.charpoly.roots.card := by omega
  exact not_nodup_roots_charpoly_map_complex_of_lt_mem_closure_generic ht' hb' c' hA_clos hlt
    hnodup

/-- Any two distinct generic real similarity bundles (`t ≠ t'`) are disjoint. -/
theorem disjoint_realBundle_genericRJCF_of_ne {n t t' : ℕ}
    (ht : t ≤ n / 2) (ht' : t' ≤ n / 2) (hne : t ≠ t')
    {a b : Fin t → ℝ} (hb : ∀ i, 0 < b i) (hab : Function.Injective (fun i ↦ (a i, b i)))
    {c : Fin (n - 2 * t) → ℝ} (hc : Function.Injective c)
    {a' b' : Fin t' → ℝ} (hb' : ∀ i, 0 < b' i) (c' : Fin (n - 2 * t') → ℝ) :
    Disjoint
      (realBundle (genericRJCFMatrix (by omega : 2 * t ≤ n) a b c))
      (realBundle (genericRJCFMatrix (by omega : 2 * t' ≤ n) a' b' c')) := by
  rw [Set.disjoint_iff_inter_eq_empty]
  have hsub :
      realBundle (genericRJCFMatrix (by omega : 2 * t ≤ n) a b c) ∩
        realBundle (genericRJCFMatrix (by omega : 2 * t' ≤ n) a' b' c') ⊆
      realBundle (genericRJCFMatrix (by omega : 2 * t ≤ n) a b c) ∩
        closure (realBundle (genericRJCFMatrix (by omega : 2 * t' ≤ n) a' b' c')) :=
    Set.inter_subset_inter_right _ subset_closure
  rw [disjoint_realBundle_closure_genericRJCF_of_ne ht ht' hne hb hab hc hb' c'] at hsub
  exact Set.eq_empty_of_subset hsub rfl

/-! ### 2. Openness of Generic Bundles (`\ref{main.th}`(iii)) -/

/-- Part `(iii)` of Theorem `\ref{main.th}`: every generic real similarity bundle is open in the
Euclidean topology of `Matrix (Fin n) (Fin n) ℝ`. -/
theorem isOpen_realBundle_genericRJCF {n t₀ : ℕ} (ht₀ : t₀ ≤ n / 2)
    {a₀ b₀ : Fin t₀ → ℝ} (hb₀ : ∀ i, 0 < b₀ i)
    (hab₀ : Function.Injective (fun i ↦ (a₀ i, b₀ i)))
    {c₀ : Fin (n - 2 * t₀) → ℝ} (hc₀ : Function.Injective c₀) :
    IsOpen (realBundle (genericRJCFMatrix (by omega : 2 * t₀ ≤ n) a₀ b₀ c₀)) := by
  rw [isOpen_iff_mem_nhds]
  intro M hM
  have hnodup : (M.map (algebraMap ℝ ℂ)).charpoly.roots.Nodup :=
    nodup_roots_charpoly_map_complex_of_mem_realBundle_generic (by omega) hb₀ hab₀ hc₀ hM
  let U : Set (Matrix (Fin n) (Fin n) ℝ) :=
    {A : Matrix (Fin n) (Fin n) ℝ | (A.map (algebraMap ℝ ℂ)).charpoly.roots.Nodup}
  have hU_open : IsOpen U := Matrix.isOpen_setOf_nodup_roots_charpoly_real (Fin n)
  let B_can : ℕ → Set (Matrix (Fin n) (Fin n) ℝ) := fun t ↦
    if ht : 2 * t ≤ n then
      realBundle (genericRJCFMatrix ht (canonicalGenericA t)
        (canonicalGenericB t) (canonicalGenericC n t))
    else ∅
  let S : Finset ℕ := (Finset.range (n / 2 + 1)).erase t₀
  let F : Set (Matrix (Fin n) (Fin n) ℝ) := ⋃ t ∈ S, closure (B_can t)
  have hF_closed : IsClosed F :=
    isClosed_biUnion_finset fun t _ ↦ isClosed_closure
  have hM_not_F : M ∉ F := by
    intro hMF
    simp only [F, Set.mem_iUnion, exists_prop] at hMF
    rcases hMF with ⟨t, htS, ht_clos⟩
    have hne : t₀ ≠ t := (Finset.mem_erase.mp htS).1.symm
    have hlt : t < n / 2 + 1 := Finset.mem_range.mp (Finset.mem_erase.mp htS).2
    have ht : t ≤ n / 2 := Nat.lt_succ_iff.mp hlt
    have ht2 : 2 * t ≤ n := by omega
    have ht_clos' :
        M ∈ closure (realBundle (genericRJCFMatrix ht2 (canonicalGenericA t)
          (canonicalGenericB t) (canonicalGenericC n t))) := by
      simpa [B_can, ht2] using ht_clos
    have hdisj := disjoint_realBundle_closure_genericRJCF_of_ne ht₀ ht hne hb₀ hab₀ hc₀
      (a' := canonicalGenericA t) (b' := canonicalGenericB t)
      (canonicalGenericB_pos t) (canonicalGenericC n t)
    have hinter : M ∈
        realBundle (genericRJCFMatrix (by omega : 2 * t₀ ≤ n) a₀ b₀ c₀) ∩
          closure (realBundle (genericRJCFMatrix ht2 (canonicalGenericA t)
            (canonicalGenericB t) (canonicalGenericC n t))) :=
      ⟨hM, ht_clos'⟩
    rw [hdisj] at hinter
    exact hinter
  have hW_open : IsOpen (U ∩ Fᶜ) := hU_open.inter hF_closed.isOpen_compl
  have hM_W : M ∈ U ∩ Fᶜ := ⟨hnodup, hM_not_F⟩
  refine mem_nhds_iff.mpr ⟨U ∩ Fᶜ, ?_, hW_open, hM_W⟩
  intro A ⟨hA_nodup, hA_not_F⟩
  obtain ⟨t, ht2, hA_mem⟩ := exists_genericRJCFMatrix_of_nodup hA_nodup
  have ht_le : t ≤ n / 2 := by omega
  have ht_eq : t = t₀ := by
    by_contra hne
    have htS : t ∈ S := Finset.mem_erase.mpr ⟨hne, Finset.mem_range.mpr (by omega)⟩
    apply hA_not_F
    simp only [F, Set.mem_iUnion, exists_prop]
    exact ⟨t, htS, subset_closure (by simpa [B_can, ht2] using hA_mem)⟩
  subst ht_eq
  rwa [realBundle_genericRJCFMatrix_eq (by omega : 2 * t ≤ n)
    (canonicalGenericB_pos t) (injective_canonicalGenericAB t) (injective_canonicalGenericC n t)
    hb₀ hab₀ hc₀] at hA_mem

/-- Explicit `ℓ²` operator-norm ball openness for generic bundles (matching the spectral-norm ball
$B(M, \varepsilon)$ used in the proof of `\ref{main.th}`(iii)). -/
theorem exists_l2OpNorm_ball_subset_realBundle_genericRJCF {n t₀ : ℕ} (ht₀ : t₀ ≤ n / 2)
    {a₀ b₀ : Fin t₀ → ℝ} (hb₀ : ∀ i, 0 < b₀ i)
    (hab₀ : Function.Injective (fun i ↦ (a₀ i, b₀ i)))
    {c₀ : Fin (n - 2 * t₀) → ℝ} (hc₀ : Function.Injective c₀)
    {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M ∈ realBundle (genericRJCFMatrix (by omega : 2 * t₀ ≤ n) a₀ b₀ c₀)) :
    ∃ ε > 0, ∀ A : Matrix (Fin n) (Fin n) ℝ,
      Matrix.l2OpNorm (A - M) < ε →
      A ∈ realBundle (genericRJCFMatrix (by omega : 2 * t₀ ≤ n) a₀ b₀ c₀) :=
  Matrix.exists_pos_l2_opNorm_ball_subset_nhds
    ((isOpen_realBundle_genericRJCF ht₀ hb₀ hab₀ hc₀).mem_nhds hM)

/-! ### 3. Open and Dense Union, Full Theorem `\ref{main.th}`, and Non-Vacuity -/

/-- The union of the $\lfloor n / 2 \rfloor + 1$ generic real similarity bundles is open in
`Matrix (Fin n) (Fin n) ℝ`. -/
theorem isOpen_iUnion_genericRJCF {n : ℕ}
    (a b : ∀ t : ℕ, Fin t → ℝ) (c : ∀ t : ℕ, Fin (n - 2 * t) → ℝ)
    (hb : ∀ t, 2 * t ≤ n → ∀ i, 0 < b t i)
    (hab : ∀ t, 2 * t ≤ n → Function.Injective (fun i ↦ (a t i, b t i)))
    (hc : ∀ t, 2 * t ≤ n → Function.Injective (c t)) :
    IsOpen (⋃ (t : ℕ) (_ : t ≤ n / 2),
      realBundle (genericRJCFMatrix (by omega : 2 * t ≤ n) (a t) (b t) (c t))) := by
  refine isOpen_iUnion fun t ↦ isOpen_iUnion fun ht ↦ ?_
  exact isOpen_realBundle_genericRJCF ht (hb t (by omega)) (hab t (by omega)) (hc t (by omega))

/-- The union of the $\lfloor n / 2 \rfloor + 1$ generic real similarity bundles is dense in
`Matrix (Fin n) (Fin n) ℝ`. -/
theorem dense_iUnion_genericRJCF {n : ℕ}
    (a b : ∀ t : ℕ, Fin t → ℝ) (c : ∀ t : ℕ, Fin (n - 2 * t) → ℝ)
    (hb : ∀ t, 2 * t ≤ n → ∀ i, 0 < b t i)
    (hab : ∀ t, 2 * t ≤ n → Function.Injective (fun i ↦ (a t i, b t i)))
    (hc : ∀ t, 2 * t ≤ n → Function.Injective (c t)) :
    Dense (⋃ (t : ℕ) (_ : t ≤ n / 2),
      realBundle (genericRJCFMatrix (by omega : 2 * t ≤ n) (a t) (b t) (c t))) := by
  rw [dense_iff_closure_eq]
  let B : ℕ → Set (Matrix (Fin n) (Fin n) ℝ) := fun t ↦
    if ht : 2 * t ≤ n then realBundle (genericRJCFMatrix ht (a t) (b t) (c t)) else ∅
  have hunion_eq :
      (⋃ (t : ℕ) (_ : t ≤ n / 2),
        realBundle (genericRJCFMatrix (by omega : 2 * t ≤ n) (a t) (b t) (c t))) =
      ⋃ t ∈ (Finset.range (n / 2 + 1) : Set ℕ), B t := by
    ext M
    simp only [Set.mem_iUnion, exists_prop, Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff]
    constructor
    · rintro ⟨t, ht, hM⟩
      exact ⟨t, ht, by simpa [B, show 2 * t ≤ n by omega] using hM⟩
    · rintro ⟨t, ht, hM⟩
      have ht2 : 2 * t ≤ n := by omega
      exact ⟨t, ht, by simpa [B, ht2] using hM⟩
  have hclos_eq :
      (⋃ t ∈ (Finset.range (n / 2 + 1) : Set ℕ), closure (B t)) =
      ⋃ (t : ℕ) (_ : t ≤ n / 2),
        closure (realBundle (genericRJCFMatrix (by omega : 2 * t ≤ n) (a t) (b t) (c t))) := by
    ext M
    simp only [Set.mem_iUnion, exists_prop, Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff]
    constructor
    · rintro ⟨t, ht, hM⟩
      have ht2 : 2 * t ≤ n := by omega
      exact ⟨t, ht, by simpa [B, ht2] using hM⟩
    · rintro ⟨t, ht, hM⟩
      exact ⟨t, ht, by simpa [B, show 2 * t ≤ n by omega] using hM⟩
  rw [hunion_eq, (Finset.finite_toSet (Finset.range (n / 2 + 1))).closure_biUnion, hclos_eq,
    ← real_matrix_eq_iUnion_closure_genericRJCF a b c hb hab hc]

/-- **Theorem `\ref{main.th}`** (*Generic real Jordan canonical forms*): for any `n : ℕ` and any
admissible seed families `(a t, b t, c t)` (`0 ≤ t ≤ n / 2`, `0 < b t i`, pairwise distinct
conjugate pairs `(a t i, b t i)` and pairwise distinct real eigenvalues `c t i`),
1. (`\eqref{mainid}`) `Matrix (Fin n) (Fin n) ℝ` equals the finite union of closures of the
   `n / 2 + 1` generic real similarity bundles;
2. `(i)` every generic bundle has real bundle codimension `0`;
3. `(ii)` the `t`-th generic bundle is disjoint from the closure of the `t'`-th generic bundle for
   all `t ≠ t'`; and
4. `(iii)` every generic bundle is open in `Matrix (Fin n) (Fin n) ℝ`. -/
theorem theorem_main {n : ℕ}
    (a b : ∀ t : ℕ, Fin t → ℝ) (c : ∀ t : ℕ, Fin (n - 2 * t) → ℝ)
    (hb : ∀ t, 2 * t ≤ n → ∀ i, 0 < b t i)
    (hab : ∀ t, 2 * t ≤ n → Function.Injective (fun i ↦ (a t i, b t i)))
    (hc : ∀ t, 2 * t ≤ n → Function.Injective (c t)) :
    ((Set.univ : Set (Matrix (Fin n) (Fin n) ℝ)) =
      ⋃ (t : ℕ) (_ : t ≤ n / 2),
        closure (realBundle (genericRJCFMatrix (by omega : 2 * t ≤ n) (a t) (b t) (c t)))) ∧
    (∀ (t : ℕ) (ht : t ≤ n / 2),
      bundleCodim (genericRJCFMatrix (by omega : 2 * t ≤ n) (a t) (b t) (c t)) = 0) ∧
    (∀ (t t' : ℕ) (ht : t ≤ n / 2) (ht' : t' ≤ n / 2), t ≠ t' →
      realBundle (genericRJCFMatrix (by omega : 2 * t ≤ n) (a t) (b t) (c t)) ∩
        closure (realBundle (genericRJCFMatrix (by omega : 2 * t' ≤ n)
          (a t') (b t') (c t'))) = ∅) ∧
    (∀ (t : ℕ) (ht : t ≤ n / 2),
      IsOpen (realBundle (genericRJCFMatrix (by omega : 2 * t ≤ n) (a t) (b t) (c t)))) :=
  ⟨real_matrix_eq_iUnion_closure_genericRJCF a b c hb hab hc,
   fun t ht ↦ bundleCodim_genericRJCFMatrix (by omega) (hb t (by omega)) (hab t (by omega))
     (hc t (by omega)),
   fun t t' ht ht' hne ↦ disjoint_realBundle_closure_genericRJCF_of_ne ht ht' hne
     (hb t (by omega)) (hab t (by omega)) (hc t (by omega)) (hb t' (by omega)) (c t'),
   fun t ht ↦ isOpen_realBundle_genericRJCF ht (hb t (by omega)) (hab t (by omega))
     (hc t (by omega))⟩

end MainParts

section NonVacuity

/-- Intended-domain joint non-vacuity for `theorem_main`: admissible seed families `(a, b, c)`
exist for every `n : ℕ`, and concrete non-degenerate `2 × 2` and `3 × 3` real matrices inhabit the
`t = 0` and `t = 1` generic bundles with bundle codimension `0`, while remaining separated across
distinct `t`. -/
theorem theorem_main_nonvacuity :
    (∀ n : ℕ, ∃ (a b : ∀ t : ℕ, Fin t → ℝ) (c : ∀ t : ℕ, Fin (n - 2 * t) → ℝ),
      (∀ t, 2 * t ≤ n → ∀ i, 0 < b t i) ∧
      (∀ t, 2 * t ≤ n → Function.Injective (fun i ↦ (a t i, b t i))) ∧
      (∀ t, 2 * t ≤ n → Function.Injective (c t))) ∧
    (let M₂₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0, 1]
     let M₂₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.realModalBlock 0 1
     M₂₀ ∈ realBundle (genericRJCFMatrix (n := 2) (t := 0) (by omega)
       (canonicalGenericA 0) (canonicalGenericB 0) (canonicalGenericC 2 0)) ∧
     M₂₁ ∈ realBundle (genericRJCFMatrix (n := 2) (t := 1) (by omega)
       (canonicalGenericA 1) (canonicalGenericB 1) (canonicalGenericC 2 1)) ∧
     bundleCodim M₂₀ = 0 ∧
     bundleCodim M₂₁ = 0 ∧
     M₂₁ ∉ realBundle (genericRJCFMatrix (n := 2) (t := 0) (by omega)
       (canonicalGenericA 0) (canonicalGenericB 0) (canonicalGenericC 2 0))) ∧
    (let M₃₁ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![1, 1, 2], ![0, 3, 0], ![-2, 0, 1]]
     M₃₁ ∈ realBundle (genericRJCFMatrix (n := 3) (t := 1) (by omega)
       (canonicalGenericA 1) (canonicalGenericB 1) (canonicalGenericC 3 1)) ∧
     bundleCodim M₃₁ = 0 ∧
     M₃₁ ∉ realBundle (genericRJCFMatrix (n := 3) (t := 0) (by omega)
       (canonicalGenericA 0) (canonicalGenericB 0) (canonicalGenericC 3 0))) := by
  refine ⟨fun n ↦ ⟨canonicalGenericA, canonicalGenericB, canonicalGenericC n,
    fun t _ i ↦ canonicalGenericB_pos t i,
    fun t _ ↦ injective_canonicalGenericAB t,
    fun t _ ↦ injective_canonicalGenericC n t⟩, ?_, ?_⟩
  · dsimp only
    let M₂₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0, 1]
    let M₂₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.realModalBlock 0 1
    have hM₂₀_eq : M₂₀ = genericRJCFMatrix (n := 2) (t := 0) (by omega)
        Fin.elim0 Fin.elim0 ![0, 1] := by
      ext i j
      rw [genericRJCFMatrix_def]
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
      have h0 :
          (finSumFinEquiv : Fin (2 * 0) ⊕ Fin (2 - 2 * 0) ≃ Fin (2 * 0 + (2 - 2 * 0))).symm 0 =
          Sum.inr 0 := rfl
      have h1 :
          (finSumFinEquiv : Fin (2 * 0) ⊕ Fin (2 - 2 * 0) ≃ Fin (2 * 0 + (2 - 2 * 0))).symm 1 =
          Sum.inr 1 := rfl
      fin_cases i <;> fin_cases j <;> simp [M₂₀, h0, h1]
    have hM₂₀_mem : M₂₀ ∈ realBundle (genericRJCFMatrix (n := 2) (t := 0) (by omega)
        (canonicalGenericA 0) (canonicalGenericB 0) (canonicalGenericC 2 0)) := by
      rw [mem_realBundle_genericRJCFMatrix_iff (by omega) (canonicalGenericB_pos 0)
        (injective_canonicalGenericAB 0) (injective_canonicalGenericC 2 0)]
      refine ⟨Fin.elim0, Fin.elim0, ![0, 1], fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, ?_, ?_⟩
      · intro i j hij
        fin_cases i <;> fin_cases j <;> simp_all
      · rw [hM₂₀_eq]
        exact mem_realOrbit_self _
    have hM₂₁_eq : M₂₁ = genericRJCFMatrix (n := 2) (t := 1) (by omega)
        ![0] ![1] Fin.elim0 := by
      ext i j
      rw [genericRJCFMatrix_def]
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
      have h0 :
          (finSumFinEquiv : Fin (2 * 1) ⊕ Fin (2 - 2 * 1) ≃ Fin (2 * 1 + (2 - 2 * 1))).symm 0 =
          Sum.inl 0 := rfl
      have h1 :
          (finSumFinEquiv : Fin (2 * 1) ⊕ Fin (2 - 2 * 1) ≃ Fin (2 * 1 + (2 - 2 * 1))).symm 1 =
          Sum.inl 1 := rfl
      fin_cases i <;> fin_cases j <;> simp [M₂₁, h0, h1, Matrix.sigmaBlockDiag_fin_one]
    have hM₂₁_mem : M₂₁ ∈ realBundle (genericRJCFMatrix (n := 2) (t := 1) (by omega)
        (canonicalGenericA 1) (canonicalGenericB 1) (canonicalGenericC 2 1)) := by
      rw [mem_realBundle_genericRJCFMatrix_iff (by omega) (canonicalGenericB_pos 1)
        (injective_canonicalGenericAB 1) (injective_canonicalGenericC 2 1)]
      refine ⟨![0], ![1], Fin.elim0, ?_, ?_, fun i ↦ Fin.elim0 i, ?_⟩
      · intro i; fin_cases i; norm_num
      · intro i j _; fin_cases i; fin_cases j; rfl
      · rw [hM₂₁_eq]
        exact mem_realOrbit_self _
    have hcod₀ : bundleCodim M₂₀ = 0 :=
      bundleCodim_eq_zero_of_mem_realBundle_generic (n := 2) (t := 0) (by omega)
        (canonicalGenericB_pos 0) (injective_canonicalGenericAB 0)
        (injective_canonicalGenericC 2 0) hM₂₀_mem
    have hcod₁ : bundleCodim M₂₁ = 0 :=
      bundleCodim_eq_zero_of_mem_realBundle_generic (n := 2) (t := 1) (by omega)
        (canonicalGenericB_pos 1) (injective_canonicalGenericAB 1)
        (injective_canonicalGenericC 2 1) hM₂₁_mem
    have hnot : M₂₁ ∉ realBundle (genericRJCFMatrix (n := 2) (t := 0) (by omega)
        (canonicalGenericA 0) (canonicalGenericB 0) (canonicalGenericC 2 0)) := by
      intro hmem0
      have hdisj := disjoint_realBundle_genericRJCF_of_ne (n := 2) (t := 1) (t' := 0)
        (by omega) (by omega) (by decide)
        (canonicalGenericB_pos 1) (injective_canonicalGenericAB 1)
        (injective_canonicalGenericC 2 1)
        (a' := canonicalGenericA 0) (b' := canonicalGenericB 0)
        (canonicalGenericB_pos 0) (canonicalGenericC 2 0)
      exact Set.disjoint_left.mp hdisj hM₂₁_mem hmem0
    exact ⟨hM₂₀_mem, hM₂₁_mem, hcod₀, hcod₁, hnot⟩
  · dsimp only
    let M₃₁ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![1, 1, 2], ![0, 3, 0], ![-2, 0, 1]]
    have hchar : M₃₁.charpoly = ((X - C 1) ^ 2 + C (2 ^ 2)) * (X - C 3) := by
      have h00 : M₃₁ 0 0 = 1 := rfl
      have h01 : M₃₁ 0 1 = 1 := rfl
      have h02 : M₃₁ 0 2 = 2 := rfl
      have h10 : M₃₁ 1 0 = 0 := rfl
      have h11 : M₃₁ 1 1 = 3 := rfl
      have h12 : M₃₁ 1 2 = 0 := rfl
      have h20 : M₃₁ 2 0 = -2 := rfl
      have h21 : M₃₁ 2 1 = 0 := rfl
      have h22 : M₃₁ 2 2 = 1 := rfl
      rw [Matrix.charpoly, Matrix.det_fin_three]
      simp only [Matrix.charmatrix_apply, Matrix.diagonal_apply, Fin.isValue, ↓reduceIte,
        Fin.reduceEq, h00, h01, h02, h10, h11, h12, h20, h21, h22, map_zero, map_one,
        sub_zero, zero_sub]
      simp only [map_neg, map_pow, map_ofNat]
      ring
    have hcharC : (M₃₁.map (algebraMap ℝ ℂ)).charpoly =
        (X - C ((1 : ℂ) + (2 : ℂ) * Complex.I)) * (X - C ((1 : ℂ) - (2 : ℂ) * Complex.I)) *
          (X - C (3 : ℂ)) := by
      rw [Matrix.charpoly_map, hchar, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow,
        Polynomial.map_sub, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
        Polynomial.map_C, Polynomial.map_C]
      simp only [Complex.coe_algebraMap, Complex.ofReal_one, Complex.ofReal_pow,
        Complex.ofReal_ofNat]
      congr 1
      have hI : C (Complex.I : ℂ) ^ 2 = -1 := by
        rw [← map_pow, Complex.I_sq, map_neg, map_one]
      have h1 : (X - C (1 : ℂ)) ^ 2 + C ((2 : ℂ) ^ 2) =
          X ^ 2 - 2 * X + 5 := by
        simp only [map_pow, map_one, map_ofNat]
        ring
      have h2 : (X - C ((1 : ℂ) + (2 : ℂ) * Complex.I)) *
          (X - C ((1 : ℂ) - (2 : ℂ) * Complex.I)) =
          X ^ 2 - 2 * X + (1 - 4 * C (Complex.I : ℂ) ^ 2) := by
        simp only [map_add, map_sub, map_mul, map_one, map_ofNat]
        ring
      rw [h1, h2, hI]
      ring
    have hrootsC : (M₃₁.map (algebraMap ℝ ℂ)).charpoly.roots =
        ({(1 : ℂ) + 2 * Complex.I, (1 : ℂ) - 2 * Complex.I, (3 : ℂ)} : Multiset ℂ) := by
      have hne1 : (X - C ((1 : ℂ) + (2 : ℂ) * Complex.I)) *
          (X - C ((1 : ℂ) - (2 : ℂ) * Complex.I)) ≠ 0 :=
        mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)
      have hne : ((X - C ((1 : ℂ) + (2 : ℂ) * Complex.I)) *
          (X - C ((1 : ℂ) - (2 : ℂ) * Complex.I))) * (X - C (3 : ℂ)) ≠ 0 :=
        mul_ne_zero hne1 (Polynomial.X_sub_C_ne_zero _)
      rw [hcharC, Polynomial.roots_mul hne, Polynomial.roots_mul hne1,
        Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
      simp only [Multiset.insert_eq_cons]
      rfl
    have hnodup : (M₃₁.map (algebraMap ℝ ℂ)).charpoly.roots.Nodup := by
      rw [hrootsC, Multiset.nodup_iff_count_le_one]
      intro z
      have h12 : (1 : ℂ) + 2 * Complex.I ≠ (1 : ℂ) - 2 * Complex.I := by
        intro h; have him := congrArg Complex.im h; simp at him; norm_num at him
      have h13 : (1 : ℂ) + 2 * Complex.I ≠ (3 : ℂ) := by
        intro h; have him := congrArg Complex.im h; simp at him
      have h23 : (1 : ℂ) - 2 * Complex.I ≠ (3 : ℂ) := by
        intro h; have him := congrArg Complex.im h; simp at him
      by_cases hz1 : z = (1 : ℂ) + 2 * Complex.I
      · subst hz1; simp [h12, h13]
      · by_cases hz2 : z = (1 : ℂ) - 2 * Complex.I
        · subst hz2; simp [h12.symm, h23]
        · by_cases hz3 : z = (3 : ℂ)
          · subst hz3; simp [h13.symm, h23.symm]
          · simp [hz1, hz2, hz3]
    have hrootsR : M₃₁.charpoly.roots = ({3} : Multiset ℝ) := by
      have hne1 : (X - C (1 : ℝ)) ^ 2 + C (2 ^ 2) ≠ 0 := fun h0 ↦ by
        have hv := congrArg (fun p : ℝ[X] ↦ p.eval 1) h0
        simp at hv
      have hne : ((X - C (1 : ℝ)) ^ 2 + C (2 ^ 2)) * (X - C (3 : ℝ)) ≠ 0 :=
        mul_ne_zero hne1 (Polynomial.X_sub_C_ne_zero 3)
      have hno : ((X - C (1 : ℝ)) ^ 2 + C (2 ^ 2)).roots = 0 := by
        rw [Multiset.eq_zero_iff_forall_notMem]
        intro x hx
        have hev := (Polynomial.mem_roots hne1).mp hx
        rw [Polynomial.IsRoot.def] at hev
        simp only [eval_add, eval_pow, eval_sub, eval_X, eval_C] at hev
        nlinarith [sq_nonneg (x - 1)]
      rw [hchar, Polynomial.roots_mul hne, hno, zero_add, Polynomial.roots_X_sub_C]
    obtain ⟨t, ht2, hM₃₁_mem⟩ := exists_genericRJCFMatrix_of_nodup hnodup
    have hcard_t := charpoly_roots_card_of_mem_realBundle_generic ht2
      (canonicalGenericB_pos t) (injective_canonicalGenericAB t)
      (injective_canonicalGenericC 3 t) hM₃₁_mem
    have hcard_3 : M₃₁.charpoly.roots.card = 1 := by rw [hrootsR]; rfl
    have ht1 : t = 1 := by omega
    subst ht1
    have hcod : bundleCodim M₃₁ = 0 :=
      bundleCodim_eq_zero_of_mem_realBundle_generic (n := 3) (t := 1) (by omega)
        (canonicalGenericB_pos 1) (injective_canonicalGenericAB 1)
        (injective_canonicalGenericC 3 1) hM₃₁_mem
    have hnot : M₃₁ ∉ realBundle (genericRJCFMatrix (n := 3) (t := 0) (by omega)
        (canonicalGenericA 0) (canonicalGenericB 0) (canonicalGenericC 3 0)) := by
      intro hmem0
      have hdisj := disjoint_realBundle_genericRJCF_of_ne (n := 3) (t := 1) (t' := 0)
        (by omega) (by omega) (by decide)
        (canonicalGenericB_pos 1) (injective_canonicalGenericAB 1)
        (injective_canonicalGenericC 3 1)
        (a' := canonicalGenericA 0) (b' := canonicalGenericB 0)
        (canonicalGenericB_pos 0) (canonicalGenericC 3 0)
      exact Set.disjoint_left.mp hdisj hM₃₁_mem hmem0
    exact ⟨hM₃₁_mem, hcod, hnot⟩

end NonVacuity

end Papers.arxiv_2601_15033

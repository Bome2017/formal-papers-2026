module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keshab Chandra Bakshi, Indrajit Ghosh,
   Sumit Kumar, "A Complete Characterization of Regular Inclusions of Finite Dimensional
   $C^*$-algebras", arXiv:2608.04572, https://arxiv.org/abs/2608.04572. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_04572.GeneralCharacterization

/-!
# Abstract Finite-Dimensional Regular Inclusions and Faithful Block-Diagonal Form

Formalizes the faithful-column reduction of multi-matrix inclusions together with the abstract
finite-dimensional versions of Theorem B (Theorem 5.11), Corollary 5.12, Theorem C (Theorem 5.13),
and Corollary 4.13 of Bakshi, Ghosh, and Kumar (`arXiv:2608.04572`) under standard Lean axioms:
- Every unital $*$-subalgebra $B \subseteq \mathrm{M}_{\vec{n}}(\mathbb{C})$ ($n_i > 0$) is
  unitarily conjugate to `inclusionSubalgebra d Λ hΛ` with positive block sizes $d_j > 0$ and
  no all-zero columns (`exists_unitary_conj_inclusionSubalgebra_pos_col`), yielding the strict
  nonempty-block permutation characterization
  (`isRegular_subalgebra_multiMatrix_iff_exists_perm_blockDiagonal_pos`).
- Every unital inclusion $B \subseteq A$ of arbitrary finite-dimensional complex $C^*$-algebras
  ($A : \mathrm{Type}\,u$) admits a faithful inclusion-matrix presentation
  (`exists_starAlgEquiv_inclusionSubalgebra_of_finiteDimensional`) and satisfies the general
  regularity, block-diagonal permutation, unitary regularity, and homogeneous-coincidence theorems.

## Main declarations

- `exists_unitary_conj_inclusionSubalgebra_pos_col`,
  `isRegular_subalgebra_multiMatrix_iff_exists_perm_blockDiagonal_pos`.
- `exists_starAlgEquiv_inclusionSubalgebra_of_finiteDimensional`,
  `isRegular_of_inclusion_map_eq`,
  `isRegular_of_inclusion_map_eq_iff_exists_perm_blockDiagonal_pos`,
  `isUnitaryRegular_of_inclusion_map_eq`.
- `isRegular_of_finiteDimensional_iff`,
  `isRegular_of_finiteDimensional_iff_exists_perm_blockDiagonal_pos`,
  `isUnitaryRegular_of_finiteDimensional_iff`.
- `isHomogeneousCStarAlgebra_of_inclusion_map_eq`,
  `isRegular_iff_isUnitaryRegular_of_isHomogeneousCStarAlgebra_of_finiteDimensional`,
  `homogeneous_finiteDimensional_regularity_tfae`.

## Source correspondence

- `sections/char_reg_sub_gen.tex`:
  - Theorem B / Theorem 5.11: `isRegular_of_inclusion_map_eq`,
    `isRegular_of_finiteDimensional_iff`.
  - Corollary 5.12 (`lines 293–295`):
    `isRegular_subalgebra_multiMatrix_iff_exists_perm_blockDiagonal_pos`,
    `isRegular_of_inclusion_map_eq_iff_exists_perm_blockDiagonal_pos`,
    `isRegular_of_finiteDimensional_iff_exists_perm_blockDiagonal_pos`.
  - Theorem C / Theorem 5.13:
    `isUnitaryRegular_of_inclusion_map_eq`, `isUnitaryRegular_of_finiteDimensional_iff`.
- `sections/char_reg_sub_mn.tex`:
  - `\label{cor:hom-imply-reg-coincide}` (abstract finite-dimensional generalization):
    `isRegular_iff_isUnitaryRegular_of_isHomogeneousCStarAlgebra_of_finiteDimensional`,
    `homogeneous_finiteDimensional_regularity_tfae`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped ComplexOrder InnerProductSpace Matrix

namespace Papers.arxiv_2608_04572

/-! ### Permutation Unitaries and Positive-Column Reduction -/

section PositiveColumnReduction

private def permUnitary {m : ℕ} (σ : Fin m ≃ Fin m) :
    unitary (CStarMatrix (Fin m) (Fin m) ℂ) :=
  ⟨CStarMatrix.ofMatrix fun u v ↦ if σ v = u then 1 else 0, by
    rw [Unitary.mem_iff]
    refine ⟨?_, ?_⟩
    · ext a b
      rw [CStarMatrix.mul_apply, CStarMatrix.one_apply]
      change ∑ k : Fin m, star (if σ a = k then (1 : ℂ) else 0) *
          (if σ b = k then (1 : ℂ) else 0) = if a = b then 1 else 0
      rw [Finset.sum_eq_single (σ a)]
      · by_cases hab : a = b
        · subst hab; simp
        · have hne : σ b ≠ σ a := fun h ↦ hab (σ.injective h).symm
          simp [hab, hne]
      · intro k _ hk; simp [Ne.symm hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    · ext u v
      rw [CStarMatrix.mul_apply, CStarMatrix.one_apply]
      change ∑ k : Fin m, (if σ k = u then (1 : ℂ) else 0) *
          star (if σ k = v then (1 : ℂ) else 0) = if u = v then 1 else 0
      rw [Finset.sum_eq_single (σ.symm u)]
      · by_cases huv : u = v
        · subst huv; simp
        · simp [huv]
      · intro k _ hk
        have hne : σ k ≠ u := fun h ↦ hk (σ.injective (by simpa using h))
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h⟩

private lemma conj_permUnitary_eq_reindexₐ {m : ℕ} (σ : Fin m ≃ Fin m)
    (M : CStarMatrix (Fin m) (Fin m) ℂ) :
    Unitary.conjStarAlgAut ℂ _ (permUnitary σ) M = CStarMatrix.reindexₐ ℂ ℂ σ M := by
  ext u v
  rw [Unitary.conjStarAlgAut_apply, CStarMatrix.mul_apply, Finset.sum_eq_single (σ.symm v)]
  · have hmul : ((permUnitary σ : CStarMatrix (Fin m) (Fin m) ℂ) * M) u (σ.symm v) =
        M (σ.symm u) (σ.symm v) := by
      rw [CStarMatrix.mul_apply, Finset.sum_eq_single (σ.symm u)]
      · change (if σ (σ.symm u) = u then (1 : ℂ) else 0) * M (σ.symm u) (σ.symm v) =
          M (σ.symm u) (σ.symm v)
        simp
      · intro a _ ha
        have hne : σ a ≠ u := fun h ↦ ha (σ.injective (by simpa using h))
        change (if σ a = u then (1 : ℂ) else 0) * M a (σ.symm v) = 0
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    change ((permUnitary σ : CStarMatrix (Fin m) (Fin m) ℂ) * M) u (σ.symm v) *
        star (if σ (σ.symm v) = v then (1 : ℂ) else 0) = M (σ.symm u) (σ.symm v)
    rw [hmul]; simp
  · intro b _ hb
    have hne : σ b ≠ v := fun h ↦ hb (σ.injective (by simpa using h))
    change ((permUnitary σ : CStarMatrix (Fin m) (Fin m) ℂ) * M) u b *
        star (if σ b = v then (1 : ℂ) else 0) = 0
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma sum_comp_outside_zero {k₁ k₂ m : ℕ} {d₂ p₂ : Fin k₂ → ℕ}
    {f : Fin k₁ → Fin k₂} (hf : Function.Injective f) {p₁ : Fin k₁ → ℕ}
    (hp_eq : ∀ q : Fin k₁, p₁ q = p₂ (f q))
    (hp_zero : ∀ j : Fin k₂, (∀ q : Fin k₁, f q ≠ j) → p₂ j = 0)
    (hn₂ : ∑ j : Fin k₂, d₂ j * p₂ j = m) :
    ∑ q : Fin k₁, d₂ (f q) * p₁ q = m := by
  classical
  calc ∑ q : Fin k₁, d₂ (f q) * p₁ q
      = ∑ q : Fin k₁, d₂ (f q) * p₂ (f q) := Finset.sum_congr rfl fun q _ ↦ by rw [hp_eq q]
    _ = ∑ j ∈ Finset.univ.image f, d₂ j * p₂ j :=
        (Finset.sum_image (f := fun j ↦ d₂ j * p₂ j) fun _ _ _ _ h ↦ hf h).symm
    _ = ∑ j : Fin k₂, d₂ j * p₂ j := Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ by
        rw [hp_zero j (fun q hfq ↦ hj (Finset.mem_image.mpr ⟨q, Finset.mem_univ q, hfq⟩)),
          mul_zero]
    _ = m := hn₂

private lemma exists_comp_eq_inj {k₁ k₂ : ℕ} (A : Fin k₂ → Type*) [∀ j, Zero (A j)]
    {f : Fin k₁ → Fin k₂} (hf : Function.Injective f) (y : ∀ q : Fin k₁, A (f q)) :
    ∃ x : ∀ j : Fin k₂, A j, ∀ q : Fin k₁, x (f q) = y q := by
  classical
  refine ⟨fun j ↦ if h : ∃ q : Fin k₁, f q = j then h.choose_spec ▸ y h.choose else 0,
    fun q₀ ↦ ?_⟩
  have hex : ∃ q : Fin k₁, f q = f q₀ := ⟨q₀, rfl⟩
  change (if h : ∃ q : Fin k₁, f q = f q₀ then h.choose_spec ▸ y h.choose else 0) = y q₀
  rw [dite_eq_left hex]
  generalize hex.choose = q₁, hex.choose_spec = hspec
  have hq : q₁ = q₀ := hf hspec
  subst hq
  have hr : hspec = rfl := Subsingleton.elim _ _
  rw [hr]

private noncomputable def posColIndexEquiv {k₁ k₂ : ℕ} (d₂ p₂ : Fin k₂ → ℕ)
    {f : Fin k₁ → Fin k₂} (hf : Function.Injective f) {p₁ : Fin k₁ → ℕ}
    (hp_eq : ∀ q : Fin k₁, p₁ q = p₂ (f q))
    (hp_zero : ∀ j : Fin k₂, (∀ q : Fin k₁, f q ≠ j) → p₂ j = 0) :
    (Σ u : (Σ q : Fin k₁, Fin (p₁ q)), Fin (d₂ (f u.1))) ≃
      (Σ v : (Σ j : Fin k₂, Fin (p₂ j)), Fin (d₂ v.1)) :=
  Equiv.ofBijective (fun s ↦ ⟨⟨f s.1.1, Fin.cast (hp_eq s.1.1) s.1.2⟩, s.2⟩)
    ⟨fun ⟨⟨q₁, t₁⟩, a₁⟩ ⟨⟨q₂, t₂⟩, a₂⟩ h ↦ by
      have hq : q₁ = q₂ := hf (congrArg (fun v : Σ w : (Σ j, Fin (p₂ j)), Fin (d₂ w.1) ↦ v.1.1) h)
      subst hq
      have ht_cast : Fin.cast (hp_eq q₁) t₁ = Fin.cast (hp_eq q₁) t₂ :=
        eq_of_heq (Sigma.mk.inj_iff.mp (congrArg Sigma.fst h)).2
      have ht : t₁ = t₂ := Fin.ext (by simpa using congrArg Fin.val ht_cast)
      subst ht
      have ha : a₁ = a₂ := eq_of_heq (Sigma.mk.inj_iff.mp h).2
      subst ha; rfl,
     fun ⟨⟨j, r⟩, a⟩ ↦ by
      obtain ⟨q, rfl⟩ : ∃ q : Fin k₁, f q = j := by
        by_contra h; push Not at h
        exact (Nat.zero_lt_of_lt r.isLt).ne' (hp_zero j h)
      refine ⟨⟨⟨q, Fin.cast (hp_eq q).symm r⟩, a⟩, ?_⟩
      exact Sigma.ext (Sigma.ext rfl (heq_of_eq (Fin.ext rfl))) (heq_of_eq rfl)⟩

private noncomputable def posColPerm {k₁ k₂ m : ℕ} (d₂ p₂ : Fin k₂ → ℕ)
    {f : Fin k₁ → Fin k₂} (hf : Function.Injective f) {p₁ : Fin k₁ → ℕ}
    (hp_eq : ∀ q : Fin k₁, p₁ q = p₂ (f q))
    (hp_zero : ∀ j : Fin k₂, (∀ q : Fin k₁, f q ≠ j) → p₂ j = 0)
    (hn₁ : ∑ q : Fin k₁, d₂ (f q) * p₁ q = m) (hn₂ : ∑ j : Fin k₂, d₂ j * p₂ j = m) :
    Fin m ≃ Fin m :=
  (CStarMatrix.bratteliBlockIndexEquiv p₁ (fun q ↦ d₂ (f q))
    (by simp_rw [Nat.mul_comm]; exact hn₁)).symm.trans
    ((posColIndexEquiv d₂ p₂ hf hp_eq hp_zero).trans
      (CStarMatrix.bratteliBlockIndexEquiv p₂ d₂ (by simp_rw [Nat.mul_comm]; exact hn₂)))

private lemma reindex_posCol_eq {k₁ k₂ m : ℕ} (d₂ p₂ : Fin k₂ → ℕ)
    {f : Fin k₁ → Fin k₂} (hf : Function.Injective f) {p₁ : Fin k₁ → ℕ}
    (hp_eq : ∀ q : Fin k₁, p₁ q = p₂ (f q))
    (hp_zero : ∀ j : Fin k₂, (∀ q : Fin k₁, f q ≠ j) → p₂ j = 0)
    (hn₁ : ∑ q : Fin k₁, d₂ (f q) * p₁ q = m) (hn₂ : ∑ j : Fin k₂, d₂ j * p₂ j = m)
    (x : CStarMatrix.MultiMatrixCStar d₂) :
    CStarMatrix.reindexₐ ℂ ℂ (posColPerm d₂ p₂ hf hp_eq hp_zero hn₁ hn₂)
      (blockDiagHom (fun q ↦ d₂ (f q)) p₁ hn₁ (fun q ↦ x (f q))) =
      blockDiagHom d₂ p₂ hn₂ x := by
  let e₁ := CStarMatrix.bratteliBlockIndexEquiv p₁ (fun q ↦ d₂ (f q))
    (by simp_rw [Nat.mul_comm]; exact hn₁)
  let e₂ := CStarMatrix.bratteliBlockIndexEquiv p₂ d₂ (by simp_rw [Nat.mul_comm]; exact hn₂)
  let eRaw := posColIndexEquiv d₂ p₂ hf hp_eq hp_zero
  let σ := posColPerm d₂ p₂ hf hp_eq hp_zero hn₁ hn₂
  ext u v
  change Matrix.blockDiagonal' (fun w₁ : (Σ q : Fin k₁, Fin (p₁ q)) ↦
      CStarMatrix.ofMatrix.symm (x (f w₁.1))) (e₁.symm (σ.symm u)) (e₁.symm (σ.symm v)) =
    Matrix.blockDiagonal' (fun w₂ : (Σ j : Fin k₂, Fin (p₂ j)) ↦
      CStarMatrix.ofMatrix.symm (x w₂.1)) (e₂.symm u) (e₂.symm v)
  have hu : e₁.symm (σ.symm u) = eRaw.symm (e₂.symm u) :=
    e₁.symm_apply_apply (eRaw.symm (e₂.symm u))
  have hv : e₁.symm (σ.symm v) = eRaw.symm (e₂.symm v) :=
    e₁.symm_apply_apply (eRaw.symm (e₂.symm v))
  rw [hu, hv]
  obtain ⟨⟨⟨q₁, t₁⟩, a₁⟩, hu'⟩ := eRaw.surjective (e₂.symm u)
  obtain ⟨⟨⟨q₂, t₂⟩, a₂⟩, hv'⟩ := eRaw.surjective (e₂.symm v)
  rw [← hu', ← hv', eRaw.symm_apply_apply, eRaw.symm_apply_apply]
  change Matrix.blockDiagonal' (fun w₁ : (Σ q : Fin k₁, Fin (p₁ q)) ↦
      CStarMatrix.ofMatrix.symm (x (f w₁.1))) ⟨⟨q₁, t₁⟩, a₁⟩ ⟨⟨q₂, t₂⟩, a₂⟩ =
    Matrix.blockDiagonal' (fun w₂ : (Σ j : Fin k₂, Fin (p₂ j)) ↦
      CStarMatrix.ofMatrix.symm (x w₂.1))
      ⟨⟨f q₁, Fin.cast (hp_eq q₁) t₁⟩, a₁⟩ ⟨⟨f q₂, Fin.cast (hp_eq q₂) t₂⟩, a₂⟩
  by_cases hq : q₁ = q₂
  · subst hq
    by_cases ht : t₁ = t₂
    · subst ht; rw [Matrix.blockDiagonal'_apply_eq, Matrix.blockDiagonal'_apply_eq]
    · have hne₁ : (⟨q₁, t₁⟩ : Σ q : Fin k₁, Fin (p₁ q)) ≠ ⟨q₁, t₂⟩ :=
        fun h ↦ ht (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
      have hne₂ : (⟨f q₁, Fin.cast (hp_eq q₁) t₁⟩ : Σ j : Fin k₂, Fin (p₂ j)) ≠
          ⟨f q₁, Fin.cast (hp_eq q₁) t₂⟩ :=
        fun h ↦ ht <| Fin.ext <| by
          simpa using congrArg Fin.val (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
      rw [Matrix.blockDiagonal'_apply_ne _ _ _ hne₁, Matrix.blockDiagonal'_apply_ne _ _ _ hne₂]
  · have hne₁ : (⟨q₁, t₁⟩ : Σ q : Fin k₁, Fin (p₁ q)) ≠ ⟨q₂, t₂⟩ :=
      fun h ↦ hq (congrArg Sigma.fst h)
    have hne₂ : (⟨f q₁, Fin.cast (hp_eq q₁) t₁⟩ : Σ j : Fin k₂, Fin (p₂ j)) ≠
        ⟨f q₂, Fin.cast (hp_eq q₂) t₂⟩ :=
      fun h ↦ hq (hf (congrArg Sigma.fst h))
    rw [Matrix.blockDiagonal'_apply_ne _ _ _ hne₁, Matrix.blockDiagonal'_apply_ne _ _ _ hne₂]

private lemma unitary_conj_pos_col_inclusionSubalgebra {l k : ℕ} {d : Fin k → ℕ}
    {n : Fin l → ℕ} {Λ : Matrix (Fin l) (Fin k) ℕ} (hn : ∀ i, 0 < n i)
    (hΛ : IsInclusionMatrix d n Λ) :
    ∃ (k₁ : ℕ) (d₁ : Fin k₁ → ℕ) (Λ₁ : Matrix (Fin l) (Fin k₁) ℕ)
      (hΛ₁ : IsInclusionMatrix d₁ n Λ₁) (v : unitary (CStarMatrix.MultiMatrixCStar n)),
      (0 < l → 0 < k₁) ∧ (∀ q, ∃ j, d₁ q = d j) ∧ (∀ q : Fin k₁, ∃ i : Fin l, 0 < Λ₁ i q) ∧
      (inclusionSubalgebra d₁ Λ₁ hΛ₁).map (Unitary.conjStarAlgAut ℂ _ v).toStarAlgHom =
        inclusionSubalgebra d Λ hΛ := by
  classical
  let Cpos : Finset (Fin k) := Finset.univ.filter (fun j ↦ ∃ i : Fin l, 0 < Λ i j)
  let k₁ := Cpos.card
  let eC₁ : Fin k₁ ≃ Cpos := (Fintype.equivFinOfCardEq (Fintype.card_coe Cpos)).symm
  let f : Fin k₁ → Fin k := fun q ↦ (eC₁ q).1
  have hf : Function.Injective f := Subtype.val_injective.comp eC₁.injective
  let Λ₁ : Matrix (Fin l) (Fin k₁) ℕ := Matrix.of fun i q ↦ Λ i (f q)
  have hp_zero : ∀ (i : Fin l) (j : Fin k), (∀ q : Fin k₁, f q ≠ j) → Λ i j = 0 :=
    fun i j hj ↦ by
      by_contra hne
      have hmem : j ∈ Cpos :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ j, ⟨i, Nat.pos_of_ne_zero hne⟩⟩
      exact hj (eC₁.symm ⟨j, hmem⟩) (congrArg Subtype.val (eC₁.apply_symm_apply ⟨j, hmem⟩))
  have hrow_sum₁ : ∀ i : Fin l, ∑ q : Fin k₁, d (f q) * Λ₁ i q = n i := fun i ↦
    sum_comp_outside_zero hf (fun _ ↦ rfl) (hp_zero i) (hΛ.row_sum i)
  have hΛ₁ : IsInclusionMatrix (fun q ↦ d (f q)) n Λ₁ := fun i ↦
    (Finset.sum_congr rfl fun q _ ↦ Nat.mul_comm (Λ₁ i q) (d (f q))).trans (hrow_sum₁ i)
  let τ : ∀ i : Fin l, Fin (n i) ≃ Fin (n i) := fun i ↦
    posColPerm d (Λ i) hf (fun _ ↦ rfl) (hp_zero i) (hΛ₁.row_sum i) (hΛ.row_sum i)
  let v : unitary (CStarMatrix.MultiMatrixCStar n) :=
    ⟨fun i ↦ (permUnitary (τ i) : CStarMatrix (Fin (n i)) (Fin (n i)) ℂ), by
      rw [Unitary.mem_iff]
      exact ⟨funext fun i ↦ Unitary.coe_star_mul_self (permUnitary (τ i)),
        funext fun i ↦ Unitary.coe_mul_star_self (permUnitary (τ i))⟩⟩
  have hv_apply : ∀ (X : CStarMatrix.MultiMatrixCStar n) (i : Fin l),
      (Unitary.conjStarAlgAut ℂ _ v).toStarAlgHom X i =
        CStarMatrix.reindexₐ ℂ ℂ (τ i) (X i) := fun X i ↦ by
    change Unitary.conjStarAlgAut ℂ _ v X i = _
    rw [Unitary.conjStarAlgAut_apply]
    change (v : CStarMatrix.MultiMatrixCStar n) i * X i *
        star ((v : CStarMatrix.MultiMatrixCStar n) i) = CStarMatrix.reindexₐ ℂ ℂ (τ i) (X i)
    have hconj := conj_permUnitary_eq_reindexₐ (τ i) (X i)
    rwa [Unitary.conjStarAlgAut_apply] at hconj
  refine ⟨k₁, (fun q ↦ d (f q)), Λ₁, hΛ₁, v, ?_, fun q ↦ ⟨f q, rfl⟩, fun q ↦ ?_, ?_⟩
  · intro hl
    let i₀ : Fin l := ⟨0, hl⟩
    obtain ⟨j₀, hj₀⟩ : ∃ j : Fin k, 0 < Λ i₀ j := by
      by_contra hall; push Not at hall
      have h0 : ∑ j : Fin k, Λ i₀ j * d j = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by rw [Nat.le_zero.mp (hall j), zero_mul]
      exact (hn i₀).ne (h0.symm.trans (hΛ i₀))
    have hjC : j₀ ∈ Cpos := Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, ⟨i₀, hj₀⟩⟩
    exact Finset.card_pos.mpr ⟨j₀, hjC⟩
  · exact (Finset.mem_filter.mp (eC₁ q).2).2
  · ext Y
    simp only [StarSubalgebra.mem_map, mem_inclusionSubalgebra_iff]
    refine ⟨?_, fun ⟨x, hx⟩ ↦ ⟨inclusionHom (fun q ↦ d (f q)) Λ₁ hΛ₁ (fun q ↦ x (f q)),
      ⟨fun q ↦ x (f q), rfl⟩, ?_⟩⟩
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      obtain ⟨x, hx⟩ :=
        exists_comp_eq_inj (fun j ↦ CStarMatrix (Fin (d j)) (Fin (d j)) ℂ) hf y
      have hy : y = fun q ↦ x (f q) := funext fun q ↦ (hx q).symm
      refine ⟨x, funext fun i ↦ ?_⟩
      rw [hv_apply, inclusionHom_apply, hy, inclusionHom_apply]
      exact (reindex_posCol_eq d (Λ i) hf (fun _ ↦ rfl) (hp_zero i)
        (hΛ₁.row_sum i) (hΛ.row_sum i) x).symm
    · rw [← hx]
      refine funext fun i ↦ ?_
      rw [hv_apply, inclusionHom_apply, inclusionHom_apply]
      exact reindex_posCol_eq d (Λ i) hf (fun _ ↦ rfl) (hp_zero i)
        (hΛ₁.row_sum i) (hΛ.row_sum i) x

/-- **Positive-column spatial realization in $\mathrm{M}_{\vec{n}}(\mathbb{C})$.**
When every $n_i > 0$, every unital $\ast$-subalgebra $B \subseteq \mathrm{M}_{\vec{n}}(\mathbb{C})$
is unitarily conjugate to `inclusionSubalgebra d Λ hΛ` with $d_j > 0$, every column of $\Lambda$
containing at least one positive entry (hence faithful $\Phi_\Lambda$), and $k > 0$ whenever
$l > 0$. -/
theorem exists_unitary_conj_inclusionSubalgebra_pos_col {l : ℕ} {n : Fin l → ℕ}
    (hn : ∀ i, 0 < n i) (B : StarSubalgebra ℂ (CStarMatrix.MultiMatrixCStar n)) :
    ∃ (k : ℕ) (d : Fin k → ℕ) (Λ : Matrix (Fin l) (Fin k) ℕ)
      (hΛ : IsInclusionMatrix d n Λ) (u : unitary (CStarMatrix.MultiMatrixCStar n)),
      (0 < l → 0 < k) ∧ (∀ j, 0 < d j) ∧ (∀ j : Fin k, ∃ i : Fin l, 0 < Λ i j) ∧
      B = (inclusionSubalgebra d Λ hΛ).map (Unitary.conjStarAlgAut ℂ _ u).toStarAlgHom := by
  obtain ⟨k, d, Λ, hΛ, u, _, hd, hB⟩ := exists_unitary_conj_inclusionSubalgebra hn B
  obtain ⟨k₁, d₁, Λ₁, hΛ₁, v, hk₁, hd₁_eq, hcol₁, hmap₁⟩ :=
    unitary_conj_pos_col_inclusionSubalgebra hn hΛ
  have hd₁ : ∀ q, 0 < d₁ q := fun q ↦ by obtain ⟨j, hj⟩ := hd₁_eq q; exact hj ▸ hd j
  refine ⟨k₁, d₁, Λ₁, hΛ₁, u * v, hk₁, hd₁, hcol₁, ?_⟩
  rw [hB, ← hmap₁, StarSubalgebra.map_map]
  congr 1
  refine StarAlgHom.ext fun X ↦ ?_
  simp only [StarAlgHom.coe_comp, Function.comp_apply]
  change (Unitary.conjStarAlgAut ℂ (CStarMatrix.MultiMatrixCStar n) u)
      ((Unitary.conjStarAlgAut ℂ (CStarMatrix.MultiMatrixCStar n) v) X) =
    (Unitary.conjStarAlgAut ℂ (CStarMatrix.MultiMatrixCStar n) (u * v)) X
  simp only [Unitary.conjStarAlgAut_apply, Submonoid.coe_mul, star_mul, mul_assoc]

/-- **Strict nonempty-block permutation characterization of regular multi-matrix inclusions.**
When $n_i > 0$, a unital $\ast$-subalgebra $B \subseteq \mathrm{M}_{\vec{n}}(\mathbb{C})$ is regular
if and only if $B = u \mathcal{B}(\vec{d}, \Lambda) u^*$ ($d_j > 0$, $\Lambda \vec{d} = \vec{n}$,
every column of $\Lambda$ nonzero) where $\Lambda$ is permutation-equivalent to a block-diagonal
matrix with nonempty blocks ($r_m > 0$, $c_m > 0$) having constant positive rows. -/
theorem isRegular_subalgebra_multiMatrix_iff_exists_perm_blockDiagonal_pos {l : ℕ}
    {n : Fin l → ℕ} (hn : ∀ i, 0 < n i)
    (B : StarSubalgebra ℂ (CStarMatrix.MultiMatrixCStar n)) :
    IsRegular B ↔
      ∃ (k : ℕ) (d : Fin k → ℕ) (Λ : Matrix (Fin l) (Fin k) ℕ)
        (hΛ : IsInclusionMatrix d n Λ) (u : unitary (CStarMatrix.MultiMatrixCStar n)),
        (∀ j, 0 < d j) ∧ (∀ j : Fin k, ∃ i : Fin l, 0 < Λ i j) ∧
        B = (inclusionSubalgebra d Λ hΛ).map (Unitary.conjStarAlgAut ℂ _ u).toStarAlgHom ∧
        ∃ (M : ℕ) (r c : Fin M → ℕ) (_ : ∑ m, r m = l) (_ : ∑ m, c m = k)
          (eRow : (Σ m : Fin M, Fin (r m)) ≃ Fin l)
          (eCol : (Σ m : Fin M, Fin (c m)) ≃ Fin k)
          (B_blk : ∀ m : Fin M, Matrix (Fin (r m)) (Fin (c m)) ℕ),
          (∀ m : Fin M, 0 < r m ∧ 0 < c m) ∧
          (∀ m (i : Fin (r m)), ∃ p : ℕ, 0 < p ∧ ∀ j : Fin (c m), B_blk m i j = p) ∧
            Λ.submatrix eRow eCol = Matrix.blockDiagonal' B_blk := by
  refine ⟨fun hreg ↦ ?_, fun ⟨k, d, Λ, hΛ, u, hd, hcol, hB, hperm⟩ ↦ ?_⟩
  · obtain ⟨k, d, Λ, hΛ, u, _, hd, hcol, hB⟩ := exists_unitary_conj_inclusionSubalgebra_pos_col hn B
    rw [hB, isRegular_map_starAlgEquiv_iff] at hreg
    exact ⟨k, d, Λ, hΛ, u, hd, hcol, hB,
      (isRegular_inclusionSubalgebra_iff_exists_perm_blockDiagonal_pos hd hn hΛ hcol).mp hreg⟩
  · rw [hB, isRegular_map_starAlgEquiv_iff]
    exact (isRegular_inclusionSubalgebra_iff_exists_perm_blockDiagonal_pos hd hn hΛ hcol).mpr hperm

end PositiveColumnReduction

/-! ### Abstract Finite-Dimensional $C^*$-Algebra Characterizations -/

section AbstractFiniteDimensional

universe u

private lemma subalgebra_map_starAlgEquiv_symm_eq {A₁ A₂ : Type*} [CStarAlgebra A₁]
    [CStarAlgebra A₂] (σ : A₁ ≃⋆ₐ[ℂ] A₂) {B₁ : StarSubalgebra ℂ A₁}
    {B₂ : StarSubalgebra ℂ A₂} (hmap : B₁ = B₂.map σ.symm.toStarAlgHom) :
    B₁.map σ.toStarAlgHom = B₂ := by
  rw [hmap, StarSubalgebra.map_map]
  ext x
  simp only [StarSubalgebra.mem_map, StarAlgHom.coe_comp, Function.comp_apply]
  change (∃ y ∈ B₂, σ (σ.symm y) = x) ↔ x ∈ B₂
  simp

private noncomputable def starAlgEquivOfMapEqUniv {A₁ : Type u} {A₂ : Type*}
    [CStarAlgebra A₁] [CStarAlgebra A₂] (σ : A₁ ≃⋆ₐ[ℂ] A₂)
    {B₁ : StarSubalgebra ℂ A₁} {B₂ : StarSubalgebra ℂ A₂}
    (hmap : B₁.map σ.toStarAlgHom = B₂) : B₁ ≃⋆ₐ[ℂ] B₂ :=
  StarAlgEquiv.ofBijective
    ({ toFun := fun x ↦ ⟨σ x.1, hmap ▸ ⟨x.1, x.2, rfl⟩⟩
       map_one' := Subtype.ext <| by change σ 1 = 1; exact σ.toStarAlgHom.map_one
       map_mul' := fun _ _ ↦ Subtype.ext (map_mul σ _ _)
       map_zero' := Subtype.ext (map_zero σ)
       map_add' := fun _ _ ↦ Subtype.ext (map_add σ _ _)
       commutes' := fun r ↦ Subtype.ext (σ.toStarAlgHom.commutes r)
       map_star' := fun _ ↦ Subtype.ext (map_star σ _) } : B₁ →⋆ₐ[ℂ] B₂)
    ⟨fun _ _ h ↦ Subtype.ext (σ.injective (congrArg Subtype.val h)),
     fun y ↦ by
       obtain ⟨x, hx, hxy⟩ : y.1 ∈ B₁.map σ.toStarAlgHom := hmap.symm ▸ y.2
       exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩

private def conjCLMStarAlgEquivAbs {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂]
    [InnerProductSpace ℂ H₂] [CompleteSpace H₂] (V : H₁ ≃ₗᵢ[ℂ] H₂) :
    (H₁ →L[ℂ] H₁) ≃⋆ₐ[ℂ] (H₂ →L[ℂ] H₂) where
  toFun T := V.toContinuousLinearEquiv.toContinuousLinearMap ∘L T ∘L
    V.symm.toContinuousLinearEquiv.toContinuousLinearMap
  invFun S := V.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L S ∘L
    V.toContinuousLinearEquiv.toContinuousLinearMap
  left_inv T := by ext v; simp
  right_inv S := by ext v; simp
  map_mul' _ _ := by ext v; simp
  map_add' _ _ := by ext v; simp
  map_smul' _ _ := by ext v; simp
  map_star' T := by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint]
    refine (ContinuousLinearMap.eq_adjoint_iff
      (V.toContinuousLinearEquiv.toContinuousLinearMap ∘L T.adjoint ∘L
        V.symm.toContinuousLinearEquiv.toContinuousLinearMap)
      (V.toContinuousLinearEquiv.toContinuousLinearMap ∘L T ∘L
        V.symm.toContinuousLinearEquiv.toContinuousLinearMap)).mpr fun x y ↦ ?_
    simp only [ContinuousLinearMap.comp_apply]
    change ⟪V (T.adjoint (V.symm x)), y⟫_ℂ = ⟪x, V (T (V.symm y))⟫_ℂ
    rw [← V.apply_symm_apply y, V.inner_map_map, ContinuousLinearMap.adjoint_inner_left,
      V.apply_symm_apply, ← V.apply_symm_apply x, V.inner_map_map, V.apply_symm_apply]

private lemma isIrreducible_comp_surj_univ {B₁ B₂ H : Type*} [NonUnitalCStarAlgebra B₁]
    [NonUnitalCStarAlgebra B₂] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {φ : B₁ →⋆ₙₐ[ℂ] B₂} (hφ : Function.Surjective φ) (π : B₂ →⋆ₙₐ[ℂ] (H →L[ℂ] H)) :
    (π.comp φ).IsIrreducible ↔ π.IsIrreducible := by
  simp only [NonUnitalStarAlgHom.isIrreducible_iff, NonUnitalStarAlgHom.isInvariantSubspace_iff,
    NonUnitalStarAlgHom.comp_apply]
  have hzero : π.comp φ = 0 ↔ π = 0 :=
    ⟨fun h0 ↦ DFunLike.ext _ _ fun b₂ ↦ by
      obtain ⟨b₁, rfl⟩ := hφ b₂
      exact DFunLike.congr_fun h0 b₁,
     fun h0 ↦ by rw [h0]; ext; simp⟩
  refine ⟨fun ⟨hne, hinv⟩ ↦ ⟨mt hzero.mpr hne, fun K hK hK_inv ↦
    hinv K hK fun b₁ ξ hξ ↦ hK_inv (φ b₁) ξ hξ⟩,
    fun ⟨hne, hinv⟩ ↦ ⟨mt hzero.mp hne, fun K hK hK_inv ↦ hinv K hK fun b₂ ξ hξ ↦ ?_⟩⟩
  obtain ⟨b₁, rfl⟩ := hφ b₂
  exact hK_inv b₁ ξ hξ

private lemma isIrreducible_conjCLM_univ {B H₁ H₂ : Type*} [NonUnitalCStarAlgebra B]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (V : H₁ ≃ₗᵢ[ℂ] H₂) {π : B →⋆ₙₐ[ℂ] (H₁ →L[ℂ] H₁)} (hπ : π.IsIrreducible) :
    ((conjCLMStarAlgEquivAbs V).toNonUnitalStarAlgHom.comp π).IsIrreducible := by
  let σ := conjCLMStarAlgEquivAbs V
  rw [NonUnitalStarAlgHom.isIrreducible_iff_ne_zero_and_commutant_eq_bot] at hπ ⊢
  refine ⟨fun h0 ↦ hπ.1 <| DFunLike.ext _ _ fun b ↦
    σ.injective (by simpa [σ] using DFunLike.congr_fun h0 b), eq_bot_iff.mpr fun T hT ↦ ?_⟩
  rw [NonUnitalStarAlgHom.mem_commutant_iff] at hT
  have hsymm : σ.symm T ∈ π.commutant := by
    rw [NonUnitalStarAlgHom.mem_commutant_iff]
    intro b
    have hb : σ (σ.symm T * π b) = σ (π b * σ.symm T) := by
      rw [map_mul, map_mul, σ.apply_symm_apply]
      exact hT b
    exact σ.injective hb
  rw [hπ.2, VonNeumannAlgebra.mem_bot] at hsymm
  obtain ⟨c, hc⟩ := hsymm
  rw [VonNeumannAlgebra.mem_bot]
  refine ⟨c, ?_⟩
  have h1 := congrArg σ hc
  rw [σ.apply_symm_apply, Algebra.algebraMap_eq_smul_one, map_smul] at h1
  have hone : σ 1 = 1 := by ext v; simp [σ, conjCLMStarAlgEquivAbs]
  rw [hone, ← Algebra.algebraMap_eq_smul_one] at h1
  exact h1

/-- **Faithful inclusion-matrix presentation of an arbitrary finite-dimensional $C^*$-inclusion.**
For any unital $\ast$-subalgebra $B \subseteq A$ of a finite-dimensional complex $C^*$-algebra $A$,
there exist block sizes $\vec{n} \in \mathbb{N}_+^l$, $\vec{d} \in \mathbb{N}_+^k$, a faithful
inclusion matrix $\Lambda \in \mathrm{M}_{l \times k}(\mathbb{N})$ ($\Lambda \vec{d} = \vec{n}$,
every column nonzero), and a unital $\ast$-isomorphism
$e : A \simeq_{\star a} \mathrm{M}_{\vec{n}}(\mathbb{C})$ mapping $B$ onto
`inclusionSubalgebra d Λ hΛ`. -/
theorem exists_starAlgEquiv_inclusionSubalgebra_of_finiteDimensional (A : Type u) [CStarAlgebra A]
    [FiniteDimensional ℂ A] (B : StarSubalgebra ℂ A) :
    ∃ (l k : ℕ) (n : Fin l → ℕ) (d : Fin k → ℕ) (Λ : Matrix (Fin l) (Fin k) ℕ)
      (hΛ : IsInclusionMatrix d n Λ) (e : A ≃⋆ₐ[ℂ] CStarMatrix.MultiMatrixCStar n),
      (∀ i, 0 < n i) ∧ (∀ j, 0 < d j) ∧ (∀ j : Fin k, ∃ i : Fin l, 0 < Λ i j) ∧
      (0 < l → 0 < k) ∧ B.map e.toStarAlgHom = inclusionSubalgebra d Λ hΛ := by
  obtain ⟨l, n, hn, ⟨e₀⟩⟩ := artin_wedderburn_cstar A
  obtain ⟨k, d, Λ, hΛ, u, hk, hd, hcol, hmap⟩ :=
    exists_unitary_conj_inclusionSubalgebra_pos_col hn (B.map e₀.toStarAlgHom)
  let σ : CStarMatrix.MultiMatrixCStar n ≃⋆ₐ[ℂ] CStarMatrix.MultiMatrixCStar n :=
    Unitary.conjStarAlgAut ℂ _ u
  refine ⟨l, k, n, d, Λ, hΛ, e₀.trans σ.symm, hn, hd, hcol, hk, ?_⟩
  rw [← StarAlgEquiv.toStarAlgHom_comp, ← StarSubalgebra.map_map]
  exact subalgebra_map_starAlgEquiv_symm_eq σ.symm hmap

/-- **Regularity via a fixed inclusion-matrix realization.** If $e : A \simeq_{\star a}
\mathrm{M}_{\vec{n}}(\mathbb{C})$ ($n_i > 0$) maps $B \subseteq A$ onto
$\mathcal{B}(\vec{d}, \Lambda)$ ($d_j > 0$), then $B$ is regular in $A$ iff $\Lambda$ is regular. -/
theorem isRegular_of_inclusion_map_eq {A : Type u} [CStarAlgebra A] {l k : ℕ} {n : Fin l → ℕ}
    {d : Fin k → ℕ} {Λ : Matrix (Fin l) (Fin k) ℕ} (hn : ∀ i, 0 < n i) (hd : ∀ j, 0 < d j)
    (hΛ : IsInclusionMatrix d n Λ) (e : A ≃⋆ₐ[ℂ] CStarMatrix.MultiMatrixCStar n)
    {B : StarSubalgebra ℂ A} (hmap : B.map e.toStarAlgHom = inclusionSubalgebra d Λ hΛ) :
    IsRegular B ↔ IsRegularMatrix Λ := by
  rw [← isRegular_map_starAlgEquiv_iff e B, hmap]
  exact isRegular_inclusionSubalgebra_iff hd hn hΛ

/-- **Block-diagonal permutation characterization for a fixed faithful inclusion-matrix
realization.** If $e : A \simeq_{\star a} \mathrm{M}_{\vec{n}}(\mathbb{C})$ ($n_i > 0$) maps
$B \subseteq A$ onto $\mathcal{B}(\vec{d}, \Lambda)$ ($d_j > 0$, every column of $\Lambda$
nonzero), then $B$ is regular in $A$ iff $\Lambda$ is permutation-equivalent to a block-diagonal
matrix with nonempty blocks ($r_m > 0$, $c_m > 0$) whose rows are constant positive integers. -/
theorem isRegular_of_inclusion_map_eq_iff_exists_perm_blockDiagonal_pos {A : Type u}
    [CStarAlgebra A] {l k : ℕ} {n : Fin l → ℕ} {d : Fin k → ℕ} {Λ : Matrix (Fin l) (Fin k) ℕ}
    (hn : ∀ i, 0 < n i) (hd : ∀ j, 0 < d j) (hΛ : IsInclusionMatrix d n Λ)
    (hcol : ∀ j : Fin k, ∃ i : Fin l, 0 < Λ i j)
    (e : A ≃⋆ₐ[ℂ] CStarMatrix.MultiMatrixCStar n) {B : StarSubalgebra ℂ A}
    (hmap : B.map e.toStarAlgHom = inclusionSubalgebra d Λ hΛ) :
    IsRegular B ↔
      ∃ (M : ℕ) (r c : Fin M → ℕ) (_ : ∑ m, r m = l) (_ : ∑ m, c m = k)
        (eRow : (Σ m : Fin M, Fin (r m)) ≃ Fin l)
        (eCol : (Σ m : Fin M, Fin (c m)) ≃ Fin k)
        (B_blk : ∀ m : Fin M, Matrix (Fin (r m)) (Fin (c m)) ℕ),
        (∀ m : Fin M, 0 < r m ∧ 0 < c m) ∧
        (∀ m (i : Fin (r m)), ∃ p : ℕ, 0 < p ∧ ∀ j : Fin (c m), B_blk m i j = p) ∧
          Λ.submatrix eRow eCol = Matrix.blockDiagonal' B_blk := by
  rw [← isRegular_map_starAlgEquiv_iff e B, hmap]
  exact isRegular_inclusionSubalgebra_iff_exists_perm_blockDiagonal_pos hd hn hΛ hcol

/-- **Unitary regularity via a fixed inclusion-matrix realization.** If
$e : A \simeq_{\star a} \mathrm{M}_{\vec{n}}(\mathbb{C})$ ($n_i > 0$) maps $B \subseteq A$ onto
$\mathcal{B}(\vec{d}, \Lambda)$ ($d_j > 0$), then $B$ is unitarily regular in $A$ iff $\Lambda$ is
regular and $d_j = d_{j'}$ whenever $j, j' \in S_i$. -/
theorem isUnitaryRegular_of_inclusion_map_eq {A : Type u} [CStarAlgebra A] {l k : ℕ}
    {n : Fin l → ℕ} {d : Fin k → ℕ} {Λ : Matrix (Fin l) (Fin k) ℕ} (hn : ∀ i, 0 < n i)
    (hd : ∀ j, 0 < d j) (hΛ : IsInclusionMatrix d n Λ)
    (e : A ≃⋆ₐ[ℂ] CStarMatrix.MultiMatrixCStar n) {B : StarSubalgebra ℂ A}
    (hmap : B.map e.toStarAlgHom = inclusionSubalgebra d Λ hΛ) :
    IsUnitaryRegular B ↔
      IsRegularMatrix Λ ∧
        ∀ i : Fin l, ∀ j ∈ rowSupport Λ i, ∀ j' ∈ rowSupport Λ i, d j = d j' := by
  rw [← isUnitaryRegular_map_starAlgEquiv_iff e B, hmap]
  exact isUnitaryRegular_inclusionSubalgebra_iff hd hn hΛ

/-- **Regularity characterization for arbitrary finite-dimensional $C^*$-inclusions.**
A unital $\ast$-subalgebra $B \subseteq A$ of a finite-dimensional complex $C^*$-algebra $A$ is
regular if and only if $B$ is realized under some Artin–Wedderburn isomorphism
$e : A \simeq_{\star a} \mathrm{M}_{\vec{n}}(\mathbb{C})$ as `inclusionSubalgebra d Λ hΛ` ($d_j >
0$, every column of $\Lambda$ nonzero) with regular inclusion matrix $\Lambda$. -/
theorem isRegular_of_finiteDimensional_iff (A : Type u) [CStarAlgebra A] [FiniteDimensional ℂ A]
    (B : StarSubalgebra ℂ A) :
    IsRegular B ↔
      ∃ (l k : ℕ) (n : Fin l → ℕ) (d : Fin k → ℕ) (Λ : Matrix (Fin l) (Fin k) ℕ)
        (hΛ : IsInclusionMatrix d n Λ) (e : A ≃⋆ₐ[ℂ] CStarMatrix.MultiMatrixCStar n),
        (∀ i, 0 < n i) ∧ (∀ j, 0 < d j) ∧ (∀ j : Fin k, ∃ i : Fin l, 0 < Λ i j) ∧
        B.map e.toStarAlgHom = inclusionSubalgebra d Λ hΛ ∧ IsRegularMatrix Λ := by
  refine ⟨fun hreg ↦ ?_, fun ⟨_, _, _, _, _, hΛ, e, hn, hd, _, hmap, hΛ_reg⟩ ↦
    (isRegular_of_inclusion_map_eq hn hd hΛ e hmap).mpr hΛ_reg⟩
  obtain ⟨l, k, n, d, Λ, hΛ, e, hn, hd, hcol, _, hmap⟩ :=
    exists_starAlgEquiv_inclusionSubalgebra_of_finiteDimensional A B
  exact ⟨l, k, n, d, Λ, hΛ, e, hn, hd, hcol, hmap,
    (isRegular_of_inclusion_map_eq hn hd hΛ e hmap).mp hreg⟩

/-- **Block-diagonal permutation characterization for arbitrary finite-dimensional
$C^*$-inclusions.** A unital $\ast$-subalgebra $B \subseteq A$ of a finite-dimensional complex
$C^*$-algebra $A$ is regular if and only if, under some Artin–Wedderburn isomorphism
$e : A \simeq_{\star a} \mathrm{M}_{\vec{n}}(\mathbb{C})$, it corresponds to a faithful inclusion
matrix $\Lambda$ permutation-equivalent to a block-diagonal matrix whose blocks are nonempty
($r_m > 0$, $c_m > 0$) and have constant positive row entries. -/
theorem isRegular_of_finiteDimensional_iff_exists_perm_blockDiagonal_pos (A : Type u)
    [CStarAlgebra A] [FiniteDimensional ℂ A] (B : StarSubalgebra ℂ A) :
    IsRegular B ↔
      ∃ (l k : ℕ) (n : Fin l → ℕ) (d : Fin k → ℕ) (Λ : Matrix (Fin l) (Fin k) ℕ)
        (hΛ : IsInclusionMatrix d n Λ) (e : A ≃⋆ₐ[ℂ] CStarMatrix.MultiMatrixCStar n),
        (∀ i, 0 < n i) ∧ (∀ j, 0 < d j) ∧ (∀ j : Fin k, ∃ i : Fin l, 0 < Λ i j) ∧
        B.map e.toStarAlgHom = inclusionSubalgebra d Λ hΛ ∧
        ∃ (M : ℕ) (r c : Fin M → ℕ) (_ : ∑ m, r m = l) (_ : ∑ m, c m = k)
          (eRow : (Σ m : Fin M, Fin (r m)) ≃ Fin l)
          (eCol : (Σ m : Fin M, Fin (c m)) ≃ Fin k)
          (B_blk : ∀ m : Fin M, Matrix (Fin (r m)) (Fin (c m)) ℕ),
          (∀ m : Fin M, 0 < r m ∧ 0 < c m) ∧
          (∀ m (i : Fin (r m)), ∃ p : ℕ, 0 < p ∧ ∀ j : Fin (c m), B_blk m i j = p) ∧
            Λ.submatrix eRow eCol = Matrix.blockDiagonal' B_blk := by
  refine ⟨fun hreg ↦ ?_, fun ⟨_, _, _, _, _, hΛ, e, hn, hd, hcol, hmap, hperm⟩ ↦
    (isRegular_of_inclusion_map_eq_iff_exists_perm_blockDiagonal_pos hn hd hΛ hcol e hmap).mpr
      hperm⟩
  obtain ⟨l, k, n, d, Λ, hΛ, e, hn, hd, hcol, _, hmap⟩ :=
    exists_starAlgEquiv_inclusionSubalgebra_of_finiteDimensional A B
  exact ⟨l, k, n, d, Λ, hΛ, e, hn, hd, hcol, hmap,
    (isRegular_of_inclusion_map_eq_iff_exists_perm_blockDiagonal_pos hn hd hΛ hcol e hmap).mp hreg⟩

/-- **Unitary regularity characterization for arbitrary finite-dimensional $C^*$-inclusions.**
A unital $\ast$-subalgebra $B \subseteq A$ of a finite-dimensional complex $C^*$-algebra $A$ is
unitarily regular if and only if it is realized under some Artin–Wedderburn isomorphism
$e : A \simeq_{\star a} \mathrm{M}_{\vec{n}}(\mathbb{C})$ as `inclusionSubalgebra d Λ hΛ` ($d_j >
0$, every column of $\Lambda$ nonzero) with regular inclusion matrix $\Lambda$ and constant block
dimensions $d_j = d_{j'}$ on each row support $S_i$. -/
theorem isUnitaryRegular_of_finiteDimensional_iff (A : Type u) [CStarAlgebra A]
    [FiniteDimensional ℂ A] (B : StarSubalgebra ℂ A) :
    IsUnitaryRegular B ↔
      ∃ (l k : ℕ) (n : Fin l → ℕ) (d : Fin k → ℕ) (Λ : Matrix (Fin l) (Fin k) ℕ)
        (hΛ : IsInclusionMatrix d n Λ) (e : A ≃⋆ₐ[ℂ] CStarMatrix.MultiMatrixCStar n),
        (∀ i, 0 < n i) ∧ (∀ j, 0 < d j) ∧ (∀ j : Fin k, ∃ i : Fin l, 0 < Λ i j) ∧
        B.map e.toStarAlgHom = inclusionSubalgebra d Λ hΛ ∧ IsRegularMatrix Λ ∧
        (∀ i : Fin l, ∀ j ∈ rowSupport Λ i, ∀ j' ∈ rowSupport Λ i, d j = d j') := by
  refine ⟨fun hureg ↦ ?_, fun ⟨_, _, _, _, _, hΛ, e, hn, hd, _, hmap, hΛ_reg, hd_supp⟩ ↦
    (isUnitaryRegular_of_inclusion_map_eq hn hd hΛ e hmap).mpr ⟨hΛ_reg, hd_supp⟩⟩
  obtain ⟨l, k, n, d, Λ, hΛ, e, hn, hd, hcol, _, hmap⟩ :=
    exists_starAlgEquiv_inclusionSubalgebra_of_finiteDimensional A B
  obtain ⟨hΛ_reg, hd_supp⟩ := (isUnitaryRegular_of_inclusion_map_eq hn hd hΛ e hmap).mp hureg
  exact ⟨l, k, n, d, Λ, hΛ, e, hn, hd, hcol, hmap, hΛ_reg, hd_supp⟩

/-- **Homogeneity criterion across universes for faithful inclusion-matrix presentations.**
If $e : A \simeq_{\star a} \mathrm{M}_{\vec{n}}(\mathbb{C})$ maps $B \subseteq A$ onto
`inclusionSubalgebra d Λ hΛ` ($d_j > 0$, every column of $\Lambda$ nonzero), then $B$ is a
homogeneous $C^*$-algebra iff $d_1 = \cdots = d_k$. -/
theorem isHomogeneousCStarAlgebra_of_inclusion_map_eq {A : Type u} [CStarAlgebra A]
    [FiniteDimensional ℂ A] {l k : ℕ} {n : Fin l → ℕ} {d : Fin k → ℕ}
    {Λ : Matrix (Fin l) (Fin k) ℕ} (hd : ∀ j, 0 < d j) (hΛ : IsInclusionMatrix d n Λ)
    (hcol : ∀ j : Fin k, ∃ i : Fin l, 0 < Λ i j)
    (e : A ≃⋆ₐ[ℂ] CStarMatrix.MultiMatrixCStar n) {B : StarSubalgebra ℂ A}
    (hmap : B.map e.toStarAlgHom = inclusionSubalgebra d Λ hΛ) :
    IsHomogeneousCStarAlgebra B ↔ ∀ j₁ j₂ : Fin k, d j₁ = d j₂ := by
  let φ : B ≃⋆ₐ[ℂ] CStarMatrix.MultiMatrixCStar d :=
    (starAlgEquivOfMapEqUniv e hmap).trans (inclusionEquiv d Λ hΛ hcol).symm
  refine ⟨fun ⟨m, _, hdm⟩ j₁ j₂ ↦ ?_, fun hall ↦ ?_⟩
  · have hd_eq : ∀ j : Fin k, d j = m := fun j ↦ by
      let H_j : Type u := EuclideanSpace ℂ (ULift.{u} (Fin (d j)))
      let V_j : EuclideanSpace ℂ (Fin (d j)) ≃ₗᵢ[ℂ] H_j :=
        (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.ulift (α := Fin (d j)))).symm
      let π_mm : CStarMatrix.MultiMatrixCStar d →⋆ₙₐ[ℂ] (H_j →L[ℂ] H_j) :=
        (conjCLMStarAlgEquivAbs V_j).toNonUnitalStarAlgHom.comp
          (coordIrredRep d j).toNonUnitalStarAlgHom
      have hπ_mm : π_mm.IsIrreducible :=
        isIrreducible_conjCLM_univ V_j
          (StarAlgHom.isIrreducible_iff.mp (isIrreducible_coordIrredRep d (hd j)))
      let π_B : B →⋆ₙₐ[ℂ] (H_j →L[ℂ] H_j) := π_mm.comp φ.toNonUnitalStarAlgHom
      have hπ_B : π_B.IsIrreducible := (isIrreducible_comp_surj_univ φ.surjective π_mm).mpr hπ_mm
      have hfin := (hdm π_B hπ_B).2
      simpa [H_j, finrank_euclideanSpace] using hfin
    exact (hd_eq j₁).trans (hd_eq j₂).symm
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · refine ⟨1, Nat.one_pos, fun H _ _ _ π hπ ↦ ?_⟩
      exfalso
      have hsub : Subsingleton B :=
        ⟨fun x y ↦ φ.injective (funext fun j ↦ j.elim0)⟩
      exact hπ.1 (DFunLike.ext _ _ fun b ↦ by
        rw [Subsingleton.elim b (0 : B), map_zero]; rfl)
    · let j₀ : Fin k := ⟨0, hk⟩
      refine ⟨d j₀, hd j₀, fun H _ _ _ π hπ ↦ ?_⟩
      let π' : CStarMatrix.MultiMatrixCStar d →⋆ₙₐ[ℂ] (H →L[ℂ] H) :=
        π.comp φ.symm.toNonUnitalStarAlgHom
      have hπ' : π'.IsIrreducible :=
        (isIrreducible_comp_surj_univ φ.symm.surjective π).mpr hπ
      obtain ⟨j, ⟨U, _⟩, _⟩ := existsUnique_coordIrredRep_of_isIrreducible hd π' hπ'
      exact ⟨Module.Finite.equiv U.symm.toLinearEquiv,
        by rw [LinearEquiv.finrank_eq U.toLinearEquiv, finrank_euclideanSpace_fin, hall j j₀]⟩

/-- **Regularity and unitary regularity coincide for homogeneous finite-dimensional
$C^*$-inclusions.** For any finite-dimensional complex $C^*$-algebra $A$ and any homogeneous
unital $\ast$-subalgebra $B \subseteq A$, $B$ is regular in $A$ if and only if $B$ is unitarily
regular in $A$. -/
theorem isRegular_iff_isUnitaryRegular_of_isHomogeneousCStarAlgebra_of_finiteDimensional
    {A : Type u} [CStarAlgebra A] [FiniteDimensional ℂ A] (B : StarSubalgebra ℂ A)
    (hB : IsHomogeneousCStarAlgebra B) :
    IsRegular B ↔ IsUnitaryRegular B := by
  refine ⟨fun hreg ↦ ?_, IsUnitaryRegular.isRegular⟩
  obtain ⟨l, k, n, d, Λ, hΛ, e, hn, hd, hcol, _, hmap⟩ :=
    exists_starAlgEquiv_inclusionSubalgebra_of_finiteDimensional A B
  have hΛ_reg := (isRegular_of_inclusion_map_eq hn hd hΛ e hmap).mp hreg
  have hd_eq := (isHomogeneousCStarAlgebra_of_inclusion_map_eq hd hΛ hcol e hmap).mp hB
  exact (isUnitaryRegular_of_inclusion_map_eq hn hd hΛ e hmap).mpr
    ⟨hΛ_reg, fun _ j _ j' _ ↦ hd_eq j j'⟩

/-- **Equivalence of all three regularity notions for homogeneous finite-dimensional
$C^*$-inclusions.** -/
theorem homogeneous_finiteDimensional_regularity_tfae {A : Type u} [CStarAlgebra A]
    [FiniteDimensional ℂ A] (B : StarSubalgebra ℂ A) (hB : IsHomogeneousCStarAlgebra B) :
    List.TFAE [IsRegular B, IsGroupoidRegular B, IsUnitaryRegular B] := by
  tfae_have 1 → 3 :=
    (isRegular_iff_isUnitaryRegular_of_isHomogeneousCStarAlgebra_of_finiteDimensional B hB).mp
  tfae_have 3 → 2 := IsUnitaryRegular.isGroupoidRegular
  tfae_have 2 → 1 := IsGroupoidRegular.isRegular
  tfae_finish

end AbstractFiniteDimensional

end Papers.arxiv_2608_04572

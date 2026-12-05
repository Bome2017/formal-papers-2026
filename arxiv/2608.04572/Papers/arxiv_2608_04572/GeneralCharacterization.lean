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

public import Papers.arxiv_2608_04572.HomogeneousSubalgebras
public import Papers.arxiv_2608_04572.MultiMatrixInclusions

/-!
# General Characterization of Regular and Unitarily Regular Multi-Matrix Inclusions

Formalizes the headline characterizations (Section 5, Part 2: Theorem B / Theorem 5.11,
Corollary 5.12, and Theorem C / Theorem 5.13) of Bakshi, Ghosh, and Kumar (`arXiv:2608.04572`) in
standard Lean axioms:
- Complete matrix-combinatorial characterization of regular inclusions
  $\mathcal{B}(\vec{d}, \Lambda) \subseteq \mathrm{M}_{\vec{n}}(\mathbb{C})$ via regular
  (equivalently, normalizer or permutation block-diagonal) inclusion matrices $\Lambda$.
- Complete characterization of unitarily regular inclusions
  $\mathcal{B}(\vec{d}, \Lambda) \subseteq \mathrm{M}_{\vec{n}}(\mathbb{C})$ via regular inclusion
  matrices $\Lambda$ whose block dimensions $d_j$ are constant on each row support $S_i$.
- Spatial unitary-conjugacy characterizations for arbitrary unital $*$-subalgebras
  $B \subseteq \mathrm{M}_{\vec{n}}(\mathbb{C})$, homogeneity criteria for multi-matrix inclusions,
  and concrete non-abelian multi-block witnesses separating regularity, unitary regularity, and
  homogeneity.

## Main declarations

- **Support reductions**: `eq_pos_mult_of_isRegular_blockDiagSubalgebra`,
  `eq_pos_mult_and_dim_of_isUnitaryRegular_blockDiagSubalgebra`.
- **Concrete inclusion characterizations**: `isRegular_inclusionSubalgebra_iff`,
  `isGroupoidRegular_inclusionSubalgebra_iff`, `inclusionSubalgebra_regular_tfae`,
  `isRegular_inclusionSubalgebra_iff_exists_perm_blockDiagonal`,
  `isRegular_inclusionSubalgebra_iff_exists_perm_blockDiagonal_pos`,
  `isUnitaryRegular_inclusionSubalgebra_iff`.
- **Spatial multi-matrix characterizations**: `isRegular_subalgebra_multiMatrix_iff`,
  `isRegular_subalgebra_multiMatrix_iff_exists_perm_blockDiagonal`,
  `isUnitaryRegular_subalgebra_multiMatrix_iff`.
- **Homogeneity and multi-block witnesses**: `injective_inclusionHom`, `inclusionEquiv`,
  `isHomogeneousCStarAlgebra_inclusionSubalgebra_iff`,
  `isRegular_iff_isUnitaryRegular_of_isHomogeneousCStarAlgebra_multiMatrix`,
  `regular_not_unitaryRegular_multiMatrix_witness`,
  `unitaryRegular_nonHomogeneous_multiMatrix_witness`.

## Source correspondence

- `sections/char_reg_sub_gen.tex` (lines 264–328):
  - `\label{thm:char_regularity}` (Theorem B / Theorem 5.11): `isRegular_inclusionSubalgebra_iff`,
    `isGroupoidRegular_inclusionSubalgebra_iff`, `inclusionSubalgebra_regular_tfae`,
    `isRegular_subalgebra_multiMatrix_iff`.
  - Corollary 5.12 (`lines 293–295`):
    `isRegular_inclusionSubalgebra_iff_exists_perm_blockDiagonal`,
    `isRegular_inclusionSubalgebra_iff_exists_perm_blockDiagonal_pos`,
    `isRegular_subalgebra_multiMatrix_iff_exists_perm_blockDiagonal`.
  - `\label{thm:char_unitary_regularity}` (Theorem C / Theorem 5.13):
    `isUnitaryRegular_inclusionSubalgebra_iff`, `isUnitaryRegular_subalgebra_multiMatrix_iff`,
    `regular_not_unitaryRegular_multiMatrix_witness`,
    `unitaryRegular_nonHomogeneous_multiMatrix_witness`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped ComplexOrder Matrix

namespace Papers.arxiv_2608_04572

/-! ### Row-Support, Column-Support, and Block-Diagonal Reductions -/

section SupportAndBlockReduction

private lemma sum_comp_of_outside_zero {k₁ k₂ m : ℕ} {d₂ p₂ : Fin k₂ → ℕ}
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

private lemma exists_comp_eq_of_injective {k₁ k₂ : ℕ} (A : Fin k₂ → Type*) [∀ j, Zero (A j)]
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

private noncomputable def injBlockIndexEquiv {k₁ k₂ : ℕ} (d₂ p₂ : Fin k₂ → ℕ)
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

private noncomputable def injBratteliPerm {k₁ k₂ m : ℕ} (d₂ p₂ : Fin k₂ → ℕ)
    {f : Fin k₁ → Fin k₂} (hf : Function.Injective f) {p₁ : Fin k₁ → ℕ}
    (hp_eq : ∀ q : Fin k₁, p₁ q = p₂ (f q))
    (hp_zero : ∀ j : Fin k₂, (∀ q : Fin k₁, f q ≠ j) → p₂ j = 0)
    (hn₁ : ∑ q : Fin k₁, d₂ (f q) * p₁ q = m) (hn₂ : ∑ j : Fin k₂, d₂ j * p₂ j = m) :
    Fin m ≃ Fin m :=
  (CStarMatrix.bratteliBlockIndexEquiv p₁ (fun q ↦ d₂ (f q))
    (by simp_rw [Nat.mul_comm]; exact hn₁)).symm.trans
    ((injBlockIndexEquiv d₂ p₂ hf hp_eq hp_zero).trans
      (CStarMatrix.bratteliBlockIndexEquiv p₂ d₂ (by simp_rw [Nat.mul_comm]; exact hn₂)))

private lemma reindex_blockDiagHom_of_injective {k₁ k₂ m : ℕ} (d₂ p₂ : Fin k₂ → ℕ)
    {f : Fin k₁ → Fin k₂} (hf : Function.Injective f) {p₁ : Fin k₁ → ℕ}
    (hp_eq : ∀ q : Fin k₁, p₁ q = p₂ (f q))
    (hp_zero : ∀ j : Fin k₂, (∀ q : Fin k₁, f q ≠ j) → p₂ j = 0)
    (hn₁ : ∑ q : Fin k₁, d₂ (f q) * p₁ q = m) (hn₂ : ∑ j : Fin k₂, d₂ j * p₂ j = m)
    (x : CStarMatrix.MultiMatrixCStar d₂) :
    CStarMatrix.reindexₐ ℂ ℂ (injBratteliPerm d₂ p₂ hf hp_eq hp_zero hn₁ hn₂)
      (blockDiagHom (fun q ↦ d₂ (f q)) p₁ hn₁ (fun q ↦ x (f q))) =
      blockDiagHom d₂ p₂ hn₂ x := by
  let e₁ := CStarMatrix.bratteliBlockIndexEquiv p₁ (fun q ↦ d₂ (f q))
    (by simp_rw [Nat.mul_comm]; exact hn₁)
  let e₂ := CStarMatrix.bratteliBlockIndexEquiv p₂ d₂ (by simp_rw [Nat.mul_comm]; exact hn₂)
  let eRaw := injBlockIndexEquiv d₂ p₂ hf hp_eq hp_zero
  let σ := injBratteliPerm d₂ p₂ hf hp_eq hp_zero hn₁ hn₂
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

private lemma map_blockDiagSubalgebra_of_injective {k₁ k₂ m : ℕ} (d₂ p₂ : Fin k₂ → ℕ)
    {f : Fin k₁ → Fin k₂} (hf : Function.Injective f) {p₁ : Fin k₁ → ℕ}
    (hp_eq : ∀ q : Fin k₁, p₁ q = p₂ (f q))
    (hp_zero : ∀ j : Fin k₂, (∀ q : Fin k₁, f q ≠ j) → p₂ j = 0)
    (hn₁ : ∑ q : Fin k₁, d₂ (f q) * p₁ q = m) (hn₂ : ∑ j : Fin k₂, d₂ j * p₂ j = m) :
    (blockDiagSubalgebra (fun q ↦ d₂ (f q)) p₁ hn₁).map
        (CStarMatrix.reindexₐ ℂ ℂ
          (injBratteliPerm d₂ p₂ hf hp_eq hp_zero hn₁ hn₂)).toStarAlgHom =
      blockDiagSubalgebra d₂ p₂ hn₂ := by
  ext Y
  simp only [StarSubalgebra.mem_map, mem_blockDiagSubalgebra_iff]
  refine ⟨?_, fun ⟨x, hx⟩ ↦ ⟨blockDiagHom (fun q ↦ d₂ (f q)) p₁ hn₁ (fun q ↦ x (f q)),
    ⟨fun q ↦ x (f q), rfl⟩,
    (reindex_blockDiagHom_of_injective d₂ p₂ hf hp_eq hp_zero hn₁ hn₂ x).trans hx⟩⟩
  rintro ⟨_, ⟨y, rfl⟩, rfl⟩
  obtain ⟨x, hx⟩ :=
    exists_comp_eq_of_injective (fun j ↦ CStarMatrix (Fin (d₂ j)) (Fin (d₂ j)) ℂ) hf y
  have hy : y = fun q ↦ x (f q) := funext fun q ↦ (hx q).symm
  rw [hy]
  exact ⟨x, (reindex_blockDiagHom_of_injective d₂ p₂ hf hp_eq hp_zero hn₁ hn₂ x).symm⟩

/-- **Row-support reduction for regular block-diagonal subalgebras.**
If `blockDiagSubalgebra d p hn` ($d_j > 0$, allowing zero multiplicities $p_j = 0$) is regular in
$\mathrm{M}_m(\mathbb{C})$, then all positive multiplicities coincide: $p_{j_1} = p_{j_2}$ whenever
$p_{j_1} > 0$ and $p_{j_2} > 0$. -/
theorem eq_pos_mult_of_isRegular_blockDiagSubalgebra {k m : ℕ} {d p : Fin k → ℕ}
    (hd : ∀ j, 0 < d j) (hn : ∑ j, d j * p j = m)
    (hreg : IsRegular (blockDiagSubalgebra d p hn)) :
    ∀ j₁ j₂ : Fin k, 0 < p j₁ → 0 < p j₂ → p j₁ = p j₂ := by
  classical
  let S : Finset (Fin k) := Finset.univ.filter (fun j ↦ 0 < p j)
  let k' := S.card
  let eS : Fin k' ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let f : Fin k' → Fin k := fun q ↦ (eS q).1
  have hf : Function.Injective f := Subtype.val_injective.comp eS.injective
  have hp_zero : ∀ j : Fin k, (∀ q : Fin k', f q ≠ j) → p j = 0 := fun j hj ↦ by
    by_contra hne
    have hmem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, Nat.pos_of_ne_zero hne⟩
    exact hj (eS.symm ⟨j, hmem⟩) (congrArg Subtype.val (eS.apply_symm_apply ⟨j, hmem⟩))
  have hn' : ∑ q : Fin k', d (f q) * p (f q) = m :=
    sum_comp_of_outside_zero hf (fun _ ↦ rfl) hp_zero hn
  have hmap := map_blockDiagSubalgebra_of_injective d p hf (fun _ ↦ rfl) hp_zero hn' hn
  rw [← hmap, isRegular_map_starAlgEquiv_iff] at hreg
  have hd' : ∀ q : Fin k', 0 < d (f q) := fun q ↦ hd (f q)
  have hp' : ∀ q : Fin k', 0 < p (f q) := fun q ↦ (Finset.mem_filter.mp (eS q).2).2
  have hp_eq := (isRegular_blockDiagSubalgebra_iff hd' hp' hn').mp hreg
  intro j₁ j₂ hj₁ hj₂
  let s₁ : S := ⟨j₁, Finset.mem_filter.mpr ⟨Finset.mem_univ j₁, hj₁⟩⟩
  let s₂ : S := ⟨j₂, Finset.mem_filter.mpr ⟨Finset.mem_univ j₂, hj₂⟩⟩
  have h := hp_eq (eS.symm s₁) (eS.symm s₂)
  simpa [f, s₁, s₂] using h

/-- **Row-support reduction for unitarily regular block-diagonal subalgebras.**
If `blockDiagSubalgebra d p hn` ($d_j > 0$, allowing zero multiplicities $p_j = 0$) is unitarily
regular in $\mathrm{M}_m(\mathbb{C})$, then all positive multiplicities coincide and the
corresponding block dimensions coincide: $p_{j_1} = p_{j_2}$ and $d_{j_1} = d_{j_2}$ whenever
$p_{j_1} > 0$ and $p_{j_2} > 0$. -/
theorem eq_pos_mult_and_dim_of_isUnitaryRegular_blockDiagSubalgebra {k m : ℕ}
    {d p : Fin k → ℕ} (hd : ∀ j, 0 < d j) (hn : ∑ j, d j * p j = m)
    (hureg : IsUnitaryRegular (blockDiagSubalgebra d p hn)) :
    (∀ j₁ j₂ : Fin k, 0 < p j₁ → 0 < p j₂ → p j₁ = p j₂) ∧
      (∀ j₁ j₂ : Fin k, 0 < p j₁ → 0 < p j₂ → d j₁ = d j₂) := by
  classical
  let S : Finset (Fin k) := Finset.univ.filter (fun j ↦ 0 < p j)
  let k' := S.card
  let eS : Fin k' ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let f : Fin k' → Fin k := fun q ↦ (eS q).1
  have hf : Function.Injective f := Subtype.val_injective.comp eS.injective
  have hp_zero : ∀ j : Fin k, (∀ q : Fin k', f q ≠ j) → p j = 0 := fun j hj ↦ by
    by_contra hne
    have hmem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, Nat.pos_of_ne_zero hne⟩
    exact hj (eS.symm ⟨j, hmem⟩) (congrArg Subtype.val (eS.apply_symm_apply ⟨j, hmem⟩))
  have hn' : ∑ q : Fin k', d (f q) * p (f q) = m :=
    sum_comp_of_outside_zero hf (fun _ ↦ rfl) hp_zero hn
  have hmap := map_blockDiagSubalgebra_of_injective d p hf (fun _ ↦ rfl) hp_zero hn' hn
  rw [← hmap, isUnitaryRegular_map_starAlgEquiv_iff] at hureg
  have hd' : ∀ q : Fin k', 0 < d (f q) := fun q ↦ hd (f q)
  have hp' : ∀ q : Fin k', 0 < p (f q) := fun q ↦ (Finset.mem_filter.mp (eS q).2).2
  obtain ⟨hp_eq, hd_eq⟩ := (isUnitaryRegular_blockDiagSubalgebra_iff hd' hp' hn').mp hureg
  refine ⟨fun j₁ j₂ hj₁ hj₂ ↦ ?_, fun j₁ j₂ hj₁ hj₂ ↦ ?_⟩
  · let s₁ : S := ⟨j₁, Finset.mem_filter.mpr ⟨Finset.mem_univ j₁, hj₁⟩⟩
    let s₂ : S := ⟨j₂, Finset.mem_filter.mpr ⟨Finset.mem_univ j₂, hj₂⟩⟩
    simpa [f, s₁, s₂] using hp_eq (eS.symm s₁) (eS.symm s₂)
  · let s₁ : S := ⟨j₁, Finset.mem_filter.mpr ⟨Finset.mem_univ j₁, hj₁⟩⟩
    let s₂ : S := ⟨j₂, Finset.mem_filter.mpr ⟨Finset.mem_univ j₂, hj₂⟩⟩
    simpa [f, s₁, s₂] using hd_eq (eS.symm s₁) (eS.symm s₂)

private def multiMatrixReindexEquiv {l : ℕ} {n : Fin l → ℕ}
    (σ : ∀ i : Fin l, Fin (n i) ≃ Fin (n i)) :
    CStarMatrix.MultiMatrixCStar n ≃⋆ₐ[ℂ] CStarMatrix.MultiMatrixCStar n where
  toFun X i := CStarMatrix.reindexₐ ℂ ℂ (σ i) (X i)
  invFun Y i := (CStarMatrix.reindexₐ ℂ ℂ (σ i)).symm (Y i)
  left_inv X := funext fun i ↦ (CStarMatrix.reindexₐ ℂ ℂ (σ i)).symm_apply_apply (X i)
  right_inv Y := funext fun i ↦ (CStarMatrix.reindexₐ ℂ ℂ (σ i)).apply_symm_apply (Y i)
  map_mul' X Y := funext fun i ↦ map_mul (CStarMatrix.reindexₐ ℂ ℂ (σ i)) (X i) (Y i)
  map_add' X Y := funext fun i ↦ map_add (CStarMatrix.reindexₐ ℂ ℂ (σ i)) (X i) (Y i)
  map_smul' c X := funext fun i ↦ map_smul (CStarMatrix.reindexₐ ℂ ℂ (σ i)) c (X i)
  map_star' X := funext fun i ↦ map_star (CStarMatrix.reindexₐ ℂ ℂ (σ i)) (X i)

private lemma exists_pos_col_reduction_inclusionSubalgebra {l k : ℕ} {d : Fin k → ℕ}
    {n : Fin l → ℕ} {Λ : Matrix (Fin l) (Fin k) ℕ} (hΛ : IsInclusionMatrix d n Λ) :
    ∃ (k₁ : ℕ) (f : Fin k₁ → Fin k) (_ : Function.Injective f)
      (Λ₁ : Matrix (Fin l) (Fin k₁) ℕ) (hΛ₁ : IsInclusionMatrix (fun q ↦ d (f q)) n Λ₁)
      (σ : CStarMatrix.MultiMatrixCStar n ≃⋆ₐ[ℂ] CStarMatrix.MultiMatrixCStar n),
      (∀ i q, Λ₁ i q = Λ i (f q)) ∧
      (∀ (i : Fin l) (j : Fin k), (∀ q : Fin k₁, f q ≠ j) → Λ i j = 0) ∧
      (∀ q : Fin k₁, ∃ i : Fin l, 0 < Λ₁ i q) ∧
      (inclusionSubalgebra (fun q ↦ d (f q)) Λ₁ hΛ₁).map σ.toStarAlgHom =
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
    sum_comp_of_outside_zero hf (fun _ ↦ rfl) (hp_zero i) (hΛ.row_sum i)
  have hΛ₁ : IsInclusionMatrix (fun q ↦ d (f q)) n Λ₁ := fun i ↦
    (Finset.sum_congr rfl fun q _ ↦ Nat.mul_comm (Λ₁ i q) (d (f q))).trans (hrow_sum₁ i)
  let τ : ∀ i : Fin l, Fin (n i) ≃ Fin (n i) := fun i ↦
    injBratteliPerm d (Λ i) hf (fun _ ↦ rfl) (hp_zero i) (hΛ₁.row_sum i) (hΛ.row_sum i)
  refine ⟨k₁, f, hf, Λ₁, hΛ₁, multiMatrixReindexEquiv τ, fun _ _ ↦ rfl, hp_zero, fun q ↦ ?_, ?_⟩
  · obtain ⟨i, hi⟩ := (Finset.mem_filter.mp (eC₁ q).2).2
    exact ⟨i, hi⟩
  · ext Y
    simp only [StarSubalgebra.mem_map, mem_inclusionSubalgebra_iff]
    refine ⟨?_, fun ⟨x, hx⟩ ↦ ⟨inclusionHom (fun q ↦ d (f q)) Λ₁ hΛ₁ (fun q ↦ x (f q)),
      ⟨fun q ↦ x (f q), rfl⟩, ?_⟩⟩
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      obtain ⟨x, hx⟩ :=
        exists_comp_eq_of_injective (fun j ↦ CStarMatrix (Fin (d j)) (Fin (d j)) ℂ) hf y
      have hy : y = fun q ↦ x (f q) := funext fun q ↦ (hx q).symm
      refine ⟨x, funext fun i ↦ ?_⟩
      change blockDiagHom d (Λ i) (hΛ.row_sum i) x =
        CStarMatrix.reindexₐ ℂ ℂ (τ i) (blockDiagHom (fun q ↦ d (f q)) (Λ₁ i) (hΛ₁.row_sum i) y)
      rw [hy]
      exact (reindex_blockDiagHom_of_injective d (Λ i) hf (fun _ ↦ rfl) (hp_zero i)
        (hΛ₁.row_sum i) (hΛ.row_sum i) x).symm
    · rw [← hx]
      refine funext fun i ↦ ?_
      change CStarMatrix.reindexₐ ℂ ℂ (τ i)
        (blockDiagHom (fun q ↦ d (f q)) (Λ₁ i) (hΛ₁.row_sum i) (fun q ↦ x (f q))) =
        blockDiagHom d (Λ i) (hΛ.row_sum i) x
      exact reindex_blockDiagHom_of_injective d (Λ i) hf (fun _ ↦ rfl) (hp_zero i)
        (hΛ₁.row_sum i) (hΛ.row_sum i) x

private def piSigmaStarAlgEquiv {l M : ℕ} {r : Fin M → ℕ} (A : Fin l → Type*)
    [∀ i, CStarAlgebra (A i)] (eRow : (Σ m : Fin M, Fin (r m)) ≃ Fin l) :
    (∀ i : Fin l, A i) ≃⋆ₐ[ℂ] (∀ m : Fin M, ∀ a : Fin (r m), A (eRow ⟨m, a⟩)) :=
  { ((Equiv.piCongrLeft A eRow).symm).trans (Equiv.piCurry fun m a ↦ A (eRow ⟨m, a⟩)) with
    map_mul' := fun _ _ ↦ rfl
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
    map_star' := fun _ ↦ rfl }

private lemma exists_piStarSubalgebra_equiv_of_submatrix_blockDiagonal {l k₁ M : ℕ}
    {d₁ : Fin k₁ → ℕ} {n : Fin l → ℕ} {Λ₁ : Matrix (Fin l) (Fin k₁) ℕ}
    (hΛ₁ : IsInclusionMatrix d₁ n Λ₁) {r c : Fin M → ℕ}
    (eRow : (Σ m : Fin M, Fin (r m)) ≃ Fin l) (eCol : (Σ m : Fin M, Fin (c m)) ≃ Fin k₁)
    (B : ∀ m : Fin M, Matrix (Fin (r m)) (Fin (c m)) ℕ)
    (hsub : Λ₁.submatrix eRow eCol = Matrix.blockDiagonal' B) :
    ∃ (hB_inc : ∀ m : Fin M,
        IsInclusionMatrix (fun b : Fin (c m) ↦ d₁ (eCol ⟨m, b⟩))
          (fun a : Fin (r m) ↦ n (eRow ⟨m, a⟩)) (B m))
      (Φ : CStarMatrix.MultiMatrixCStar n ≃⋆ₐ[ℂ]
        ∀ m : Fin M, CStarMatrix.MultiMatrixCStar (fun a : Fin (r m) ↦ n (eRow ⟨m, a⟩))),
      (inclusionSubalgebra d₁ Λ₁ hΛ₁).map Φ.toStarAlgHom =
        piStarSubalgebra (fun m : Fin M ↦
          inclusionSubalgebra (fun b : Fin (c m) ↦ d₁ (eCol ⟨m, b⟩)) (B m) (hB_inc m)) := by
  let fCol : ∀ m : Fin M, Fin (c m) → Fin k₁ := fun m b ↦ eCol ⟨m, b⟩
  have hfCol : ∀ m : Fin M, Function.Injective (fCol m) := fun m b₁ b₂ h ↦
    eq_of_heq (Sigma.mk.inj_iff.mp (eCol.injective h)).2
  have hB_eq : ∀ (m : Fin M) (a : Fin (r m)) (b : Fin (c m)),
      B m a b = Λ₁ (eRow ⟨m, a⟩) (fCol m b) := fun m a b ↦ by
    have h := congrFun (congrFun hsub ⟨m, a⟩) ⟨m, b⟩
    simpa [Matrix.submatrix_apply, Matrix.blockDiagonal'_apply_eq, fCol] using h.symm
  have hB_zero : ∀ (m : Fin M) (a : Fin (r m)) (q : Fin k₁),
      (∀ b : Fin (c m), fCol m b ≠ q) → Λ₁ (eRow ⟨m, a⟩) q = 0 := fun m a q hq ↦ by
    obtain ⟨⟨m', b'⟩, rfl⟩ := eCol.surjective q
    have hm : m ≠ m' := fun h ↦ by subst h; exact hq b' rfl
    have hent := congrFun (congrFun hsub ⟨m, a⟩) ⟨m', b'⟩
    simpa [Matrix.submatrix_apply, Matrix.blockDiagonal'_apply, dite_eq_right hm] using hent
  have hrow_sumB : ∀ (m : Fin M) (a : Fin (r m)),
      ∑ b : Fin (c m), d₁ (fCol m b) * B m a b = n (eRow ⟨m, a⟩) := fun m a ↦
    sum_comp_of_outside_zero (hfCol m) (hB_eq m a) (hB_zero m a) (hΛ₁.row_sum (eRow ⟨m, a⟩))
  have hB_inc : ∀ m : Fin M,
      IsInclusionMatrix (fun b : Fin (c m) ↦ d₁ (eCol ⟨m, b⟩))
        (fun a : Fin (r m) ↦ n (eRow ⟨m, a⟩)) (B m) := fun m a ↦
    (Finset.sum_congr rfl fun b _ ↦ Nat.mul_comm (B m a b) (d₁ (fCol m b))).trans (hrow_sumB m a)
  let τ : ∀ (m : Fin M) (a : Fin (r m)), Fin (n (eRow ⟨m, a⟩)) ≃ Fin (n (eRow ⟨m, a⟩)) :=
    fun m a ↦ injBratteliPerm d₁ (Λ₁ (eRow ⟨m, a⟩)) (hfCol m) (hB_eq m a) (hB_zero m a)
      ((hB_inc m).row_sum a) (hΛ₁.row_sum (eRow ⟨m, a⟩))
  let eRowAlg := piSigmaStarAlgEquiv (fun i ↦ CStarMatrix (Fin (n i)) (Fin (n i)) ℂ) eRow
  let eInv :
      (∀ m : Fin M, CStarMatrix.MultiMatrixCStar (fun a : Fin (r m) ↦ n (eRow ⟨m, a⟩))) ≃⋆ₐ[ℂ]
        (∀ m : Fin M, CStarMatrix.MultiMatrixCStar (fun a : Fin (r m) ↦ n (eRow ⟨m, a⟩))) :=
    { toFun := fun Y m ↦ (multiMatrixReindexEquiv (τ m)).symm (Y m)
      invFun := fun Z m ↦ multiMatrixReindexEquiv (τ m) (Z m)
      left_inv := fun Y ↦ funext fun m ↦ (multiMatrixReindexEquiv (τ m)).apply_symm_apply (Y m)
      right_inv := fun Z ↦ funext fun m ↦ (multiMatrixReindexEquiv (τ m)).symm_apply_apply (Z m)
      map_mul' := fun Y₁ Y₂ ↦ funext fun m ↦ map_mul _ (Y₁ m) (Y₂ m)
      map_add' := fun Y₁ Y₂ ↦ funext fun m ↦ map_add _ (Y₁ m) (Y₂ m)
      map_smul' := fun r₀ Y ↦ funext fun m ↦ map_smul _ r₀ (Y m)
      map_star' := fun Y ↦ funext fun m ↦ map_star _ (Y m) }
  let Φ := eRowAlg.trans eInv
  let eColPi : CStarMatrix.MultiMatrixCStar d₁ ≃
      ∀ m : Fin M, CStarMatrix.MultiMatrixCStar (fun b : Fin (c m) ↦ d₁ (eCol ⟨m, b⟩)) :=
    ((Equiv.piCongrLeft (fun q ↦ CStarMatrix (Fin (d₁ q)) (Fin (d₁ q)) ℂ) eCol).symm).trans
      (Equiv.piCurry fun m b ↦ CStarMatrix (Fin (d₁ (eCol ⟨m, b⟩))) (Fin (d₁ (eCol ⟨m, b⟩))) ℂ)
  have hΦ_hom : ∀ (x : CStarMatrix.MultiMatrixCStar d₁) (m : Fin M),
      Φ (inclusionHom d₁ Λ₁ hΛ₁ x) m =
        inclusionHom (fun b ↦ d₁ (eCol ⟨m, b⟩)) (B m) (hB_inc m) (eColPi x m) := fun x m ↦ by
    funext a
    change (CStarMatrix.reindexₐ ℂ ℂ (τ m a)).symm
        (blockDiagHom d₁ (Λ₁ (eRow ⟨m, a⟩)) (hΛ₁.row_sum (eRow ⟨m, a⟩)) x) =
      blockDiagHom (fun b ↦ d₁ (fCol m b)) (B m a) ((hB_inc m).row_sum a) (fun b ↦ x (fCol m b))
    rw [← reindex_blockDiagHom_of_injective d₁ (Λ₁ (eRow ⟨m, a⟩)) (hfCol m) (hB_eq m a)
      (hB_zero m a) ((hB_inc m).row_sum a) (hΛ₁.row_sum (eRow ⟨m, a⟩)) x]
    exact (CStarMatrix.reindexₐ ℂ ℂ (τ m a)).symm_apply_apply _
  refine ⟨hB_inc, Φ, ?_⟩
  ext Y
  simp only [StarSubalgebra.mem_map, mem_piStarSubalgebra_iff, mem_inclusionSubalgebra_iff]
  refine ⟨?_, fun hall ↦ ?_⟩
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact fun m ↦ ⟨eColPi x m, (hΦ_hom x m).symm⟩
  · choose y hy using hall
    let x := eColPi.symm y
    refine ⟨inclusionHom d₁ Λ₁ hΛ₁ x, ⟨x, rfl⟩, funext fun m ↦ ?_⟩
    change Φ (inclusionHom d₁ Λ₁ hΛ₁ x) m = Y m
    rw [hΦ_hom x m, show eColPi x = y from eColPi.apply_symm_apply y, hy m]

private lemma exists_pos_entry_of_isInclusionMatrix {l k : ℕ} {d : Fin k → ℕ} {n : Fin l → ℕ}
    {Λ : Matrix (Fin l) (Fin k) ℕ} (hn : ∀ i, 0 < n i) (hΛ : IsInclusionMatrix d n Λ)
    (i : Fin l) : ∃ j : Fin k, 0 < Λ i j := by
  by_contra hall
  push Not at hall
  have hzero : ∑ j : Fin k, Λ i j * d j = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by rw [Nat.le_zero.mp (hall j), zero_mul]
  exact (hn i).ne (hzero.symm.trans (hΛ i))

end SupportAndBlockReduction

/-! ### General Regularity and Unitary Regularity Characterizations -/

section GeneralRegularityCharacterizations

/-- **Characterization of regular multi-matrix inclusions.**
For positive dimension vectors $\vec{d} \in \mathbb{N}_+^k$ and $\vec{n} \in \mathbb{N}_+^l$ and
an inclusion matrix $\Lambda \in \mathrm{M}_{l \times k}(\mathbb{N})$ satisfying
$\Lambda \vec{d} = \vec{n}$, the concrete subalgebra
$\mathcal{B}(\vec{d}, \Lambda) \subseteq \mathrm{M}_{\vec{n}}(\mathbb{C})$ is regular if and only
if $\Lambda$ is a regular matrix. -/
theorem isRegular_inclusionSubalgebra_iff {l k : ℕ} {d : Fin k → ℕ} {n : Fin l → ℕ}
    {Λ : Matrix (Fin l) (Fin k) ℕ} (hd : ∀ j, 0 < d j) (hn : ∀ i, 0 < n i)
    (hΛ : IsInclusionMatrix d n Λ) :
    IsRegular (inclusionSubalgebra d Λ hΛ) ↔ IsRegularMatrix Λ := by
  refine ⟨fun hreg ↦ ?_, fun hΛ_reg ↦ ?_⟩
  · rw [isRegularMatrix_iff_forall_pos_eq]
    refine ⟨fun i j j' hj hj' ↦
        eq_pos_mult_of_isRegular_blockDiagSubalgebra hd (hΛ.row_sum i)
          (isRegular_blockDiagSubalgebra_row_of_isRegular_inclusionSubalgebra hΛ hreg i)
          j j' hj hj',
      fun i j hj j' hj' i' ↦
        eq_col_of_isRegular_inclusionSubalgebra hd hΛ hreg
          (mem_rowSupport_iff.mp hj) (mem_rowSupport_iff.mp hj') i'⟩
  · obtain ⟨k₁, f, _, Λ₁, hΛ₁, σ, hΛ₁_apply, _, hcol₁, hmap₁⟩ :=
      exists_pos_col_reduction_inclusionSubalgebra hΛ
    rw [← hmap₁, isRegular_map_starAlgEquiv_iff]
    have hd₁ : ∀ q : Fin k₁, 0 < d (f q) := fun q ↦ hd (f q)
    have hrow₁ : ∀ i : Fin l, ∃ q : Fin k₁, 0 < Λ₁ i q :=
      exists_pos_entry_of_isInclusionMatrix hn hΛ₁
    have hΛ₁_reg : IsRegularMatrix Λ₁ := by
      rw [isRegularMatrix_iff_forall_pos_eq] at hΛ_reg ⊢
      refine ⟨fun i q q' hq hq' ↦ ?_, fun i q hq q' hq' i' ↦ ?_⟩
      · simp only [hΛ₁_apply] at hq hq' ⊢
        exact hΛ_reg.1 i (f q) (f q') hq hq'
      · rw [mem_rowSupport_iff, hΛ₁_apply] at hq hq'
        simp only [hΛ₁_apply]
        exact hΛ_reg.2 i (f q) (mem_rowSupport_iff.mpr hq) (f q') (mem_rowSupport_iff.mpr hq') i'
    obtain ⟨M, r, c, _, _, eRow, eCol, B, _, hB_const, hsub⟩ :=
      exists_perm_blockDiagonal_pos_of_isRegularMatrix Λ₁ hΛ₁_reg hrow₁ hcol₁
    obtain ⟨hB_inc, Φ, hmap₂⟩ :=
      exists_piStarSubalgebra_equiv_of_submatrix_blockDiagonal hΛ₁ eRow eCol B hsub
    rw [← isRegular_map_starAlgEquiv_iff Φ, hmap₂]
    refine isRegular_piStarSubalgebra fun m ↦ ?_
    choose p_m hp_m_pos hp_m_eq using hB_const m
    exact isRegular_inclusionSubalgebra_of_identical_pos_cols (fun b ↦ hd₁ (eCol ⟨m, b⟩))
      hp_m_pos hp_m_eq (hB_inc m)

/-- **Groupoid regularity characterization for multi-matrix inclusions.**
For $d_j > 0$, $n_i > 0$, and $\Lambda \vec{d} = \vec{n}$, `inclusionSubalgebra d Λ hΛ` is
groupoid regular if and only if $\Lambda$ is a regular matrix. -/
theorem isGroupoidRegular_inclusionSubalgebra_iff {l k : ℕ} {d : Fin k → ℕ} {n : Fin l → ℕ}
    {Λ : Matrix (Fin l) (Fin k) ℕ} (hd : ∀ j, 0 < d j) (hn : ∀ i, 0 < n i)
    (hΛ : IsInclusionMatrix d n Λ) :
    IsGroupoidRegular (inclusionSubalgebra d Λ hΛ) ↔ IsRegularMatrix Λ := by
  rw [← isRegular_iff_isGroupoidRegular, isRegular_inclusionSubalgebra_iff hd hn hΛ]

/-- **Equivalence of operator-algebraic and matrix characterizations of regularity.**
For $d_j > 0$, $n_i > 0$, and $\Lambda \vec{d} = \vec{n}$, regularity of
`inclusionSubalgebra d Λ hΛ`, groupoid regularity of `inclusionSubalgebra d Λ hΛ`,
`IsRegularMatrix Λ`, and `IsNormalizerMatrix Λ` are mutually equivalent. -/
theorem inclusionSubalgebra_regular_tfae {l k : ℕ} {d : Fin k → ℕ} {n : Fin l → ℕ}
    {Λ : Matrix (Fin l) (Fin k) ℕ} (hd : ∀ j, 0 < d j) (hn : ∀ i, 0 < n i)
    (hΛ : IsInclusionMatrix d n Λ) :
    List.TFAE [IsRegular (inclusionSubalgebra d Λ hΛ),
      IsGroupoidRegular (inclusionSubalgebra d Λ hΛ),
      IsRegularMatrix Λ,
      IsNormalizerMatrix Λ] := by
  tfae_have 1 ↔ 2 := isRegular_iff_isGroupoidRegular (inclusionSubalgebra d Λ hΛ)
  tfae_have 1 ↔ 3 := isRegular_inclusionSubalgebra_iff hd hn hΛ
  tfae_have 3 ↔ 4 := isRegularMatrix_iff_isNormalizerMatrix Λ
  tfae_finish

/-- **Block-diagonal permutation characterization of regular multi-matrix inclusions.**
For $d_j > 0$, $n_i > 0$, and $\Lambda \vec{d} = \vec{n}$, `inclusionSubalgebra d Λ hΛ` is regular
if and only if, up to row and column permutations, $\Lambda$ is block-diagonal with blocks in which
every row consists of equal positive integers (allowing empty-row or empty-column blocks to absorb
any all-zero columns). -/
theorem isRegular_inclusionSubalgebra_iff_exists_perm_blockDiagonal {l k : ℕ}
    {d : Fin k → ℕ} {n : Fin l → ℕ} {Λ : Matrix (Fin l) (Fin k) ℕ}
    (hd : ∀ j, 0 < d j) (hn : ∀ i, 0 < n i) (hΛ : IsInclusionMatrix d n Λ) :
    IsRegular (inclusionSubalgebra d Λ hΛ) ↔
      ∃ (M : ℕ) (r c : Fin M → ℕ) (_ : ∑ m, r m = l) (_ : ∑ m, c m = k)
        (eRow : (Σ m : Fin M, Fin (r m)) ≃ Fin l)
        (eCol : (Σ m : Fin M, Fin (c m)) ≃ Fin k)
        (B : ∀ m : Fin M, Matrix (Fin (r m)) (Fin (c m)) ℕ),
        (∀ m (i : Fin (r m)), ∃ p : ℕ, 0 < p ∧ ∀ j : Fin (c m), B m i j = p) ∧
          Λ.submatrix eRow eCol = Matrix.blockDiagonal' B := by
  rw [isRegular_inclusionSubalgebra_iff hd hn hΛ, isRegularMatrix_iff_exists_perm_blockDiagonal]

/-- **Strict nonempty-block permutation characterization of regular multi-matrix inclusions.**
When $d_j > 0$, $n_i > 0$, $\Lambda \vec{d} = \vec{n}$, and every column of $\Lambda$ has at least
one positive entry (equivalently, $\Phi_\Lambda$ is injective), `inclusionSubalgebra d Λ hΛ` is
regular if and only if $\Lambda$ is permutation-equivalent to a block-diagonal matrix with
nonempty blocks ($r_m > 0$, $c_m > 0$) whose rows are constant positive vectors. -/
theorem isRegular_inclusionSubalgebra_iff_exists_perm_blockDiagonal_pos {l k : ℕ}
    {d : Fin k → ℕ} {n : Fin l → ℕ} {Λ : Matrix (Fin l) (Fin k) ℕ}
    (hd : ∀ j, 0 < d j) (hn : ∀ i, 0 < n i) (hΛ : IsInclusionMatrix d n Λ)
    (hcol : ∀ j : Fin k, ∃ i : Fin l, 0 < Λ i j) :
    IsRegular (inclusionSubalgebra d Λ hΛ) ↔
      ∃ (M : ℕ) (r c : Fin M → ℕ) (_ : ∑ m, r m = l) (_ : ∑ m, c m = k)
        (eRow : (Σ m : Fin M, Fin (r m)) ≃ Fin l)
        (eCol : (Σ m : Fin M, Fin (c m)) ≃ Fin k)
        (B : ∀ m : Fin M, Matrix (Fin (r m)) (Fin (c m)) ℕ),
        (∀ m : Fin M, 0 < r m ∧ 0 < c m) ∧
        (∀ m (i : Fin (r m)), ∃ p : ℕ, 0 < p ∧ ∀ j : Fin (c m), B m i j = p) ∧
          Λ.submatrix eRow eCol = Matrix.blockDiagonal' B := by
  refine ⟨fun hreg ↦ exists_perm_blockDiagonal_pos_of_isRegularMatrix Λ
      ((isRegular_inclusionSubalgebra_iff hd hn hΛ).mp hreg)
      (exists_pos_entry_of_isInclusionMatrix hn hΛ) hcol,
    fun ⟨M, r, c, hr, hc, eRow, eCol, B, _, hB, hsub⟩ ↦
      (isRegular_inclusionSubalgebra_iff_exists_perm_blockDiagonal hd hn hΛ).mpr
        ⟨M, r, c, hr, hc, eRow, eCol, B, hB, hsub⟩⟩

/-- **Characterization of unitarily regular multi-matrix inclusions.**
For positive dimension vectors $\vec{d} \in \mathbb{N}_+^k$ and $\vec{n} \in \mathbb{N}_+^l$ and
an inclusion matrix $\Lambda \in \mathrm{M}_{l \times k}(\mathbb{N})$ satisfying
$\Lambda \vec{d} = \vec{n}$, the concrete subalgebra
$\mathcal{B}(\vec{d}, \Lambda) \subseteq \mathrm{M}_{\vec{n}}(\mathbb{C})$ is unitarily regular if
and only if $\Lambda$ is a regular matrix and $d_j = d_{j'}$ whenever $j, j' \in S_i$ lie in the
same row support of $\Lambda$. -/
theorem isUnitaryRegular_inclusionSubalgebra_iff {l k : ℕ} {d : Fin k → ℕ} {n : Fin l → ℕ}
    {Λ : Matrix (Fin l) (Fin k) ℕ} (hd : ∀ j, 0 < d j) (hn : ∀ i, 0 < n i)
    (hΛ : IsInclusionMatrix d n Λ) :
    IsUnitaryRegular (inclusionSubalgebra d Λ hΛ) ↔
      IsRegularMatrix Λ ∧
        ∀ i : Fin l, ∀ j ∈ rowSupport Λ i, ∀ j' ∈ rowSupport Λ i, d j = d j' := by
  refine ⟨fun hureg ↦ ⟨(isRegular_inclusionSubalgebra_iff hd hn hΛ).mp hureg.isRegular,
      fun i j hj j' hj' ↦ (eq_pos_mult_and_dim_of_isUnitaryRegular_blockDiagSubalgebra hd
        (hΛ.row_sum i)
        (isUnitaryRegular_blockDiagSubalgebra_row_of_isUnitaryRegular_inclusionSubalgebra
          hΛ hureg i)).2 j j' (mem_rowSupport_iff.mp hj) (mem_rowSupport_iff.mp hj')⟩,
    fun ⟨hΛ_reg, hd_supp⟩ ↦ ?_⟩
  obtain ⟨k₁, f, _, Λ₁, hΛ₁, σ, hΛ₁_apply, _, hcol₁, hmap₁⟩ :=
    exists_pos_col_reduction_inclusionSubalgebra hΛ
  rw [← hmap₁, isUnitaryRegular_map_starAlgEquiv_iff]
  have hd₁ : ∀ q : Fin k₁, 0 < d (f q) := fun q ↦ hd (f q)
  have hrow₁ : ∀ i : Fin l, ∃ q : Fin k₁, 0 < Λ₁ i q :=
    exists_pos_entry_of_isInclusionMatrix hn hΛ₁
  have hΛ₁_reg : IsRegularMatrix Λ₁ := by
    rw [isRegularMatrix_iff_forall_pos_eq] at hΛ_reg ⊢
    refine ⟨fun i q q' hq hq' ↦ ?_, fun i q hq q' hq' i' ↦ ?_⟩
    · simp only [hΛ₁_apply] at hq hq' ⊢
      exact hΛ_reg.1 i (f q) (f q') hq hq'
    · rw [mem_rowSupport_iff, hΛ₁_apply] at hq hq'
      simp only [hΛ₁_apply]
      exact hΛ_reg.2 i (f q) (mem_rowSupport_iff.mpr hq) (f q') (mem_rowSupport_iff.mpr hq') i'
  have hd₁_supp : ∀ i : Fin l, ∀ q ∈ rowSupport Λ₁ i, ∀ q' ∈ rowSupport Λ₁ i,
      d (f q) = d (f q') := fun i q hq q' hq' ↦ by
    rw [mem_rowSupport_iff, hΛ₁_apply] at hq hq'
    exact hd_supp i (f q) (mem_rowSupport_iff.mpr hq) (f q') (mem_rowSupport_iff.mpr hq')
  obtain ⟨M, r, c, _, _, eRow, eCol, B, hrc_pos, hB_const, hsub⟩ :=
    exists_perm_blockDiagonal_pos_of_isRegularMatrix Λ₁ hΛ₁_reg hrow₁ hcol₁
  obtain ⟨hB_inc, Φ, hmap₂⟩ :=
    exists_piStarSubalgebra_equiv_of_submatrix_blockDiagonal hΛ₁ eRow eCol B hsub
  rw [← isUnitaryRegular_map_starAlgEquiv_iff Φ, hmap₂]
  refine isUnitaryRegular_piStarSubalgebra fun m ↦ ?_
  choose p_m hp_m_pos hp_m_eq using hB_const m
  have hd_block_eq : ∀ b₁ b₂ : Fin (c m), d (f (eCol ⟨m, b₁⟩)) = d (f (eCol ⟨m, b₂⟩)) := by
    intro b₁ b₂
    let a₀ : Fin (r m) := ⟨0, (hrc_pos m).1⟩
    have hpos : ∀ b : Fin (c m), eCol ⟨m, b⟩ ∈ rowSupport Λ₁ (eRow ⟨m, a₀⟩) := fun b ↦ by
      rw [mem_rowSupport_iff]
      have hent := congrFun (congrFun hsub ⟨m, a₀⟩) ⟨m, b⟩
      have heq : Λ₁ (eRow ⟨m, a₀⟩) (eCol ⟨m, b⟩) = p_m a₀ := by
        simpa [Matrix.submatrix_apply, Matrix.blockDiagonal'_apply_eq, hp_m_eq a₀ b] using hent
      rw [heq]
      exact hp_m_pos a₀
    exact hd₁_supp (eRow ⟨m, a₀⟩) (eCol ⟨m, b₁⟩)
      (hpos b₁) (eCol ⟨m, b₂⟩) (hpos b₂)
  exact isUnitaryRegular_inclusionSubalgebra_of_identical_pos_cols
    (fun b ↦ hd₁ (eCol ⟨m, b⟩)) hd_block_eq hp_m_pos hp_m_eq (hB_inc m)

/-- **Spatial characterization of regular unital subalgebras of
$\mathrm{M}_{\vec{n}}(\mathbb{C})$.**
When every $n_i > 0$, a unital $*$-subalgebra $B \subseteq \mathrm{M}_{\vec{n}}(\mathbb{C})$ is
regular if and only if $B = u \mathcal{B}(\vec{d}, \Lambda) u^*$ for some $k \in \mathbb{N}$,
positive block sizes $d_j > 0$, regular inclusion matrix $\Lambda$ ($\Lambda \vec{d} = \vec{n}$),
and unitary $u \in \mathcal{U}(\mathrm{M}_{\vec{n}}(\mathbb{C}))$. -/
theorem isRegular_subalgebra_multiMatrix_iff {l : ℕ} {n : Fin l → ℕ} (hn : ∀ i, 0 < n i)
    (B : StarSubalgebra ℂ (CStarMatrix.MultiMatrixCStar n)) :
    IsRegular B ↔
      ∃ (k : ℕ) (d : Fin k → ℕ) (Λ : Matrix (Fin l) (Fin k) ℕ)
        (hΛ : IsInclusionMatrix d n Λ) (u : unitary (CStarMatrix.MultiMatrixCStar n)),
        (∀ j, 0 < d j) ∧
        B = (inclusionSubalgebra d Λ hΛ).map (Unitary.conjStarAlgAut ℂ _ u).toStarAlgHom ∧
        IsRegularMatrix Λ := by
  refine ⟨fun hreg ↦ ?_, fun ⟨k, d, Λ, hΛ, u, hd, hB, hΛ_reg⟩ ↦ ?_⟩
  · obtain ⟨k, d, Λ, hΛ, u, _, hd, hB⟩ := exists_unitary_conj_inclusionSubalgebra hn B
    rw [hB, isRegular_map_starAlgEquiv_iff] at hreg
    exact ⟨k, d, Λ, hΛ, u, hd, hB, (isRegular_inclusionSubalgebra_iff hd hn hΛ).mp hreg⟩
  · rw [hB, isRegular_map_starAlgEquiv_iff]
    exact (isRegular_inclusionSubalgebra_iff hd hn hΛ).mpr hΛ_reg

/-- **Spatial block-diagonal characterization of regular unital subalgebras of
$\mathrm{M}_{\vec{n}}(\mathbb{C})$.**
When every $n_i > 0$, a unital $*$-subalgebra $B \subseteq \mathrm{M}_{\vec{n}}(\mathbb{C})$ is
regular if and only if $B$ is unitarily conjugate to $\mathcal{B}(\vec{d}, \Lambda)$ ($d_j > 0$,
$\Lambda \vec{d} = \vec{n}$) where $\Lambda$ is permutation-equivalent to a block-diagonal matrix
with constant positive rows in each block. -/
theorem isRegular_subalgebra_multiMatrix_iff_exists_perm_blockDiagonal {l : ℕ} {n : Fin l → ℕ}
    (hn : ∀ i, 0 < n i) (B : StarSubalgebra ℂ (CStarMatrix.MultiMatrixCStar n)) :
    IsRegular B ↔
      ∃ (k : ℕ) (d : Fin k → ℕ) (Λ : Matrix (Fin l) (Fin k) ℕ)
        (hΛ : IsInclusionMatrix d n Λ) (u : unitary (CStarMatrix.MultiMatrixCStar n)),
        (∀ j, 0 < d j) ∧
        B = (inclusionSubalgebra d Λ hΛ).map (Unitary.conjStarAlgAut ℂ _ u).toStarAlgHom ∧
        ∃ (M : ℕ) (r c : Fin M → ℕ) (_ : ∑ m, r m = l) (_ : ∑ m, c m = k)
          (eRow : (Σ m : Fin M, Fin (r m)) ≃ Fin l)
          (eCol : (Σ m : Fin M, Fin (c m)) ≃ Fin k)
          (B_blk : ∀ m : Fin M, Matrix (Fin (r m)) (Fin (c m)) ℕ),
          (∀ m (i : Fin (r m)), ∃ p : ℕ, 0 < p ∧ ∀ j : Fin (c m), B_blk m i j = p) ∧
            Λ.submatrix eRow eCol = Matrix.blockDiagonal' B_blk := by
  rw [isRegular_subalgebra_multiMatrix_iff hn B]
  refine exists_congr fun k ↦ exists_congr fun d ↦ exists_congr fun Λ ↦
    exists_congr fun hΛ ↦ exists_congr fun u ↦ and_congr_right fun _ ↦
      and_congr_right fun _ ↦ isRegularMatrix_iff_exists_perm_blockDiagonal Λ

/-- **Spatial characterization of unitarily regular unital subalgebras of
$\mathrm{M}_{\vec{n}}(\mathbb{C})$.**
When every $n_i > 0$, a unital $*$-subalgebra $B \subseteq \mathrm{M}_{\vec{n}}(\mathbb{C})$ is
unitarily regular if and only if $B = u \mathcal{B}(\vec{d}, \Lambda) u^*$ for some
$k \in \mathbb{N}$, positive block sizes $d_j > 0$, regular inclusion matrix $\Lambda$
($\Lambda \vec{d} = \vec{n}$) satisfying $d_j = d_{j'}$ on each row support $S_i$, and unitary
$u \in \mathcal{U}(\mathrm{M}_{\vec{n}}(\mathbb{C}))$. -/
theorem isUnitaryRegular_subalgebra_multiMatrix_iff {l : ℕ} {n : Fin l → ℕ} (hn : ∀ i, 0 < n i)
    (B : StarSubalgebra ℂ (CStarMatrix.MultiMatrixCStar n)) :
    IsUnitaryRegular B ↔
      ∃ (k : ℕ) (d : Fin k → ℕ) (Λ : Matrix (Fin l) (Fin k) ℕ)
        (hΛ : IsInclusionMatrix d n Λ) (u : unitary (CStarMatrix.MultiMatrixCStar n)),
        (∀ j, 0 < d j) ∧
        B = (inclusionSubalgebra d Λ hΛ).map (Unitary.conjStarAlgAut ℂ _ u).toStarAlgHom ∧
        IsRegularMatrix Λ ∧
        (∀ i : Fin l, ∀ j ∈ rowSupport Λ i, ∀ j' ∈ rowSupport Λ i, d j = d j') := by
  refine ⟨fun hureg ↦ ?_, fun ⟨k, d, Λ, hΛ, u, hd, hB, hΛ_reg, hd_supp⟩ ↦ ?_⟩
  · obtain ⟨k, d, Λ, hΛ, u, _, hd, hB⟩ := exists_unitary_conj_inclusionSubalgebra hn B
    rw [hB, isUnitaryRegular_map_starAlgEquiv_iff] at hureg
    obtain ⟨hΛ_reg, hd_supp⟩ := (isUnitaryRegular_inclusionSubalgebra_iff hd hn hΛ).mp hureg
    exact ⟨k, d, Λ, hΛ, u, hd, hB, hΛ_reg, hd_supp⟩
  · rw [hB, isUnitaryRegular_map_starAlgEquiv_iff]
    exact (isUnitaryRegular_inclusionSubalgebra_iff hd hn hΛ).mpr ⟨hΛ_reg, hd_supp⟩

end GeneralRegularityCharacterizations

/-! ### Homogeneity of Multi-Matrix Inclusions and Non-Abelian Multi-Block Witnesses -/

section HomogeneityAndWitnesses

private noncomputable def subalgebraMapStarAlgEquiv {A₁ A₂ : Type*} [CStarAlgebra A₁]
    [CStarAlgebra A₂] (σ : A₁ ≃⋆ₐ[ℂ] A₂) {B₁ : StarSubalgebra ℂ A₁} {B₂ : StarSubalgebra ℂ A₂}
    (hmap : B₁.map σ.toStarAlgHom = B₂) : B₁ ≃⋆ₐ[ℂ] B₂ :=
  StarAlgEquiv.ofBijective
    ({ toFun := fun x ↦ ⟨σ x.1, hmap ▸ ⟨x.1, x.2, rfl⟩⟩
       map_one' := Subtype.ext σ.toStarAlgHom.map_one
       map_mul' := fun _ _ ↦ Subtype.ext (map_mul σ _ _)
       map_zero' := Subtype.ext (map_zero σ)
       map_add' := fun _ _ ↦ Subtype.ext (map_add σ _ _)
       commutes' := fun r ↦ Subtype.ext (σ.toStarAlgHom.commutes r)
       map_star' := fun _ ↦ Subtype.ext (map_star σ _) } : B₁ →⋆ₐ[ℂ] B₂)
    ⟨fun x y h ↦ Subtype.ext (σ.injective (congrArg Subtype.val h)),
     fun y ↦ by
       obtain ⟨x, hx, hxy⟩ : y.1 ∈ B₁.map σ.toStarAlgHom := hmap.symm ▸ y.2
       exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩

/-- When every column of $\Lambda$ has at least one positive entry, `inclusionHom d Λ hΛ` is
injective. -/
theorem injective_inclusionHom {l k : ℕ} {d : Fin k → ℕ} {n : Fin l → ℕ}
    {Λ : Matrix (Fin l) (Fin k) ℕ} (hΛ : IsInclusionMatrix d n Λ)
    (hcol : ∀ j : Fin k, ∃ i : Fin l, 0 < Λ i j) :
    Function.Injective (inclusionHom d Λ hΛ) := by
  intro x y hxy
  ext j a b
  obtain ⟨i, hi⟩ := hcol j
  let e := CStarMatrix.bratteliBlockIndexEquiv (Λ i) d (hΛ i)
  let u := e ⟨⟨j, ⟨0, hi⟩⟩, a⟩
  let v := e ⟨⟨j, ⟨0, hi⟩⟩, b⟩
  have hent : Matrix.blockDiagonal' (fun q : (Σ t : Fin k, Fin (Λ i t)) ↦
        CStarMatrix.ofMatrix.symm (x q.1)) (e.symm u) (e.symm v) =
      Matrix.blockDiagonal' (fun q : (Σ t : Fin k, Fin (Λ i t)) ↦
        CStarMatrix.ofMatrix.symm (y q.1)) (e.symm u) (e.symm v) :=
    congrFun (congrFun (congrFun hxy i) u) v
  dsimp [u, v] at hent
  rw [e.symm_apply_apply, e.symm_apply_apply, Matrix.blockDiagonal'_apply_eq,
    Matrix.blockDiagonal'_apply_eq] at hent
  exact hent

/-- Canonical unital $*$-isomorphism $\mathrm{M}_{\vec{d}}(\mathbb{C}) \simeq_{\star a}
\mathcal{B}(\vec{d}, \Lambda)$ when every column of $\Lambda$ contains a positive entry. -/
noncomputable def inclusionEquiv {l k : ℕ} (d : Fin k → ℕ) {n : Fin l → ℕ}
    (Λ : Matrix (Fin l) (Fin k) ℕ) (hΛ : IsInclusionMatrix d n Λ)
    (hcol : ∀ j : Fin k, ∃ i : Fin l, 0 < Λ i j) :
    CStarMatrix.MultiMatrixCStar d ≃⋆ₐ[ℂ] inclusionSubalgebra d Λ hΛ :=
  StarAlgEquiv.ofBijective
    ({ toFun := fun x ↦ ⟨inclusionHom d Λ hΛ x, x, rfl⟩
       map_one' := Subtype.ext (map_one _)
       map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _)
       map_zero' := Subtype.ext (map_zero _)
       map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
       commutes' := fun r ↦ Subtype.ext ((inclusionHom d Λ hΛ).commutes r)
       map_star' := fun _ ↦ Subtype.ext (map_star _ _) } :
      CStarMatrix.MultiMatrixCStar d →⋆ₐ[ℂ] inclusionSubalgebra d Λ hΛ)
    ⟨fun _ _ h ↦ injective_inclusionHom hΛ hcol (congrArg Subtype.val h),
     fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩

/-- Evaluation of `inclusionEquiv` inside the ambient multi-matrix algebra. -/
@[simp, grind =] theorem coe_inclusionEquiv_apply {l k : ℕ} (d : Fin k → ℕ) {n : Fin l → ℕ}
    (Λ : Matrix (Fin l) (Fin k) ℕ) (hΛ : IsInclusionMatrix d n Λ)
    (hcol : ∀ j : Fin k, ∃ i : Fin l, 0 < Λ i j) (x : CStarMatrix.MultiMatrixCStar d) :
    (inclusionEquiv d Λ hΛ hcol x : CStarMatrix.MultiMatrixCStar n) =
      inclusionHom d Λ hΛ x := rfl

/-- **Homogeneity criterion for faithful multi-matrix inclusions.**
When $d_j > 0$ and every column of $\Lambda$ has a positive entry, `inclusionSubalgebra d Λ hΛ` is
a homogeneous $C^*$-algebra if and only if $d_1 = \cdots = d_k$. -/
theorem isHomogeneousCStarAlgebra_inclusionSubalgebra_iff {l k : ℕ} {d : Fin k → ℕ}
    {n : Fin l → ℕ} {Λ : Matrix (Fin l) (Fin k) ℕ} (hd : ∀ j, 0 < d j)
    (hΛ : IsInclusionMatrix d n Λ) (hcol : ∀ j : Fin k, ∃ i : Fin l, 0 < Λ i j) :
    IsHomogeneousCStarAlgebra (inclusionSubalgebra d Λ hΛ) ↔ ∀ j₁ j₂ : Fin k, d j₁ = d j₂ := by
  rw [← isHomogeneousCStarAlgebra_of_starAlgEquiv (inclusionEquiv d Λ hΛ hcol),
    isHomogeneousCStarAlgebra_multiMatrixCStar_iff hd]

/-- **Regularity and unitary regularity coincide for homogeneous subalgebras of
$\mathrm{M}_{\vec{n}}(\mathbb{C})$.**
When every $n_i > 0$, any homogeneous unital $*$-subalgebra
$B \subseteq \mathrm{M}_{\vec{n}}(\mathbb{C})$ is regular if and only if it is unitarily
regular. -/
theorem isRegular_iff_isUnitaryRegular_of_isHomogeneousCStarAlgebra_multiMatrix
    {l : ℕ} {n : Fin l → ℕ} (hn : ∀ i, 0 < n i)
    (B : StarSubalgebra ℂ (CStarMatrix.MultiMatrixCStar n))
    (hB : IsHomogeneousCStarAlgebra B) :
    IsRegular B ↔ IsUnitaryRegular B := by
  refine ⟨fun hreg ↦ ?_, IsUnitaryRegular.isRegular⟩
  obtain ⟨k, d, Λ, hΛ, u, hd, hmap, hΛ_reg⟩ := (isRegular_subalgebra_multiMatrix_iff hn B).mp hreg
  have hInc_hom : IsHomogeneousCStarAlgebra (inclusionSubalgebra d Λ hΛ) :=
    (isHomogeneousCStarAlgebra_of_starAlgEquiv
      (subalgebraMapStarAlgEquiv (Unitary.conjStarAlgAut ℂ _ u) hmap.symm)).mpr hB
  obtain ⟨k₁, f, _, Λ₁, hΛ₁, τ, _, hp_zero, hcol₁, hmap₁⟩ :=
    exists_pos_col_reduction_inclusionSubalgebra hΛ
  have hd₁_eq : ∀ q₁ q₂ : Fin k₁, d (f q₁) = d (f q₂) :=
    (isHomogeneousCStarAlgebra_inclusionSubalgebra_iff (fun q ↦ hd (f q)) hΛ₁ hcol₁).mp
      ((isHomogeneousCStarAlgebra_of_starAlgEquiv (subalgebraMapStarAlgEquiv τ hmap₁)).mpr hInc_hom)
  refine (isUnitaryRegular_subalgebra_multiMatrix_iff hn B).mpr ⟨k, d, Λ, hΛ, u, hd, hmap,
    hΛ_reg, fun i j hj j' hj' ↦ ?_⟩
  obtain ⟨q, rfl⟩ : ∃ q : Fin k₁, f q = j := by
    by_contra h; push Not at h
    exact (mem_rowSupport_iff.mp hj).ne' (hp_zero i j h)
  obtain ⟨q', rfl⟩ : ∃ q' : Fin k₁, f q' = j' := by
    by_contra h; push Not at h
    exact (mem_rowSupport_iff.mp hj').ne' (hp_zero i j' h)
  exact hd₁_eq q q'

private lemma not_isAbelianSubalgebra_inclusionSubalgebra_of_two_le {l k : ℕ} {d : Fin k → ℕ}
    {n : Fin l → ℕ} {Λ : Matrix (Fin l) (Fin k) ℕ} (hΛ : IsInclusionMatrix d n Λ)
    {i₀ : Fin l} {j₀ : Fin k} (hpos : 0 < Λ i₀ j₀) (hd2 : 2 ≤ d j₀) :
    ¬ IsAbelianSubalgebra (inclusionSubalgebra d Λ hΛ) := by
  intro hab
  let e₀ : Fin (d j₀) := ⟨0, by omega⟩
  let e₁ : Fin (d j₀) := ⟨1, by omega⟩
  have he01 : e₁ ≠ e₀ := fun h ↦ by simpa [e₀, e₁] using congrArg Fin.val h
  let x := CStarMatrix.piSingleNonUnitalStarAlgHom d j₀ (CStarMatrix.stdBasis e₀ e₁)
  let y := CStarMatrix.piSingleNonUnitalStarAlgHom d j₀ (CStarMatrix.stdBasis e₁ e₀)
  have hcomm : inclusionHom d Λ hΛ (x * y) = inclusionHom d Λ hΛ (y * x) := by
    rw [map_mul, map_mul]
    exact hab _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  let e := CStarMatrix.bratteliBlockIndexEquiv (Λ i₀) d (hΛ i₀)
  let s₀ := e ⟨⟨j₀, ⟨0, hpos⟩⟩, e₀⟩
  have hent : Matrix.blockDiagonal' (fun q : (Σ t : Fin k, Fin (Λ i₀ t)) ↦
        CStarMatrix.ofMatrix.symm ((x * y) q.1)) (e.symm s₀) (e.symm s₀) =
      Matrix.blockDiagonal' (fun q : (Σ t : Fin k, Fin (Λ i₀ t)) ↦
        CStarMatrix.ofMatrix.symm ((y * x) q.1)) (e.symm s₀) (e.symm s₀) :=
    congrFun (congrFun (congrFun hcomm i₀) s₀) s₀
  dsimp [s₀] at hent
  rw [e.symm_apply_apply, Matrix.blockDiagonal'_apply_eq, Matrix.blockDiagonal'_apply_eq] at hent
  change ((x * y) j₀) e₀ e₀ = ((y * x) j₀) e₀ e₀ at hent
  simp only [x, y, Pi.mul_apply, CStarMatrix.piSingleNonUnitalStarAlgHom_apply_same,
    CStarMatrix.stdBasis_mul, ↓reduceIte, CStarMatrix.stdBasis_apply, and_self, he01] at hent
  exact one_ne_zero hent

private lemma isRegularMatrix_witnessMat :
    IsRegularMatrix (Matrix.of ![![2, 2, 0], ![0, 0, 3]] : Matrix (Fin 2) (Fin 3) ℕ) := by
  rw [isRegularMatrix_iff_forall_pos_eq]
  simp only [mem_rowSupport_iff]
  refine ⟨fun i j j' ↦ by fin_cases i <;> fin_cases j <;> fin_cases j' <;> decide,
    fun i j hj j' hj' i' ↦ by
      fin_cases i <;> fin_cases j <;> fin_cases j' <;> fin_cases i' <;>
        revert hj hj' <;> decide⟩

/-- **Non-abelian multi-block regular inclusion that is not unitarily regular.**
With $\vec{d} = (2, 3, 2)^T$, $\Lambda = \begin{pmatrix} 2 & 2 & 0 \\ 0 & 0 & 3 \end{pmatrix}$, and
$\vec{n} = (10, 6)^T$, the concrete multi-matrix subalgebra
$\mathcal{B}(\vec{d}, \Lambda) \subseteq \mathrm{M}_{10}(\mathbb{C}) \oplus
\mathrm{M}_6(\mathbb{C})$ is non-abelian, regular, and groupoid regular, yet fails to be unitarily
regular because $d_0 = 2 \neq 3 = d_1$ on the first row support $S_0 = \{0, 1\}$. -/
theorem regular_not_unitaryRegular_multiMatrix_witness :
    let d : Fin 3 → ℕ := ![2, 3, 2]
    let n : Fin 2 → ℕ := ![10, 6]
    let Λ : Matrix (Fin 2) (Fin 3) ℕ := Matrix.of ![![2, 2, 0], ![0, 0, 3]]
    let hΛ : IsInclusionMatrix d n Λ := by decide
    let B := inclusionSubalgebra d Λ hΛ
    ¬ IsAbelianSubalgebra B ∧ IsRegular B ∧ IsGroupoidRegular B ∧ ¬ IsUnitaryRegular B := by
  intro d n Λ hΛ B
  have hnonab : ¬ IsAbelianSubalgebra B :=
    not_isAbelianSubalgebra_inclusionSubalgebra_of_two_le hΛ (i₀ := 0) (j₀ := 0)
      (by decide) (by decide)
  have hreg : IsRegular B :=
    (isRegular_inclusionSubalgebra_iff (by decide) (by decide) hΛ).mpr isRegularMatrix_witnessMat
  have hgreg : IsGroupoidRegular B := (isRegular_iff_isGroupoidRegular B).mp hreg
  have hnureg : ¬ IsUnitaryRegular B := by
    rw [isUnitaryRegular_inclusionSubalgebra_iff (by decide) (by decide) hΛ]
    rintro ⟨_, hd_supp⟩
    have h01 := hd_supp 0 0 (by rw [mem_rowSupport_iff]; decide)
      1 (by rw [mem_rowSupport_iff]; decide)
    exact absurd h01 (by decide)
  exact ⟨hnonab, hreg, hgreg, hnureg⟩

/-- **Non-abelian non-homogeneous multi-block inclusion that is unitarily regular.**
With $\vec{d} = (2, 2, 3)^T$, $\Lambda = \begin{pmatrix} 2 & 2 & 0 \\ 0 & 0 & 3 \end{pmatrix}$, and
$\vec{n} = (8, 9)^T$, the concrete multi-matrix subalgebra
$\mathcal{B}(\vec{d}, \Lambda) \subseteq \mathrm{M}_8(\mathbb{C}) \oplus
\mathrm{M}_9(\mathbb{C})$ is non-abelian and not a homogeneous $C^*$-algebra ($d_0 = 2 \neq 3 =
d_2$), yet is unitarily regular (hence groupoid regular and regular) because $d_j$ is constant on
each row support $S_0 = \{0, 1\}$ and $S_1 = \{2\}$. -/
theorem unitaryRegular_nonHomogeneous_multiMatrix_witness :
    let d : Fin 3 → ℕ := ![2, 2, 3]
    let n : Fin 2 → ℕ := ![8, 9]
    let Λ : Matrix (Fin 2) (Fin 3) ℕ := Matrix.of ![![2, 2, 0], ![0, 0, 3]]
    let hΛ : IsInclusionMatrix d n Λ := by decide
    let B := inclusionSubalgebra d Λ hΛ
    ¬ IsAbelianSubalgebra B ∧ ¬ IsHomogeneousCStarAlgebra B ∧
      IsUnitaryRegular B ∧ IsGroupoidRegular B ∧ IsRegular B := by
  intro d n Λ hΛ B
  have hnonab : ¬ IsAbelianSubalgebra B :=
    not_isAbelianSubalgebra_inclusionSubalgebra_of_two_le hΛ (i₀ := 0) (j₀ := 0)
      (by decide) (by decide)
  have hnhom : ¬ IsHomogeneousCStarAlgebra B := by
    dsimp only [B]
    rw [isHomogeneousCStarAlgebra_inclusionSubalgebra_iff (by decide) hΛ
      (fun j ↦ by fin_cases j <;> decide)]
    intro hall
    exact absurd (hall 0 2) (by decide)
  have hureg : IsUnitaryRegular B := by
    rw [isUnitaryRegular_inclusionSubalgebra_iff (by decide) (by decide) hΛ]
    refine ⟨isRegularMatrix_witnessMat, fun i j hj j' hj' ↦ ?_⟩
    rw [mem_rowSupport_iff] at hj hj'
    fin_cases i <;> fin_cases j <;> fin_cases j' <;> revert hj hj' <;> decide
  exact ⟨hnonab, hnhom, hureg, hureg.isGroupoidRegular, hureg.isRegular⟩

end HomogeneityAndWitnesses

end Papers.arxiv_2608_04572

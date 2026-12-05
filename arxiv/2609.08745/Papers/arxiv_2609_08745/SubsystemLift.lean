module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayanava Dasgupta, Naqueeb Ahmad Warsi,
   Premanshu Chatterjee, "Uniqueness, Cramér-Rao Efficiency and Concentration Bounds for Quantum
   U-Statistics", arXiv:2609.08745 (v1), https://arxiv.org/abs/2609.08745. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_08745.Symmetrization

/-!
# Subsystem Kernel Lifts, Support Localization, and Disjoint Product Factorization

This module formalizes subsystem embeddings `liftSubset` for injective maps `e : Fin m ↪ Fin n`
and support predicates `IsSupportedOn S A` for `n`-copy operators:
1. Canonical coordinate splitting `splitSubsetEquiv`, the embedding `liftSubset`, linearity,
   conjugate-transpose, and multiplicativity (`liftSubset_mul`).
2. Permutation equivariance (`liftSubset_comp_perm`, `liftSubset_congr_range`,
   `permMatrix_conj_liftSubset`, `permMatrix_inv_conj_liftSubset`) and partial trace splitting
   (`trace_liftSubset_mul_piKronecker`, `qExpect_liftSubset`).
3. Support localization `IsSupportedOn`, disjoint commutation (`isSupportedOn_commute_of_disjoint`,
   `liftSubset_commute_of_disjoint`), and disjoint product-state trace factorization
   (`trace_mul_kroneckerPower_of_disjoint`).
-/

@[expose] public section

noncomputable section

open scoped ComplexOrder Kronecker Matrix MatrixOrder

namespace Papers.arxiv_2609_08745

section LiftBasic

variable {d : Type*} [DecidableEq d]

/-- Canonical splitting `(Fin n → d) ≃ (Fin m → d) × ({j : Fin n // j ∉ Set.range e} → d)`
associated with an embedding `e : Fin m ↪ Fin n`. -/
def splitSubsetEquiv {m n : ℕ} (e : Fin m ↪ Fin n) :
    (Fin n → d) ≃ (Fin m → d) × ({j : Fin n // j ∉ Set.range e} → d) := by
  classical
  let er : Fin m ≃ Set.range e := Equiv.ofInjective e e.injective
  exact
    { toFun := fun x ↦ (x ∘ e, fun j ↦ x j.1)
      invFun := fun p j ↦
        if hj : j ∈ Set.range e then p.1 (er.symm ⟨j, hj⟩) else p.2 ⟨j, hj⟩
      left_inv := fun x ↦ by
        ext j
        dsimp only
        split_ifs with hj
        · change x (e (er.symm ⟨j, hj⟩)) = x j
          exact congrArg x (congrArg Subtype.val (er.apply_symm_apply ⟨j, hj⟩))
        · rfl
      right_inv := fun p ↦ by
        ext i
        · have hi : e i ∈ Set.range e := ⟨i, rfl⟩
          dsimp only [Function.comp_apply]
          split_ifs
          change p.1 (er.symm (er i)) = p.1 i
          rw [er.symm_apply_apply]
        · dsimp only
          split_ifs with h
          · exact absurd h i.2
          · rfl }

omit [DecidableEq d] in
private lemma splitSubsetEquiv_symm_comp {m n : ℕ} (e : Fin m ↪ Fin n)
    (u : Fin m → d) (v : {j : Fin n // j ∉ Set.range e} → d) :
    (splitSubsetEquiv (d := d) e).symm (u, v) ∘ e = u := by
  have h := (splitSubsetEquiv (d := d) e).apply_symm_apply (u, v)
  simpa [splitSubsetEquiv] using congrArg Prod.fst h

omit [DecidableEq d] in
private lemma splitSubsetEquiv_symm_val {m n : ℕ} (e : Fin m ↪ Fin n)
    (u : Fin m → d) (v : {j : Fin n // j ∉ Set.range e} → d) :
    (fun j : {j : Fin n // j ∉ Set.range e} ↦ (splitSubsetEquiv (d := d) e).symm (u, v) j.1) =
      v := by
  have h := (splitSubsetEquiv (d := d) e).apply_symm_apply (u, v)
  simpa [splitSubsetEquiv] using congrArg Prod.snd h

/-- Embed an `m`-copy matrix `K` onto the `n`-copy coordinates selected by `e : Fin m ↪ Fin n`,
acting as the identity on all coordinates outside `Set.range e`. -/
def liftSubset {m n : ℕ} (e : Fin m ↪ Fin n) (K : Matrix (Fin m → d) (Fin m → d) ℂ) :
    Matrix (Fin n → d) (Fin n → d) ℂ :=
  Matrix.of fun x y ↦
    if ∀ j : Fin n, j ∉ Set.range e → x j = y j then K (x ∘ e) (y ∘ e) else 0

theorem liftSubset_apply {m n : ℕ} (e : Fin m ↪ Fin n)
    (K : Matrix (Fin m → d) (Fin m → d) ℂ) (x y : Fin n → d) :
    liftSubset e K x y =
      if ∀ j : Fin n, j ∉ Set.range e → x j = y j then K (x ∘ e) (y ∘ e) else 0 :=
  rfl

private lemma liftSubset_split {m n : ℕ} (e : Fin m ↪ Fin n)
    (K : Matrix (Fin m → d) (Fin m → d) ℂ) (u₁ u₂ : Fin m → d)
    (v₁ v₂ : {j : Fin n // j ∉ Set.range e} → d) :
    liftSubset e K ((splitSubsetEquiv (d := d) e).symm (u₁, v₁))
        ((splitSubsetEquiv (d := d) e).symm (u₂, v₂)) =
      if v₁ = v₂ then K u₁ u₂ else 0 := by
  let x := (splitSubsetEquiv (d := d) e).symm (u₁, v₁)
  let y := (splitSubsetEquiv (d := d) e).symm (u₂, v₂)
  have h1 : x ∘ e = u₁ := splitSubsetEquiv_symm_comp e u₁ v₁
  have h2 : y ∘ e = u₂ := splitSubsetEquiv_symm_comp e u₂ v₂
  have hv1 : (fun j : {j : Fin n // j ∉ Set.range e} ↦ x j.1) = v₁ :=
    splitSubsetEquiv_symm_val e u₁ v₁
  have hv2 : (fun j : {j : Fin n // j ∉ Set.range e} ↦ y j.1) = v₂ :=
    splitSubsetEquiv_symm_val e u₂ v₂
  have hiff : (∀ j : Fin n, j ∉ Set.range e → x j = y j) ↔ v₁ = v₂ := by
    rw [← hv1, ← hv2, funext_iff]
    exact ⟨fun h j ↦ h j.1 j.2, fun h j hj ↦ h ⟨j, hj⟩⟩
  rw [liftSubset_apply]
  change (if ∀ j : Fin n, j ∉ Set.range e → x j = y j then K (x ∘ e) (y ∘ e) else 0) = _
  rw [h1, h2]
  split_ifs with ha hb hb
  · rfl
  · exact absurd (hiff.mp ha) hb
  · exact absurd (hiff.mpr hb) ha
  · rfl

@[simp]
theorem liftSubset_zero {m n : ℕ} (e : Fin m ↪ Fin n) :
    liftSubset e (0 : Matrix (Fin m → d) (Fin m → d) ℂ) = 0 := by
  ext x y; simp [liftSubset_apply]

@[simp]
theorem liftSubset_one {m n : ℕ} (e : Fin m ↪ Fin n) :
    liftSubset e (1 : Matrix (Fin m → d) (Fin m → d) ℂ) = 1 := by
  ext x y
  by_cases hxy : x = y
  · subst hxy; simp [liftSubset_apply]
  · simp only [liftSubset_apply, Matrix.one_apply, hxy, ↓reduceIte]
    split_ifs with h1 h2
    · exfalso
      apply hxy
      ext j
      by_cases hj : j ∈ Set.range e
      · obtain ⟨i, rfl⟩ := hj; exact congrFun h2 i
      · exact h1 j hj
    · rfl
    · rfl

@[simp]
theorem liftSubset_add {m n : ℕ} (e : Fin m ↪ Fin n)
    (K₁ K₂ : Matrix (Fin m → d) (Fin m → d) ℂ) :
    liftSubset e (K₁ + K₂) = liftSubset e K₁ + liftSubset e K₂ := by
  ext x y; simp only [Matrix.add_apply, liftSubset_apply]; split_ifs <;> simp

@[simp]
theorem liftSubset_sub {m n : ℕ} (e : Fin m ↪ Fin n)
    (K₁ K₂ : Matrix (Fin m → d) (Fin m → d) ℂ) :
    liftSubset e (K₁ - K₂) = liftSubset e K₁ - liftSubset e K₂ := by
  ext x y; simp only [Matrix.sub_apply, liftSubset_apply]; split_ifs <;> simp

@[simp]
theorem liftSubset_smul {m n : ℕ} (e : Fin m ↪ Fin n) (c : ℂ)
    (K : Matrix (Fin m → d) (Fin m → d) ℂ) :
    liftSubset e (c • K) = c • liftSubset e K := by
  ext x y; simp only [Matrix.smul_apply, liftSubset_apply]; split_ifs <;> simp

@[simp]
theorem liftSubset_conjTranspose {m n : ℕ} (e : Fin m ↪ Fin n)
    (K : Matrix (Fin m → d) (Fin m → d) ℂ) :
    (liftSubset e K)ᴴ = liftSubset e Kᴴ := by
  ext x y
  simp only [Matrix.conjTranspose_apply, liftSubset_apply]
  have hiff : (∀ j : Fin n, j ∉ Set.range e → y j = x j) ↔
      (∀ j : Fin n, j ∉ Set.range e → x j = y j) :=
    ⟨fun h j hj ↦ (h j hj).symm, fun h j hj ↦ (h j hj).symm⟩
  split_ifs with ha hb hb
  · rfl
  · exact absurd (hiff.mp ha) hb
  · exact absurd (hiff.mpr hb) ha
  · exact star_zero ℂ

theorem IsHermitian.liftSubset {m n : ℕ} (e : Fin m ↪ Fin n)
    {K : Matrix (Fin m → d) (Fin m → d) ℂ} (hK : K.IsHermitian) :
    (liftSubset e K).IsHermitian := by
  rw [Matrix.IsHermitian, liftSubset_conjTranspose, hK.eq]

end LiftBasic

section LiftOps

variable {d : Type*} [Fintype d] [DecidableEq d]

@[simp]
theorem liftSubset_mul {m n : ℕ} (e : Fin m ↪ Fin n)
    (K₁ K₂ : Matrix (Fin m → d) (Fin m → d) ℂ) :
    liftSubset e K₁ * liftSubset e K₂ = liftSubset e (K₁ * K₂) := by
  ext x y
  rcases (splitSubsetEquiv (d := d) e).symm.surjective x with ⟨⟨u₁, v₁⟩, rfl⟩
  rcases (splitSubsetEquiv (d := d) e).symm.surjective y with ⟨⟨u₂, v₂⟩, rfl⟩
  simp only [Matrix.mul_apply]
  rw [← (splitSubsetEquiv (d := d) e).symm.sum_comp, Fintype.sum_prod_type]
  simp_rw [liftSubset_split]
  by_cases hv : v₁ = v₂
  · subst hv
    simp only [↓reduceIte]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_eq_single v₁]
    · simp
    · intro w _ hw; simp [Ne.symm hw]
    · simp
  · simp only [hv, ↓reduceIte]
    refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun w _ ↦ ?_
    by_cases hv1 : v₁ = w
    · subst hv1; simp [hv]
    · simp [hv1]

/-- Composing an embedding `e` on the right by a permutation `σ` conjugates `K`:
`liftSubset (σ.toEmbedding.trans e) K = liftSubset e (P_σ * K * P_σᴴ)`. -/
theorem liftSubset_comp_perm {m n : ℕ} (e : Fin m ↪ Fin n) (σ : Equiv.Perm (Fin m))
    (K : Matrix (Fin m → d) (Fin m → d) ℂ) :
    liftSubset (σ.toEmbedding.trans e) K =
      liftSubset e (permMatrix (d := d) σ * K * (permMatrix (d := d) σ)ᴴ) := by
  have hrange : Set.range (σ.toEmbedding.trans e) = Set.range e := by
    ext j
    simp only [Set.mem_range, Function.Embedding.coe_trans, Function.comp_apply,
      Equiv.coe_toEmbedding]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨σ i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨σ⁻¹ i, by simpa using hi⟩⟩
  ext x y
  simp only [liftSubset_apply, hrange]
  split_ifs with h
  · simp only [Matrix.mul_apply, permMatrix_apply, permMatrix_conjTranspose, Equiv.Perm.inv_def]
    rw [Finset.sum_eq_single ((y ∘ e) ∘ ⇑σ)]
    · have hy : ((y ∘ e) ∘ ⇑σ) ∘ ⇑σ.symm = y ∘ e := by ext i; simp
      simp only [hy, ↓reduceIte, mul_one]
      rw [Finset.sum_eq_single ((x ∘ e) ∘ ⇑σ)]
      · simp only [↓reduceIte, one_mul]; rfl
      · intro w _ hw; simp [Ne.symm hw]
      · simp
    · intro w _ hw
      have hne : w ∘ ⇑σ.symm ≠ y ∘ e := fun heq ↦ hw (by
        ext i
        simpa using congrFun heq (σ i))
      simp only [hne, ↓reduceIte, mul_zero]
    · simp
  · rfl

/-- If `K` is permutation-invariant, `liftSubset e K` depends only on `Set.range e`. -/
theorem liftSubset_congr_range {m n : ℕ} {e₁ e₂ : Fin m ↪ Fin n}
    (hrange : Set.range e₁ = Set.range e₂) {K : Matrix (Fin m → d) (Fin m → d) ℂ}
    (hK : IsPermInvariant K) :
    liftSubset e₁ K = liftSubset e₂ K := by
  have hmem (i : Fin m) : e₂ i ∈ Set.range e₁ := hrange ▸ ⟨i, rfl⟩
  let f : Fin m → Fin m := fun i ↦ Classical.choose (hmem i)
  have hf (i : Fin m) : e₁ (f i) = e₂ i := Classical.choose_spec (hmem i)
  have hinj : Function.Injective f := fun i₁ i₂ h ↦ e₂.injective (by rw [← hf, ← hf, h])
  let σ : Equiv.Perm (Fin m) :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, rfl⟩)
  have he2 : e₂ = σ.toEmbedding.trans e₁ :=
    DFunLike.ext e₂ (σ.toEmbedding.trans e₁) fun i ↦ (hf i).symm
  rw [he2, liftSubset_comp_perm, (isPermInvariant_iff_commute K).mp hK σ, Matrix.mul_assoc,
    permMatrix_mul_conjTranspose_self, Matrix.mul_one]

/-- Conjugating `liftSubset e K` by `P_π` shifts `e` by `π⁻¹`. -/
theorem permMatrix_inv_conj_liftSubset {m n : ℕ} (π : Equiv.Perm (Fin n))
    (e : Fin m ↪ Fin n) (K : Matrix (Fin m → d) (Fin m → d) ℂ) :
    (permMatrix (d := d) π)ᴴ * liftSubset e K * permMatrix (d := d) π =
      liftSubset (e.trans π⁻¹.toEmbedding) K := by
  ext x y
  simp only [Matrix.mul_apply, permMatrix_apply, permMatrix_conjTranspose, liftSubset_apply,
    Equiv.Perm.inv_def]
  rw [Finset.sum_eq_single (y ∘ ⇑π.symm)]
  · have hy : (y ∘ ⇑π.symm) ∘ ⇑π = y := by ext i; simp
    simp only [hy, ↓reduceIte, mul_one]
    rw [Finset.sum_eq_single (x ∘ ⇑π.symm)]
    · simp only [↓reduceIte, one_mul]
      have h1 : (∀ j : Fin n, j ∉ Set.range e → (x ∘ ⇑π.symm) j = (y ∘ ⇑π.symm) j) ↔
          (∀ k : Fin n, k ∉ Set.range (e.trans π.symm.toEmbedding) → x k = y k) := by
        constructor <;> intro h a ha
        · have hmem : π a ∉ Set.range e := fun ⟨i, hi⟩ ↦ ha ⟨i, by simp [hi]⟩
          simpa using h (π a) hmem
        · have hmem : π.symm a ∉ Set.range (e.trans π.symm.toEmbedding) := by
            rintro ⟨i, hi⟩
            exact ha ⟨i, by simpa using congrArg π hi⟩
          exact h (π.symm a) hmem
      split_ifs with ha hb hc
      · rfl
      · exact absurd (h1.mp ha) hb
      · exact absurd (h1.mpr hc) ha
      · rfl
    · intro w _ hw
      simp [Ne.symm hw]
    · simp
  · intro w _ hw
    have hne : w ∘ ⇑π ≠ y := fun heq ↦ hw (by
      ext i
      simpa using congrFun heq (π.symm i))
    simp only [hne, ↓reduceIte, mul_zero]
  · simp

/-- Conjugation by `permMatrix π` shifts `e` by `π`. -/
theorem permMatrix_conj_liftSubset {m n : ℕ} (π : Equiv.Perm (Fin n))
    (e : Fin m ↪ Fin n) (K : Matrix (Fin m → d) (Fin m → d) ℂ) :
    permMatrix (d := d) π * liftSubset e K * (permMatrix (d := d) π)ᴴ =
      liftSubset (e.trans π.toEmbedding) K := by
  simpa [permMatrix_conjTranspose, inv_inv] using
    permMatrix_inv_conj_liftSubset (d := d) π⁻¹ e K

/-- Trace of `liftSubset e K * Matrix.piKronecker M` splits along `Set.range e`. -/
theorem trace_liftSubset_mul_piKronecker {m n : ℕ} (e : Fin m ↪ Fin n)
    (K : Matrix (Fin m → d) (Fin m → d) ℂ) (M : Fin n → Matrix d d ℂ) :
    (liftSubset e K * Matrix.piKronecker M).trace =
      (K * Matrix.piKronecker (M ∘ e)).trace *
        ∏ j : {j : Fin n // j ∉ Set.range e}, (M j.1).trace := by
  let sp := splitSubsetEquiv (d := d) e
  have htr : (liftSubset e K * Matrix.piKronecker M).trace =
      ((liftSubset e K).submatrix sp.symm sp.symm *
        (Matrix.piKronecker M).submatrix sp.symm sp.symm).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.submatrix_apply]
    refine (Equiv.sum_comp sp.symm _).symm.trans ?_
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    exact (Equiv.sum_comp sp.symm _).symm
  have hpi (u₁ u₂ : Fin m → d) (v₁ v₂ : {j : Fin n // j ∉ Set.range e} → d) :
      Matrix.piKronecker M (sp.symm (u₁, v₁)) (sp.symm (u₂, v₂)) =
        Matrix.piKronecker (M ∘ e) u₁ u₂ *
          Matrix.piKronecker (fun j : {j : Fin n // j ∉ Set.range e} ↦ M j.1) v₁ v₂ := by
    have hx1 : sp.symm (u₁, v₁) ∘ e = u₁ := splitSubsetEquiv_symm_comp e u₁ v₁
    have hy1 : sp.symm (u₂, v₂) ∘ e = u₂ := splitSubsetEquiv_symm_comp e u₂ v₂
    have hx2 : (fun j : {j : Fin n // j ∉ Set.range e} ↦ sp.symm (u₁, v₁) j.1) = v₁ :=
      splitSubsetEquiv_symm_val e u₁ v₁
    have hy2 : (fun j : {j : Fin n // j ∉ Set.range e} ↦ sp.symm (u₂, v₂) j.1) = v₂ :=
      splitSubsetEquiv_symm_val e u₂ v₂
    simp only [Matrix.piKronecker_apply, Function.comp_apply]
    let sumEquiv : (Fin m ⊕ {j : Fin n // j ∉ Set.range e}) ≃ Fin n := by
      classical
      exact
        { toFun := Sum.elim e Subtype.val
          invFun := fun j ↦
            if hj : j ∈ Set.range e then
              Sum.inl ((Equiv.ofInjective e e.injective).symm ⟨j, hj⟩)
            else Sum.inr ⟨j, hj⟩
          left_inv := fun s ↦ by
            dsimp only
            cases s with
            | inl i =>
              have hi : e i ∈ Set.range e := ⟨i, rfl⟩
              split_ifs with h
              · exact congrArg Sum.inl ((Equiv.ofInjective e e.injective).symm_apply_apply i)
              · exact absurd hi h
            | inr j =>
              split_ifs with h
              · exact absurd h j.2
              · rfl
          right_inv := fun j ↦ by
            dsimp only
            split_ifs with hj
            · exact congrArg Subtype.val
                ((Equiv.ofInjective e e.injective).apply_symm_apply ⟨j, hj⟩)
            · rfl }
    rw [← Equiv.prod_comp sumEquiv, Fintype.prod_sum_type]
    congr 1
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      change M (e i) (sp.symm (u₁, v₁) (e i)) (sp.symm (u₂, v₂) (e i)) =
        M (e i) (u₁ i) (u₂ i)
      rw [← congrFun hx1 i, ← congrFun hy1 i]
      rfl
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      change M j.1 (sp.symm (u₁, v₁) j.1) (sp.symm (u₂, v₂) j.1) = M j.1 (v₁ j) (v₂ j)
      rw [← congrFun hx2 j, ← congrFun hy2 j]
  rw [htr]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.submatrix_apply,
    Fintype.sum_prod_type]
  have hinner (u₁ : Fin m → d) (v₁ : {j : Fin n // j ∉ Set.range e} → d) :
      (∑ u₂ : Fin m → d, ∑ v₂ : {j : Fin n // j ∉ Set.range e} → d,
        liftSubset e K (sp.symm (u₁, v₁)) (sp.symm (u₂, v₂)) *
          Matrix.piKronecker M (sp.symm (u₂, v₂)) (sp.symm (u₁, v₁))) =
        (∑ u₂ : Fin m → d, K u₁ u₂ * Matrix.piKronecker (M ∘ e) u₂ u₁) *
          Matrix.piKronecker (fun j : {j : Fin n // j ∉ Set.range e} ↦ M j.1) v₁ v₁ := by
    have hterm (u₂ : Fin m → d) (v₂ : {j : Fin n // j ∉ Set.range e} → d) :
        liftSubset e K (sp.symm (u₁, v₁)) (sp.symm (u₂, v₂)) *
            Matrix.piKronecker M (sp.symm (u₂, v₂)) (sp.symm (u₁, v₁)) =
          if v₁ = v₂ then
            K u₁ u₂ * Matrix.piKronecker (M ∘ e) u₂ u₁ *
              Matrix.piKronecker (fun j : {j : Fin n // j ∉ Set.range e} ↦ M j.1) v₁ v₁
          else 0 := by
      rw [liftSubset_split, hpi]
      split_ifs with hv
      · subst hv; ring
      · simp
    simp_rw [hterm]
    have hsum_v (u₂ : Fin m → d) :
        (∑ v₂ : {j : Fin n // j ∉ Set.range e} → d,
          if v₁ = v₂ then
            K u₁ u₂ * Matrix.piKronecker (M ∘ e) u₂ u₁ *
              Matrix.piKronecker (fun j : {j : Fin n // j ∉ Set.range e} ↦ M j.1) v₁ v₁
          else 0) =
          K u₁ u₂ * Matrix.piKronecker (M ∘ e) u₂ u₁ *
            Matrix.piKronecker (fun j : {j : Fin n // j ∉ Set.range e} ↦ M j.1) v₁ v₁ := by
      rw [Finset.sum_eq_single v₁]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · simp
    simp_rw [hsum_v, ← Finset.sum_mul]
  simp_rw [hinner, ← Finset.mul_sum]
  rw [← Finset.sum_mul]
  have hfac1 :
      (∑ u₁ : Fin m → d, ∑ u₂ : Fin m → d, K u₁ u₂ * Matrix.piKronecker (M ∘ e) u₂ u₁) =
        (K * Matrix.piKronecker (M ∘ e)).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  have hfac2 :
      (∑ v₁ : {j : Fin n // j ∉ Set.range e} → d,
        Matrix.piKronecker (fun j : {j : Fin n // j ∉ Set.range e} ↦ M j.1) v₁ v₁) =
        ∏ j : {j : Fin n // j ∉ Set.range e}, (M j.1).trace := by
    rw [← Matrix.trace_piKronecker]
    rfl
  rw [hfac1, hfac2]
  rfl

/-- Embedding an `m`-copy kernel into `n` copies preserves expectation on `ρ^{⊗ n}` whenever
`Tr[ρ] = 1`. -/
theorem qExpect_liftSubset {m n : ℕ} (e : Fin m ↪ Fin n) {ρ : Matrix d d ℂ}
    (hρ : ρ.trace = 1) (K : Matrix (Fin m → d) (Fin m → d) ℂ) :
    qExpect (ρ.kroneckerPower (Fin n)) (liftSubset e K) =
      qExpect (ρ.kroneckerPower (Fin m)) K := by
  rw [qExpect_def, qExpect_def, kroneckerPower_eq_piKronecker, kroneckerPower_eq_piKronecker,
    trace_liftSubset_mul_piKronecker]
  have hprod : (∏ j : {j : Fin n // j ∉ Set.range e}, ρ.trace) = 1 :=
    Finset.prod_eq_one fun _ _ ↦ hρ
  rw [hprod, mul_one]
  rfl

end LiftOps

section SupportLocalization

variable {d : Type*} [DecidableEq d]

/-- Predicate asserting that an `n`-copy operator acts non-trivially only on coordinates in
`S : Finset (Fin n)` and as the identity elsewhere. -/
def IsSupportedOn {n : ℕ} (S : Finset (Fin n))
    (A : Matrix (Fin n → d) (Fin n → d) ℂ) : Prop :=
  ∃ B : Matrix (S → d) (S → d) ℂ, ∀ x y : Fin n → d,
    A x y = if ∀ j : Fin n, j ∉ S → x j = y j then B (x ∘ Subtype.val) (y ∘ Subtype.val) else 0

theorem isSupportedOn_liftSubset {m n : ℕ} (e : Fin m ↪ Fin n)
    (K : Matrix (Fin m → d) (Fin m → d) ℂ) :
    IsSupportedOn (Finset.univ.image e) (liftSubset e K) := by
  classical
  refine ⟨Matrix.of fun u v ↦
      K (fun i ↦ u ⟨e i, Finset.mem_image_of_mem e (Finset.mem_univ i)⟩)
        (fun i ↦ v ⟨e i, Finset.mem_image_of_mem e (Finset.mem_univ i)⟩),
    fun x y ↦ ?_⟩
  simp only [liftSubset_apply, Finset.mem_image, Finset.mem_univ, true_and, Set.mem_range]
  split_ifs <;> rfl

theorem isSupportedOn_one {n : ℕ} (S : Finset (Fin n)) :
    IsSupportedOn (d := d) S 1 := by
  refine ⟨1, fun x y ↦ ?_⟩
  by_cases hxy : x = y
  · subst hxy; simp
  · simp only [Matrix.one_apply, hxy, ↓reduceIte]
    split_ifs with h1 h2
    · exfalso
      apply hxy
      ext j
      by_cases hj : j ∈ S
      · exact congrFun h2 ⟨j, hj⟩
      · exact h1 j hj
    · rfl
    · rfl

theorem isSupportedOn_mono {n : ℕ} {S₁ S₂ : Finset (Fin n)} (hS : S₁ ⊆ S₂)
    {A : Matrix (Fin n → d) (Fin n → d) ℂ} (hA : IsSupportedOn S₁ A) :
    IsSupportedOn S₂ A := by
  obtain ⟨B, hB⟩ := hA
  refine ⟨Matrix.of fun u v ↦
    if ∀ j : S₂, j.1 ∉ S₁ → u j = v j then
      B (fun i ↦ u ⟨i.1, hS i.2⟩) (fun i ↦ v ⟨i.1, hS i.2⟩)
    else 0, fun x y ↦ ?_⟩
  rw [hB x y]
  dsimp only [Matrix.of_apply, Function.comp_apply]
  by_cases h2 : ∀ j : Fin n, j ∉ S₂ → x j = y j
  · by_cases h1 : ∀ j : Fin n, j ∉ S₁ → x j = y j
    · have h1' : ∀ j : S₂, j.1 ∉ S₁ → x j.1 = y j.1 := fun j hj ↦ h1 j.1 hj
      split_ifs; rfl
    · have hn : ¬∀ j : S₂, j.1 ∉ S₁ → x j.1 = y j.1 := by
        intro hw
        apply h1
        intro j hj1
        by_cases hj2 : j ∈ S₂
        · exact hw ⟨j, hj2⟩ hj1
        · exact h2 j hj2
      split_ifs; rfl
  · have hn1 : ¬∀ j : Fin n, j ∉ S₁ → x j = y j :=
      fun h1 ↦ h2 fun j hj2 ↦ h1 j (fun hj1 ↦ hj2 (hS hj1))
    split_ifs; rfl

private def splitDisjointEquiv {n : ℕ} (S₁ S₂ : Finset (Fin n)) (hdisj : Disjoint S₁ S₂) :
    (Fin n → d) ≃ (S₁ → d) × (S₂ → d) × ({j : Fin n // j ∉ S₁ ∪ S₂} → d) where
  toFun w := (w ∘ Subtype.val, w ∘ Subtype.val, fun j ↦ w j.1)
  invFun p j :=
    if hj1 : j ∈ S₁ then p.1 ⟨j, hj1⟩
    else if hj2 : j ∈ S₂ then p.2.1 ⟨j, hj2⟩
    else p.2.2 ⟨j, by simp [hj1, hj2]⟩
  left_inv w := by dsimp only; ext j; split_ifs <;> rfl
  right_inv p := by
    ext j
    · simp [j.2]
    · simp [Finset.disjoint_right.mp hdisj j.2, j.2]
    · have hj := Finset.notMem_union.mp j.2
      simp [hj.1, hj.2]

omit [DecidableEq d] in
private lemma splitDisjointEquiv_symm_left {n : ℕ} (S₁ S₂ : Finset (Fin n))
    (hdisj : Disjoint S₁ S₂) (u₁ : S₁ → d) (u₂ : S₂ → d)
    (u₃ : {j : Fin n // j ∉ S₁ ∪ S₂} → d) :
    (splitDisjointEquiv (d := d) S₁ S₂ hdisj).symm (u₁, u₂, u₃) ∘ Subtype.val = u₁ := by
  have h := (splitDisjointEquiv (d := d) S₁ S₂ hdisj).apply_symm_apply (u₁, u₂, u₃)
  simpa [splitDisjointEquiv] using congrArg Prod.fst h

omit [DecidableEq d] in
private lemma splitDisjointEquiv_symm_mid {n : ℕ} (S₁ S₂ : Finset (Fin n))
    (hdisj : Disjoint S₁ S₂) (u₁ : S₁ → d) (u₂ : S₂ → d)
    (u₃ : {j : Fin n // j ∉ S₁ ∪ S₂} → d) :
    (splitDisjointEquiv (d := d) S₁ S₂ hdisj).symm (u₁, u₂, u₃) ∘ Subtype.val = u₂ := by
  have h := (splitDisjointEquiv (d := d) S₁ S₂ hdisj).apply_symm_apply (u₁, u₂, u₃)
  simpa [splitDisjointEquiv] using congrArg (fun p ↦ p.2.1) h

omit [DecidableEq d] in
private lemma splitDisjointEquiv_symm_right {n : ℕ} (S₁ S₂ : Finset (Fin n))
    (hdisj : Disjoint S₁ S₂) (u₁ : S₁ → d) (u₂ : S₂ → d)
    (u₃ : {j : Fin n // j ∉ S₁ ∪ S₂} → d) :
    (fun j : {j : Fin n // j ∉ S₁ ∪ S₂} ↦
      (splitDisjointEquiv (d := d) S₁ S₂ hdisj).symm (u₁, u₂, u₃) j.1) = u₃ := by
  have h := (splitDisjointEquiv (d := d) S₁ S₂ hdisj).apply_symm_apply (u₁, u₂, u₃)
  simpa [splitDisjointEquiv] using congrArg (fun p ↦ p.2.2) h

private lemma supportedOn_split_left {n : ℕ} {S₁ S₂ : Finset (Fin n)}
    (hdisj : Disjoint S₁ S₂) {A : Matrix (Fin n → d) (Fin n → d) ℂ}
    {MA : Matrix (S₁ → d) (S₁ → d) ℂ}
    (hMA : ∀ x y : Fin n → d,
      A x y = if ∀ j : Fin n, j ∉ S₁ → x j = y j then MA (x ∘ Subtype.val) (y ∘ Subtype.val)
        else 0)
    (u₁ v₁ : S₁ → d) (u₂ v₂ : S₂ → d) (u₃ v₃ : {j : Fin n // j ∉ S₁ ∪ S₂} → d) :
    A ((splitDisjointEquiv S₁ S₂ hdisj).symm (u₁, u₂, u₃))
        ((splitDisjointEquiv S₁ S₂ hdisj).symm (v₁, v₂, v₃)) =
      if u₂ = v₂ ∧ u₃ = v₃ then MA u₁ v₁ else 0 := by
  let sp := splitDisjointEquiv (d := d) S₁ S₂ hdisj
  let x := sp.symm (u₁, u₂, u₃)
  let y := sp.symm (v₁, v₂, v₃)
  have hx1 : x ∘ Subtype.val = u₁ := splitDisjointEquiv_symm_left S₁ S₂ hdisj u₁ u₂ u₃
  have hy1 : y ∘ Subtype.val = v₁ := splitDisjointEquiv_symm_left S₁ S₂ hdisj v₁ v₂ v₃
  have hx2 : x ∘ Subtype.val = u₂ := splitDisjointEquiv_symm_mid S₁ S₂ hdisj u₁ u₂ u₃
  have hy2 : y ∘ Subtype.val = v₂ := splitDisjointEquiv_symm_mid S₁ S₂ hdisj v₁ v₂ v₃
  have hx3 : (fun j : {j : Fin n // j ∉ S₁ ∪ S₂} ↦ x j.1) = u₃ :=
    splitDisjointEquiv_symm_right S₁ S₂ hdisj u₁ u₂ u₃
  have hy3 : (fun j : {j : Fin n // j ∉ S₁ ∪ S₂} ↦ y j.1) = v₃ :=
    splitDisjointEquiv_symm_right S₁ S₂ hdisj v₁ v₂ v₃
  have hiff : (∀ j : Fin n, j ∉ S₁ → x j = y j) ↔ u₂ = v₂ ∧ u₃ = v₃ := by
    constructor
    · intro h
      refine ⟨funext fun j ↦ ?_, funext fun j ↦ ?_⟩
      · rw [← hx2, ← hy2]; exact h j.1 (Finset.disjoint_right.mp hdisj j.2)
      · rw [← hx3, ← hy3]; exact h j.1 (Finset.notMem_union.mp j.2).1
    · rintro ⟨h2, h3⟩ j hj1
      by_cases hj2 : j ∈ S₂
      · exact congrFun (hx2.trans h2 |>.trans hy2.symm) ⟨j, hj2⟩
      · exact congrFun (hx3.trans h3 |>.trans hy3.symm) ⟨j, Finset.notMem_union.mpr ⟨hj1, hj2⟩⟩
  rw [hMA x y]
  change (if ∀ j : Fin n, j ∉ S₁ → x j = y j then MA (x ∘ Subtype.val) (y ∘ Subtype.val)
    else 0) = _
  rw [hx1, hy1]
  split_ifs with ha hb hb
  · rfl
  · exact absurd (hiff.mp ha) hb
  · exact absurd (hiff.mpr hb) ha
  · rfl

private lemma supportedOn_split_right {n : ℕ} {S₁ S₂ : Finset (Fin n)}
    (hdisj : Disjoint S₁ S₂) {B : Matrix (Fin n → d) (Fin n → d) ℂ}
    {MB : Matrix (S₂ → d) (S₂ → d) ℂ}
    (hMB : ∀ x y : Fin n → d,
      B x y = if ∀ j : Fin n, j ∉ S₂ → x j = y j then MB (x ∘ Subtype.val) (y ∘ Subtype.val)
        else 0)
    (u₁ v₁ : S₁ → d) (u₂ v₂ : S₂ → d) (u₃ v₃ : {j : Fin n // j ∉ S₁ ∪ S₂} → d) :
    B ((splitDisjointEquiv S₁ S₂ hdisj).symm (u₁, u₂, u₃))
        ((splitDisjointEquiv S₁ S₂ hdisj).symm (v₁, v₂, v₃)) =
      if u₁ = v₁ ∧ u₃ = v₃ then MB u₂ v₂ else 0 := by
  let sp := splitDisjointEquiv (d := d) S₁ S₂ hdisj
  let x := sp.symm (u₁, u₂, u₃)
  let y := sp.symm (v₁, v₂, v₃)
  have hx1 : x ∘ Subtype.val = u₁ := splitDisjointEquiv_symm_left S₁ S₂ hdisj u₁ u₂ u₃
  have hy1 : y ∘ Subtype.val = v₁ := splitDisjointEquiv_symm_left S₁ S₂ hdisj v₁ v₂ v₃
  have hx2 : x ∘ Subtype.val = u₂ := splitDisjointEquiv_symm_mid S₁ S₂ hdisj u₁ u₂ u₃
  have hy2 : y ∘ Subtype.val = v₂ := splitDisjointEquiv_symm_mid S₁ S₂ hdisj v₁ v₂ v₃
  have hx3 : (fun j : {j : Fin n // j ∉ S₁ ∪ S₂} ↦ x j.1) = u₃ :=
    splitDisjointEquiv_symm_right S₁ S₂ hdisj u₁ u₂ u₃
  have hy3 : (fun j : {j : Fin n // j ∉ S₁ ∪ S₂} ↦ y j.1) = v₃ :=
    splitDisjointEquiv_symm_right S₁ S₂ hdisj v₁ v₂ v₃
  have hiff : (∀ j : Fin n, j ∉ S₂ → x j = y j) ↔ u₁ = v₁ ∧ u₃ = v₃ := by
    constructor
    · intro h
      refine ⟨funext fun j ↦ ?_, funext fun j ↦ ?_⟩
      · rw [← hx1, ← hy1]; exact h j.1 (Finset.disjoint_left.mp hdisj j.2)
      · rw [← hx3, ← hy3]; exact h j.1 (Finset.notMem_union.mp j.2).2
    · rintro ⟨h1, h3⟩ j hj2
      by_cases hj1 : j ∈ S₁
      · exact congrFun (hx1.trans h1 |>.trans hy1.symm) ⟨j, hj1⟩
      · exact congrFun (hx3.trans h3 |>.trans hy3.symm) ⟨j, Finset.notMem_union.mpr ⟨hj1, hj2⟩⟩
  rw [hMB x y]
  change (if ∀ j : Fin n, j ∉ S₂ → x j = y j then MB (x ∘ Subtype.val) (y ∘ Subtype.val)
    else 0) = _
  rw [hx2, hy2]
  split_ifs with ha hb hb
  · rfl
  · exact absurd (hiff.mp ha) hb
  · exact absurd (hiff.mpr hb) ha
  · rfl

end SupportLocalization

section SupportOps

variable {d : Type*} [Fintype d] [DecidableEq d]

theorem isSupportedOn_mul {n : ℕ} {S₁ S₂ : Finset (Fin n)}
    {A B : Matrix (Fin n → d) (Fin n → d) ℂ}
    (hA : IsSupportedOn S₁ A) (hB : IsSupportedOn S₂ B) :
    IsSupportedOn (S₁ ∪ S₂) (A * B) := by
  classical
  have hA' := isSupportedOn_mono (Finset.subset_union_left (s₂ := S₂)) hA
  have hB' := isSupportedOn_mono (Finset.subset_union_right (s₁ := S₁)) hB
  obtain ⟨MA, hMA⟩ := hA'
  obtain ⟨MB, hMB⟩ := hB'
  refine ⟨MA * MB, fun x z ↦ ?_⟩
  simp only [Matrix.mul_apply, hMA, hMB]
  let sp : (Fin n → d) ≃ (↥(S₁ ∪ S₂) → d) × ({j : Fin n // j ∉ S₁ ∪ S₂} → d) :=
    { toFun := fun w ↦ (w ∘ Subtype.val, fun j ↦ w j.1)
      invFun := fun p j ↦ if hj : j ∈ S₁ ∪ S₂ then p.1 ⟨j, hj⟩ else p.2 ⟨j, hj⟩
      left_inv := fun w ↦ by dsimp only; ext j; split_ifs <;> rfl
      right_inv := fun p ↦ by
        dsimp only; ext j <;> simp only [Function.comp_apply, j.2, ↓reduceDIte] }
  by_cases hXZ : ∀ j : Fin n, j ∉ S₁ ∪ S₂ → x j = z j
  · split_ifs
    rw [← sp.symm.sum_comp, Fintype.sum_prod_type]
    have hconst (u : ↥(S₁ ∪ S₂) → d) :
        (∑ v : {j : Fin n // j ∉ S₁ ∪ S₂} → d,
          (if ∀ j : Fin n, j ∉ S₁ ∪ S₂ → x j = sp.symm (u, v) j then
              MA (x ∘ Subtype.val) (sp.symm (u, v) ∘ Subtype.val) else 0) *
            (if ∀ j : Fin n, j ∉ S₁ ∪ S₂ → sp.symm (u, v) j = z j then
              MB (sp.symm (u, v) ∘ Subtype.val) (z ∘ Subtype.val) else 0)) =
          MA (x ∘ Subtype.val) u * MB u (z ∘ Subtype.val) := by
      let v₀ : {j : Fin n // j ∉ S₁ ∪ S₂} → d := fun j ↦ x j.1
      rw [Finset.sum_eq_single v₀]
      · have hleft : ∀ j : Fin n, j ∉ S₁ ∪ S₂ → x j = sp.symm (u, v₀) j := fun j hj ↦ by
          change x j = if hj' : j ∈ S₁ ∪ S₂ then u ⟨j, hj'⟩ else x j
          simp only [hj, ↓reduceDIte]
        have hright : ∀ j : Fin n, j ∉ S₁ ∪ S₂ → sp.symm (u, v₀) j = z j := fun j hj ↦ by
          change (if hj' : j ∈ S₁ ∪ S₂ then u ⟨j, hj'⟩ else x j) = z j
          simp only [hj, ↓reduceDIte, hXZ j hj]
        have hcomp : sp.symm (u, v₀) ∘ Subtype.val = u := by
          simpa [sp] using congrArg Prod.fst (sp.apply_symm_apply (u, v₀))
        split_ifs
        rw [hcomp]
      · intro v _ hv
        have hl : ¬∀ j : Fin n, j ∉ S₁ ∪ S₂ → x j = sp.symm (u, v) j := fun h ↦
          hv (funext fun j ↦ by
            have hj : x j.1 = if hj : j.1 ∈ S₁ ∪ S₂ then u ⟨j.1, hj⟩ else v j := h j.1 j.2
            simp only [j.2, ↓reduceDIte] at hj
            exact hj.symm)
        split_ifs <;> exact zero_mul _
      · simp
    simp_rw [hconst]
  · split_ifs
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    by_cases hl : ∀ j : Fin n, j ∉ S₁ ∪ S₂ → x j = y j
    · have hr' : ¬∀ j : Fin n, j ∉ S₁ ∪ S₂ → y j = z j :=
        fun h ↦ hXZ fun j hj ↦ (hl j hj).trans (h j hj)
      split_ifs
      exact mul_zero _
    · split_ifs <;> exact zero_mul _

private lemma supportedOn_split_mul {n : ℕ} {S₁ S₂ : Finset (Fin n)}
    (hdisj : Disjoint S₁ S₂) {A B : Matrix (Fin n → d) (Fin n → d) ℂ}
    {MA : Matrix (S₁ → d) (S₁ → d) ℂ} {MB : Matrix (S₂ → d) (S₂ → d) ℂ}
    (hMA : ∀ x y : Fin n → d,
      A x y = if ∀ j : Fin n, j ∉ S₁ → x j = y j then MA (x ∘ Subtype.val) (y ∘ Subtype.val)
        else 0)
    (hMB : ∀ x y : Fin n → d,
      B x y = if ∀ j : Fin n, j ∉ S₂ → x j = y j then MB (x ∘ Subtype.val) (y ∘ Subtype.val)
        else 0)
    (u₁ v₁ : S₁ → d) (u₂ v₂ : S₂ → d) (u₃ v₃ : {j : Fin n // j ∉ S₁ ∪ S₂} → d) :
    (A * B) ((splitDisjointEquiv S₁ S₂ hdisj).symm (u₁, u₂, u₃))
        ((splitDisjointEquiv S₁ S₂ hdisj).symm (v₁, v₂, v₃)) =
      if u₃ = v₃ then MA u₁ v₁ * MB u₂ v₂ else 0 := by
  let sp := splitDisjointEquiv (d := d) S₁ S₂ hdisj
  rw [Matrix.mul_apply, ← sp.symm.sum_comp]
  simp_rw [Fintype.sum_prod_type]
  dsimp only [sp]
  simp_rw [supportedOn_split_left hdisj hMA, supportedOn_split_right hdisj hMB]
  have hw1 :
      (∑ w₁ : S₁ → d, ∑ w₂ : S₂ → d, ∑ w₃ : {j : Fin n // j ∉ S₁ ∪ S₂} → d,
        (if u₂ = w₂ ∧ u₃ = w₃ then MA u₁ w₁ else 0) *
          (if w₁ = v₁ ∧ w₃ = v₃ then MB w₂ v₂ else 0)) =
        (∑ w₁ : S₁ → d, if w₁ = v₁ then
          (if u₃ = v₃ then MA u₁ v₁ * MB u₂ v₂ else 0) else 0) := by
    refine Finset.sum_congr rfl fun w₁ _ ↦ ?_
    by_cases hw1 : w₁ = v₁
    · subst hw1
      simp only [↓reduceIte, true_and]
      have hw2 :
          (∑ w₂ : S₂ → d, ∑ w₃ : {j : Fin n // j ∉ S₁ ∪ S₂} → d,
            (if u₂ = w₂ ∧ u₃ = w₃ then MA u₁ w₁ else 0) *
              (if w₃ = v₃ then MB w₂ v₂ else 0)) =
            ∑ w₂ : S₂ → d, if u₂ = w₂ then
              (if u₃ = v₃ then MA u₁ w₁ * MB u₂ v₂ else 0) else 0 := by
        refine Finset.sum_congr rfl fun w₂ _ ↦ ?_
        by_cases hw2 : u₂ = w₂
        · subst hw2
          simp only [↓reduceIte, true_and]
          by_cases huv3 : u₃ = v₃
          · subst huv3
            simp only [↓reduceIte]
            rw [Finset.sum_eq_single u₃]
            · simp
            · intro w₃ _ hw3; simp [Ne.symm hw3]
            · simp
          · simp only [huv3, ↓reduceIte]
            refine Finset.sum_eq_zero fun w₃ _ ↦ ?_
            by_cases h1 : u₃ = w₃
            · subst h1; simp [huv3]
            · simp [h1]
        · simp only [hw2, ↓reduceIte, false_and, zero_mul, Finset.sum_const_zero]
      rw [hw2, Finset.sum_eq_single u₂]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · simp
    · simp [hw1]
  rw [hw1, Finset.sum_eq_single v₁]
  · simp
  · intro b _ hb; simp [hb]
  · simp

/-- Operators supported on disjoint coordinate finsets commute. -/
theorem isSupportedOn_commute_of_disjoint {n : ℕ} {S₁ S₂ : Finset (Fin n)}
    (hdisj : Disjoint S₁ S₂) {A B : Matrix (Fin n → d) (Fin n → d) ℂ}
    (hA : IsSupportedOn S₁ A) (hB : IsSupportedOn S₂ B) :
    Commute A B := by
  obtain ⟨MA, hMA⟩ := hA
  obtain ⟨MB, hMB⟩ := hB
  let sp := splitDisjointEquiv (d := d) S₁ S₂ hdisj
  let sp' := splitDisjointEquiv (d := d) S₂ S₁ hdisj.symm
  rw [Commute, SemiconjBy]
  ext x y
  rcases sp.symm.surjective x with ⟨⟨u₁, u₂, u₃⟩, rfl⟩
  rcases sp.symm.surjective y with ⟨⟨v₁, v₂, v₃⟩, rfl⟩
  have hAB := supportedOn_split_mul hdisj hMA hMB u₁ v₁ u₂ v₂ u₃ v₃
  let u₃' : {j : Fin n // j ∉ S₂ ∪ S₁} → d :=
    fun j ↦ u₃ ⟨j.1, by simpa [Finset.union_comm] using j.2⟩
  let v₃' : {j : Fin n // j ∉ S₂ ∪ S₁} → d :=
    fun j ↦ v₃ ⟨j.1, by simpa [Finset.union_comm] using j.2⟩
  have hsp1 : sp.symm (u₁, u₂, u₃) = sp'.symm (u₂, u₁, u₃') := by
    ext j
    change (splitDisjointEquiv (d := d) S₁ S₂ hdisj).invFun (u₁, u₂, u₃) j =
      (splitDisjointEquiv (d := d) S₂ S₁ hdisj.symm).invFun (u₂, u₁, u₃') j
    dsimp only [splitDisjointEquiv, u₃']
    split_ifs <;> first | rfl | exact False.elim (Finset.disjoint_left.mp hdisj ‹_› ‹_›)
  have hsp2 : sp.symm (v₁, v₂, v₃) = sp'.symm (v₂, v₁, v₃') := by
    ext j
    change (splitDisjointEquiv (d := d) S₁ S₂ hdisj).invFun (v₁, v₂, v₃) j =
      (splitDisjointEquiv (d := d) S₂ S₁ hdisj.symm).invFun (v₂, v₁, v₃') j
    dsimp only [splitDisjointEquiv, v₃']
    split_ifs <;> first | rfl | exact False.elim (Finset.disjoint_left.mp hdisj ‹_› ‹_›)
  have hBA := supportedOn_split_mul hdisj.symm hMB hMA u₂ v₂ u₁ v₁ u₃' v₃'
  rw [← hsp1, ← hsp2] at hBA
  rw [hAB, hBA]
  have h3 : u₃ = v₃ ↔ u₃' = v₃' :=
    ⟨fun h ↦ by subst h; rfl, fun h ↦ funext fun j ↦
      congrFun h ⟨j.1, by simpa [Finset.union_comm] using j.2⟩⟩
  by_cases ha : u₃ = v₃
  · simp [ha, h3.mp ha, mul_comm]
  · simp [ha, mt h3.mpr ha]

/-- Disjoint subset lifts commute. -/
theorem liftSubset_commute_of_disjoint {m₁ m₂ n : ℕ} {e₁ : Fin m₁ ↪ Fin n}
    {e₂ : Fin m₂ ↪ Fin n} (hdisj : Disjoint (Set.range e₁) (Set.range e₂))
    (K₁ : Matrix (Fin m₁ → d) (Fin m₁ → d) ℂ) (K₂ : Matrix (Fin m₂ → d) (Fin m₂ → d) ℂ) :
    Commute (liftSubset e₁ K₁) (liftSubset e₂ K₂) := by
  refine isSupportedOn_commute_of_disjoint ?_
    (isSupportedOn_liftSubset e₁ K₁) (isSupportedOn_liftSubset e₂ K₂)
  simpa [Finset.disjoint_iff_inter_eq_empty, Set.disjoint_iff_inter_eq_empty,
    ← Finset.coe_eq_empty] using hdisj

/-- If `A` is supported on `S₁`, `B` is supported on `S₂`, `S₁ ∩ S₂ = ∅`, and `Tr[ρ] = 1`,
then `Tr[(A * B) * ρ^{⊗ n}] = Tr[A * ρ^{⊗ n}] * Tr[B * ρ^{⊗ n}]`. -/
theorem trace_mul_kroneckerPower_of_disjoint {n : ℕ} {S₁ S₂ : Finset (Fin n)}
    (hdisj : Disjoint S₁ S₂) {ρ : Matrix d d ℂ} (hρ : ρ.trace = 1)
    {A B : Matrix (Fin n → d) (Fin n → d) ℂ}
    (hA : IsSupportedOn S₁ A) (hB : IsSupportedOn S₂ B) :
    ((A * B) * ρ.kroneckerPower (Fin n)).trace =
      (A * ρ.kroneckerPower (Fin n)).trace * (B * ρ.kroneckerPower (Fin n)).trace := by
  classical
  obtain ⟨MA, hMA⟩ := hA
  obtain ⟨MB, hMB⟩ := hB
  let sp := splitDisjointEquiv (d := d) S₁ S₂ hdisj
  let rho1 : Matrix (S₁ → d) (S₁ → d) ℂ := Matrix.piKronecker (fun _ : S₁ ↦ ρ)
  let rho2 : Matrix (S₂ → d) (S₂ → d) ℂ := Matrix.piKronecker (fun _ : S₂ ↦ ρ)
  let rho3 : Matrix ({j : Fin n // j ∉ S₁ ∪ S₂} → d) ({j : Fin n // j ∉ S₁ ∪ S₂} → d) ℂ :=
    Matrix.piKronecker (fun _ ↦ ρ)
  have hr1 : rho1.trace = 1 := by
    rw [Matrix.trace_piKronecker]; exact Finset.prod_eq_one fun _ _ ↦ hρ
  have hr2 : rho2.trace = 1 := by
    rw [Matrix.trace_piKronecker]; exact Finset.prod_eq_one fun _ _ ↦ hρ
  have hr3 : rho3.trace = 1 := by
    rw [Matrix.trace_piKronecker]; exact Finset.prod_eq_one fun _ _ ↦ hρ
  have hρ_split (w₁ w₂ : (S₁ → d) × (S₂ → d) × ({j : Fin n // j ∉ S₁ ∪ S₂} → d)) :
      ρ.kroneckerPower (Fin n) (sp.symm w₁) (sp.symm w₂) =
        rho1 w₁.1 w₂.1 * rho2 w₁.2.1 w₂.2.1 * rho3 w₁.2.2 w₂.2.2 := by
    rw [kroneckerPower_eq_piKronecker]
    simp only [Matrix.piKronecker_apply, rho1, rho2, rho3]
    let eIdx : (S₁ ⊕ S₂ ⊕ {j : Fin n // j ∉ S₁ ∪ S₂}) ≃ Fin n :=
      { toFun := Sum.elim Subtype.val (Sum.elim Subtype.val Subtype.val)
        invFun := fun j ↦
          if hj1 : j ∈ S₁ then Sum.inl ⟨j, hj1⟩
          else if hj2 : j ∈ S₂ then Sum.inr (Sum.inl ⟨j, hj2⟩)
          else Sum.inr (Sum.inr ⟨j, by simp [hj1, hj2]⟩)
        left_inv := fun s ↦ by
          dsimp only
          rcases s with j | (j | j)
          · simp [j.2]
          · simp [Finset.disjoint_right.mp hdisj j.2, j.2]
          · simp [Finset.notMem_union.mp j.2]
        right_inv := fun j ↦ by
          dsimp only
          split_ifs <;> rfl }
    have hprod := (Equiv.prod_comp eIdx (fun j ↦ ρ (sp.symm w₁ j) (sp.symm w₂ j))).symm
    rw [hprod, Fintype.prod_sum_type, Fintype.prod_sum_type, ← mul_assoc]
    refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp [eIdx, sp, splitDisjointEquiv, j.2]
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp [eIdx, sp, splitDisjointEquiv, Finset.disjoint_right.mp hdisj j.2, j.2]
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hj := Finset.notMem_union.mp j.2
      simp [eIdx, sp, splitDisjointEquiv, hj.1, hj.2]
  have hgen {X : Matrix (Fin n → d) (Fin n → d) ℂ}
      {MX₁ : Matrix (S₁ → d) (S₁ → d) ℂ} {MX₂ : Matrix (S₂ → d) (S₂ → d) ℂ}
      (hX : ∀ u₁ v₁ u₂ v₂ u₃ v₃,
        X (sp.symm (u₁, u₂, u₃)) (sp.symm (v₁, v₂, v₃)) =
          if u₃ = v₃ then MX₁ u₁ v₁ * MX₂ u₂ v₂ else 0) :
      (X * ρ.kroneckerPower (Fin n)).trace = (MX₁ * rho1).trace * (MX₂ * rho2).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    rw [← sp.symm.sum_comp]
    simp_rw [Fintype.sum_prod_type]
    have hinner (u₁ : S₁ → d) (u₂ : S₂ → d) (u₃ : {j : Fin n // j ∉ S₁ ∪ S₂} → d) :
        (∑ y : Fin n → d,
          X (sp.symm (u₁, u₂, u₃)) y * ρ.kroneckerPower (Fin n) y (sp.symm (u₁, u₂, u₃))) =
          (∑ v₁ : S₁ → d, MX₁ u₁ v₁ * rho1 v₁ u₁) *
            (∑ v₂ : S₂ → d, MX₂ u₂ v₂ * rho2 v₂ u₂) * rho3 u₃ u₃ := by
      rw [← sp.symm.sum_comp]
      simp_rw [Fintype.sum_prod_type]
      simp_rw [hX, hρ_split]
      have hv3 (v₁ : S₁ → d) (v₂ : S₂ → d) :
          (∑ v₃ : {j : Fin n // j ∉ S₁ ∪ S₂} → d,
            (if u₃ = v₃ then MX₁ u₁ v₁ * MX₂ u₂ v₂ else 0) *
              (rho1 v₁ u₁ * rho2 v₂ u₂ * rho3 v₃ u₃)) =
            (MX₁ u₁ v₁ * rho1 v₁ u₁) * (MX₂ u₂ v₂ * rho2 v₂ u₂) * rho3 u₃ u₃ := by
        rw [Finset.sum_eq_single u₃]
        · simp only [↓reduceIte]; ring
        · intro v₃ _ hv; simp [Ne.symm hv]
        · simp
      simp_rw [hv3, ← Finset.sum_mul, ← Finset.mul_sum]
      rw [← Finset.sum_mul]
    simp_rw [hinner, ← Finset.mul_sum]
    rw [show (∑ u₃ : {j : Fin n // j ∉ S₁ ∪ S₂} → d, rho3 u₃ u₃) = rho3.trace from rfl, hr3]
    simp_rw [mul_one, ← Finset.mul_sum]
    rw [← Finset.sum_mul]
  have hAB_tr : ((A * B) * ρ.kroneckerPower (Fin n)).trace =
      (MA * rho1).trace * (MB * rho2).trace :=
    hgen fun u₁ v₁ u₂ v₂ u₃ v₃ ↦ supportedOn_split_mul hdisj hMA hMB u₁ v₁ u₂ v₂ u₃ v₃
  have hA_tr : (A * ρ.kroneckerPower (Fin n)).trace = (MA * rho1).trace := by
    have h := hgen (X := A) (MX₁ := MA) (MX₂ := 1) fun u₁ v₁ u₂ v₂ u₃ v₃ ↦ by
      rw [supportedOn_split_left hdisj hMA]
      simp only [Matrix.one_apply]
      by_cases h3 : u₃ = v₃ <;> by_cases h2 : u₂ = v₂ <;> simp [h3, h2]
    simpa [hr2] using h
  have hB_tr : (B * ρ.kroneckerPower (Fin n)).trace = (MB * rho2).trace := by
    have h := hgen (X := B) (MX₁ := 1) (MX₂ := MB) fun u₁ v₁ u₂ v₂ u₃ v₃ ↦ by
      rw [supportedOn_split_right hdisj hMB]
      simp only [Matrix.one_apply]
      by_cases h3 : u₃ = v₃ <;> by_cases h1 : u₁ = v₁ <;> simp [h3, h1]
    simpa [hr1] using h
  rw [hAB_tr, hA_tr, hB_tr]

end SupportOps

end arxiv_2609_08745

end Papers

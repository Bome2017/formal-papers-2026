module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anup Kushwaha, Om Prakash, "Symplectic
   Hulls over a Non-Unital Ring", arXiv:2601.06609 (v1), https://arxiv.org/abs/2601.06609.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_06609.SymplecticHulls

/-!
# Permutation Equivalence and the Symplectic Hull-Variation Problem

This module formalizes Section 5 (`Symplectic_Hulls_over_a_Non-Unital_Ring.tex`,
`arXiv:2601.06609v1`, lines 963–1083): coordinate permutations on `E`-linear codes, failure of
the symplectic inner product and symplectic dual to commute with arbitrary permutations,
characterization of permutation equivalence for free `E`-linear codes via binary residue codes,
invariance of symplectic hull-rank under symplectic-matrix coordinate permutations, a
hull-variation counterexample, and `l_i`-optimality (`defn2`).

## Main declarations

* `ePermEquiv`, `sympPermMap`, `ECode.permMap`, `ECode.IsPermEquiv`: coordinate permutation
  maps on words and `E`-linear codes, together with lattice, residue/torsion, freeness, rank,
  and matrix forms.
* `example_eSympInner_perm_ne`, `example_sympDual_permMap_ne`: Section 5 examples (lines 970
  and 992) showing that arbitrary coordinate permutations need not preserve `eSympInner` or
  commute with `ECode.sympDual`.
* `thm5_isPermEquiv_iff_resCode`: Theorem `Thm5` (Alahmadi et al. 2023, Theorem 16), proved
  directly under standard Lean axioms.
* `eRank_sympHull_eq_of_permMatrix`, `eRank_sympHull_eq_of_permMatrix_J`,
  `example_hull_variation`: symplectic hull-rank invariance when `P * Ω * Pᵀ = Ω` (Theorem at
  line 1023) and the length-`4` hull-variation counterexample when `P * Ω * Pᵀ ≠ Ω` (Example at
  line 1039).
* `ECode.IsSympHullOptimal`: `l_i`-optimality (`defn2`, line 1080) and its binary residue
  characterization and invariance under symplectic coordinate permutations.

## Source correspondence

* `Symplectic_Hulls_over_a_Non-Unital_Ring.tex` (`arXiv:2601.06609v1`, Section 5, lines
  963–1083):
  * Line 968 (`eEuclideanInner_perm`) and Example at line 970 (`example_eSympInner_perm_ne`).
  * Example at line 992 (`example_sympDual_permMap_ne`).
  * Definition at line 1012 (`ePermEquiv`, `ECode.permMap`, `ECode.IsPermEquiv`).
  * `Thm5` at line 1017 (`thm5_isPermEquiv_iff_resCode`).
  * Theorem at line 1023 (`eRank_sympHull_eq_of_permMatrix`, `eRank_sympHull_eq_of_permMatrix_J`).
  * Example at line 1039 (`example_hull_variation`).
  * `defn2` at line 1080 (`ECode.IsSympHullOptimal`).

All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2601_06609

open Matrix

/-! ### 1. Coordinate permutations on binary and `ERing` phase-space words -/

section WordPermutations

variable {R ι κ τ : Type*}

/-- Linear equivalence on `(ι → R) × (ι → R)` to `(κ → R) × (κ → R)` induced by a coordinate
bijection `e : (ι ⊕ ι) ≃ (κ ⊕ κ)`. When `ι = κ`, this agrees with
`CodingTheory.sympPermEquiv R e`. -/
def sympPermMap (R : Type*) [Semiring R] {ι κ : Type*} (e : (ι ⊕ ι) ≃ (κ ⊕ κ)) :
    ((ι → R) × (ι → R)) ≃ₗ[R] ((κ → R) × (κ → R)) :=
  (CodingTheory.sumProdEquiv R ι).trans
    ((LinearEquiv.funCongrLeft R R e.symm).trans (CodingTheory.sumProdEquiv R κ).symm)

/-- Definitional unfolding of `sympPermMap`. -/
theorem sympPermMap_def [Semiring R] (e : (ι ⊕ ι) ≃ (κ ⊕ κ)) :
    sympPermMap R e =
      (CodingTheory.sumProdEquiv R ι).trans
        ((LinearEquiv.funCongrLeft R R e.symm).trans (CodingTheory.sumProdEquiv R κ).symm) := by
  rfl

/-- Explicit block-coordinate evaluation of `sympPermMap`. -/
theorem sympPermMap_apply [Semiring R] (e : (ι ⊕ ι) ≃ (κ ⊕ κ)) (u : (ι → R) × (ι → R)) :
    sympPermMap R e u =
      (fun i ↦ Sum.elim u.1 u.2 (e.symm (.inl i)),
        fun i ↦ Sum.elim u.1 u.2 (e.symm (.inr i))) := by
  rw [sympPermMap_def]
  simp only [LinearEquiv.trans_apply, CodingTheory.sumProdEquiv_symm_apply,
    LinearEquiv.funCongrLeft_apply, CodingTheory.sumProdEquiv_apply]
  rfl

/-- First block coordinate of `sympPermMap`. -/
@[simp, grind =]
theorem sympPermMap_fst [Semiring R] (e : (ι ⊕ ι) ≃ (κ ⊕ κ)) (u : (ι → R) × (ι → R))
    (i : κ) : (sympPermMap R e u).1 i = Sum.elim u.1 u.2 (e.symm (.inl i)) := by
  rw [sympPermMap_apply]

/-- Second block coordinate of `sympPermMap`. -/
@[simp, grind =]
theorem sympPermMap_snd [Semiring R] (e : (ι ⊕ ι) ≃ (κ ⊕ κ)) (u : (ι → R) × (ι → R))
    (i : κ) : (sympPermMap R e u).2 i = Sum.elim u.1 u.2 (e.symm (.inr i)) := by
  rw [sympPermMap_apply]

/-- For `ι = κ`, `sympPermMap R e` coincides with `CodingTheory.sympPermEquiv R e`. -/
theorem sympPermMap_self [Semiring R] (e : (ι ⊕ ι) ≃ (ι ⊕ ι)) :
    sympPermMap R e = CodingTheory.sympPermEquiv R e := by
  apply LinearEquiv.ext
  intro u
  rw [sympPermMap_apply, CodingTheory.sympPermEquiv_apply]

/-- Transporting `sympPermMap R e u` through `CodingTheory.sumProdEquiv` composes with
`e.symm`. -/
theorem sumProdEquiv_sympPermMap [Semiring R] (e : (ι ⊕ ι) ≃ (κ ⊕ κ))
    (u : (ι → R) × (ι → R)) :
    CodingTheory.sumProdEquiv R κ (sympPermMap R e u) =
      CodingTheory.sumProdEquiv R ι u ∘ e.symm := by
  ext (i | i) <;> simp [sympPermMap_apply, CodingTheory.sumProdEquiv_apply]

/-- The identity bijection induces the identity linear equivalence on phase space. -/
@[simp]
theorem sympPermMap_refl (R ι : Type*) [Semiring R] :
    sympPermMap R (Equiv.refl (ι ⊕ ι)) = LinearEquiv.refl R ((ι → R) × (ι → R)) := by
  ext u i <;> simp [sympPermMap_apply]

/-- Inverse of `sympPermMap R e`. -/
@[simp]
theorem sympPermMap_symm [Semiring R] (e : (ι ⊕ ι) ≃ (κ ⊕ κ)) :
    (sympPermMap R e).symm = sympPermMap R e.symm := by
  apply LinearEquiv.ext
  intro z
  apply (sympPermMap R e).injective
  rw [LinearEquiv.apply_symm_apply]
  apply (CodingTheory.sumProdEquiv R κ).injective
  rw [sumProdEquiv_sympPermMap, sumProdEquiv_sympPermMap]
  ext (i | i) <;> simp

/-- Composition of `sympPermMap`. -/
theorem sympPermMap_trans [Semiring R] (e₁ : (ι ⊕ ι) ≃ (κ ⊕ κ)) (e₂ : (κ ⊕ κ) ≃ (τ ⊕ τ)) :
    (sympPermMap R e₁).trans (sympPermMap R e₂) = sympPermMap R (e₁.trans e₂) := by
  apply LinearEquiv.ext fun u ↦ (CodingTheory.sumProdEquiv R τ).injective ?_
  rw [LinearEquiv.trans_apply, sumProdEquiv_sympPermMap, sumProdEquiv_sympPermMap,
    sumProdEquiv_sympPermMap]
  rfl

/-- Additive automorphism on `ERing`-words `((ι → ERing) × (ι → ERing))` induced by a
coordinate bijection `e : (ι ⊕ ι) ≃ (κ ⊕ κ)`. -/
def ePermEquiv (e : (ι ⊕ ι) ≃ (κ ⊕ κ)) :
    ((ι → ERing) × (ι → ERing)) ≃+ ((κ → ERing) × (κ → ERing)) where
  toFun w :=
    (fun i ↦ Sum.elim w.1 w.2 (e.symm (.inl i)),
      fun i ↦ Sum.elim w.1 w.2 (e.symm (.inr i)))
  invFun z :=
    (fun i ↦ Sum.elim z.1 z.2 (e (.inl i)),
      fun i ↦ Sum.elim z.1 z.2 (e (.inr i)))
  left_inv w := by
    refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
    · dsimp only
      cases h : e (.inl i) with
      | inl j =>
        have hs : e.symm (.inl j) = .inl i := by rw [← h, Equiv.symm_apply_apply]
        simp [hs]
      | inr j =>
        have hs : e.symm (.inr j) = .inl i := by rw [← h, Equiv.symm_apply_apply]
        simp [hs]
    · dsimp only
      cases h : e (.inr i) with
      | inl j =>
        have hs : e.symm (.inl j) = .inr i := by rw [← h, Equiv.symm_apply_apply]
        simp [hs]
      | inr j =>
        have hs : e.symm (.inr j) = .inr i := by rw [← h, Equiv.symm_apply_apply]
        simp [hs]
  right_inv z := by
    refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
    · dsimp only
      cases h : e.symm (.inl i) with
      | inl j =>
        have hs : e (.inl j) = .inl i := by rw [← h, Equiv.apply_symm_apply]
        simp [hs]
      | inr j =>
        have hs : e (.inr j) = .inl i := by rw [← h, Equiv.apply_symm_apply]
        simp [hs]
    · dsimp only
      cases h : e.symm (.inr i) with
      | inl j =>
        have hs : e (.inl j) = .inr i := by rw [← h, Equiv.apply_symm_apply]
        simp [hs]
      | inr j =>
        have hs : e (.inr j) = .inr i := by rw [← h, Equiv.apply_symm_apply]
        simp [hs]
  map_add' w₁ w₂ := by
    refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;> dsimp only <;>
      cases h : e.symm _ <;> simp [h]

/-- Explicit block-coordinate evaluation of `ePermEquiv`. -/
theorem ePermEquiv_def (e : (ι ⊕ ι) ≃ (κ ⊕ κ)) (w : (ι → ERing) × (ι → ERing)) :
    ePermEquiv e w =
      (fun i ↦ Sum.elim w.1 w.2 (e.symm (.inl i)),
        fun i ↦ Sum.elim w.1 w.2 (e.symm (.inr i))) := by
  rfl

/-- First block coordinate of `ePermEquiv`. -/
@[simp, grind =]
theorem ePermEquiv_fst (e : (ι ⊕ ι) ≃ (κ ⊕ κ)) (w : (ι → ERing) × (ι → ERing)) (i : κ) :
    (ePermEquiv e w).1 i = Sum.elim w.1 w.2 (e.symm (.inl i)) := by
  rfl

/-- Second block coordinate of `ePermEquiv`. -/
@[simp, grind =]
theorem ePermEquiv_snd (e : (ι ⊕ ι) ≃ (κ ⊕ κ)) (w : (ι → ERing) × (ι → ERing)) (i : κ) :
    (ePermEquiv e w).2 i = Sum.elim w.1 w.2 (e.symm (.inr i)) := by
  rfl

/-- The identity coordinate permutation induces the identity map on `ERing`-words. -/
@[simp]
theorem ePermEquiv_refl (ι : Type*) :
    ePermEquiv (Equiv.refl (ι ⊕ ι)) = AddEquiv.refl ((ι → ERing) × (ι → ERing)) := by
  refine AddEquiv.ext fun w ↦ Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;> rfl

/-- Inverse of `ePermEquiv e`. -/
@[simp]
theorem ePermEquiv_symm (e : (ι ⊕ ι) ≃ (κ ⊕ κ)) :
    (ePermEquiv e).symm = ePermEquiv e.symm := by
  refine AddEquiv.ext fun z ↦ Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;> rfl

/-- Applying `ePermEquiv e.symm` after `ePermEquiv e` recovers the original word. -/
@[simp]
theorem ePermEquiv_symm_apply (e : (ι ⊕ ι) ≃ (κ ⊕ κ)) (w : (ι → ERing) × (ι → ERing)) :
    ePermEquiv e.symm (ePermEquiv e w) = w := by
  rw [← ePermEquiv_symm]
  exact (ePermEquiv e).symm_apply_apply w

/-- Applying `ePermEquiv e` after `ePermEquiv e.symm` recovers the original word. -/
@[simp]
theorem ePermEquiv_apply_symm (e : (ι ⊕ ι) ≃ (κ ⊕ κ)) (z : (κ → ERing) × (κ → ERing)) :
    ePermEquiv e (ePermEquiv e.symm z) = z := by
  rw [← ePermEquiv_symm]
  exact (ePermEquiv e).apply_symm_apply z

/-- Composition of `ePermEquiv`. -/
theorem ePermEquiv_trans (e₁ : (ι ⊕ ι) ≃ (κ ⊕ κ)) (e₂ : (κ ⊕ κ) ≃ (τ ⊕ τ)) :
    (ePermEquiv e₁).trans (ePermEquiv e₂) = ePermEquiv (e₁.trans e₂) := by
  refine AddEquiv.ext fun w ↦ Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
  · simp only [AddEquiv.trans_apply, ePermEquiv_fst, Equiv.symm_trans_apply]
    cases e₂.symm (.inl i) <;> simp
  · simp only [AddEquiv.trans_apply, ePermEquiv_snd, Equiv.symm_trans_apply]
    cases e₂.symm (.inr i) <;> simp

/-- `ePermEquiv` commutes with left `ERing`-scalar multiplication. -/
@[simp]
theorem ePermEquiv_eSmul (a : ERing) (e : (ι ⊕ ι) ≃ (κ ⊕ κ))
    (w : (ι → ERing) × (ι → ERing)) :
    ePermEquiv e (eSmul a w) = eSmul a (ePermEquiv e w) := by
  refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;>
    simp only [ePermEquiv_fst, ePermEquiv_snd, eSmul_fst, eSmul_snd] <;>
    cases e.symm _ <;> simp

/-- `ePermEquiv` commutes with `ZMod 2`-scalar multiplication. -/
@[simp]
theorem ePermEquiv_zmod_smul (c : ZMod 2) (e : (ι ⊕ ι) ≃ (κ ⊕ κ))
    (w : (ι → ERing) × (ι → ERing)) :
    ePermEquiv e (c • w) = c • ePermEquiv e w := by
  refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;>
    simp only [ePermEquiv_fst, ePermEquiv_snd, Prod.smul_fst, Prod.smul_snd,
      Pi.smul_apply] <;>
    cases e.symm _ <;> rfl

/-- `ePermEquiv` commutes with componentwise residue projection `piWord`. -/
@[simp]
theorem piWord_ePermEquiv (e : (ι ⊕ ι) ≃ (κ ⊕ κ)) (w : (ι → ERing) × (ι → ERing)) :
    piWord (ePermEquiv e w) = sympPermMap (ZMod 2) e (piWord w) := by
  refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;>
    simp only [piWord_fst, piWord_snd, ePermEquiv_fst, ePermEquiv_snd, sympPermMap_fst,
      sympPermMap_snd] <;>
    cases e.symm _ <;> simp

/-- For `ι = κ`, `piWord` intertwines `ePermEquiv e` and
`CodingTheory.sympPermEquiv (ZMod 2) e`. -/
theorem piWord_ePermEquiv_self (e : (ι ⊕ ι) ≃ (ι ⊕ ι)) (w : (ι → ERing) × (ι → ERing)) :
    piWord (ePermEquiv e w) = CodingTheory.sympPermEquiv (ZMod 2) e (piWord w) := by
  rw [piWord_ePermEquiv, sympPermMap_self]

/-- `ePermEquiv` commutes with componentwise torsion projection `torWord`. -/
@[simp]
theorem torWord_ePermEquiv (e : (ι ⊕ ι) ≃ (κ ⊕ κ)) (w : (ι → ERing) × (ι → ERing)) :
    torWord (ePermEquiv e w) = sympPermMap (ZMod 2) e (torWord w) := by
  refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;>
    simp only [torWord_fst, torWord_snd, ePermEquiv_fst, ePermEquiv_snd, sympPermMap_fst,
      sympPermMap_snd] <;>
    cases e.symm _ <;> simp

/-- For `ι = κ`, `torWord` intertwines `ePermEquiv e` and
`CodingTheory.sympPermEquiv (ZMod 2) e`. -/
theorem torWord_ePermEquiv_self (e : (ι ⊕ ι) ≃ (ι ⊕ ι)) (w : (ι → ERing) × (ι → ERing)) :
    torWord (ePermEquiv e w) = CodingTheory.sympPermEquiv (ZMod 2) e (torWord w) := by
  rw [torWord_ePermEquiv, sympPermMap_self]

/-- `ePermEquiv` intertwines `f2WordToE k` with `sympPermMap (ZMod 2) e`. -/
@[simp]
theorem ePermEquiv_f2WordToE (k : ERing) (e : (ι ⊕ ι) ≃ (κ ⊕ κ))
    (u : (ι → ZMod 2) × (ι → ZMod 2)) :
    ePermEquiv e (f2WordToE k u) = f2WordToE k (sympPermMap (ZMod 2) e u) := by
  refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;>
    simp only [ePermEquiv_fst, ePermEquiv_snd, f2WordToE_fst, f2WordToE_snd, sympPermMap_fst,
      sympPermMap_snd] <;>
    cases e.symm _ <;> simp

private theorem permMatrix_apply_eq [Finite ι] [DecidableEq ι] (e : Equiv.Perm ι) (c y : ι) :
    e.permMatrix (ZMod 2) c y = if c = e.symm y then 1 else 0 := by
  cases nonempty_fintype ι
  let v : ι → ZMod 2 := Pi.single (M := fun _ ↦ ZMod 2) c (1 : ZMod 2)
  have h1 : (v ᵥ* e.permMatrix (ZMod 2)) y = e.permMatrix (ZMod 2) c y := by
    change v ⬝ᵥ (e.permMatrix (ZMod 2)).col y = _
    dsimp only [v]
    rw [single_dotProduct, one_mul]
    rfl
  rw [← h1, Matrix.vecMul_permMatrix]
  change Pi.single (M := fun _ ↦ ZMod 2) c (1 : ZMod 2) (e.symm y) = _
  rw [Pi.single_apply]
  congr 1
  exact propext eq_comm

/-- Blockwise permutation matrix action on `ERing`-words for `e : Equiv.Perm (ι ⊕ ι)` via
`P = e.permMatrix (ZMod 2)`. -/
theorem ePermEquiv_eq_sum_permMatrix [Fintype ι] [DecidableEq ι] (e : Equiv.Perm (ι ⊕ ι))
    (w : (ι → ERing) × (ι → ERing)) :
    ePermEquiv e w =
      (fun i ↦ ∑ c : ι ⊕ ι, e.permMatrix (ZMod 2) c (.inl i) • Sum.elim w.1 w.2 c,
        fun i ↦ ∑ c : ι ⊕ ι, e.permMatrix (ZMod 2) c (.inr i) • Sum.elim w.1 w.2 c) := by
  have hcoord : ∀ y : ι ⊕ ι,
      ∑ c : ι ⊕ ι, e.permMatrix (ZMod 2) c y • Sum.elim w.1 w.2 c =
        Sum.elim w.1 w.2 (e.symm y) := fun y ↦ by
    simp_rw [permMatrix_apply_eq]
    rw [Finset.sum_eq_single (e.symm y)]
    · simp
    · intro c _ hne
      simp [hne]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ _))
  refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
  · exact (hcoord (.inl i)).symm
  · exact (hcoord (.inr i)).symm

/-- Every coordinate permutation preserves the Euclidean inner product on `ERing` vectors of
length `2 |ι|` (Section 5, line 968). -/
theorem eEuclideanInner_perm [Fintype ι] [Fintype κ] (e : (ι ⊕ ι) ≃ (κ ⊕ κ))
    (w z : ι ⊕ ι → ERing) :
    eEuclideanInner (w ∘ e.symm) (z ∘ e.symm) = eEuclideanInner w z := by
  rw [eEuclideanInner_def, eEuclideanInner_def]
  exact Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl

/-- Permutations commuting with the block swap `Sum.swap` preserve `eSympWeight`. -/
theorem eSympWeight_ePermEquiv_of_comm_swap [Fintype ι] [Fintype κ]
    {e : (ι ⊕ ι) ≃ (κ ⊕ κ)} (he : ∀ x, e (Sum.swap x) = Sum.swap (e x))
    (w : (ι → ERing) × (ι → ERing)) :
    eSympWeight (ePermEquiv e w) = eSympWeight w := by
  have he_symm : ∀ y, e.symm (Sum.swap y) = Sum.swap (e.symm y) := fun y ↦
    e.injective (by simp [he])
  have hpairs : ∀ i : κ, ∃ j : ι,
      (e.symm (.inl i) = .inl j ∧ e.symm (.inr i) = .inr j) ∨
        (e.symm (.inl i) = .inr j ∧ e.symm (.inr i) = .inl j) := fun i ↦ by
    cases h : e.symm (.inl i) with
    | inl j =>
      refine ⟨j, Or.inl ⟨rfl, ?_⟩⟩
      have hs := he_symm (.inl i)
      rw [Sum.swap_inl, h, Sum.swap_inl] at hs
      exact hs
    | inr j =>
      refine ⟨j, Or.inr ⟨rfl, ?_⟩⟩
      have hs := he_symm (.inl i)
      rw [Sum.swap_inl, h, Sum.swap_inr] at hs
      exact hs
  choose proj hproj using hpairs
  have hproj_inj : Function.Injective proj := by
    intro i₁ i₂ hij
    rcases hproj i₁ with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rcases hproj i₂ with ⟨h2, _⟩ | ⟨h2, _⟩
    · have hsum : (Sum.inl i₁ : κ ⊕ κ) = .inl i₂ := e.symm.injective (h1.trans (hij ▸ h2.symm))
      exact Sum.inl.inj hsum
    · have h1' := he_symm (.inl i₁)
      rw [Sum.swap_inl, h1, Sum.swap_inl] at h1'
      have hsum : (Sum.inr i₁ : κ ⊕ κ) = .inl i₂ := e.symm.injective (h1'.trans (hij ▸ h2.symm))
      cases hsum
    · have h1' := he_symm (.inl i₁)
      rw [Sum.swap_inl, h1, Sum.swap_inr] at h1'
      have hsum : (Sum.inr i₁ : κ ⊕ κ) = .inl i₂ := e.symm.injective (h1'.trans (hij ▸ h2.symm))
      cases hsum
    · have hsum : (Sum.inl i₁ : κ ⊕ κ) = .inl i₂ := e.symm.injective (h1.trans (hij ▸ h2.symm))
      exact Sum.inl.inj hsum
  have hcard : Fintype.card κ = Fintype.card ι := by
    have h2 : Fintype.card (κ ⊕ κ) = Fintype.card (ι ⊕ ι) := Fintype.card_congr e.symm
    simp only [Fintype.card_sum] at h2
    omega
  have hbij : Function.Bijective proj :=
    (Fintype.bijective_iff_injective_and_card proj).mpr ⟨hproj_inj, hcard⟩
  let fEquiv : κ ≃ ι := Equiv.ofBijective proj hbij
  rw [eSympWeight_def, eSympWeight_def, hammingNorm, hammingNorm]
  refine Finset.card_bij (fun i _ ↦ proj i) (fun i hi ↦ ?_) (fun i₁ _ i₂ _ h ↦ hproj_inj h)
    (fun j hj ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq] at hi ⊢
    rcases hproj i with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · intro h0
      apply hi
      have hfst : w.1 (proj i) = 0 := congrArg Prod.fst h0
      have hsnd : w.2 (proj i) = 0 := congrArg Prod.snd h0
      exact Prod.ext (by simp [h1, hfst]) (by simp [h2, hsnd])
    · intro h0
      apply hi
      have hfst : w.1 (proj i) = 0 := congrArg Prod.fst h0
      have hsnd : w.2 (proj i) = 0 := congrArg Prod.snd h0
      exact Prod.ext (by simp [h1, hsnd]) (by simp [h2, hfst])
  · obtain ⟨i, hi_eq⟩ := fEquiv.surjective j
    change proj i = j at hi_eq
    rw [← hi_eq] at hj
    refine ⟨i, ?_, hi_eq⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq] at hj ⊢
    rcases hproj i with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · intro h0
      apply hj
      have hfst : (ePermEquiv e w).1 i = 0 := congrArg Prod.fst h0
      have hsnd : (ePermEquiv e w).2 i = 0 := congrArg Prod.snd h0
      simp only [ePermEquiv_fst, ePermEquiv_snd, h1, h2, Sum.elim_inl, Sum.elim_inr] at hfst hsnd
      exact Prod.ext hfst hsnd
    · intro h0
      apply hj
      have hfst : (ePermEquiv e w).1 i = 0 := congrArg Prod.fst h0
      have hsnd : (ePermEquiv e w).2 i = 0 := congrArg Prod.snd h0
      simp only [ePermEquiv_fst, ePermEquiv_snd, h1, h2, Sum.elim_inl, Sum.elim_inr] at hfst hsnd
      exact Prod.ext hsnd hfst

end WordPermutations

/-! ### 2. Coordinate permutation equivalence of `E`-linear codes -/

namespace ECode

section PermMapAndEquiv

variable {ι κ τ : Type*}

/-- Image of a left `E`-linear code `C : ECode ι` under the coordinate permutation
`ePermEquiv e`. -/
def permMap (C : ECode ι) (e : (ι ⊕ ι) ≃ (κ ⊕ κ)) : ECode κ where
  toAddSubgroup := C.toAddSubgroup.map (ePermEquiv e).toAddMonoidHom
  smul_mem' a _ hw := by
    obtain ⟨w, hwC, hwEq⟩ := hw
    refine ⟨eSmul a w, C.eSmul_mem a hwC, ?_⟩
    change ePermEquiv e (eSmul a w) = eSmul a _
    rw [ePermEquiv_eSmul, ← hwEq]
    rfl

/-- Definitional unfolding of `ECode.permMap`. -/
theorem permMap_def (C : ECode ι) (e : (ι ⊕ ι) ≃ (κ ⊕ κ)) :
    C.permMap e =
      { toAddSubgroup := C.toAddSubgroup.map (ePermEquiv e).toAddMonoidHom
        smul_mem' := fun a _ ⟨w, hwC, h⟩ ↦ ⟨eSmul a w, C.eSmul_mem a hwC, by
          change ePermEquiv e (eSmul a w) = eSmul a _
          rw [ePermEquiv_eSmul, ← h]
          rfl⟩ } := by
  rfl

/-- Characterization of membership in `C.permMap e` as an existential image. -/
theorem mem_permMap_iff_exists {C : ECode ι} {e : (ι ⊕ ι) ≃ (κ ⊕ κ)}
    {z : (κ → ERing) × (κ → ERing)} :
    z ∈ C.permMap e ↔ ∃ w ∈ C, ePermEquiv e w = z := by
  exact AddSubgroup.mem_map

/-- Membership in `C.permMap e` via the inverse permutation `e.symm`. -/
@[simp, grind =]
theorem mem_permMap {C : ECode ι} {e : (ι ⊕ ι) ≃ (κ ⊕ κ)}
    {z : (κ → ERing) × (κ → ERing)} :
    z ∈ C.permMap e ↔ ePermEquiv e.symm z ∈ C := by
  rw [mem_permMap_iff_exists]
  constructor
  · rintro ⟨w, hw, rfl⟩
    simp [← ePermEquiv_symm, hw]
  · intro hz
    refine ⟨ePermEquiv e.symm z, hz, ?_⟩
    rw [← ePermEquiv_symm]
    exact (ePermEquiv e).apply_symm_apply z

/-- Evaluating `ePermEquiv e w ∈ C.permMap e` reduces to `w ∈ C`. -/
theorem ePermEquiv_mem_permMap_iff {C : ECode ι} {e : (ι ⊕ ι) ≃ (κ ⊕ κ)}
    {w : (ι → ERing) × (ι → ERing)} :
    ePermEquiv e w ∈ C.permMap e ↔ w ∈ C := by
  rw [mem_permMap_iff_exists]
  exact ⟨fun ⟨w', hw', h⟩ ↦ (ePermEquiv e).injective h ▸ hw', fun hw ↦ ⟨w, hw, rfl⟩⟩

/-- The identity permutation leaves every `ECode` unchanged. -/
@[simp]
theorem permMap_refl (C : ECode ι) : C.permMap (Equiv.refl (ι ⊕ ι)) = C := by
  refine SetLike.ext fun w ↦ ?_
  simp

/-- Composition of `ECode.permMap`. -/
@[simp]
theorem permMap_trans (C : ECode ι) (e₁ : (ι ⊕ ι) ≃ (κ ⊕ κ)) (e₂ : (κ ⊕ κ) ≃ (τ ⊕ τ)) :
    (C.permMap e₁).permMap e₂ = C.permMap (e₁.trans e₂) := by
  refine SetLike.ext fun z ↦ ?_
  rw [mem_permMap, mem_permMap, mem_permMap, Equiv.symm_trans, ← ePermEquiv_trans]
  rfl

/-- Inverse property of `ECode.permMap`. -/
theorem permMap_symm_permMap (C : ECode ι) (e : (ι ⊕ ι) ≃ (κ ⊕ κ)) :
    (C.permMap e).permMap e.symm = C := by
  simp

/-- Equivalence relation form for `C.permMap e = D`. -/
theorem permMap_eq_iff {C : ECode ι} {D : ECode κ} (e : (ι ⊕ ι) ≃ (κ ⊕ κ)) :
    C.permMap e = D ↔ C = D.permMap e.symm := by
  constructor <;> rintro rfl <;> simp

/-- `ECode.permMap` preserves `⊥`. -/
@[simp]
theorem permMap_bot (e : (ι ⊕ ι) ≃ (κ ⊕ κ)) : (⊥ : ECode ι).permMap e = ⊥ := by
  refine SetLike.ext fun z ↦ ?_; simp

/-- `ECode.permMap` preserves `⊤`. -/
@[simp]
theorem permMap_top (e : (ι ⊕ ι) ≃ (κ ⊕ κ)) : (⊤ : ECode ι).permMap e = ⊤ := by
  refine SetLike.ext fun z ↦ ?_; simp

/-- Residue code of `C.permMap e`. -/
@[simp]
theorem permMap_resCode (C : ECode ι) (e : (ι ⊕ ι) ≃ (κ ⊕ κ)) :
    (C.permMap e).resCode = C.resCode.map (sympPermMap (ZMod 2) e).toLinearMap := by
  ext u
  rw [mem_resCode, Submodule.mem_map]
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨w, hw, rfl⟩ := mem_permMap_iff_exists.mp hz
    exact ⟨piWord w, mem_resCode.mpr ⟨w, hw, rfl⟩, (piWord_ePermEquiv e w).symm⟩
  · rintro ⟨u', hu', rfl⟩
    obtain ⟨w, hw, rfl⟩ := mem_resCode.mp hu'
    exact ⟨ePermEquiv e w, ePermEquiv_mem_permMap_iff.mpr hw, piWord_ePermEquiv e w⟩

/-- For `ι = κ`, residue code of `C.permMap e` via `CodingTheory.sympPermEquiv`. -/
theorem permMap_resCode_self (C : ECode ι) (e : (ι ⊕ ι) ≃ (ι ⊕ ι)) :
    (C.permMap e).resCode = C.resCode.map (CodingTheory.sympPermEquiv (ZMod 2) e).toLinearMap := by
  rw [permMap_resCode, sympPermMap_self]

/-- Torsion code of `C.permMap e`. -/
@[simp]
theorem permMap_torCode (C : ECode ι) (e : (ι ⊕ ι) ≃ (κ ⊕ κ)) :
    (C.permMap e).torCode = C.torCode.map (sympPermMap (ZMod 2) e).toLinearMap := by
  ext v
  rw [mem_torCode, Submodule.mem_map, mem_permMap]
  constructor
  · intro hv
    refine ⟨sympPermMap (ZMod 2) e.symm v, ?_, ?_⟩
    · rw [mem_torCode]
      simpa [ePermEquiv_f2WordToE] using hv
    · change sympPermMap (ZMod 2) e (sympPermMap (ZMod 2) e.symm v) = v
      rw [← sympPermMap_symm e]
      exact (sympPermMap (ZMod 2) e).apply_symm_apply v
  · rintro ⟨v', hv', rfl⟩
    rw [mem_torCode] at hv'
    have hsymm : sympPermMap (ZMod 2) e.symm (sympPermMap (ZMod 2) e v') = v' := by
      rw [← sympPermMap_symm]
      exact (sympPermMap (ZMod 2) e).symm_apply_apply v'
    rw [ePermEquiv_f2WordToE]
    change f2WordToE ERing.zeta (sympPermMap (ZMod 2) e.symm (sympPermMap (ZMod 2) e v')) ∈ C
    rw [hsymm]
    exact hv'

/-- For `ι = κ`, torsion code of `C.permMap e` via `CodingTheory.sympPermEquiv`. -/
theorem permMap_torCode_self (C : ECode ι) (e : (ι ⊕ ι) ≃ (ι ⊕ ι)) :
    (C.permMap e).torCode = C.torCode.map (CodingTheory.sympPermEquiv (ZMod 2) e).toLinearMap := by
  rw [permMap_torCode, sympPermMap_self]

/-- Freeness is invariant under coordinate permutations. -/
@[simp]
theorem isFree_permMap_iff (C : ECode ι) (e : (ι ⊕ ι) ≃ (κ ⊕ κ)) :
    (C.permMap e).IsFree ↔ C.IsFree := by
  rw [isFree_def, isFree_def, permMap_resCode, permMap_torCode]
  exact ⟨fun h ↦ Submodule.map_injective_of_injective (sympPermMap (ZMod 2) e).injective h,
    fun h ↦ by rw [h]⟩

/-- A free `ECode` remains free after a coordinate permutation. -/
theorem IsFree.permMap {C : ECode ι} (hC : C.IsFree) (e : (ι ⊕ ι) ≃ (κ ⊕ κ)) :
    (C.permMap e).IsFree :=
  (isFree_permMap_iff C e).mpr hC

/-- Coordinate permutations preserve `eSpan` of sets. -/
theorem permMap_eSpan (e : (ι ⊕ ι) ≃ (κ ⊕ κ)) (S : Set ((ι → ERing) × (ι → ERing))) :
    (eSpan S).permMap e = eSpan ((ePermEquiv e) '' S) := by
  refine le_antisymm ?_ ?_
  · intro z hz
    rw [mem_permMap] at hz
    have hsub : eSpan S ≤ (eSpan ((ePermEquiv e) '' S)).permMap e.symm := by
      rw [eSpan_le]
      intro w hw
      rw [SetLike.mem_coe, mem_permMap, Equiv.symm_symm]
      exact subset_eSpan _ ⟨w, hw, rfl⟩
    have hz' := hsub hz
    rw [mem_permMap, Equiv.symm_symm, ← ePermEquiv_symm, (ePermEquiv e).apply_symm_apply] at hz'
    exact hz'
  · rw [eSpan_le]
    rintro _ ⟨w, hw, rfl⟩
    rw [SetLike.mem_coe, ePermEquiv_mem_permMap_iff]
    exact subset_eSpan S hw

/-- Coordinate permutations preserve code rank `eRank`. -/
@[simp]
theorem eRank_permMap (C : ECode ι) (e : (ι ⊕ ι) ≃ (κ ⊕ κ)) :
    (C.permMap e).eRank = C.eRank := by
  classical
  have heq : ∀ n : ℕ,
      (∃ S : Finset ((ι → ERing) × (ι → ERing)), S.card = n ∧ eSpan (S : Set _) = C) ↔
        ∃ T : Finset ((κ → ERing) × (κ → ERing)),
          T.card = n ∧ eSpan (T : Set _) = C.permMap e := by
    intro n
    constructor
    · rintro ⟨S, hcard, hspan⟩
      refine ⟨S.image (ePermEquiv e), ?_, ?_⟩
      · rw [Finset.card_image_of_injective S (ePermEquiv e).injective, hcard]
      · rw [Finset.coe_image, ← permMap_eSpan, hspan]
    · rintro ⟨T, hcard, hspan⟩
      refine ⟨T.image (ePermEquiv e.symm), ?_, ?_⟩
      · rw [Finset.card_image_of_injective T (ePermEquiv e.symm).injective, hcard]
      · rw [Finset.coe_image, ← permMap_eSpan, hspan, permMap_symm_permMap]
  rw [eRank_def, eRank_def]
  congr 1
  ext n
  exact (heq n).symm

/-- `ECode.permMap` acts on generator matrices by column permutation `e.symm`. -/
theorem permMap_generatedBy {ρ : Type*} (G : Matrix ρ (ι ⊕ ι) ERing)
    (e : (ι ⊕ ι) ≃ (κ ⊕ κ)) :
    (generatedBy G).permMap e = generatedBy (G.submatrix id e.symm) := by
  rw [generatedBy_def, generatedBy_def, permMap_eSpan]
  congr 1
  ext z
  simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
  refine exists_congr fun r ↦ ?_
  have hrow : ePermEquiv e (fun i ↦ G r (.inl i), fun i ↦ G r (.inr i)) =
      (fun i ↦ G.submatrix id e.symm r (.inl i),
        fun i ↦ G.submatrix id e.symm r (.inr i)) := by
    refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;>
      simp only [ePermEquiv_fst, ePermEquiv_snd, Matrix.submatrix_apply, id_eq] <;>
      cases e.symm _ <;> rfl
  rw [hrow]

/-- For `ι = κ`, `ECode.permMap` acts on a `κ`-lifted matrix `kappaLiftMatrix G₀` by right
multiplication with the permutation matrix `e.permMatrix (ZMod 2)`. -/
theorem permMap_generatedBy_kappaLiftMatrix [Fintype ι] [DecidableEq ι] {ρ : Type*}
    (G₀ : Matrix ρ (ι ⊕ ι) (ZMod 2)) (e : Equiv.Perm (ι ⊕ ι)) :
    (generatedBy (kappaLiftMatrix G₀)).permMap e =
      generatedBy (kappaLiftMatrix (G₀ * e.permMatrix (ZMod 2))) := by
  rw [permMap_generatedBy]
  congr 1
  refine Matrix.ext fun r c ↦ ?_
  have hrow : (G₀ * e.permMatrix (ZMod 2)) r c = G₀ r (e.symm c) := by
    change (G₀.row r ᵥ* e.permMatrix (ZMod 2)) c = _
    rw [Matrix.vecMul_permMatrix]
    rfl
  simp only [Matrix.submatrix_apply, id_eq, kappaLiftMatrix_apply, hrow]

/-- Symplectic permutations (commuting with `Sum.swap`) preserve `eSympMinDist`. -/
theorem eSympMinDist_permMap_of_comm_swap [Fintype ι] [Fintype κ] (C : ECode ι)
    {e : (ι ⊕ ι) ≃ (κ ⊕ κ)} (he : ∀ x, e (Sum.swap x) = Sum.swap (e x)) :
    (C.permMap e).eSympMinDist = C.eSympMinDist := by
  rw [eSympMinDist_def, eSympMinDist_def]
  congr 1
  ext d
  constructor
  · rintro ⟨z, hz, hz0, rfl⟩
    refine ⟨ePermEquiv e.symm z, mem_permMap.mp hz, fun h0 ↦ hz0 ?_, ?_⟩
    · have h1 := congrArg (ePermEquiv e) h0
      rw [map_zero, ← ePermEquiv_symm, (ePermEquiv e).apply_symm_apply] at h1
      exact h1
    · have he_symm : ∀ y, e.symm (Sum.swap y) = Sum.swap (e.symm y) := fun y ↦
        e.injective (by simp [he])
      exact eSympWeight_ePermEquiv_of_comm_swap he_symm z
  · rintro ⟨w, hw, hw0, rfl⟩
    refine ⟨ePermEquiv e w, ePermEquiv_mem_permMap_iff.mpr hw,
      fun h0 ↦ hw0 ((ePermEquiv e).injective (h0.trans (ePermEquiv e).map_zero.symm)), ?_⟩
    exact eSympWeight_ePermEquiv_of_comm_swap he w

/-- Two `E`-linear codes `C : ECode ι` and `D : ECode κ` are *permutation-equivalent*
(`defn` at line 1012) if `D = C.permMap e` for some coordinate bijection
`e : (ι ⊕ ι) ≃ (κ ⊕ κ)`. -/
def IsPermEquiv (C : ECode ι) (D : ECode κ) : Prop :=
  ∃ e : (ι ⊕ ι) ≃ (κ ⊕ κ), D = C.permMap e

/-- Definitional unfolding of `ECode.IsPermEquiv`. -/
theorem isPermEquiv_def (C : ECode ι) (D : ECode κ) :
    C.IsPermEquiv D ↔ ∃ e : (ι ⊕ ι) ≃ (κ ⊕ κ), D = C.permMap e := by
  rfl

/-- Reflexivity of `ECode.IsPermEquiv`. -/
theorem IsPermEquiv.refl (C : ECode ι) : C.IsPermEquiv C :=
  ⟨Equiv.refl (ι ⊕ ι), (C.permMap_refl).symm⟩

/-- Symmetry of `ECode.IsPermEquiv`. -/
theorem IsPermEquiv.symm {C : ECode ι} {D : ECode κ} (h : C.IsPermEquiv D) :
    D.IsPermEquiv C := by
  obtain ⟨e, rfl⟩ := h
  exact ⟨e.symm, (C.permMap_symm_permMap e).symm⟩

/-- Transitivity of `ECode.IsPermEquiv`. -/
theorem IsPermEquiv.trans {C : ECode ι} {D : ECode κ} {F : ECode τ}
    (h₁ : C.IsPermEquiv D) (h₂ : D.IsPermEquiv F) : C.IsPermEquiv F := by
  obtain ⟨e₁, rfl⟩ := h₁
  obtain ⟨e₂, rfl⟩ := h₂
  exact ⟨e₁.trans e₂, C.permMap_trans e₁ e₂⟩

/-- Permutation equivalence preserves freeness. -/
theorem IsPermEquiv.isFree_iff {C : ECode ι} {D : ECode κ} (h : C.IsPermEquiv D) :
    C.IsFree ↔ D.IsFree := by
  obtain ⟨e, rfl⟩ := h
  exact (isFree_permMap_iff C e).symm

/-- Permutation equivalence preserves rank `eRank`. -/
theorem IsPermEquiv.eRank_eq {C : ECode ι} {D : ECode κ} (h : C.IsPermEquiv D) :
    C.eRank = D.eRank := by
  obtain ⟨e, rfl⟩ := h
  exact (eRank_permMap C e).symm

/-- Permutation equivalence on equal coordinate index types in terms of `Equiv.Perm (ι ⊕ ι)`. -/
theorem isPermEquiv_iff_exists_perm {C D : ECode ι} :
    C.IsPermEquiv D ↔ ∃ e : Equiv.Perm (ι ⊕ ι), D = C.permMap e := by
  rfl

/-- For `κ`-lifted generator matrices of equal length, permutation equivalence means
`D = generatedBy (kappaLiftMatrix (G₀ * e.permMatrix (ZMod 2)))`. -/
theorem isPermEquiv_generatedBy_kappaLiftMatrix_iff [Fintype ι] [DecidableEq ι] {ρ : Type*}
    (G₀ : Matrix ρ (ι ⊕ ι) (ZMod 2)) (D : ECode ι) :
    (generatedBy (kappaLiftMatrix G₀)).IsPermEquiv D ↔
      ∃ e : Equiv.Perm (ι ⊕ ι), D = generatedBy (kappaLiftMatrix (G₀ * e.permMatrix (ZMod 2))) := by
  rw [isPermEquiv_def]
  refine exists_congr fun e ↦ ?_
  rw [permMap_generatedBy_kappaLiftMatrix]

end PermMapAndEquiv

end ECode

/-! ### 3. Section 5 counterexamples and Theorem 5 (`Alah23`, Theorem 16) -/

/-- Section 5 example (lines 970–986): for `n = 2`, `w = (κ, 0 | 0, 0)`, `z = (0, κ | 0, 0)`,
and `α = Equiv.swap (.inl 1) (.inr 0)`, `⟨w, z⟩_s = 0` while `⟨α(w), α(z)⟩_s = κ ≠ 0`. -/
theorem example_eSympInner_perm_ne :
    let w : (Fin 2 → ERing) × (Fin 2 → ERing) := (![ERing.kappa, 0], ![0, 0])
    let z : (Fin 2 → ERing) × (Fin 2 → ERing) := (![0, ERing.kappa], ![0, 0])
    let α : Equiv.Perm (Fin 2 ⊕ Fin 2) := Equiv.swap (.inl 1) (.inr 0)
    eSympInner w z = 0 ∧
      ePermEquiv α w = w ∧
      ePermEquiv α z = (![0, 0], ![ERing.kappa, 0]) ∧
      eSympInner (ePermEquiv α w) (ePermEquiv α z) = ERing.kappa ∧
      eSympInner (ePermEquiv α w) (ePermEquiv α z) ≠ eSympInner w z := by
  intro w z α
  have hw0 : ePermEquiv α w = w := by
    refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;> fin_cases i <;>
      simp [ePermEquiv_fst, ePermEquiv_snd, α, Equiv.swap_apply_def, w]
  have hz0 : ePermEquiv α z = (![0, 0], ![ERing.kappa, 0]) := by
    refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;> fin_cases i <;>
      simp [ePermEquiv_fst, ePermEquiv_snd, α, Equiv.swap_apply_def, z]
  have hinner0 : eSympInner w z = 0 := by
    simp [eSympInner_def, eEuclideanInner_def, Fin.sum_univ_two, w, z]
  have hinner1 : eSympInner (ePermEquiv α w) (ePermEquiv α z) = ERing.kappa := by
    rw [hw0, hz0]
    simp [eSympInner_def, eEuclideanInner_def, Fin.sum_univ_two, w]
  refine ⟨hinner0, hw0, hz0, hinner1, ?_⟩
  rw [hinner1, hinner0]
  exact ERing.kappa_ne_zero

private theorem finSumFin2_0 :
    finSumFinEquiv (m := 2) (n := 2) (.inl 0) = (0 : Fin 4) := by decide

private theorem finSumFin2_1 :
    finSumFinEquiv (m := 2) (n := 2) (.inl 1) = (1 : Fin 4) := by decide

private theorem finSumFin2_2 :
    finSumFinEquiv (m := 2) (n := 2) (.inr 0) = (2 : Fin 4) := by decide

private theorem finSumFin2_3 :
    finSumFinEquiv (m := 2) (n := 2) (.inr 1) = (3 : Fin 4) := by decide

/-- Section 5 example (lines 992–1010): for `C` generated by `(κ, 0, 0, 0)` and
`α = Equiv.swap (.inl 1) (.inr 0)`, `(0, κ, 0, 0)` belongs to `(C.permMap α).sympDual` but
not to `C.sympDual.permMap α`, so `C.sympDual.permMap α ≠ (C.permMap α).sympDual`. -/
theorem example_sympDual_permMap_ne :
    let G : Matrix (Fin 1) (Fin 2 ⊕ Fin 2) ERing :=
      (!![ERing.kappa, 0, 0, 0] : Matrix (Fin 1) (Fin 4) ERing).submatrix id finSumFinEquiv
    let H : Matrix (Fin 3) (Fin 2 ⊕ Fin 2) ERing :=
      (!![ERing.kappa, 0, 0, 0; 0, ERing.kappa, 0, 0; 0, 0, 0, ERing.kappa] :
        Matrix (Fin 3) (Fin 4) ERing).submatrix id finSumFinEquiv
    let C := generatedBy G
    let α : Equiv.Perm (Fin 2 ⊕ Fin 2) := Equiv.swap (.inl 1) (.inr 0)
    let w₀ : (Fin 2 → ERing) × (Fin 2 → ERing) := (![0, ERing.kappa], ![0, 0])
    C.IsFree ∧
      C.eRank = 1 ∧
      C.IsSympParityCheckMatrix H ∧
      C.permMap α = C ∧
      generatedBy (H.submatrix id α.symm) = C.sympDual.permMap α ∧
      w₀ ∈ (C.permMap α).sympDual ∧
      w₀ ∉ C.sympDual.permMap α ∧
      C.sympDual.permMap α ≠ (C.permMap α).sympDual := by
  intro G H C α w₀
  let G₀ : Matrix (Fin 1) (Fin 2 ⊕ Fin 2) (ZMod 2) :=
    (!![1, 0, 0, 0] : Matrix (Fin 1) (Fin 4) (ZMod 2)).submatrix id finSumFinEquiv
  let H₀ : Matrix (Fin 3) (Fin 2 ⊕ Fin 2) (ZMod 2) :=
    (!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, 1] :
      Matrix (Fin 3) (Fin 4) (ZMod 2)).submatrix id finSumFinEquiv
  have hG : G = kappaLiftMatrix G₀ := by
    refine Matrix.ext fun r c ↦ ?_
    rcases c with j | j <;> fin_cases r <;> fin_cases j <;>
      simp [G, G₀, finSumFin2_0, finSumFin2_1, finSumFin2_2, finSumFin2_3]
  have hH : H = kappaLiftMatrix H₀ := by
    refine Matrix.ext fun r c ↦ ?_
    rcases c with j | j <;> fin_cases r <;> fin_cases j <;>
      simp [H, H₀, finSumFin2_0, finSumFin2_1, finSumFin2_2, finSumFin2_3]
  have hC : C = generatedBy (kappaLiftMatrix G₀) := by dsimp [C]; rw [hG]
  have hCfree : C.IsFree := by rw [hC]; exact isFree_generatedBy_kappaLiftMatrix G₀
  have hG₀_li : LinearIndependent (ZMod 2) G₀.row := by
    rw [Fintype.linearIndependent_iff]
    intro a ha r
    fin_cases r
    simpa [G₀, Matrix.row_apply, finSumFin2_0] using congrFun ha (.inl 0)
  have hCrank : C.eRank = 1 := by
    rw [hC, eRank_generatedBy_kappaLiftMatrix, hG₀_li.rank_matrix, Fintype.card_fin]
  have hmemG₀ : ∀ u : (Fin 2 → ZMod 2) × (Fin 2 → ZMod 2),
      u ∈ C.resCode ↔ u.1 1 = 0 ∧ u.2 0 = 0 ∧ u.2 1 = 0 := by
    intro u
    rw [hC, generatedBy_kappaLiftMatrix_resCode]
    change CodingTheory.sumProdEquiv (ZMod 2) (Fin 2) u ∈ G₀.generatedBy ↔ _
    rw [Matrix.mem_generatedBy_iff]
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨by simpa [Matrix.vecMul_eq_sum, G₀, finSumFin2_1] using (congrFun ha (.inl 1)).symm,
        by simpa [Matrix.vecMul_eq_sum, G₀, finSumFin2_2] using (congrFun ha (.inr 0)).symm,
        by simpa [Matrix.vecMul_eq_sum, G₀, finSumFin2_3] using (congrFun ha (.inr 1)).symm⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨![u.1 0], ?_⟩
      ext (j | j) <;> fin_cases j <;>
        simp [Matrix.vecMul_eq_sum, G₀, finSumFin2_0, finSumFin2_1, finSumFin2_2,
          finSumFin2_3, h1, h2, h3]
  have hmemH₀ : ∀ u : (Fin 2 → ZMod 2) × (Fin 2 → ZMod 2),
      u ∈ H₀.generatedBy.comap (CodingTheory.sumProdEquiv (ZMod 2) (Fin 2)).toLinearMap ↔
        u.2 0 = 0 := by
    intro u
    change CodingTheory.sumProdEquiv (ZMod 2) (Fin 2) u ∈ H₀.generatedBy ↔ _
    rw [Matrix.mem_generatedBy_iff]
    constructor
    · rintro ⟨a, ha⟩
      simpa [Matrix.vecMul_eq_sum, Fin.sum_univ_three, H₀, finSumFin2_2] using
        (congrFun ha (.inr 0)).symm
    · intro h20
      refine ⟨![u.1 0, u.1 1, u.2 1], ?_⟩
      ext (j | j) <;> fin_cases j <;>
        simp [Matrix.vecMul_eq_sum, Fin.sum_univ_three, H₀, finSumFin2_0, finSumFin2_1,
          finSumFin2_2, finSumFin2_3, h20]
  have hdualRes : TauCeti.symplecticDual C.resCode =
      H₀.generatedBy.comap (CodingTheory.sumProdEquiv (ZMod 2) (Fin 2)).toLinearMap := by
    ext u
    rw [TauCeti.mem_symplecticDual, hmemH₀]
    constructor
    · intro h
      have h1 := h (![1, 0], ![0, 0]) ((hmemG₀ _).mpr ⟨rfl, rfl, rfl⟩)
      simpa [TauCeti.symplecticForm_apply, dotProduct, Fin.sum_univ_two] using h1
    · rintro hu20 v hv
      obtain ⟨hv11, hv20, hv21⟩ := (hmemG₀ v).mp hv
      simp [TauCeti.symplecticForm_apply, dotProduct, Fin.sum_univ_two, hu20, hv11, hv20, hv21]
  have hPCM : C.IsSympParityCheckMatrix H := by
    rw [hH]
    refine hCfree.isSympParityCheckMatrix_kappaLiftMatrix ?_
    rw [isBinSympParityCheckMatrix_def, hdualRes]
    exact Submodule.map_comap_eq_of_surjective
      (CodingTheory.sumProdEquiv (ZMod 2) (Fin 2)).surjective _
  have hCperm : C.permMap α = C := by
    have hGsub : G.submatrix id α.symm = G := by
      refine Matrix.ext fun r c ↦ ?_
      rcases c with j | j <;> fin_cases r <;> fin_cases j <;>
        simp [G, α, Equiv.swap_apply_def, finSumFin2_0, finSumFin2_1, finSumFin2_2, finSumFin2_3]
    change (generatedBy G).permMap α = generatedBy G
    rw [ECode.permMap_generatedBy, hGsub]
  have hHperm : generatedBy (H.submatrix id α.symm) = C.sympDual.permMap α := by
    rw [← ECode.permMap_generatedBy, (ECode.isSympParityCheckMatrix_iff C H).mp hPCM]
  have hw0_mem : w₀ ∈ (C.permMap α).sympDual := by
    rw [hCperm, ECode.mem_sympDual_iff_piWord_torWord,
      ← (ECode.isFree_def C).mp hCfree, hdualRes, hmemH₀, hmemH₀]
    exact ⟨by simp [w₀], by simp [w₀]⟩
  have hw0_not_mem : w₀ ∉ C.sympDual.permMap α := by
    rw [ECode.mem_permMap, ECode.mem_sympDual_iff_piWord_torWord,
      ← (ECode.isFree_def C).mp hCfree, hdualRes, hmemH₀]
    rintro ⟨hpi, _⟩
    have h1 : (1 : ZMod 2) = 0 := by
      simp [w₀, α] at hpi
    exact one_ne_zero h1
  have hneq : C.sympDual.permMap α ≠ (C.permMap α).sympDual := fun heq ↦
    hw0_not_mem (heq ▸ hw0_mem)
  exact ⟨hCfree, hCrank, hPCM, hCperm, hHperm, hw0_mem, hw0_not_mem, hneq⟩

/-- **Theorem 5** (`Thm5`, Alahmadi, Melaibari, and Solé 2023, Theorem 16; lines 1017–1019):
two free `E`-linear codes are permutation-equivalent if and only if their binary residue codes
are permutation-equivalent. -/
theorem thm5_isPermEquiv_iff_resCode {ι κ : Type*} {C : ECode ι} {D : ECode κ}
    (hC : C.IsFree) (hD : D.IsFree) :
    C.IsPermEquiv D ↔
      TauCeti.IsPermutationEquivalent
        (C.resCode.map (CodingTheory.sumProdEquiv (ZMod 2) ι).toLinearMap)
        (D.resCode.map (CodingTheory.sumProdEquiv (ZMod 2) κ).toLinearMap) := by
  rw [ECode.isPermEquiv_def, TauCeti.isPermutationEquivalent_iff]
  refine exists_congr fun e ↦ ?_
  have hcomp :
      (C.resCode.map (CodingTheory.sumProdEquiv (ZMod 2) ι).toLinearMap).map
          (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e.symm).toLinearMap =
        ((C.permMap e).resCode).map (CodingTheory.sumProdEquiv (ZMod 2) κ).toLinearMap := by
    rw [ECode.permMap_resCode, ← Submodule.map_comp, ← Submodule.map_comp]
    congr 1
    apply LinearMap.ext
    intro u
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [sumProdEquiv_sympPermMap]
    rfl
  constructor
  · rintro rfl
    exact hcomp
  · intro hmap
    rw [hcomp] at hmap
    have hres : (C.permMap e).resCode = D.resCode :=
      Submodule.map_injective_of_injective (CodingTheory.sumProdEquiv (ZMod 2) κ).injective hmap
    have htor : (C.permMap e).torCode = D.torCode := by
      rw [← (ECode.isFree_def (C.permMap e)).mp (hC.permMap e), hres, (ECode.isFree_def D).mp hD]
    exact ((ECode.ext_resCode_torCode).mpr ⟨hres, htor⟩).symm

/-- Direct residue-submodule form of `Thm5` without `CodingTheory.sumProdEquiv` transport. -/
theorem thm5_isPermEquiv_iff_resCode_map {ι κ : Type*} {C : ECode ι} {D : ECode κ}
    (hC : C.IsFree) (hD : D.IsFree) :
    C.IsPermEquiv D ↔
      ∃ e : (ι ⊕ ι) ≃ (κ ⊕ κ), D.resCode = C.resCode.map (sympPermMap (ZMod 2) e).toLinearMap := by
  rw [ECode.isPermEquiv_def]
  refine exists_congr fun e ↦ ?_
  constructor
  · rintro rfl
    exact C.permMap_resCode e
  · intro hres
    rw [ECode.ext_resCode_torCode]
    refine ⟨hres.trans (C.permMap_resCode e).symm, ?_⟩
    rw [← (ECode.isFree_def D).mp hD, ← (ECode.isFree_def (C.permMap e)).mp (hC.permMap e),
      hres, C.permMap_resCode e]

/-! ### 4. Symplectic hull-rank invariance and hull-variation example -/

/-- A permutation matrix `P = e.permMatrix (ZMod 2)` satisfies `P * Ω * Pᵀ = Ω` if and only if
`e` commutes with the block swap `Sum.swap`. -/
theorem permMatrix_conj_fromBlocks_iff_comm_swap {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : Equiv.Perm (ι ⊕ ι)) :
    e.permMatrix (ZMod 2) * Matrix.fromBlocks (0 : Matrix ι ι (ZMod 2)) 1 1 0 *
        (e.permMatrix (ZMod 2))ᵀ =
      Matrix.fromBlocks (0 : Matrix ι ι (ZMod 2)) 1 1 0 ↔
      ∀ x : ι ⊕ ι, e (Sum.swap x) = Sum.swap (e x) := by
  rw [← CodingTheory.J_transpose_eq_fromBlocks_of_charTwo,
    ← CodingTheory.symplecticForm_sympPermEquiv_iff_permMatrix]
  constructor
  · intro h x
    by_contra hne
    let u : (ι → ZMod 2) × (ι → ZMod 2) :=
      (CodingTheory.sumProdEquiv (ZMod 2) ι).symm (Pi.single (e x) 1)
    let v : (ι → ZMod 2) × (ι → ZMod 2) :=
      (CodingTheory.sumProdEquiv (ZMod 2) ι).symm (Pi.single (e (Sum.swap x)) 1)
    have hω_apply : ∀ a b : ι ⊕ ι,
        (Matrix.fromBlocks (0 : Matrix ι ι (ZMod 2)) 1 1 0) a b =
          if b = Sum.swap a then 1 else 0 := fun a b ↦ by
      cases a <;> cases b <;> simp [Matrix.one_apply, eq_comm]
    have hpair_single : ∀ a b : ι ⊕ ι,
        TauCeti.symplecticForm
            ((CodingTheory.sumProdEquiv (ZMod 2) ι).symm (Pi.single a 1))
            ((CodingTheory.sumProdEquiv (ZMod 2) ι).symm (Pi.single b 1)) =
          if b = Sum.swap a then (1 : ZMod 2) else 0 := fun a b ↦ by
      rw [CodingTheory.symplecticForm_eq_dotProduct_mulVec, LinearEquiv.apply_symm_apply,
        LinearEquiv.apply_symm_apply, CodingTheory.J_transpose_eq_fromBlocks_of_charTwo,
        single_dotProduct, one_mul, Matrix.mulVec_single, MulOpposite.op_one, one_smul,
        Matrix.col_apply, hω_apply]
    have hL_zero : TauCeti.symplecticForm u v = 0 := by
      dsimp only [u, v]
      rw [hpair_single, ite_eq_right_iff]
      exact fun heq ↦ False.elim (hne heq)
    have hperm_single : ∀ y : ι ⊕ ι,
        CodingTheory.sympPermEquiv (ZMod 2) e
            ((CodingTheory.sumProdEquiv (ZMod 2) ι).symm (Pi.single y 1)) =
          (CodingTheory.sumProdEquiv (ZMod 2) ι).symm (Pi.single (e y) 1) := fun y ↦ by
      apply (CodingTheory.sumProdEquiv (ZMod 2) ι).injective
      rw [CodingTheory.sumProdEquiv_sympPermEquiv, LinearEquiv.apply_symm_apply,
        LinearEquiv.apply_symm_apply]
      ext z
      simp only [Function.comp_apply, Pi.single_apply]
      by_cases hz : z = e y
      · subst hz; simp
      · have hz' : e.symm z ≠ y := fun heq ↦ hz (by rw [← heq, Equiv.apply_symm_apply])
        simp [hz, hz']
    have hR := h
      ((CodingTheory.sumProdEquiv (ZMod 2) ι).symm (Pi.single x 1))
      ((CodingTheory.sumProdEquiv (ZMod 2) ι).symm (Pi.single (Sum.swap x) 1))
    rw [hperm_single x, hperm_single (Sum.swap x)] at hR
    change TauCeti.symplecticForm u v = _ at hR
    rw [hL_zero, hpair_single] at hR
    simp at hR
  · intro he u v
    have he' : ∀ x : ι ⊕ ι, e.symm (Sum.swap x) = Sum.swap (e.symm x) := fun x ↦
      e.injective (by simp [he])
    rw [CodingTheory.symplecticForm_eq_dotProduct_mulVec,
      CodingTheory.symplecticForm_eq_dotProduct_mulVec, CodingTheory.sumProdEquiv_sympPermEquiv,
      CodingTheory.sumProdEquiv_sympPermEquiv,
      CodingTheory.J_transpose_eq_fromBlocks_of_charTwo]
    have hswap_mulVec : ∀ w : ι ⊕ ι → ZMod 2,
        Matrix.fromBlocks (0 : Matrix ι ι (ZMod 2)) 1 1 0 *ᵥ w = w ∘ Sum.swap := fun w ↦ by
      ext (i | i) <;> simp [Matrix.fromBlocks_mulVec]
    rw [hswap_mulVec, hswap_mulVec]
    calc
      (CodingTheory.sumProdEquiv (ZMod 2) ι u ∘ e.symm) ⬝ᵥ
          ((CodingTheory.sumProdEquiv (ZMod 2) ι v ∘ e.symm) ∘ Sum.swap)
          = ∑ x : ι ⊕ ι, CodingTheory.sumProdEquiv (ZMod 2) ι u (e.symm x) *
              CodingTheory.sumProdEquiv (ZMod 2) ι v (Sum.swap (e.symm x)) := by
            simp only [dotProduct, Function.comp_apply, he']
      _ = ∑ y : ι ⊕ ι, CodingTheory.sumProdEquiv (ZMod 2) ι u y *
            CodingTheory.sumProdEquiv (ZMod 2) ι v (Sum.swap y) :=
          Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl

/-- **Symplectic hull-rank invariance** (Section 5, Theorem at line 1023): if `C` and `D` are
free `E`-linear codes with `D = C.permMap e` and `P := e.permMatrix (ZMod 2)` satisfies
`P * Ω_{2n} * Pᵀ = Ω_{2n}`, then `C` and `D` have the same symplectic hull-rank. -/
theorem eRank_sympHull_eq_of_permMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C D : ECode ι} (hC : C.IsFree) {e : Equiv.Perm (ι ⊕ ι)} (hD : D = C.permMap e)
    (hP : e.permMatrix (ZMod 2) * Matrix.fromBlocks (0 : Matrix ι ι (ZMod 2)) 1 1 0 *
        (e.permMatrix (ZMod 2))ᵀ =
      Matrix.fromBlocks (0 : Matrix ι ι (ZMod 2)) 1 1 0) :
    C.sympHull.eRank = D.sympHull.eRank := by
  have hDfree : D.IsFree := hD ▸ hC.permMap e
  have hP' : e.permMatrix (ZMod 2) * (Matrix.J ι (ZMod 2))ᵀ * (e.permMatrix (ZMod 2))ᵀ =
      (Matrix.J ι (ZMod 2))ᵀ := by
    rwa [CodingTheory.J_transpose_eq_fromBlocks_of_charTwo]
  rw [hC.eRank_sympHull_eq_finrank_symplecticHull,
    hDfree.eRank_sympHull_eq_finrank_symplecticHull, hD, ECode.permMap_resCode_self]
  exact (CodingTheory.finrank_symplecticHull_map_sympPermEquiv_of_permMatrix hP' C.resCode).symm

/-- Equivalent `(Matrix.J ι (ZMod 2))ᵀ` form of symplectic hull-rank invariance under
permutation equivalence. -/
theorem eRank_sympHull_eq_of_permMatrix_J {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C D : ECode ι} (hC : C.IsFree) {e : Equiv.Perm (ι ⊕ ι)} (hD : D = C.permMap e)
    (hP : e.permMatrix (ZMod 2) * (Matrix.J ι (ZMod 2))ᵀ * (e.permMatrix (ZMod 2))ᵀ =
      (Matrix.J ι (ZMod 2))ᵀ) :
    C.sympHull.eRank = D.sympHull.eRank := by
  rw [CodingTheory.J_transpose_eq_fromBlocks_of_charTwo] at hP
  exact eRank_sympHull_eq_of_permMatrix hC hD hP

/-- Section 5 example (lines 1039–1076): two permutation-equivalent `[4, 2]` free `E`-linear
codes `C` and `D = C.permMap e` with `P * Ω₄ * Pᵀ ≠ Ω₄`, where `C = C.sympDual` has
symplectic hull-rank `2` while `D` is symplectic LCD with symplectic hull-rank `0`. -/
theorem example_hull_variation :
    let G : Matrix (Fin 2) (Fin 2 ⊕ Fin 2) ERing :=
      (!![ERing.kappa, 0, 0, 0; 0, ERing.kappa, 0, 0] :
        Matrix (Fin 2) (Fin 4) ERing).submatrix id finSumFinEquiv
    let G' : Matrix (Fin 2) (Fin 2 ⊕ Fin 2) ERing :=
      (!![ERing.kappa, 0, 0, 0; 0, 0, ERing.kappa, 0] :
        Matrix (Fin 2) (Fin 4) ERing).submatrix id finSumFinEquiv
    let H' : Matrix (Fin 2) (Fin 2 ⊕ Fin 2) ERing :=
      (!![0, ERing.kappa, 0, 0; 0, 0, 0, ERing.kappa] :
        Matrix (Fin 2) (Fin 4) ERing).submatrix id finSumFinEquiv
    let C := generatedBy G
    let e : Equiv.Perm (Fin 2 ⊕ Fin 2) := Equiv.swap (.inl 1) (.inr 0)
    let D := C.permMap e
    let P := e.permMatrix (ZMod 2)
    let Ω₄ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 2) :=
      Matrix.fromBlocks 0 1 1 0
    C.IsFree ∧
      C = C.sympDual ∧
      C.sympHull = C ∧
      C.sympHull.eRank = 2 ∧
      D = generatedBy G' ∧
      D.IsFree ∧
      D.IsSympParityCheckMatrix H' ∧
      D.sympHull = ⊥ ∧
      D.sympHull.eRank = 0 ∧
      C.IsPermEquiv D ∧
      C.sympHull.eRank ≠ D.sympHull.eRank ∧
      P * Ω₄ * Pᵀ ≠ Ω₄ ∧
      P.submatrix finSumFinEquiv.symm finSumFinEquiv.symm =
        (!![1, 0, 0, 0; 0, 0, 1, 0; 0, 1, 0, 0; 0, 0, 0, 1] : Matrix (Fin 4) (Fin 4) (ZMod 2)) ∧
      (P * Ω₄ * Pᵀ).submatrix finSumFinEquiv.symm finSumFinEquiv.symm =
        (!![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0] :
          Matrix (Fin 4) (Fin 4) (ZMod 2)) := by
  intro G G' H' C e D P Ω₄
  let G₀ : Matrix (Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 2) :=
    (!![1, 0, 0, 0; 0, 1, 0, 0] : Matrix (Fin 2) (Fin 4) (ZMod 2)).submatrix id finSumFinEquiv
  let G₀' : Matrix (Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 2) :=
    (!![1, 0, 0, 0; 0, 0, 1, 0] : Matrix (Fin 2) (Fin 4) (ZMod 2)).submatrix id finSumFinEquiv
  let H₀' : Matrix (Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 2) :=
    (!![0, 1, 0, 0; 0, 0, 0, 1] : Matrix (Fin 2) (Fin 4) (ZMod 2)).submatrix id finSumFinEquiv
  have hG : G = kappaLiftMatrix G₀ := by
    refine Matrix.ext fun r c ↦ ?_
    rcases c with j | j <;> fin_cases r <;> fin_cases j <;>
      simp [G, G₀, finSumFin2_0, finSumFin2_1, finSumFin2_2, finSumFin2_3]
  have hG' : G' = kappaLiftMatrix G₀' := by
    refine Matrix.ext fun r c ↦ ?_
    rcases c with j | j <;> fin_cases r <;> fin_cases j <;>
      simp [G', G₀', finSumFin2_0, finSumFin2_1, finSumFin2_2, finSumFin2_3]
  have hH' : H' = kappaLiftMatrix H₀' := by
    refine Matrix.ext fun r c ↦ ?_
    rcases c with j | j <;> fin_cases r <;> fin_cases j <;>
      simp [H', H₀', finSumFin2_0, finSumFin2_1, finSumFin2_2, finSumFin2_3]
  have hC : C = generatedBy (kappaLiftMatrix G₀) := by dsimp [C]; rw [hG]
  have hCfree : C.IsFree := by rw [hC]; exact isFree_generatedBy_kappaLiftMatrix G₀
  have hG₀_li : LinearIndependent (ZMod 2) G₀.row := by
    rw [Fintype.linearIndependent_iff]
    intro a ha r
    fin_cases r
    · simpa [G₀, Matrix.row_apply, finSumFin2_0] using congrFun ha (.inl 0)
    · simpa [G₀, Matrix.row_apply, finSumFin2_1] using congrFun ha (.inl 1)
  have hCrank : C.eRank = 2 := by
    rw [hC, eRank_generatedBy_kappaLiftMatrix, hG₀_li.rank_matrix, Fintype.card_fin]
  have hmemC : ∀ u : (Fin 2 → ZMod 2) × (Fin 2 → ZMod 2),
      u ∈ C.resCode ↔ u.2 0 = 0 ∧ u.2 1 = 0 := by
    intro u
    rw [hC, generatedBy_kappaLiftMatrix_resCode]
    change CodingTheory.sumProdEquiv (ZMod 2) (Fin 2) u ∈ G₀.generatedBy ↔ _
    rw [Matrix.mem_generatedBy_iff]
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨by simpa [Matrix.vecMul_eq_sum, Fin.sum_univ_two, G₀, finSumFin2_2] using
          (congrFun ha (.inr 0)).symm,
        by simpa [Matrix.vecMul_eq_sum, Fin.sum_univ_two, G₀, finSumFin2_3] using
          (congrFun ha (.inr 1)).symm⟩
    · rintro ⟨h0, h1⟩
      refine ⟨![u.1 0, u.1 1], ?_⟩
      ext (j | j) <;> fin_cases j <;>
        simp [Matrix.vecMul_eq_sum, Fin.sum_univ_two, G₀, finSumFin2_0, finSumFin2_1,
          finSumFin2_2, finSumFin2_3, h0, h1]
  have hCdualRes : TauCeti.symplecticDual C.resCode = C.resCode := by
    ext u
    rw [TauCeti.mem_symplecticDual, hmemC]
    constructor
    · intro h
      have h1 := h (![1, 0], ![0, 0]) ((hmemC _).mpr ⟨rfl, rfl⟩)
      have h2 := h (![0, 1], ![0, 0]) ((hmemC _).mpr ⟨rfl, rfl⟩)
      simp only [TauCeti.symplecticForm_apply, dotProduct, Fin.sum_univ_two] at h1 h2
      exact ⟨by simpa using h1, by simpa using h2⟩
    · rintro ⟨hu0, hu1⟩ v hv
      obtain ⟨hv0, hv1⟩ := (hmemC v).mp hv
      simp [TauCeti.symplecticForm_apply, dotProduct, Fin.sum_univ_two, hu0, hu1, hv0, hv1]
  have hCselfDual : C = C.sympDual := by
    rw [ECode.ext_resCode_torCode, ECode.resCode_sympDual, ECode.torCode_sympDual,
      ← (ECode.isFree_def C).mp hCfree, hCdualRes]
    exact ⟨rfl, rfl⟩
  have hChull : C.sympHull = C := by
    rw [ECode.sympHull_def, ← hCselfDual, inf_idem]
  have hChullRank : C.sympHull.eRank = 2 := by rw [hChull, hCrank]
  have hGsub : G.submatrix id e.symm = G' := by
    refine Matrix.ext fun r c ↦ ?_
    rcases c with j | j <;> fin_cases r <;> fin_cases j <;>
      simp [G, G', e, Equiv.swap_apply_def, finSumFin2_0, finSumFin2_1, finSumFin2_2, finSumFin2_3]
  have hDgen : D = generatedBy G' := by
    change (generatedBy G).permMap e = generatedBy G'
    rw [ECode.permMap_generatedBy, hGsub]
  have hDfree : D.IsFree := hCfree.permMap e
  have hmemD : ∀ u : (Fin 2 → ZMod 2) × (Fin 2 → ZMod 2),
      u ∈ D.resCode ↔ u.1 1 = 0 ∧ u.2 1 = 0 := by
    intro u
    rw [hDgen, hG', generatedBy_kappaLiftMatrix_resCode]
    change CodingTheory.sumProdEquiv (ZMod 2) (Fin 2) u ∈ G₀'.generatedBy ↔ _
    rw [Matrix.mem_generatedBy_iff]
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨by simpa [Matrix.vecMul_eq_sum, Fin.sum_univ_two, G₀', finSumFin2_1] using
          (congrFun ha (.inl 1)).symm,
        by simpa [Matrix.vecMul_eq_sum, Fin.sum_univ_two, G₀', finSumFin2_3] using
          (congrFun ha (.inr 1)).symm⟩
    · rintro ⟨h1, h2⟩
      refine ⟨![u.1 0, u.2 0], ?_⟩
      ext (j | j) <;> fin_cases j <;>
        simp [Matrix.vecMul_eq_sum, Fin.sum_univ_two, G₀', finSumFin2_0, finSumFin2_1,
          finSumFin2_2, finSumFin2_3, h1, h2]
  have hmemH' : ∀ u : (Fin 2 → ZMod 2) × (Fin 2 → ZMod 2),
      u ∈ H₀'.generatedBy.comap (CodingTheory.sumProdEquiv (ZMod 2) (Fin 2)).toLinearMap ↔
        u.1 0 = 0 ∧ u.2 0 = 0 := by
    intro u
    change CodingTheory.sumProdEquiv (ZMod 2) (Fin 2) u ∈ H₀'.generatedBy ↔ _
    rw [Matrix.mem_generatedBy_iff]
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨by simpa [Matrix.vecMul_eq_sum, Fin.sum_univ_two, H₀', finSumFin2_0] using
          (congrFun ha (.inl 0)).symm,
        by simpa [Matrix.vecMul_eq_sum, Fin.sum_univ_two, H₀', finSumFin2_2] using
          (congrFun ha (.inr 0)).symm⟩
    · rintro ⟨h1, h2⟩
      refine ⟨![u.1 1, u.2 1], ?_⟩
      ext (j | j) <;> fin_cases j <;>
        simp [Matrix.vecMul_eq_sum, Fin.sum_univ_two, H₀', finSumFin2_0, finSumFin2_1,
          finSumFin2_2, finSumFin2_3, h1, h2]
  have hDdual : TauCeti.symplecticDual D.resCode =
      H₀'.generatedBy.comap (CodingTheory.sumProdEquiv (ZMod 2) (Fin 2)).toLinearMap := by
    ext u
    rw [TauCeti.mem_symplecticDual, hmemH']
    constructor
    · intro h
      have h1 := h (![1, 0], ![0, 0]) ((hmemD _).mpr ⟨rfl, rfl⟩)
      have h2 := h (![0, 0], ![1, 0]) ((hmemD _).mpr ⟨rfl, rfl⟩)
      simp only [TauCeti.symplecticForm_apply, dotProduct, Fin.sum_univ_two] at h1 h2
      exact ⟨by simpa using h2, by simpa using h1⟩
    · rintro ⟨hu1, hu2⟩ v hv
      obtain ⟨hv1, hv2⟩ := (hmemD v).mp hv
      simp [TauCeti.symplecticForm_apply, dotProduct, Fin.sum_univ_two, hu1, hu2, hv1, hv2]
  have hDpcm : D.IsSympParityCheckMatrix H' := by
    rw [hH']
    refine hDfree.isSympParityCheckMatrix_kappaLiftMatrix ?_
    rw [isBinSympParityCheckMatrix_def, hDdual]
    exact Submodule.map_comap_eq_of_surjective
      (CodingTheory.sumProdEquiv (ZMod 2) (Fin 2)).surjective _
  have hDhull : D.sympHull = ⊥ := by
    rw [ECode.ext_resCode_torCode, hDfree.resCode_sympHull_eq, hDfree.torCode_sympHull_eq,
      ← (ECode.isFree_def D).mp hDfree, ECode.resCode_bot, ECode.torCode_bot,
      TauCeti.symplecticHull_def, hDdual]
    have hbot : D.resCode ⊓
        H₀'.generatedBy.comap (CodingTheory.sumProdEquiv (ZMod 2) (Fin 2)).toLinearMap = ⊥ := by
      ext u
      rw [Submodule.mem_inf, hmemD, hmemH', Submodule.mem_bot]
      refine ⟨fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_),
        fun h ↦ by subst h; simp⟩ <;> fin_cases i <;> simp [h1, h2, h3, h4]
    exact ⟨hbot, hbot⟩
  have hDhullRank : D.sympHull.eRank = 0 := by rw [hDhull, ECode.eRank_bot]
  have hP_sub : P.submatrix finSumFinEquiv.symm finSumFinEquiv.symm =
      (!![1, 0, 0, 0; 0, 0, 1, 0; 0, 1, 0, 0; 0, 0, 0, 1] : Matrix (Fin 4) (Fin 4) (ZMod 2)) := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  have hΩ_ne : P * Ω₄ * Pᵀ ≠ Ω₄ := by
    intro h
    have hcomm := (permMatrix_conj_fromBlocks_iff_comm_swap e).mp h (.inl 0)
    have h1 : e (Sum.swap (.inl 0)) = Sum.inl 1 := by decide
    have h2 : Sum.swap (e (.inl 0)) = Sum.inr 0 := by decide
    rw [h1, h2] at hcomm
    cases hcomm
  have hPΩP_sub : (P * Ω₄ * Pᵀ).submatrix finSumFinEquiv.symm finSumFinEquiv.symm =
      (!![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0] : Matrix (Fin 4) (Fin 4) (ZMod 2)) := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  refine ⟨hCfree, hCselfDual, hChull, hChullRank, hDgen, hDfree, hDpcm, hDhull, hDhullRank,
    ⟨e, rfl⟩, ?_, hΩ_ne, hP_sub, hPΩP_sub⟩
  rw [hChullRank, hDhullRank]
  decide

/-! ### 5. `l_i`-optimal free `E`-linear codes (`defn2`, line 1080) -/

namespace ECode

/-- A free `E`-linear code `C : ECode ι` with symplectic hull-rank `i` is *`l_i`-optimal*
(`defn2` at line 1080) if its minimum symplectic distance is maximal among all free `E`-linear
codes of the same length and rank with symplectic hull-rank `i`. -/
def IsSympHullOptimal {ι : Type*} [Fintype ι] (i : ℕ) (C : ECode ι) : Prop :=
  C.IsFree ∧ C.sympHull.eRank = i ∧
    ∀ D : ECode ι, D.IsFree → D.eRank = C.eRank → D.sympHull.eRank = i →
      D.eSympMinDist ≤ C.eSympMinDist

/-- Definitional unfolding of `ECode.IsSympHullOptimal`. -/
theorem isSympHullOptimal_def {ι : Type*} [Fintype ι] (i : ℕ) (C : ECode ι) :
    C.IsSympHullOptimal i ↔
      C.IsFree ∧ C.sympHull.eRank = i ∧
        ∀ D : ECode ι, D.IsFree → D.eRank = C.eRank → D.sympHull.eRank = i →
          D.eSympMinDist ≤ C.eSympMinDist := by
  rfl

/-- An `l_i`-optimal code is free. -/
theorem IsSympHullOptimal.isFree {ι : Type*} [Fintype ι] {i : ℕ} {C : ECode ι}
    (h : C.IsSympHullOptimal i) : C.IsFree :=
  h.1

/-- An `l_i`-optimal code has symplectic hull-rank `i`. -/
theorem IsSympHullOptimal.eRank_sympHull_eq {ι : Type*} [Fintype ι] {i : ℕ} {C : ECode ι}
    (h : C.IsSympHullOptimal i) : C.sympHull.eRank = i :=
  h.2.1

/-- Maximality of `eSympMinDist` for an `l_i`-optimal code. -/
theorem IsSympHullOptimal.eSympMinDist_le {ι : Type*} [Fintype ι] {i : ℕ} {C D : ECode ι}
    (hC : C.IsSympHullOptimal i) (hDfree : D.IsFree) (hDrank : D.eRank = C.eRank)
    (hDhull : D.sympHull.eRank = i) : D.eSympMinDist ≤ C.eSympMinDist :=
  hC.2.2 D hDfree hDrank hDhull

/-- Characterization of `ECode.IsSympHullOptimal` purely in terms of binary residue codes. -/
theorem isSympHullOptimal_iff_resCode {ι : Type*} [Fintype ι] (i : ℕ) (C : ECode ι) :
    C.IsSympHullOptimal i ↔
      C.IsFree ∧
        Module.finrank (ZMod 2) (TauCeti.symplecticHull C.resCode) = i ∧
        ∀ B : Submodule (ZMod 2) ((ι → ZMod 2) × (ι → ZMod 2)),
          Module.finrank (ZMod 2) B = Module.finrank (ZMod 2) C.resCode →
          Module.finrank (ZMod 2) (TauCeti.symplecticHull B) = i →
          CodingTheory.symplecticMinDist B ≤ CodingTheory.symplecticMinDist C.resCode := by
  rw [isSympHullOptimal_def]
  constructor
  · rintro ⟨hC, hhull, hmax⟩
    rw [hC.eRank_sympHull_eq_finrank_symplecticHull] at hhull
    refine ⟨hC, hhull, fun B hdim Bhull ↦ ?_⟩
    let D : ECode ι := ofSubmodules B B le_rfl
    have hDfree : D.IsFree := (isFree_ofSubmodules B B le_rfl).mpr rfl
    have hDrank : D.eRank = C.eRank := by
      rw [hDfree.eRank_eq_resDim, hC.eRank_eq_resDim, resDim_def, resDim_def,
        resCode_ofSubmodules, hdim]
    have hDhull : D.sympHull.eRank = i := by
      rw [hDfree.eRank_sympHull_eq_finrank_symplecticHull, resCode_ofSubmodules, Bhull]
    have hle := hmax D hDfree hDrank hDhull
    rwa [hDfree.eSympMinDist_eq_symplecticMinDist_resCode, resCode_ofSubmodules,
      hC.eSympMinDist_eq_symplecticMinDist_resCode] at hle
  · rintro ⟨hC, hhull, hmax⟩
    refine ⟨hC, ?_, fun D hDfree hDrank hDhull ↦ ?_⟩
    · rwa [hC.eRank_sympHull_eq_finrank_symplecticHull]
    · have hdim : Module.finrank (ZMod 2) D.resCode = Module.finrank (ZMod 2) C.resCode := by
        rw [← resDim_def, ← resDim_def, ← hDfree.eRank_eq_resDim, ← hC.eRank_eq_resDim, hDrank]
      have Bhull : Module.finrank (ZMod 2) (TauCeti.symplecticHull D.resCode) = i := by
        rwa [← hDfree.eRank_sympHull_eq_finrank_symplecticHull]
      rw [hDfree.eSympMinDist_eq_symplecticMinDist_resCode,
        hC.eSympMinDist_eq_symplecticMinDist_resCode]
      exact hmax D.resCode hdim Bhull

/-- `l_i`-optimality is preserved by symplectic coordinate permutations (`P * Ω * Pᵀ = Ω`). -/
theorem isSympHullOptimal_permMap_iff_of_permMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {i : ℕ} {C : ECode ι} {e : Equiv.Perm (ι ⊕ ι)}
    (hP : e.permMatrix (ZMod 2) * Matrix.fromBlocks (0 : Matrix ι ι (ZMod 2)) 1 1 0 *
        (e.permMatrix (ZMod 2))ᵀ =
      Matrix.fromBlocks (0 : Matrix ι ι (ZMod 2)) 1 1 0) :
    (C.permMap e).IsSympHullOptimal i ↔ C.IsSympHullOptimal i := by
  have he : ∀ x : ι ⊕ ι, e (Sum.swap x) = Sum.swap (e x) :=
    (permMatrix_conj_fromBlocks_iff_comm_swap e).mp hP
  have he_symm : ∀ x : ι ⊕ ι, (e⁻¹ : Equiv.Perm (ι ⊕ ι)) (Sum.swap x) =
      Sum.swap ((e⁻¹ : Equiv.Perm (ι ⊕ ι)) x) := fun x ↦
    e.injective (by simp [he])
  have hP_symm : (e⁻¹).permMatrix (ZMod 2) * Matrix.fromBlocks (0 : Matrix ι ι (ZMod 2)) 1 1 0 *
      ((e⁻¹).permMatrix (ZMod 2))ᵀ =
    Matrix.fromBlocks (0 : Matrix ι ι (ZMod 2)) 1 1 0 :=
    (permMatrix_conj_fromBlocks_iff_comm_swap e⁻¹).mpr he_symm
  rw [isSympHullOptimal_def, isSympHullOptimal_def, isFree_permMap_iff]
  constructor
  · rintro ⟨hC, hhull, hmax⟩
    have hhullC : C.sympHull.eRank = i :=
      (eRank_sympHull_eq_of_permMatrix hC rfl hP).trans hhull
    refine ⟨hC, hhullC, fun D hDfree hDrank hDhull ↦ ?_⟩
    have hle := hmax (D.permMap e) (hDfree.permMap e)
      (by rw [eRank_permMap, eRank_permMap, hDrank])
      (by rw [← eRank_sympHull_eq_of_permMatrix hDfree rfl hP, hDhull])
    rwa [eSympMinDist_permMap_of_comm_swap D he, eSympMinDist_permMap_of_comm_swap C he] at hle
  · rintro ⟨hC, hhull, hmax⟩
    have hhullP : (C.permMap e).sympHull.eRank = i :=
      (eRank_sympHull_eq_of_permMatrix hC rfl hP).symm.trans hhull
    refine ⟨hC, hhullP, fun D hDfree hDrank hDhull ↦ ?_⟩
    have hD'_hull : (D.permMap e⁻¹).sympHull.eRank = i := by
      rw [← eRank_sympHull_eq_of_permMatrix hDfree rfl hP_symm, hDhull]
    have hD'_rank : (D.permMap e⁻¹).eRank = C.eRank := by
      rw [eRank_permMap]
      rwa [eRank_permMap] at hDrank
    have hle := hmax (D.permMap e⁻¹) (hDfree.permMap e⁻¹) hD'_rank hD'_hull
    rw [eSympMinDist_permMap_of_comm_swap D he_symm] at hle
    rwa [eSympMinDist_permMap_of_comm_swap C he]

end ECode

end Papers.arxiv_2601_06609

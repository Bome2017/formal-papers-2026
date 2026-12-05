module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Jiao, Miaomiao Ren, "The finite basis
   problem for matrix semirings $\mathbf{M}_n(S_7)$", arXiv:2607.09677 (v2),
   https://arxiv.org/abs/2607.09677v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_09677.Defs
public import PaperLib.Algebra.Semiring.TwoElementIdempotent

/-!
# Equational Equivalence Preservation and Distributive-Lattice Matrix Varieties (`arXiv:2607.09677`)

Formalizes the first half of Section 2 (*"Two theorems on matrix semirings"*) and Remark 2.8 of
Jun Jiao and Miaomiao Ren, *"The finite basis problem for matrix semirings $\mathbf{M}_n(S_7)$"*
(`arXiv:2607.09677v2`, `JR.tex`), under standard Lean axioms:

- **Lemma 2.1** (`\label{lem24}`, `matrixPiEquiv`, `lemma2_1`):
  $\mathbf{M}_n(\prod_{i \in I} S_i) \cong \prod_{i \in I} \mathbf{M}_n(S_i)$ for $n \ge 2$.
- **Lemma 2.2** (`\label{lem25}`, `matrixMapEmbedding`, `lemma2_2`):
  closure of matrix semirings under taking subsemirings.
- **Lemma 2.3** (`\label{lem26}`, `matrixMapHom`, `lemma2_3`, `lemma2_3_classH`):
  closure of matrix semirings under taking homomorphic images.
- **Theorem 2.4** (`\label{thm27}`, `variety_matrix_subset_of_variety_subset`, `theorem2_4`,
  `finEqTheory_matrix_eq_of_finEqTheory_eq`):
  preservation of equational equivalence under passing to $n \times n$ matrix semirings.
- **Remark 2.8** (`addIdempSemiringOfDistribLattice`, `variety_distribLattice_eq_ulift_D2`,
  `remark2_8`, `remark2_8_witness`):
  every nontrivial distributive lattice $D$ generates $\mathsf{V}(D_2)$, hence
  $\mathsf{V}(\mathbf{M}_n(D)) = \mathsf{V}(\mathbf{M}_n(D_2))$ for all $n \ge 2$.
-/

public section

universe u v

open CategoryTheory FirstOrder FirstOrder.Language
open scoped AddIdempMatrix

namespace Papers.arxiv_2607_09677

/-! ### Private Helpers for `addIdempSemiring`-Morphisms and Structure Transport -/

section Helpers

private lemma hom_map_add {S₁ S₂ : Type*} [AddIdempSemiring S₁] [AddIdempSemiring S₂]
    (f : S₁ →[addIdempSemiring] S₂) (a b : S₁) : f (a + b) = f a + f b := by
  have h := f.map_fun addIdempAddFunc ![a, b]
  simpa only [AddIdempSemiring.CompatibleAddIdempSemiring.funMap_add, Function.comp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] using h

private lemma hom_map_mul {S₁ S₂ : Type*} [AddIdempSemiring S₁] [AddIdempSemiring S₂]
    (f : S₁ →[addIdempSemiring] S₂) (a b : S₁) : f (a * b) = f a * f b := by
  have h := f.map_fun addIdempMulFunc ![a, b]
  simpa only [AddIdempSemiring.CompatibleAddIdempSemiring.funMap_mul, Function.comp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] using h

private lemma hom_map_finsetSum {ι S₁ S₂ : Type*} [AddIdempSemiring S₁] [AddIdempSemiring S₂]
    (f : S₁ →[addIdempSemiring] S₂) {s : Finset ι} (hs : s.Nonempty) (g : ι → S₁) :
    f (AddIdempSemiring.finsetSum s hs g) =
      AddIdempSemiring.finsetSum s hs (fun k ↦ f (g k)) := by
  let _ := AddIdempSemiring.toSemilatticeSup S₁
  let _ := AddIdempSemiring.toSemilatticeSup S₂
  exact Finset.apply_sup'_eq_sup'_comp hs f (hom_map_add f)

private lemma finsetSum_pi_apply {ι I : Type*} {S : I → Type*} [∀ i, AddIdempSemiring (S i)]
    {s : Finset ι} (hs : s.Nonempty) (g : ι → ∀ i, S i) (i : I) :
    AddIdempSemiring.finsetSum s hs g i =
      AddIdempSemiring.finsetSum s hs (fun k ↦ g k i) := by
  let _ := AddIdempSemiring.toSemilatticeSup (∀ j, S j)
  let _ := AddIdempSemiring.toSemilatticeSup (S i)
  exact Finset.apply_sup'_eq_sup'_comp hs (fun x : ∀ j, S j ↦ x i) (fun _ _ ↦ rfl)

private def transportHom {A B : Type*}
    {sA₁ sA₂ : addIdempSemiring.Structure A} {sB₁ sB₂ : addIdempSemiring.Structure B}
    (hA : sA₁ = sA₂) (hB : sB₁ = sB₂)
    (f : @FirstOrder.Language.Hom addIdempSemiring A B sA₁ sB₁) :
    @FirstOrder.Language.Hom addIdempSemiring A B sA₂ sB₂ := by
  subst hA; subst hB; exact f

private lemma transportHom_surjective {A B : Type*}
    {sA₁ sA₂ : addIdempSemiring.Structure A} {sB₁ sB₂ : addIdempSemiring.Structure B}
    (hA : sA₁ = sA₂) (hB : sB₁ = sB₂)
    {f : @FirstOrder.Language.Hom addIdempSemiring A B sA₁ sB₁}
    (hf : Function.Surjective f) :
    Function.Surjective (transportHom hA hB f) := by
  subst hA; subst hB; exact hf

private def transportEmbedding {A B : Type*}
    {sA₁ sA₂ : addIdempSemiring.Structure A} {sB₁ sB₂ : addIdempSemiring.Structure B}
    (hA : sA₁ = sA₂) (hB : sB₁ = sB₂)
    (e : @FirstOrder.Language.Embedding addIdempSemiring A B sA₁ sB₁) :
    @FirstOrder.Language.Embedding addIdempSemiring A B sA₂ sB₂ := by
  subst hA; subst hB; exact e

private def transportEquiv {A B : Type*}
    {sA₁ sA₂ : addIdempSemiring.Structure A} {sB₁ sB₂ : addIdempSemiring.Structure B}
    (hA : sA₁ = sA₂) (hB : sB₁ = sB₂)
    (e : @FirstOrder.Language.Equiv addIdempSemiring A B sA₁ sB₁) :
    @FirstOrder.Language.Equiv addIdempSemiring A B sA₂ sB₂ := by
  subst hA; subst hB; exact e

private def equivOfStructureEq {A : Type*} {s₁ s₂ : addIdempSemiring.Structure A}
    (h : s₁ = s₂) : @FirstOrder.Language.Equiv addIdempSemiring A A s₁ s₂ := by
  subst h; let _ := s₁; exact FirstOrder.Language.Equiv.refl addIdempSemiring A

private def equivComp {A B C : Type*} {sA : addIdempSemiring.Structure A}
    {sB : addIdempSemiring.Structure B} {sC : addIdempSemiring.Structure C}
    (e₂ : @FirstOrder.Language.Equiv addIdempSemiring B C sB sC)
    (e₁ : @FirstOrder.Language.Equiv addIdempSemiring A B sA sB) :
    @FirstOrder.Language.Equiv addIdempSemiring A C sA sC where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_fun' f x := by
    change e₂ (e₁ (sA.funMap f x)) = sC.funMap f (fun i ↦ e₂ (e₁ (x i)))
    rw [e₁.map_fun f x]
    exact e₂.map_fun f (fun i ↦ e₁ (x i))
  map_rel' r _ := r.elim

private def matrixMapEquiv (n : ℕ) [NeZero n] {S₁ S₂ : Type*}
    [AddIdempSemiring S₁] [AddIdempSemiring S₂] (e : S₁ ≃[addIdempSemiring] S₂) :
    Matrix (Fin n) (Fin n) S₁ ≃[addIdempSemiring] Matrix (Fin n) (Fin n) S₂ :=
  AddIdempSemiring.mkEquiv
    { toFun := fun A ↦ Matrix.of fun i j ↦ e (A i j)
      invFun := fun B ↦ Matrix.of fun i j ↦ e.symm (B i j)
      left_inv := fun A ↦ Matrix.ext fun i j ↦ e.symm_apply_apply (A i j)
      right_inv := fun B ↦ Matrix.ext fun i j ↦ e.apply_symm_apply (B i j) }
    (fun A B ↦ Matrix.ext fun i j ↦ hom_map_add e.toHom (A i j) (B i j))
    (fun A B ↦ Matrix.ext fun i j ↦ by
      change e.toHom ((A * B) i j) = _
      rw [AddIdempSemiring.matrix_mul_apply, AddIdempSemiring.matrix_mul_apply,
        hom_map_finsetSum e.toHom]
      exact AddIdempSemiring.finsetSum_congr Finset.univ_nonempty Finset.univ_nonempty rfl
        fun k _ ↦ hom_map_mul e.toHom (A i k) (B k j))

private def uliftEquiv (S : Type u) [AddIdempSemiring S] :
    @FirstOrder.Language.Equiv addIdempSemiring (ULift.{v} S) S
      (@AddIdempSemiring.toStructure (ULift.{v} S) AddIdempSemiring.instULift)
      (@AddIdempSemiring.toStructure S _) :=
  AddIdempSemiring.mkEquiv _root_.Equiv.ulift (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

private lemma ulift_finEqTheory_eq (S : Type u) [AddIdempSemiring S] :
    @finEqTheory addIdempSemiring (ULift.{v} S)
      (@AddIdempSemiring.toStructure _ AddIdempSemiring.instULift) =
      finEqTheory addIdempSemiring S :=
  @FirstOrder.Language.Equiv.finEqTheory_eq addIdempSemiring (ULift.{v} S) S
    (@AddIdempSemiring.toStructure _ AddIdempSemiring.instULift) _ (uliftEquiv S)

private lemma ulift_satisfiesEquation_iff {S : Type u} [AddIdempSemiring S]
    {α : Type*} {t₁ t₂ : addIdempSemiring.Term α} :
    @SatisfiesEquation addIdempSemiring (ULift.{v} S)
      (@AddIdempSemiring.toStructure _ AddIdempSemiring.instULift) _ t₁ t₂ ↔
      SatisfiesEquation S t₁ t₂ :=
  @FirstOrder.Language.Equiv.satisfiesEquation_iff addIdempSemiring (ULift.{v} S) S
    (@AddIdempSemiring.toStructure _ AddIdempSemiring.instULift) _ (uliftEquiv S) _ t₁ t₂

end Helpers

/-! ### Lemma 2.1: Matrix Semirings Commute with Direct Products -/

section Lemma21

/-- Canonical `addIdempSemiring`-isomorphism
$\mathbf{M}_n(\prod_{i \in I} S_i) \cong \prod_{i \in I} \mathbf{M}_n(S_i)$ for $n \ne 0$. -/
def matrixPiEquiv (n : ℕ) [NeZero n] {I : Type*} (S : I → Type*)
    [∀ i, AddIdempSemiring (S i)] :
    Matrix (Fin n) (Fin n) (∀ i, S i) ≃[addIdempSemiring]
      ∀ i, Matrix (Fin n) (Fin n) (S i) where
  toFun := fun A i ↦ Matrix.of fun s t ↦ A s t i
  invFun := fun B ↦ Matrix.of fun s t i ↦ B i s t
  left_inv := fun _ ↦ Matrix.ext fun _ _ ↦ rfl
  right_inv := fun _ ↦ funext fun _ ↦ Matrix.ext fun _ _ ↦ rfl
  map_fun' := fun {_} f x ↦ by
    cases f with
    | add =>
      funext i
      exact Matrix.ext fun _ _ ↦ rfl
    | mul =>
      funext i
      refine Matrix.ext fun s t ↦ ?_
      change ((x 0 * x 1) s t) i = ((fun k ↦ Matrix.of fun a b ↦ x k a b i) 0 *
        (fun k ↦ Matrix.of fun a b ↦ x k a b i) 1) s t
      simp only [AddIdempSemiring.matrix_mul_apply, finsetSum_pi_apply, Pi.mul_apply,
        Matrix.of_apply]
  map_rel' r _ := r.elim

/-- Definitional equality for `matrixPiEquiv`. -/
theorem matrixPiEquiv_def (n : ℕ) [NeZero n] {I : Type*} (S : I → Type*)
    [∀ i, AddIdempSemiring (S i)] :
    (matrixPiEquiv n S).toEquiv =
      ⟨fun A i ↦ Matrix.of fun s t ↦ A s t i,
       fun B ↦ Matrix.of fun s t i ↦ B i s t,
       fun _ ↦ Matrix.ext fun _ _ ↦ rfl,
       fun _ ↦ funext fun _ ↦ Matrix.ext fun _ _ ↦ rfl⟩ := (rfl)

/-- Forward entry evaluation of `matrixPiEquiv`. -/
@[simp, grind =] theorem matrixPiEquiv_apply {n : ℕ} [NeZero n] {I : Type*} {S : I → Type*}
    [∀ i, AddIdempSemiring (S i)] (A : Matrix (Fin n) (Fin n) (∀ i, S i)) (i : I)
    (s t : Fin n) :
    matrixPiEquiv n S A i s t = A s t i := (rfl)

/-- Inverse entry evaluation of `matrixPiEquiv`. -/
@[simp, grind =] theorem matrixPiEquiv_symm_apply {n : ℕ} [NeZero n] {I : Type*} {S : I → Type*}
    [∀ i, AddIdempSemiring (S i)] (B : ∀ i, Matrix (Fin n) (Fin n) (S i)) (s t : Fin n)
    (i : I) :
    (matrixPiEquiv n S).symm B s t i = B i s t := (rfl)

/-- **Lemma 2.1**: For any family of ai-semirings $(S_i)_{i \in I}$ and
$n \ge 2$, $\mathbf{M}_n(\prod_{i \in I} S_i) \cong \prod_{i \in I} \mathbf{M}_n(S_i)$. -/
theorem lemma2_1 (n : ℕ) (hn : 2 ≤ n) {I : Type*} (S : I → Type*)
    [∀ i, AddIdempSemiring (S i)] :
    let _ : NeZero n := ⟨by omega⟩
    Nonempty (Matrix (Fin n) (Fin n) (∀ i, S i) ≃[addIdempSemiring]
      ∀ i, Matrix (Fin n) (Fin n) (S i)) := by
  dsimp only
  let _ : NeZero n := ⟨by omega⟩
  exact ⟨matrixPiEquiv n S⟩

end Lemma21

/-! ### Lemma 2.2: Matrix Semirings Preserve Subsemirings -/

section Lemma22

/-- Functorial `addIdempSemiring`-embedding $\mathbf{M}_n(S_1) \hookrightarrow \mathbf{M}_n(S_2)$
induced by an embedding $e : S_1 \hookrightarrow S_2$ (`n ≠ 0`). -/
def matrixMapEmbedding (n : ℕ) [NeZero n] {S₁ S₂ : Type*}
    [AddIdempSemiring S₁] [AddIdempSemiring S₂] (e : S₁ ↪[addIdempSemiring] S₂) :
    Matrix (Fin n) (Fin n) S₁ ↪[addIdempSemiring] Matrix (Fin n) (Fin n) S₂ :=
  AddIdempSemiring.mkEmbeddingOfFun
    (fun A ↦ Matrix.of fun i j ↦ e (A i j))
    (fun _ _ h ↦ Matrix.ext fun i j ↦ e.injective (congrFun (congrFun h i) j))
    (fun A B ↦ Matrix.ext fun i j ↦ hom_map_add e.toHom (A i j) (B i j))
    (fun A B ↦ Matrix.ext fun i j ↦ by
      change e.toHom ((A * B) i j) = _
      rw [AddIdempSemiring.matrix_mul_apply, AddIdempSemiring.matrix_mul_apply,
        hom_map_finsetSum e.toHom]
      exact AddIdempSemiring.finsetSum_congr Finset.univ_nonempty Finset.univ_nonempty rfl
        fun k _ ↦ hom_map_mul e.toHom (A i k) (B k j))

/-- Underlying function of `matrixMapEmbedding`. -/
theorem matrixMapEmbedding_def (n : ℕ) [NeZero n] {S₁ S₂ : Type*}
    [AddIdempSemiring S₁] [AddIdempSemiring S₂] (e : S₁ ↪[addIdempSemiring] S₂) :
    (matrixMapEmbedding n e).toFun = fun A ↦ Matrix.of fun i j ↦ e (A i j) := (rfl)

/-- Entry `(i, j)` of `matrixMapEmbedding n e A`. -/
@[simp, grind =] theorem matrixMapEmbedding_apply {n : ℕ} [NeZero n] {S₁ S₂ : Type*}
    [AddIdempSemiring S₁] [AddIdempSemiring S₂] (e : S₁ ↪[addIdempSemiring] S₂)
    (A : Matrix (Fin n) (Fin n) S₁) (i j : Fin n) :
    matrixMapEmbedding n e A i j = e (A i j) := (rfl)

/-- **Lemma 2.2** (`\label{lem25}`, `classS` form): If $S_1$ is a subsemiring of $S_2$ and
$n \ge 2$, then $\mathbf{M}_n(S_1) \in \mathsf{S}(\mathbf{M}_n(S_2))$. -/
theorem lemma2_2 (n : ℕ) (hn : 2 ≤ n) {S₂ : Type u} [AddIdempSemiring S₂]
    (S₁ : addIdempSemiring.Substructure S₂) :
    let _ : NeZero n := ⟨by omega⟩
    Bundled.of (c := addIdempSemiring.Structure) (Matrix (Fin n) (Fin n) S₁) ∈
      classS {Bundled.of (c := addIdempSemiring.Structure) (Matrix (Fin n) (Fin n) S₂)} := by
  dsimp only
  let _ : NeZero n := ⟨by omega⟩
  let subEmb :=
    AddIdempSemiring.mkEmbeddingOfFun Subtype.val Subtype.coe_injective
      (AddIdempSemiring.coe_substructure_add S₁) (AddIdempSemiring.coe_substructure_mul S₁)
  exact mem_classS_of_embedding (Set.mem_singleton _) (matrixMapEmbedding n subEmb)

/-- **Lemma 2.2** (`\label{lem25}`, substructure form): If $S_1$ is a subsemiring of $S_2$ and
$n \ge 2$, then $\mathbf{M}_n(S_1)$ is isomorphic to a subsemiring of $\mathbf{M}_n(S_2)$. -/
theorem lemma2_2_substructure (n : ℕ) (hn : 2 ≤ n) {S₂ : Type u} [AddIdempSemiring S₂]
    (S₁ : addIdempSemiring.Substructure S₂) :
    let _ : NeZero n := ⟨by omega⟩
    ∃ M₁ : addIdempSemiring.Substructure (Matrix (Fin n) (Fin n) S₂),
      Nonempty (Matrix (Fin n) (Fin n) S₁ ≃[addIdempSemiring] M₁) := by
  dsimp only
  let _ : NeZero n := ⟨by omega⟩
  obtain ⟨A, hA, M₁, hIso⟩ := mem_classS_iff_exists_substructure.mp (lemma2_2 n hn S₁)
  rw [Set.mem_singleton_iff] at hA
  subst hA
  exact ⟨M₁, hIso⟩

/-- **Lemma 2.2** (`\label{lem25}`, embedding form): Any embedding $S_1 \hookrightarrow S_2$
induces an embedding $\mathbf{M}_n(S_1) \hookrightarrow \mathbf{M}_n(S_2)$ for $n \ge 2$. -/
theorem lemma2_2_of_embedding (n : ℕ) (hn : 2 ≤ n) {S₁ S₂ : Type u}
    [AddIdempSemiring S₁] [AddIdempSemiring S₂] (e : S₁ ↪[addIdempSemiring] S₂) :
    let _ : NeZero n := ⟨by omega⟩
    Nonempty (Matrix (Fin n) (Fin n) S₁ ↪[addIdempSemiring] Matrix (Fin n) (Fin n) S₂) := by
  dsimp only
  let _ : NeZero n := ⟨by omega⟩
  exact ⟨matrixMapEmbedding n e⟩

end Lemma22

/-! ### Lemma 2.3: Matrix Semirings Preserve Homomorphic Images -/

section Lemma23

/-- Functorial `addIdempSemiring`-homomorphism $\mathbf{M}_n(S_2) \to \mathbf{M}_n(S_1)$
induced entrywise by $f : S_2 \to S_1$ (`n ≠ 0`). -/
def matrixMapHom (n : ℕ) [NeZero n] {S₁ S₂ : Type*}
    [AddIdempSemiring S₁] [AddIdempSemiring S₂] (f : S₂ →[addIdempSemiring] S₁) :
    Matrix (Fin n) (Fin n) S₂ →[addIdempSemiring] Matrix (Fin n) (Fin n) S₁ :=
  AddIdempSemiring.mkHom
    (fun A ↦ Matrix.of fun i j ↦ f (A i j))
    (fun A B ↦ Matrix.ext fun i j ↦ hom_map_add f (A i j) (B i j))
    (fun A B ↦ Matrix.ext fun i j ↦ by
      simp only [Matrix.of_apply, AddIdempSemiring.matrix_mul_apply, hom_map_finsetSum f,
        hom_map_mul f])

/-- Underlying function of `matrixMapHom`. -/
theorem matrixMapHom_def (n : ℕ) [NeZero n] {S₁ S₂ : Type*}
    [AddIdempSemiring S₁] [AddIdempSemiring S₂] (f : S₂ →[addIdempSemiring] S₁) :
    (matrixMapHom n f).toFun = fun A ↦ Matrix.of fun i j ↦ f (A i j) := (rfl)

/-- Entry `(i, j)` of `matrixMapHom n f A`. -/
@[simp, grind =] theorem matrixMapHom_apply {n : ℕ} [NeZero n] {S₁ S₂ : Type*}
    [AddIdempSemiring S₁] [AddIdempSemiring S₂] (f : S₂ →[addIdempSemiring] S₁)
    (A : Matrix (Fin n) (Fin n) S₂) (i j : Fin n) :
    matrixMapHom n f A i j = f (A i j) := (rfl)

/-- `matrixMapHom n f` is surjective whenever `f` is surjective. -/
theorem matrixMapHom_surjective {n : ℕ} [NeZero n] {S₁ S₂ : Type*}
    [AddIdempSemiring S₁] [AddIdempSemiring S₂] {f : S₂ →[addIdempSemiring] S₁}
    (hf : Function.Surjective f) :
    Function.Surjective (matrixMapHom n f) := by
  intro B
  choose g hg using fun x ↦ hf x
  exact ⟨Matrix.of fun i j ↦ g (B i j), Matrix.ext fun i j ↦ hg (B i j)⟩

/-- **Lemma 2.3** (`\label{lem26}`, epimorphism form): If $f : S_2 \to S_1$ is a surjective
homomorphism and $n \ge 2$, then there exists a surjective homomorphism
$\psi : \mathbf{M}_n(S_2) \to \mathbf{M}_n(S_1)$. -/
theorem lemma2_3 (n : ℕ) (hn : 2 ≤ n) {S₁ S₂ : Type u}
    [AddIdempSemiring S₁] [AddIdempSemiring S₂]
    (f : S₂ →[addIdempSemiring] S₁) (hf : Function.Surjective f) :
    let _ : NeZero n := ⟨by omega⟩
    ∃ ψ : Matrix (Fin n) (Fin n) S₂ →[addIdempSemiring] Matrix (Fin n) (Fin n) S₁,
      Function.Surjective ψ := by
  dsimp only
  let _ : NeZero n := ⟨by omega⟩
  exact ⟨matrixMapHom n f, matrixMapHom_surjective hf⟩

/-- **Lemma 2.3** (`\label{lem26}`, `classH` form): If $S_1$ is a homomorphic image of $S_2$ and
$n \ge 2$, then $\mathbf{M}_n(S_1)$ is a homomorphic image of $\mathbf{M}_n(S_2)$. -/
theorem lemma2_3_classH (n : ℕ) (hn : 2 ≤ n) {S₁ S₂ : Type u}
    [AddIdempSemiring S₁] [AddIdempSemiring S₂]
    (h : AddIdempSemiring.bundled S₁ ∈ classH {AddIdempSemiring.bundled S₂}) :
    let _ : NeZero n := ⟨by omega⟩
    AddIdempSemiring.bundled (Matrix (Fin n) (Fin n) S₁) ∈
      classH {AddIdempSemiring.bundled (Matrix (Fin n) (Fin n) S₂)} := by
  dsimp only
  let _ : NeZero n := ⟨by omega⟩
  obtain ⟨B, hB, f, hf⟩ := mem_classH_iff.mp h
  rw [Set.mem_singleton_iff] at hB
  subst hB
  exact mem_classH_of_surjective (Set.mem_singleton _) (matrixMapHom n f)
    (matrixMapHom_surjective hf)

end Lemma23

/-! ### Theorem 2.4: Matrix Semirings Preserve Equational Equivalence -/

section Theorem24

private lemma mem_variety_of_equiv {S : Type u} [AddIdempSemiring S]
    {A B : Bundled.{u} addIdempSemiring.Structure} (hA : A ∈ AddIdempSemiring.variety S)
    (e : A ≃[addIdempSemiring] B) : B ∈ AddIdempSemiring.variety S :=
  mem_classHSP_of_equiv hA e

private lemma piStructure_eq_of_fun {ι : Type*} (F : ι → Type*)
    (s₁ s₂ : ∀ i, addIdempSemiring.Structure (F i)) (h : ∀ i, s₁ i = s₂ i) :
    @FirstOrder.Language.piStructure addIdempSemiring ι F s₁ =
      @FirstOrder.Language.piStructure addIdempSemiring ι F s₂ := by
  have hs : s₁ = s₂ := funext h
  subst hs
  rfl

/-- Variety inclusion version of **Theorem 2.4**: if $\mathsf{V}(S_1) \subseteq \mathsf{V}(S_2)$
and $n \ge 2$, then $\mathsf{V}(\mathbf{M}_n(S_1)) \subseteq \mathsf{V}(\mathbf{M}_n(S_2))$. -/
theorem variety_matrix_subset_of_variety_subset (n : ℕ) (hn : 2 ≤ n) {S₁ S₂ : Type u}
    [AddIdempSemiring S₁] [AddIdempSemiring S₂]
    (h : AddIdempSemiring.variety S₁ ⊆ AddIdempSemiring.variety S₂) :
    let _ : NeZero n := ⟨by omega⟩
    AddIdempSemiring.variety (Matrix (Fin n) (Fin n) S₁) ⊆
      AddIdempSemiring.variety (Matrix (Fin n) (Fin n) S₂) := by
  dsimp only
  let _ : NeZero n := ⟨by omega⟩
  let V₂ := AddIdempSemiring.variety (Matrix (Fin n) (Fin n) S₂)
  have hV₂_closed := isEquationalVariety_iff_closed.mp
    (AddIdempSemiring.isEquationalVariety_variety (Matrix (Fin n) (Fin n) S₂))
  have hai_closed := isEquationalVariety_iff_closed.mp
    (isEquationalVariety_modelsFinEquations (L := addIdempSemiring)
      (E := (AddIdempSemiring.aiAxioms : Set addIdempSemiring.FinEquation)))
  let M : Set (Bundled.{u} addIdempSemiring.Structure) :=
    {A | ∃ hA : A ∈ aiSemiringClass.{u},
      let _ : AddIdempSemiring A := AddIdempSemiring.ofMemAiSemiringClass hA
      AddIdempSemiring.bundled (Matrix (Fin n) (Fin n) A) ∈ V₂}
  have hS₂_mem : ({AddIdempSemiring.bundled S₂} : Set (Bundled.{u} addIdempSemiring.Structure)) ⊆
      M := by
    intro A hA
    rw [Set.mem_singleton_iff] at hA
    subst hA
    have hai : AddIdempSemiring.bundled S₂ ∈ aiSemiringClass.{u} :=
      AddIdempSemiring.bundled_mem_aiSemiringClass S₂
    refine ⟨hai, ?_⟩
    let instA : AddIdempSemiring S₂ := AddIdempSemiring.ofMemAiSemiringClass hai
    have eA := equivOfStructureEq (AddIdempSemiring.toStructure_ofMemAiSemiringClass hai)
    let eMat := @matrixMapEquiv n _ S₂ S₂ instA _ eA
    exact mem_variety_of_equiv (subset_classHSP _ (Set.mem_singleton _)) eMat.symm
  have hHM : classH M ⊆ M := by
    rintro B ⟨A, ⟨hA, hMA⟩, f, hf⟩
    have hB : B ∈ aiSemiringClass.{u} :=
      hai_closed.1 (mem_classH_of_surjective hA f hf)
    refine ⟨hB, ?_⟩
    let instA := AddIdempSemiring.ofMemAiSemiringClass hA
    let instB := AddIdempSemiring.ofMemAiSemiringClass hB
    let f' := transportHom (AddIdempSemiring.toStructure_ofMemAiSemiringClass hA).symm
      (AddIdempSemiring.toStructure_ofMemAiSemiringClass hB).symm f
    have hf' : Function.Surjective f' := transportHom_surjective _ _ hf
    have hmat := @lemma2_3_classH n hn B A instB instA
      (@mem_classH_of_surjective addIdempSemiring
        {@AddIdempSemiring.bundled A instA}
        (@AddIdempSemiring.bundled A instA)
        (@AddIdempSemiring.bundled B instB) (Set.mem_singleton _) f' hf')
    exact hV₂_closed.1 (classH_mono (Set.singleton_subset_iff.mpr hMA) hmat)
  have hSM : classS M ⊆ M := by
    rintro B ⟨A, ⟨hA, hMA⟩, ⟨e⟩⟩
    have hB : B ∈ aiSemiringClass.{u} :=
      hai_closed.2.1 (mem_classS_of_embedding hA e)
    refine ⟨hB, ?_⟩
    let instA := AddIdempSemiring.ofMemAiSemiringClass hA
    let instB := AddIdempSemiring.ofMemAiSemiringClass hB
    let e' := transportEmbedding (AddIdempSemiring.toStructure_ofMemAiSemiringClass hB).symm
      (AddIdempSemiring.toStructure_ofMemAiSemiringClass hA).symm e
    have hmat := @mem_classS_of_embedding addIdempSemiring V₂
      (@AddIdempSemiring.bundled (Matrix (Fin n) (Fin n) A)
        (@AddIdempSemiring.instAddIdempSemiringMatrix (Fin n) _ _ A instA))
      (@AddIdempSemiring.bundled (Matrix (Fin n) (Fin n) B)
        (@AddIdempSemiring.instAddIdempSemiringMatrix (Fin n) _ _ B instB))
      hMA (@matrixMapEmbedding n _ B A instB instA e')
    exact hV₂_closed.2.1 hmat
  have hPM : classP M ⊆ M := by
    rintro B ⟨ι, A, hA, ⟨e⟩⟩
    have hAi : ∀ i, A i ∈ aiSemiringClass.{u} := fun i ↦ (hA i).1
    have hB : B ∈ aiSemiringClass.{u} :=
      hai_closed.2.2 ⟨ι, A, hAi, ⟨e⟩⟩
    refine ⟨hB, ?_⟩
    let instA : ∀ i, AddIdempSemiring (A i) := fun i ↦ AddIdempSemiring.ofMemAiSemiringClass (hAi i)
    let instB := AddIdempSemiring.ofMemAiSemiringClass hB
    let instPi : AddIdempSemiring (∀ i, A i) := AddIdempSemiring.instPi
    have hpi_str :
        (@FirstOrder.Language.piStructure addIdempSemiring ι (fun i ↦ A i) fun i ↦ (A i).str) =
          (@AddIdempSemiring.toStructure (∀ i, A i) instPi) :=
      (piStructure_eq_of_fun (fun i ↦ A i) _ _
        fun i ↦ (AddIdempSemiring.toStructure_ofMemAiSemiringClass (hAi i)).symm).trans
        (@AddIdempSemiring.toStructure_pi_eq_piStructure ι (fun i ↦ A i) instA).symm
    let eB := transportEquiv (AddIdempSemiring.toStructure_ofMemAiSemiringClass hB).symm
      hpi_str e
    have hmat1 := @matrixMapEquiv n _ B (∀ i, A i) instB instPi eB
    have hmat2 := @matrixPiEquiv n _ ι (fun i ↦ A i) instA
    have hP_mem : Bundled.of (c := addIdempSemiring.Structure)
        (∀ i, @AddIdempSemiring.bundled (Matrix (Fin n) (Fin n) (A i))
          (@AddIdempSemiring.instAddIdempSemiringMatrix (Fin n) _ _ (A i) (instA i))) ∈ V₂ :=
      hV₂_closed.2.2 (pi_mem_classP fun i ↦ (hA i).2)
    let hcomp := equivComp hmat2 hmat1
    exact mem_variety_of_equiv hP_mem hcomp.symm
  have hsub : AddIdempSemiring.variety S₂ ⊆ M :=
    classHSP_subset hS₂_mem hHM hSM hPM
  have hS₁_mem : AddIdempSemiring.bundled S₁ ∈ M :=
    hsub (h (subset_classHSP _ (Set.mem_singleton _)))
  obtain ⟨hS₁, hMS₁⟩ := hS₁_mem
  let instS₁ := AddIdempSemiring.ofMemAiSemiringClass hS₁
  have eS₁ := equivOfStructureEq (AddIdempSemiring.toStructure_ofMemAiSemiringClass hS₁).symm
  have hmatS₁ : AddIdempSemiring.bundled (Matrix (Fin n) (Fin n) S₁) ∈ V₂ :=
    mem_variety_of_equiv hMS₁ (@matrixMapEquiv n _ S₁ S₁ _ instS₁ eS₁).symm
  exact classHSP_subset (Set.singleton_subset_iff.mpr hmatS₁)
    hV₂_closed.1 hV₂_closed.2.1 hV₂_closed.2.2

/-- **Theorem 2.4**: If $S_1$ and $S_2$ are equationally equivalent
ai-semirings ($\mathsf{V}(S_1) = \mathsf{V}(S_2)$) and $n \ge 2$, then
$\mathsf{V}(\mathbf{M}_n(S_1)) = \mathsf{V}(\mathbf{M}_n(S_2))$. -/
theorem theorem2_4 (n : ℕ) (hn : 2 ≤ n) {S₁ S₂ : Type u}
    [AddIdempSemiring S₁] [AddIdempSemiring S₂]
    (h : AddIdempSemiring.variety S₁ = AddIdempSemiring.variety S₂) :
    let _ : NeZero n := ⟨by omega⟩
    AddIdempSemiring.variety (Matrix (Fin n) (Fin n) S₁) =
      AddIdempSemiring.variety (Matrix (Fin n) (Fin n) S₂) :=
  Set.Subset.antisymm
    (variety_matrix_subset_of_variety_subset n hn h.subset)
    (variety_matrix_subset_of_variety_subset n hn h.symm.subset)

private lemma variety_eq_of_finEqTheory_eq {S₁ S₂ : Type u}
    [AddIdempSemiring S₁] [AddIdempSemiring S₂]
    (h : finEqTheory addIdempSemiring S₁ = finEqTheory addIdempSemiring S₂) :
    AddIdempSemiring.variety S₁ = AddIdempSemiring.variety S₂ := by
  ext A
  simp only [AddIdempSemiring.mem_variety_iff]
  refine forall_congr' fun eq ↦ imp_congr ?_ Iff.rfl
  simp only [← mem_finEqTheory_iff, h]

private lemma finEqTheory_eq_of_variety_eq {S₁ S₂ : Type u}
    [AddIdempSemiring S₁] [AddIdempSemiring S₂]
    (h : AddIdempSemiring.variety S₁ = AddIdempSemiring.variety S₂) :
    finEqTheory addIdempSemiring S₁ = finEqTheory addIdempSemiring S₂ := by
  ext eq
  simp only [mem_finEqTheory_iff]
  constructor
  · intro h1
    have hmem : AddIdempSemiring.bundled S₂ ∈ AddIdempSemiring.variety S₁ := by
      rw [h]; exact subset_classHSP _ (Set.mem_singleton _)
    exact (AddIdempSemiring.mem_variety_iff.mp hmem) eq h1
  · intro h2
    have hmem : AddIdempSemiring.bundled S₁ ∈ AddIdempSemiring.variety S₂ := by
      rw [← h]; exact subset_classHSP _ (Set.mem_singleton _)
    exact (AddIdempSemiring.mem_variety_iff.mp hmem) eq h2

/-- Cross-universe equational-theory preservation version of **Theorem 2.4**: if
`finEqTheory addIdempSemiring S₁ = finEqTheory addIdempSemiring S₂` and $n \ge 2$, then
`finEqTheory addIdempSemiring (M_n(S₁)) = finEqTheory addIdempSemiring (M_n(S₂))`. -/
theorem finEqTheory_matrix_eq_of_finEqTheory_eq (n : ℕ) (hn : 2 ≤ n)
    {S₁ : Type u} {S₂ : Type v} [AddIdempSemiring S₁] [AddIdempSemiring S₂]
    (h : finEqTheory addIdempSemiring S₁ = finEqTheory addIdempSemiring S₂) :
    let _ : NeZero n := ⟨by omega⟩
    finEqTheory addIdempSemiring (Matrix (Fin n) (Fin n) S₁) =
      finEqTheory addIdempSemiring (Matrix (Fin n) (Fin n) S₂) := by
  dsimp only
  let _ : NeZero n := ⟨by omega⟩
  let e₁ := uliftEquiv.{u, v} S₁
  let e₂ := uliftEquiv.{v, u} S₂
  have h12 : @finEqTheory addIdempSemiring (ULift.{v} S₁)
        (@AddIdempSemiring.toStructure (ULift.{v} S₁) AddIdempSemiring.instULift) =
      @finEqTheory addIdempSemiring (ULift.{u} S₂)
        (@AddIdempSemiring.toStructure (ULift.{u} S₂) AddIdempSemiring.instULift) := by
    rw [ulift_finEqTheory_eq.{u, v} S₁, ulift_finEqTheory_eq.{v, u} S₂, h]
  have hvar : AddIdempSemiring.variety (Matrix (Fin n) (Fin n) (ULift.{v} S₁)) =
      AddIdempSemiring.variety (Matrix (Fin n) (Fin n) (ULift.{u} S₂)) :=
    theorem2_4 n hn (variety_eq_of_finEqTheory_eq h12)
  have hmat := finEqTheory_eq_of_variety_eq hvar
  rw [(matrixMapEquiv n e₁).finEqTheory_eq, (matrixMapEquiv n e₂).finEqTheory_eq] at hmat
  exact hmat

end Theorem24

/-! ### Remark 2.8: Distributive Lattices and $\mathbf{M}_n(D_2)$ -/

section Remark28

/-- Canonical constant-free ai-semiring structure on any distributive lattice `(D, ⊔, ⊓)`,
kept as an `@[instance_reducible] def` to avoid polluting global typeclass search. -/
@[instance_reducible] def addIdempSemiringOfDistribLattice (D : Type*) [DistribLattice D] :
    AddIdempSemiring D where
  add := (· ⊔ ·)
  add_assoc := sup_assoc
  add_comm := sup_comm
  add_self := sup_idem
  mul := (· ⊓ ·)
  mul_assoc := inf_assoc
  left_distrib := inf_sup_left
  right_distrib := inf_sup_right

/-- Addition in `addIdempSemiringOfDistribLattice D` is join `⊔`. -/
@[simp] theorem add_addIdempSemiringOfDistribLattice (D : Type*) [DistribLattice D] (a b : D) :
    let _ : AddIdempSemiring D := addIdempSemiringOfDistribLattice D
    a + b = a ⊔ b := (rfl)

/-- Multiplication in `addIdempSemiringOfDistribLattice D` is meet `⊓`. -/
@[simp] theorem mul_addIdempSemiringOfDistribLattice (D : Type*) [DistribLattice D] (a b : D) :
    let _ : AddIdempSemiring D := addIdempSemiringOfDistribLattice D
    a * b = a ⊓ b := (rfl)

/-- Every nontrivial distributive lattice `D : Type u` generates the same ai-semiring variety as
`ULift.{u} D2`. -/
theorem variety_distribLattice_eq_ulift_D2 (D : Type u) [DistribLattice D] [Nontrivial D] :
    let _ : AddIdempSemiring D := addIdempSemiringOfDistribLattice D
    AddIdempSemiring.variety D = AddIdempSemiring.variety (ULift.{u} AddIdempSemiring.D2) := by
  dsimp only
  let _ : AddIdempSemiring D := addIdempSemiringOfDistribLattice D
  refine Set.Subset.antisymm ?_ ?_
  · intro A hA
    rw [AddIdempSemiring.mem_variety_iff] at hA ⊢
    intro eq heq
    apply hA eq
    have hD2 : eq ∈ finEqTheory addIdempSemiring AddIdempSemiring.D2 :=
      mem_finEqTheory_iff.mpr (ulift_satisfiesEquation_iff.mp heq)
    have hder : Derives ((AddIdempSemiring.aiAxioms : Set addIdempSemiring.FinEquation) ∪
        AddIdempSemiring.d2RelAxioms) eq.2.1 eq.2.2 :=
      AddIdempSemiring.isBasisFor_D2.2 eq hD2
    refine Derives.sound (fun ax hax ↦ ?_) hder
    rcases hax with hai | hd2
    · exact AddIdempSemiring.satisfies_aiAxioms ax (Finset.mem_coe.mp hai)
    · simp only [AddIdempSemiring.d2RelAxioms_def, Finset.mem_coe, Finset.mem_insert,
        Finset.mem_singleton] at hd2
      rcases hd2 with rfl | rfl | rfl <;> intro v
      · simp [inf_comm]
      · simp
      · simp
  · obtain ⟨a, b, hab⟩ := exists_pair_ne D
    have hzo : a ⊓ b ≠ a ⊔ b := fun h ↦ hab <| le_antisymm
      (le_sup_left.trans (h.symm.trans_le inf_le_right))
      (le_sup_right.trans (h.symm.trans_le inf_le_left))
    let f : ULift.{u} AddIdempSemiring.D2 → D := fun x ↦
      match x.down with | .zero => a ⊓ b | .one => a ⊔ b
    have hf_inj : Function.Injective f := by
      rintro ⟨x⟩ ⟨y⟩ hxy
      cases x <;> cases y <;> simp only [f] at hxy
      · rfl
      · exact (hzo hxy).elim
      · exact (hzo hxy.symm).elim
      · rfl
    have hf_add : ∀ x y, f (x + y) = f x + f y := by
      rintro ⟨x⟩ ⟨y⟩
      cases x <;> cases y <;> simp only [f, add_addIdempSemiringOfDistribLattice]
      · exact (@sup_idem D _ (a ⊓ b)).symm
      · exact (sup_eq_right.mpr (inf_le_left.trans le_sup_left)).symm
      · exact (sup_eq_left.mpr (inf_le_left.trans le_sup_left)).symm
      · exact (@sup_idem D _ (a ⊔ b)).symm
    have hf_mul : ∀ x y, f (x * y) = f x * f y := by
      rintro ⟨x⟩ ⟨y⟩
      cases x <;> cases y <;> simp only [f, mul_addIdempSemiringOfDistribLattice]
      · exact (@inf_idem D _ (a ⊓ b)).symm
      · exact (inf_eq_left.mpr (inf_le_left.trans le_sup_left)).symm
      · exact (inf_eq_right.mpr (inf_le_left.trans le_sup_left)).symm
      · exact (@inf_idem D _ (a ⊔ b)).symm
    let emb := AddIdempSemiring.mkEmbeddingOfFun f hf_inj hf_add hf_mul
    intro A hA
    rw [AddIdempSemiring.mem_variety_iff] at hA ⊢
    intro eq heq
    exact hA eq (@FirstOrder.Language.Embedding.satisfiesEquation addIdempSemiring D
      (ULift.{u} AddIdempSemiring.D2) _ (@AddIdempSemiring.toStructure _ AddIdempSemiring.instULift)
      emb _ eq.2.1 eq.2.2 heq)

/-- Every nontrivial distributive lattice `D : Type` generates the same ai-semiring variety as
`D2`. -/
theorem variety_distribLattice_eq_D2 (D : Type) [DistribLattice D] [Nontrivial D] :
    let _ : AddIdempSemiring D := addIdempSemiringOfDistribLattice D
    AddIdempSemiring.variety D = AddIdempSemiring.variety AddIdempSemiring.D2 := by
  dsimp only
  let _ : AddIdempSemiring D := addIdempSemiringOfDistribLattice D
  let eUlift := uliftEquiv.{0, 0} AddIdempSemiring.D2
  exact (variety_distribLattice_eq_ulift_D2 D).trans (AddIdempSemiring.variety_eq_of_equiv eUlift)

/-- **Remark 2.8** (universe-polymorphic `ULift` form): For any nontrivial distributive lattice
`D : Type u` and $n \ge 2$,
$\mathsf{V}(\mathbf{M}_n(D)) = \mathsf{V}(\mathbf{M}_n(\mathrm{ULift}(D_2)))$. -/
theorem remark2_8_ulift (n : ℕ) (hn : 2 ≤ n) (D : Type u) [DistribLattice D] [Nontrivial D] :
    let _ : NeZero n := ⟨by omega⟩
    let _ : AddIdempSemiring D := addIdempSemiringOfDistribLattice D
    AddIdempSemiring.variety (Matrix (Fin n) (Fin n) D) =
      AddIdempSemiring.variety (Matrix (Fin n) (Fin n) (ULift.{u} AddIdempSemiring.D2)) := by
  dsimp only
  let _ : NeZero n := ⟨by omega⟩
  let _ : AddIdempSemiring D := addIdempSemiringOfDistribLattice D
  exact theorem2_4 n hn (variety_distribLattice_eq_ulift_D2 D)

/-- **Remark 2.8**: For any nontrivial distributive lattice `D : Type` and $n \ge 2$,
$\mathsf{V}(\mathbf{M}_n(D)) = \mathsf{V}(\mathbf{M}_n(D_2))$. -/
theorem remark2_8 (n : ℕ) (hn : 2 ≤ n) (D : Type) [DistribLattice D] [Nontrivial D] :
    let _ : NeZero n := ⟨by omega⟩
    let _ : AddIdempSemiring D := addIdempSemiringOfDistribLattice D
    AddIdempSemiring.variety (Matrix (Fin n) (Fin n) D) =
      AddIdempSemiring.variety (Matrix (Fin n) (Fin n) AddIdempSemiring.D2) := by
  dsimp only
  let _ : NeZero n := ⟨by omega⟩
  let _ : AddIdempSemiring D := addIdempSemiringOfDistribLattice D
  exact theorem2_4 n hn (variety_distribLattice_eq_D2 D)

/-- **Remark 2.8** (equational-theory form across universes): For any nontrivial distributive
lattice `D : Type u` and $n \ge 2$, $\mathbf{M}_n(D)$ and $\mathbf{M}_n(D_2)$ satisfy the same
finitary identities. -/
theorem remark2_8_finEqTheory (n : ℕ) (hn : 2 ≤ n) (D : Type u) [DistribLattice D] [Nontrivial D] :
    let _ : NeZero n := ⟨by omega⟩
    let _ : AddIdempSemiring D := addIdempSemiringOfDistribLattice D
    finEqTheory addIdempSemiring (Matrix (Fin n) (Fin n) D) =
      finEqTheory addIdempSemiring (Matrix (Fin n) (Fin n) AddIdempSemiring.D2) := by
  dsimp only
  let _ : NeZero n := ⟨by omega⟩
  let _ : AddIdempSemiring D := addIdempSemiringOfDistribLattice D
  let eUlift := uliftEquiv.{0, u} AddIdempSemiring.D2
  have h1 := finEqTheory_eq_of_variety_eq (remark2_8_ulift n hn D)
  rw [(matrixMapEquiv n eUlift).finEqTheory_eq] at h1
  exact h1

/-- Non-vacuity witness for **Remark 2.8**: the three-element chain `Fin 3` is a nontrivial
distributive lattice with
$\mathsf{V}(\mathbf{M}_2(\mathrm{Fin}\; 3)) = \mathsf{V}(\mathbf{M}_2(D_2))$
while $|\mathrm{Fin}\; 3| \ne |D_2|$. -/
theorem remark2_8_witness :
    let _ : AddIdempSemiring (Fin 3) := addIdempSemiringOfDistribLattice (Fin 3)
    AddIdempSemiring.variety (Matrix (Fin 2) (Fin 2) (Fin 3)) =
      AddIdempSemiring.variety (Matrix (Fin 2) (Fin 2) AddIdempSemiring.D2) ∧
      Fintype.card (Fin 3) ≠ Fintype.card AddIdempSemiring.D2 := by
  dsimp only
  let _ : AddIdempSemiring (Fin 3) := addIdempSemiringOfDistribLattice (Fin 3)
  exact ⟨remark2_8 2 (le_refl 2) (Fin 3), by decide⟩

end Remark28

end Papers.arxiv_2607_09677

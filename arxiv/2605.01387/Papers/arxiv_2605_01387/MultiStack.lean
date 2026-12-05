module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ma\l{}gorzata Nowak-K\k{e}pczyk, "Stack
   Constructions and Equality Cases for Laffey's Bound for Maximal Commutative Matrix Algebras",
   arXiv:2605.01387 (v4), https://arxiv.org/abs/2605.01387v4. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4 (licensed
   under Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv_2605_01387/README.md.
-/

public import Papers.arxiv_2605_01387.ReducedCentralizer

/-!
# Multi-Factor Stack Algebras, Stack Theorem, and Parameter Additivity

Formalizes Section 3 (`Stack_simplified.tex`, lines 681--955, `arXiv:2605.01387v4`):
`IsCompatibleThreeLayer`, `multiStackSubalgebra`, `isCubeZeroThreeLayer_multiStackSubalgebra`,
`finrank_multiStackSubalgebra_eq`, `finrank_multiStackSubalgebra`,
`IsRealizableParamType.stack_fin`/`.stack`/`.pow_stack`, and
commutativity/associativity/permutation invariance.
-/

public section

namespace Papers.arxiv_2605_01387

open _root_.Subalgebra _root_.Matrix _root_.IsLocalRing
open scoped Matrix

private lemma in0_eq {a b c : ℕ} (i : Fin a) :
    Matrix.threeLayerIn0 a b c i = Matrix.threeLayerEquiv a b c (.inl (.inl i)) := rfl
private lemma in1_eq {a b c : ℕ} (i : Fin b) :
    Matrix.threeLayerIn1 a b c i = Matrix.threeLayerEquiv a b c (.inl (.inr i)) := rfl
private lemma in2_eq {a b c : ℕ} (i : Fin c) :
    Matrix.threeLayerIn2 a b c i = Matrix.threeLayerEquiv a b c (.inr i) := rfl

private lemma sigma_dite_eq {q : ℕ} {b : Fin q → ℕ} {T : Type*} {i j : Fin q}
    {r : Fin (b j)} (f : Fin (b i) → T) (z : T) {p : Σ k, Fin (b k)} (hp : p = ⟨j, r⟩) :
    (if h : p.1 = i then f (p.2.cast (congrArg b h)) else z) =
      if h : j = i then f (r.cast (congrArg b h)) else z := by subst hp; rfl

private lemma algEquiv_funCongrLeft_apply {K : Type*} [CommRing K] {n m : ℕ} (σ : Fin n ≃ Fin m)
    (M : Matrix (Fin n) (Fin n) K) (i j : Fin m) :
    Matrix.algEquivOfLinearEquiv (LinearEquiv.funCongrLeft K K σ.symm) M i j =
      M (σ.symm i) (σ.symm j) := by
  have h := congrFun (Matrix.algEquivOfLinearEquiv_mulVec
    (LinearEquiv.funCongrLeft K K σ.symm) M (Pi.single (σ.symm j) (1 : K))) i
  rw [show (LinearEquiv.funCongrLeft K K σ.symm) (Pi.single (σ.symm j) (1 : K)) = Pi.single j 1 by
    ext x; simp [LinearEquiv.funCongrLeft, Pi.single_apply, σ.symm.injective.eq_iff],
    Matrix.mulVec_single_one] at h
  simpa [LinearEquiv.funCongrLeft, Matrix.mulVec_single_one] using h

/-! ### 1. Multi-Factor Middle Block Equivalences and Concatenation -/

section MultiBlock

/-- Canonical middle-layer index equivalence `(Σ i : Fin q, Fin (b i)) ≃ Fin (∑ i, b i)`. -/
@[expose] def multiStackEquiv {q : ℕ} (b : Fin q → ℕ) :
    (Σ i : Fin q, Fin (b i)) ≃ Fin (∑ i, b i) := finSigmaFinEquiv

/-- Vertical concatenation of `(b i × a)` blocks into a `((∑ i, b i) × a)` matrix. -/
@[expose] def multiStackFromRows {R : Type*} {q a : ℕ} {b : Fin q → ℕ}
    (A : ∀ i : Fin q, Matrix (Fin (b i)) (Fin a) R) : Matrix (Fin (∑ i, b i)) (Fin a) R :=
  Matrix.of fun r j ↦ A ((multiStackEquiv b).symm r).1 ((multiStackEquiv b).symm r).2 j

/-- Horizontal concatenation of `(c × b i)` blocks into a `(c × (∑ i, b i))` matrix. -/
@[expose] def multiStackFromCols {R : Type*} {q c : ℕ} {b : Fin q → ℕ}
    (B : ∀ i : Fin q, Matrix (Fin c) (Fin (b i)) R) : Matrix (Fin c) (Fin (∑ i, b i)) R :=
  Matrix.of fun r col ↦ B ((multiStackEquiv b).symm col).1 r ((multiStackEquiv b).symm col).2

/-- Extract the `i`-th row block of a `((∑ j, b j) × a)` matrix. -/
@[expose] def multiStackToRowBlock {R : Type*} {q a : ℕ} {b : Fin q → ℕ}
    (M : Matrix (Fin (∑ j, b j)) (Fin a) R) (i : Fin q) : Matrix (Fin (b i)) (Fin a) R :=
  Matrix.of fun r j ↦ M (multiStackEquiv b ⟨i, r⟩) j

/-- Extract the `i`-th column block of a `(c × (∑ j, b j))` matrix. -/
@[expose] def multiStackToColBlock {R : Type*} {q c : ℕ} {b : Fin q → ℕ}
    (M : Matrix (Fin c) (Fin (∑ j, b j)) R) (i : Fin q) : Matrix (Fin c) (Fin (b i)) R :=
  Matrix.of fun r j ↦ M r (multiStackEquiv b ⟨i, j⟩)

/-- Place a `(b i × a)` block at middle summand `i`, with zeros elsewhere. -/
@[expose] def multiStackSingleRow {R : Type*} [Zero R] {q a : ℕ} {b : Fin q → ℕ} (i : Fin q)
    (M : Matrix (Fin (b i)) (Fin a) R) : Matrix (Fin (∑ j, b j)) (Fin a) R :=
  Matrix.of fun r u ↦ if h : ((multiStackEquiv b).symm r).1 = i then
    M (((multiStackEquiv b).symm r).2.cast (congrArg b h)) u else 0

/-- Place a `(c × b i)` block at middle summand `i`, with zeros elsewhere. -/
@[expose] def multiStackSingleCol {R : Type*} [Zero R] {q c : ℕ} {b : Fin q → ℕ} (i : Fin q)
    (M : Matrix (Fin c) (Fin (b i)) R) : Matrix (Fin c) (Fin (∑ j, b j)) R :=
  Matrix.of fun r col ↦ if h : ((multiStackEquiv b).symm col).1 = i then
    M r (((multiStackEquiv b).symm col).2.cast (congrArg b h)) else 0

section MultiBlockEval
variable {R M : Type*} {q a c : ℕ} {b : Fin q → ℕ}

@[simp, grind =] theorem multiStackFromRows_apply_equiv
    (A : ∀ i : Fin q, Matrix (Fin (b i)) (Fin a) R) (i : Fin q) (r : Fin (b i)) (j : Fin a) :
    multiStackFromRows A (multiStackEquiv b ⟨i, r⟩) j = A i r j := by
  dsimp [multiStackFromRows]; rw [Equiv.symm_apply_apply]
@[simp, grind =] theorem multiStackFromCols_apply_equiv
    (B : ∀ i : Fin q, Matrix (Fin c) (Fin (b i)) R) (r : Fin c) (i : Fin q) (j : Fin (b i)) :
    multiStackFromCols B r (multiStackEquiv b ⟨i, j⟩) = B i r j := by
  dsimp [multiStackFromCols]; rw [Equiv.symm_apply_apply]
@[simp, grind =] theorem multiStackToRowBlock_apply (X : Matrix (Fin (∑ j, b j)) (Fin a) R)
    (i : Fin q) (r : Fin (b i)) (j : Fin a) :
    multiStackToRowBlock X i r j = X (multiStackEquiv b ⟨i, r⟩) j := rfl
@[simp, grind =] theorem multiStackToColBlock_apply (X : Matrix (Fin c) (Fin (∑ j, b j)) R)
    (i : Fin q) (r : Fin c) (j : Fin (b i)) :
    multiStackToColBlock X i r j = X r (multiStackEquiv b ⟨i, j⟩) := rfl
@[simp] theorem multiStackFromRows_multiStackToRowBlock (X : Matrix (Fin (∑ j, b j)) (Fin a) R) :
    multiStackFromRows (multiStackToRowBlock X) = X := by
  ext r j; obtain ⟨⟨i, r₀⟩, rfl⟩ := (multiStackEquiv b).surjective r; simp
@[simp] theorem multiStackFromCols_multiStackToColBlock (X : Matrix (Fin c) (Fin (∑ j, b j)) R) :
    multiStackFromCols (multiStackToColBlock X) = X := by
  ext r j; obtain ⟨⟨i, j₀⟩, rfl⟩ := (multiStackEquiv b).surjective j; simp
@[simp] theorem multiStackFromRows_zero [Zero R] :
    multiStackFromRows (fun i : Fin q ↦ (0 : Matrix (Fin (b i)) (Fin a) R)) = 0 := by
  ext r j; obtain ⟨⟨i, r₀⟩, rfl⟩ := (multiStackEquiv b).surjective r; simp
@[simp] theorem multiStackFromCols_zero [Zero R] :
    multiStackFromCols (fun i : Fin q ↦ (0 : Matrix (Fin c) (Fin (b i)) R)) = 0 := by
  ext r j; obtain ⟨⟨i, j₀⟩, rfl⟩ := (multiStackEquiv b).surjective j; simp
@[simp] theorem multiStackFromRows_add [Add R] (A A' : ∀ i : Fin q, Matrix (Fin (b i)) (Fin a) R) :
    multiStackFromRows A + multiStackFromRows A' = multiStackFromRows (fun i ↦ A i + A' i) := by
  ext r j; obtain ⟨⟨i, r₀⟩, rfl⟩ := (multiStackEquiv b).surjective r; simp
@[simp] theorem multiStackFromCols_add [Add R] (B B' : ∀ i : Fin q, Matrix (Fin c) (Fin (b i)) R) :
    multiStackFromCols B + multiStackFromCols B' = multiStackFromCols (fun i ↦ B i + B' i) := by
  ext r j; obtain ⟨⟨i, j₀⟩, rfl⟩ := (multiStackEquiv b).surjective j; simp
@[simp] theorem multiStackFromRows_smul [SMul R M] (r : R)
    (A : ∀ i : Fin q, Matrix (Fin (b i)) (Fin a) M) :
    r • multiStackFromRows A = multiStackFromRows (fun i ↦ r • A i) := by
  ext row j; obtain ⟨⟨i, r₀⟩, rfl⟩ := (multiStackEquiv b).surjective row; simp
@[simp] theorem multiStackFromCols_smul [SMul R M] (r : R)
    (B : ∀ i : Fin q, Matrix (Fin c) (Fin (b i)) M) :
    r • multiStackFromCols B = multiStackFromCols (fun i ↦ r • B i) := by
  ext row j; obtain ⟨⟨i, j₀⟩, rfl⟩ := (multiStackEquiv b).surjective j; simp
@[simp] theorem multiStackSingleRow_apply_equiv [Zero R] (i : Fin q)
    (X : Matrix (Fin (b i)) (Fin a) R) (j : Fin q) (r : Fin (b j)) (u : Fin a) :
    multiStackSingleRow i X (multiStackEquiv b ⟨j, r⟩) u =
      if h : j = i then X (r.cast (congrArg b h)) u else 0 :=
  sigma_dite_eq (fun s ↦ X s u) 0 (Equiv.symm_apply_apply (multiStackEquiv b) ⟨j, r⟩)
@[simp] theorem multiStackSingleCol_apply_equiv [Zero R] (i : Fin q)
    (X : Matrix (Fin c) (Fin (b i)) R) (r : Fin c) (j : Fin q) (u : Fin (b j)) :
    multiStackSingleCol i X r (multiStackEquiv b ⟨j, u⟩) =
      if h : j = i then X r (u.cast (congrArg b h)) else 0 :=
  sigma_dite_eq (fun s ↦ X r s) 0 (Equiv.symm_apply_apply (multiStackEquiv b) ⟨j, u⟩)
theorem sum_multiStackSingleRow [AddCommMonoid R] (A : ∀ i : Fin q, Matrix (Fin (b i)) (Fin a) R) :
    ∑ i : Fin q, multiStackSingleRow i (A i) = multiStackFromRows A := by
  ext r u; obtain ⟨⟨i₀, r₀⟩, rfl⟩ := (multiStackEquiv b).surjective r
  simp only [Matrix.sum_apply, multiStackSingleRow_apply_equiv, multiStackFromRows_apply_equiv]
  rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ by simp [Ne.symm hi]) (by simp)]; simp
theorem sum_multiStackSingleCol [AddCommMonoid R] (B : ∀ i : Fin q, Matrix (Fin c) (Fin (b i)) R) :
    ∑ i : Fin q, multiStackSingleCol i (B i) = multiStackFromCols B := by
  ext r u; obtain ⟨⟨i₀, u₀⟩, rfl⟩ := (multiStackEquiv b).surjective u
  simp only [Matrix.sum_apply, multiStackSingleCol_apply_equiv, multiStackFromCols_apply_equiv]
  rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ by simp [Ne.symm hi]) (by simp)]; simp
@[simp] theorem multiStackFromCols_mul_multiStackFromRows [NonUnitalNonAssocSemiring R]
    (B : ∀ i : Fin q, Matrix (Fin c) (Fin (b i)) R)
    (A : ∀ i : Fin q, Matrix (Fin (b i)) (Fin a) R) :
    multiStackFromCols B * multiStackFromRows A = ∑ i : Fin q, B i * A i := by
  ext r j; rw [Matrix.mul_apply, ← Equiv.sum_comp (multiStackEquiv b), Fintype.sum_sigma,
    Matrix.sum_apply]; exact Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.mul_apply]
@[simp] theorem multiStackFromCols_mul_singleRow [NonUnitalNonAssocSemiring R]
    (B : ∀ i : Fin q, Matrix (Fin c) (Fin (b i)) R) (i : Fin q) (X : Matrix (Fin (b i)) (Fin a) R) :
    multiStackFromCols B * multiStackSingleRow i X = B i * X := by
  ext r u; rw [Matrix.mul_apply, ← Equiv.sum_comp (multiStackEquiv b), Fintype.sum_sigma,
    Finset.sum_eq_single i (fun j _ hj ↦ Finset.sum_eq_zero fun s _ ↦ by simp [hj]) (by simp)]
  simp [Matrix.mul_apply]
@[simp] theorem singleCol_mul_multiStackFromRows [NonUnitalNonAssocSemiring R] (i : Fin q)
    (Y : Matrix (Fin c) (Fin (b i)) R) (A : ∀ j : Fin q, Matrix (Fin (b j)) (Fin a) R) :
    multiStackSingleCol i Y * multiStackFromRows A = Y * A i := by
  ext r u; rw [Matrix.mul_apply, ← Equiv.sum_comp (multiStackEquiv b), Fintype.sum_sigma,
    Finset.sum_eq_single i (fun j _ hj ↦ Finset.sum_eq_zero fun s _ ↦ by simp [hj]) (by simp)]
  simp [Matrix.mul_apply]
@[simp] theorem singleCol_mul_singleRow_same [NonUnitalNonAssocSemiring R] (i : Fin q)
    (Y : Matrix (Fin c) (Fin (b i)) R) (X : Matrix (Fin (b i)) (Fin a) R) :
    multiStackSingleCol i Y * multiStackSingleRow i X = Y * X := by
  ext r u; rw [Matrix.mul_apply, ← Equiv.sum_comp (multiStackEquiv b), Fintype.sum_sigma,
    Finset.sum_eq_single i (fun j _ hj ↦ Finset.sum_eq_zero fun s _ ↦ by simp [hj]) (by simp)]
  simp [Matrix.mul_apply]
theorem singleCol_mul_singleRow_ne [NonUnitalNonAssocSemiring R] {i j : Fin q} (hij : i ≠ j)
    (Y : Matrix (Fin c) (Fin (b i)) R) (X : Matrix (Fin (b j)) (Fin a) R) :
    multiStackSingleCol i Y * multiStackSingleRow j X = 0 := by
  ext r u; rw [Matrix.mul_apply, ← Equiv.sum_comp (multiStackEquiv b), Fintype.sum_sigma,
    Matrix.zero_apply]
  exact Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun s _ ↦ by
    by_cases hki : k = i <;> [subst hki; simp [hki]]; simp [hij]

end MultiBlockEval
end MultiBlock

/-! ### 2. Compatible Three-Layer Algebras and Multi-Factor Stack Algebra -/

section StackDef

/-- Lift a middle-layer equivalence `τ : Fin s₁ ≃ Fin s₂` to `Fin (a + s₁ + c) ≃ Fin (a + s₂ + c)`.
-/
@[expose] def threeLayerCongrMid {a s₁ s₂ c : ℕ} (τ : Fin s₁ ≃ Fin s₂) :
    Fin (a + s₁ + c) ≃ Fin (a + s₂ + c) :=
  ((Matrix.threeLayerEquiv a s₁ c).symm.trans
    (((Equiv.refl (Fin a)).sumCongr τ).sumCongr (Equiv.refl (Fin c)))).trans
    (Matrix.threeLayerEquiv a s₂ c)

private lemma algEquiv_threeLayerCongrMid_eq {K : Type*} [CommRing K] {a s₁ s₂ c : ℕ}
    (τ : Fin s₁ ≃ Fin s₂) {α : K} {A₁ : Matrix (Fin s₁) (Fin a) K}
    {B₁ : Matrix (Fin c) (Fin s₁) K} {A₂ : Matrix (Fin s₂) (Fin a) K}
    {B₂ : Matrix (Fin c) (Fin s₂) K} {S : Matrix (Fin c) (Fin a) K}
    (hA : ∀ r u, A₁ (τ.symm r) u = A₂ r u) (hB : ∀ r u, B₁ r (τ.symm u) = B₂ r u) :
    (Matrix.algEquivOfLinearEquiv (LinearEquiv.funCongrLeft K K
        (threeLayerCongrMid τ).symm)).toAlgHom (Matrix.threeLayerMatrix a s₁ c α A₁ B₁ S) =
      Matrix.threeLayerMatrix a s₂ c α A₂ B₂ S := by
  apply Matrix.threeLayer_mat_ext <;> intro i j <;>
    rw [AlgEquiv.toAlgHom_apply, algEquiv_funCongrLeft_apply]
  · simp [threeLayerCongrMid, in0_eq, Matrix.threeLayerMatrix_def]
  · simp [threeLayerCongrMid, in0_eq, in1_eq, Matrix.threeLayerMatrix_def]
  · simp [threeLayerCongrMid, in0_eq, in2_eq, Matrix.threeLayerMatrix_def]
  · simp [threeLayerCongrMid, in0_eq, in1_eq, Matrix.threeLayerMatrix_def, hA]
  · simp [threeLayerCongrMid, in1_eq, Matrix.threeLayerMatrix_def]
  · simp [threeLayerCongrMid, in1_eq, in2_eq, Matrix.threeLayerMatrix_def]
  · simp [threeLayerCongrMid, in0_eq, in2_eq, Matrix.threeLayerMatrix_def]
  · simp [threeLayerCongrMid, in1_eq, in2_eq, Matrix.threeLayerMatrix_def, hB]
  · simp [threeLayerCongrMid, in2_eq, Matrix.threeLayerMatrix_def]

/-- **Definition.** Compatibility of three-layer algebras
sharing the same outer layers `U = K^a` and `Z = K^c`. -/
def IsCompatibleThreeLayer {K : Type*} [CommRing K] {a c q : ℕ} {b : Fin q → ℕ}
    (A : ∀ i : Fin q, Subalgebra K (Matrix (Fin (a + b i + c)) (Fin (a + b i + c)) K)) :
    Prop := ∀ i : Fin q, A i ≤ Matrix.threeLayerAmbientSubalgebra K a (b i) c ∧
  Matrix.threeLayerSocleSubalgebra K a (b i) c ≤ A i

theorem isCompatibleThreeLayer_def {K : Type*} [CommRing K] {a c q : ℕ} {b : Fin q → ℕ}
    (A : ∀ i : Fin q, Subalgebra K (Matrix (Fin (a + b i + c)) (Fin (a + b i + c)) K)) :
    IsCompatibleThreeLayer A ↔ ∀ i : Fin q, A i ≤ Matrix.threeLayerAmbientSubalgebra K a (b i) c ∧
      Matrix.threeLayerSocleSubalgebra K a (b i) c ≤ A i := by rfl

@[simp, grind =] theorem isCompatibleThreeLayer_iff {K : Type*} [CommRing K] {a c q : ℕ}
    {b : Fin q → ℕ}
    (A : ∀ i : Fin q, Subalgebra K (Matrix (Fin (a + b i + c)) (Fin (a + b i + c)) K)) :
    IsCompatibleThreeLayer A ↔ ∀ i : Fin q, A i ≤ Matrix.threeLayerAmbientSubalgebra K a (b i) c ∧
      Matrix.threeLayerSocleSubalgebra K a (b i) c ≤ A i := by rfl

/-- **Definition.** Multi-factor stack `A_0 ⋆ ... ⋆ A_{q-1}`. -/
def multiStackSubalgebra {K : Type*} [CommRing K] {a c q : ℕ} {b : Fin q → ℕ}
    (A : ∀ i : Fin q, Subalgebra K (Matrix (Fin (a + b i + c)) (Fin (a + b i + c)) K)) :
    Subalgebra K (Matrix (Fin (a + (∑ i, b i) + c)) (Fin (a + (∑ i, b i) + c)) K) where
  carrier := { M | ∃ (α : K) (A_blk : ∀ i : Fin q, Matrix (Fin (b i)) (Fin a) K)
      (B_blk : ∀ i : Fin q, Matrix (Fin c) (Fin (b i)) K) (S : Matrix (Fin c) (Fin a) K),
      (∀ i : Fin q, Matrix.threeLayerMatrix a (b i) c 0 (A_blk i) (B_blk i) 0 ∈ A i) ∧
      M = Matrix.threeLayerMatrix a (∑ i, b i) c α
        (multiStackFromRows A_blk) (multiStackFromCols B_blk) S }
  mul_mem' := by
    rintro _ _ ⟨α, A₁, B₁, S, h1, rfl⟩ ⟨α', A₂, B₂, S', h2, rfl⟩
    refine ⟨α * α', fun i ↦ α • A₂ i + α' • A₁ i, fun i ↦ α • B₂ i + α' • B₁ i,
      α • S' + α' • S + ∑ i, B₁ i * A₂ i, fun i ↦ ?_, by simp⟩
    simpa only [Matrix.threeLayerMatrix_add, Matrix.threeLayerMatrix_smul, smul_zero, add_zero]
      using (A i).add_mem ((A i).smul_mem (h2 i) α) ((A i).smul_mem (h1 i) α')
  one_mem' := ⟨1, fun _ ↦ 0, fun _ ↦ 0, 0, fun i ↦ by simp, by simp⟩
  add_mem' := by
    rintro _ _ ⟨α, A₁, B₁, S, h1, rfl⟩ ⟨α', A₂, B₂, S', h2, rfl⟩
    refine ⟨α + α', fun i ↦ A₁ i + A₂ i, fun i ↦ B₁ i + B₂ i, S + S', fun i ↦ ?_, by simp⟩
    simpa only [Matrix.threeLayerMatrix_add, add_zero] using (A i).add_mem (h1 i) (h2 i)
  zero_mem' := ⟨0, fun _ ↦ 0, fun _ ↦ 0, 0, fun i ↦ by simp, by simp⟩
  algebraMap_mem' r := ⟨r, fun _ ↦ 0, fun _ ↦ 0, 0, fun i ↦ by simp,
    by simp [Matrix.algebraMap_eq_threeLayerMatrix]⟩

@[simp, grind =] theorem mem_multiStackSubalgebra_iff {K : Type*} [CommRing K] {a c q : ℕ}
    {b : Fin q → ℕ}
    {A : ∀ i : Fin q, Subalgebra K (Matrix (Fin (a + b i + c)) (Fin (a + b i + c)) K)}
    {M : Matrix (Fin (a + (∑ i, b i) + c)) (Fin (a + (∑ i, b i) + c)) K} :
    M ∈ multiStackSubalgebra A ↔ ∃ (α : K) (A_blk : ∀ i : Fin q, Matrix (Fin (b i)) (Fin a) K)
      (B_blk : ∀ i : Fin q, Matrix (Fin c) (Fin (b i)) K) (S : Matrix (Fin c) (Fin a) K),
      (∀ i : Fin q, Matrix.threeLayerMatrix a (b i) c 0 (A_blk i) (B_blk i) 0 ∈ A i) ∧
      M = Matrix.threeLayerMatrix a (∑ i, b i) c α
        (multiStackFromRows A_blk) (multiStackFromCols B_blk) S := by rfl

theorem multiStackSubalgebra_le_threeLayerAmbient {K : Type*} [CommRing K] {a c q : ℕ}
    {b : Fin q → ℕ}
    (A : ∀ i : Fin q, Subalgebra K (Matrix (Fin (a + b i + c)) (Fin (a + b i + c)) K)) :
    multiStackSubalgebra A ≤ Matrix.threeLayerAmbientSubalgebra K a (∑ i, b i) c :=
  fun _ ⟨α, _, _, S, _, h⟩ ↦ ⟨α, _, _, S, h⟩

theorem threeLayerSocleSubalgebra_le_multiStackSubalgebra {K : Type*} [CommRing K] {a c q : ℕ}
    {b : Fin q → ℕ}
    (A : ∀ i : Fin q, Subalgebra K (Matrix (Fin (a + b i + c)) (Fin (a + b i + c)) K)) :
    Matrix.threeLayerSocleSubalgebra K a (∑ i, b i) c ≤ multiStackSubalgebra A :=
  Matrix.threeLayerSocleSubalgebra_le_iff.mpr fun S ↦
    ⟨0, fun _ ↦ 0, fun _ ↦ 0, S, fun i ↦ by simp, by simp⟩

theorem isMulCommutative_multiStackSubalgebra {K : Type*} [CommRing K] {a c q : ℕ}
    {b : Fin q → ℕ}
    (A : ∀ i : Fin q, Subalgebra K (Matrix (Fin (a + b i + c)) (Fin (a + b i + c)) K))
    [∀ i, IsMulCommutative (A i)] : IsMulCommutative (multiStackSubalgebra A) := by
  refine IsMulCommutative.of_comm fun x y ↦ Subtype.ext ?_
  obtain ⟨α, A₁, B₁, S, hx, hx_eq⟩ := mem_multiStackSubalgebra_iff.mp x.2
  obtain ⟨α', A₂, B₂, S', hy, hy_eq⟩ := mem_multiStackSubalgebra_iff.mp y.2
  simp only [Subalgebra.coe_mul, hx_eq, hy_eq, Matrix.threeLayerMatrix_mul,
    multiStackFromCols_mul_multiStackFromRows]
  have hsum : ∑ i, B₁ i * A₂ i = ∑ i, B₂ i * A₁ i := Finset.sum_congr rfl fun i _ ↦ by
    have hc := setLike_mul_comm (hx i) (hy i)
    simp only [Matrix.threeLayerMatrix_mul, zero_mul, zero_smul, add_zero] at hc
    simpa using congrArg Matrix.threeLayerBlock20 hc
  rw [mul_comm α α', hsum]; congr 1 <;> [exact add_comm _ _; exact add_comm _ _; abel]

theorem isLocalRing_multiStackSubalgebra {K : Type*} [Field K] {a c q : ℕ} {b : Fin q → ℕ}
    (A : ∀ i : Fin q, Subalgebra K (Matrix (Fin (a + b i + c)) (Fin (a + b i + c)) K))
    [∀ i, IsMulCommutative (A i)] (hn : 1 ≤ a + (∑ i, b i) + c) :
    IsLocalRing (multiStackSubalgebra A) := by
  have := isMulCommutative_multiStackSubalgebra A
  exact Matrix.isLocalRing_of_le_threeLayerAmbient _ (multiStackSubalgebra_le_threeLayerAmbient A)
    hn

theorem bijective_residueField_multiStackSubalgebra {K : Type*} [Field K] {a c q : ℕ}
    {b : Fin q → ℕ}
    (A : ∀ i : Fin q, Subalgebra K (Matrix (Fin (a + b i + c)) (Fin (a + b i + c)) K))
    (hn : 1 ≤ a + (∑ i, b i) + c) [IsMulCommutative (multiStackSubalgebra A)]
    [IsLocalRing (multiStackSubalgebra A)] :
    open scoped IsMulCommutative in
    Function.Bijective (algebraMap K (IsLocalRing.ResidueField (multiStackSubalgebra A))) := by
  open scoped IsMulCommutative in
  refine ⟨(algebraMap K (IsLocalRing.ResidueField (multiStackSubalgebra A))).injective, fun y ↦ ?_⟩
  obtain ⟨R, rfl⟩ := IsLocalRing.residue_surjective y
  obtain ⟨α, A_blk, B_blk, S, _, hR⟩ := R.2
  have hnil : IsNilpotent (R - algebraMap K (multiStackSubalgebra A) α) := ⟨3, Subtype.ext (by
    simpa [hR] using Matrix.threeLayerMatrix_sub_scalar_cube_eq_zero a (∑ i, b i) c α
      (multiStackFromRows A_blk) (multiStackFromCols B_blk) S)⟩
  have hnt : Nontrivial (multiStackSubalgebra A) := nontrivial_of_ne 0 1 fun h01 ↦
    zero_ne_one (congrFun (congrFun (congrArg Subtype.val h01) ⟨0, hn⟩) ⟨0, hn⟩)
  refine ⟨α, ?_⟩
  change IsLocalRing.residue _ (algebraMap K (multiStackSubalgebra A) α) = IsLocalRing.residue _ R
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
  simpa using (IsLocalRing.maximalIdeal (multiStackSubalgebra A)).neg_mem
    ((IsLocalRing.mem_maximalIdeal _).mpr hnil.not_isUnit)

/-- Combined `(1, 0)` generator blocks of a multi-factor generator family. -/
@[expose] def multiStackGenA {R : Type*} [Zero R] {q a : ℕ} {b d : Fin q → ℕ}
    (A : ∀ i : Fin q, Fin (d i) → Matrix (Fin (b i)) (Fin a) R) :
    Fin (∑ i, d i) → Matrix (Fin (∑ i, b i)) (Fin a) R :=
  fun k ↦ multiStackSingleRow ((multiStackEquiv d).symm k).1
    (A ((multiStackEquiv d).symm k).1 ((multiStackEquiv d).symm k).2)

/-- Combined `(2, 1)` generator blocks of a multi-factor generator family. -/
@[expose] def multiStackGenB {R : Type*} [Zero R] {q c : ℕ} {b d : Fin q → ℕ}
    (B : ∀ i : Fin q, Fin (d i) → Matrix (Fin c) (Fin (b i)) R) :
    Fin (∑ i, d i) → Matrix (Fin c) (Fin (∑ i, b i)) R :=
  fun k ↦ multiStackSingleCol ((multiStackEquiv d).symm k).1
    (B ((multiStackEquiv d).symm k).1 ((multiStackEquiv d).symm k).2)

@[simp, grind =] theorem multiStackGenA_apply_equiv {R : Type*} [Zero R] {q a : ℕ}
    {b d : Fin q → ℕ} (A : ∀ i : Fin q, Fin (d i) → Matrix (Fin (b i)) (Fin a) R)
    (i : Fin q) (j : Fin (d i)) :
    multiStackGenA A (multiStackEquiv d ⟨i, j⟩) = multiStackSingleRow i (A i j) := by
  dsimp [multiStackGenA]; rw [Equiv.symm_apply_apply]

@[simp, grind =] theorem multiStackGenB_apply_equiv {R : Type*} [Zero R] {q c : ℕ}
    {b d : Fin q → ℕ} (B : ∀ i : Fin q, Fin (d i) → Matrix (Fin c) (Fin (b i)) R)
    (i : Fin q) (j : Fin (d i)) :
    multiStackGenB B (multiStackEquiv d ⟨i, j⟩) = multiStackSingleCol i (B i j) := by
  dsimp [multiStackGenB]; rw [Equiv.symm_apply_apply]

/-- Stack of generator three-layer subalgebras `threeLayerGenSubalgebra (A i) (B i)`. -/
def multiStackGenSubalgebra {K : Type*} [CommRing K] {q a c : ℕ} {b d : Fin q → ℕ}
    (A : ∀ i : Fin q, Fin (d i) → Matrix (Fin (b i)) (Fin a) K)
    (B : ∀ i : Fin q, Fin (d i) → Matrix (Fin c) (Fin (b i)) K) :
    Subalgebra K (Matrix (Fin (a + (∑ i, b i) + c)) (Fin (a + (∑ i, b i) + c)) K) :=
  multiStackSubalgebra (fun i ↦ Matrix.threeLayerGenSubalgebra (A i) (B i))

theorem multiStackGenSubalgebra_def {K : Type*} [CommRing K] {q a c : ℕ} {b d : Fin q → ℕ}
    (A : ∀ i : Fin q, Fin (d i) → Matrix (Fin (b i)) (Fin a) K)
    (B : ∀ i : Fin q, Fin (d i) → Matrix (Fin c) (Fin (b i)) K) : multiStackGenSubalgebra A B =
      multiStackSubalgebra (fun i ↦ Matrix.threeLayerGenSubalgebra (A i) (B i)) := by rfl

private lemma sum_smul_multiStackGenA {K : Type*} [CommRing K] {q a : ℕ} {b d : Fin q → ℕ}
    (A : ∀ i : Fin q, Fin (d i) → Matrix (Fin (b i)) (Fin a) K) (v : Fin (∑ i, d i) → K) :
    ∑ k, v k • multiStackGenA A k =
      multiStackFromRows (fun i ↦ ∑ j : Fin (d i), v (multiStackEquiv d ⟨i, j⟩) • A i j) := by
  rw [← sum_multiStackSingleRow, ← Equiv.sum_comp (multiStackEquiv d), Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ext r u; obtain ⟨⟨j, r₀⟩, rfl⟩ := (multiStackEquiv b).surjective r; simp [Matrix.sum_apply]

private lemma sum_smul_multiStackGenB {K : Type*} [CommRing K] {q c : ℕ} {b d : Fin q → ℕ}
    (B : ∀ i : Fin q, Fin (d i) → Matrix (Fin c) (Fin (b i)) K) (v : Fin (∑ i, d i) → K) :
    ∑ k, v k • multiStackGenB B k =
      multiStackFromCols (fun i ↦ ∑ j : Fin (d i), v (multiStackEquiv d ⟨i, j⟩) • B i j) := by
  rw [← sum_multiStackSingleCol, ← Equiv.sum_comp (multiStackEquiv d), Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ext r u; obtain ⟨⟨j, u₀⟩, rfl⟩ := (multiStackEquiv b).surjective u; simp [Matrix.sum_apply]

/-- The stack of `threeLayerGenSubalgebra (A i) (B i)` equals `threeLayerGenSubalgebra` on
`(multiStackGenA A, multiStackGenB B)`. -/
theorem multiStackGenSubalgebra_eq_threeLayerGenSubalgebra {K : Type*} [CommRing K] {q a c : ℕ}
    {b d : Fin q → ℕ} (A : ∀ i : Fin q, Fin (d i) → Matrix (Fin (b i)) (Fin a) K)
    (B : ∀ i : Fin q, Fin (d i) → Matrix (Fin c) (Fin (b i)) K) : multiStackGenSubalgebra A B =
      Matrix.threeLayerGenSubalgebra (multiStackGenA A) (multiStackGenB B) := by
  rw [multiStackGenSubalgebra_def]; apply le_antisymm
  · rintro M ⟨α, A_blk, B_blk, S, hmem, rfl⟩; choose α₀ v₀ S₀ hv using hmem
    let v : Fin (∑ i, d i) → K :=
      fun k ↦ v₀ ((multiStackEquiv d).symm k).1 ((multiStackEquiv d).symm k).2
    have hA : multiStackFromRows A_blk = ∑ k, v k • multiStackGenA A k := by
      rw [sum_smul_multiStackGenA]; congr 1; funext i
      have hv_eq (j : Fin (d i)) : v (multiStackEquiv d ⟨i, j⟩) = v₀ i j := by
        dsimp only [v]; rw [Equiv.symm_apply_apply]
      rw [Finset.sum_congr rfl fun j _ ↦ by rw [hv_eq j]]
      simpa only [Matrix.threeLayerBlock10_threeLayerMatrix] using
        congrArg Matrix.threeLayerBlock10 (hv i)
    have hB : multiStackFromCols B_blk = ∑ k, v k • multiStackGenB B k := by
      rw [sum_smul_multiStackGenB]; congr 1; funext i
      have hv_eq (j : Fin (d i)) : v (multiStackEquiv d ⟨i, j⟩) = v₀ i j := by
        dsimp only [v]; rw [Equiv.symm_apply_apply]
      rw [Finset.sum_congr rfl fun j _ ↦ by rw [hv_eq j]]
      simpa only [Matrix.threeLayerBlock21_threeLayerMatrix] using
        congrArg Matrix.threeLayerBlock21 (hv i)
    exact ⟨α, v, S, by rw [hA, hB]⟩
  · rintro M ⟨α, v, S, rfl⟩
    refine ⟨α, fun i ↦ ∑ j, v (multiStackEquiv d ⟨i, j⟩) • A i j,
      fun i ↦ ∑ j, v (multiStackEquiv d ⟨i, j⟩) • B i j, S,
      fun i ↦ ⟨0, fun j ↦ v (multiStackEquiv d ⟨i, j⟩), 0, rfl⟩,
      by rw [← sum_smul_multiStackGenA, ← sum_smul_multiStackGenB]⟩

/-- Algebra equivalence between `multiStackGenSubalgebra A B` and `threeLayerGenSubalgebra`. -/
noncomputable def multiStackGenAlgEquiv {K : Type*} [CommRing K] {q a c : ℕ} {b d : Fin q → ℕ}
    (A : ∀ i : Fin q, Fin (d i) → Matrix (Fin (b i)) (Fin a) K)
    (B : ∀ i : Fin q, Fin (d i) → Matrix (Fin c) (Fin (b i)) K) :
    multiStackGenSubalgebra A B ≃ₐ[K]
      Matrix.threeLayerGenSubalgebra (multiStackGenA A) (multiStackGenB B) :=
  Subalgebra.equivOfEq _ _ (multiStackGenSubalgebra_eq_threeLayerGenSubalgebra A B)

/-- Package a pair `(A₁, A₂)` as a `Fin 2`-indexed family for `multiStackSubalgebra`. -/
def binaryStackFamily {K : Type*} [CommRing K] {a b₁ b₂ c : ℕ}
    (A₁ : Subalgebra K (Matrix (Fin (a + b₁ + c)) (Fin (a + b₁ + c)) K))
    (A₂ : Subalgebra K (Matrix (Fin (a + b₂ + c)) (Fin (a + b₂ + c)) K)) :
    ∀ i : Fin 2, Subalgebra K (Matrix (Fin (a + ![b₁, b₂] i + c)) (Fin (a + ![b₁, b₂] i + c)) K)
  | ⟨0, _⟩ => A₁ | ⟨1, _⟩ => A₂

/-- For `q = 2`, `multiStackSubalgebra` is conjugate via `Matrix.algEquivOfLinearEquiv` to
`Matrix.stackSubalgebra`. -/
theorem binaryStackFamily_map_eq {K : Type*} [CommRing K] {a b₁ b₂ c : ℕ}
    (A₁ : Subalgebra K (Matrix (Fin (a + b₁ + c)) (Fin (a + b₁ + c)) K))
    (A₂ : Subalgebra K (Matrix (Fin (a + b₂ + c)) (Fin (a + b₂ + c)) K)) :
    (multiStackSubalgebra (binaryStackFamily A₁ A₂)).map
        (Matrix.algEquivOfLinearEquiv (LinearEquiv.funCongrLeft K K
          (threeLayerCongrMid (finCongr (by simp [Fin.sum_univ_two] :
            ∑ i : Fin 2, ![b₁, b₂] i = b₁ + b₂))).symm)).toAlgHom =
      Matrix.stackSubalgebra A₁ A₂ := by
  let τ : Fin (∑ i : Fin 2, ![b₁, b₂] i) ≃ Fin (b₁ + b₂) :=
    finCongr (by simp [Fin.sum_univ_two])
  have hτ0 (x : Fin b₁) : τ.symm (finSumFinEquiv (.inl x)) = multiStackEquiv ![b₁, b₂] ⟨0, x⟩ :=
    Fin.ext (by simp [τ, multiStackEquiv, finSigmaFinEquiv_apply])
  have hτ1 (x : Fin b₂) : τ.symm (finSumFinEquiv (.inr x)) = multiStackEquiv ![b₁, b₂] ⟨1, x⟩ :=
    Fin.ext (by simp [τ, multiStackEquiv, finSigmaFinEquiv_apply])
  have hmap (A_blk : ∀ i : Fin 2, Matrix (Fin (![b₁, b₂] i)) (Fin a) K)
      (B_blk : ∀ i : Fin 2, Matrix (Fin c) (Fin (![b₁, b₂] i)) K)
      (α : K) (S : Matrix (Fin c) (Fin a) K) :
      (Matrix.algEquivOfLinearEquiv (LinearEquiv.funCongrLeft K K
          (threeLayerCongrMid τ).symm)).toAlgHom
          (Matrix.threeLayerMatrix a (∑ i : Fin 2, ![b₁, b₂] i) c α
            (multiStackFromRows A_blk) (multiStackFromCols B_blk) S) =
        Matrix.threeLayerMatrix a (b₁ + b₂) c α
          (Matrix.threeLayerFromRows (A_blk 0) (A_blk 1))
          (Matrix.threeLayerFromCols (B_blk 0) (B_blk 1)) S :=
    algEquiv_threeLayerCongrMid_eq τ
      (fun r u ↦ by
        obtain ⟨r | r, rfl⟩ := finSumFinEquiv.surjective r
        · rw [hτ0]; exact (multiStackFromRows_apply_equiv A_blk 0 r u).trans
            (by rw [finSumFinEquiv_apply_left]
                exact (Matrix.threeLayerFromRows_castAdd (A_blk 0) (A_blk 1) r u).symm)
        · rw [hτ1]; exact (multiStackFromRows_apply_equiv A_blk 1 r u).trans
            (by rw [finSumFinEquiv_apply_right]
                exact (Matrix.threeLayerFromRows_natAdd (A_blk 0) (A_blk 1) r u).symm))
      (fun r u ↦ by
        obtain ⟨u | u, rfl⟩ := finSumFinEquiv.surjective u
        · rw [hτ0]; exact (multiStackFromCols_apply_equiv B_blk r 0 u).trans
            (by rw [finSumFinEquiv_apply_left]
                exact (Matrix.threeLayerFromCols_castAdd (B_blk 0) (B_blk 1) r u).symm)
        · rw [hτ1]; exact (multiStackFromCols_apply_equiv B_blk r 1 u).trans
            (by rw [finSumFinEquiv_apply_right]
                exact (Matrix.threeLayerFromCols_natAdd (B_blk 0) (B_blk 1) r u).symm))
  refine le_antisymm ?_ ?_
  · rintro _ ⟨M, ⟨α, A_blk, B_blk, S, hmem, rfl⟩, rfl⟩
    exact ⟨α, A_blk 0, B_blk 0, A_blk 1, B_blk 1, S, hmem 0, hmem 1, hmap A_blk B_blk α S⟩
  · rintro _ ⟨α, A₁', B₁', A₂', B₂', S, h1', h2', rfl⟩
    let A_blk : ∀ i : Fin 2, Matrix (Fin (![b₁, b₂] i)) (Fin a) K | ⟨0, _⟩ => A₁' | ⟨1, _⟩ => A₂'
    let B_blk : ∀ i : Fin 2, Matrix (Fin c) (Fin (![b₁, b₂] i)) K | ⟨0, _⟩ => B₁' | ⟨1, _⟩ => B₂'
    exact ⟨_, ⟨α, A_blk, B_blk, S, fun ⟨i, hi⟩ ↦ match i, hi with
      | 0, _ => h1' | 1, _ => h2', rfl⟩, hmap A_blk B_blk α S⟩

/-- `K`-algebra equivalence between `multiStackSubalgebra (binaryStackFamily A₁ A₂)` and
`Matrix.stackSubalgebra A₁ A₂`. -/
noncomputable def binaryStackAlgEquiv {K : Type*} [CommRing K] {a b₁ b₂ c : ℕ}
    (A₁ : Subalgebra K (Matrix (Fin (a + b₁ + c)) (Fin (a + b₁ + c)) K))
    (A₂ : Subalgebra K (Matrix (Fin (a + b₂ + c)) (Fin (a + b₂ + c)) K)) :
    multiStackSubalgebra (binaryStackFamily A₁ A₂) ≃ₐ[K] Matrix.stackSubalgebra A₁ A₂ :=
  ((Matrix.algEquivOfLinearEquiv (LinearEquiv.funCongrLeft K K
      (threeLayerCongrMid (finCongr (by simp [Fin.sum_univ_two] :
        ∑ i : Fin 2, ![b₁, b₂] i = b₁ + b₂))).symm)).subalgebraMap
      (multiStackSubalgebra (binaryStackFamily A₁ A₂))).trans
    (Subalgebra.equivOfEq _ _ (binaryStackFamily_map_eq A₁ A₂))

end StackDef

/-! ### 3. The Stack Theorem and Dimension Formulas -/

section StackTheorem

private def threeLayerMidSub {K : Type*} [CommRing K] {a b c : ℕ}
    (A : Subalgebra K (Matrix (Fin (a + b + c)) (Fin (a + b + c)) K)) :
    Submodule K (Matrix (Fin b) (Fin a) K × Matrix (Fin c) (Fin b) K) where
  carrier := { p | Matrix.threeLayerMatrix a b c 0 p.1 p.2 0 ∈ A }
  add_mem' hx hy := by simpa using A.add_mem hx hy
  zero_mem' := by simp
  smul_mem' r _ hx := by simpa using A.smul_mem hx r

private lemma finrank_compatible_threeLayer {K : Type*} [Field K] {a b c : ℕ}
    (A : Subalgebra K (Matrix (Fin (a + b + c)) (Fin (a + b + c)) K))
    (hamb : A ≤ Matrix.threeLayerAmbientSubalgebra K a b c)
    (hsoc : Matrix.threeLayerSocleSubalgebra K a b c ≤ A) (hn : 1 ≤ a + b + c) :
    Module.finrank K A = 1 + Module.finrank K (threeLayerMidSub A) + a * c := by
  let e : (K × threeLayerMidSub A × Matrix (Fin c) (Fin a) K) ≃ₗ[K] A :=
    { toFun := fun x ↦ ⟨Matrix.threeLayerMatrix a b c x.1 x.2.1.1.1 x.2.1.1.2 x.2.2, by
        simpa using A.add_mem (A.add_mem (hsoc ⟨x.1, 0, rfl⟩) x.2.1.2) (hsoc ⟨0, x.2.2, rfl⟩)⟩
      invFun := fun M ↦ ⟨M.1 ⟨0, hn⟩ ⟨0, hn⟩,
        ⟨(Matrix.threeLayerBlock10 M.1, Matrix.threeLayerBlock21 M.1), by
          obtain ⟨α', _, _, S', hM⟩ := hamb M.2
          have hsub := A.sub_mem M.2 (hsoc ⟨α', S', rfl⟩)
          rw [hM] at hsub; simpa [threeLayerMidSub, hM] using hsub⟩,
        Matrix.threeLayerBlock20 M.1⟩
      left_inv := fun ⟨_, ⟨⟨_, _⟩, _⟩, _⟩ ↦ by ext <;> simp [Matrix.threeLayerMatrix_apply_diag]
      right_inv := fun ⟨M, hM⟩ ↦ Subtype.ext <| by
        obtain ⟨_, _, _, _, hM_eq⟩ := hamb hM
        change Matrix.threeLayerMatrix a b c (M ⟨0, hn⟩ ⟨0, hn⟩) (Matrix.threeLayerBlock10 M)
          (Matrix.threeLayerBlock21 M) (Matrix.threeLayerBlock20 M) = M
        rw [hM_eq]; simp
      map_add' := fun _ _ ↦ Subtype.ext (by simp)
      map_smul' := fun _ _ ↦ Subtype.ext (by simp) }
  rw [← e.finrank_eq, Module.finrank_prod, Module.finrank_prod, Module.finrank_matrix,
    Fintype.card_fin, Fintype.card_fin, Module.finrank_self]; ring

/-- **Dimension formula.** For `1 ≤ q` compatible
three-layer subalgebras, `\dim(A_0 ⋆ ... ⋆ A_{q-1}) + (q - 1)(1 + a c) = ∑ i, \dim A_i`. -/
theorem finrank_multiStackSubalgebra {K : Type*} [Field K] {a c q : ℕ} (hq : 1 ≤ q)
    {b : Fin q → ℕ}
    (A : ∀ i : Fin q, Subalgebra K (Matrix (Fin (a + b i + c)) (Fin (a + b i + c)) K))
    (hcompat : IsCompatibleThreeLayer A) (hn : ∀ i, 1 ≤ a + b i + c) :
    Module.finrank K (multiStackSubalgebra A) + (q - 1) * (1 + a * c) =
      ∑ i : Fin q, Module.finrank K (A i) := by
  let i₀ : Fin q := ⟨0, hq⟩
  have hni : 1 ≤ a + (∑ i, b i) + c := by
    have := Finset.single_le_sum (f := b) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀); have :=
      hn i₀; omega
  let eMid : (∀ i : Fin q, threeLayerMidSub (A i)) ≃ₗ[K]
      threeLayerMidSub (multiStackSubalgebra A) :=
    { toFun := fun f ↦ ⟨(multiStackFromRows (fun i ↦ (f i).1.1),
        multiStackFromCols (fun i ↦ (f i).1.2)), ⟨0, fun i ↦ (f i).1.1, fun i ↦ (f i).1.2, 0,
          fun i ↦ (f i).2, rfl⟩⟩
      invFun := fun qm i ↦ ⟨(multiStackToRowBlock qm.1.1 i, multiStackToColBlock qm.1.2 i), by
        obtain ⟨_, A_blk, B_blk, _, hmem, hq_eq⟩ := qm.2
        obtain ⟨_, hA, hB, _⟩ := (Matrix.threeLayerMatrix_eq_iff hni).mp hq_eq
        change Matrix.threeLayerMatrix a (b i) c 0 _ _ 0 ∈ A i
        convert hmem i using 2 <;> ext r j <;> simp [hA, hB]⟩
      left_inv := fun f ↦ by ext i r j <;> simp
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _, _, _, _, hq_eq⟩⟩ ↦ Subtype.ext (by ext <;> simp)
      map_add' := fun _ _ ↦ Subtype.ext (by ext <;> simp)
      map_smul' := fun _ _ ↦ Subtype.ext (by ext <;> simp) }
  have hsum : ∑ i : Fin q, Module.finrank K (A i) =
      q * (1 + a * c) + ∑ i, Module.finrank K (threeLayerMidSub (A i)) := by
    have hfi (i : Fin q) : Module.finrank K (A i) =
        (1 + a * c) + Module.finrank K (threeLayerMidSub (A i)) := by
      have := finrank_compatible_threeLayer (A i) (hcompat i).1 (hcompat i).2 (hn i); omega
    simp_rw [hfi, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]; ring
  have hds := finrank_compatible_threeLayer (multiStackSubalgebra A)
    (multiStackSubalgebra_le_threeLayerAmbient A)
    (threeLayerSocleSubalgebra_le_multiStackSubalgebra A) hni
  rw [← eMid.finrank_eq, Module.finrank_pi_fintype] at hds
  have hq_mul : q * (1 + a * c) = (q - 1) * (1 + a * c) + (1 + a * c) := by
    conv_lhs => rw [← Nat.sub_add_cancel hq, add_mul, one_mul]
  rw [hsum, hds, hq_mul]; omega

private lemma one_le_of_loewySig_eq {K : Type*} [Field K] {n : ℕ}
    {S : Subalgebra K (Matrix (Fin n) (Fin n) K)} {k : Fin (Subalgebra.nilpotencyDegree S)}
    {m : ℕ} (h : Subalgebra.loewySig S k = m) : 1 ≤ m := h ▸ Subalgebra.one_le_loewySig S k

private lemma span_threeLayer_of_loewy_aux {K : Type*} [Field K] {a b c d : ℕ}
    {A : Fin d → Matrix (Fin b) (Fin a) K} {B : Fin d → Matrix (Fin c) (Fin b) K}
    (ha : 1 ≤ a) (hc : 1 ≤ c) (hcomm : ∀ i j, B i * A j = B j * A i)
    (hdeg : Subalgebra.nilpotencyDegree (Matrix.threeLayerGenSubalgebra A B) = 3)
    (hsig : (fun i : Fin 3 ↦ Subalgebra.loewySig (Matrix.threeLayerGenSubalgebra A B)
      (Fin.cast hdeg.symm i)) = ![a, b, c]) :
    (∀ i : Fin b, Pi.single i (1 : K) ∈
      Submodule.span K { A k *ᵥ v | (k : Fin d) (v : Fin a → K) }) ∧
    (∀ i : Fin c, Pi.single i (1 : K) ∈
      Submodule.span K { (B k₁ * A k₂) *ᵥ v | (k₁ : Fin d) (k₂ : Fin d) (v : Fin a → K) }) := by
  let G := Matrix.threeLayerGenSubalgebra A B
  have := Matrix.isMulCommutative_threeLayerGen hcomm
  have := Matrix.isLocalRing_threeLayerGen a b c hcomm (by omega)
  have hjac (R : G) (hR : R ∈ Ring.jacobson G) :
      ∃ (v : Fin d → K) (S : Matrix (Fin c) (Fin a) K),
        R.1 = Matrix.threeLayerMatrix a b c 0 (∑ k, v k • A k) (∑ k, v k • B k) S := by
    obtain ⟨α, v, S, hM⟩ := R.2; by_cases hα : α = 0; · exact ⟨v, S, by simpa [hα] using hM⟩
    open scoped IsMulCommutative in
    have hnil : (R - algebraMap K G α) ^ 3 = 0 := Subtype.ext (by
      simpa [hM] using Matrix.threeLayerMatrix_sub_scalar_cube_eq_zero a b c α _ _ S)
    have hunit : IsUnit R := by
      rw [show R = algebraMap K G α * (1 + algebraMap K G α⁻¹ * (R - algebraMap K G α)) by
        rw [mul_add, mul_one, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hα, map_one, one_mul,
          add_sub_cancel]]
      exact ((Ne.isUnit hα).map _).mul (IsNilpotent.isUnit_one_add ⟨3, by rw [mul_pow, hnil,
        mul_zero]⟩)
    exact ((IsLocalRing.maximalIdeal_eq_jacobson (A := G) ▸ hR) hunit).elim
  let p0 := LinearMap.funLeft K K (Matrix.threeLayerIn0 a b c)
  let p1 := LinearMap.funLeft K K (Matrix.threeLayerIn1 a b c)
  let p2 := LinearMap.funLeft K K (Matrix.threeLayerIn2 a b c)
  have hstep (k : ℕ) : Module.finrank K (Subalgebra.loewySubmodule G k ⧸
      (Subalgebra.loewySubmodule G (k + 1)).comap (Subalgebra.loewySubmodule G k).subtype) +
      Module.finrank K (Subalgebra.loewySubmodule G (k + 1)) =
      Module.finrank K (Subalgebra.loewySubmodule G k) := by
    rw [← (Submodule.comapSubtypeEquivOfLe (Subalgebra.loewySubmodule_succ_le G k)).finrank_eq]
    exact Submodule.finrank_quotient_add_finrank _
  have hdim2 : Module.finrank K (Subalgebra.loewySubmodule G 2) = c := by
    have : Module.finrank K (Subalgebra.loewySubmodule G 2 ⧸ (Subalgebra.loewySubmodule G 3).comap
        (Subalgebra.loewySubmodule G 2).subtype) = c := by
      simpa [Subalgebra.loewySig_def] using congrFun hsig 2
    have : Module.finrank K (Subalgebra.loewySubmodule G 3) = 0 := by
      rw [← hdeg, Subalgebra.loewySubmodule_nilpotencyDegree_eq_bot, _root_.finrank_bot]
    have h2 := hstep 2; simp only [Nat.reduceAdd] at h2; omega
  have hdim1 : Module.finrank K (Subalgebra.loewySubmodule G 1) = b + c := by
    have : Module.finrank K (Subalgebra.loewySubmodule G 1 ⧸ (Subalgebra.loewySubmodule G 2).comap
        (Subalgebra.loewySubmodule G 1).subtype) = b := by
      simpa [Subalgebra.loewySig_def] using congrFun hsig 1
    have h1 := hstep 1; simp only [Nat.reduceAdd] at h1; omega
  have hL1_le : Subalgebra.loewySubmodule G 1 ≤ LinearMap.ker p0 := by
    rw [Subalgebra.loewySubmodule_succ, Submodule.span_le]; rintro _ ⟨R, hR, w, -, rfl⟩
    obtain ⟨v, S, hRe⟩ := hjac R hR; rw [SetLike.mem_coe, LinearMap.mem_ker]; ext i
    simp [p0, hRe, Matrix.mulVec, dotProduct, Matrix.sum_threeLayer]
  have hL2_le : Subalgebra.loewySubmodule G 2 ≤ LinearMap.ker (p0.prod p1) := by
    rw [Subalgebra.loewySubmodule_succ, Submodule.span_le]; rintro _ ⟨R, hR, w, hw, rfl⟩
    obtain ⟨v, S, hRe⟩ := hjac R hR
    have hw0 : ∀ j, w (Matrix.threeLayerIn0 a b c j) = 0 := congrFun (hL1_le hw)
    rw [SetLike.mem_coe, LinearMap.mem_ker]; apply Prod.ext <;> ext i <;>
      simp [p0, p1, hRe, Matrix.mulVec, dotProduct, Matrix.sum_threeLayer, hw0]
  have hL1_eq : Subalgebra.loewySubmodule G 1 = LinearMap.ker p0 := by
    have h := LinearMap.finrank_range_add_finrank_ker p0
    rw [LinearMap.range_eq_top.mpr (fun u ↦ ⟨fun x ↦ match (Matrix.threeLayerEquiv a b c).symm x
      with | .inl (.inl i) => u i | _ => 0, by ext i; simp [p0, in0_eq]⟩),
      finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at h
    exact Submodule.eq_of_le_of_finrank_eq hL1_le (by omega)
  have hL2_eq : Subalgebra.loewySubmodule G 2 = LinearMap.ker (p0.prod p1) := by
    have h := LinearMap.finrank_range_add_finrank_ker (p0.prod p1)
    rw [LinearMap.range_eq_top.mpr (fun ⟨u₀, u₁⟩ ↦ ⟨fun x ↦ match
      (Matrix.threeLayerEquiv a b c).symm x with
      | .inl (.inl i) => u₀ i | .inl (.inr i) => u₁ i | _ => 0,
      Prod.ext (by ext i; simp [p0, in0_eq]) (by ext i; simp [p1, in1_eq])⟩),
      finrank_top, Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun,
      Module.finrank_fin_fun] at h
    exact Submodule.eq_of_le_of_finrank_eq hL2_le (by omega)
  let spanW := Submodule.span K { A k *ᵥ v | (k : Fin d) (v : Fin a → K) }
  let spanZ := Submodule.span K { (B k₁ * A k₂) *ᵥ v | (k₁ : Fin d) (k₂ : Fin d) (v : Fin a → K) }
  have hW_le : Subalgebra.loewySubmodule G 1 ≤ spanW.comap p1 := by
    rw [Subalgebra.loewySubmodule_succ, Submodule.span_le]; rintro _ ⟨R, hR, w, -, rfl⟩
    obtain ⟨v, S, hRe⟩ := hjac R hR
    have hp : p1 (R.1 *ᵥ w) = (∑ k, v k • A k) *ᵥ p0 w := by
      ext j; simp [p1, p0, hRe, Matrix.mulVec, dotProduct, Matrix.sum_threeLayer]
    rw [SetLike.mem_coe, Submodule.mem_comap, hp]; simp only [Matrix.sum_mulVec, Matrix.smul_mulVec]
    exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, _, rfl⟩)
  have hZ_le : Subalgebra.loewySubmodule G 2 ≤ spanZ.comap p2 := by
    rw [Subalgebra.loewySubmodule_succ, Submodule.span_le]; rintro _ ⟨R₁, hR₁, w, hw, rfl⟩
    obtain ⟨v₁, S₁, hR₁e⟩ := hjac R₁ hR₁
    suffices Subalgebra.loewySubmodule G 1 ≤ spanZ.comap (p2.comp R₁.1.mulVecLin) from this hw
    rw [Subalgebra.loewySubmodule_succ, Submodule.span_le]; rintro _ ⟨R₂, hR₂, u, -, rfl⟩
    obtain ⟨v₂, S₂, hR₂e⟩ := hjac R₂ hR₂
    have h2 : p2 (R₁.1 *ᵥ (R₂.1 *ᵥ u)) =
        ∑ k₁, ∑ k₂, (v₁ k₁ * v₂ k₂) • ((B k₁ * A k₂) *ᵥ p0 u) := by
      rw [Matrix.mulVec_mulVec, hR₁e, hR₂e, Matrix.threeLayerMatrix_mul]
      simp only [zero_mul, zero_smul, add_zero, zero_add]
      rw [show p2 (Matrix.threeLayerMatrix a b c 0 0 0
          ((∑ k₁, v₁ k₁ • B k₁) * (∑ k₂, v₂ k₂ • A k₂)) *ᵥ u) =
          ((∑ k₁, v₁ k₁ • B k₁) * (∑ k₂, v₂ k₂ • A k₂)) *ᵥ p0 u by
        ext j; simp [p2, p0, Matrix.mulVec, dotProduct, Matrix.sum_threeLayer]]
      simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.sum_mulVec, Matrix.smul_mulVec, Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [mul_comm]
    change p2 (R₁.1 *ᵥ (R₂.1 *ᵥ u)) ∈ spanZ
    exact h2 ▸ Submodule.sum_mem _ fun k₁ _ ↦ Submodule.sum_mem _ fun k₂ _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k₁, k₂, p0 u, rfl⟩)
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · have hmem : Pi.single (Matrix.threeLayerIn1 a b c i) (1 : K) ∈ Subalgebra.loewySubmodule G 1 :=
      by rw [hL1_eq, LinearMap.mem_ker]; ext j; simp [p0, in0_eq, in1_eq]
    exact (by ext j; simp [p1, Pi.single_apply] :
      p1 (Pi.single (Matrix.threeLayerIn1 a b c i) (1 : K)) = Pi.single i 1) ▸ hW_le hmem
  · have hmem : Pi.single (Matrix.threeLayerIn2 a b c i) (1 : K) ∈ Subalgebra.loewySubmodule G 2 :=
      by rw [hL2_eq, LinearMap.mem_ker]; apply Prod.ext <;> ext j <;> simp [p0, p1, in0_eq, in1_eq,
        in2_eq]
    exact (by ext j; simp [p2, Pi.single_apply] :
      p2 (Pi.single (Matrix.threeLayerIn2 a b c i) (1 : K)) = Pi.single i 1) ▸ hZ_le hmem

private lemma exists_threeLayerGen_eq_of_compatible {K : Type*} [Field K] {a b c d : ℕ}
    {B₀ : Subalgebra K (Matrix (Fin (a + b + c)) (Fin (a + b + c)) K)}
    (hamb : B₀ ≤ Matrix.threeLayerAmbientSubalgebra K a b c)
    (hsoc : Matrix.threeLayerSocleSubalgebra K a b c ≤ B₀)
    (hcube : IsCubeZeroThreeLayer a b c d B₀) :
    ∃ (A_gen : Fin d → Matrix (Fin b) (Fin a) K) (B_gen : Fin d → Matrix (Fin c) (Fin b) K),
      B₀ = Matrix.threeLayerGenSubalgebra A_gen B_gen ∧
      (∀ i j, B_gen i * A_gen j = B_gen j * A_gen i) ∧
      LinearIndependent K (fun i ↦ (A_gen i, B_gen i)) ∧
      (∀ i : Fin b, Pi.single i (1 : K) ∈
        Submodule.span K { A_gen k *ᵥ v | (k : Fin d) (v : Fin a → K) }) ∧
      (∀ i : Fin c, Pi.single i (1 : K) ∈ Submodule.span K
        { (B_gen k₁ * A_gen k₂) *ᵥ v | (k₁ : Fin d) (k₂ : Fin d) (v : Fin a → K) }) ∧
      Module.finrank K (reducedCentralizer A_gen B_gen) = d := by
  rw [isCubeZeroThreeLayer_iff] at hcube; obtain ⟨hmax, _, _, hdeg, hsig_all, hdim⟩ := hcube
  have hsig := hsig_all hdeg; have hcomm_orig : IsMulCommutative B₀ := hmax.1
  have ha := one_le_of_loewySig_eq (by simpa using congrFun hsig 0 : _ = a)
  have hb := one_le_of_loewySig_eq (by simpa using congrFun hsig 1 : _ = b)
  have hc := one_le_of_loewySig_eq (by simpa using congrFun hsig 2 : _ = c)
  have hdimMid : Module.finrank K (threeLayerMidSub B₀) = d := by
    have := finrank_compatible_threeLayer B₀ hamb hsoc (by omega); omega
  let bMid := (Module.finBasis K (threeLayerMidSub B₀)).reindex (finCongr hdimMid)
  let A_gen : Fin d → Matrix (Fin b) (Fin a) K := fun i ↦ (bMid i).1.1
  let B_gen : Fin d → Matrix (Fin c) (Fin b) K := fun i ↦ (bMid i).1.2
  have hB_eq : B₀ = Matrix.threeLayerGenSubalgebra A_gen B_gen := by
    apply eq_threeLayerGenSubalgebra_of_basis hsoc (fun i ↦ (bMid i).2)
    intro M hM; obtain ⟨α, U, V, S, rfl⟩ := hamb hM
    let p : threeLayerMidSub B₀ := ⟨(U, V), by
      simpa [threeLayerMidSub] using B₀.sub_mem hM (hsoc ⟨α, S, rfl⟩)⟩
    have hp : (∑ k, bMid.repr p k • (bMid k).1) = (U, V) := by
      simpa only [Submodule.coe_sum, SetLike.val_smul] using congrArg Subtype.val (bMid.sum_repr p)
    exact ⟨α, fun k ↦ bMid.repr p k, S, by
      rw [show ∑ k, bMid.repr p k • A_gen k = U by
          simpa [A_gen, Prod.fst_sum] using congrArg Prod.fst hp,
        show ∑ k, bMid.repr p k • B_gen k = V by
          simpa [B_gen, Prod.snd_sum] using congrArg Prod.snd hp]⟩
  have hcommAB : ∀ i j, B_gen i * A_gen j = B_gen j * A_gen i := fun i j ↦ by
    have h := setLike_mul_comm (show Matrix.threeLayerMatrix a b c 0 (A_gen i) (B_gen i) 0 ∈ B₀
      from (bMid i).2) (show Matrix.threeLayerMatrix a b c 0 (A_gen j) (B_gen j) 0 ∈ B₀ from
        (bMid j).2)
    simp only [Matrix.threeLayerMatrix_mul, zero_mul, zero_smul, add_zero] at h
    simpa using congrArg Matrix.threeLayerBlock20 h
  have hlinAB : LinearIndependent K (fun i ↦ (A_gen i, B_gen i)) :=
    Fintype.linearIndependent_iff.mpr fun v hv ↦ Fintype.linearIndependent_iff.mp
      bMid.linearIndependent v (Subtype.ext (by simpa [A_gen, B_gen] using hv))
  have hdegG : Subalgebra.nilpotencyDegree (Matrix.threeLayerGenSubalgebra A_gen B_gen) = 3 :=
    hB_eq ▸ hdeg
  have hsigG : (fun i : Fin 3 ↦ Subalgebra.loewySig
      (Matrix.threeLayerGenSubalgebra A_gen B_gen) (Fin.cast hdegG.symm i)) = ![a, b, c] := by
    have hEq (X Y : Subalgebra K (Matrix (Fin (a + b + c)) (Fin (a + b + c)) K)) (hXY : X = Y)
        (hX : Subalgebra.nilpotencyDegree X = 3) (hY : Subalgebra.nilpotencyDegree Y = 3)
        (i : Fin 3) : Subalgebra.loewySig X (Fin.cast hX.symm i) =
          Subalgebra.loewySig Y (Fin.cast hY.symm i) := by subst hXY; rfl
    ext i; rw [hEq _ B₀ hB_eq.symm hdegG hdeg i]; exact congrFun hsig i
  obtain ⟨hspanW, hspanZ⟩ := span_threeLayer_of_loewy_aux ha hc hcommAB hdegG hsigG
  exact ⟨A_gen, B_gen, hB_eq, hcommAB, hlinAB, hspanW, hspanZ,
    (isMaximalCommutative_threeLayerGen_iff ha hc hcommAB hlinAB hspanW).mp (hB_eq ▸ hmax)⟩

private def multiStackSingleVec {K : Type*} [CommRing K] {q : ℕ} (b : Fin q → ℕ) (i : Fin q) :
    (Fin (b i) → K) →ₗ[K] (Fin (∑ j, b j) → K) where
  toFun v r := if h : ((multiStackEquiv b).symm r).1 = i then
    v (((multiStackEquiv b).symm r).2.cast (congrArg b h)) else 0
  map_add' _ _ := by ext r; dsimp; split_ifs <;> simp
  map_smul' _ _ := by ext r; dsimp; split_ifs <;> simp

private lemma multiStackSingleVec_apply_equiv {K : Type*} [CommRing K] {q : ℕ} (b : Fin q → ℕ)
    (i j : Fin q) (v : Fin (b i) → K) (s : Fin (b j)) :
    multiStackSingleVec b i v (multiStackEquiv b ⟨j, s⟩) =
      if h : j = i then v (s.cast (congrArg b h)) else 0 :=
  sigma_dite_eq v 0 (Equiv.symm_apply_apply (multiStackEquiv b) ⟨j, s⟩)

private lemma threeLayerGen_stack_properties {K : Type*} [Field K] {a c q : ℕ} (hq : 1 ≤ q)
    {b d : Fin q → ℕ} {A_gen : ∀ i : Fin q, Fin (d i) → Matrix (Fin (b i)) (Fin a) K}
    {B_gen : ∀ i : Fin q, Fin (d i) → Matrix (Fin c) (Fin (b i)) K}
    (hcomm : ∀ i j₁ j₂, B_gen i j₁ * A_gen i j₂ = B_gen i j₂ * A_gen i j₁)
    (hlin : ∀ i, LinearIndependent K (fun j ↦ (A_gen i j, B_gen i j)))
    (hspanW : ∀ i (r : Fin (b i)), Pi.single r (1 : K) ∈
      Submodule.span K { A_gen i k *ᵥ v | (k : Fin (d i)) (v : Fin a → K) })
    (hspanZ : ∀ i (r : Fin c), Pi.single r (1 : K) ∈ Submodule.span K
      { (B_gen i k₁ * A_gen i k₂) *ᵥ v | (k₁ : Fin (d i)) (k₂ : Fin (d i)) (v : Fin a → K) })
    (hdimRed : ∀ i, Module.finrank K (reducedCentralizer (A_gen i) (B_gen i)) = d i) :
    (∀ k₁ k₂, multiStackGenB B_gen k₁ * multiStackGenA A_gen k₂ =
        multiStackGenB B_gen k₂ * multiStackGenA A_gen k₁) ∧
      LinearIndependent K (fun k ↦ (multiStackGenA A_gen k, multiStackGenB B_gen k)) ∧
      (∀ r : Fin (∑ i, b i), Pi.single r (1 : K) ∈ Submodule.span K
        { multiStackGenA A_gen k *ᵥ v | (k : Fin (∑ i, d i)) (v : Fin a → K) }) ∧
      (∀ r : Fin c, Pi.single r (1 : K) ∈ Submodule.span K
        { (multiStackGenB B_gen k₁ * multiStackGenA A_gen k₂) *ᵥ v |
          (k₁ : Fin (∑ i, d i)) (k₂ : Fin (∑ i, d i)) (v : Fin a → K) }) ∧
      Module.finrank K (reducedCentralizer (multiStackGenA A_gen) (multiStackGenB B_gen)) =
        ∑ i, d i := by
  have hcomm_tot : ∀ k₁ k₂, multiStackGenB B_gen k₁ * multiStackGenA A_gen k₂ =
      multiStackGenB B_gen k₂ * multiStackGenA A_gen k₁ := fun k₁ k₂ ↦ by
    obtain ⟨⟨i₁, j₁⟩, rfl⟩ := (multiStackEquiv d).surjective k₁
    obtain ⟨⟨i₂, j₂⟩, rfl⟩ := (multiStackEquiv d).surjective k₂
    simp only [multiStackGenB_apply_equiv, multiStackGenA_apply_equiv]
    by_cases hij : i₁ = i₂ <;> [subst hij; rw [singleCol_mul_singleRow_ne hij,
      singleCol_mul_singleRow_ne (Ne.symm hij)]]
    simp [hcomm]
  have hlin_tot : LinearIndependent K (fun k ↦ (multiStackGenA A_gen k,
      multiStackGenB B_gen k)) := by
    rw [Fintype.linearIndependent_iff]; intro v hv k
    obtain ⟨⟨i, j⟩, rfl⟩ := (multiStackEquiv d).surjective k
    have hvA : ∑ k', v k' • multiStackGenA A_gen k' = 0 := by
      simpa [Prod.fst_sum] using congrArg Prod.fst hv
    have hvB : ∑ k', v k' • multiStackGenB B_gen k' = 0 := by
      simpa [Prod.snd_sum] using congrArg Prod.snd hv
    have hAi : ∑ j' : Fin (d i), v (multiStackEquiv d ⟨i, j'⟩) • A_gen i j' = 0 := by
      ext r u; have h0 := congrFun (congrFun hvA (multiStackEquiv b ⟨i, r⟩)) u
      rw [Matrix.sum_apply, ← Equiv.sum_comp (multiStackEquiv d), Fintype.sum_sigma,
        Finset.sum_eq_single i (fun i' _ hi' ↦ Finset.sum_eq_zero fun j' _ ↦ by
          simp [multiStackGenA_apply_equiv, Ne.symm hi']) (by simp)] at h0
      simpa [Matrix.sum_apply] using h0
    have hBi : ∑ j' : Fin (d i), v (multiStackEquiv d ⟨i, j'⟩) • B_gen i j' = 0 := by
      ext r u; have h0 := congrFun (congrFun hvB r) (multiStackEquiv b ⟨i, u⟩)
      rw [Matrix.sum_apply, ← Equiv.sum_comp (multiStackEquiv d), Fintype.sum_sigma,
        Finset.sum_eq_single i (fun i' _ hi' ↦ Finset.sum_eq_zero fun j' _ ↦ by
          simp [multiStackGenB_apply_equiv, Ne.symm hi']) (by simp)] at h0
      simpa [Matrix.sum_apply] using h0
    exact Fintype.linearIndependent_iff.mp (hlin i) (fun j' ↦ v (multiStackEquiv d ⟨i, j'⟩))
      (Prod.ext (by simpa [Prod.fst_sum] using hAi) (by simpa [Prod.snd_sum] using hBi)) j
  have hspanW_tot : ∀ r : Fin (∑ i, b i), Pi.single r (1 : K) ∈ Submodule.span K
      { multiStackGenA A_gen k *ᵥ v | (k : Fin (∑ i, d i)) (v : Fin a → K) } := fun r ↦ by
    obtain ⟨⟨i, r₀⟩, rfl⟩ := (multiStackEquiv b).surjective r
    have hmap : Submodule.span K { A_gen i k *ᵥ v | (k : Fin (d i)) (v : Fin a → K) } ≤
        (Submodule.span K
          { multiStackGenA A_gen k *ᵥ v | (k : Fin (∑ i, d i)) (v : Fin a → K) }).comap
          (multiStackSingleVec b i) := by
      rw [Submodule.span_le]; rintro _ ⟨k, v, rfl⟩
      have hvec : multiStackSingleVec b i (A_gen i k *ᵥ v) =
          multiStackGenA A_gen (multiStackEquiv d ⟨i, k⟩) *ᵥ v := by
        ext r'; obtain ⟨⟨j, s⟩, rfl⟩ := (multiStackEquiv b).surjective r'
        rw [multiStackSingleVec_apply_equiv]; by_cases hji : j = i <;>
          [subst hji; simp [Matrix.mulVec, dotProduct, hji]]; simp [Matrix.mulVec, dotProduct]
      rw [SetLike.mem_coe, Submodule.mem_comap, hvec]
      exact Submodule.subset_span ⟨multiStackEquiv d ⟨i, k⟩, v, rfl⟩
    have hsingle : Pi.single (multiStackEquiv b ⟨i, r₀⟩) (1 : K) =
        multiStackSingleVec b i (Pi.single r₀ (1 : K)) := by
      ext r'; obtain ⟨⟨j, s⟩, rfl⟩ := (multiStackEquiv b).surjective r'
      rw [multiStackSingleVec_apply_equiv]; by_cases hji : j = i <;>
        [subst hji; simp [hji]]; simp [Pi.single_apply]
    exact hsingle ▸ hmap (hspanW i r₀)
  have hspanZ_tot : ∀ r : Fin c, Pi.single r (1 : K) ∈ Submodule.span K
      { (multiStackGenB B_gen k₁ * multiStackGenA A_gen k₂) *ᵥ v |
        (k₁ : Fin (∑ i, d i)) (k₂ : Fin (∑ i, d i)) (v : Fin a → K) } := fun r ↦ by
    let i₀ : Fin q := ⟨0, hq⟩
    refine Submodule.span_mono ?_ (hspanZ i₀ r)
    rintro _ ⟨k₁, k₂, v, rfl⟩
    exact ⟨multiStackEquiv d ⟨i₀, k₁⟩, multiStackEquiv d ⟨i₀, k₂⟩, v, by
      simp [multiStackGenB_apply_equiv, multiStackGenA_apply_equiv]⟩
  have hdimRed_tot : Module.finrank K
      (reducedCentralizer (multiStackGenA A_gen) (multiStackGenB B_gen)) = ∑ i, d i := by
    let eRed : reducedCentralizer (multiStackGenA A_gen) (multiStackGenB B_gen) ≃ₗ[K]
        (∀ i : Fin q, reducedCentralizer (A_gen i) (B_gen i)) :=
      { toFun := fun p i ↦ ⟨(multiStackToRowBlock p.1.1 i, multiStackToColBlock p.1.2 i),
          mem_reducedCentralizer_iff.mpr fun j ↦ by
            have h := mem_reducedCentralizer_iff.mp p.2 (multiStackEquiv d ⟨i, j⟩)
            rw [multiStackGenA_apply_equiv, multiStackGenB_apply_equiv,
              ← multiStackFromRows_multiStackToRowBlock p.1.1,
              ← multiStackFromCols_multiStackToColBlock p.1.2,
              multiStackFromCols_mul_singleRow, singleCol_mul_multiStackFromRows] at h
            exact h⟩
        invFun := fun f ↦ ⟨(multiStackFromRows (fun i ↦ (f i).1.1),
            multiStackFromCols (fun i ↦ (f i).1.2)), mem_reducedCentralizer_iff.mpr fun k ↦ by
          obtain ⟨⟨i, j⟩, rfl⟩ := (multiStackEquiv d).surjective k
          simp only [multiStackGenA_apply_equiv, multiStackGenB_apply_equiv,
            multiStackFromCols_mul_singleRow, singleCol_mul_multiStackFromRows]
          exact mem_reducedCentralizer_iff.mp (f i).2 j⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ Subtype.ext (Prod.ext (by simp) (by simp))
        right_inv := fun _ ↦ by ext i r j <;> simp
        map_add' := fun _ _ ↦ by ext i r j <;> simp
        map_smul' := fun _ _ ↦ by ext i r j <;> simp }
    rw [eRed.finrank_eq, Module.finrank_pi_fintype]
    exact Finset.sum_congr rfl fun i _ ↦ hdimRed i
  exact ⟨hcomm_tot, hlin_tot, hspanW_tot, hspanZ_tot, hdimRed_tot⟩

/-- **Theorem (`\label{thm:stack}`, Stack theorem).** The multi-factor stack of compatible
local maximal commutative cube-zero algebras of parameter types `(a, b i, c; d i)` is local
and maximal commutative with cube-zero radical and parameter type `(a, ∑ i, b i, c; ∑ i, d i)`,
satisfying `\label{eq:stack-dimension}` and `\label{eq:stack-dimension-factors}`. -/
theorem isCubeZeroThreeLayer_multiStackSubalgebra {K : Type*} [Field K] {a c q : ℕ}
    (hq : 1 ≤ q) {b d : Fin q → ℕ}
    (A : ∀ i : Fin q, Subalgebra K (Matrix (Fin (a + b i + c)) (Fin (a + b i + c)) K))
    (hcompat : IsCompatibleThreeLayer A)
    (hcube : ∀ i : Fin q, IsCubeZeroThreeLayer a (b i) c (d i) (A i)) :
    IsCubeZeroThreeLayer a (∑ i, b i) c (∑ i, d i) (multiStackSubalgebra A) ∧
      Module.finrank K (multiStackSubalgebra A) + (q - 1) * (1 + a * c) =
        ∑ i, Module.finrank K (A i) := by
  let i₀ : Fin q := ⟨0, hq⟩
  obtain ⟨-, -, -, hdeg₀, hsig₀, -⟩ := (isCubeZeroThreeLayer_iff a (b i₀) c (d i₀) (A i₀)).mp
    (hcube i₀)
  have ha := one_le_of_loewySig_eq (by simpa using congrFun (hsig₀ hdeg₀) 0 : _ = a)
  have hc := one_le_of_loewySig_eq (by simpa using congrFun (hsig₀ hdeg₀) 2 : _ = c)
  choose A_gen B_gen hEq hcomm hlin hspanW hspanZ hdimRed using
    fun i ↦ exists_threeLayerGen_eq_of_compatible (hcompat i).1 (hcompat i).2 (hcube i)
  have hstack_eq : multiStackSubalgebra A =
      Matrix.threeLayerGenSubalgebra (multiStackGenA A_gen) (multiStackGenB B_gen) := by
    rw [show A = fun i ↦ Matrix.threeLayerGenSubalgebra (A_gen i) (B_gen i) from funext hEq]
    exact multiStackGenSubalgebra_eq_threeLayerGenSubalgebra A_gen B_gen
  obtain ⟨hcomm_tot, hlin_tot, hspanW_tot, hspanZ_tot, hdimRed_tot⟩ :=
    threeLayerGen_stack_properties hq hcomm hlin hspanW hspanZ hdimRed
  have hn : 1 ≤ a + (∑ i, b i) + c := by omega
  obtain ⟨hdeg, hsig⟩ := Matrix.nilpotencyDegree_and_loewySig_threeLayerGen
    ha hc hcomm_tot hspanW_tot hspanZ_tot
  have hfin := finrank_threeLayerGen_of_linearIndependent
    (A := multiStackGenA A_gen) (B := multiStackGenB B_gen) hn hlin_tot
  have hcube_tot : IsCubeZeroThreeLayer a (∑ i, b i) c (∑ i, d i) (multiStackSubalgebra A) := by
    rw [hstack_eq, isCubeZeroThreeLayer_iff]
    exact ⟨(isMaximalCommutative_threeLayerGen_iff ha hc hcomm_tot hlin_tot hspanW_tot).mpr
        hdimRed_tot,
      Matrix.isLocalRing_threeLayerGen a (∑ i, b i) c hcomm_tot hn,
      by intro _ _; exact bijective_residueField_threeLayerGen hn, hdeg, hsig, by omega⟩
  refine ⟨hcube_tot, finrank_multiStackSubalgebra hq A hcompat fun i ↦ by omega⟩

/-- **Dimension formula.**
`\dim(A_0 ⋆ ... ⋆ A_{q-1}) = 1 + a c + ∑ i, d i`. -/
theorem finrank_multiStackSubalgebra_eq {K : Type*} [Field K] {a c q : ℕ} (hq : 1 ≤ q)
    {b d : Fin q → ℕ}
    (A : ∀ i : Fin q, Subalgebra K (Matrix (Fin (a + b i + c)) (Fin (a + b i + c)) K))
    (hcompat : IsCompatibleThreeLayer A)
    (hcube : ∀ i : Fin q, IsCubeZeroThreeLayer a (b i) c (d i) (A i)) :
    Module.finrank K (multiStackSubalgebra A) = 1 + a * c + ∑ i, d i :=
  ((isCubeZeroThreeLayer_iff _ _ _ _ _).mp
    (isCubeZeroThreeLayer_multiStackSubalgebra hq A hcompat hcube).1).2.2.2.2.2

end StackTheorem

/-! ### 4. Additivity of Realizable Parameter Types -/

section StackParameters

/-- **Corollary (`\label{cor:stack-parameters}`, general family).** Stacking `1 ≤ q` realizable
compatible parameter types `(a, b i, c; d i)` yields `(a, ∑ i, b i, c; ∑ i, d i)`. -/
theorem IsRealizableParamType.stack_fin {K : Type*} [Field K] {q : ℕ} (hq : 1 ≤ q)
    {a c : ℕ} {b d : Fin q → ℕ} (h : ∀ i, IsRealizableParamType K a (b i) c (d i)) :
    IsRealizableParamType K a (∑ i, b i) c (∑ i, d i) := by
  let i₀ : Fin q := ⟨0, hq⟩
  choose ha _ hc A_gen B_gen _ hcomm hlin _ hspanW hspanZ hdimRed using
    fun i ↦ exists_threeLayerGen_of_isRealizableParamType (h i)
  obtain ⟨hcomm_tot, hlin_tot, hspanW_tot, hspanZ_tot, hdimRed_tot⟩ :=
    threeLayerGen_stack_properties hq hcomm hlin hspanW hspanZ hdimRed
  exact isRealizableParamType_of_threeLayerGen (ha i₀) (hc i₀)
    hcomm_tot hlin_tot hspanW_tot hspanZ_tot hdimRed_tot

/-- **Corollary (`\label{cor:stack-parameters}`, binary form).** If `(a, b₁, c; d₁)` and
`(a, b₂, c; d₂)` are realizable, then so is `(a, b₁ + b₂, c; d₁ + d₂)`. -/
theorem IsRealizableParamType.stack {K : Type*} [Field K] {a b₁ b₂ c d₁ d₂ : ℕ}
    (h₁ : IsRealizableParamType K a b₁ c d₁) (h₂ : IsRealizableParamType K a b₂ c d₂) :
    IsRealizableParamType K a (b₁ + b₂) c (d₁ + d₂) := by
  simpa [Fin.sum_univ_two] using IsRealizableParamType.stack_fin (q := 2) (by decide)
    (b := ![b₁, b₂]) (d := ![d₁, d₂]) (Fin.forall_fin_two.mpr ⟨h₁, h₂⟩)

/-- **Corollary (`\label{cor:stack-parameters}`, power form).** For every `1 ≤ q`, if
`(a, b, c; d)` is realizable, then so is `(a, q * b, c; q * d)`. -/
theorem IsRealizableParamType.pow_stack {K : Type*} [Field K] {a b c d q : ℕ} (hq : 1 ≤ q)
    (h : IsRealizableParamType K a b c d) : IsRealizableParamType K a (q * b) c (q * d) := by
  simpa [Finset.sum_const, Finset.card_fin, smul_eq_mul] using
    IsRealizableParamType.stack_fin hq (b := fun _ ↦ b) (d := fun _ ↦ d) (fun _ ↦ h)

/-- Successor specialization of `IsRealizableParamType.pow_stack` for `(q + 1)`. -/
theorem IsRealizableParamType.pow_stack_succ {K : Type*} [Field K] (q : ℕ) {a b c d : ℕ}
    (h : IsRealizableParamType K a b c d) :
    IsRealizableParamType K a ((q + 1) * b) c ((q + 1) * d) :=
  h.pow_stack (Nat.succ_pos q)

end StackParameters

/-! ### 5. Commutativity, Associativity,
  and Permutation Invariance
-/

section StackAssociative

/-- Permutation equivalence on the middle direct sum `Fin (∑ i, b i) ≃ Fin (∑ i, b (σ i))`. -/
@[expose] def multiStackPermMidEquiv {q : ℕ} (b : Fin q → ℕ) (σ : Equiv.Perm (Fin q)) :
    Fin (∑ i, b i) ≃ Fin (∑ i, b (σ i)) :=
  ((multiStackEquiv b).symm.trans
    (Equiv.sigmaCongrLeft (β := fun i ↦ Fin (b i)) σ).symm).trans
    (multiStackEquiv (fun i ↦ b (σ i)))

@[simp] private lemma multiStackPermMidEquiv_symm_apply {q : ℕ} (b : Fin q → ℕ)
    (σ : Equiv.Perm (Fin q)) (i : Fin q) (r : Fin (b (σ i))) :
    (multiStackPermMidEquiv b σ).symm (multiStackEquiv (fun i ↦ b (σ i)) ⟨i, r⟩) =
      multiStackEquiv b ⟨σ i, r⟩ := by simp [multiStackPermMidEquiv]

/-- **Remark (`\label{rem:stack-associative}`, permutation invariance).** Permuting the factors
of `multiStackSubalgebra A` by `σ : Equiv.Perm (Fin q)` yields an algebra conjugate via
`Matrix.algEquivOfLinearEquiv`. -/
theorem multiStackSubalgebra_map_perm {K : Type*} [CommRing K] {a c q : ℕ} {b : Fin q → ℕ}
    (A : ∀ i : Fin q, Subalgebra K (Matrix (Fin (a + b i + c)) (Fin (a + b i + c)) K))
    (σ : Equiv.Perm (Fin q)) :
    (multiStackSubalgebra A).map (Matrix.algEquivOfLinearEquiv (LinearEquiv.funCongrLeft K K
        (threeLayerCongrMid (multiStackPermMidEquiv b σ)).symm)).toAlgHom =
      multiStackSubalgebra (fun i ↦ A (σ i)) := by
  let τ := multiStackPermMidEquiv b σ
  apply le_antisymm
  · rintro _ ⟨M, ⟨α, A_blk, B_blk, S, hmem, rfl⟩, rfl⟩
    refine ⟨α, fun i ↦ A_blk (σ i), fun i ↦ B_blk (σ i), S, fun i ↦ hmem (σ i),
      algEquiv_threeLayerCongrMid_eq τ ?_ ?_⟩
    · intro r u; obtain ⟨⟨i, r₀⟩, rfl⟩ := (multiStackEquiv _).surjective r; simp [τ]
    · intro r u; obtain ⟨⟨i, u₀⟩, rfl⟩ := (multiStackEquiv _).surjective u; simp [τ]
  · rintro _ ⟨α, A'_blk, B'_blk, S, hmem, rfl⟩
    let A_blk : ∀ j : Fin q, Matrix (Fin (b j)) (Fin a) K := fun j ↦
      Matrix.of fun r u ↦ A'_blk (σ.symm j) (r.cast (congrArg b (σ.apply_symm_apply j).symm)) u
    let B_blk : ∀ j : Fin q, Matrix (Fin c) (Fin (b j)) K := fun j ↦
      Matrix.of fun u r ↦ B'_blk (σ.symm j) u (r.cast (congrArg b (σ.apply_symm_apply j).symm))
    have hA_perm (i : Fin q) : A_blk (σ i) = A'_blk i := by
      ext r u; exact (by rintro _ _ rfl _; rfl : ∀ {x y : Fin q} (h : x = y) (s : Fin (b (σ y))),
        A'_blk x (s.cast (congrArg b (congrArg σ h.symm))) u = A'_blk y s u)
        (σ.symm_apply_apply i) r
    have hB_perm (i : Fin q) : B_blk (σ i) = B'_blk i := by
      ext u r; exact (by rintro _ _ rfl _; rfl : ∀ {x y : Fin q} (h : x = y) (s : Fin (b (σ y))),
        B'_blk x u (s.cast (congrArg b (congrArg σ h.symm))) = B'_blk y u s)
        (σ.symm_apply_apply i) r
    refine ⟨_, ⟨α, A_blk, B_blk, S, fun j ↦ ?_, rfl⟩, algEquiv_threeLayerCongrMid_eq τ ?_ ?_⟩
    · obtain ⟨i, rfl⟩ := σ.surjective j; rw [hA_perm i, hB_perm i]; exact hmem i
    · intro r u; obtain ⟨⟨i, r₀⟩, rfl⟩ := (multiStackEquiv _).surjective r; simp [τ, hA_perm]
    · intro r u; obtain ⟨⟨i, u₀⟩, rfl⟩ := (multiStackEquiv _).surjective u; simp [τ, hB_perm]

/-- `K`-algebra equivalence induced by permuting the factors of `multiStackSubalgebra A`. -/
noncomputable def multiStackPermAlgEquiv {K : Type*} [CommRing K] {a c q : ℕ} {b : Fin q → ℕ}
    (A : ∀ i : Fin q, Subalgebra K (Matrix (Fin (a + b i + c)) (Fin (a + b i + c)) K))
    (σ : Equiv.Perm (Fin q)) :
    multiStackSubalgebra A ≃ₐ[K] multiStackSubalgebra (fun i ↦ A (σ i)) :=
  ((Matrix.algEquivOfLinearEquiv (LinearEquiv.funCongrLeft K K
      (threeLayerCongrMid (multiStackPermMidEquiv b σ)).symm)).subalgebraMap
      (multiStackSubalgebra A)).trans
    (Subalgebra.equivOfEq _ _ (multiStackSubalgebra_map_perm A σ))

/-- **Remark (`\label{rem:stack-associative}`, commutativity).** `Matrix.stackSubalgebra A₁ A₂`
is conjugate via `Matrix.algEquivOfLinearEquiv` to `Matrix.stackSubalgebra A₂ A₁`. -/
theorem stackSubalgebra_map_comm {K : Type*} [CommRing K] {a b₁ b₂ c : ℕ}
    (A₁ : Subalgebra K (Matrix (Fin (a + b₁ + c)) (Fin (a + b₁ + c)) K))
    (A₂ : Subalgebra K (Matrix (Fin (a + b₂ + c)) (Fin (a + b₂ + c)) K)) :
    (Matrix.stackSubalgebra A₁ A₂).map (Matrix.algEquivOfLinearEquiv (LinearEquiv.funCongrLeft K K
        (threeLayerCongrMid ((finSumFinEquiv.symm.trans (Equiv.sumComm (Fin b₁) (Fin b₂))).trans
          finSumFinEquiv)).symm)).toAlgHom =
      Matrix.stackSubalgebra A₂ A₁ := by
  let τ : Fin (b₁ + b₂) ≃ Fin (b₂ + b₁) :=
    (finSumFinEquiv.symm.trans (Equiv.sumComm (Fin b₁) (Fin b₂))).trans finSumFinEquiv
  have hswap (A₁' : Matrix (Fin b₁) (Fin a) K) (A₂' : Matrix (Fin b₂) (Fin a) K)
      (B₁' : Matrix (Fin c) (Fin b₁) K) (B₂' : Matrix (Fin c) (Fin b₂) K)
      (α : K) (S : Matrix (Fin c) (Fin a) K) :
      (Matrix.algEquivOfLinearEquiv (LinearEquiv.funCongrLeft K K
          (threeLayerCongrMid τ).symm)).toAlgHom (Matrix.threeLayerMatrix a (b₁ + b₂) c α
          (Matrix.threeLayerFromRows A₁' A₂') (Matrix.threeLayerFromCols B₁' B₂') S) =
        Matrix.threeLayerMatrix a (b₂ + b₁) c α
          (Matrix.threeLayerFromRows A₂' A₁') (Matrix.threeLayerFromCols B₂' B₁') S :=
    algEquiv_threeLayerCongrMid_eq τ
      (fun r u ↦ by obtain ⟨r | r, rfl⟩ := finSumFinEquiv.surjective r <;> simp [τ])
      (fun r u ↦ by obtain ⟨u | u, rfl⟩ := finSumFinEquiv.surjective u <;> simp [τ])
  refine le_antisymm ?_ ?_
  · rintro _ ⟨M, ⟨α, A₁', B₁', A₂', B₂', S, h1, h2, rfl⟩, rfl⟩
    exact ⟨α, A₂', B₂', A₁', B₁', S, h2, h1, hswap A₁' A₂' B₁' B₂' α S⟩
  · rintro _ ⟨α, A₂', B₂', A₁', B₁', S, h2, h1, rfl⟩
    exact ⟨_, ⟨α, A₁', B₁', A₂', B₂', S, h1, h2, rfl⟩, hswap A₁' A₂' B₁' B₂' α S⟩

/-- `K`-algebra equivalence `Matrix.stackSubalgebra A₁ A₂ ≃ₐ[K] Matrix.stackSubalgebra A₂ A₁`. -/
noncomputable def stackSubalgebraCommAlgEquiv {K : Type*} [CommRing K] {a b₁ b₂ c : ℕ}
    (A₁ : Subalgebra K (Matrix (Fin (a + b₁ + c)) (Fin (a + b₁ + c)) K))
    (A₂ : Subalgebra K (Matrix (Fin (a + b₂ + c)) (Fin (a + b₂ + c)) K)) :
    Matrix.stackSubalgebra A₁ A₂ ≃ₐ[K] Matrix.stackSubalgebra A₂ A₁ :=
  ((Matrix.algEquivOfLinearEquiv (LinearEquiv.funCongrLeft K K
      (threeLayerCongrMid ((finSumFinEquiv.symm.trans (Equiv.sumComm (Fin b₁) (Fin b₂))).trans
        finSumFinEquiv)).symm)).subalgebraMap
      (Matrix.stackSubalgebra A₁ A₂)).trans
    (Subalgebra.equivOfEq _ _ (stackSubalgebra_map_comm A₁ A₂))

/-- **Remark (`\label{rem:stack-associative}`, associativity).**
`Matrix.stackSubalgebra (Matrix.stackSubalgebra A₁ A₂) A₃` is conjugate via
`Matrix.algEquivOfLinearEquiv` to `Matrix.stackSubalgebra A₁ (Matrix.stackSubalgebra A₂ A₃)`. -/
theorem stackSubalgebra_map_assoc {K : Type*} [CommRing K] {a b₁ b₂ b₃ c : ℕ}
    (A₁ : Subalgebra K (Matrix (Fin (a + b₁ + c)) (Fin (a + b₁ + c)) K))
    (A₂ : Subalgebra K (Matrix (Fin (a + b₂ + c)) (Fin (a + b₂ + c)) K))
    (A₃ : Subalgebra K (Matrix (Fin (a + b₃ + c)) (Fin (a + b₃ + c)) K)) :
    (Matrix.stackSubalgebra (Matrix.stackSubalgebra A₁ A₂) A₃).map
        (Matrix.algEquivOfLinearEquiv (LinearEquiv.funCongrLeft K K
          (threeLayerCongrMid (finCongr (Nat.add_assoc b₁ b₂ b₃))).symm)).toAlgHom =
      Matrix.stackSubalgebra A₁ (Matrix.stackSubalgebra A₂ A₃) := by
  let τ : Fin ((b₁ + b₂) + b₃) ≃ Fin (b₁ + (b₂ + b₃)) := finCongr (Nat.add_assoc b₁ b₂ b₃)
  let σ₃ : (Fin b₁ ⊕ (Fin b₂ ⊕ Fin b₃)) ≃ Fin (b₁ + (b₂ + b₃)) :=
    ((Equiv.refl (Fin b₁)).sumCongr finSumFinEquiv).trans finSumFinEquiv
  have hτ_inv (x : Fin b₁ ⊕ (Fin b₂ ⊕ Fin b₃)) : τ.symm (σ₃ x) = match x with
      | .inl r => finSumFinEquiv (.inl (finSumFinEquiv (.inl r)))
      | .inr (.inl r) => finSumFinEquiv (.inl (finSumFinEquiv (.inr r)))
      | .inr (.inr r) => finSumFinEquiv (.inr r) := by
    rcases x with r | (r | r)
    · exact Fin.ext (by simp [τ, σ₃])
    · exact Fin.ext (by simp [τ, σ₃])
    · exact Fin.ext (by simp [τ, σ₃]; omega)
  have hassoc (A₁' : Matrix (Fin b₁) (Fin a) K) (A₂' : Matrix (Fin b₂) (Fin a) K)
      (A₃' : Matrix (Fin b₃) (Fin a) K) (B₁' : Matrix (Fin c) (Fin b₁) K)
      (B₂' : Matrix (Fin c) (Fin b₂) K) (B₃' : Matrix (Fin c) (Fin b₃) K)
      (α : K) (S : Matrix (Fin c) (Fin a) K) :
      (Matrix.algEquivOfLinearEquiv (LinearEquiv.funCongrLeft K K
          (threeLayerCongrMid τ).symm)).toAlgHom (Matrix.threeLayerMatrix a ((b₁ + b₂) + b₃) c α
          (Matrix.threeLayerFromRows (Matrix.threeLayerFromRows A₁' A₂') A₃')
          (Matrix.threeLayerFromCols (Matrix.threeLayerFromCols B₁' B₂') B₃') S) =
        Matrix.threeLayerMatrix a (b₁ + (b₂ + b₃)) c α
          (Matrix.threeLayerFromRows A₁' (Matrix.threeLayerFromRows A₂' A₃'))
          (Matrix.threeLayerFromCols B₁' (Matrix.threeLayerFromCols B₂' B₃')) S :=
    algEquiv_threeLayerCongrMid_eq τ
      (fun r u ↦ by obtain ⟨x, rfl⟩ := σ₃.surjective r; rw [hτ_inv x]
                    rcases x with r | (r | r) <;> simp [σ₃])
      (fun r u ↦ by obtain ⟨x, rfl⟩ := σ₃.surjective u; rw [hτ_inv x]
                    rcases x with u | (u | u) <;> simp [σ₃])
  refine le_antisymm ?_ ?_
  · rintro _ ⟨M, ⟨α, A₁₂', B₁₂', A₃', B₃', S, h12, h3, rfl⟩, rfl⟩
    obtain ⟨_, A₁', B₁', A₂', B₂', _, h1, h2, h12_eq⟩ := Matrix.mem_stackSubalgebra_iff.mp h12
    rw [show A₁₂' = Matrix.threeLayerFromRows A₁' A₂' by
        simpa using congrArg Matrix.threeLayerBlock10 h12_eq,
      show B₁₂' = Matrix.threeLayerFromCols B₁' B₂' by
        simpa using congrArg Matrix.threeLayerBlock21 h12_eq]
    exact ⟨α, A₁', B₁', Matrix.threeLayerFromRows A₂' A₃', Matrix.threeLayerFromCols B₂' B₃', S,
      h1, ⟨0, A₂', B₂', A₃', B₃', 0, h2, h3, rfl⟩, hassoc A₁' A₂' A₃' B₁' B₂' B₃' α S⟩
  · rintro _ ⟨α, A₁', B₁', A₂₃', B₂₃', S, h1, h23, rfl⟩
    obtain ⟨_, A₂', B₂', A₃', B₃', _, h2, h3, h23_eq⟩ := Matrix.mem_stackSubalgebra_iff.mp h23
    rw [show A₂₃' = Matrix.threeLayerFromRows A₂' A₃' by
        simpa using congrArg Matrix.threeLayerBlock10 h23_eq,
      show B₂₃' = Matrix.threeLayerFromCols B₂' B₃' by
        simpa using congrArg Matrix.threeLayerBlock21 h23_eq]
    exact ⟨_, ⟨α, Matrix.threeLayerFromRows A₁' A₂', Matrix.threeLayerFromCols B₁' B₂',
        A₃', B₃', S, ⟨0, A₁', B₁', A₂', B₂', 0, h1, h2, rfl⟩, h3, rfl⟩,
      hassoc A₁' A₂' A₃' B₁' B₂' B₃' α S⟩

/-- `K`-algebra equivalence for associativity of `Matrix.stackSubalgebra`. -/
noncomputable def stackSubalgebraAssocAlgEquiv {K : Type*} [CommRing K] {a b₁ b₂ b₃ c : ℕ}
    (A₁ : Subalgebra K (Matrix (Fin (a + b₁ + c)) (Fin (a + b₁ + c)) K))
    (A₂ : Subalgebra K (Matrix (Fin (a + b₂ + c)) (Fin (a + b₂ + c)) K))
    (A₃ : Subalgebra K (Matrix (Fin (a + b₃ + c)) (Fin (a + b₃ + c)) K)) :
    Matrix.stackSubalgebra (Matrix.stackSubalgebra A₁ A₂) A₃ ≃ₐ[K]
      Matrix.stackSubalgebra A₁ (Matrix.stackSubalgebra A₂ A₃) :=
  ((Matrix.algEquivOfLinearEquiv (LinearEquiv.funCongrLeft K K
      (threeLayerCongrMid (finCongr (Nat.add_assoc b₁ b₂ b₃))).symm)).subalgebraMap
      (Matrix.stackSubalgebra (Matrix.stackSubalgebra A₁ A₂) A₃)).trans
    (Subalgebra.equivOfEq _ _ (stackSubalgebra_map_assoc A₁ A₂ A₃))

end StackAssociative

/-- **Joint non-vacuity witness for multi-factor stacking.** Over every field `K` and every
`1 ≤ q`, stacking `q` copies of `(1, 1, 1; 1)` realizes `(1, q, 1; q)`. -/
theorem isRealizableParamType_stack_witness (K : Type*) [Field K] (q : ℕ) (hq : 1 ≤ q) :
    IsRealizableParamType K 1 q 1 q := by
  simpa using (isRealizableParamType_one_one_one_one K).pow_stack hq

end Papers.arxiv_2605_01387

end

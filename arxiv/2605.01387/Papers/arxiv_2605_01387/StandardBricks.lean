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

public import Papers.arxiv_2605_01387.MultiStack
public import Papers.arxiv_2605_01387.LocalBounds
public import Mathlib.Algebra.TrivSqZeroExt.Basic

/-!
# Standard Bricks, Construction $C_1$, and Minimal Equality Bricks

Formalizes Sections 4.1 and 4.2 of Ma\l{}gorzata Nowak-K\k{e}pczyk's preprint
*Stack Constructions and Equality Cases for Laffey's Bound for Maximal Commutative Matrix Algebras*
(`arXiv:2605.01387v4`, `Stack_simplified.tex`, lines 966--1452):

1. **Standard bricks**: `standardBrick K a c` of parameter type
   `(a, a * c + 1, c; a + c)` over every field `K`, its `q`-fold stacks `standardBrickStack K a c q`
   attaining Laffey's signature bound with exact equality, and Laffey's classical equality family.
2. **Construction $C_1$**: `R = TrivSqZeroExt B (Fin r → N)` over
   `B = K ⊕ Hom(K^p, K^q)` acting on `V = (Fin r → B) × N`, with an explicit basis equivalence
   conjugating the represented algebra to the `p`-fold stack of `standardBrick K r q`.
3. **Minimal equality bricks**: sharp and exact equality types, primitive
   solutions `(minBrickB0 a c, minBrickD0 a c)`, and balanced/nearly balanced arithmetic.

All proofs use standard Lean axioms only.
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

private lemma congrMid_symm_in0 {a s₁ s₂ c : ℕ} (τ : Fin s₁ ≃ Fin s₂) (i : Fin a) :
    (threeLayerCongrMid (a := a) (c := c) τ).symm (Matrix.threeLayerIn0 a s₂ c i) =
      Matrix.threeLayerIn0 a s₁ c i := by
  change (Matrix.threeLayerEquiv a s₁ c) (((Equiv.refl _).sumCongr τ.symm).sumCongr (Equiv.refl _)
    ((Matrix.threeLayerEquiv a s₂ c).symm (Matrix.threeLayerIn0 a s₂ c i))) = _
  rw [in0_eq, Equiv.symm_apply_apply]; rfl
private lemma congrMid_symm_in1 {a s₁ s₂ c : ℕ} (τ : Fin s₁ ≃ Fin s₂) (i : Fin s₂) :
    (threeLayerCongrMid (a := a) (c := c) τ).symm (Matrix.threeLayerIn1 a s₂ c i) =
      Matrix.threeLayerIn1 a s₁ c (τ.symm i) := by
  change (Matrix.threeLayerEquiv a s₁ c) (((Equiv.refl _).sumCongr τ.symm).sumCongr (Equiv.refl _)
    ((Matrix.threeLayerEquiv a s₂ c).symm (Matrix.threeLayerIn1 a s₂ c i))) = _
  rw [in1_eq, Equiv.symm_apply_apply]; rfl
private lemma congrMid_symm_in2 {a s₁ s₂ c : ℕ} (τ : Fin s₁ ≃ Fin s₂) (i : Fin c) :
    (threeLayerCongrMid (a := a) (c := c) τ).symm (Matrix.threeLayerIn2 a s₂ c i) =
      Matrix.threeLayerIn2 a s₁ c i := by
  change (Matrix.threeLayerEquiv a s₁ c) (((Equiv.refl _).sumCongr τ.symm).sumCongr (Equiv.refl _)
    ((Matrix.threeLayerEquiv a s₂ c).symm (Matrix.threeLayerIn2 a s₂ c i))) = _
  rw [in2_eq, Equiv.symm_apply_apply]; rfl

/-! ### 1. Standard Brick Generators and Theorem -/

section StandardBrick

/-- Canonical middle-layer equivalence `Unit ⊕ (Fin c × Fin a) ≃ Fin (a * c + 1)`. -/
@[expose] def standardBrickMidEquiv (a c : ℕ) : Unit ⊕ (Fin c × Fin a) ≃ Fin (a * c + 1) :=
  let eUnit : Unit ≃ Fin 1 :=
    { toFun := fun _ ↦ 0, invFun := fun _ ↦ (), left_inv := fun () ↦ rfl,
      right_inv := fun i ↦ Subsingleton.elim 0 i }
  ((Equiv.sumComm Unit (Fin c × Fin a)).trans
    (((Equiv.prodComm (Fin c) (Fin a)).trans finProdFinEquiv).sumCongr eUnit)).trans finSumFinEquiv

/-- The `(1, 0)` generator blocks `(A_i, \widetilde A_r)` of `\mathcal B_{a,c}`. -/
def standardBrickA (K : Type*) [Ring K] (a c : ℕ) :
    Fin (a + c) → Matrix (Fin (a * c + 1)) (Fin a) K := fun k ↦ Matrix.of fun w u ↦
  match finSumFinEquiv.symm k, (standardBrickMidEquiv a c).symm w with
  | .inl i, .inl () => if u = i then 1 else 0
  | .inr r, .inr (s, j) => if s = r ∧ j = u then 1 else 0
  | _, _ => 0

/-- The `(2, 1)` generator blocks `(B_i, \widetilde B_r)` of `\mathcal B_{a,c}`. -/
def standardBrickB (K : Type*) [Ring K] (a c : ℕ) :
    Fin (a + c) → Matrix (Fin c) (Fin (a * c + 1)) K := fun k ↦ Matrix.of fun s w ↦
  match finSumFinEquiv.symm k, (standardBrickMidEquiv a c).symm w with
  | .inl i, .inr (s', j') => if s' = s ∧ j' = i then 1 else 0
  | .inr r, .inl () => if s = r then 1 else 0
  | _, _ => 0

theorem standardBrickA_def (K : Type*) [Ring K] (a c : ℕ) :
    standardBrickA K a c = fun k ↦ Matrix.of fun w u ↦
      match finSumFinEquiv.symm k, (standardBrickMidEquiv a c).symm w with
      | .inl i, .inl () => if u = i then 1 else 0
      | .inr r, .inr (s, j) => if s = r ∧ j = u then 1 else 0
      | _, _ => 0 := by rfl

theorem standardBrickB_def (K : Type*) [Ring K] (a c : ℕ) :
    standardBrickB K a c = fun k ↦ Matrix.of fun s w ↦
      match finSumFinEquiv.symm k, (standardBrickMidEquiv a c).symm w with
      | .inl i, .inr (s', j') => if s' = s ∧ j' = i then 1 else 0
      | .inr r, .inl () => if s = r then 1 else 0
      | _, _ => 0 := by rfl

section StandardBrickEval
variable (K : Type*) [Ring K] {a c : ℕ}

@[simp, grind =] theorem standardBrickA_castAdd_inl (i u : Fin a) (x : Unit) :
    standardBrickA K a c (Fin.castAdd c i) (standardBrickMidEquiv a c (.inl x)) u =
      if u = i then 1 else 0 := by
        cases x; rw [standardBrickA_def, ← finSumFinEquiv_apply_left]; simp
@[simp, grind =] theorem standardBrickA_castAdd_inr (i u : Fin a) (s : Fin c) (j : Fin a) :
    standardBrickA K a c (Fin.castAdd c i) (standardBrickMidEquiv a c (.inr (s, j))) u = 0 := by
  rw [standardBrickA_def, ← finSumFinEquiv_apply_left]; simp
@[simp, grind =] theorem standardBrickA_natAdd_inl (r : Fin c) (u : Fin a) (x : Unit) :
    standardBrickA K a c (Fin.natAdd a r) (standardBrickMidEquiv a c (.inl x)) u = 0 := by
  cases x; rw [standardBrickA_def, ← finSumFinEquiv_apply_right]; simp
@[simp, grind =] theorem standardBrickA_natAdd_inr (r s : Fin c) (j u : Fin a) :
    standardBrickA K a c (Fin.natAdd a r) (standardBrickMidEquiv a c (.inr (s, j))) u =
      if s = r ∧ j = u then 1 else 0 := by
  rw [standardBrickA_def, ← finSumFinEquiv_apply_right]; simp
@[simp, grind =] theorem standardBrickB_castAdd_inl (i : Fin a) (s : Fin c) (x : Unit) :
    standardBrickB K a c (Fin.castAdd c i) s (standardBrickMidEquiv a c (.inl x)) = 0 := by
  cases x; rw [standardBrickB_def, ← finSumFinEquiv_apply_left]; simp
@[simp, grind =] theorem standardBrickB_castAdd_inr (i j' : Fin a) (s s' : Fin c) :
    standardBrickB K a c (Fin.castAdd c i) s (standardBrickMidEquiv a c (.inr (s', j'))) =
      if s' = s ∧ j' = i then 1 else 0 := by
  rw [standardBrickB_def, ← finSumFinEquiv_apply_left]; simp
@[simp, grind =] theorem standardBrickB_natAdd_inl (r s : Fin c) (x : Unit) :
    standardBrickB K a c (Fin.natAdd a r) s (standardBrickMidEquiv a c (.inl x)) =
      if s = r then 1 else 0 := by
        cases x; rw [standardBrickB_def, ← finSumFinEquiv_apply_right]; simp
@[simp, grind =] theorem standardBrickB_natAdd_inr (r s s' : Fin c) (j' : Fin a) :
    standardBrickB K a c (Fin.natAdd a r) s (standardBrickMidEquiv a c (.inr (s', j'))) = 0 := by
  rw [standardBrickB_def, ← finSumFinEquiv_apply_right]; simp

@[simp] theorem standardBrickB_castAdd_mul_standardBrickA_castAdd (i j : Fin a) :
    standardBrickB K a c (Fin.castAdd c i) * standardBrickA K a c (Fin.castAdd c j) = 0 := by
  ext s u; rw [Matrix.mul_apply, ← Equiv.sum_comp (standardBrickMidEquiv a c),
    Fintype.sum_sum_type, Fintype.sum_prod_type]; simp
@[simp] theorem standardBrickB_natAdd_mul_standardBrickA_natAdd (r t : Fin c) :
    standardBrickB K a c (Fin.natAdd a r) * standardBrickA K a c (Fin.natAdd a t) = 0 := by
  ext s u; rw [Matrix.mul_apply, ← Equiv.sum_comp (standardBrickMidEquiv a c),
    Fintype.sum_sum_type, Fintype.sum_prod_type]; simp
@[simp] theorem standardBrickB_castAdd_mul_standardBrickA_natAdd (i : Fin a) (r : Fin c) :
    standardBrickB K a c (Fin.castAdd c i) * standardBrickA K a c (Fin.natAdd a r) =
      Matrix.single r i 1 := by
  ext s u; rw [Matrix.mul_apply, ← Equiv.sum_comp (standardBrickMidEquiv a c),
    Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [Fintype.sum_unique, standardBrickB_castAdd_inl, standardBrickA_natAdd_inl, mul_zero,
    zero_add, standardBrickB_castAdd_inr, standardBrickA_natAdd_inr, Matrix.single]
  rw [Finset.sum_eq_single s
    (fun s' _ hs' ↦ Finset.sum_eq_zero fun j' _ ↦ by simp [hs']) (by simp),
    Finset.sum_eq_single i (fun j' _ hj' ↦ by simp [hj']) (by simp)]
  by_cases hs : s = r <;> by_cases hu : i = u <;> simp [hs, hu, Ne.symm]
@[simp] theorem standardBrickB_natAdd_mul_standardBrickA_castAdd (r : Fin c) (i : Fin a) :
    standardBrickB K a c (Fin.natAdd a r) * standardBrickA K a c (Fin.castAdd c i) =
      Matrix.single r i 1 := by
  ext s u; rw [Matrix.mul_apply, ← Equiv.sum_comp (standardBrickMidEquiv a c),
    Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [Fintype.sum_unique, standardBrickB_natAdd_inl, standardBrickA_castAdd_inl,
    standardBrickB_natAdd_inr, standardBrickA_castAdd_inr, mul_zero, Finset.sum_const_zero,
    add_zero, Matrix.single]
  by_cases hs : s = r <;> by_cases hu : u = i <;> simp [hs, hu, Ne.symm]

/-- All generator pairs `(A_k, B_k)` of `standardBrick` satisfy `B_{k₁} A_{k₂} = B_{k₂} A_{k₁}`. -/
theorem standardBrick_comm (k₁ k₂ : Fin (a + c)) :
    standardBrickB K a c k₁ * standardBrickA K a c k₂ =
      standardBrickB K a c k₂ * standardBrickA K a c k₁ := by
  obtain ⟨i | r, rfl⟩ := finSumFinEquiv.surjective k₁ <;>
    obtain ⟨j | t, rfl⟩ := finSumFinEquiv.surjective k₂ <;> simp

private lemma sum_smul_A_inl (v : Fin (a + c) → K) (u : Fin a) (x : Unit) :
    (∑ k, v k • standardBrickA K a c k) (standardBrickMidEquiv a c (.inl x)) u =
      v (Fin.castAdd c u) := by
  rw [Matrix.sum_apply, ← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
  simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Matrix.smul_apply, smul_eq_mul,
    standardBrickA_castAdd_inl, standardBrickA_natAdd_inl, mul_zero, Finset.sum_const_zero,
    add_zero]
  rw [Finset.sum_eq_single u (fun i _ hi ↦ by simp [Ne.symm hi]) (by simp)]; simp
private lemma sum_smul_A_inr (v : Fin (a + c) → K) (s : Fin c) (j u : Fin a) :
    (∑ k, v k • standardBrickA K a c k) (standardBrickMidEquiv a c (.inr (s, j))) u =
      if j = u then v (Fin.natAdd a s) else 0 := by
  rw [Matrix.sum_apply, ← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
  simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Matrix.smul_apply, smul_eq_mul,
    standardBrickA_castAdd_inr, standardBrickA_natAdd_inr, mul_zero, Finset.sum_const_zero,
    zero_add]
  rw [Finset.sum_eq_single s (fun r _ hr ↦ by simp [Ne.symm hr]) (by simp)]
  by_cases hju : j = u <;> simp [hju]
private lemma sum_smul_B_inl (v : Fin (a + c) → K) (s : Fin c) (x : Unit) :
    (∑ k, v k • standardBrickB K a c k) s (standardBrickMidEquiv a c (.inl x)) =
      v (Fin.natAdd a s) := by
  rw [Matrix.sum_apply, ← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
  simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Matrix.smul_apply, smul_eq_mul,
    standardBrickB_castAdd_inl, standardBrickB_natAdd_inl, mul_zero, Finset.sum_const_zero,
    zero_add]
  rw [Finset.sum_eq_single s (fun t _ ht ↦ by simp [Ne.symm ht]) (by simp)]; simp
private lemma sum_smul_B_inr (v : Fin (a + c) → K) (s s' : Fin c) (j : Fin a) :
    (∑ k, v k • standardBrickB K a c k) s (standardBrickMidEquiv a c (.inr (s', j))) =
      if s' = s then v (Fin.castAdd c j) else 0 := by
  rw [Matrix.sum_apply, ← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
  simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Matrix.smul_apply, smul_eq_mul,
    standardBrickB_castAdd_inr, standardBrickB_natAdd_inr, mul_zero, Finset.sum_const_zero,
    add_zero]
  rw [Finset.sum_eq_single j (fun i _ hi ↦ by simp [Ne.symm hi]) (by simp)]
  by_cases hss' : s' = s <;> simp [hss']

end StandardBrickEval

/-- The standard brick matrix subalgebra `\mathcal B_{a,c} \le M_{a + (ac+1) + c}(K)`. -/
def standardBrick (K : Type*) [CommRing K] (a c : ℕ) :
    Subalgebra K (Matrix (Fin (a + (a * c + 1) + c)) (Fin (a + (a * c + 1) + c)) K) :=
  Matrix.threeLayerGenSubalgebra (standardBrickA K a c) (standardBrickB K a c)

theorem standardBrick_def (K : Type*) [CommRing K] (a c : ℕ) :
    standardBrick K a c =
      Matrix.threeLayerGenSubalgebra (standardBrickA K a c) (standardBrickB K a c) := by rfl

@[simp, grind =] theorem mem_standardBrick_iff {K : Type*} [CommRing K] {a c : ℕ}
    {M : Matrix (Fin (a + (a * c + 1) + c)) (Fin (a + (a * c + 1) + c)) K} :
    M ∈ standardBrick K a c ↔ ∃ (α : K) (v : Fin (a + c) → K) (S : Matrix (Fin c) (Fin a) K),
      M = Matrix.threeLayerMatrix a (a * c + 1) c α
        (∑ k, v k • standardBrickA K a c k) (∑ k, v k • standardBrickB K a c k) S := by rfl

/-- The `q`-fold stack `\mathcal B_{a,c}^{\star q}` of the standard brick, reindexed to
`Fin (a + q * (a * c + 1) + c)`. -/
noncomputable def standardBrickStack (K : Type*) [CommRing K] (a c q : ℕ) :
    Subalgebra K (Matrix (Fin (a + q * (a * c + 1) + c)) (Fin (a + q * (a * c + 1) + c)) K) :=
  (multiStackSubalgebra (fun _ : Fin q ↦ standardBrick K a c)).map
    (Matrix.algEquivOfLinearEquiv (LinearEquiv.funCongrLeft K K
      (threeLayerCongrMid (finCongr (by simp : ∑ _ : Fin q, (a * c + 1) = q * (a * c + 1)))).symm)
    ).toAlgHom

/-- Exact Laffey equality for the `q`-fold stack of the standard brick `B_{a,c}`. -/
theorem laffeyExpr_standardBrick_stack (a c q : ℕ) :
    Subalgebra.laffeyExpr a (q * (a * c + 1)) c = 1 + a * c + q * (a + c) := by
  rw [Subalgebra.laffeyExpr_def,
    show q * (a * c + 1) * (a + c) + a * c = a * c + q * (a + c) * (a * c + 1) by ring,
    Nat.add_mul_div_right _ _ (Nat.succ_pos _), Nat.div_eq_of_lt (Nat.lt_succ_self _), zero_add]

section StandardBrickField
variable {K : Type*} [Field K] {a c : ℕ}

/-- The `a + c` generator pairs of `standardBrick K a c` are linearly independent over any field.
-/
theorem standardBrick_linearIndependent :
    LinearIndependent K (fun k : Fin (a + c) ↦ (standardBrickA K a c k, standardBrickB K a c k)) :=
  Fintype.linearIndependent_iff.mpr fun v hv k ↦ by
    have hvA : ∑ k', v k' • standardBrickA K a c k' = 0 := by
      simpa [Prod.fst_sum] using congrArg Prod.fst hv
    have hvB : ∑ k', v k' • standardBrickB K a c k' = 0 := by
      simpa [Prod.snd_sum] using congrArg Prod.snd hv
    obtain ⟨i | r, rfl⟩ := finSumFinEquiv.surjective k
    · have h := congrFun (congrFun hvA (standardBrickMidEquiv a c (.inl ()))) i
      rw [sum_smul_A_inl] at h; simpa using h
    · have h := congrFun (congrFun hvB r) (standardBrickMidEquiv a c (.inl ()))
      rw [sum_smul_B_inl] at h; simpa using h

/-- The images of `standardBrickA K a c` span `W = K^{ac + 1}` when `1 ≤ a`. -/
theorem standardBrick_spanW (ha : 1 ≤ a) (w : Fin (a * c + 1)) :
    Pi.single w (1 : K) ∈ Submodule.span K
      { standardBrickA K a c k *ᵥ v | (k : Fin (a + c)) (v : Fin a → K) } := by
  obtain ⟨x | ⟨r, j⟩, rfl⟩ := (standardBrickMidEquiv a c).surjective w
  · refine Submodule.subset_span ⟨Fin.castAdd c ⟨0, ha⟩, Pi.single ⟨0, ha⟩ 1, ?_⟩
    ext w'; obtain ⟨y | ⟨s, j⟩, rfl⟩ := (standardBrickMidEquiv a c).surjective w'
    · cases x; cases y; simp only [Matrix.mulVec_single_one, Matrix.col_apply,
        standardBrickA_castAdd_inl, ↓reduceIte, Pi.single_eq_same]
    · simp only [Matrix.mulVec_single_one, Matrix.col_apply, standardBrickA_castAdd_inr,
        Pi.single_apply, (standardBrickMidEquiv a c).injective.eq_iff, reduceCtorEq, ↓reduceIte]
  · refine Submodule.subset_span ⟨Fin.natAdd a r, Pi.single j 1, ?_⟩
    ext w'; obtain ⟨y | ⟨s, j'⟩, rfl⟩ := (standardBrickMidEquiv a c).surjective w'
    · simp only [Matrix.mulVec_single_one, Matrix.col_apply, standardBrickA_natAdd_inl,
        Pi.single_apply, (standardBrickMidEquiv a c).injective.eq_iff, reduceCtorEq, ↓reduceIte]
    · simp only [Matrix.mulVec_single_one, Matrix.col_apply, standardBrickA_natAdd_inr,
        Pi.single_apply, (standardBrickMidEquiv a c).injective.eq_iff, Sum.inr.injEq, Prod.mk.injEq]

/-- The images of products `B_{k₁} A_{k₂}` span `Z = K^c` when `1 ≤ a`. -/
theorem standardBrick_spanZ (ha : 1 ≤ a) (r : Fin c) :
    Pi.single r (1 : K) ∈ Submodule.span K
      { (standardBrickB K a c k₁ * standardBrickA K a c k₂) *ᵥ v |
        (k₁ : Fin (a + c)) (k₂ : Fin (a + c)) (v : Fin a → K) } := by
  refine Submodule.subset_span ⟨Fin.natAdd a r, Fin.castAdd c ⟨0, ha⟩, Pi.single ⟨0, ha⟩ 1, ?_⟩
  rw [standardBrickB_natAdd_mul_standardBrickA_castAdd]
  ext s; simp [Matrix.single, Pi.single_apply, eq_comm]

/-- Every reduced centralizer pair of `standardBrick K a c` is a unique linear combination of the
`a + c` defining generator pairs. -/
theorem finrank_reducedCentralizer_standardBrick :
    Module.finrank K (reducedCentralizer (standardBrickA K a c) (standardBrickB K a c)) = a + c :=
  by
  let f : (Fin (a + c) → K) →ₗ[K]
      reducedCentralizer (standardBrickA K a c) (standardBrickB K a c) :=
    { toFun := fun v ↦ ⟨(∑ k, v k • standardBrickA K a c k, ∑ k, v k • standardBrickB K a c k),
        mem_reducedCentralizer_iff.mpr fun j ↦ by
          simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul]
          exact Finset.sum_congr rfl fun k _ ↦ by rw [standardBrick_comm K k j]⟩
      map_add' := fun _ _ ↦ Subtype.ext (Prod.ext
        (by simp [add_smul, Finset.sum_add_distrib]) (by simp [add_smul, Finset.sum_add_distrib]))
      map_smul' := fun _ _ ↦ Subtype.ext (Prod.ext
        (by simp [Finset.smul_sum, smul_smul]) (by simp [Finset.smul_sum, smul_smul])) }
  have hinj : Function.Injective f := (injective_iff_map_eq_zero f).mpr fun v hv ↦ funext
    (Fintype.linearIndependent_iff.mp (standardBrick_linearIndependent (K := K) (a := a) (c := c))
      v (Prod.ext (by simpa [f, Prod.fst_sum] using congrArg (Prod.fst ∘ Subtype.val) hv)
        (by simpa [f, Prod.snd_sum] using congrArg (Prod.snd ∘ Subtype.val) hv)))
  have hsurj : Function.Surjective f := by
    rintro ⟨⟨P, S⟩, hPS⟩; have hmem := mem_reducedCentralizer_iff.mp hPS
    let p : Fin a → K := fun j ↦ P (standardBrickMidEquiv a c (.inl ())) j
    let z : Fin c → K := fun s ↦ S s (standardBrickMidEquiv a c (.inl ()))
    let v : Fin (a + c) → K := fun k ↦ (finSumFinEquiv.symm k).elim p z
    have hP_inr (s : Fin c) (i u : Fin a) :
        P (standardBrickMidEquiv a c (.inr (s, i))) u = if u = i then z s else 0 := by
      have h := congrFun (congrFun (hmem (Fin.castAdd c i)) s) u
      rw [Matrix.mul_apply, Matrix.mul_apply, ← Equiv.sum_comp (standardBrickMidEquiv a c),
        ← Equiv.sum_comp (standardBrickMidEquiv a c), Fintype.sum_sum_type, Fintype.sum_sum_type,
        Fintype.sum_prod_type, Fintype.sum_prod_type] at h
      simp only [Fintype.sum_unique, standardBrickA_castAdd_inl, standardBrickA_castAdd_inr,
        mul_zero, Finset.sum_const_zero, add_zero, standardBrickB_castAdd_inl, zero_mul, zero_add,
        standardBrickB_castAdd_inr] at h
      rw [Finset.sum_eq_single s
        (fun s' _ hs' ↦ Finset.sum_eq_zero fun j' _ ↦ by simp [hs']) (by simp),
        Finset.sum_eq_single i (fun j' _ hj' ↦ by simp [hj']) (by simp)] at h
      simpa [z] using h.symm
    have hS_inr (s r : Fin c) (u : Fin a) :
        S s (standardBrickMidEquiv a c (.inr (r, u))) = if s = r then p u else 0 := by
      have h := congrFun (congrFun (hmem (Fin.natAdd a r)) s) u
      rw [Matrix.mul_apply, Matrix.mul_apply, ← Equiv.sum_comp (standardBrickMidEquiv a c),
        ← Equiv.sum_comp (standardBrickMidEquiv a c), Fintype.sum_sum_type, Fintype.sum_sum_type,
        Fintype.sum_prod_type, Fintype.sum_prod_type] at h
      simp only [Fintype.sum_unique, standardBrickA_natAdd_inl, mul_zero, zero_add,
        standardBrickA_natAdd_inr, standardBrickB_natAdd_inl, standardBrickB_natAdd_inr, zero_mul,
        Finset.sum_const_zero, add_zero] at h
      rw [Finset.sum_eq_single r
        (fun s' _ hs' ↦ Finset.sum_eq_zero fun j' _ ↦ by simp [hs']) (by simp),
        Finset.sum_eq_single u (fun j' _ hj' ↦ by simp [hj']) (by simp)] at h
      simpa [p] using h
    refine ⟨v, Subtype.ext (Prod.ext ?_ ?_)⟩
    · ext w u; change (∑ k, v k • standardBrickA K a c k) w u = P w u
      obtain ⟨x | ⟨s, j⟩, rfl⟩ := (standardBrickMidEquiv a c).surjective w
      · cases x; rw [sum_smul_A_inl]; simp [v, p, ← finSumFinEquiv_apply_left]
      · rw [sum_smul_A_inr, hP_inr]
        by_cases hju : j = u <;> simp [v, hju, Ne.symm, ← finSumFinEquiv_apply_right]
    · ext s w; change (∑ k, v k • standardBrickB K a c k) s w = S s w
      obtain ⟨x | ⟨r, u⟩, rfl⟩ := (standardBrickMidEquiv a c).surjective w
      · cases x; rw [sum_smul_B_inl]; simp [v, z, ← finSumFinEquiv_apply_right]
      · rw [sum_smul_B_inr, hS_inr]
        by_cases hrs : r = s <;> simp [v, hrs, Ne.symm, ← finSumFinEquiv_apply_left]
  rw [← (LinearEquiv.ofBijective f ⟨hinj, hsurj⟩).finrank_eq, Module.finrank_fin_fun]

/-- **Theorem (`\label{thm:standard-brick}`, single brick).** Over every field `K` and for all
`1 ≤ a`, `1 ≤ c`, `standardBrick K a c` realizes `(a, a * c + 1, c; a + c)`. -/
theorem isCubeZeroThreeLayer_standardBrick (ha : 1 ≤ a) (hc : 1 ≤ c) :
    IsCubeZeroThreeLayer a (a * c + 1) c (a + c) (standardBrick K a c) := by
  have hn : 1 ≤ a + (a * c + 1) + c := by omega
  have hcomm := standardBrick_comm K (a := a) (c := c)
  have hlin := standardBrick_linearIndependent (K := K) (a := a) (c := c)
  have hspanW := standardBrick_spanW (K := K) (c := c) ha
  have hspanZ := standardBrick_spanZ (K := K) (c := c) ha
  obtain ⟨hdeg, hsig⟩ :=
    Matrix.nilpotencyDegree_and_loewySig_threeLayerGen ha hc hcomm hspanW hspanZ
  have hfin := finrank_threeLayerGen_of_linearIndependent
    (A := standardBrickA K a c) (B := standardBrickB K a c) hn hlin
  rw [isCubeZeroThreeLayer_iff, standardBrick_def]
  exact ⟨(isMaximalCommutative_threeLayerGen_iff ha hc hcomm hlin hspanW).mpr
      finrank_reducedCentralizer_standardBrick,
    Matrix.isLocalRing_threeLayerGen a (a * c + 1) c hcomm hn,
    by intro _ _; exact bijective_residueField_threeLayerGen hn, hdeg, hsig, by omega⟩

private lemma isCubeZeroThreeLayer_map_congrMid {a b₁ b₂ c d : ℕ} (hb : b₁ = b₂)
    (A : Subalgebra K (Matrix (Fin (a + b₁ + c)) (Fin (a + b₁ + c)) K))
    (hA : IsCubeZeroThreeLayer a b₁ c d A) :
    IsCubeZeroThreeLayer a b₂ c d (A.map (Matrix.algEquivOfLinearEquiv
      (LinearEquiv.funCongrLeft K K (threeLayerCongrMid (finCongr hb)).symm)).toAlgHom) := by
  subst hb
  let e : (Fin (a + b₁ + c) → K) ≃ₗ[K] (Fin (a + b₁ + c) → K) :=
    LinearEquiv.funCongrLeft K K (threeLayerCongrMid (a := a) (c := c) (finCongr rfl)).symm
  let eMat := Matrix.algEquivOfLinearEquiv e
  obtain ⟨hmax, hloc, hbij, hdeg, hsig, hdim⟩ := (isCubeZeroThreeLayer_iff _ _ _ _ _).mp hA
  have hcomm : IsMulCommutative A := hmax.1
  have hloc' : IsLocalRing (A.map eMat.toAlgHom) :=
    let _ : Nontrivial (A.map eMat.toAlgHom) := (eMat.subalgebraMap A).injective.nontrivial
    IsLocalRing.of_surjective' (eMat.subalgebraMap A).toRingHom (eMat.subalgebraMap A).surjective
  have hdeg' : Subalgebra.nilpotencyDegree (A.map eMat.toAlgHom) = 3 :=
    (Subalgebra.nilpotencyDegree_map_algEquivOfLinearEquiv A e).trans hdeg
  rw [isCubeZeroThreeLayer_iff]
  refine ⟨(AlgEquiv.isMaximalCommutative_map_iff eMat A).mpr hmax, hloc', ?_, hdeg',
    fun hdeg'' ↦ ?_, ((eMat.subalgebraMap A).symm.toLinearEquiv.finrank_eq).trans hdim⟩
  · intro _ _; open scoped IsMulCommutative in
    let ψ := IsLocalRing.ResidueField.mapAlgEquiv (eMat.subalgebraMap A)
    rw [show algebraMap K (IsLocalRing.ResidueField (A.map eMat.toAlgHom)) =
      ψ.toRingHom.comp (algebraMap K _) from RingHom.ext fun r ↦ (ψ.commutes r).symm]
    exact ψ.bijective.comp hbij
  · ext i; simpa using (Subalgebra.loewySig_map_algEquivOfLinearEquiv A e
      (Fin.cast hdeg''.symm i)).trans (congrFun (hsig hdeg) i)

/-- **Theorem (`\label{thm:standard-brick}`, `q`-fold stack).** For `1 ≤ a`, `1 ≤ c`, `1 ≤ q`,
`standardBrickStack K a c q` realizes `(a, q * (a * c + 1), c; q * (a + c))`, has dimension
`1 + a * c + q * (a + c)`, and attains Laffey's signature bound with exact equality. -/
theorem standardBrick_stack (ha : 1 ≤ a) (hc : 1 ≤ c) {q : ℕ} (hq : 1 ≤ q) :
    IsCubeZeroThreeLayer a (q * (a * c + 1)) c (q * (a + c)) (standardBrickStack K a c q) ∧
      Module.finrank K (standardBrickStack K a c q) = 1 + a * c + q * (a + c) ∧
      Subalgebra.laffeyExpr a (q * (a * c + 1)) c = 1 + a * c + q * (a + c) := by
  have hcompat : IsCompatibleThreeLayer (fun _ : Fin q ↦ standardBrick K a c) :=
    (isCompatibleThreeLayer_iff _).mpr fun _ ↦
      ⟨Matrix.threeLayerGenSubalgebra_le_threeLayerAmbient _ _,
        Matrix.threeLayerSocleSubalgebra_le_threeLayerGenSubalgebra _ _⟩
  have hms := (isCubeZeroThreeLayer_multiStackSubalgebra hq (fun _ : Fin q ↦ standardBrick K a c)
    hcompat (fun _ ↦ isCubeZeroThreeLayer_standardBrick ha hc)).1
  rw [show ∑ _ : Fin q, (a + c) = q * (a + c) by simp] at hms
  have hcube := isCubeZeroThreeLayer_map_congrMid
    (by simp : ∑ _ : Fin q, (a * c + 1) = q * (a * c + 1))
    (multiStackSubalgebra (fun _ : Fin q ↦ standardBrick K a c)) hms
  exact ⟨hcube, ((isCubeZeroThreeLayer_iff _ _ _ _ _).mp hcube).2.2.2.2.2,
    laffeyExpr_standardBrick_stack a c q⟩

end StandardBrickField

/-- **Theorem (`\label{thm:standard-brick}`, realizability of `B_{a,c}`).** -/
theorem isRealizableParamType_standardBrick (K : Type*) [Field K] {a c : ℕ}
    (ha : 1 ≤ a) (hc : 1 ≤ c) : IsRealizableParamType K a (a * c + 1) c (a + c) :=
  (isRealizableParamType_iff _ _ _ _ _).mpr
    ⟨standardBrick K a c, isCubeZeroThreeLayer_standardBrick ha hc⟩

/-- **Theorem (`\label{thm:standard-brick}`, realizability of `B_{a,c}^{\star q}`).** -/
theorem isRealizableParamType_standardBrick_stack (K : Type*) [Field K] {a c q : ℕ}
    (ha : 1 ≤ a) (hc : 1 ≤ c) (hq : 1 ≤ q) :
    IsRealizableParamType K a (q * (a * c + 1)) c (q * (a + c)) :=
  (isRealizableParamType_iff _ _ _ _ _).mpr
    ⟨standardBrickStack K a c q, (standardBrick_stack ha hc hq).1⟩

/-- **Laffey's classical equality family** (`a = c = q = k`, `2 ≤ k`): realizes
`(k, k * (k * k + 1), k; k * (k + k))` of matrix size `k ^ 3 + 3 * k` and dimension
`3 * k ^ 2 + 1`, attaining Laffey's signature bound with exact equality. -/
theorem laffey_classical_family (K : Type*) [Field K] {k : ℕ} (hk : 2 ≤ k) :
    IsRealizableParamType K k (k * (k * k + 1)) k (k * (k + k)) ∧
      k + k * (k * k + 1) + k = k ^ 3 + 3 * k ∧
      Module.finrank K (standardBrickStack K k k k) = 3 * k ^ 2 + 1 ∧
      Subalgebra.laffeyExpr k (k * (k * k + 1)) k = 3 * k ^ 2 + 1 := by
  have hk1 : 1 ≤ k := by omega
  obtain ⟨hcube, hdim, hlaf⟩ := standardBrick_stack (K := K) hk1 hk1 hk1
  exact ⟨(isRealizableParamType_iff _ _ _ _ _).mpr ⟨standardBrickStack K k k k, hcube⟩,
    by ring, by rw [hdim]; ring, by rw [hlaf]; ring⟩

end StandardBrick

/-! ### 2. Module-Theoretic Construction $C_1$ -/

section ConstructionC1

/-- The base algebra $B = K I_{P \oplus Z} \oplus \mathrm{Hom}(P, Z)$ of construction $C_1$. -/
abbrev C1BaseAlgebra (K : Type*) (p q : ℕ) := TrivSqZeroExt K (Matrix (Fin q) (Fin p) K)

/-- The natural $B$-module $N = P \oplus Z = K^p \oplus K^q$ for construction $C_1$. -/
@[expose] def C1BaseModule (K : Type*) (p q : ℕ) : Type _ := (Fin p → K) × (Fin q → K)

instance instAddCommGroupC1BaseModule {K : Type*} [CommRing K] {p q : ℕ} :
    AddCommGroup (C1BaseModule K p q) := inferInstanceAs (AddCommGroup ((Fin p → K) × (Fin q → K)))
instance instModuleKC1BaseModule {K : Type*} [CommRing K] {p q : ℕ} :
    Module K (C1BaseModule K p q) := inferInstanceAs (Module K ((Fin p → K) × (Fin q → K)))

/-- Canonical $K$-linear identification `C1BaseModule K p q ≃ₗ[K] (Fin p → K) × (Fin q → K)`. -/
def c1BaseModuleEquiv (K : Type*) [CommRing K] (p q : ℕ) :
    C1BaseModule K p q ≃ₗ[K] (Fin p → K) × (Fin q → K) := LinearEquiv.refl K _

section C1ModuleInstances
variable {K : Type*} [CommRing K] {p q : ℕ}

/-- Natural left action of $B = K \oplus \mathrm{Hom}(P, Z)$ on $N = P \oplus Z$. -/
instance instModuleC1BaseAlgebraC1BaseModule :
    Module (C1BaseAlgebra K p q) (C1BaseModule K p q) where
  smul b x := (b.fst • x.1, b.snd *ᵥ x.1 + b.fst • x.2)
  one_smul x := Prod.ext (by change (1 : K) • x.1 = x.1; simp)
    (by change (0 : Matrix (Fin q) (Fin p) K) *ᵥ x.1 + (1 : K) • x.2 = x.2; simp)
  mul_smul b₁ b₂ x := Prod.ext
    (by change (b₁ * b₂).fst • x.1 = b₁.fst • (b₂.fst • x.1); simp [mul_smul])
    (funext fun i ↦ by
      change ((b₁ * b₂).snd *ᵥ x.1 + (b₁ * b₂).fst • x.2) i =
        (b₁.snd *ᵥ (b₂.fst • x.1) + b₁.fst • (b₂.snd *ᵥ x.1 + b₂.fst • x.2)) i
      simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, op_smul_eq_smul, Pi.add_apply,
        Pi.smul_apply, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_add,
        smul_smul, smul_eq_mul]; ring)
  smul_zero b := Prod.ext (by change b.fst • (0 : Fin p → K) = 0; simp)
    (by change b.snd *ᵥ (0 : Fin p → K) + b.fst • (0 : Fin q → K) = 0; simp)
  smul_add b x y := Prod.ext
    (by change b.fst • (x.1 + y.1) = b.fst • x.1 + b.fst • y.1; exact smul_add _ _ _)
    (funext fun i ↦ by
      change (b.snd *ᵥ (x.1 + y.1) + b.fst • (x.2 + y.2)) i =
        ((b.snd *ᵥ x.1 + b.fst • x.2) + (b.snd *ᵥ y.1 + b.fst • y.2)) i
      simp only [Matrix.mulVec_add, smul_add, Pi.add_apply]; ring)
  add_smul b₁ b₂ x := Prod.ext
    (by change (b₁ + b₂).fst • x.1 = b₁.fst • x.1 + b₂.fst • x.1; simp [add_smul])
    (funext fun i ↦ by
      change ((b₁ + b₂).snd *ᵥ x.1 + (b₁ + b₂).fst • x.2) i =
        ((b₁.snd *ᵥ x.1 + b₁.fst • x.2) + (b₂.snd *ᵥ x.1 + b₂.fst • x.2)) i
      simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, Matrix.add_mulVec, add_smul,
        Pi.add_apply]; ring)
  zero_smul x := Prod.ext (by change (0 : K) • x.1 = 0; simp)
    (by change (0 : Matrix (Fin q) (Fin p) K) *ᵥ x.1 + (0 : K) • x.2 = 0; simp)

instance instModuleOpC1BaseAlgebraC1BaseModule :
    Module (C1BaseAlgebra K p q)ᵐᵒᵖ (C1BaseModule K p q) where
  smul b x := b.unop • x
  one_smul _ := one_smul (C1BaseAlgebra K p q) _
  mul_smul b₁ b₂ x := by
    change (b₂.unop * b₁.unop) • x = b₁.unop • (b₂.unop • x); rw [mul_comm, mul_smul]
  smul_zero b := smul_zero b.unop
  smul_add b x y := smul_add b.unop x y
  add_smul b₁ b₂ x := add_smul b₁.unop b₂.unop x
  zero_smul x := zero_smul (C1BaseAlgebra K p q) x

instance instIsCentralScalarC1BaseModule :
    IsCentralScalar (C1BaseAlgebra K p q) (C1BaseModule K p q) := ⟨fun _ _ ↦ rfl⟩

instance instIsScalarTowerKC1BaseModule :
    IsScalarTower K (C1BaseAlgebra K p q) (C1BaseModule K p q) :=
  ⟨fun c b x ↦ Prod.ext
    (by change (c • b).fst • x.1 = c • (b.fst • x.1); simp [mul_smul])
    (by change (c • b).snd *ᵥ x.1 + (c • b).fst • x.2 = c • (b.snd *ᵥ x.1 + b.fst • x.2)
        simp [Matrix.smul_mulVec, smul_add, mul_smul])⟩

instance instSMulCommClassKOpC1BaseModule :
    SMulCommClass K (C1BaseAlgebra K p q)ᵐᵒᵖ (C1BaseModule K p q) :=
  ⟨fun c b x ↦ Prod.ext
    (by change c • (b.unop.fst • x.1) = b.unop.fst • (c • x.1); exact smul_comm _ _ _)
    (by change c • (b.unop.snd *ᵥ x.1 + b.unop.fst • x.2) =
          b.unop.snd *ᵥ (c • x.1) + b.unop.fst • (c • x.2)
        rw [smul_add, Matrix.mulVec_smul, smul_comm c b.unop.fst x.2])⟩

@[simp] theorem c1BaseModuleEquiv_bsmul (b : C1BaseAlgebra K p q) (x : C1BaseModule K p q) :
    c1BaseModuleEquiv K p q (b • x) =
      (b.fst • (c1BaseModuleEquiv K p q x).1,
        b.snd *ᵥ (c1BaseModuleEquiv K p q x).1 + b.fst • (c1BaseModuleEquiv K p q x).2) := by rfl

end C1ModuleInstances

/-- The trivial square-zero extension algebra $R = B \ltimes N^r$ of construction $C_1$. -/
abbrev C1Algebra (K : Type*) (p q r : ℕ) :=
  TrivSqZeroExt (C1BaseAlgebra K p q) (Fin r → C1BaseModule K p q)

/-- The representation space $V = B^r \oplus N$ of construction $C_1$. -/
abbrev C1Space (K : Type*) (p q r : ℕ) := (Fin r → C1BaseAlgebra K p q) × C1BaseModule K p q

/-- The canonical $K$-algebra representation $R = B \ltimes N^r \to \mathrm{End}_K(B^r \oplus N)$
of construction $C_1$: `(b, n) · (b', n') = (b · b', b · n' + ∑ j, b' j · n j)`. -/
def c1RepAlgHom (K : Type*) [CommRing K] (p q r : ℕ) :
    C1Algebra K p q r →ₐ[K] Module.End K (C1Space K p q r) :=
  let f : C1BaseAlgebra K p q →ₐ[K] Module.End K (C1Space K p q r) :=
    { toFun := fun b ↦
        { toFun := fun v ↦ (fun j ↦ b * v.1 j, b • v.2)
          map_add' := fun _ _ ↦ Prod.ext (funext fun _ ↦ mul_add _ _ _) (smul_add _ _ _)
          map_smul' := fun c v ↦ Prod.ext
            (funext fun j ↦ by
              change b * (c • v.1 j) = c • (b * v.1 j); exact mul_smul_comm c b (v.1 j))
            (by change b • (c • v.2) = c • (b • v.2); rw [smul_comm]) }
      map_one' := LinearMap.ext fun _ ↦ Prod.ext (funext fun _ ↦ one_mul _) (one_smul _ _)
      map_mul' := fun _ _ ↦
        LinearMap.ext fun _ ↦ Prod.ext (funext fun _ ↦ mul_assoc _ _ _) (mul_smul _ _ _)
      map_zero' := LinearMap.ext fun _ ↦ Prod.ext (funext fun _ ↦ zero_mul _) (zero_smul _ _)
      map_add' := fun _ _ ↦
        LinearMap.ext fun _ ↦ Prod.ext (funext fun _ ↦ add_mul _ _ _) (add_smul _ _ _)
      commutes' := fun c ↦ LinearMap.ext fun v ↦ Prod.ext
        (funext fun j ↦ by
          change algebraMap K (C1BaseAlgebra K p q) c * v.1 j = c • v.1 j
          rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul])
        (by change algebraMap K (C1BaseAlgebra K p q) c • v.2 = c • v.2
            rw [Algebra.algebraMap_eq_smul_one, smul_assoc, one_smul]) }
  let g : (Fin r → C1BaseModule K p q) →ₗ[K] Module.End K (C1Space K p q r) :=
    { toFun := fun n ↦
        { toFun := fun v ↦ (0, ∑ j : Fin r, v.1 j • n j)
          map_add' := fun _ _ ↦ Prod.ext (by simp) (by simp [add_smul, Finset.sum_add_distrib])
          map_smul' := fun _ _ ↦ Prod.ext (by simp) (by simp [smul_assoc, Finset.smul_sum]) }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ Prod.ext (by simp)
        (by simp [smul_add, Finset.sum_add_distrib])
      map_smul' := fun c n ↦ LinearMap.ext fun v ↦ Prod.ext (by simp) (by
        change (∑ j : Fin r, v.1 j • (c • n j)) = c • ∑ j : Fin r, v.1 j • n j
        rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun j _ ↦ (smul_comm c (v.1 j) (n j)).symm)
    }
  TrivSqZeroExt.lift f g
    (fun _ _ ↦ LinearMap.ext fun _ ↦ Prod.ext rfl (by
      change (∑ j : Fin r, (0 : C1BaseAlgebra K p q) • _) = 0; simp))
    (fun b n ↦ LinearMap.ext fun v ↦ Prod.ext
      (funext fun _ ↦ by change (0 : C1BaseAlgebra K p q) = b * 0; simp)
      (by change (∑ j : Fin r, v.1 j • (b • n j)) = b • ∑ j : Fin r, v.1 j • n j
          rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul, smul_smul, mul_comm]))
    (fun b n ↦ LinearMap.ext fun v ↦ Prod.ext rfl (by
      change (∑ j : Fin r, v.1 j • (b • n j)) = ∑ j : Fin r, (b * v.1 j) • n j
      exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul, mul_comm]))

@[simp] theorem c1RepAlgHom_apply {K : Type*} [CommRing K] {p q r : ℕ}
    (x : C1Algebra K p q r) (v : C1Space K p q r) :
    c1RepAlgHom K p q r x v =
      (fun j ↦ x.fst * v.1 j, x.fst • v.2 + ∑ j : Fin r, v.1 j • x.snd j) := by
  simp [c1RepAlgHom, TrivSqZeroExt.lift_def]

/-- For `1 ≤ r`, the representation `c1RepAlgHom` of `R = B ⋉ N^r` on `V = B^r ⊕ N` is faithful.
-/
theorem c1RepAlgHom_injective {K : Type*} [CommRing K] {p q r : ℕ} (hr : 1 ≤ r) :
    Function.Injective (c1RepAlgHom K p q r) := fun x y hxy ↦ by
  have hfst : x.fst = y.fst := by
    simpa using congrFun (congrArg Prod.fst (LinearMap.congr_fun hxy (fun _ ↦ 1, 0))) ⟨0, hr⟩
  have hsnd : x.snd = y.snd := funext fun j ↦ by
    have h2 := congrArg Prod.snd (LinearMap.congr_fun hxy (Pi.single j 1, 0))
    simp only [c1RepAlgHom_apply, smul_zero, zero_add] at h2
    rw [Finset.sum_eq_single j (fun j' _ hj' ↦ by simp [Pi.single_eq_of_ne hj']) (by simp),
      Finset.sum_eq_single j (fun j' _ hj' ↦ by simp [Pi.single_eq_of_ne hj']) (by simp)] at h2
    simpa using h2
  exact TrivSqZeroExt.ext hfst hsnd

private def c1MidEquiv (p q r : ℕ) :
    Fin p × (Unit ⊕ (Fin q × Fin r)) ≃ Fin (∑ _ : Fin p, (r * q + 1)) :=
  (((Equiv.refl (Fin p)).prodCongr (standardBrickMidEquiv r q)).trans
    (Equiv.sigmaEquivProd (Fin p) (Fin (r * q + 1))).symm).trans
    (multiStackEquiv (fun _ : Fin p ↦ r * q + 1))

private lemma c1MidEquiv_apply (p q r : ℕ) (i : Fin p) (x : Unit ⊕ (Fin q × Fin r)) :
    c1MidEquiv p q r (i, x) =
      multiStackEquiv (fun _ : Fin p ↦ r * q + 1) ⟨i, standardBrickMidEquiv r q x⟩ := rfl

/-- Explicit basis equivalence `V = B^r ⊕ N ≃ₗ[K] K^{r + p(rq + 1) + q}` realizing
$V = K^r \oplus \bigoplus_{i=1}^p (K \oplus (K^q \otimes K^r)) \oplus K^q$. -/
def c1BasisEquiv (K : Type*) [CommRing K] (p q r : ℕ) :
    C1Space K p q r ≃ₗ[K] (Fin (r + (∑ _ : Fin p, (r * q + 1)) + q) → K) :=
  let b : Fin p → ℕ := fun _ ↦ r * q + 1
  { toFun := fun v idx ↦
      match (Matrix.threeLayerEquiv r (∑ i, b i) q).symm idx with
      | .inl (.inl j) => (v.1 j).fst
      | .inl (.inr m) =>
          match (c1MidEquiv p q r).symm m with
          | (i, .inl ()) => v.2.1 i
          | (i, .inr (s, j)) => (v.1 j).snd s i
      | .inr s => v.2.2 s
    invFun := fun f ↦
      (fun j ↦ TrivSqZeroExt.inl (f (Matrix.threeLayerIn0 r (∑ i, b i) q j)) +
          TrivSqZeroExt.inr (Matrix.of fun s i ↦ f (Matrix.threeLayerIn1 r (∑ i, b i) q
            (c1MidEquiv p q r (i, .inr (s, j))))),
        (fun i ↦ f (Matrix.threeLayerIn1 r (∑ i, b i) q (c1MidEquiv p q r (i, .inl ()))),
          fun s ↦ f (Matrix.threeLayerIn2 r (∑ i, b i) q s)))
    left_inv := fun v ↦ Prod.ext
      (funext fun j ↦ TrivSqZeroExt.ext (by simp [in0_eq]) (by ext s i; simp [in1_eq]))
      (Prod.ext (funext fun i ↦ by simp [in1_eq]) (funext fun s ↦ by simp [in2_eq]))
    right_inv := fun f ↦ funext fun idx ↦ by
      obtain ⟨(j | m) | s, rfl⟩ := (Matrix.threeLayerEquiv r (∑ i, b i) q).surjective idx
      · simp [in0_eq]
      · obtain ⟨⟨i, x | ⟨s, j⟩⟩, rfl⟩ := (c1MidEquiv p q r).surjective m <;>
          [cases x; skip] <;> simp [in1_eq]
      · simp [in2_eq]
    map_add' := fun v₁ v₂ ↦ funext fun idx ↦ by
      obtain ⟨(j | m) | s, rfl⟩ := (Matrix.threeLayerEquiv r (∑ i, b i) q).surjective idx
      · simp
      · obtain ⟨⟨i, x | ⟨s, j⟩⟩, rfl⟩ := (c1MidEquiv p q r).surjective m
        · cases x; simp only [Equiv.symm_apply_apply, Pi.add_apply]; rfl
        · simp
      · simp only [Equiv.symm_apply_apply, Pi.add_apply]; rfl
    map_smul' := fun c v ↦ funext fun idx ↦ by
      obtain ⟨(j | m) | s, rfl⟩ := (Matrix.threeLayerEquiv r (∑ i, b i) q).surjective idx
      · simp
      · obtain ⟨⟨i, x | ⟨s, j⟩⟩, rfl⟩ := (c1MidEquiv p q r).surjective m
        · cases x; simp only [Equiv.symm_apply_apply, Pi.smul_apply]; rfl
        · simp
      · simp only [Equiv.symm_apply_apply, Pi.smul_apply]; rfl }

@[simp] theorem c1BasisEquiv_in0 {K : Type*} [CommRing K] {p q r : ℕ}
    (v : C1Space K p q r) (j : Fin r) :
    c1BasisEquiv K p q r v (Matrix.threeLayerIn0 r (∑ _ : Fin p, (r * q + 1)) q j) =
      (v.1 j).fst := by simp [c1BasisEquiv, in0_eq]
@[simp] theorem c1BasisEquiv_in1_inl {K : Type*} [CommRing K] {p q r : ℕ}
    (v : C1Space K p q r) (i : Fin p) (x : Unit) :
    c1BasisEquiv K p q r v (Matrix.threeLayerIn1 r (∑ _ : Fin p, (r * q + 1)) q
      (multiStackEquiv (fun _ : Fin p ↦ r * q + 1) ⟨i, standardBrickMidEquiv r q (.inl x)⟩)) =
      (c1BaseModuleEquiv K p q v.2).1 i := by
  cases x; rw [← c1MidEquiv_apply]; simp [c1BasisEquiv, in1_eq]; rfl
@[simp] theorem c1BasisEquiv_in1_inr {K : Type*} [CommRing K] {p q r : ℕ}
    (v : C1Space K p q r) (i : Fin p) (s : Fin q) (j : Fin r) :
    c1BasisEquiv K p q r v (Matrix.threeLayerIn1 r (∑ _ : Fin p, (r * q + 1)) q
      (multiStackEquiv (fun _ : Fin p ↦ r * q + 1)
        ⟨i, standardBrickMidEquiv r q (.inr (s, j))⟩)) =
      (v.1 j).snd s i := by rw [← c1MidEquiv_apply]; simp [c1BasisEquiv, in1_eq]
@[simp] theorem c1BasisEquiv_in2 {K : Type*} [CommRing K] {p q r : ℕ}
    (v : C1Space K p q r) (s : Fin q) :
    c1BasisEquiv K p q r v (Matrix.threeLayerIn2 r (∑ _ : Fin p, (r * q + 1)) q s) =
      (c1BaseModuleEquiv K p q v.2).2 s := by simp [c1BasisEquiv, in2_eq]; rfl

private lemma c1_matrix_eq_threeLayer {K : Type*} [CommRing K] {p q r : ℕ}
    (x : C1Algebra K p q r) :
    let e := c1BasisEquiv K p q r
    let coeff : Fin p → Fin (r + q) → K :=
      fun i k ↦ (finSumFinEquiv.symm k).elim (fun j ↦ (x.snd j).1 i) (fun t ↦ x.fst.snd t i)
    let A_blk : ∀ _ : Fin p, Matrix (Fin (r * q + 1)) (Fin r) K :=
      fun i ↦ ∑ k, coeff i k • standardBrickA K r q k
    let B_blk : ∀ _ : Fin p, Matrix (Fin q) (Fin (r * q + 1)) K :=
      fun i ↦ ∑ k, coeff i k • standardBrickB K r q k
    let S : Matrix (Fin q) (Fin r) K := Matrix.of fun s j ↦ (x.snd j).2 s
    LinearMap.toMatrixAlgEquiv' (e.conjAlgEquiv K (c1RepAlgHom K p q r x)) =
      Matrix.threeLayerMatrix r (∑ _ : Fin p, (r * q + 1)) q x.fst.fst
        (multiStackFromRows A_blk) (multiStackFromCols B_blk) S := by
  intro e coeff A_blk B_blk S
  apply Matrix.toLin'.injective; apply LinearMap.ext; intro u; obtain ⟨v, rfl⟩ := e.surjective u
  change LinearMap.toMatrix' (e.conj (c1RepAlgHom K p q r x)) *ᵥ e v = _ *ᵥ e v
  rw [LinearMap.toMatrix'_mulVec, LinearEquiv.conj_apply_apply, e.symm_apply_apply]
  have hA_inl (i : Fin p) (j : Fin r) (u₀ : Unit) :
      A_blk i (standardBrickMidEquiv r q (.inl u₀)) j = (x.snd j).1 i := by
    dsimp only [A_blk]; rw [sum_smul_A_inl]; simp [coeff, ← finSumFinEquiv_apply_left]
  have hA_inr (i : Fin p) (s : Fin q) (j j' : Fin r) :
      A_blk i (standardBrickMidEquiv r q (.inr (s, j))) j' =
        if j = j' then x.fst.snd s i else 0 := by
    dsimp only [A_blk]; rw [sum_smul_A_inr]
    by_cases h : j = j' <;> simp [coeff, h, ← finSumFinEquiv_apply_right]
  have hB_inl (i : Fin p) (s : Fin q) (u₀ : Unit) :
      B_blk i s (standardBrickMidEquiv r q (.inl u₀)) = x.fst.snd s i := by
    dsimp only [B_blk]; rw [sum_smul_B_inl]; simp [coeff, ← finSumFinEquiv_apply_right]
  have hB_inr (i : Fin p) (s s' : Fin q) (j : Fin r) :
      B_blk i s (standardBrickMidEquiv r q (.inr (s', j))) =
        if s' = s then (x.snd j).1 i else 0 := by
    dsimp only [B_blk]; rw [sum_smul_B_inr]
    by_cases h : s' = s <;> simp [coeff, h, ← finSumFinEquiv_apply_left]
  funext idx
  obtain ⟨(j | m) | s, rfl⟩ :=
    (Matrix.threeLayerEquiv r (∑ _ : Fin p, (r * q + 1)) q).surjective idx
  · change e (c1RepAlgHom K p q r x v) (Matrix.threeLayerIn0 r _ q j) =
      (_ *ᵥ e v) (Matrix.threeLayerIn0 r _ q j)
    simp [e, Matrix.mulVec, dotProduct, Matrix.sum_threeLayer]
  · obtain ⟨⟨i, w⟩, rfl⟩ := (multiStackEquiv (fun _ : Fin p ↦ r * q + 1)).surjective m
    obtain ⟨u₀ | ⟨s, j⟩, rfl⟩ := (standardBrickMidEquiv r q).surjective w
    · change e (c1RepAlgHom K p q r x v) (Matrix.threeLayerIn1 r _ q _) =
        (_ *ᵥ e v) (Matrix.threeLayerIn1 r _ q _)
      rw [c1RepAlgHom_apply, c1BasisEquiv_in1_inl, map_add, c1BaseModuleEquiv_bsmul, map_sum]
      simp only [Prod.fst_add, Prod.fst_sum, c1BaseModuleEquiv_bsmul, Pi.add_apply, Pi.smul_apply,
        Finset.sum_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.sum_threeLayer,
        Matrix.threeLayerMatrix_apply_10, Matrix.threeLayerMatrix_apply_11,
        Matrix.threeLayerMatrix_apply_12, zero_mul, Finset.sum_const_zero, add_zero, ite_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, multiStackFromRows_apply_equiv, e,
        c1BasisEquiv_in0, c1BasisEquiv_in1_inl, hA_inl]
      rw [add_comm]
      exact congrArg (· + x.fst.fst * (c1BaseModuleEquiv K p q v.2).1 i)
        (Finset.sum_congr rfl fun j _ ↦ mul_comm _ _)
    · change e (c1RepAlgHom K p q r x v) (Matrix.threeLayerIn1 r _ q _) =
        (_ *ᵥ e v) (Matrix.threeLayerIn1 r _ q _)
      rw [c1RepAlgHom_apply, c1BasisEquiv_in1_inr]
      simp only [TrivSqZeroExt.snd_mul, op_smul_eq_smul, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.sum_threeLayer,
        Matrix.threeLayerMatrix_apply_10, Matrix.threeLayerMatrix_apply_11,
        Matrix.threeLayerMatrix_apply_12, zero_mul, Finset.sum_const_zero, add_zero, ite_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, multiStackFromRows_apply_equiv, e,
        c1BasisEquiv_in0, c1BasisEquiv_in1_inr, hA_inr]; ring
  · change e (c1RepAlgHom K p q r x v) (Matrix.threeLayerIn2 r _ q s) =
      (_ *ᵥ e v) (Matrix.threeLayerIn2 r _ q s)
    rw [c1RepAlgHom_apply, c1BasisEquiv_in2, map_add, c1BaseModuleEquiv_bsmul, map_sum]
    simp only [Prod.snd_add, Prod.snd_sum, c1BaseModuleEquiv_bsmul, Pi.add_apply, Pi.smul_apply,
      Finset.sum_apply, Finset.sum_add_distrib, smul_eq_mul, Matrix.mulVec, dotProduct,
      Matrix.sum_threeLayer, Matrix.threeLayerMatrix_apply_20, Matrix.threeLayerMatrix_apply_21,
      Matrix.threeLayerMatrix_apply_22, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, e, c1BasisEquiv_in0, c1BasisEquiv_in2, S, Matrix.of_apply]
    rw [← Equiv.sum_comp (multiStackEquiv (fun _ : Fin p ↦ r * q + 1)), Fintype.sum_sigma]
    have hinner (i : Fin p) : ∑ w : Fin (r * q + 1),
        multiStackFromCols B_blk s (multiStackEquiv (fun _ : Fin p ↦ r * q + 1) ⟨i, w⟩) *
          c1BasisEquiv K p q r v (Matrix.threeLayerIn1 r (∑ _ : Fin p, (r * q + 1)) q
            (multiStackEquiv (fun _ : Fin p ↦ r * q + 1) ⟨i, w⟩)) =
        x.fst.snd s i * (c1BaseModuleEquiv K p q v.2).1 i +
          ∑ j : Fin r, (v.1 j).snd s i * (x.snd j).1 i := by
      rw [← Equiv.sum_comp (standardBrickMidEquiv r q), Fintype.sum_sum_type,
        Fintype.sum_unique, Fintype.sum_prod_type]
      simp only [multiStackFromCols_apply_equiv, c1BasisEquiv_in1_inl, c1BasisEquiv_in1_inr,
        hB_inl, hB_inr]
      congr 1
      rw [Finset.sum_eq_single s
        (fun s' _ hs' ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hs']) (by simp)]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_comm]
    simp_rw [hinner, Finset.sum_add_distrib]; rw [Finset.sum_comm]
    have heq : ∀ y : C1BaseModule K p q, c1BaseModuleEquiv K p q y = y := fun _ ↦ rfl
    simp_rw [heq]
    have hS : ∑ j : Fin r, (x.snd j).2 s * (v.1 j).fst =
        ∑ j : Fin r, (v.1 j).fst * (x.snd j).2 s := Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hS]; ring

/-- **Remark (`\label{rem:C1}`, exact matrix conjugation).** Under `c1BasisEquiv K p q r`,
`(c1RepAlgHom K p q r).range` conjugates onto
`multiStackSubalgebra (fun _ : Fin p ↦ standardBrick K r q)`. -/
theorem c1RepAlgHom_range_map_eq_multiStack (K : Type*) [CommRing K] (p q r : ℕ) :
    (c1RepAlgHom K p q r).range.map
        ((c1BasisEquiv K p q r).conjAlgEquiv K |>.trans LinearMap.toMatrixAlgEquiv').toAlgHom =
      multiStackSubalgebra (fun _ : Fin p ↦ standardBrick K r q) := by
  apply le_antisymm
  · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact mem_multiStackSubalgebra_iff.mpr ⟨x.fst.fst,
      fun i ↦ ∑ k, (finSumFinEquiv.symm k).elim
        (fun j ↦ (x.snd j).1 i) (fun t ↦ x.fst.snd t i) • standardBrickA K r q k,
      fun i ↦ ∑ k, (finSumFinEquiv.symm k).elim
        (fun j ↦ (x.snd j).1 i) (fun t ↦ x.fst.snd t i) • standardBrickB K r q k,
      Matrix.of fun s j ↦ (x.snd j).2 s,
      fun i ↦ (mem_standardBrick_iff).mpr ⟨0, _, 0, rfl⟩, c1_matrix_eq_threeLayer x⟩
  · intro M hM
    obtain ⟨α, A_blk, B_blk, S, hmem, rfl⟩ := mem_multiStackSubalgebra_iff.mp hM
    choose α₀ v₀ S₀ hv using fun i ↦ (mem_standardBrick_iff).mp (hmem i)
    have hA (i : Fin p) : A_blk i = ∑ k, v₀ i k • standardBrickA K r q k := by
      simpa using congrArg Matrix.threeLayerBlock10 (hv i)
    have hB (i : Fin p) : B_blk i = ∑ k, v₀ i k • standardBrickB K r q k := by
      simpa using congrArg Matrix.threeLayerBlock21 (hv i)
    let b : C1BaseAlgebra K p q :=
      TrivSqZeroExt.inl α + TrivSqZeroExt.inr (Matrix.of fun t i ↦ v₀ i (Fin.natAdd r t))
    let n : Fin r → C1BaseModule K p q :=
      fun j ↦ (fun i ↦ v₀ i (Fin.castAdd q j), fun s ↦ S s j)
    let x : C1Algebra K p q r := TrivSqZeroExt.inl b + TrivSqZeroExt.inr n
    refine ⟨c1RepAlgHom K p q r x, ⟨x, rfl⟩, ?_⟩
    have hmat := c1_matrix_eq_threeLayer x; dsimp only at hmat
    have hx_fst : x.fst = b := by
      change (TrivSqZeroExt.inl b + TrivSqZeroExt.inr n).fst = b
      rw [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]
    have hx_snd : x.snd = n := by
      change (TrivSqZeroExt.inl b + TrivSqZeroExt.inr n).snd = n
      rw [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]
    have hcoeff (i : Fin p) (k : Fin (r + q)) :
        (finSumFinEquiv.symm k).elim (fun j ↦ (x.snd j).1 i) (fun t ↦ x.fst.snd t i) =
          v₀ i k := by
      obtain ⟨j | t, rfl⟩ := finSumFinEquiv.surjective k <;> simp [hx_fst, hx_snd, b, n]
    rw [show (fun i ↦ ∑ k, (finSumFinEquiv.symm k).elim
        (fun j ↦ (x.snd j).1 i) (fun t ↦ x.fst.snd t i) • standardBrickA K r q k) = A_blk from
        funext fun i ↦ by simp_rw [hcoeff, hA],
      show (fun i ↦ ∑ k, (finSumFinEquiv.symm k).elim
        (fun j ↦ (x.snd j).1 i) (fun t ↦ x.fst.snd t i) • standardBrickB K r q k) = B_blk from
        funext fun i ↦ by simp_rw [hcoeff, hB],
      show (Matrix.of fun s j ↦ (x.snd j).2 s) = S by ext s j; simp [hx_snd, n],
      show x.fst.fst = α by simp [hx_fst, b]] at hmat
    exact hmat

/-- **Remark (`\label{rem:C1}`, generator-form equality).** The conjugated image of construction
$C_1$ equals `Matrix.threeLayerGenSubalgebra` on the `p`-fold stacked standard brick generators. -/
theorem c1RepAlgHom_range_map_eq_threeLayerGen (K : Type*) [CommRing K] (p q r : ℕ) :
    (c1RepAlgHom K p q r).range.map
        ((c1BasisEquiv K p q r).conjAlgEquiv K |>.trans LinearMap.toMatrixAlgEquiv').toAlgHom =
      Matrix.threeLayerGenSubalgebra
        (multiStackGenA (fun _ : Fin p ↦ standardBrickA K r q))
        (multiStackGenB (fun _ : Fin p ↦ standardBrickB K r q)) := by
  rw [c1RepAlgHom_range_map_eq_multiStack,
    show (fun _ : Fin p ↦ standardBrick K r q) =
      fun _ ↦ Matrix.threeLayerGenSubalgebra (standardBrickA K r q) (standardBrickB K r q) from
      funext fun _ ↦ standardBrick_def K r q, ← multiStackGenSubalgebra_def]
  exact multiStackGenSubalgebra_eq_threeLayerGenSubalgebra
    (fun _ : Fin p ↦ standardBrickA K r q) (fun _ : Fin p ↦ standardBrickB K r q)

/-- Reindexed basis equivalence `V = B^r ⊕ N ≃ₗ[K] (Fin (r + p * (r * q + 1) + q) → K)`. -/
def c1BasisEquivMul (K : Type*) [CommRing K] (p q r : ℕ) :
    C1Space K p q r ≃ₗ[K] (Fin (r + p * (r * q + 1) + q) → K) :=
  (c1BasisEquiv K p q r).trans (LinearEquiv.funCongrLeft K K
    (threeLayerCongrMid (a := r) (c := q)
      (finCongr (by simp : ∑ _ : Fin p, (r * q + 1) = p * (r * q + 1)))).symm)

/-- **Remark (`\label{rem:C1}`, reindexed stack form).** Under `c1BasisEquivMul K p q r`, the
represented algebra of construction $C_1$ conjugates to `standardBrickStack K r q p`. -/
theorem c1RepAlgHom_range_map_eq_standardBrickStack (K : Type*) [CommRing K] (p q r : ℕ) :
    (c1RepAlgHom K p q r).range.map
        ((c1BasisEquivMul K p q r).conjAlgEquiv K |>.trans LinearMap.toMatrixAlgEquiv').toAlgHom =
      standardBrickStack K r q p := by
  let σ := LinearEquiv.funCongrLeft K K (threeLayerCongrMid (a := r) (c := q) (finCongr
    (by simp : ∑ _ : Fin p, (r * q + 1) = p * (r * q + 1)))).symm
  have hcomp : (((c1BasisEquivMul K p q r).conjAlgEquiv K).trans
      LinearMap.toMatrixAlgEquiv').toAlgHom =
      (Matrix.algEquivOfLinearEquiv σ).toAlgHom.comp
      (((c1BasisEquiv K p q r).conjAlgEquiv K).trans LinearMap.toMatrixAlgEquiv').toAlgHom := by
    apply AlgHom.ext; intro T; apply Matrix.toLin'.injective; apply LinearMap.ext; intro v
    obtain ⟨w, rfl⟩ := (c1BasisEquivMul K p q r).surjective v
    change LinearMap.toMatrix' ((c1BasisEquivMul K p q r).conj T) *ᵥ (c1BasisEquivMul K p q r w) =
      (Matrix.algEquivOfLinearEquiv σ (LinearMap.toMatrix' ((c1BasisEquiv K p q r).conj T))) *ᵥ
        (σ (c1BasisEquiv K p q r w))
    rw [Matrix.algEquivOfLinearEquiv_mulVec, LinearMap.toMatrix'_mulVec,
      LinearMap.toMatrix'_mulVec, LinearEquiv.conj_apply_apply, LinearEquiv.conj_apply_apply,
      LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]; rfl
  rw [hcomp, ← Subalgebra.map_map, c1RepAlgHom_range_map_eq_multiStack]; rfl

/-- **Remark (`\label{rem:C1}`, algebra isomorphism).** For `1 ≤ r`, construction $C_1$ yields a
$K$-algebra isomorphism `C1Algebra K p q r ≃ₐ[K] standardBrickStack K r q p`. -/
noncomputable def c1AlgEquivStandardBrickStack (K : Type*) [CommRing K] {p q r : ℕ} (hr : 1 ≤ r) :
    C1Algebra K p q r ≃ₐ[K] standardBrickStack K r q p :=
  let Φ := ((c1BasisEquivMul K p q r).conjAlgEquiv K).trans LinearMap.toMatrixAlgEquiv'
  ((AlgEquiv.ofInjective (c1RepAlgHom K p q r) (c1RepAlgHom_injective hr)).trans
    (Φ.subalgebraMap (c1RepAlgHom K p q r).range)).trans
    (Subalgebra.equivOfEq _ _ (c1RepAlgHom_range_map_eq_standardBrickStack K p q r))

/-- **Remark (`\label{rem:C1}`, `p = 1` specialization).** Setting `p = 1` recovers the standard
brick `standardBrick K r q` up to basis change. -/
theorem c1_p_eq_one_equiv_standardBrick (K : Type*) [CommRing K] {q r : ℕ} (hr : 1 ≤ r) :
    Nonempty (C1Algebra K 1 q r ≃ₐ[K] standardBrick K r q) := by
  let σ : Fin (∑ _ : Fin 1, (r * q + 1)) ≃ Fin (r * q + 1) := finCongr (by simp)
  let e₀ := LinearEquiv.funCongrLeft K K (threeLayerCongrMid (a := r) (c := q) σ).symm
  have hσ (x : Fin (r * q + 1)) :
      σ.symm x = multiStackEquiv (fun _ : Fin 1 ↦ r * q + 1) ⟨0, x⟩ :=
    Fin.ext (by change x.1 = (@finSigmaFinEquiv 1 (fun _ ↦ r * q + 1) ⟨0, x⟩).1
                simp [finSigmaFinEquiv_apply])
  have hconj (α : K) (A₀ : Matrix (Fin (r * q + 1)) (Fin r) K)
      (B₀ : Matrix (Fin q) (Fin (r * q + 1)) K) (S : Matrix (Fin q) (Fin r) K) :
      Matrix.algEquivOfLinearEquiv e₀
        (Matrix.threeLayerMatrix r (∑ _ : Fin 1, (r * q + 1)) q α
          (multiStackFromRows (fun _ : Fin 1 ↦ A₀))
          (multiStackFromCols (fun _ : Fin 1 ↦ B₀)) S) =
        Matrix.threeLayerMatrix r (r * q + 1) q α A₀ B₀ S := by
    have happ (M : Matrix (Fin (r + (∑ _ : Fin 1, (r * q + 1)) + q))
        (Fin (r + (∑ _ : Fin 1, (r * q + 1)) + q)) K) (i j) :
        Matrix.algEquivOfLinearEquiv e₀ M i j =
          M ((threeLayerCongrMid (a := r) (c := q) σ).symm i)
            ((threeLayerCongrMid (a := r) (c := q) σ).symm j) := by
      have h := congrFun (Matrix.algEquivOfLinearEquiv_mulVec e₀ M
        (Pi.single ((threeLayerCongrMid (a := r) (c := q) σ).symm j) (1 : K))) i
      rw [show e₀ (Pi.single ((threeLayerCongrMid (a := r) (c := q) σ).symm j) (1 : K)) =
          Pi.single j 1 by
        ext x; simp [e₀, LinearEquiv.funCongrLeft, Pi.single_apply,
          (threeLayerCongrMid (a := r) (c := q) σ).symm.injective.eq_iff],
        Matrix.mulVec_single_one] at h
      simpa [e₀, LinearEquiv.funCongrLeft, Matrix.mulVec_single_one] using h
    apply Matrix.threeLayer_mat_ext <;> intro i j <;>
      simp [happ, congrMid_symm_in0, congrMid_symm_in1, congrMid_symm_in2, hσ]
  have hmap : (multiStackSubalgebra (fun _ : Fin 1 ↦ standardBrick K r q)).map
      (Matrix.algEquivOfLinearEquiv e₀).toAlgHom = standardBrick K r q := by
    apply le_antisymm
    · rintro _ ⟨M, hM, rfl⟩
      obtain ⟨α, A_blk, B_blk, S, hmem, rfl⟩ := mem_multiStackSubalgebra_iff.mp hM
      have hA : A_blk = fun _ ↦ A_blk 0 := funext fun i ↦ by rw [Fin.eq_zero i]
      have hB : B_blk = fun _ ↦ B_blk 0 := funext fun i ↦ by rw [Fin.eq_zero i]
      change Matrix.algEquivOfLinearEquiv e₀ _ ∈ standardBrick K r q; rw [hA, hB, hconj]
      obtain ⟨_, v, _, h0_eq⟩ := (mem_standardBrick_iff).mp (hmem 0)
      exact (mem_standardBrick_iff).mpr ⟨α, v, S, by
        rw [show A_blk 0 = ∑ k, v k • standardBrickA K r q k by
            simpa using congrArg Matrix.threeLayerBlock10 h0_eq,
          show B_blk 0 = ∑ k, v k • standardBrickB K r q k by
            simpa using congrArg Matrix.threeLayerBlock21 h0_eq]⟩
    · intro M hM; obtain ⟨α, v, S, rfl⟩ := (mem_standardBrick_iff).mp hM
      refine ⟨_, mem_multiStackSubalgebra_iff.mpr ⟨α, fun _ ↦ ∑ k, v k • standardBrickA K r q k,
        fun _ ↦ ∑ k, v k • standardBrickB K r q k, S,
        fun _ ↦ (mem_standardBrick_iff).mpr ⟨0, v, 0, rfl⟩, rfl⟩, hconj α _ _ S⟩
  let Φ := ((c1BasisEquiv K 1 q r).conjAlgEquiv K).trans LinearMap.toMatrixAlgEquiv'
  exact ⟨((((AlgEquiv.ofInjective (c1RepAlgHom K 1 q r) (c1RepAlgHom_injective hr)).trans
    (Φ.subalgebraMap (c1RepAlgHom K 1 q r).range)).trans
    (Subalgebra.equivOfEq _ _ (c1RepAlgHom_range_map_eq_multiStack K 1 q r))).trans
    ((Matrix.algEquivOfLinearEquiv e₀).subalgebraMap _)).trans (Subalgebra.equivOfEq _ _ hmap)⟩

/-- **Remark (`\label{rem:C1}`, `p = q = r = k` specialization).** Setting `p = q = r = k` with
`2 ≤ k` recovers Laffey's classical equality family of dimension `3 * k ^ 2 + 1`. -/
theorem c1_balanced_recovers_laffey (K : Type*) [Field K] {k : ℕ} (hk : 2 ≤ k) :
    Nonempty (C1Algebra K k k k ≃ₐ[K] standardBrickStack K k k k) ∧
      Module.finrank K (C1Algebra K k k k) = 3 * k ^ 2 + 1 := by
  let e := c1AlgEquivStandardBrickStack K (p := k) (q := k) (r := k) (by omega)
  exact ⟨⟨e⟩, e.toLinearEquiv.finrank_eq.trans (laffey_classical_family K hk).2.2.1⟩

end ConstructionC1

/-! ### 3. Minimal Equality Bricks and Arithmetic (`Stack_simplified.tex` Section 4.2) -/

section MinimalEqualityBricks

/-- **Definition (`\label{def:sharp-exact}`, sharp type).** $d = \lceil b(a+c)/(ac+1) \rceil$. -/
def IsSharpType (K : Type*) [Field K] (a b c d : ℕ) : Prop :=
  IsRealizableParamType K a b c d ∧ d = (b * (a + c) + a * c) / (a * c + 1)
theorem isSharpType_def (K : Type*) [Field K] (a b c d : ℕ) :
    IsSharpType K a b c d =
      (IsRealizableParamType K a b c d ∧ d = (b * (a + c) + a * c) / (a * c + 1)) := by rfl
@[simp, grind =] theorem isSharpType_iff (K : Type*) [Field K] (a b c d : ℕ) :
    IsSharpType K a b c d ↔
      IsRealizableParamType K a b c d ∧ d = (b * (a + c) + a * c) / (a * c + 1) := by rfl

/-- Rational-ceiling characterization of `IsSharpType`. -/
theorem isSharpType_ceil_iff (K : Type*) [Field K] (a b c d : ℕ) :
    IsSharpType K a b c d ↔
      IsRealizableParamType K a b c d ∧ d = Nat.ceil ((b * (a + c) : ℚ) / (a * c + 1)) := by
  have hceil : (b * (a + c) + a * c) / (a * c + 1) =
      Nat.ceil ((b * (a + c) : ℚ) / (a * c + 1)) := by
    have := Subalgebra.laffeyExpr_def a b c; have := Subalgebra.laffeyExpr_eq_ceil a b c; omega
  rw [isSharpType_iff, hceil]

theorem IsSharpType.laffeyExpr_eq {K : Type*} [Field K] {a b c d : ℕ}
    (h : IsSharpType K a b c d) : Subalgebra.laffeyExpr a b c = 1 + a * c + d := by
  rw [Subalgebra.laffeyExpr_def, ← ((isSharpType_iff K a b c d).mp h).2]

/-- **Definition (`\label{def:sharp-exact}`, exact equality type).** -/
def IsExactEqualityType (K : Type*) [Field K] (a b c d : ℕ) : Prop :=
  IsRealizableParamType K a b c d ∧ d * (a * c + 1) = b * (a + c)
theorem isExactEqualityType_def (K : Type*) [Field K] (a b c d : ℕ) :
    IsExactEqualityType K a b c d =
      (IsRealizableParamType K a b c d ∧ d * (a * c + 1) = b * (a + c)) := by rfl
@[simp, grind =] theorem isExactEqualityType_iff (K : Type*) [Field K] (a b c d : ℕ) :
    IsExactEqualityType K a b c d ↔
      IsRealizableParamType K a b c d ∧ d * (a * c + 1) = b * (a + c) := by rfl

/-- Every exact equality type is sharp. -/
theorem IsExactEqualityType.isSharpType {K : Type*} [Field K] {a b c d : ℕ}
    (h : IsExactEqualityType K a b c d) : IsSharpType K a b c d := by
  obtain ⟨hreal, heq⟩ := (isExactEqualityType_iff K a b c d).mp h
  refine (isSharpType_iff K a b c d).mpr ⟨hreal, ?_⟩
  rw [← heq, add_comm, Nat.add_mul_div_right _ _ (Nat.succ_pos _),
    Nat.div_eq_of_lt (Nat.lt_succ_self _), zero_add]

theorem IsExactEqualityType.stack {K : Type*} [Field K] {a b₁ b₂ c d₁ d₂ : ℕ}
    (h₁ : IsExactEqualityType K a b₁ c d₁) (h₂ : IsExactEqualityType K a b₂ c d₂) :
    IsExactEqualityType K a (b₁ + b₂) c (d₁ + d₂) := by
  obtain ⟨hr₁, he₁⟩ := (isExactEqualityType_iff K a b₁ c d₁).mp h₁
  obtain ⟨hr₂, he₂⟩ := (isExactEqualityType_iff K a b₂ c d₂).mp h₂
  exact (isExactEqualityType_iff K a (b₁ + b₂) c (d₁ + d₂)).mpr
    ⟨hr₁.stack hr₂, by rw [add_mul, add_mul, he₁, he₂]⟩

theorem IsExactEqualityType.pow_stack {K : Type*} [Field K] {a b c d q : ℕ} (hq : 1 ≤ q)
    (h : IsExactEqualityType K a b c d) : IsExactEqualityType K a (q * b) c (q * d) := by
  obtain ⟨hr, he⟩ := (isExactEqualityType_iff K a b c d).mp h
  exact (isExactEqualityType_iff K a (q * b) c (q * d)).mpr
    ⟨hr.pow_stack hq, by rw [mul_assoc, he, ← mul_assoc]⟩

theorem isExactEqualityType_standardBrick (K : Type*) [Field K] {a c : ℕ}
    (ha : 1 ≤ a) (hc : 1 ≤ c) : IsExactEqualityType K a (a * c + 1) c (a + c) :=
  (isExactEqualityType_iff _ _ _ _ _).mpr ⟨isRealizableParamType_standardBrick K ha hc,
    mul_comm _ _⟩

theorem isExactEqualityType_standardBrick_stack (K : Type*) [Field K] {a c q : ℕ}
    (ha : 1 ≤ a) (hc : 1 ≤ c) (hq : 1 ≤ q) :
    IsExactEqualityType K a (q * (a * c + 1)) c (q * (a + c)) :=
  (isExactEqualityType_standardBrick K ha hc).pow_stack hq

/-- **Equation.** $g_{a,c} = \gcd(ac + 1, a + c)$. -/
def minBrickGcd (a c : ℕ) : ℕ := Nat.gcd (a * c + 1) (a + c)
theorem minBrickGcd_def (a c : ℕ) : minBrickGcd a c = Nat.gcd (a * c + 1) (a + c) := by rfl
@[simp] theorem minBrickGcd_pos (a c : ℕ) : 0 < minBrickGcd a c :=
  Nat.gcd_pos_of_pos_left _ (Nat.succ_pos _)

/-- **Equation.** $b_0 = (ac + 1) / g_{a,c}$. -/
def minBrickB0 (a c : ℕ) : ℕ := (a * c + 1) / minBrickGcd a c
theorem minBrickB0_def (a c : ℕ) : minBrickB0 a c = (a * c + 1) / minBrickGcd a c := by rfl

/-- **Equation.** $d_0 = (a + c) / g_{a,c}$. -/
def minBrickD0 (a c : ℕ) : ℕ := (a + c) / minBrickGcd a c
theorem minBrickD0_def (a c : ℕ) : minBrickD0 a c = (a + c) / minBrickGcd a c := by rfl

@[simp] theorem minBrickGcd_mul_minBrickB0 (a c : ℕ) :
    minBrickGcd a c * minBrickB0 a c = a * c + 1 :=
  Nat.mul_div_cancel' (Nat.gcd_dvd_left (a * c + 1) (a + c))
@[simp] theorem minBrickGcd_mul_minBrickD0 (a c : ℕ) :
    minBrickGcd a c * minBrickD0 a c = a + c :=
  Nat.mul_div_cancel' (Nat.gcd_dvd_right (a * c + 1) (a + c))

theorem minBrickB0_coprime_minBrickD0 (a c : ℕ) :
    Nat.Coprime (minBrickB0 a c) (minBrickD0 a c) :=
  Nat.coprime_div_gcd_div_gcd (minBrickGcd_pos a c)

theorem minBrickD0_mul_eq (a c : ℕ) :
    minBrickD0 a c * (a * c + 1) = minBrickB0 a c * (a + c) := by
  apply Nat.eq_of_mul_eq_mul_left (minBrickGcd_pos a c)
  calc minBrickGcd a c * (minBrickD0 a c * (a * c + 1))
      = (minBrickGcd a c * minBrickD0 a c) * (a * c + 1) := by ring
    _ = (minBrickGcd a c * minBrickB0 a c) * (a + c) := by
        rw [minBrickGcd_mul_minBrickD0, minBrickGcd_mul_minBrickB0, mul_comm]
    _ = minBrickGcd a c * (minBrickB0 a c * (a + c)) := by ring

/-- Every integral solution `(b, d)` of `d * (a * c + 1) = b * (a + c)` is a scalar multiple
`q * (minBrickB0 a c, minBrickD0 a c)`. -/
theorem exact_equality_iff_exists_mul (a c b d : ℕ) :
    d * (a * c + 1) = b * (a + c) ↔ ∃ q : ℕ, b = q * minBrickB0 a c ∧ d = q * minBrickD0 a c := by
  constructor
  · intro h
    have hmul : d * minBrickB0 a c = b * minBrickD0 a c := by
      apply Nat.eq_of_mul_eq_mul_left (minBrickGcd_pos a c)
      calc minBrickGcd a c * (d * minBrickB0 a c)
          = d * (minBrickGcd a c * minBrickB0 a c) := by ring
        _ = b * (minBrickGcd a c * minBrickD0 a c) := by
            rw [minBrickGcd_mul_minBrickB0, minBrickGcd_mul_minBrickD0, h]
        _ = minBrickGcd a c * (b * minBrickD0 a c) := by ring
    obtain ⟨q, rfl⟩ := (minBrickB0_coprime_minBrickD0 a c).dvd_of_dvd_mul_right
      (⟨d, by linarith⟩ : minBrickB0 a c ∣ b * minBrickD0 a c)
    have hb0_pos : 0 < minBrickB0 a c := by
      have := minBrickGcd_mul_minBrickB0 a c
      by_contra h0; simp [Nat.le_zero.mp (not_lt.mp h0)] at this
    exact ⟨q, mul_comm _ _, Nat.eq_of_mul_eq_mul_right hb0_pos (by nlinarith)⟩
  · rintro ⟨q, rfl, rfl⟩; have := minBrickD0_mul_eq a c; nlinarith

/-- **Definition.** Realizability of `(a, b_0, c; d_0)`. -/
def IsMinimalEqualityBrick (K : Type*) [Field K] (a c : ℕ) : Prop :=
  IsRealizableParamType K a (minBrickB0 a c) c (minBrickD0 a c)
theorem isMinimalEqualityBrick_def (K : Type*) [Field K] (a c : ℕ) :
    IsMinimalEqualityBrick K a c =
      IsRealizableParamType K a (minBrickB0 a c) c (minBrickD0 a c) := by rfl
@[simp, grind =] theorem isMinimalEqualityBrick_iff (K : Type*) [Field K] (a c : ℕ) :
    IsMinimalEqualityBrick K a c ↔
      IsRealizableParamType K a (minBrickB0 a c) c (minBrickD0 a c) := by rfl

theorem isMinimalEqualityBrick_exact {K : Type*} [Field K] {a c : ℕ}
    (h : IsMinimalEqualityBrick K a c) :
    IsExactEqualityType K a (minBrickB0 a c) c (minBrickD0 a c) :=
  (isExactEqualityType_iff _ _ _ _ _).mpr ⟨(isMinimalEqualityBrick_iff _ _ _).mp h,
    minBrickD0_mul_eq a c⟩

/-- **Equation.** Stacking `minBrickGcd a c` copies of a
minimal equality brick recovers the standard brick parameter type `(a, a * c + 1, c; a + c)`. -/
theorem minimalBrick_stack_gcd_eq_standard_type {K : Type*} [Field K] {a c : ℕ}
    (h : IsMinimalEqualityBrick K a c) :
    IsRealizableParamType K a (minBrickGcd a c * minBrickB0 a c) c
        (minBrickGcd a c * minBrickD0 a c) ∧
      minBrickGcd a c * minBrickB0 a c = a * c + 1 ∧
      minBrickGcd a c * minBrickD0 a c = a + c ∧
      IsRealizableParamType K a (a * c + 1) c (a + c) := by
  have hst := ((isMinimalEqualityBrick_iff _ _ _).mp h).pow_stack (minBrickGcd_pos a c)
  have hb := minBrickGcd_mul_minBrickB0 a c; have hd := minBrickGcd_mul_minBrickD0 a c
  refine ⟨hst, hb, hd, ?_⟩; rwa [hb, hd] at hst

theorem isMinimalEqualityBrick_of_gcd_eq_one (K : Type*) [Field K] {a c : ℕ}
    (ha : 1 ≤ a) (hc : 1 ≤ c) (hg : minBrickGcd a c = 1) : IsMinimalEqualityBrick K a c := by
  rw [isMinimalEqualityBrick_iff, minBrickB0_def, minBrickD0_def, hg, Nat.div_one, Nat.div_one]
  exact isRealizableParamType_standardBrick K ha hc

/-- **Proposition (`\label{prop:balanced-nearly-balanced-arithmetic}`, balanced `g_{k,k}`).** -/
@[simp] theorem minBrickGcd_balanced (k : ℕ) : minBrickGcd k k = if Even k then 1 else 2 := by
  rw [minBrickGcd_def]
  have hdvd2 : Nat.gcd (k * k + 1) (k + k) ∣ 2 := by
    have h1 := Nat.gcd_dvd_left (k * k + 1) (k + k); have h2 :=
      Nat.gcd_dvd_right (k * k + 1) (k + k)
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_right h2 k)).mp
      ((by ring : 2 * (k * k + 1) = k * (k + k) + 2) ▸ dvd_mul_of_dvd_right h1 2)
  split_ifs with hev
  · obtain ⟨m, rfl⟩ := hev
    have hle := Nat.le_of_dvd (by decide) hdvd2
    have hpos : 0 < Nat.gcd ((m + m) * (m + m) + 1) (m + m + (m + m)) :=
      Nat.gcd_pos_of_pos_left _ (Nat.succ_pos _)
    have hne2 : Nat.gcd ((m + m) * (m + m) + 1) (m + m + (m + m)) ≠ 2 := fun h2 ↦ by
      obtain ⟨q, hq⟩ := h2 ▸ Nat.gcd_dvd_left ((m + m) * (m + m) + 1) (m + m + (m + m))
      have : (m + m) * (m + m) + 1 = 2 * (2 * m * m) + 1 := by ring
      omega
    omega
  · have hodd : k % 2 = 1 := by
      rcases Nat.even_or_odd k with h | ⟨m, rfl⟩ <;> [exact (hev h).elim; omega]
    obtain ⟨m, hm⟩ : ∃ m, k = 2 * m + 1 := ⟨k / 2, by omega⟩
    exact Nat.dvd_antisymm hdvd2 (Nat.dvd_gcd ⟨2 * m * m + 2 * m + 1, by subst hm; ring⟩
      ⟨k, by ring⟩)

@[simp] theorem minBrickB0_balanced (k : ℕ) :
    minBrickB0 k k = if Even k then k ^ 2 + 1 else (k ^ 2 + 1) / 2 := by
  rw [minBrickB0_def, minBrickGcd_balanced, sq]; split_ifs <;> simp

@[simp] theorem minBrickD0_balanced (k : ℕ) :
    minBrickD0 k k = if Even k then 2 * k else k := by
  rw [minBrickD0_def, minBrickGcd_balanced]; split_ifs <;> omega

/-- **Proposition (`\label{prop:balanced-nearly-balanced-arithmetic}`, nearly balanced
`g_{k,k+1}`).** -/
@[simp] theorem minBrickGcd_nearlyBalanced (k : ℕ) :
    minBrickGcd k (k + 1) = if k % 3 = 1 then 3 else 1 := by
  rw [minBrickGcd_def]
  have hdvd3 : Nat.gcd (k * (k + 1) + 1) (k + (k + 1)) ∣ 3 := by
    have h1 := Nat.gcd_dvd_left (k * (k + 1) + 1) (k + (k + 1))
    have h2 := Nat.gcd_dvd_right (k * (k + 1) + 1) (k + (k + 1))
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_right h2 _)).mp
      ((by ring : 4 * (k * (k + 1) + 1) = (k + (k + 1)) * (k + (k + 1)) + 3) ▸
        dvd_mul_of_dvd_right h1 4)
  split_ifs with hmod
  · obtain ⟨m, hm⟩ : ∃ m, k = 3 * m + 1 := ⟨k / 3, by omega⟩
    exact Nat.dvd_antisymm hdvd3 (Nat.dvd_gcd ⟨3 * m * m + 3 * m + 1, by subst hm; ring⟩
      ⟨2 * m + 1, by subst hm; ring⟩)
  · have hle := Nat.le_of_dvd (by decide) hdvd3
    have hpos : 0 < Nat.gcd (k * (k + 1) + 1) (k + (k + 1)) :=
      Nat.gcd_pos_of_pos_left _ (Nat.succ_pos _)
    have hne2 : Nat.gcd (k * (k + 1) + 1) (k + (k + 1)) ≠ 2 := fun h2 ↦ by
      rw [h2] at hdvd3; exact absurd hdvd3 (by decide)
    have hne3 : Nat.gcd (k * (k + 1) + 1) (k + (k + 1)) ≠ 3 := fun h3 ↦ by
      have := h3 ▸ Nat.gcd_dvd_right (k * (k + 1) + 1) (k + (k + 1)); omega
    omega

@[simp] theorem minBrickB0_nearlyBalanced (k : ℕ) :
    minBrickB0 k (k + 1) = if k % 3 = 1 then (k ^ 2 + k + 1) / 3 else k ^ 2 + k + 1 := by
  rw [minBrickB0_def, minBrickGcd_nearlyBalanced, show k * (k + 1) + 1 = k ^ 2 + k + 1 by ring]
  split_ifs <;> simp

@[simp] theorem minBrickD0_nearlyBalanced (k : ℕ) :
    minBrickD0 k (k + 1) = if k % 3 = 1 then (2 * k + 1) / 3 else 2 * k + 1 := by
  rw [minBrickD0_def, minBrickGcd_nearlyBalanced, show k + (k + 1) = 2 * k + 1 by ring]
  split_ifs <;> simp

/-- **Non-vacuity witness** for `IsMinimalEqualityBrick`, `IsExactEqualityType`, and `IsSharpType`:
over every field `K`, `standardBrick K 2 2` realizes `(2, 5, 2; 4)`. -/
theorem isMinimalEqualityBrick_two_two_witness (K : Type*) [Field K] :
    IsMinimalEqualityBrick K 2 2 ∧ IsExactEqualityType K 2 5 2 4 ∧ IsSharpType K 2 5 2 4 := by
  have hmin : IsMinimalEqualityBrick K 2 2 :=
    isMinimalEqualityBrick_of_gcd_eq_one K (by decide) (by decide) (by simp)
  have hex : IsExactEqualityType K 2 5 2 4 := by simpa using isMinimalEqualityBrick_exact hmin
  exact ⟨hmin, hex, hex.isSharpType⟩

end MinimalEqualityBricks

end Papers.arxiv_2605_01387

end

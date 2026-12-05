module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masahito Hayashi, Ayanava Dasgupta, Naqueeb
   Ahmad Warsi, "Haar-Bayesian Pure-State Prediction under Relative-Entropy Loss:
   Arbitrary-Effect Reduction and Global Optimality", arXiv:2609.10072 (v1),
   https://arxiv.org/abs/2609.10072v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_10072.SymmetricPower

/-!
# Symmetric-Subspace Support, Coset Decomposition, and Partial-Trace Reduction

Formalizes operators supported on the symmetric subspace `Sym^n(ℋ)`, the `(n + 1)`-st particle
extension `extendLast E = E ⊗ I`, the one-particle marginal `oneParticleMarginal`, the coset
decomposition `symProjector_succ_eq`, and the partial-trace reduction lemma
`lem_global_symmetric_projector_partial_trace` for `arXiv:2609.10072v1` (Subsection 4.2), under
standard Lean axioms.

## Main declarations

- `IsSupportedOnSym`: predicate `Π_sym^{(n)} E = E ∧ E Π_sym^{(n)} = E`.
- `appendLastEquiv`, `extendLast`, `oneParticleMarginal`: `(n + 1)`-st particle coordinate
  equivalence, extension `E ⊗ I`, and one-particle marginal `Tr_{2,...,n}(E)`.
- `symProjector_succ_eq`: coset decomposition `eq:global_symmetric_projector_coset_decomposition`.
- `lem_global_symmetric_projector_partial_trace`: exact partial trace
  `Tr_{1,...,n}[(E ⊗ I) Π_sym^{(n+1)}] = ((Tr E) I + n Tr_{2,...,n}(E)) / (n + 1)`
  (`lem:global_symmetric_projector_partial_trace`).

## Source correspondence

- `main.tex`: Lemma `lem:global_symmetric_projector_partial_trace`
  (L1305-1366).

## Formalization Notes

None.
-/

public section

noncomputable section

open Function Matrix MeasureTheory ProbabilityTheory Topology Filter
open scoped ENNReal Kronecker ComplexOrder InnerProductSpace LinearAlgebra.Projectivization

namespace Papers.arxiv_2609_10072

section PartialTraceReduction

private lemma hermitian_trace_re_eq {m : Type*} [Fintype m] {A : Matrix m m ℂ}
    (hA : A.IsHermitian) : (RCLike.re A.trace : ℂ) = A.trace :=
  Complex.conj_eq_iff_re.mp (by
    simpa [RCLike.star_def, Matrix.trace_conjTranspose] using congrArg Matrix.trace hA.eq)

private lemma real_smul_matrix {m : Type*} (r : ℝ) (A : Matrix m m ℂ) : (r : ℂ) • A = r • A := by
  ext i j; simp [Complex.real_smul]

/-- Predicate `Π_sym^{(n)} E = E ∧ E Π_sym^{(n)} = E` for operators supported on `Sym^n(ℋ)`. -/
def IsSupportedOnSym {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : Matrix (Fin n → ι) (Fin n → ι) ℂ) : Prop :=
  symProjector n ι * E = E ∧ E * symProjector n ι = E

theorem isSupportedOnSym_def {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : Matrix (Fin n → ι) (Fin n → ι) ℂ) :
    IsSupportedOnSym E = (symProjector n ι * E = E ∧ E * symProjector n ι = E) := by rfl

@[simp]
theorem isSupportedOnSym_iff {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : Matrix (Fin n → ι) (Fin n → ι) ℂ} :
    IsSupportedOnSym E ↔ symProjector n ι * E = E ∧ E * symProjector n ι = E := Iff.rfl

theorem IsSupportedOnSym.permTensorMatrix_mul {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : Matrix (Fin n → ι) (Fin n → ι) ℂ} (hE : IsSupportedOnSym E) (π : Equiv.Perm (Fin n)) :
    permTensorMatrix π * E = E := by
  rw [← hE.1, ← Matrix.mul_assoc, permTensorMatrix_mul_symProjector]

theorem IsSupportedOnSym.mul_permTensorMatrix {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : Matrix (Fin n → ι) (Fin n → ι) ℂ} (hE : IsSupportedOnSym E) (π : Equiv.Perm (Fin n)) :
    E * permTensorMatrix π = E := by
  rw [← hE.2, Matrix.mul_assoc, symProjector_mul_permTensorMatrix]

theorem isSupportedOnSym_compress {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix (Fin n → ι) (Fin n → ι) ℂ) :
    IsSupportedOnSym (symProjector n ι * A * symProjector n ι) :=
  ⟨by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, symProjector_mul_self],
    by rw [Matrix.mul_assoc, symProjector_mul_self]⟩

/-- Equivalence `(Fin (n + 1) → ι) ≃ (Fin n → ι) × ι` isolating the `(n + 1)`-st particle index. -/
def appendLastEquiv (n : ℕ) (ι : Type*) : (Fin (n + 1) → ι) ≃ (Fin n → ι) × ι where
  toFun x := (fun i ↦ x i.castSucc, x (Fin.last n))
  invFun p := Fin.snoc p.1 p.2
  left_inv x := by ext i; induction i using Fin.lastCases <;> simp
  right_inv p := by ext <;> simp

@[simp]
theorem appendLastEquiv_apply (n : ℕ) (ι : Type*) (x : Fin (n + 1) → ι) :
    appendLastEquiv n ι x = (fun i ↦ x i.castSucc, x (Fin.last n)) := by rfl

@[simp]
theorem appendLastEquiv_symm_apply (n : ℕ) (ι : Type*) (p : (Fin n → ι) × ι) :
    (appendLastEquiv n ι).symm p = Fin.snoc p.1 p.2 := by rfl

/-- Extension `E ⊗ I` of an `n`-copy operator `E` to `n + 1` copies. -/
def extendLast {n : ℕ} {ι : Type*} [DecidableEq ι] (E : Matrix (Fin n → ι) (Fin n → ι) ℂ) :
    Matrix (Fin (n + 1) → ι) (Fin (n + 1) → ι) ℂ :=
  (E ⊗ₖ (1 : Matrix ι ι ℂ)).submatrix (appendLastEquiv n ι) (appendLastEquiv n ι)

theorem extendLast_def {n : ℕ} {ι : Type*} [DecidableEq ι]
    (E : Matrix (Fin n → ι) (Fin n → ι) ℂ) :
    extendLast E =
      (E ⊗ₖ (1 : Matrix ι ι ℂ)).submatrix (appendLastEquiv n ι) (appendLastEquiv n ι) := by rfl

@[simp]
theorem extendLast_apply {n : ℕ} {ι : Type*} [DecidableEq ι]
    (E : Matrix (Fin n → ι) (Fin n → ι) ℂ) (a b : Fin (n + 1) → ι) :
    extendLast E a b = if a (Fin.last n) = b (Fin.last n) then
      E (fun i ↦ a i.castSucc) (fun i ↦ b i.castSucc) else 0 := by
  simp [extendLast_def, Matrix.one_apply]

theorem extendLast_add {n : ℕ} {ι : Type*} [DecidableEq ι]
    (A B : Matrix (Fin n → ι) (Fin n → ι) ℂ) :
    extendLast (A + B) = extendLast A + extendLast B := by
  ext a b; by_cases h : a (Fin.last n) = b (Fin.last n) <;> simp [h]

theorem extendLast_smul {n : ℕ} {ι : Type*} [DecidableEq ι] (c : ℂ)
    (E : Matrix (Fin n → ι) (Fin n → ι) ℂ) : extendLast (c • E) = c • extendLast E := by
  ext a b; by_cases h : a (Fin.last n) = b (Fin.last n) <;> simp [h]

theorem extendLast_mul {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix (Fin n → ι) (Fin n → ι) ℂ) :
    extendLast (A * B) = extendLast A * extendLast B := by
  rw [extendLast_def, extendLast_def, extendLast_def, Matrix.submatrix_mul_equiv (A ⊗ₖ 1)
    (B ⊗ₖ 1) (appendLastEquiv n ι) (appendLastEquiv n ι) (appendLastEquiv n ι),
    ← Matrix.mul_kronecker_mul, Matrix.mul_one]

theorem extendLast_conjTranspose {n : ℕ} {ι : Type*} [DecidableEq ι]
    (E : Matrix (Fin n → ι) (Fin n → ι) ℂ) : (extendLast E)ᴴ = extendLast Eᴴ := by
  ext a b; simp only [conjTranspose_apply, extendLast_apply, apply_ite star, star_zero]
  split_ifs with h1 h2 <;> simp_all

/-- One-particle marginal `Tr_{2,...,n}(E)` at site `0` (`0` when `n = 0`). -/
def oneParticleMarginal {n : ℕ} {ι : Type*} [Fintype ι]
    (E : Matrix (Fin n → ι) (Fin n → ι) ℂ) : Matrix ι ι ℂ :=
  match n with | 0 => 0 | _ + 1 => Matrix.marginal (0 : Fin (_ + 1)) E

theorem oneParticleMarginal_def {n : ℕ} {ι : Type*} [Fintype ι]
    (E : Matrix (Fin n → ι) (Fin n → ι) ℂ) :
    oneParticleMarginal E = match n with | 0 => 0 | _ + 1 => Matrix.marginal 0 E := by rfl

@[simp]
theorem oneParticleMarginal_zero {ι : Type*} [Fintype ι]
    (E : Matrix (Fin 0 → ι) (Fin 0 → ι) ℂ) : oneParticleMarginal E = 0 := by rfl

@[simp]
theorem oneParticleMarginal_succ {m : ℕ} {ι : Type*} [Fintype ι]
    (E : Matrix (Fin (m + 1) → ι) (Fin (m + 1) → ι) ℂ) :
    oneParticleMarginal E = Matrix.marginal (0 : Fin (m + 1)) E := by rfl

theorem oneParticleMarginal_posSemidef {n : ℕ} {ι : Type*} [Fintype ι]
    {E : Matrix (Fin n → ι) (Fin n → ι) ℂ} (hE : E.PosSemidef) :
    (oneParticleMarginal E).PosSemidef := by
  classical
  cases n with | zero => exact Matrix.PosSemidef.zero | succ _ => exact hE.marginal

theorem marginal_eq_oneParticleMarginal_of_permInvariant {m : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] {E : Matrix (Fin (m + 1) → ι) (Fin (m + 1) → ι) ℂ}
    (hperm : ∀ π : Equiv.Perm (Fin (m + 1)),
      permTensorMatrix π * E = E ∧ E * permTensorMatrix π = E) (j : Fin (m + 1)) :
    Matrix.marginal j E = oneParticleMarginal E := by
  rw [oneParticleMarginal_succ]; let π := Equiv.swap (0 : Fin (m + 1)) j
  have hE_conj : permTensorMatrix (ι := ι) π * E * permTensorMatrix π⁻¹ = E := by
    rw [(hperm π).1, (hperm π⁻¹).2]
  let e : {k : Fin (m + 1) // k ≠ j} ≃ {k : Fin (m + 1) // k ≠ 0} :=
    { toFun := fun k ↦ ⟨π k.1, fun h0 ↦ k.2 (by simpa [π] using congrArg π h0)⟩
      invFun := fun k ↦ ⟨π k.1, fun hj ↦ k.2 (by simpa [π] using congrArg π hj)⟩
      left_inv := fun k ↦ by ext1; simp [π]
      right_inv := fun k ↦ by ext1; simp [π] }
  let eDom : (∀ _ : {k : Fin (m + 1) // k ≠ j}, ι) ≃ (∀ _ : {k : Fin (m + 1) // k ≠ 0}, ι) :=
    Equiv.piCongrLeft' (fun _ ↦ ι) e
  ext a b; rw [Matrix.marginal_apply, Matrix.marginal_apply]
  refine Finset.sum_equiv eDom (by simp) fun τ _ ↦ ?_
  have hswap (x : ι) : ((Matrix.piSplitRight j (fun _ ↦ ι)).symm (τ, x)) ∘ ⇑π =
      (Matrix.piSplitRight (0 : Fin (m + 1)) (fun _ ↦ ι)).symm (eDom τ, x) := by
    ext k; by_cases hk : k = 0
    · subst hk; simp [π]
    · simp only [Function.comp_apply, Matrix.piSplitRight_symm_apply_ne hk, eDom,
        Equiv.piCongrLeft'_apply]
      rw [Matrix.piSplitRight_symm_apply_ne (fun h ↦ hk (by simpa [π] using congrArg π h))]; rfl
  have h1 := congr_fun₂ hE_conj ((Matrix.piSplitRight j (fun _ ↦ ι)).symm (τ, a))
    ((Matrix.piSplitRight j (fun _ ↦ ι)).symm (τ, b))
  rw [permTensorMatrix_conj_apply, hswap a, hswap b] at h1; exact h1.symm

theorem IsSupportedOnSym.marginal_eq_oneParticleMarginal {n : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] {E : Matrix (Fin n → ι) (Fin n → ι) ℂ} (hE : IsSupportedOnSym E)
    (j : Fin n) : Matrix.marginal j E = oneParticleMarginal E := by
  cases n with
  | zero => exact j.elim0
  | succ _ =>
    exact marginal_eq_oneParticleMarginal_of_permInvariant
      (fun π ↦ ⟨hE.permTensorMatrix_mul π, hE.mul_permTensorMatrix π⟩) j

private def embedPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun i := Fin.lastCases (Fin.last n) (fun j ↦ (σ j).castSucc) i
  invFun i := Fin.lastCases (Fin.last n) (fun j ↦ (σ⁻¹ j).castSucc) i
  left_inv i := by induction i using Fin.lastCases <;> simp
  right_inv i := by induction i using Fin.lastCases <;> simp

private lemma permTensorMatrix_embedPerm {n : ℕ} {ι : Type*} [DecidableEq ι]
    (σ : Equiv.Perm (Fin n)) :
    permTensorMatrix (ι := ι) (embedPerm σ) = extendLast (permTensorMatrix σ) := by
  ext a b; simp only [permTensorMatrix_apply, extendLast_apply]
  by_cases hlast : a (Fin.last n) = b (Fin.last n)
  · simp only [hlast, ↓reduceIte]
    have hiff : a ∘ ⇑(embedPerm σ) = b ↔ (fun i ↦ a i.castSucc) ∘ ⇑σ = fun i ↦ b i.castSucc :=
      ⟨fun h ↦ by ext i; simpa [embedPerm] using congrFun h i.castSucc,
       fun h ↦ by ext i; induction i using Fin.lastCases with
         | last => simpa [embedPerm] using hlast
         | cast j => simpa [embedPerm] using congrFun h j⟩
    simp [hiff]
  · simp [hlast, show a ∘ ⇑(embedPerm σ) ≠ b from fun h ↦
      hlast (by simpa [embedPerm] using congrFun h (Fin.last n))]

/-- **Symmetric-projector coset decomposition** (`main.tex` eq.
`eq:global_symmetric_projector_coset_decomposition`, L1330-1335). -/
theorem symProjector_succ_eq (n : ℕ) (ι : Type*) [Fintype ι] [DecidableEq ι] :
    symProjector (n + 1) ι = ((n + 1 : ℂ)⁻¹) •
      ((1 + ∑ j : Fin n, permTensorMatrix (Equiv.swap j.castSucc (Fin.last n))) *
        extendLast (symProjector n ι)) := by
  let τ : Fin (n + 1) → Equiv.Perm (Fin (n + 1)) :=
    Fin.lastCases 1 fun j ↦ Equiv.swap j.castSucc (Fin.last n)
  have hτ_last (k : Fin (n + 1)) : τ k (Fin.last n) = k := by
    induction k using Fin.lastCases <;> simp [τ]
  let f (p : Fin (n + 1) × Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) :=
    τ p.1 * embedPerm p.2
  have hf_inj : Function.Injective f := fun ⟨k₁, σ₁⟩ ⟨k₂, σ₂⟩ h ↦ by
    have hk : k₁ = k₂ := by
      have hlast := congrArg (fun π : Equiv.Perm (Fin (n + 1)) ↦ π (Fin.last n)) h
      simpa [f, Equiv.Perm.mul_apply, embedPerm, hτ_last] using hlast
    subst hk
    have hσ : embedPerm σ₁ = embedPerm σ₂ := mul_left_cancel h
    refine Prod.ext rfl (Equiv.ext fun j ↦ Fin.ext ?_)
    have hj := congrArg (fun π : Equiv.Perm (Fin (n + 1)) ↦ (π j.castSucc).val) hσ
    simpa [embedPerm] using hj
  let cosetEquiv := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hf_inj, by simp [Fintype.card_perm, Nat.factorial_succ]⟩)
  have hsum : ∑ π : Equiv.Perm (Fin (n + 1)), permTensorMatrix (ι := ι) π =
      (1 + ∑ j : Fin n, permTensorMatrix (Equiv.swap j.castSucc (Fin.last n))) *
        extendLast (∑ σ : Equiv.Perm (Fin n), permTensorMatrix σ) := by
    rw [← Equiv.sum_comp cosetEquiv, Fintype.sum_prod_type]
    have hsplit (k : Fin (n + 1)) :
        (∑ σ : Equiv.Perm (Fin n), permTensorMatrix (ι := ι) (cosetEquiv (k, σ))) =
          permTensorMatrix (τ k) * extendLast (∑ σ : Equiv.Perm (Fin n), permTensorMatrix σ) := by
      simp_rw [cosetEquiv, Equiv.ofBijective_apply, f, ← permTensorMatrix_mul,
        permTensorMatrix_embedPerm, ← Finset.mul_sum]; congr 1
      induction (Finset.univ : Finset (Equiv.Perm (Fin n))) using Finset.induction_on with
      | empty => simp [extendLast]
      | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, extendLast_add, ih]
    simp_rw [hsplit, ← Finset.sum_mul, Fin.sum_univ_castSucc]; simp [τ, add_comm]
  rw [symProjector_def, hsum, symProjector_def, extendLast_smul, Matrix.mul_smul, smul_smul,
    show ((Nat.factorial (n + 1) : ℂ)⁻¹) = ((n + 1 : ℂ)⁻¹) * ((Nat.factorial n : ℂ)⁻¹) by
      rw [Nat.factorial_succ, Nat.cast_mul, mul_inv]; push_cast; rfl]

/-- **One-particle reduction of the extended symmetric projector**
(`lem:global_symmetric_projector_partial_trace`, `main.tex` L1305-1366). -/
theorem lem_global_symmetric_projector_partial_trace {n : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] {E : Matrix (Fin n → ι) (Fin n → ι) ℂ} (hE : IsSupportedOnSym E) :
    Matrix.marginal (Fin.last n) (extendLast E * symProjector (n + 1) ι) =
      ((n + 1 : ℂ)⁻¹) • (E.trace • (1 : Matrix ι ι ℂ) + (n : ℂ) • oneParticleMarginal E) := by
  have hsym_herm : symProjector (n + 1) ι = ((n + 1 : ℂ)⁻¹) • (extendLast (symProjector n ι) *
      (1 + ∑ j : Fin n, permTensorMatrix (Equiv.swap j.castSucc (Fin.last n)))) := by
    have h := congrArg conjTranspose (symProjector_succ_eq n ι)
    rw [(symProjector_isHermitian (n + 1) ι).eq, conjTranspose_smul, conjTranspose_mul,
      extendLast_conjTranspose, (symProjector_isHermitian n ι).eq, conjTranspose_add,
      conjTranspose_one, conjTranspose_sum] at h
    have hswap (j : Fin n) : (permTensorMatrix (ι := ι) (Equiv.swap j.castSucc (Fin.last n)))ᴴ =
        permTensorMatrix (Equiv.swap j.castSucc (Fin.last n)) := by
      rw [permTensorMatrix_conjTranspose, Equiv.swap_inv]
    simpa [hswap] using h
  have hprod : extendLast E * symProjector (n + 1) ι = ((n + 1 : ℂ)⁻¹) • (extendLast E +
      ∑ j : Fin n, extendLast E * permTensorMatrix (Equiv.swap j.castSucc (Fin.last n))) := by
    rw [hsym_herm, Matrix.mul_smul, ← Matrix.mul_assoc, ← extendLast_mul, hE.2, Matrix.mul_add,
      Matrix.mul_one, Finset.mul_sum]
  let eRem : {k : Fin (n + 1) // k ≠ Fin.last n} ≃ Fin n :=
    { toFun := fun k ↦ ⟨k.1.val, Fin.val_lt_last k.2⟩
      invFun := fun i ↦ ⟨i.castSucc, Fin.castSucc_ne_last i⟩
      left_inv := fun _ ↦ by ext1; simp, right_inv := fun _ ↦ by ext1; simp }
  let eDom : (∀ _ : {k : Fin (n + 1) // k ≠ Fin.last n}, ι) ≃ (Fin n → ι) :=
    Equiv.piCongrLeft' (fun _ ↦ ι) eRem
  have hsnoc (τ : ∀ _ : {k : Fin (n + 1) // k ≠ Fin.last n}, ι) (x : ι) :
      (Matrix.piSplitRight (Fin.last n) (fun _ ↦ ι)).symm (τ, x) = Fin.snoc (eDom τ) x := by
    ext k; induction k using Fin.lastCases with
    | last => simp
    | cast i => rw [Matrix.piSplitRight_symm_apply_ne (Fin.castSucc_ne_last i)]; simp [eDom, eRem]
  have hid : Matrix.marginal (Fin.last n) (extendLast E) = E.trace • (1 : Matrix ι ι ℂ) := by
    ext a b; rw [Matrix.marginal_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    simp_rw [hsnoc, extendLast_apply, Fin.snoc_last]
    by_cases hab : a = b
    · subst hab; simp only [↓reduceIte, mul_one, Matrix.trace, Matrix.diag_apply]
      exact Finset.sum_equiv eDom (by simp) fun τ _ ↦ by simp [Fin.snoc_castSucc]
    · simp [hab]
  have hswap_term (j : Fin n) : Matrix.marginal (Fin.last n)
      (extendLast E * permTensorMatrix (Equiv.swap j.castSucc (Fin.last n))) =
      oneParticleMarginal E := by
    cases n with
    | zero => exact j.elim0
    | succ m =>
      rw [← marginal_eq_oneParticleMarginal_of_permInvariant
        (fun π ↦ ⟨hE.permTensorMatrix_mul π, hE.mul_permTensorMatrix π⟩) j]
      let s := Equiv.swap j.castSucc (Fin.last (m + 1))
      ext a b; rw [Matrix.marginal_apply, Matrix.marginal_apply]; simp_rw [hsnoc]
      have hterm (τ : Fin (m + 1) → ι) :
          (extendLast E * permTensorMatrix (ι := ι) s) (Fin.snoc τ a) (Fin.snoc τ b) =
            if τ j = a then E (Function.update τ j a) (Function.update τ j b) else 0 := by
        rw [mul_permTensorMatrix_apply, show s⁻¹ = s from Equiv.swap_inv _ _, extendLast_apply,
          Function.comp_apply, Equiv.swap_apply_right, Fin.snoc_castSucc, Fin.snoc_last]
        by_cases hja : τ j = a
        · simp only [hja, ↓reduceIte]; congr 1
          · ext i; by_cases hij : i = j <;> simp [hij, hja]
          · ext i; by_cases hij : i = j
            · subst hij; simp [s]
            · simp [s, hij, Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_inj.ne.mpr hij)
                (Fin.castSucc_ne_last i)]
        · simp [hja, Ne.symm hja]
      have hsum_dom :
          (∑ τ : ∀ _ : {k : Fin (m + 1 + 1) // k ≠ Fin.last (m + 1)}, ι,
            (extendLast E * permTensorMatrix (ι := ι) s) (Fin.snoc (eDom τ) a)
              (Fin.snoc (eDom τ) b)) =
          ∑ τ : Fin (m + 1) → ι,
            if τ j = a then E (Function.update τ j a) (Function.update τ j b) else 0 :=
        Finset.sum_equiv eDom (by simp) fun τ _ ↦ hterm (eDom τ)
      rw [show Equiv.swap j.castSucc (Fin.last (m + 1)) = s from rfl, hsum_dom]
      let splitJ := Matrix.piSplitRight j (fun _ : Fin (m + 1) ↦ ι)
      rw [← Equiv.sum_comp splitJ.symm, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      have hite (x : ι) : (if splitJ.symm (σ, x) j = a then
          E (Function.update (splitJ.symm (σ, x)) j a)
            (Function.update (splitJ.symm (σ, x)) j b) else 0) =
          if x = a then E (splitJ.symm (σ, a)) (splitJ.symm (σ, b)) else 0 := by
        simp only [splitJ, Matrix.piSplitRight_symm_apply_self]
        split_ifs with hx
        · subst hx; congr 1 <;> ext k <;> by_cases hkj : k = j <;> simp [hkj]
        · rfl
      simp_rw [hite, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]; dsimp only [splitJ]
  rw [hprod, Matrix.marginal_smul, Matrix.marginal_add]
  have hmarg_sum : Matrix.marginal (Fin.last n)
      (∑ j : Fin n, extendLast E * permTensorMatrix (Equiv.swap j.castSucc (Fin.last n))) =
      ∑ j : Fin n, Matrix.marginal (Fin.last n)
        (extendLast E * permTensorMatrix (Equiv.swap j.castSucc (Fin.last n))) := by
    ext a b; simp only [Matrix.marginal_apply, Matrix.sum_apply]; exact Finset.sum_comm
  rw [hmarg_sum]; simp_rw [hid, hswap_term, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ]

theorem IsSupportedOnSym.isHermitian_marginal_extendLast_mul_symProjector {n : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι] {E : Matrix (Fin n → ι) (Fin n → ι) ℂ}
    (hE : IsSupportedOnSym E) (hEp : E.PosSemidef) :
    (Matrix.marginal (Fin.last n) (extendLast E * symProjector (n + 1) ι)).IsHermitian := by
  rw [lem_global_symmetric_projector_partial_trace hE, ← hermitian_trace_re_eq hEp.isHermitian,
    Matrix.IsHermitian, conjTranspose_smul, conjTranspose_add, conjTranspose_smul,
    conjTranspose_smul, conjTranspose_one, (oneParticleMarginal_posSemidef hEp).isHermitian.eq]
  simp

theorem IsSupportedOnSym.posSemidef_marginal_extendLast_mul_symProjector {n : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι] {E : Matrix (Fin n → ι) (Fin n → ι) ℂ}
    (hE : IsSupportedOnSym E) (hEp : E.PosSemidef) :
    (Matrix.marginal (Fin.last n) (extendLast E * symProjector (n + 1) ι)).PosSemidef := by
  rw [lem_global_symmetric_projector_partial_trace hE, ← hermitian_trace_re_eq hEp.isHermitian,
    show ((n + 1 : ℂ)⁻¹) = ((((n + 1 : ℝ)⁻¹ : ℝ)) : ℂ) by push_cast; rfl, real_smul_matrix,
    real_smul_matrix, show (n : ℂ) • oneParticleMarginal E = (n : ℝ) • oneParticleMarginal E by
      ext i j; simp [Complex.real_smul]]
  exact ((Matrix.PosSemidef.one.smul (RCLike.nonneg_iff.mp hEp.trace_nonneg).1).add
    ((oneParticleMarginal_posSemidef hEp).smul (Nat.cast_nonneg n))).smul
    (by positivity : (0 : ℝ) ≤ (n + 1 : ℝ)⁻¹)

end PartialTraceReduction

end Papers.arxiv_2609_10072

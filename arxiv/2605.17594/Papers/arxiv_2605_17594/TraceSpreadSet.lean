module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William M. Kantor, "MUBs from bent
   functions", arXiv:2605.17594, https://arxiv.org/abs/2605.17594. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Finite.Trace
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Papers.arxiv_2605_17594.QuadraticSpreadSet

import PaperLib.LinearAlgebra.Projectivization.PolarSpace
import Mathlib.Algebra.CharP.Reduced
import TauCeti.LinearAlgebra.BilinearForm.Diagonalization

/-!
# Trace-Orthonormal Bases and Finite-Field Spread Sets in Characteristic Two

Formalization of the Section 3 Example (*Characteristic $2$*) of William M. Kantor's
preprint *"MUBs from bent functions"* (`arXiv:2605.17594v1`), together with concrete non-vacuity
witnesses in dimension $n = 2$, proved under standard Lean axioms.

Viewing $V = \mathbb{Z}_2^n$ as a finite field $F = \mathbb{F}_{2^n}$ equipped with the
nondegenerate symmetric bilinear form $(x, y) \mapsto \mathrm{Tr}_{F/\mathbb{Z}_2}(x y)$, $F$
admits a trace-orthonormal $\mathbb{Z}_2$-basis $b$ so that
$\mathrm{Tr}_{F/\mathbb{Z}_2}(x y) = b(x) \cdot b(y)$. In this basis, a $\mathbb{Z}_2$-linear
transformation on $F$ has a symmetric matrix if and only if it is self-adjoint with respect to the
trace form, and the scalar multiplication family $\{c I \mid c \in F\}$ forms a normalized
symmetric spread set over $\mathbb{Z}_2$, producing the quadratic mubent set
$\beth = \{B_{\widehat{cI}}, 0 \mid c \in F \setminus \{0\}\}$ and a complete set of MUBs in
$\mathbb{C}^{2^n}$.

## Main declarations

- `Papers.arxiv_2605_17594.exists_traceOrthonormalBasis_charTwo`,
  `Papers.arxiv_2605_17594.trace_mul_eq_dotProduct_of_toMatrix_eq_one`: existence of a
  trace-orthonormal $\mathbb{Z}_2$-basis of any finite field $F / \mathbb{Z}_2$ and coordinate
  dot-product representation of the trace pairing.
- `Papers.arxiv_2605_17594.toMatrix_isSymm_iff_isSelfAdjoint_traceForm`,
  `Papers.arxiv_2605_17594.isSelfAdjoint_traceForm_lmul`: equivalence between matrix symmetry in
  a trace-orthonormal basis and trace-form self-adjointness, instantiated on field multiplication
  operators $x \mapsto c x$.
- `Papers.arxiv_2605_17594.traceMulMatrix`,
  `Papers.arxiv_2605_17594.isSymmSpreadSetZMod2_range_traceMulMatrix`,
  `Papers.arxiv_2605_17594.even_trace_example`,
  `Papers.arxiv_2605_17594.exists_even_trace_mubent_and_completeMUBSet`: symmetric spread set of
  field multiplication matrices, resulting mubent set, and complete MUB sets on both
  `EuclideanSpace ℂ (Fin n → ZMod 2)` and `EuclideanSpace ℂ F`.
- `Papers.arxiv_2605_17594.exists_charTwoMubent_galoisField_two_two`,
  `Papers.arxiv_2605_17594.exists_charTwoMubent_symplectic_semifield_two`: concrete $n = 2$
  non-vacuity witnesses in $\mathbb{C}^4$ from $\mathbb{F}_4$ and from symplectic semifield spread
  sets.

## Source correspondence

- `MUBs_from_bent_functions,.tex`, Section 3 (`Characteristic 2`),
  Example (lines 726–737): `exists_traceOrthonormalBasis_charTwo`,
  `trace_mul_eq_dotProduct_of_toMatrix_eq_one`, `toMatrix_isSymm_iff_isSelfAdjoint_traceForm`,
  `isSelfAdjoint_traceForm_lmul`, `traceMulMatrix`,
  `isSymmSpreadSetZMod2_range_traceMulMatrix`, `even_trace_example`,
  `exists_even_trace_mubent_and_completeMUBSet`.

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2605_17594

section TraceExample

/-- Every finite field $F$ extending $\mathbb{Z}_2$ has positive $\mathbb{Z}_2$-dimension. -/
lemma one_le_finrank_zmod2 (F : Type*) [Field F] [Finite F] [Algebra (ZMod 2) F] :
    1 ≤ Module.finrank (ZMod 2) F :=
  Module.finrank_pos

/-- Any finite field $F$ extending $\mathbb{Z}_2$ admits a trace-orthonormal
$\mathbb{Z}_2$-basis $b$, i.e. a basis satisfying $\mathrm{Tr}_{F/\mathbb{Z}_2}(b_i b_j) =
\delta_{ij}$. -/
theorem exists_traceOrthonormalBasis_charTwo (F : Type*) [Field F] [Finite F]
    [Algebra (ZMod 2) F] :
    ∃ b : Module.Basis (Fin (Module.finrank (ZMod 2) F)) (ZMod 2) F,
      LinearMap.BilinForm.toMatrix b (Algebra.traceForm (ZMod 2) F) = 1 := by
  have hchar : CharP F 2 :=
    (RingHom.charP_iff_charP (algebraMap (ZMod 2) F) 2).mp inferInstance
  have hsq : ∀ a : ZMod 2, IsSquare a := fun a ↦ isSquare_of_charTwo' a
  have hsymm : (Algebra.traceForm (ZMod 2) F).IsSymm :=
    LinearMap.BilinForm.isSymm_def.mpr fun x y ↦ by simp only [Algebra.traceForm_apply, mul_comm]
  have hnd : (Algebra.traceForm (ZMod 2) F).Nondegenerate := traceForm_nondegenerate (ZMod 2) F
  have hnotalt : ¬ (Algebra.traceForm (ZMod 2) F).IsAlt := by
    intro halt
    obtain ⟨w, hw⟩ := Algebra.trace_surjective (ZMod 2) F (1 : ZMod 2)
    obtain ⟨a, ha⟩ := isSquare_of_charTwo' w
    have hzero : Algebra.traceForm (ZMod 2) F a a = 0 := halt a
    rw [Algebra.traceForm_apply, ← ha, hw] at hzero
    exact one_ne_zero hzero
  exact hsymm.exists_basis_toMatrix_eq_one hsq hnd (fun halt ↦ (hnotalt halt).elim)

/-- In a trace-orthonormal $\mathbb{Z}_2$-basis $b$ of $F$, the trace pairing
$\mathrm{Tr}_{F/\mathbb{Z}_2}(x y)$ equals the coordinate dot product of $x$ and $y$. -/
lemma trace_mul_eq_dotProduct_of_toMatrix_eq_one {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {n : ℕ} (b : Module.Basis (Fin n) (ZMod 2) F)
    (hb : LinearMap.BilinForm.toMatrix b (Algebra.traceForm (ZMod 2) F) = 1) (x y : F) :
    Algebra.trace (ZMod 2) F (x * y) = dotProduct (b.repr x) (b.repr y) := by
  have hbij : ∀ i j : Fin n,
      Algebra.trace (ZMod 2) F (b i * b j) = if i = j then 1 else 0 := fun i j ↦ by
    have h := congr_fun (congr_fun hb i) j
    simpa only [LinearMap.BilinForm.toMatrix_apply, Algebra.traceForm_apply,
      Matrix.one_apply] using h
  conv_lhs => rw [← b.sum_repr x, ← b.sum_repr y]
  simp only [Finset.sum_mul, Finset.mul_sum, map_sum, Algebra.smul_mul_assoc,
    Algebra.mul_smul_comm, map_smul, smul_eq_mul, hbij, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp only [dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Entrywise evaluation of `LinearMap.toMatrix b b R` in a trace-orthonormal basis $b$:
$(M_R)_{ij} = \mathrm{Tr}_{F/\mathbb{Z}_2}(b_i R(b_j))$. -/
lemma toMatrix_apply_eq_trace_of_toMatrix_eq_one {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {n : ℕ} {b : Module.Basis (Fin n) (ZMod 2) F}
    (hb : LinearMap.BilinForm.toMatrix b (Algebra.traceForm (ZMod 2) F) = 1)
    (R : F →ₗ[ZMod 2] F) (i j : Fin n) :
    LinearMap.toMatrix b b R i j = Algebra.trace (ZMod 2) F (b i * R (b j)) := by
  rw [LinearMap.toMatrix_apply]
  change b.repr (R (b j)) i = Algebra.trace (ZMod 2) F (b i * R (b j))
  rw [trace_mul_eq_dotProduct_of_toMatrix_eq_one b hb (b i) (R (b j))]
  have hbi : ∀ k : Fin n, b.repr (b i) k = if i = k then 1 else 0 := fun k ↦ by
    rw [Module.Basis.repr_self, Finsupp.single_apply]
  simp only [dotProduct, hbi, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte]

/-- In a trace-orthonormal $\mathbb{Z}_2$-basis $b$ of $F$, the matrix `LinearMap.toMatrix b b R`
of a $\mathbb{Z}_2$-linear transformation $R$ on $F$ is symmetric if and only if $R$ is
self-adjoint with respect to `Algebra.traceForm (ZMod 2) F`. -/
theorem toMatrix_isSymm_iff_isSelfAdjoint_traceForm {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {n : ℕ} {b : Module.Basis (Fin n) (ZMod 2) F}
    (hb : LinearMap.BilinForm.toMatrix b (Algebra.traceForm (ZMod 2) F) = 1)
    (R : F →ₗ[ZMod 2] F) :
    (LinearMap.toMatrix b b R).IsSymm ↔
      LinearMap.IsSelfAdjoint (Algebra.traceForm (ZMod 2) F) R := by
  constructor
  · intro hsymm x y
    rw [Algebra.traceForm_apply, Algebra.traceForm_apply]
    conv_lhs => rw [← b.sum_repr x, ← b.sum_repr y]
    conv_rhs => rw [← b.sum_repr x, ← b.sum_repr y]
    simp only [map_sum, map_smul, Finset.sum_mul, Finset.mul_sum, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hij := congr_fun (congr_fun hsymm.eq j) i
    rw [Matrix.transpose_apply, toMatrix_apply_eq_trace_of_toMatrix_eq_one hb R i j,
      toMatrix_apply_eq_trace_of_toMatrix_eq_one hb R j i] at hij
    rw [mul_comm (R (b j)) (b i), hij]
  · intro hsa
    ext i j
    rw [Matrix.transpose_apply, toMatrix_apply_eq_trace_of_toMatrix_eq_one hb R j i,
      toMatrix_apply_eq_trace_of_toMatrix_eq_one hb R i j]
    have hij : Algebra.trace (ZMod 2) F (R (b i) * b j) =
        Algebra.trace (ZMod 2) F (b i * R (b j)) := hsa (b i) (b j)
    rwa [mul_comm (b j) (R (b i))]

/-- For every $c \in F$, left multiplication $x \mapsto c x$ is self-adjoint with respect to
`Algebra.traceForm (ZMod 2) F`. -/
lemma isSelfAdjoint_traceForm_lmul {F : Type*} [Field F] [Algebra (ZMod 2) F] (c : F) :
    LinearMap.IsSelfAdjoint (Algebra.traceForm (ZMod 2) F)
      (Algebra.lmul (ZMod 2) F c) := by
  intro x y
  change Algebra.trace (ZMod 2) F ((c * x) * y) = Algebra.trace (ZMod 2) F (x * (c * y))
  congr 1
  ring

/-- Matrix of the left multiplication operator $x \mapsto c x$ on $F$ in a $\mathbb{Z}_2$-basis
$b$ of $F$. -/
@[nolint defsWithUnderscore]
noncomputable def traceMulMatrix {F : Type*} [Field F] [Algebra (ZMod 2) F] {n : ℕ}
    (b : Module.Basis (Fin n) (ZMod 2) F) (c : F) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  LinearMap.toMatrix b b (Algebra.lmul (ZMod 2) F c)

/-- Definitional expansion of `traceMulMatrix`. -/
lemma traceMulMatrix_def {F : Type*} [Field F] [Algebra (ZMod 2) F] {n : ℕ}
    (b : Module.Basis (Fin n) (ZMod 2) F) (c : F) :
    traceMulMatrix b c = LinearMap.toMatrix b b (Algebra.lmul (ZMod 2) F c) := by rfl

/-- Entrywise evaluation of `traceMulMatrix` in a trace-orthonormal basis:
$(M_c)_{ij} = \mathrm{Tr}_{F/\mathbb{Z}_2}(b_i c b_j)$. -/
lemma traceMulMatrix_apply {F : Type*} [Field F] [Algebra (ZMod 2) F] {n : ℕ}
    {b : Module.Basis (Fin n) (ZMod 2) F}
    (hb : LinearMap.BilinForm.toMatrix b (Algebra.traceForm (ZMod 2) F) = 1)
    (c : F) (i j : Fin n) :
    traceMulMatrix b c i j = Algebra.trace (ZMod 2) F (b i * (c * b j)) := by
  rw [traceMulMatrix_def]
  exact toMatrix_apply_eq_trace_of_toMatrix_eq_one hb (Algebra.lmul (ZMod 2) F c) i j

/-- In a trace-orthonormal basis, `traceMulMatrix b c` is symmetric for every $c \in F$. -/
lemma traceMulMatrix_isSymm {F : Type*} [Field F] [Algebra (ZMod 2) F] {n : ℕ}
    {b : Module.Basis (Fin n) (ZMod 2) F}
    (hb : LinearMap.BilinForm.toMatrix b (Algebra.traceForm (ZMod 2) F) = 1) (c : F) :
    (traceMulMatrix b c).IsSymm := by
  rw [traceMulMatrix_def, toMatrix_isSymm_iff_isSelfAdjoint_traceForm hb]
  exact isSelfAdjoint_traceForm_lmul c

/-- `traceMulMatrix b` maps $0 \in F$ to the zero matrix. -/
@[simp]
lemma traceMulMatrix_zero {F : Type*} [Field F] [Algebra (ZMod 2) F] {n : ℕ}
    (b : Module.Basis (Fin n) (ZMod 2) F) : traceMulMatrix b 0 = 0 := by
  simp [traceMulMatrix_def]

/-- `0` lies in the range of `traceMulMatrix b`. -/
lemma zero_mem_range_traceMulMatrix {F : Type*} [Field F] [Algebra (ZMod 2) F] {n : ℕ}
    (b : Module.Basis (Fin n) (ZMod 2) F) :
    (0 : Matrix (Fin n) (Fin n) (ZMod 2)) ∈ Set.range (traceMulMatrix b) :=
  ⟨0, traceMulMatrix_zero b⟩

/-- `traceMulMatrix b` is injective. -/
lemma traceMulMatrix_injective {F : Type*} [Field F] [Algebra (ZMod 2) F] {n : ℕ}
    (b : Module.Basis (Fin n) (ZMod 2) F) : Function.Injective (traceMulMatrix b) := fun _ _ h ↦ by
  rw [traceMulMatrix_def, traceMulMatrix_def] at h
  exact Algebra.lmul_injective ((LinearMap.toMatrix b b).injective h)

/-- For every nonzero $c \in F$, `traceMulMatrix b c` is invertible (nonzero determinant). -/
lemma traceMulMatrix_det_ne_zero {F : Type*} [Field F] [Algebra (ZMod 2) F] {n : ℕ}
    (b : Module.Basis (Fin n) (ZMod 2) F) {c : F} (hc : c ≠ 0) :
    (traceMulMatrix b c).det ≠ 0 := by
  have hmul : traceMulMatrix b c * traceMulMatrix b c⁻¹ = 1 := by
    simp only [traceMulMatrix_def, ← LinearMap.toMatrix_mul, ← map_mul, mul_inv_cancel₀ hc,
      map_one, LinearMap.toMatrix_one]
  have hdet : (traceMulMatrix b c).det * (traceMulMatrix b c⁻¹).det = 1 := by
    rw [← Matrix.det_mul, hmul, Matrix.det_one]
  exact left_ne_zero_of_mul_eq_one hdet

/-- In a trace-orthonormal basis $b$ of a finite field $F / \mathbb{Z}_2$, the set
$\{ M_c \mid c \in F \}$ of multiplication matrices is a symmetric spread set over
$\mathbb{Z}_2$ containing $0$. -/
theorem isSymmSpreadSetZMod2_range_traceMulMatrix {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 2) F] {n : ℕ} {b : Module.Basis (Fin n) (ZMod 2) F}
    (hb : LinearMap.BilinForm.toMatrix b (Algebra.traceForm (ZMod 2) F) = 1) :
    IsSymmSpreadSetZMod2 n (Set.range (traceMulMatrix b)) := by
  have : Fintype F := Fintype.ofFinite F
  rw [isSymmSpreadSetZMod2_iff_det_ne_zero]
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨c, rfl⟩; exact traceMulMatrix_isSymm hb c
  · rw [Set.ncard_range_of_injective (traceMulMatrix_injective b), Nat.card_eq_fintype_card,
      Module.card_eq_pow_finrank (K := ZMod 2) (V := F),
      Module.finrank_eq_card_basis b, ZMod.card, Fintype.card_fin]
  · rintro _ ⟨c₁, rfl⟩ _ ⟨c₂, rfl⟩ hne
    have hc : c₁ - c₂ ≠ 0 := sub_ne_zero.mpr (fun h ↦ hne (congrArg (traceMulMatrix b) h))
    have hsub : traceMulMatrix b c₁ - traceMulMatrix b c₂ = traceMulMatrix b (c₁ - c₂) := by
      simp [traceMulMatrix_def, ← map_sub]
    rw [hsub]
    exact traceMulMatrix_det_ne_zero b hc

/-- Identifying `mubentOfSpreadSetZMod2 n (Set.range (traceMulMatrix b))` with
`insert 0 ((fun c ↦ quadBentZ4 (liftMatZMod4 (traceMulMatrix b c))) '' {c : F | c ≠ 0})`. -/
lemma mubentOfSpreadSetZMod2_range_traceMulMatrix_eq {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {n : ℕ} (b : Module.Basis (Fin n) (ZMod 2) F) :
    mubentOfSpreadSetZMod2 n (Set.range (traceMulMatrix b)) =
      insert 0
        ((fun c : F ↦ quadBentZ4 (liftMatZMod4 (traceMulMatrix b c))) '' {c : F | c ≠ 0}) := by
  ext B
  simp only [mubentOfSpreadSetZMod2_def, Set.mem_insert_iff, Set.mem_image, Set.mem_sdiff,
    Set.mem_range, Set.mem_singleton_iff, Set.mem_ofPred_eq]
  constructor
  · rintro (rfl | ⟨R, ⟨⟨c, rfl⟩, hR0⟩, rfl⟩)
    · exact Or.inl rfl
    · refine Or.inr ⟨c, fun hc ↦ hR0 (by simp [hc]), rfl⟩
  · rintro (rfl | ⟨c, hc, rfl⟩)
    · exact Or.inl rfl
    · refine Or.inr ⟨traceMulMatrix b c, ⟨⟨c, rfl⟩, fun h0 ↦ ?_⟩, rfl⟩
      exact hc (traceMulMatrix_injective b (h0.trans (traceMulMatrix_zero b).symm))

/-- **Finite-field trace mubent example**: given a finite field $F / \mathbb{Z}_2$ of dimension
$n = [F : \mathbb{Z}_2]$ and a trace-orthonormal $\mathbb{Z}_2$-basis $b$ of $F$, the functions
$0$ and $B_{\widehat{cI}}$ ($c \in F^\times$) form a mubent set, yielding a complete set of MUBs
both on `EuclideanSpace ℂ (Fin n → ZMod 2)` and, via the basis coordinate equivalence, on
`EuclideanSpace ℂ F`. -/
theorem even_trace_example {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    (b : Module.Basis (Fin (Module.finrank (ZMod 2) F)) (ZMod 2) F)
    (hb : LinearMap.BilinForm.toMatrix b (Algebra.traceForm (ZMod 2) F) = 1) :
    let n := Module.finrank (ZMod 2) F
    let beth :=
      insert 0 ((fun c : F ↦ quadBentZ4 (liftMatZMod4 (traceMulMatrix b c))) '' {c : F | c ≠ 0})
    let e : EuclideanSpace ℂ (Fin n → ZMod 2) ≃ₗᵢ[ℂ] EuclideanSpace ℂ F :=
      LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ b.equivFun.toEquiv.symm
    IsCharTwoMubentSet n beth ∧
      QuantumInformation.IsCompleteMUBSet (EuclideanSpace ℂ (Fin n → ZMod 2))
        (charTwoMUBCollection n beth) ∧
      QuantumInformation.IsCompleteMUBSet (EuclideanSpace ℂ F)
        ((fun M : Set (EuclideanSpace ℂ (Fin n → ZMod 2)) ↦ e '' M) ''
          charTwoMUBCollection n beth) := by
  intro n beth e
  have hspread := isSymmSpreadSetZMod2_range_traceMulMatrix hb
  have hmain := isCharTwoMubentSet_mubentOfSpreadSetZMod2 (one_le_finrank_zmod2 F)
    hspread (zero_mem_range_traceMulMatrix b)
  rw [mubentOfSpreadSetZMod2_range_traceMulMatrix_eq b] at hmain
  refine ⟨hmain.1, hmain.2, ?_⟩
  exact (QuantumInformation.IsCompleteMUBSet.map_linearIsometryEquiv e
    (charTwoMUBCollection n beth)).mpr hmain.2

/-- Existence form of the finite-field trace construction over any finite field $F$ extending
$\mathbb{Z}_2$. -/
theorem exists_even_trace_mubent_and_completeMUBSet (F : Type*) [Field F] [Finite F]
    [Algebra (ZMod 2) F] :
    ∃ beth : Set ((Fin (Module.finrank (ZMod 2) F) → ZMod 2) → ZMod 4),
      IsCharTwoMubentSet (Module.finrank (ZMod 2) F) beth ∧
        QuantumInformation.IsCompleteMUBSet
          (EuclideanSpace ℂ (Fin (Module.finrank (ZMod 2) F) → ZMod 2))
          (charTwoMUBCollection (Module.finrank (ZMod 2) F) beth) := by
  have : Fintype F := Fintype.ofFinite F
  obtain ⟨b, hb⟩ := exists_traceOrthonormalBasis_charTwo F
  have hex := even_trace_example b hb
  exact ⟨_, hex.1, hex.2.1⟩

end TraceExample

section NonVacuityWitnesses

/-- Concrete $n = 2$ non-vacuity witness from $\mathbb{F}_4 = \mathrm{GaloisField}\,2\,2$:
there exists a mubent set of $4$ quadratic functions $\mathbb{Z}_2^2 \to \mathbb{Z}_4$ and a
complete set of $5$ MUBs in $\mathbb{C}^4$. -/
theorem exists_charTwoMubent_galoisField_two_two :
    ∃ beth : Set ((Fin 2 → ZMod 2) → ZMod 4),
      IsCharTwoMubentSet 2 beth ∧
        QuantumInformation.IsCompleteMUBSet (EuclideanSpace ℂ (Fin 2 → ZMod 2))
          (charTwoMUBCollection 2 beth) := by
  have hfin : Module.finrank (ZMod 2) (GaloisField 2 2) = 2 :=
    GaloisField.finrank (p := 2) (n := 2) (by norm_num)
  obtain ⟨b, hb⟩ := exists_traceOrthonormalBasis_charTwo (GaloisField 2 2)
  let b' : Module.Basis (Fin 2) (ZMod 2) (GaloisField 2 2) := b.reindex (finCongr hfin)
  have hb' :
      LinearMap.BilinForm.toMatrix b' (Algebra.traceForm (ZMod 2) (GaloisField 2 2)) = 1 := by
    ext i j
    simp only [b', LinearMap.BilinForm.toMatrix_apply, Module.Basis.reindex_apply,
      Matrix.one_apply]
    have h := congr_fun (congr_fun hb ((finCongr hfin).symm i)) ((finCongr hfin).symm j)
    simpa only [LinearMap.BilinForm.toMatrix_apply, Matrix.one_apply, Equiv.apply_eq_iff_eq]
      using h
  have hspread := isSymmSpreadSetZMod2_range_traceMulMatrix hb'
  have hmain := isCharTwoMubentSet_mubentOfSpreadSetZMod2 (n := 2) (by norm_num)
    hspread (zero_mem_range_traceMulMatrix b')
  exact ⟨_, hmain.1, hmain.2⟩

/-- Concrete $n = 2$ non-vacuity witness via the symplectic semifield spread set over
$\mathbb{Z}_2$ (`Projectivization.exists_symplectic_semifield_spreadSet_zmod2_two`). -/
theorem exists_charTwoMubent_symplectic_semifield_two :
    ∃ U : Set (Matrix (Fin 2) (Fin 2) (ZMod 2)),
      IsSymmSpreadSetZMod2 2 U ∧
        (0 : Matrix (Fin 2) (Fin 2) (ZMod 2)) ∈ U ∧
        IsCharTwoMubentSet 2 (mubentOfSpreadSetZMod2 2 U) ∧
        QuantumInformation.IsCompleteMUBSet (EuclideanSpace ℂ (Fin 2 → ZMod 2))
          (charTwoMUBCollection 2 (mubentOfSpreadSetZMod2 2 U)) := by
  obtain ⟨U, hUsymm, hUps, hUcard⟩ :=
    Projectivization.exists_symplectic_semifield_spreadSet_zmod2_two
  have hU : IsSymmSpreadSetZMod2 2 (U : Set (Matrix (Fin 2) (Fin 2) (ZMod 2))) :=
    (isSymmSpreadSetZMod2_iff _ _).mpr ⟨hUsymm, by simpa using hUcard, hUps.1⟩
  have h0 : (0 : Matrix (Fin 2) (Fin 2) (ZMod 2)) ∈ (U : Set (Matrix (Fin 2) (Fin 2) (ZMod 2))) :=
    U.zero_mem
  obtain ⟨hmub, hcomp⟩ := isCharTwoMubentSet_mubentOfSpreadSetZMod2 (by norm_num) hU h0
  exact ⟨U, hU, h0, hmub, hcomp⟩

end NonVacuityWitnesses

end Papers.arxiv_2605_17594

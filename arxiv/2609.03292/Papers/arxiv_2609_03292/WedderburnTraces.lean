module

/- Source paper attribution (adapted work):
   Adapted from: George Henderson-Walshe (G. Henderson-Walshe), "The Buckyball Spectrum",
   arXiv:2609.03292v1 (2026-09-03), https://arxiv.org/abs/2609.03292v1.
   Copyright (c) 2026 George Henderson-Walshe, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization;
   no endorsement by the original author is implied.
-/

public import PaperLib.RepresentationTheory.Rep.DirectSum
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.RepresentationTheory.Character
public import Mathlib.RingTheory.Finiteness.Finsupp
public import Papers.arxiv_2609_03292.RegularEnd
public import TauCeti.RepresentationTheory.CharacterTable.BlockRepresentation
public import TauCeti.RepresentationTheory.CharacterTable.Table

import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import TauCeti.LinearAlgebra.Pi
import TauCeti.RepresentationTheory.CharacterTable.IrreducibleClassification
import TauCeti.RepresentationTheory.CharacterTable.Wedderburn

/-!
# Wedderburn Spectral Amalgamation and Character Trace Expansion

This module formalizes the Wedderburn decomposition of the regular representation, spectral
amalgamation of equivariant endomorphisms across irreducible representations, and trace/character
expansion of powers in the group algebra `k[G]`, following George Henderson-Walshe,
*The Buckyball Spectrum* (`arXiv:2609.03292`,
`buckyball_collated.tex`, Section 3 Equations (10)–(12)).
All proofs use only standard Lean axioms.

## Main declarations

All declarations live in `namespace Papers.arxiv_2609_03292`:

- **Wedderburn block decomposition and characteristic polynomial factorization**:
  - `leftRegularEquivDirectSumBlockRepresentation`,
    `charpoly_mulLeft_eq_prod_blockRepresentation`.
- **Irreducible decomposition and spectral amalgamation**:
  - `leftRegular_nonempty_equiv_directSum_irreducible`,
    `charpoly_endSubalgebra_eq_prod_irreducible`,
    `roots_charpoly_endSubalgebra_eq_sum_irreducible`.
  - `leftRegular_nonempty_equiv_directSum_tauCeti`,
    `charpoly_endSubalgebra_eq_prod_tauCeti`,
    `roots_charpoly_endSubalgebra_eq_sum_tauCeti`.
- **FTA Hückel matrix spectral amalgamation corollaries**:
  - `charpoly_huckelMatrix_eq_prod_tauCeti`,
    `roots_charpoly_huckelMatrix_eq_sum_tauCeti`,
    `charpoly_twoBondHuckelMatrix_eq_prod_tauCeti`,
    `roots_charpoly_twoBondHuckelMatrix_eq_sum_tauCeti`.
- **Trace and character expansion of group-algebra powers**:
  - `trace_asAlgebraHom_eq_sum_trace`, `trace_asAlgebraHom_pow_eq_sum_trace`,
    `trace_asAlgebraHom_eq_sum_univ_trace`, `trace_asAlgebraHom_pow_eq_sum_univ_trace`.
  - `trace_asAlgebraHom_eq_sum_character`, `trace_asAlgebraHom_pow_eq_sum_character`,
    `trace_asAlgebraHom_eq_sum_univ_character`, `trace_asAlgebraHom_pow_eq_sum_univ_character`.

## Source correspondence

Corresponds to `buckyball_collated.tex`, Section 3
(`lines 188–206`):
- Lines 188–198, Equations (10)–(11) (regular representation decomposition and spectral
  amalgamation): `leftRegular_nonempty_equiv_directSum_irreducible`,
  `charpoly_endSubalgebra_eq_prod_irreducible`, `roots_charpoly_endSubalgebra_eq_sum_irreducible`,
  the `TauCeti.irreducibleRepresentation` specializations, and the FTA Hückel matrix corollaries.
- Lines 200–205, Equation (12) (trace/character expansion of `f ^ m`):
  `trace_asAlgebraHom_pow_eq_sum_character`, `trace_asAlgebraHom_pow_eq_sum_univ_character`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_03292

open Representation MonoidAlgebra
open scoped BigOperators Matrix Polynomial

/-! ### 1. Block-Matrix and Direct-Sum Helpers -/

section BlockHelpers

private lemma leftRegular_apply_eq_single_mul {k G : Type*} [CommRing k] [Monoid G]
    (g : G) (y : MonoidAlgebra k G) :
    Representation.leftRegular k G g y = MonoidAlgebra.single g 1 * y := by
  induction y using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, hx, hy, mul_add]
  | single h r => simp [smul_eq_mul]

private theorem matrix_charmatrix_blockDiagonal' {o R : Type*} {m : o → Type*}
    [Fintype o] [DecidableEq o] [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)] [CommRing R]
    (M : ∀ i, Matrix (m i) (m i) R) :
    (Matrix.blockDiagonal' M).charmatrix =
      Matrix.blockDiagonal' (fun i ↦ (M i).charmatrix) := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  by_cases hi : i₁ = i₂
  · subst hi
    by_cases hj : j₁ = j₂
    · subst hj; simp [Matrix.charmatrix_apply_eq]
    · have hne : (⟨i₁, j₁⟩ : Σ i, m i) ≠ ⟨i₁, j₂⟩ := fun h ↦ hj (by cases h; rfl)
      simp [Matrix.charmatrix_apply_ne _ _ _ hj, Matrix.charmatrix_apply_ne _ _ _ hne]
  · have hne : (⟨i₁, j₁⟩ : Σ i, m i) ≠ ⟨i₂, j₂⟩ := fun h ↦ hi (congrArg Sigma.fst h)
    simp [Matrix.charmatrix_apply_ne _ _ _ hne, Matrix.blockDiagonal'_apply_ne _ _ _ hi]

private theorem linearMap_charpoly_piMap {R ι : Type*} [CommRing R] [Fintype ι] {M : ι → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] [∀ i, Module.Free R (M i)]
    [∀ i, Module.Finite R (M i)] (f : ∀ i, M i →ₗ[R] M i) :
    (LinearMap.piMap f).charpoly = ∏ i, (f i).charpoly := by
  classical
  let b (i : ι) := Module.Free.chooseBasis R (M i)
  rw [← LinearMap.charpoly_toMatrix (LinearMap.piMap f) (Pi.basis b),
    LinearMap.toMatrix_piMap b b]
  change
    (Matrix.charmatrix (Matrix.blockDiagonal' fun i ↦ LinearMap.toMatrix (b i) (b i) (f i))).det =
      _
  rw [matrix_charmatrix_blockDiagonal', Matrix.det_blockDiagonal']
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  change (LinearMap.toMatrix (b i) (b i) (f i)).charpoly = (f i).charpoly
  exact LinearMap.charpoly_toMatrix (f i) (b i)

private noncomputable def piMatrixColumnLinearEquiv {k : Type*} [CommRing k]
    {ι : Type*} (d : ι → ℕ) :
    (Π i : ι, Matrix (Fin (d i)) (Fin (d i)) k) ≃ₗ[k]
      (Π p : Σ i : ι, Fin (d i), Fin (d p.1) → k) where
  toFun A p r := A p.1 r p.2
  invFun v i r c := v ⟨i, c⟩ r
  left_inv A := by ext i r c; rfl
  right_inv v := by ext ⟨i, c⟩ r; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma charpoly_asAlgebraHom_eq_of_equiv {k G V W : Type*} [CommRing k] [Monoid G]
    [AddCommGroup V] [Module k V] [Module.Free k V] [Module.Finite k V]
    [AddCommGroup W] [Module k W] [Module.Free k W] [Module.Finite k W]
    {ρ : Representation k G V} {σ : Representation k G W} (φ : ρ.Equiv σ)
    (x : MonoidAlgebra k G) :
    (σ.asAlgebraHom x).charpoly = (ρ.asAlgebraHom x).charpoly := by
  have hconj : φ.toLinearEquiv.conj (ρ.asAlgebraHom x) = σ.asAlgebraHom x := by
    induction x using MonoidAlgebra.induction_on with
    | of g =>
      rw [Representation.asAlgebraHom_of, Representation.asAlgebraHom_of]
      exact φ.conj_apply_self g
    | add x y hx hy => simp only [map_add, hx, hy]
    | smul r x hx => simp only [map_smul, hx]
  rw [← hconj, LinearEquiv.charpoly_conj]

end BlockHelpers

/-! ### 2. Wedderburn Block Decomposition and Factorization -/

section WedderburnBlocks

variable {k G ι : Type*} [CommRing k] [Monoid G] {d : ι → ℕ}
  (e : MonoidAlgebra k G ≃ₐ[k] Π i : ι, Matrix (Fin (d i)) (Fin (d i)) k)

private noncomputable def wedderburnColumnLinearEquiv :
    MonoidAlgebra k G ≃ₗ[k] Π p : Σ i : ι, Fin (d i), Fin (d p.1) → k :=
  e.toLinearEquiv.trans (piMatrixColumnLinearEquiv d)

private lemma wedderburnColumnLinearEquiv_mul_left (x y : MonoidAlgebra k G) :
    wedderburnColumnLinearEquiv e (x * y) =
      LinearMap.piMap (fun p : Σ i : ι, Fin (d i) ↦
          (TauCeti.blockRepresentation e p.1).asAlgebraHom x)
        (wedderburnColumnLinearEquiv e y) := by
  ext ⟨i, c⟩ r
  simp only [wedderburnColumnLinearEquiv, LinearEquiv.trans_apply, AlgEquiv.toLinearEquiv_apply,
    piMatrixColumnLinearEquiv, LinearMap.coe_piMap, Pi.map_apply,
    TauCeti.asAlgebraHom_blockRepresentation, TauCeti.blockAlgHom_apply, map_mul]
  rfl

/-- A Wedderburn presentation `e : MonoidAlgebra k G ≃ₐ[k] Π i, Matrix (Fin (d i)) (Fin (d i)) k`
decomposes the left regular representation as an external direct sum of the block representations,
each appearing with multiplicity equal to its degree `d i`. -/
noncomputable def leftRegularEquivDirectSumBlockRepresentation [Fintype ι] :
    (Representation.leftRegular k G).Equiv
      (Representation.directSum fun p : Σ i : ι, Fin (d i) ↦
        TauCeti.blockRepresentation e p.1) := by
  let L := (wedderburnColumnLinearEquiv e).trans
    (DirectSum.linearEquivFunOnFintype k (Σ i : ι, Fin (d i))
      (fun p ↦ Fin (d p.1) → k)).symm
  refine Representation.Equiv.mk L fun g ↦ LinearMap.ext fun y ↦ ?_
  apply (DirectSum.linearEquivFunOnFintype k (Σ i : ι, Fin (d i))
    (fun p ↦ Fin (d p.1) → k)).injective
  have hL : ∀ z : MonoidAlgebra k G,
      DirectSum.linearEquivFunOnFintype k (Σ i : ι, Fin (d i)) (fun p ↦ Fin (d p.1) → k) (L z) =
        wedderburnColumnLinearEquiv e z := fun z ↦
    (DirectSum.linearEquivFunOnFintype k _ _).apply_symm_apply _
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe]
  rw [hL, leftRegular_apply_eq_single_mul, ← MonoidAlgebra.of_apply,
    wedderburnColumnLinearEquiv_mul_left]
  ext ⟨i, c⟩ r
  change _ = ((TauCeti.blockRepresentation e i g) ((L y) ⟨i, c⟩)) r
  rw [← Representation.asAlgebraHom_of, ← hL y]
  rfl

end WedderburnBlocks

section WedderburnCharpoly

/-- Over a field `k` and finite monoid `G`, any matrix-product presentation
`e : MonoidAlgebra k G ≃ₐ[k] Π i, Matrix (Fin (d i)) (Fin (d i)) k` factors the characteristic
polynomial of left multiplication by `x` as the product of the characteristic polynomials of
`(TauCeti.blockRepresentation e i).asAlgebraHom x` raised to the block degree `d i`. -/
theorem charpoly_mulLeft_eq_prod_blockRepresentation {k G ι : Type*} [Field k] [Monoid G]
    [Finite G] [Fintype ι] {d : ι → ℕ}
    (e : MonoidAlgebra k G ≃ₐ[k] Π i : ι, Matrix (Fin (d i)) (Fin (d i)) k)
    (x : MonoidAlgebra k G) :
    (LinearMap.mulLeft k x).charpoly =
      ∏ i : ι, ((TauCeti.blockRepresentation e i).asAlgebraHom x).charpoly ^ d i := by
  let L := wedderburnColumnLinearEquiv e
  have hconj : L.conj (LinearMap.mulLeft k x) =
      LinearMap.piMap fun p : Σ i : ι, Fin (d i) ↦
        (TauCeti.blockRepresentation e p.1).asAlgebraHom x := by
    ext y ⟨i, c⟩ r
    simp only [LinearEquiv.conj_apply_apply, LinearMap.mulLeft_apply]
    rw [wedderburnColumnLinearEquiv_mul_left, L.apply_symm_apply]
  rw [← L.charpoly_conj (LinearMap.mulLeft k x), hconj, linearMap_charpoly_piMap,
    Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  calc
    ∏ y : Fin (d i), ((TauCeti.blockRepresentation e (⟨i, y⟩ : Σ i, Fin (d i)).1).asAlgebraHom
        x).charpoly
      = ∏ _y : Fin (d i), ((TauCeti.blockRepresentation e i).asAlgebraHom x).charpoly :=
          Finset.prod_congr rfl fun _ _ ↦ rfl
    _ = ((TauCeti.blockRepresentation e i).asAlgebraHom x).charpoly ^ d i := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end WedderburnCharpoly

/-! ### 3. Irreducible Decomposition and Spectral Amalgamation -/

section IrreducibleFamily

private noncomputable def directSumCongrLeftEquiv {k G α β : Type*} [CommSemiring k] [Monoid G]
    {V : β → Type*} [∀ b, AddCommMonoid (V b)] [∀ b, Module k (V b)]
    (τ : ∀ b, Representation k G (V b)) (h : α ≃ β) :
    (Representation.directSum fun a ↦ τ (h a)).Equiv (Representation.directSum τ) :=
  Representation.Equiv.mk (DirectSum.lequivCongrLeft k h.symm).symm fun g ↦ LinearMap.ext fun x ↦
    (DirectSum.lequivCongrLeft k h.symm).injective <| by
      ext a
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.apply_symm_apply, DirectSum.lequivCongrLeft_apply,
        Representation.directSum_apply, DirectSum.lmap_apply, Equiv.symm_symm]
      have hsymm : (DirectSum.lequivCongrLeft k h.symm).symm x (h a) = x a :=
        (DirectSum.lequivCongrLeft_apply k h.symm
          ((DirectSum.lequivCongrLeft k h.symm).symm x) a).symm.trans
          (DFunLike.congr_fun ((DirectSum.lequivCongrLeft k h.symm).apply_symm_apply x) a)
      rw [hsymm]

private lemma exists_wedderburn_matching {k G κ : Type*} {W : κ → Type*}
    [Field k] [IsAlgClosed k] [Group G] [Finite G] [NeZero (Nat.card G : k)]
    [Fintype κ] [∀ j, AddCommGroup (W j)] [∀ j, Module k (W j)]
    (ρ : ∀ j : κ, Representation k G (W j)) [∀ j, (ρ j).IsIrreducible]
    (hpair : Pairwise fun j₁ j₂ ↦ IsEmpty ((ρ j₁).Equiv (ρ j₂)))
    (hcard : Fintype.card κ = Nat.card (ConjClasses G)) :
    ∃ (d : ConjClasses G → ℕ) (_ : ∀ C, NeZero (d C))
      (e : MonoidAlgebra k G ≃ₐ[k] Π C : ConjClasses G, Matrix (Fin (d C)) (Fin (d C)) k)
      (σ : κ ≃ ConjClasses G),
      ∀ j : κ, Module.finrank k (W j) = d (σ j) ∧
        Nonempty ((ρ j).Equiv (TauCeti.blockRepresentation e (σ j))) := by
  classical
  have : Invertible (Nat.card G : k) := invertibleOfNonzero (NeZero.ne (Nat.card G : k))
  obtain ⟨d, hd, -, ⟨e⟩⟩ := TauCeti.exists_algEquiv_pi_matrix_conjClasses k G
  have := hd
  choose f hf using fun j : κ ↦
    TauCeti.exists_nonempty_equiv_blockRepresentation e (ρ j)
  have hinj : Function.Injective f := by
    intro j₁ j₂ hij
    by_contra hne
    obtain ⟨φ₁⟩ := hf j₁
    obtain ⟨φ₂⟩ := hf j₂
    rw [hij] at φ₁
    exact (hpair hne).false (φ₁.trans φ₂.symm)
  let _ : Fintype (ConjClasses G) := Fintype.ofFinite (ConjClasses G)
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).2
      ⟨hinj, by rw [hcard, Nat.card_eq_fintype_card]⟩
  refine ⟨d, hd, e, Equiv.ofBijective f hbij, fun j ↦ ?_⟩
  obtain ⟨φ⟩ := hf j
  have hrank : Module.finrank k (W j) = d (f j) := by
    rw [φ.toLinearEquiv.finrank_eq, Module.finrank_fin_fun]
  exact ⟨hrank, ⟨φ⟩⟩

/-- Over an algebraically closed field `k` whose characteristic does not divide `|G|`, for any
complete pairwise-inequivalent family `ρ` of irreducible representations of `G`, the left regular
representation `k[G]` is `G`-equivariantly isomorphic to the direct sum of `finrank k (W j)` copies
of each `ρ j`. -/
theorem leftRegular_nonempty_equiv_directSum_irreducible
    {k G κ : Type*} {W : κ → Type*}
    [Field k] [IsAlgClosed k] [Group G] [Finite G] [NeZero (Nat.card G : k)]
    [Fintype κ] [∀ j, AddCommGroup (W j)] [∀ j, Module k (W j)]
    (ρ : ∀ j : κ, Representation k G (W j)) [∀ j, (ρ j).IsIrreducible]
    (hpair : Pairwise fun j₁ j₂ ↦ IsEmpty ((ρ j₁).Equiv (ρ j₂)))
    (hcard : Fintype.card κ = Nat.card (ConjClasses G)) :
    Nonempty ((Representation.leftRegular k G).Equiv
      (Representation.directSum fun p : Σ j : κ, Fin (Module.finrank k (W j)) ↦ ρ p.1)) := by
  classical
  obtain ⟨d, _, e, σ, hmatch⟩ := exists_wedderburn_matching ρ hpair hcard
  let _ : Fintype (ConjClasses G) := Fintype.ofFinite (ConjClasses G)
  let hreg := leftRegularEquivDirectSumBlockRepresentation e
  let τ : (Σ j : κ, Fin (Module.finrank k (W j))) ≃ (Σ C : ConjClasses G, Fin (d C)) :=
    Equiv.sigmaCongr σ fun j ↦ finCongr (hmatch j).1
  let h1 := (directSumCongrLeftEquiv (fun p : Σ C : ConjClasses G, Fin (d C) ↦
    TauCeti.blockRepresentation e p.1) τ).symm
  let h2 := Representation.directSumCongrEquiv fun p : Σ j : κ, Fin (Module.finrank k (W j)) ↦
    (Classical.choice (hmatch p.1).2).symm
  exact ⟨(hreg.trans h1).trans h2⟩

/-- For any `G`-equivariant endomorphism `M` of `k[G]` and any complete pairwise-inequivalent
family `ρ` of finite-dimensional irreducible representations over an algebraically closed field `k`
with `|G| ≠ 0` in `k`, the characteristic polynomial of `M` factors as
`∏ j, ((ρ j).asAlgebraHom (leftRegularEvalOne M)).charpoly ^ Module.finrank k (W j)`. -/
theorem charpoly_endSubalgebra_eq_prod_irreducible
    {k G κ : Type*} {W : κ → Type*}
    [Field k] [IsAlgClosed k] [Group G] [Finite G] [NeZero (Nat.card G : k)]
    [Fintype κ] [∀ j, AddCommGroup (W j)] [∀ j, Module k (W j)] [∀ j, FiniteDimensional k (W j)]
    (ρ : ∀ j : κ, Representation k G (W j)) [∀ j, (ρ j).IsIrreducible]
    (hpair : Pairwise fun j₁ j₂ ↦ IsEmpty ((ρ j₁).Equiv (ρ j₂)))
    (hcard : Fintype.card κ = Nat.card (ConjClasses G))
    (M : (Representation.leftRegular k G).endSubalgebra) :
    (M.1).charpoly =
      ∏ j : κ, ((ρ j).asAlgebraHom (leftRegularEvalOne M)).charpoly ^ Module.finrank k (W j) := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype (ConjClasses G) := Fintype.ofFinite (ConjClasses G)
  obtain ⟨d, _, e, σ, hmatch⟩ := exists_wedderburn_matching ρ hpair hcard
  rw [charpoly_endSubalgebra_eq_charpoly_mulLeft, charpoly_mulLeft_eq_prod_blockRepresentation e]
  refine (Fintype.prod_bijective σ σ.bijective _ _ fun j ↦ ?_).symm
  obtain ⟨hrank, ⟨φ⟩⟩ := hmatch j
  rw [hrank, charpoly_asAlgebraHom_eq_of_equiv φ]

/-- The root multiset of the characteristic polynomial of
`M : (Representation.leftRegular k G).endSubalgebra` is the amalgamation
`∑ j, (Module.finrank k (W j)) • ((ρ j).asAlgebraHom (leftRegularEvalOne M)).charpoly.roots`. -/
theorem roots_charpoly_endSubalgebra_eq_sum_irreducible
    {k G κ : Type*} {W : κ → Type*}
    [Field k] [IsAlgClosed k] [Group G] [Finite G] [NeZero (Nat.card G : k)]
    [Fintype κ] [∀ j, AddCommGroup (W j)] [∀ j, Module k (W j)] [∀ j, FiniteDimensional k (W j)]
    (ρ : ∀ j : κ, Representation k G (W j)) [∀ j, (ρ j).IsIrreducible]
    (hpair : Pairwise fun j₁ j₂ ↦ IsEmpty ((ρ j₁).Equiv (ρ j₂)))
    (hcard : Fintype.card κ = Nat.card (ConjClasses G))
    (M : (Representation.leftRegular k G).endSubalgebra) :
    (M.1).charpoly.roots =
      ∑ j : κ, Module.finrank k (W j) •
        ((ρ j).asAlgebraHom (leftRegularEvalOne M)).charpoly.roots := by
  rw [charpoly_endSubalgebra_eq_prod_irreducible ρ hpair hcard M, Polynomial.roots_prod]
  · simp only [Multiset.bind, Polynomial.roots_pow, Multiset.join]
    rfl
  · exact Finset.prod_ne_zero_iff.mpr fun j _ ↦
      pow_ne_zero _ (LinearMap.charpoly_monic _).ne_zero

/-- Specialization of `leftRegular_nonempty_equiv_directSum_irreducible` to the canonical
character-table representations `TauCeti.irreducibleRepresentation k`. -/
theorem leftRegular_nonempty_equiv_directSum_tauCeti
    {k G : Type*} [Field k] [IsAlgClosed k] [Group G] [Finite G] [Invertible (Nat.card G : k)] :
    Nonempty ((Representation.leftRegular k G).Equiv
      (Representation.directSum fun p : Σ i : Fin (Nat.card (ConjClasses G)),
        Fin (TauCeti.characterDegree k i) ↦ TauCeti.irreducibleRepresentation k p.1)) := by
  have : NeZero (Nat.card G : k) := ⟨Invertible.ne_zero _⟩
  have hnonempty := leftRegular_nonempty_equiv_directSum_irreducible
    (TauCeti.irreducibleRepresentation k (G := G))
    (TauCeti.pairwise_isEmpty_equiv_irreducibleRepresentation k)
    (Fintype.card_fin _)
  obtain ⟨φ⟩ := hnonempty
  let τ : (Σ i : Fin (Nat.card (ConjClasses G)), Fin (TauCeti.characterDegree k i)) ≃
      (Σ i : Fin (Nat.card (ConjClasses G)),
        Fin (Module.finrank k (Fin (TauCeti.characterDegree k i) → k))) :=
    Equiv.sigmaCongrRight fun i ↦ finCongr (Module.finrank_fin_fun k).symm
  exact ⟨φ.trans (directSumCongrLeftEquiv _ τ).symm⟩

/-- Specialization of `charpoly_endSubalgebra_eq_prod_irreducible` to the canonical
character-table representations `TauCeti.irreducibleRepresentation k`. -/
theorem charpoly_endSubalgebra_eq_prod_tauCeti
    {k G : Type*} [Field k] [IsAlgClosed k] [Group G] [Finite G] [Invertible (Nat.card G : k)]
    (M : (Representation.leftRegular k G).endSubalgebra) :
    (M.1).charpoly =
      ∏ i : Fin (Nat.card (ConjClasses G)),
        ((TauCeti.irreducibleRepresentation k i).asAlgebraHom
          (leftRegularEvalOne M)).charpoly ^ (TauCeti.characterDegree k i) := by
  have : NeZero (Nat.card G : k) := ⟨Invertible.ne_zero _⟩
  simpa only [Module.finrank_fin_fun] using
    charpoly_endSubalgebra_eq_prod_irreducible
      (TauCeti.irreducibleRepresentation k (G := G))
      (TauCeti.pairwise_isEmpty_equiv_irreducibleRepresentation k)
      (Fintype.card_fin _) M

/-- Specialization of `roots_charpoly_endSubalgebra_eq_sum_irreducible` to the canonical
character-table representations `TauCeti.irreducibleRepresentation k`. -/
theorem roots_charpoly_endSubalgebra_eq_sum_tauCeti
    {k G : Type*} [Field k] [IsAlgClosed k] [Group G] [Finite G] [Invertible (Nat.card G : k)]
    (M : (Representation.leftRegular k G).endSubalgebra) :
    (M.1).charpoly.roots =
      ∑ i : Fin (Nat.card (ConjClasses G)),
        (TauCeti.characterDegree k i) •
          ((TauCeti.irreducibleRepresentation k i).asAlgebraHom
            (leftRegularEvalOne M)).charpoly.roots := by
  have : NeZero (Nat.card G : k) := ⟨Invertible.ne_zero _⟩
  simpa only [Module.finrank_fin_fun] using
    roots_charpoly_endSubalgebra_eq_sum_irreducible
      (TauCeti.irreducibleRepresentation k (G := G))
      (TauCeti.pairwise_isEmpty_equiv_irreducibleRepresentation k)
      (Fintype.card_fin _) M

end IrreducibleFamily

/-! ### 4. FTA Hückel Matrix Spectral Amalgamation Corollaries -/

section HuckelAmalgamation

/-- Under a free, transitive automorphism action `IsFTAAction G X` over an algebraically closed
field `k` with `|G|` invertible in `k`, the characteristic polynomial of `huckelMatrix α β X`
factors as the Wedderburn product over `TauCeti.irreducibleRepresentation k`. -/
theorem charpoly_huckelMatrix_eq_prod_tauCeti
    (k G : Type*) {V : Type*} [Field k] [IsAlgClosed k] [Group G] [Fintype G]
    [Invertible (Nat.card G : k)] [Fintype V] [DecidableEq V]
    (α β : k) (X : SimpleGraph V) [DecidableRel X.Adj]
    [MulAction G V] [IsFTAAction G X] (v₀ : V) :
    (huckelMatrix α β X).charpoly =
      ∏ i : Fin (Nat.card (ConjClasses G)),
        ((TauCeti.irreducibleRepresentation k i).asAlgebraHom
          (leftRegularEvalOne (ftaHuckelEnd k G α β X v₀))).charpoly ^
            (TauCeti.characterDegree k i) := by
  rw [← charpoly_ftaHuckelEnd_eq_charpoly_matrix k G α β X v₀,
    charpoly_endSubalgebra_eq_prod_tauCeti]

/-- Under a free, transitive automorphism action `IsFTAAction G X` over an algebraically closed
field `k` with `|G|` invertible in `k`, the eigenvalue multiset of `huckelMatrix α β X` is the
Wedderburn amalgamation over `TauCeti.irreducibleRepresentation k`. -/
theorem roots_charpoly_huckelMatrix_eq_sum_tauCeti
    (k G : Type*) {V : Type*} [Field k] [IsAlgClosed k] [Group G] [Fintype G]
    [Invertible (Nat.card G : k)] [Fintype V] [DecidableEq V]
    (α β : k) (X : SimpleGraph V) [DecidableRel X.Adj]
    [MulAction G V] [IsFTAAction G X] (v₀ : V) :
    (huckelMatrix α β X).charpoly.roots =
      ∑ i : Fin (Nat.card (ConjClasses G)),
        (TauCeti.characterDegree k i) •
          ((TauCeti.irreducibleRepresentation k i).asAlgebraHom
            (leftRegularEvalOne (ftaHuckelEnd k G α β X v₀))).charpoly.roots := by
  rw [← charpoly_ftaHuckelEnd_eq_charpoly_matrix k G α β X v₀,
    roots_charpoly_endSubalgebra_eq_sum_tauCeti]

/-- Under a common free, transitive automorphism action on `(X₁, X₂)` over an algebraically closed
field `k` with `|G|` invertible in `k`, the characteristic polynomial of
`twoBondHuckelMatrix α β γ X₁ X₂` factors as the Wedderburn product over
`TauCeti.irreducibleRepresentation k`. -/
theorem charpoly_twoBondHuckelMatrix_eq_prod_tauCeti
    (k G : Type*) {V : Type*} [Field k] [IsAlgClosed k] [Group G] [Fintype G]
    [Invertible (Nat.card G : k)] [Fintype V] [DecidableEq V]
    (α β γ : k) (X₁ X₂ : SimpleGraph V) [DecidableRel X₁.Adj] [DecidableRel X₂.Adj]
    [MulAction G V] [IsFTAAction G X₁] [IsFTAAction G X₂] (v₀ : V) :
    (twoBondHuckelMatrix α β γ X₁ X₂).charpoly =
      ∏ i : Fin (Nat.card (ConjClasses G)),
        ((TauCeti.irreducibleRepresentation k i).asAlgebraHom
          (leftRegularEvalOne (ftaTwoBondHuckelEnd k G α β γ X₁ X₂ v₀))).charpoly ^
            (TauCeti.characterDegree k i) := by
  rw [← charpoly_ftaTwoBondHuckelEnd_eq_charpoly_matrix k G α β γ X₁ X₂ v₀,
    charpoly_endSubalgebra_eq_prod_tauCeti]

/-- Under a common free, transitive automorphism action on `(X₁, X₂)` over an algebraically closed
field `k` with `|G|` invertible in `k`, the eigenvalue multiset of `twoBondHuckelMatrix α β γ X₁ X₂`
is the Wedderburn amalgamation over `TauCeti.irreducibleRepresentation k`. -/
theorem roots_charpoly_twoBondHuckelMatrix_eq_sum_tauCeti
    (k G : Type*) {V : Type*} [Field k] [IsAlgClosed k] [Group G] [Fintype G]
    [Invertible (Nat.card G : k)] [Fintype V] [DecidableEq V]
    (α β γ : k) (X₁ X₂ : SimpleGraph V) [DecidableRel X₁.Adj] [DecidableRel X₂.Adj]
    [MulAction G V] [IsFTAAction G X₁] [IsFTAAction G X₂] (v₀ : V) :
    (twoBondHuckelMatrix α β γ X₁ X₂).charpoly.roots =
      ∑ i : Fin (Nat.card (ConjClasses G)),
        (TauCeti.characterDegree k i) •
          ((TauCeti.irreducibleRepresentation k i).asAlgebraHom
            (leftRegularEvalOne (ftaTwoBondHuckelEnd k G α β γ X₁ X₂ v₀))).charpoly.roots := by
  rw [← charpoly_ftaTwoBondHuckelEnd_eq_charpoly_matrix k G α β γ X₁ X₂ v₀,
    roots_charpoly_endSubalgebra_eq_sum_tauCeti]

end HuckelAmalgamation

/-! ### 5. Trace and Character Expansion of Group-Algebra Powers -/

section CharacterExpansion

section CommRing

variable {k G V : Type*} [CommRing k] [Monoid G] [AddCommGroup V] [Module k V]

/-- Trace of the action `ρ.asAlgebraHom a` expanded over the support of `a : MonoidAlgebra k G`.
-/
theorem trace_asAlgebraHom_eq_sum_trace (ρ : Representation k G V) (a : MonoidAlgebra k G) :
    LinearMap.trace k V (ρ.asAlgebraHom a) =
      ∑ g ∈ a.coeff.support, a.coeff g * LinearMap.trace k V (ρ g) := by
  have hsum : a = ∑ g ∈ a.coeff.support, MonoidAlgebra.single g (a.coeff g) := by
    simpa [Finsupp.sum] using (MonoidAlgebra.sum_coeff_single a).symm
  conv_lhs => rw [hsum, map_sum]
  simp only [map_sum, Representation.asAlgebraHom_single, map_smul, smul_eq_mul]

/-- Trace of `(ρ.asAlgebraHom f) ^ m` expanded over the support of `f ^ m : MonoidAlgebra k G`.
-/
theorem trace_asAlgebraHom_pow_eq_sum_trace (ρ : Representation k G V) (f : MonoidAlgebra k G)
    (m : ℕ) :
    LinearMap.trace k V ((ρ.asAlgebraHom f) ^ m) =
      ∑ g ∈ (f ^ m).coeff.support, (f ^ m).coeff g * LinearMap.trace k V (ρ g) := by
  rw [← map_pow, trace_asAlgebraHom_eq_sum_trace]

/-- Over a finite monoid `G`, trace of `ρ.asAlgebraHom a` summed over all `g : G`. -/
theorem trace_asAlgebraHom_eq_sum_univ_trace [Fintype G] (ρ : Representation k G V)
    (a : MonoidAlgebra k G) :
    LinearMap.trace k V (ρ.asAlgebraHom a) =
      ∑ g : G, a.coeff g * LinearMap.trace k V (ρ g) := by
  rw [trace_asAlgebraHom_eq_sum_trace]
  refine Finset.sum_subset (Finset.subset_univ _) fun g _ hg ↦ ?_
  rw [Finsupp.notMem_support_iff.mp hg, zero_mul]

/-- Over a finite monoid `G`, trace of `(ρ.asAlgebraHom f) ^ m` summed over all `g : G`. -/
theorem trace_asAlgebraHom_pow_eq_sum_univ_trace [Fintype G] (ρ : Representation k G V)
    (f : MonoidAlgebra k G) (m : ℕ) :
    LinearMap.trace k V ((ρ.asAlgebraHom f) ^ m) =
      ∑ g : G, (f ^ m).coeff g * LinearMap.trace k V (ρ g) := by
  rw [← map_pow, trace_asAlgebraHom_eq_sum_univ_trace]

end CommRing

section Field

variable {k G V : Type*} [Field k] [Monoid G] [AddCommGroup V] [Module k V]

/-- Over a field `k`, the trace of `ρ.asAlgebraHom a` equals
`∑ g ∈ a.coeff.support, a.coeff g * ρ.character g`. -/
theorem trace_asAlgebraHom_eq_sum_character (ρ : Representation k G V) (a : MonoidAlgebra k G) :
    LinearMap.trace k V (ρ.asAlgebraHom a) =
      ∑ g ∈ a.coeff.support, a.coeff g * ρ.character g :=
  trace_asAlgebraHom_eq_sum_trace ρ a

/-- Over a field `k`, the trace of `(ρ.asAlgebraHom f) ^ m` equals
`∑ g ∈ (f ^ m).coeff.support, (f ^ m).coeff g * ρ.character g`. -/
theorem trace_asAlgebraHom_pow_eq_sum_character (ρ : Representation k G V)
    (f : MonoidAlgebra k G) (m : ℕ) :
    LinearMap.trace k V ((ρ.asAlgebraHom f) ^ m) =
      ∑ g ∈ (f ^ m).coeff.support, (f ^ m).coeff g * ρ.character g :=
  trace_asAlgebraHom_pow_eq_sum_trace ρ f m

/-- Over a finite monoid `G` and field `k`, character expansion of `ρ.asAlgebraHom a` summed over
all `g : G`. -/
theorem trace_asAlgebraHom_eq_sum_univ_character [Fintype G] (ρ : Representation k G V)
    (a : MonoidAlgebra k G) :
    LinearMap.trace k V (ρ.asAlgebraHom a) =
      ∑ g : G, a.coeff g * ρ.character g :=
  trace_asAlgebraHom_eq_sum_univ_trace ρ a

/-- Over a finite monoid `G` and field `k`, the trace of `(ρ.asAlgebraHom f) ^ m` equals
`∑ g : G, (f ^ m).coeff g * ρ.character g`. -/
theorem trace_asAlgebraHom_pow_eq_sum_univ_character [Fintype G] (ρ : Representation k G V)
    (f : MonoidAlgebra k G) (m : ℕ) :
    LinearMap.trace k V ((ρ.asAlgebraHom f) ^ m) =
      ∑ g : G, (f ^ m).coeff g * ρ.character g :=
  trace_asAlgebraHom_pow_eq_sum_univ_trace ρ f m

end Field

end CharacterExpansion

end Papers.arxiv_2609_03292

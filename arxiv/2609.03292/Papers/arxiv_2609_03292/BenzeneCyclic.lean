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

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2609_03292.Defs
public import Papers.arxiv_2609_03292.RegularEnd
public import Papers.arxiv_2609_03292.WedderburnTraces

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Benzene and Cyclic Conjugated Hydrocarbons: Spectrum and the `4p + 2` Rule

This module formalizes the cyclic group `f.t.a.` action on cycle graphs, the explicit benzene
adjacency and rotation matrices, the complete family of 1-dimensional irreducible representations
and character table of `ℤ/6ℤ` (Table 1), the spectral factorization of `SimpleGraph.cycleGraph n`
and benzene, and the Hückel `4p + 2` ground state energy formula from George Henderson-Walshe,
*The Buckyball Spectrum* (`arXiv:2609.03292`,
`buckyball_collated.tex`, Section 1 Eq. (4), Section 2, and
Section 5 Eqs. (17)–(24), Table 1). All proofs use only standard Lean axioms.

## Main declarations

All declarations live in `namespace Papers.arxiv_2609_03292`:

- **Cyclic `f.t.a.` action on `SimpleGraph.cycleGraph n`**:
  `cyclicVertexEquiv`, `cyclicGen`, `instMulActionCyclicFin`, `instIsFTAActionCycleGraph`,
  `ftaGenSet_cycleGraph`, `cycleGraph_isoMulCayley`, `leftRegularEvalOne_ftaAdjEnd_cycleGraph`,
  `leftRegularEvalOne_ftaHuckelEnd_cycleGraph`.
- **Benzene adjacency matrix and generator matrix `c`**:
  `benzeneAdjMatrix`, `benzeneAdjMatrix_eq_adjMatrix_cycleGraph6`, `cyclicGenMatrix6`,
  `cyclicGenMatrix6_apply`, `cyclicGenMatrix6_mulVec`, `cyclicGenMatrix6_mulVec_single`,
  `cyclicGenMatrix6_pow_six`, `cyclicGenMatrix6_pow_five`, `cyclicGenMatrix6_mul_transpose`,
  `cyclicGenMatrix6_transpose_mul`, `cyclicGenMatrix6_inv`, `cyclicGenMatrix6_inv_eq_pow_five`,
  `benzeneAdjMatrix_eq_add_transpose`, `benzeneAdjMatrix_eq_add_inv`.
- **Irreducible representations of `ℤ/nℤ` and Table 1**:
  `cyclicRoot`, `cyclicRoot_def`, `cyclicRoot_ne_zero`, `cyclicRoot_pow_self`, `cyclicRoot_six`,
  `cyclicRoot_six_pow_six`, `cyclicRoot_pow_inj`, `cyclicIrrep`, `cyclicIrrep_apply`,
  `instIsIrreducibleCyclicIrrep`, `pairwise_isEmpty_equiv_cyclicIrrep`, `card_conjClasses_cyclic`,
  `character_cyclicIrrep`, `character_cyclicIrrep_six`, `character_cyclicIrrep_six_table`.
- **Spectral factorization of `C_n` and benzene**:
  `cyclicIrrep_asAlgebraHom_adjElem`, `cyclicIrrep_asAlgebraHom_adjElem_six`,
  `charpoly_adjMatrix_cycleGraph_complex`, `charpoly_huckelMatrix_cycleGraph_complex`,
  `roots_charpoly_huckelMatrix_cycleGraph_complex`, `charpoly_huckelMatrix_cycleGraph_real`,
  `roots_charpoly_huckelMatrix_cycleGraph_real`, `hermitian_eigenvalues_huckelMatrix_cycleGraph`,
  `charpoly_benzeneAdjMatrix_real`, `roots_charpoly_benzeneAdjMatrix_complex`,
  `roots_charpoly_benzeneAdjMatrix_real`, `roots_charpoly_huckelMatrix_benzene_complex`,
  `roots_charpoly_huckelMatrix_benzene_real`, `groundStateEnergy_benzene`,
  `groundStateEnergy_benzene_hermitian`.
- **General even cyclic hydrocarbon ground state energy and the `4p + 2` rule**:
  `cyclicHuckelEvals`, `roots_charpoly_huckelMatrix_cycleGraph_std`,
  `hermitian_eigenvalues_cycleGraph_std`, `groundStateEnergy_cyclic_mod_four_eq_two`,
  `groundStateEnergy_cyclic_mod_four_eq_zero`, `groundStateEnergy_cyclic_huckel_mod_four_eq_two`,
  `groundStateEnergy_cyclic_huckel_mod_four_eq_zero`, `four_p_plus_two_rule_cos_bounds`,
  `four_p_plus_two_rule_sin_pos`, `four_p_plus_two_rule_lt`,
  `groundStateEnergy_cyclic_four`, `groundStateEnergy_cyclic_six`.

## Source correspondence

Corresponds to `buckyball_collated.tex`:
- Section 1 (`lines 119–128`, Eq. (4) `\label{eq:benzene huckel matrix}`):
  `benzeneAdjMatrix`, `benzeneAdjMatrix_eq_adjMatrix_cycleGraph6`.
- Section 2 (`line 150`): `instMulActionCyclicFin`, `instIsFTAActionCycleGraph`,
  `cycleGraph_isoMulCayley`.
- Section 5 (`lines 241–293`, Eqs. (17)–(24), Table 1 `\label{tab:character table Z/6Z}`):
  `cyclicGenMatrix6`, `benzeneAdjMatrix_eq_add_inv`, `cyclicIrrep`, `character_cyclicIrrep`,
  `character_cyclicIrrep_six_table`, `charpoly_huckelMatrix_cycleGraph_complex`,
  `roots_charpoly_huckelMatrix_benzene_real`, `groundStateEnergy_benzene`,
  `groundStateEnergy_cyclic_mod_four_eq_two`, `groundStateEnergy_cyclic_mod_four_eq_zero`,
  `four_p_plus_two_rule_lt`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_03292

open SimpleGraph Matrix Representation MonoidAlgebra Polynomial
open scoped BigOperators Matrix

/-! ### 1. Cyclic Free, Transitive Action on `SimpleGraph.cycleGraph n` -/

section CyclicFTA

/-- Canonical bijection `ZMod n ≃ Fin n` for `n ≠ 0`. -/
def cyclicVertexEquiv (n : ℕ) [NeZero n] : ZMod n ≃ Fin n where
  toFun z := ⟨z.val, z.val_lt⟩
  invFun i := (i.val : ZMod n)
  left_inv z := ZMod.natCast_zmod_val z
  right_inv i := Fin.ext (ZMod.val_natCast_of_lt i.isLt)

@[simp]
theorem cyclicVertexEquiv_apply (n : ℕ) [NeZero n] (z : ZMod n) :
    (cyclicVertexEquiv n z).val = z.val := by rfl

@[simp]
theorem cyclicVertexEquiv_symm_apply (n : ℕ) [NeZero n] (i : Fin n) :
    (cyclicVertexEquiv n).symm i = (i.val : ZMod n) := by rfl

/-- The canonical generator `c = ofAdd 1` of `Multiplicative (ZMod n)`. -/
def cyclicGen (n : ℕ) : Multiplicative (ZMod n) :=
  Multiplicative.ofAdd (1 : ZMod n)

/-- Definitional expansion of `cyclicGen`. -/
theorem cyclicGen_def (n : ℕ) : cyclicGen n = Multiplicative.ofAdd (1 : ZMod n) := by rfl

/-- Scoped rotation action of `Multiplicative (ZMod n)` on `Fin n` (`n ≠ 0`). -/
scoped instance instMulActionCyclicFin (n : ℕ) [NeZero n] :
    MulAction (Multiplicative (ZMod n)) (Fin n) where
  smul g v := cyclicVertexEquiv n (Multiplicative.toAdd g + (cyclicVertexEquiv n).symm v)
  one_smul v := by
    change cyclicVertexEquiv n (0 + (cyclicVertexEquiv n).symm v) = v
    rw [zero_add, Equiv.apply_symm_apply]
  mul_smul g₁ g₂ v := by
    change cyclicVertexEquiv n (Multiplicative.toAdd (g₁ * g₂) + (cyclicVertexEquiv n).symm v) =
      cyclicVertexEquiv n (Multiplicative.toAdd g₁ +
        (cyclicVertexEquiv n).symm (cyclicVertexEquiv n
          (Multiplicative.toAdd g₂ + (cyclicVertexEquiv n).symm v)))
    rw [toAdd_mul, Equiv.symm_apply_apply, add_assoc]

/-- Evaluation of the scoped cyclic action on `Fin n`. -/
theorem cyclicSmul_apply {n : ℕ} [NeZero n] (g : Multiplicative (ZMod n)) (v : Fin n) :
    g • v = cyclicVertexEquiv n (Multiplicative.toAdd g + (cyclicVertexEquiv n).symm v) := by rfl

private lemma fin_sub_val_eq_zmod_sub_val {n : ℕ} [NeZero n] (u v : Fin n) :
    (u - v).val = ((u.val : ZMod n) - (v.val : ZMod n)).val := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  have hu : (u.val : ZMod (m + 1)) = u := Fin.cast_val_eq_self u
  have hv : (v.val : ZMod (m + 1)) = v := Fin.cast_val_eq_self v
  change (u - v).val = ((u.val : ZMod (m + 1)) - (v.val : ZMod (m + 1))).val
  rw [hu, hv]
  rfl

private lemma cyclicVertexEquiv_sub_val {n : ℕ} [NeZero n] (x y : ZMod n) :
    (cyclicVertexEquiv n x - cyclicVertexEquiv n y).val = (x - y).val := by
  rw [fin_sub_val_eq_zmod_sub_val]
  simp

/-- The rotation action of `Multiplicative (ZMod n)` on `SimpleGraph.cycleGraph n` is free and
transitive by graph automorphisms (`f.t.a.`) for every `n ≠ 0`. -/
scoped instance instIsFTAActionCycleGraph (n : ℕ) [NeZero n] :
    IsFTAAction (Multiplicative (ZMod n)) (SimpleGraph.cycleGraph n) where
  isPretransitive := ⟨fun u v ↦
    ⟨Multiplicative.ofAdd ((cyclicVertexEquiv n).symm v - (cyclicVertexEquiv n).symm u), by
      rw [cyclicSmul_apply, toAdd_ofAdd, sub_add_cancel, Equiv.apply_symm_apply]⟩⟩
  isFree g v hgv := by
    rw [cyclicSmul_apply] at hgv
    have h1 := congrArg (cyclicVertexEquiv n).symm hgv
    simp only [Equiv.symm_apply_apply, add_eq_right] at h1
    exact Multiplicative.toAdd.injective (by simpa using h1)
  map_adj_iff g u v := by
    rw [SimpleGraph.cycleGraph_adj', SimpleGraph.cycleGraph_adj', cyclicSmul_apply,
      cyclicSmul_apply, cyclicVertexEquiv_sub_val, cyclicVertexEquiv_sub_val,
      add_sub_add_left_eq_sub, add_sub_add_left_eq_sub, cyclicVertexEquiv_symm_apply,
      cyclicVertexEquiv_symm_apply, ← fin_sub_val_eq_zmod_sub_val, ← fin_sub_val_eq_zmod_sub_val]

/-- For `n ≥ 3`, the basepoint generating set of `SimpleGraph.cycleGraph n` at vertex `0` is
`{c, c⁻¹}` where `c = cyclicGen n`. -/
theorem ftaGenSet_cycleGraph (n : ℕ) [NeZero n] (hn : 3 ≤ n) :
    ftaGenSet (Multiplicative (ZMod n)) (SimpleGraph.cycleGraph n)
      ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ = {cyclicGen n, (cyclicGen n)⁻¹} := by
  have : Fact (1 < n) := ⟨by omega⟩
  ext g
  simp only [mem_ftaGenSet_iff, SimpleGraph.cycleGraph_adj', Set.mem_insert_iff,
    Set.mem_singleton_iff, cyclicSmul_apply, cyclicVertexEquiv_symm_apply, Nat.cast_zero, add_zero]
  have h0 : (⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ : Fin n) = cyclicVertexEquiv n 0 :=
    Fin.ext (by simp)
  rw [h0, cyclicVertexEquiv_sub_val, cyclicVertexEquiv_sub_val, zero_sub, sub_zero]
  set z : ZMod n := Multiplicative.toAdd g
  have hval1 : ∀ w : ZMod n, w.val = 1 ↔ w = 1 := fun w ↦
    ⟨fun hw ↦ by rw [← ZMod.natCast_zmod_val w, hw, Nat.cast_one],
     fun hw ↦ by rw [hw, ZMod.val_one]⟩
  rw [hval1 (-z), hval1 z, neg_eq_iff_eq_neg]
  constructor
  · rintro (hz | hz)
    · exact Or.inr (Multiplicative.toAdd.injective (by rw [cyclicGen_def]; simpa using hz))
    · exact Or.inl (Multiplicative.toAdd.injective (by rw [cyclicGen_def]; simpa using hz))
  · rintro (rfl | rfl)
    · exact Or.inr (by change Multiplicative.toAdd (cyclicGen n) = 1; rw [cyclicGen_def]; simp)
    · exact Or.inl (by change Multiplicative.toAdd (cyclicGen n)⁻¹ = -1; rw [cyclicGen_def]; simp)

/-- For `n ≥ 3`, `SimpleGraph.cycleGraph n` is isomorphic to the Cayley graph of
`Multiplicative (ZMod n)` with generating set `{c, c⁻¹}`. -/
noncomputable def cycleGraph_isoMulCayley (n : ℕ) [NeZero n] (hn : 3 ≤ n) :
    SimpleGraph.cycleGraph n ≃g
      SimpleGraph.mulCayley ({cyclicGen n, (cyclicGen n)⁻¹} : Set (Multiplicative (ZMod n))) :=
  (IsFTAAction.isoMulCayley (Multiplicative (ZMod n)) (SimpleGraph.cycleGraph n)
    ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩).trans
    { toEquiv := Equiv.refl _
      map_rel_iff' := by rw [ftaGenSet_cycleGraph n hn]; exact Iff.rfl }

private lemma cyclicGen_ne_inv {n : ℕ} (hn : 3 ≤ n) : cyclicGen n ≠ (cyclicGen n)⁻¹ := by
  intro h
  have h1 : (1 : ZMod n) = -1 := by
    have := congrArg Multiplicative.toAdd h
    rw [cyclicGen_def] at this
    simpa using this
  have h2 : ((2 : ℕ) : ZMod n) = 0 :=
    calc ((2 : ℕ) : ZMod n) = (1 : ZMod n) + 1 := by norm_num
      _ = (1 : ZMod n) + (-1) := congrArg ((1 : ZMod n) + ·) h1
      _ = 0 := add_neg_cancel 1
  have hle : n ≤ 2 := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 n).mp h2)
  omega

/-- For `n ≥ 3`, evaluating `ftaAdjEnd` of `SimpleGraph.cycleGraph n` at `1` gives
`single c 1 + single c⁻¹ 1` in `R[ℤ/nℤ]`. -/
theorem leftRegularEvalOne_ftaAdjEnd_cycleGraph (R : Type*) [CommRing R] (n : ℕ) [NeZero n]
    (hn : 3 ≤ n) :
    leftRegularEvalOne
        (ftaAdjEnd R (Multiplicative (ZMod n)) (SimpleGraph.cycleGraph n)
          ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩) =
      MonoidAlgebra.single (cyclicGen n) (1 : R) +
        MonoidAlgebra.single (cyclicGen n)⁻¹ (1 : R) := by
  rw [leftRegularEvalOne_ftaAdjEnd]
  have hfilt :
      Finset.univ.filter (· ∈ ftaGenSet (Multiplicative (ZMod n)) (SimpleGraph.cycleGraph n)
        ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩) =
        {cyclicGen n, (cyclicGen n)⁻¹} := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    rw [ftaGenSet_cycleGraph n hn]
    simp
  rw [hfilt, Finset.sum_pair (cyclicGen_ne_inv hn)]

/-- For `n ≥ 3`, evaluating `ftaHuckelEnd` of `SimpleGraph.cycleGraph n` at `1` gives
`α • 1 + β • (single c 1 + single c⁻¹ 1)`. -/
theorem leftRegularEvalOne_ftaHuckelEnd_cycleGraph (R : Type*) [CommRing R] (n : ℕ) [NeZero n]
    (hn : 3 ≤ n) (α β : R) :
    leftRegularEvalOne
        (ftaHuckelEnd R (Multiplicative (ZMod n)) α β (SimpleGraph.cycleGraph n)
          ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩) =
      α • (1 : MonoidAlgebra R (Multiplicative (ZMod n))) +
        β • (MonoidAlgebra.single (cyclicGen n) (1 : R) +
          MonoidAlgebra.single (cyclicGen n)⁻¹ (1 : R)) := by
  rw [ftaHuckelEnd_def, leftRegularEvalOne_add, leftRegularEvalOne_smul, leftRegularEvalOne_one,
    leftRegularEvalOne_smul, leftRegularEvalOne_ftaAdjEnd_cycleGraph R n hn]

end CyclicFTA

/-! ### 2. Explicit Benzene Adjacency Matrix and `ℤ/6ℤ` Rotation Matrix -/

section BenzeneMatrices

/-- Explicit `6 × 6` benzene adjacency matrix (Eq. (4) of Henderson-Walshe). -/
def benzeneAdjMatrix (R : Type*) [Semiring R] : Matrix (Fin 6) (Fin 6) R :=
  !![0, 1, 0, 0, 0, 1;
     1, 0, 1, 0, 0, 0;
     0, 1, 0, 1, 0, 0;
     0, 0, 1, 0, 1, 0;
     0, 0, 0, 1, 0, 1;
     1, 0, 0, 0, 1, 0]

/-- The explicit benzene adjacency matrix equals `(SimpleGraph.cycleGraph 6).adjMatrix R`. -/
theorem benzeneAdjMatrix_eq_adjMatrix_cycleGraph6 (R : Type*) [Semiring R] :
    benzeneAdjMatrix R = (SimpleGraph.cycleGraph 6).adjMatrix R := by
  ext i j
  rw [SimpleGraph.adjMatrix_apply]
  fin_cases i <;> fin_cases j <;>
    (simp only [benzeneAdjMatrix, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one]
     split_ifs with h <;> first | rfl | exact absurd h (by decide))

/-- Explicit `6 × 6` rotation generator matrix `c` for `ℤ/6ℤ` (Eq. (17) of Henderson-Walshe). -/
def cyclicGenMatrix6 (R : Type*) [Semiring R] : Matrix (Fin 6) (Fin 6) R :=
  !![0, 0, 0, 0, 0, 1;
     1, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0;
     0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 1, 0]

/-- Entrywise characterization of `cyclicGenMatrix6`: `(c)_{ij} = 1` iff `i = j + 1`. -/
@[simp]
theorem cyclicGenMatrix6_apply (R : Type*) [Semiring R] (i j : Fin 6) :
    cyclicGenMatrix6 R i j = if i = j + 1 then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [cyclicGenMatrix6]

/-- Action of `cyclicGenMatrix6 R` on a vector `v : Fin 6 → R` shifts coordinates by `-1`. -/
theorem cyclicGenMatrix6_mulVec (R : Type*) [Semiring R] (v : Fin 6 → R) (i : Fin 6) :
    (cyclicGenMatrix6 R *ᵥ v) i = v (i - 1) := by
  rw [Matrix.mulVec, dotProduct]
  have hiff : ∀ j : Fin 6, i = j + 1 ↔ j = i - 1 := fun j ↦
    ⟨fun h ↦ by simp [h], fun h ↦ by simp [h]⟩
  simp [cyclicGenMatrix6_apply, hiff]

/-- `cyclicGenMatrix6 R` represents the cyclic generator `c = cyclicGen 6` on basis vectors
`Pi.single j 1`. -/
theorem cyclicGenMatrix6_mulVec_single (R : Type*) [Semiring R] (j : Fin 6) :
    cyclicGenMatrix6 R *ᵥ Pi.single j 1 = Pi.single (cyclicGen 6 • j) 1 := by
  have hsmul : cyclicGen 6 • j = j + 1 := by fin_cases j <;> rfl
  ext i
  rw [cyclicGenMatrix6_mulVec, hsmul, Pi.single_apply, Pi.single_apply]
  by_cases h : i = j + 1
  · subst h; simp
  · have h' : i - 1 ≠ j := fun heq ↦ h (by rw [← heq, sub_add_cancel])
    simp [h, h']

/-- Right multiplication of `cyclicGenMatrix6` by its transpose gives the identity matrix. -/
theorem cyclicGenMatrix6_mul_transpose (R : Type*) [Semiring R] :
    cyclicGenMatrix6 R * (cyclicGenMatrix6 R)ᵀ = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hiff : ∀ x : Fin 6, j = x + 1 ↔ x = j - 1 := fun x ↦
    ⟨fun h ↦ by simp [h], fun h ↦ by simp [h]⟩
  simp [cyclicGenMatrix6_apply, hiff]

/-- Left multiplication of `cyclicGenMatrix6` by its transpose gives the identity matrix. -/
theorem cyclicGenMatrix6_transpose_mul (R : Type*) [Semiring R] :
    (cyclicGenMatrix6 R)ᵀ * cyclicGenMatrix6 R = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp [cyclicGenMatrix6_apply, eq_comm]

/-- The fifth power of `cyclicGenMatrix6 R` equals its transpose. -/
theorem cyclicGenMatrix6_pow_five (R : Type*) [Semiring R] :
    cyclicGenMatrix6 R ^ 5 = (cyclicGenMatrix6 R)ᵀ := by
  have hpow : ∀ k : ℕ, ∀ i j : Fin 6,
      (cyclicGenMatrix6 R ^ k) i j = if i = j + Fin.ofNat 6 k then 1 else 0 := by
    intro k
    induction k with
    | zero =>
      intro i j
      simp [Matrix.one_apply]
    | succ k ih =>
      intro i j
      rw [pow_succ, Matrix.mul_apply]
      simp only [ih, cyclicGenMatrix6_apply]
      have h : ∑ x : Fin 6, (if i = x + Fin.ofNat 6 k then (1 : R) else 0) *
          (if x = j + 1 then 1 else 0) =
          if i = (j + 1) + Fin.ofNat 6 k then 1 else 0 := by
        simp [Finset.sum_ite_eq']
      rw [h]
      have hadd : (j + 1) + Fin.ofNat 6 k = j + Fin.ofNat 6 (k + 1) := by
        apply Fin.ext
        change ((j.val + 1) % 6 + k % 6) % 6 = (j.val + (k + 1) % 6) % 6
        omega
      rw [hadd]
  ext i j
  rw [hpow 5 i j, Matrix.transpose_apply, cyclicGenMatrix6_apply]
  have hiff : i = j + Fin.ofNat 6 5 ↔ j = i + 1 := by fin_cases i <;> fin_cases j <;> decide
  exact if_congr hiff rfl rfl

/-- The sixth power of `cyclicGenMatrix6 R` is the identity matrix. -/
theorem cyclicGenMatrix6_pow_six (R : Type*) [Semiring R] :
    cyclicGenMatrix6 R ^ 6 = 1 :=
  calc cyclicGenMatrix6 R ^ 6 = cyclicGenMatrix6 R ^ 5 * cyclicGenMatrix6 R := pow_succ _ 5
    _ = (cyclicGenMatrix6 R)ᵀ * cyclicGenMatrix6 R := by rw [cyclicGenMatrix6_pow_five]
    _ = 1 := cyclicGenMatrix6_transpose_mul R

/-- Over any commutative ring `R`, the matrix inverse of `cyclicGenMatrix6 R` is its transpose. -/
theorem cyclicGenMatrix6_inv (R : Type*) [CommRing R] :
    (cyclicGenMatrix6 R)⁻¹ = (cyclicGenMatrix6 R)ᵀ :=
  Matrix.inv_eq_right_inv (cyclicGenMatrix6_mul_transpose R)

/-- Over any commutative ring `R`, `(cyclicGenMatrix6 R)⁻¹ = (cyclicGenMatrix6 R) ^ 5`. -/
theorem cyclicGenMatrix6_inv_eq_pow_five (R : Type*) [CommRing R] :
    (cyclicGenMatrix6 R)⁻¹ = cyclicGenMatrix6 R ^ 5 := by
  rw [cyclicGenMatrix6_inv, cyclicGenMatrix6_pow_five]

/-- The benzene adjacency matrix equals `c + cᵀ`. -/
theorem benzeneAdjMatrix_eq_add_transpose (R : Type*) [Semiring R] :
    benzeneAdjMatrix R = cyclicGenMatrix6 R + (cyclicGenMatrix6 R)ᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [benzeneAdjMatrix, cyclicGenMatrix6]

/-- Over any commutative ring `R`, the benzene adjacency matrix equals `c + c⁻¹`. -/
theorem benzeneAdjMatrix_eq_add_inv (R : Type*) [CommRing R] :
    benzeneAdjMatrix R = cyclicGenMatrix6 R + (cyclicGenMatrix6 R)⁻¹ := by
  rw [cyclicGenMatrix6_inv, benzeneAdjMatrix_eq_add_transpose]

end BenzeneMatrices

/-! ### 3. Irreducible Representations of `ℤ/nℤ` and Table 1 -/

section CyclicIrreps

/-- The primitive `n`-th root of unity `ζ_n = exp(2πi / n)`. -/
noncomputable def cyclicRoot (n : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / n)

/-- Definitional expansion of `cyclicRoot`. -/
theorem cyclicRoot_def (n : ℕ) :
    cyclicRoot n = Complex.exp (2 * Real.pi * Complex.I / n) := by rfl

/-- `cyclicRoot n` is always nonzero. -/
theorem cyclicRoot_ne_zero (n : ℕ) : cyclicRoot n ≠ 0 :=
  Complex.exp_ne_zero _

/-- `(cyclicRoot n) ^ n = 1` for `n ≠ 0`. -/
theorem cyclicRoot_pow_self (n : ℕ) [NeZero n] : cyclicRoot n ^ n = 1 := by
  rw [cyclicRoot_def, ← Complex.exp_nat_mul]
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have harg : (n : ℂ) * (2 * Real.pi * Complex.I / n) = 2 * Real.pi * Complex.I := by
    field_simp [hn]
  rw [harg, Complex.exp_two_pi_mul_I]

/-- For `n = 6`, `cyclicRoot 6 = exp(πi / 3)` (matching `ζ = e^{π i / 3}` in Section 5). -/
theorem cyclicRoot_six : cyclicRoot 6 = Complex.exp (Real.pi * Complex.I / 3) := by
  rw [cyclicRoot_def]; congr 1; push_cast; ring

/-- `(cyclicRoot 6) ^ 6 = 1`. -/
theorem cyclicRoot_six_pow_six : cyclicRoot 6 ^ 6 = 1 :=
  cyclicRoot_pow_self 6

/-- Reducing an exponent modulo `n` does not change `cyclicRoot n ^ k`. -/
theorem cyclicRoot_pow_mod (n : ℕ) [NeZero n] (k : ℕ) :
    cyclicRoot n ^ (k % n) = cyclicRoot n ^ k := by
  conv_rhs => rw [← Nat.div_add_mod k n]
  rw [pow_add, pow_mul, cyclicRoot_pow_self, one_pow, one_mul]

/-- The powers `(cyclicRoot n) ^ i.val` for `i : Fin n` are pairwise distinct. -/
theorem cyclicRoot_pow_inj {n : ℕ} [NeZero n] {i j : Fin n}
    (h : cyclicRoot n ^ i.val = cyclicRoot n ^ j.val) : i = j := by
  simp only [cyclicRoot_def, ← Complex.exp_nat_mul] at h
  rw [Complex.exp_eq_exp_iff_exists_int] at h
  obtain ⟨k, hk⟩ := h
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have h2piI : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hdiv : ((i.val : ℂ) / n) = ((j.val : ℂ) / n) + k := by
    apply mul_left_cancel₀ h2piI
    calc (2 * Real.pi * Complex.I) * ((i.val : ℂ) / n)
        = (i.val : ℂ) * (2 * Real.pi * Complex.I / n) := by ring
      _ = (j.val : ℂ) * (2 * Real.pi * Complex.I / n) + k * (2 * Real.pi * Complex.I) := hk
      _ = (2 * Real.pi * Complex.I) * (((j.val : ℂ) / n) + k) := by ring
  have hmul : (i.val : ℂ) = (j.val : ℂ) + (k : ℂ) * (n : ℂ) := by
    have := congrArg (· * (n : ℂ)) hdiv
    field_simp [hn] at this
    linear_combination this
  have hint : (i.val : ℤ) = (j.val : ℤ) + k * (n : ℤ) := by exact_mod_cast hmul
  have hi : (i.val : ℤ) < n := Int.ofNat_lt.mpr i.isLt
  have hj : (j.val : ℤ) < n := Int.ofNat_lt.mpr j.isLt
  have hk0 : k = 0 := by nlinarith
  subst hk0
  exact Fin.ext (by omega)

/-- The 1-dimensional irreducible complex representation `ρ_λ` of `Multiplicative (ZMod n)`
sending `ofAdd k` to scalar multiplication by `(cyclicRoot n) ^ (λ * k)`. -/
noncomputable def cyclicIrrep (n : ℕ) [NeZero n] (lam : Fin n) :
    Representation ℂ (Multiplicative (ZMod n)) ℂ where
  toFun g := LinearMap.lsmul ℂ ℂ (cyclicRoot n ^ (lam.val * (Multiplicative.toAdd g).val))
  map_one' := by ext; simp
  map_mul' g₁ g₂ := by
    ext
    simp only [mul_apply_eq_comp, LinearMap.lsmul_apply, smul_eq_mul, mul_one,
      toAdd_mul, ZMod.val_add]
    rw [← pow_add, ← mul_add, ← cyclicRoot_pow_mod n (lam.val * _),
      ← cyclicRoot_pow_mod n (lam.val * (_ + _)), Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

/-- Action of `cyclicIrrep n lam` on `v : ℂ`. -/
@[simp]
theorem cyclicIrrep_apply {n : ℕ} [NeZero n] (lam : Fin n) (g : Multiplicative (ZMod n))
    (v : ℂ) :
    cyclicIrrep n lam g v = cyclicRoot n ^ (lam.val * (Multiplicative.toAdd g).val) * v := by rfl

/-- Every `cyclicIrrep n lam` is irreducible (being 1-dimensional over `ℂ`). -/
instance instIsIrreducibleCyclicIrrep (n : ℕ) [NeZero n] (lam : Fin n) :
    (cyclicIrrep n lam).IsIrreducible := by
  rw [Representation.irreducible_iff_isSimpleModule_asModule]
  have hntM : Nontrivial (cyclicIrrep n lam).asModule :=
    (Representation.asModuleEquiv (cyclicIrrep n lam)).symm.injective.nontrivial
  have hntS : Nontrivial (Submodule (MonoidAlgebra ℂ (Multiplicative (ZMod n)))
      (cyclicIrrep n lam).asModule) :=
    ⟨⊥, ⊤, fun h ↦ by
      obtain ⟨x, hx⟩ := exists_ne (0 : (cyclicIrrep n lam).asModule)
      have hmem : x ∈ (⊥ : Submodule _ _) := h ▸ Submodule.mem_top
      exact hx (by simpa using hmem)⟩
  have hso : IsSimpleOrder (Submodule (MonoidAlgebra ℂ (Multiplicative (ZMod n)))
      (cyclicIrrep n lam).asModule) := @IsSimpleOrder.mk _ _ _ hntS fun S ↦ by
    by_cases hbot : S = ⊥
    · exact Or.inl hbot
    · right
      rw [Submodule.eq_top_iff']
      obtain ⟨x, hxS, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
      intro y
      have hxv : (Representation.asModuleEquiv (cyclicIrrep n lam) x : ℂ) ≠ 0 := fun h ↦
        hx0 ((Representation.asModuleEquiv (cyclicIrrep n lam)).injective (by simpa using h))
      let c : ℂ := Representation.asModuleEquiv (cyclicIrrep n lam) y /
        Representation.asModuleEquiv (cyclicIrrep n lam) x
      have hsmul : (MonoidAlgebra.single (1 : Multiplicative (ZMod n)) c) • x = y := by
        apply (Representation.asModuleEquiv (cyclicIrrep n lam)).injective
        change ((cyclicIrrep n lam).asAlgebraHom (MonoidAlgebra.single 1 c))
            (Representation.asModuleEquiv (cyclicIrrep n lam) x) =
          Representation.asModuleEquiv (cyclicIrrep n lam) y
        rw [Representation.asAlgebraHom_single]
        simp [c, div_mul_cancel₀ _ hxv]
      rw [← hsmul]
      exact S.smul_mem _ hxS
  exact @IsSimpleModule.mk _ _ _ _ _ hso

/-- Distinct indices `i ≠ j` in `Fin n` yield non-isomorphic representations
`cyclicIrrep n i` and `cyclicIrrep n j`. -/
theorem pairwise_isEmpty_equiv_cyclicIrrep (n : ℕ) [NeZero n] :
    Pairwise fun i j : Fin n ↦ IsEmpty ((cyclicIrrep n i).Equiv (cyclicIrrep n j)) := by
  intro i j hij
  refine ⟨fun φ ↦ hij ?_⟩
  rcases eq_or_ne n 1 with rfl | hn1
  · exact Subsingleton.elim i j
  · have : Fact (1 < n) := ⟨by have := NeZero.pos n; omega⟩
    have hcomm := LinearMap.congr_fun (φ.conj_apply_self (cyclicGen n)) (φ.toLinearEquiv (1 : ℂ))
    simp only [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply, cyclicIrrep_apply,
      cyclicGen_def, toAdd_ofAdd, ZMod.val_one, mul_one] at hcomm
    have hmap : φ.toLinearEquiv (cyclicRoot n ^ i.val) =
        cyclicRoot n ^ i.val * φ.toLinearEquiv (1 : ℂ) := by
      simpa [smul_eq_mul] using φ.toLinearEquiv.map_smul (cyclicRoot n ^ i.val) (1 : ℂ)
    rw [hmap] at hcomm
    have hφ1 : φ.toLinearEquiv (1 : ℂ) ≠ 0 := fun h0 ↦
      one_ne_zero (φ.toLinearEquiv.injective (h0.trans (map_zero φ.toLinearEquiv).symm))
    exact cyclicRoot_pow_inj (mul_right_cancel₀ hφ1 hcomm)

/-- The cyclic group `Multiplicative (ZMod n)` has exactly `n` conjugacy classes. -/
theorem card_conjClasses_cyclic (n : ℕ) [NeZero n] :
    Fintype.card (Fin n) = Nat.card (ConjClasses (Multiplicative (ZMod n))) := by
  have hbij : Function.Bijective (ConjClasses.mk : Multiplicative (ZMod n) → _) :=
    ⟨fun _ _ h ↦ by rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff_eq] at h; exact h,
     ConjClasses.mk_surjective⟩
  rw [← Nat.card_congr (Equiv.ofBijective _ hbij), Nat.card_eq_fintype_card,
    Fintype.card_fin, Fintype.card_multiplicative, ZMod.card]

/-- Character evaluation of `cyclicIrrep n lam`:
`χ_λ(ofAdd k) = (cyclicRoot n) ^ (λ * k)`. -/
@[simp]
theorem character_cyclicIrrep (n : ℕ) [NeZero n] (lam : Fin n) (k : ZMod n) :
    (cyclicIrrep n lam).character (Multiplicative.ofAdd k) =
      cyclicRoot n ^ (lam.val * k.val) := by
  change LinearMap.trace ℂ ℂ (cyclicIrrep n lam (Multiplicative.ofAdd k)) = _
  have hlin : cyclicIrrep n lam (Multiplicative.ofAdd k) =
      (cyclicRoot n ^ (lam.val * k.val)) • (1 : Module.End ℂ ℂ) := by
    ext; simp [cyclicIrrep_apply]
  rw [hlin, map_smul, LinearMap.trace_one, Module.finrank_self, Nat.cast_one, smul_eq_mul, mul_one]

/-- Reduced-exponent form of the `ℤ/6ℤ` character table entry `χ_λ(c^k)`. -/
theorem character_cyclicIrrep_six (lam k : Fin 6) :
    (cyclicIrrep 6 lam).character (cyclicGen 6 ^ k.val) =
      cyclicRoot 6 ^ ((lam.val * k.val) % 6) := by
  have hpow : cyclicGen 6 ^ k.val = Multiplicative.ofAdd (k.val : ZMod 6) := by
    simp [cyclicGen_def, ← ofAdd_nsmul]
  rw [hpow, character_cyclicIrrep, ZMod.val_natCast_of_lt k.isLt, cyclicRoot_pow_mod]

/-- Complete Table 1 (`\label{tab:character table Z/6Z}`) for the character table of `ℤ/6ℤ`:
all 36 entries `χ_λ(c^k)` for `λ, k ∈ {0, 1, 2, 3, 4, 5}`, with `ζ = exp(πi / 3)`. -/
theorem character_cyclicIrrep_six_table :
    let ζ := cyclicRoot 6
    let χ (lam : Fin 6) (k : ℕ) := (cyclicIrrep 6 lam).character (cyclicGen 6 ^ k)
    (χ 0 0 = 1 ∧ χ 0 1 = 1 ∧ χ 0 2 = 1 ∧ χ 0 3 = 1 ∧ χ 0 4 = 1 ∧ χ 0 5 = 1) ∧
    (χ 1 0 = 1 ∧ χ 1 1 = ζ ∧ χ 1 2 = ζ ^ 2 ∧ χ 1 3 = ζ ^ 3 ∧ χ 1 4 = ζ ^ 4 ∧ χ 1 5 = ζ ^ 5) ∧
    (χ 2 0 = 1 ∧ χ 2 1 = ζ ^ 2 ∧ χ 2 2 = ζ ^ 4 ∧ χ 2 3 = 1 ∧ χ 2 4 = ζ ^ 2 ∧ χ 2 5 = ζ ^ 4) ∧
    (χ 3 0 = 1 ∧ χ 3 1 = ζ ^ 3 ∧ χ 3 2 = 1 ∧ χ 3 3 = ζ ^ 3 ∧ χ 3 4 = 1 ∧ χ 3 5 = ζ ^ 3) ∧
    (χ 4 0 = 1 ∧ χ 4 1 = ζ ^ 4 ∧ χ 4 2 = ζ ^ 2 ∧ χ 4 3 = 1 ∧ χ 4 4 = ζ ^ 4 ∧ χ 4 5 = ζ ^ 2) ∧
    (χ 5 0 = 1 ∧ χ 5 1 = ζ ^ 5 ∧ χ 5 2 = ζ ^ 4 ∧ χ 5 3 = ζ ^ 3 ∧ χ 5 4 = ζ ^ 2 ∧ χ 5 5 = ζ) := by
  dsimp only
  have h := character_cyclicIrrep_six
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · simp
  · simpa using h 0 1
  · simpa using h 0 2
  · simpa using h 0 3
  · simpa using h 0 4
  · simpa using h 0 5
  · simp
  · simpa using h 1 1
  · simpa using h 1 2
  · simpa using h 1 3
  · simpa using h 1 4
  · simpa using h 1 5
  · simp
  · simpa using h 2 1
  · simpa using h 2 2
  · simpa using h 2 3
  · simpa using h 2 4
  · simpa using h 2 5
  · simp
  · simpa using h 3 1
  · simpa using h 3 2
  · simpa using h 3 3
  · simpa using h 3 4
  · simpa using h 3 5
  · simp
  · simpa using h 4 1
  · simpa using h 4 2
  · simpa using h 4 3
  · simpa using h 4 4
  · simpa using h 4 5
  · simp
  · simpa using h 5 1
  · simpa using h 5 2
  · simpa using h 5 3
  · simpa using h 5 4
  · simpa using h 5 5

end CyclicIrreps

/-! ### 4. Spectral Factorization of `SimpleGraph.cycleGraph n` and Benzene -/

section CycleSpectrum

private lemma cyclicRoot_pow_add_inv_pow {n : ℕ} (lam : Fin n) :
    cyclicRoot n ^ lam.val + (cyclicRoot n ^ lam.val)⁻¹ =
      ((2 * Real.cos (2 * Real.pi * lam.val / n) : ℝ) : ℂ) := by
  rw [cyclicRoot_def, ← Complex.exp_nat_mul, ← Complex.exp_neg]
  have harg : (lam.val : ℂ) * (2 * Real.pi * Complex.I / n) =
      ((2 * Real.pi * lam.val / n : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [harg, show -(((2 * Real.pi * lam.val / n : ℝ) : ℂ) * Complex.I) =
      -((2 * Real.pi * lam.val / n : ℝ) : ℂ) * Complex.I by ring,
    ← Complex.two_cos, ← Complex.ofReal_cos]
  push_cast; rfl

/-- Under `cyclicIrrep n lam` (`n ≥ 3`), the adjacency element `single c 1 + single c⁻¹ 1` acts as
scalar multiplication by `2 cos(2π λ / n)` (Eqs. (18)–(21) for `n = 6`). -/
theorem cyclicIrrep_asAlgebraHom_adjElem (n : ℕ) [NeZero n] (hn : 3 ≤ n) (lam : Fin n) :
    (cyclicIrrep n lam).asAlgebraHom
        (MonoidAlgebra.single (cyclicGen n) (1 : ℂ) +
          MonoidAlgebra.single (cyclicGen n)⁻¹ (1 : ℂ)) =
      ((2 * Real.cos (2 * Real.pi * lam.val / n) : ℝ) : ℂ) • (1 : Module.End ℂ ℂ) := by
  have : Fact (1 < n) := ⟨by omega⟩
  have hinv_val : (Multiplicative.toAdd (cyclicGen n)⁻¹).val = n - 1 := by
    simp only [cyclicGen_def, toAdd_inv, toAdd_ofAdd]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
    exact ZMod.val_neg_one m
  have hinv_pow : cyclicRoot n ^ (lam.val * (n - 1)) = (cyclicRoot n ^ lam.val)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    have hexp : lam.val * (n - 1) + lam.val = lam.val * n := by
      have := (Nat.mul_add_one lam.val (n - 1)).symm
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ n)] at this
    rw [← pow_add, hexp, pow_mul', cyclicRoot_pow_self, one_pow]
  ext
  simp only [map_add, Representation.asAlgebraHom_single, one_smul, LinearMap.add_apply,
    cyclicIrrep_apply, mul_one, LinearMap.smul_apply, one_apply_eq_self, smul_eq_mul,
    hinv_val, hinv_pow]
  have hc : (Multiplicative.toAdd (cyclicGen n)).val = 1 := by
    simp [cyclicGen_def, ZMod.val_one]
  rw [hc, mul_one, cyclicRoot_pow_add_inv_pow]

/-- Specialization of `cyclicIrrep_asAlgebraHom_adjElem` to benzene (`n = 6`): scalar
`2 cos(π λ / 3)`. -/
theorem cyclicIrrep_asAlgebraHom_adjElem_six (lam : Fin 6) :
    (cyclicIrrep 6 lam).asAlgebraHom
        (MonoidAlgebra.single (cyclicGen 6) (1 : ℂ) +
          MonoidAlgebra.single (cyclicGen 6)⁻¹ (1 : ℂ)) =
      ((2 * Real.cos (Real.pi * lam.val / 3) : ℝ) : ℂ) • (1 : Module.End ℂ ℂ) := by
  rw [cyclicIrrep_asAlgebraHom_adjElem 6 (by decide) lam]
  congr 3; ring

private lemma charpoly_smul_one_complex (z : ℂ) :
    (z • (1 : Module.End ℂ ℂ)).charpoly = Polynomial.X - Polynomial.C z := by
  let b := Module.Basis.singleton (Fin 1) ℂ
  rw [← LinearMap.charpoly_toMatrix _ b]
  have hmat : LinearMap.toMatrix b b (z • (1 : Module.End ℂ ℂ)) = Matrix.of fun _ _ ↦ z := by
    ext i j; fin_cases i; fin_cases j; simp [b, LinearMap.toMatrix_apply]
  rw [hmat, Matrix.charpoly, Matrix.det_fin_one]
  simp [Matrix.charmatrix]

/-- Characteristic polynomial of `(SimpleGraph.cycleGraph n).adjMatrix ℂ` for `n ≥ 3`. -/
theorem charpoly_adjMatrix_cycleGraph_complex (n : ℕ) [NeZero n] (hn : 3 ≤ n) :
    ((SimpleGraph.cycleGraph n).adjMatrix ℂ).charpoly =
      ∏ lam : Fin n,
        (Polynomial.X - Polynomial.C ((2 * Real.cos (2 * Real.pi * lam.val / n) : ℝ) : ℂ)) := by
  have : NeZero (Nat.card (Multiplicative (ZMod n)) : ℂ) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
    exact ⟨Nat.cast_ne_zero.mpr (NeZero.ne n)⟩
  rw [← charpoly_ftaAdjEnd_eq_charpoly_matrix ℂ (Multiplicative (ZMod n))
      (SimpleGraph.cycleGraph n) ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩,
    charpoly_endSubalgebra_eq_prod_irreducible (cyclicIrrep n)
      (pairwise_isEmpty_equiv_cyclicIrrep n) (card_conjClasses_cyclic n),
    leftRegularEvalOne_ftaAdjEnd_cycleGraph ℂ n hn]
  refine Finset.prod_congr rfl fun lam _ ↦ ?_
  rw [Module.finrank_self, pow_one, cyclicIrrep_asAlgebraHom_adjElem n hn lam,
    charpoly_smul_one_complex]

/-- Characteristic polynomial of `huckelMatrix α β (SimpleGraph.cycleGraph n)` over `ℂ`
for `n ≥ 3`. -/
theorem charpoly_huckelMatrix_cycleGraph_complex (n : ℕ) [NeZero n] (hn : 3 ≤ n) (α β : ℂ) :
    (huckelMatrix α β (SimpleGraph.cycleGraph n)).charpoly =
      ∏ lam : Fin n,
        (Polynomial.X -
          Polynomial.C (α + β * ((2 * Real.cos (2 * Real.pi * lam.val / n) : ℝ) : ℂ))) := by
  have : NeZero (Nat.card (Multiplicative (ZMod n)) : ℂ) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
    exact ⟨Nat.cast_ne_zero.mpr (NeZero.ne n)⟩
  rw [← charpoly_ftaHuckelEnd_eq_charpoly_matrix ℂ (Multiplicative (ZMod n)) α β
      (SimpleGraph.cycleGraph n) ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩,
    charpoly_endSubalgebra_eq_prod_irreducible (cyclicIrrep n)
      (pairwise_isEmpty_equiv_cyclicIrrep n) (card_conjClasses_cyclic n),
    leftRegularEvalOne_ftaHuckelEnd_cycleGraph ℂ n hn α β]
  refine Finset.prod_congr rfl fun lam _ ↦ ?_
  rw [Module.finrank_self, pow_one, map_add, map_smul, map_one, map_smul,
    cyclicIrrep_asAlgebraHom_adjElem n hn lam, smul_smul, ← add_smul, charpoly_smul_one_complex]

private lemma roots_prod_X_sub_C {R ι : Type*} [CommRing R] [IsDomain R] (s : Finset ι)
    (f : ι → R) :
    (∏ i ∈ s, (Polynomial.X - Polynomial.C (f i))).roots = s.val.map f := by
  rw [Polynomial.roots_prod]
  · simp [Polynomial.roots_X_sub_C]
  · exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ Polynomial.X_sub_C_ne_zero (f i)

/-- Eigenvalue multiset of `huckelMatrix α β (SimpleGraph.cycleGraph n)` over `ℂ` for `n ≥ 3`. -/
theorem roots_charpoly_huckelMatrix_cycleGraph_complex (n : ℕ) [NeZero n] (hn : 3 ≤ n)
    (α β : ℂ) :
    (huckelMatrix α β (SimpleGraph.cycleGraph n)).charpoly.roots =
      (Finset.univ : Finset (Fin n)).val.map
        fun lam ↦ α + β * ((2 * Real.cos (2 * Real.pi * lam.val / n) : ℝ) : ℂ) := by
  rw [charpoly_huckelMatrix_cycleGraph_complex n hn α β, roots_prod_X_sub_C]

/-- Real characteristic polynomial of `huckelMatrix α β (SimpleGraph.cycleGraph n)` for `n ≥ 3`. -/
theorem charpoly_huckelMatrix_cycleGraph_real (n : ℕ) [NeZero n] (hn : 3 ≤ n) (α β : ℝ) :
    (huckelMatrix α β (SimpleGraph.cycleGraph n)).charpoly =
      ∏ lam : Fin n,
        (Polynomial.X -
          Polynomial.C (α + β * (2 * Real.cos (2 * Real.pi * lam.val / n)))) := by
  apply Polynomial.map_injective Complex.ofRealHom Complex.ofReal_injective
  rw [← Matrix.charpoly_map, huckelMatrix_map]
  change (huckelMatrix (α : ℂ) (β : ℂ) (SimpleGraph.cycleGraph n)).charpoly = _
  rw [charpoly_huckelMatrix_cycleGraph_complex n hn (α : ℂ) (β : ℂ), Polynomial.map_prod]
  refine Finset.prod_congr rfl fun lam _ ↦ ?_
  simp [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]

/-- Real eigenvalue multiset of `huckelMatrix α β (SimpleGraph.cycleGraph n)` for `n ≥ 3`. -/
theorem roots_charpoly_huckelMatrix_cycleGraph_real (n : ℕ) [NeZero n] (hn : 3 ≤ n) (α β : ℝ) :
    (huckelMatrix α β (SimpleGraph.cycleGraph n)).charpoly.roots =
      (Finset.univ : Finset (Fin n)).val.map
        fun lam ↦ α + β * (2 * Real.cos (2 * Real.pi * lam.val / n)) := by
  rw [charpoly_huckelMatrix_cycleGraph_real n hn α β, roots_prod_X_sub_C]

/-- The Hermitian eigenvalue multiset of `huckelMatrix α β (SimpleGraph.cycleGraph n)` equals the
root multiset of its real characteristic polynomial. -/
theorem hermitian_eigenvalues_huckelMatrix_cycleGraph (n : ℕ) (α β : ℝ) :
    (Finset.univ : Finset (Fin n)).val.map
        (isHermitian_huckelMatrix α β (SimpleGraph.cycleGraph n)).eigenvalues =
      (huckelMatrix α β (SimpleGraph.cycleGraph n)).charpoly.roots := by
  rw [(isHermitian_huckelMatrix α β (SimpleGraph.cycleGraph n)).charpoly_eq, roots_prod_X_sub_C]
  rfl

/-! #### Benzene (`n = 6`) Spectrum and Ground State Energy -/

private lemma two_cos_benzene_vals :
    2 * Real.cos (2 * Real.pi * (0 : ℕ) / 6) = 2 ∧
    2 * Real.cos (2 * Real.pi * (1 : ℕ) / 6) = 1 ∧
    2 * Real.cos (2 * Real.pi * (2 : ℕ) / 6) = -1 ∧
    2 * Real.cos (2 * Real.pi * (3 : ℕ) / 6) = -2 ∧
    2 * Real.cos (2 * Real.pi * (4 : ℕ) / 6) = -1 ∧
    2 * Real.cos (2 * Real.pi * (5 : ℕ) / 6) = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [Real.cos_zero]
  · rw [show (2 * Real.pi * (1 : ℕ) / 6 : ℝ) = Real.pi / 3 by ring, Real.cos_pi_div_three]
    norm_num
  · rw [show (2 * Real.pi * (2 : ℕ) / 6 : ℝ) = Real.pi - Real.pi / 3 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_three]
    norm_num
  · rw [show (2 * Real.pi * (3 : ℕ) / 6 : ℝ) = Real.pi by ring, Real.cos_pi]; norm_num
  · rw [show (2 * Real.pi * (4 : ℕ) / 6 : ℝ) = Real.pi / 3 + Real.pi by ring,
      Real.cos_add_pi, Real.cos_pi_div_three]
    norm_num
  · rw [show (2 * Real.pi * (5 : ℕ) / 6 : ℝ) = 2 * Real.pi - Real.pi / 3 by ring,
      Real.cos_two_pi_sub, Real.cos_pi_div_three]
    norm_num

private lemma multiset_map_fin6 {α : Type*} (f : Fin 6 → α) :
    (Finset.univ : Finset (Fin 6)).val.map f = {f 0, f 1, f 2, f 3, f 4, f 5} := by
  have h : (Finset.univ : Finset (Fin 6)).val = ({0, 1, 2, 3, 4, 5} : Multiset (Fin 6)) := by
    decide
  rw [h]; rfl

private lemma multiset_perm6 {α : Type*} (a b c d : α) :
    ({d, c, b, a, b, c} : Multiset α) = {a, b, b, c, c, d} := by
  simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]
  ac_rfl

/-- Complex eigenvalue multiset of `benzeneAdjMatrix ℂ`: `{-2, -1, -1, 1, 1, 2}`. -/
theorem roots_charpoly_benzeneAdjMatrix_complex :
    (benzeneAdjMatrix ℂ).charpoly.roots = {-2, -1, -1, 1, 1, 2} := by
  rw [benzeneAdjMatrix_eq_adjMatrix_cycleGraph6 ℂ,
    charpoly_adjMatrix_cycleGraph_complex 6 (by decide), roots_prod_X_sub_C, multiset_map_fin6]
  rcases two_cos_benzene_vals with ⟨h0, h1, h2, h3, h4, h5⟩
  change ({((2 * Real.cos (2 * Real.pi * (0 : ℕ) / 6) : ℝ) : ℂ),
    ((2 * Real.cos (2 * Real.pi * (1 : ℕ) / 6) : ℝ) : ℂ),
    ((2 * Real.cos (2 * Real.pi * (2 : ℕ) / 6) : ℝ) : ℂ),
    ((2 * Real.cos (2 * Real.pi * (3 : ℕ) / 6) : ℝ) : ℂ),
    ((2 * Real.cos (2 * Real.pi * (4 : ℕ) / 6) : ℝ) : ℂ),
    ((2 * Real.cos (2 * Real.pi * (5 : ℕ) / 6) : ℝ) : ℂ)} : Multiset ℂ) = _
  rw [h0, h1, h2, h3, h4, h5]
  push_cast
  exact multiset_perm6 (-2 : ℂ) (-1) 1 2

/-- Explicit real characteristic polynomial of `benzeneAdjMatrix ℝ`:
`(X + 2) (X + 1)^2 (X - 1)^2 (X - 2)`. -/
theorem charpoly_benzeneAdjMatrix_real :
    (benzeneAdjMatrix ℝ).charpoly =
      (Polynomial.X + Polynomial.C 2) * (Polynomial.X + Polynomial.C 1) ^ 2 *
        (Polynomial.X - Polynomial.C 1) ^ 2 * (Polynomial.X - Polynomial.C 2) := by
  have h : benzeneAdjMatrix ℝ = huckelMatrix (0 : ℝ) 1 (SimpleGraph.cycleGraph 6) := by
    rw [benzeneAdjMatrix_eq_adjMatrix_cycleGraph6, huckelMatrix_def]; simp
  rw [h, charpoly_huckelMatrix_cycleGraph_real 6 (by decide) 0 1, Fin.prod_univ_six]
  rcases two_cos_benzene_vals with ⟨h0, h1, h2, h3, h4, h5⟩
  change (Polynomial.X - Polynomial.C (0 + 1 * (2 * Real.cos (2 * Real.pi * (0 : ℕ) / 6)))) *
    (Polynomial.X - Polynomial.C (0 + 1 * (2 * Real.cos (2 * Real.pi * (1 : ℕ) / 6)))) *
    (Polynomial.X - Polynomial.C (0 + 1 * (2 * Real.cos (2 * Real.pi * (2 : ℕ) / 6)))) *
    (Polynomial.X - Polynomial.C (0 + 1 * (2 * Real.cos (2 * Real.pi * (3 : ℕ) / 6)))) *
    (Polynomial.X - Polynomial.C (0 + 1 * (2 * Real.cos (2 * Real.pi * (4 : ℕ) / 6)))) *
    (Polynomial.X - Polynomial.C (0 + 1 * (2 * Real.cos (2 * Real.pi * (5 : ℕ) / 6)))) = _
  rw [h0, h1, h2, h3, h4, h5]
  simp only [zero_add, one_mul, map_neg, sub_neg_eq_add]
  ring

/-- Real eigenvalue multiset of `benzeneAdjMatrix ℝ`: `{-2, -1, -1, 1, 1, 2}`. -/
theorem roots_charpoly_benzeneAdjMatrix_real :
    (benzeneAdjMatrix ℝ).charpoly.roots = {-2, -1, -1, 1, 1, 2} := by
  have h : benzeneAdjMatrix ℝ = huckelMatrix (0 : ℝ) 1 (SimpleGraph.cycleGraph 6) := by
    rw [benzeneAdjMatrix_eq_adjMatrix_cycleGraph6, huckelMatrix_def]; simp
  rw [h, roots_charpoly_huckelMatrix_cycleGraph_real 6 (by decide) 0 1, multiset_map_fin6]
  rcases two_cos_benzene_vals with ⟨h0, h1, h2, h3, h4, h5⟩
  change ({0 + 1 * (2 * Real.cos (2 * Real.pi * (0 : ℕ) / 6)),
    0 + 1 * (2 * Real.cos (2 * Real.pi * (1 : ℕ) / 6)),
    0 + 1 * (2 * Real.cos (2 * Real.pi * (2 : ℕ) / 6)),
    0 + 1 * (2 * Real.cos (2 * Real.pi * (3 : ℕ) / 6)),
    0 + 1 * (2 * Real.cos (2 * Real.pi * (4 : ℕ) / 6)),
    0 + 1 * (2 * Real.cos (2 * Real.pi * (5 : ℕ) / 6))} : Multiset ℝ) = _
  rw [h0, h1, h2, h3, h4, h5]
  norm_num
  exact multiset_perm6 (-2 : ℝ) (-1) 1 2

/-- Eigenvalues of the complex benzene Hückel matrix `H = α I + β M` (Eq. (22)). -/
theorem roots_charpoly_huckelMatrix_benzene_complex (α β : ℂ) :
    (huckelMatrix α β (SimpleGraph.cycleGraph 6)).charpoly.roots =
      {α - 2 * β, α - β, α - β, α + β, α + β, α + 2 * β} := by
  rw [roots_charpoly_huckelMatrix_cycleGraph_complex 6 (by decide) α β, multiset_map_fin6]
  rcases two_cos_benzene_vals with ⟨h0, h1, h2, h3, h4, h5⟩
  change ({α + β * ((2 * Real.cos (2 * Real.pi * (0 : ℕ) / 6) : ℝ) : ℂ),
    α + β * ((2 * Real.cos (2 * Real.pi * (1 : ℕ) / 6) : ℝ) : ℂ),
    α + β * ((2 * Real.cos (2 * Real.pi * (2 : ℕ) / 6) : ℝ) : ℂ),
    α + β * ((2 * Real.cos (2 * Real.pi * (3 : ℕ) / 6) : ℝ) : ℂ),
    α + β * ((2 * Real.cos (2 * Real.pi * (4 : ℕ) / 6) : ℝ) : ℂ),
    α + β * ((2 * Real.cos (2 * Real.pi * (5 : ℕ) / 6) : ℝ) : ℂ)} : Multiset ℂ) = _
  rw [h0, h1, h2, h3, h4, h5]
  push_cast
  have hc0 : α + β * 2 = α + 2 * β := by ring
  have hc1 : α + β * 1 = α + β := by ring
  have hc2 : α + β * (-1) = α - β := by ring
  have hc3 : α + β * (-2) = α - 2 * β := by ring
  rw [hc0, hc1, hc2, hc3]
  exact multiset_perm6 (α - 2 * β) (α - β) (α + β) (α + 2 * β)

/-- Eigenvalues of the real benzene Hückel matrix `H = α I + β M` (Eq. (22)). -/
theorem roots_charpoly_huckelMatrix_benzene_real (α β : ℝ) :
    (huckelMatrix α β (SimpleGraph.cycleGraph 6)).charpoly.roots =
      {α - 2 * β, α - β, α - β, α + β, α + β, α + 2 * β} := by
  rw [roots_charpoly_huckelMatrix_cycleGraph_real 6 (by decide) α β, multiset_map_fin6]
  rcases two_cos_benzene_vals with ⟨h0, h1, h2, h3, h4, h5⟩
  change ({α + β * (2 * Real.cos (2 * Real.pi * (0 : ℕ) / 6)),
    α + β * (2 * Real.cos (2 * Real.pi * (1 : ℕ) / 6)),
    α + β * (2 * Real.cos (2 * Real.pi * (2 : ℕ) / 6)),
    α + β * (2 * Real.cos (2 * Real.pi * (3 : ℕ) / 6)),
    α + β * (2 * Real.cos (2 * Real.pi * (4 : ℕ) / 6)),
    α + β * (2 * Real.cos (2 * Real.pi * (5 : ℕ) / 6))} : Multiset ℝ) = _
  rw [h0, h1, h2, h3, h4, h5]
  have hc0 : α + β * 2 = α + 2 * β := by ring
  have hc1 : α + β * 1 = α + β := by ring
  have hc2 : α + β * (-1) = α - β := by ring
  have hc3 : α + β * (-2) = α - 2 * β := by ring
  rw [hc0, hc1, hc2, hc3]
  exact multiset_perm6 (α - 2 * β) (α - β) (α + β) (α + 2 * β)

/-- Benzene ground state energy at `α = 0, β = -1` is `-8` (Section 5, `line 285`). -/
theorem groundStateEnergy_benzene :
    groundStateEnergy
      ((huckelMatrix (0 : ℝ) (-1) (SimpleGraph.cycleGraph 6)).charpoly.roots) 6 = -8 := by
  rw [roots_charpoly_huckelMatrix_benzene_real (0 : ℝ) (-1)]
  have hev : ({(0 : ℝ) - 2 * (-1), 0 - (-1), 0 - (-1), 0 + (-1), 0 + (-1), 0 + 2 * (-1)} :
      Multiset ℝ) = {-2, -1, -1, 1, 1, 2} := by
    norm_num
    simp only [← Multiset.singleton_add]
    ac_rfl
  rw [hev]
  change groundStateEnergy ({-2, -1, -1, 1, 1, 2} : Multiset ℝ) (2 * 3) = -8
  rw [groundStateEnergy_two_mul_of_card_neg (k := 3)]
  · norm_num [Multiset.filter_cons, Multiset.filter_singleton, Multiset.sum_cons]
  · norm_num [Multiset.filter_cons, Multiset.filter_singleton, Multiset.card_cons]

/-- Benzene ground state energy stated via `Matrix.IsHermitian.eigenvalues`. -/
theorem groundStateEnergy_benzene_hermitian :
    groundStateEnergy
      ((Finset.univ : Finset (Fin 6)).val.map
        (isHermitian_huckelMatrix (0 : ℝ) (-1) (SimpleGraph.cycleGraph 6)).eigenvalues) 6 = -8 := by
  rw [hermitian_eigenvalues_huckelMatrix_cycleGraph, groundStateEnergy_benzene]

end CycleSpectrum

/-! ### 5. General Even Cyclic Hydrocarbons and the `4p + 2` Rule -/

section FourPPlusTwoRule

/-- Standard Hückel orbital energy multiset (`α = 0, β = -1`) of the `n`-cycle graph:
`{-2 cos(2π k / n) | k ∈ Fin n}`. -/
noncomputable def cyclicHuckelEvals (n : ℕ) : Multiset ℝ :=
  (Finset.univ : Finset (Fin n)).val.map fun lam ↦ -2 * Real.cos (2 * Real.pi * lam.val / n)

/-- Definitional expansion of `cyclicHuckelEvals`. -/
theorem cyclicHuckelEvals_def (n : ℕ) :
    cyclicHuckelEvals n =
      (Finset.univ : Finset (Fin n)).val.map
        fun lam ↦ -2 * Real.cos (2 * Real.pi * lam.val / n) := by rfl

/-- For `n ≥ 3`, the root multiset of `huckelMatrix (0 : ℝ) (-1) (SimpleGraph.cycleGraph n)` equals
`cyclicHuckelEvals n`. -/
theorem roots_charpoly_huckelMatrix_cycleGraph_std (n : ℕ) [NeZero n] (hn : 3 ≤ n) :
    (huckelMatrix (0 : ℝ) (-1) (SimpleGraph.cycleGraph n)).charpoly.roots =
      cyclicHuckelEvals n := by
  rw [roots_charpoly_huckelMatrix_cycleGraph_real n hn (0 : ℝ) (-1), cyclicHuckelEvals_def]
  refine Multiset.map_congr rfl fun lam _ ↦ by ring

/-- For `n ≥ 3`, the Hermitian eigenvalue multiset of
`huckelMatrix (0 : ℝ) (-1) (SimpleGraph.cycleGraph n)` equals `cyclicHuckelEvals n`. -/
theorem hermitian_eigenvalues_cycleGraph_std (n : ℕ) [NeZero n] (hn : 3 ≤ n) :
    (Finset.univ : Finset (Fin n)).val.map
        (isHermitian_huckelMatrix (0 : ℝ) (-1) (SimpleGraph.cycleGraph n)).eigenvalues =
      cyclicHuckelEvals n := by
  rw [hermitian_eigenvalues_huckelMatrix_cycleGraph,
    roots_charpoly_huckelMatrix_cycleGraph_std n hn]

private lemma two_mul_cos_mul_sin_step (n k : ℕ) :
    2 * Real.cos (2 * Real.pi * (k + 1 : ℕ) / n) * Real.sin (Real.pi / n) =
      Real.sin ((2 * (k + 1 : ℕ) + 1 : ℝ) * Real.pi / n) -
        Real.sin ((2 * (k : ℕ) + 1 : ℝ) * Real.pi / n) := by
  have hA : (2 * (k + 1 : ℕ) + 1 : ℝ) * Real.pi / n =
      2 * Real.pi * (k + 1 : ℕ) / n + Real.pi / n := by push_cast; ring
  have hB : (2 * (k : ℕ) + 1 : ℝ) * Real.pi / n =
      2 * Real.pi * (k + 1 : ℕ) / n - Real.pi / n := by push_cast; ring
  rw [hA, hB, Real.sin_add, Real.sin_sub]
  ring

private lemma dirichlet_cos_sum (n m : ℕ) :
    (1 + 2 * ∑ k ∈ Finset.range m, Real.cos (2 * Real.pi * (k + 1 : ℕ) / n)) *
        Real.sin (Real.pi / n) =
      Real.sin ((2 * (m : ℝ) + 1) * Real.pi / n) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ← add_assoc, add_mul, ih, two_mul_cos_mul_sin_step n m]
    push_cast; ring

/-- For `n ≥ 3`, `sin(π / n) > 0`. -/
theorem four_p_plus_two_rule_sin_pos (n : ℕ) (hn : 3 ≤ n) :
    0 < Real.sin (Real.pi / n) :=
  Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos (Nat.cast_pos.mpr (by omega)))
    (div_lt_self Real.pi_pos (by exact_mod_cast (by omega : 1 < n)))

/-- For `n ≥ 3`, `0 < cos(π / n) < 1`. -/
theorem four_p_plus_two_rule_cos_bounds (n : ℕ) (hn : 3 ≤ n) :
    0 < Real.cos (Real.pi / n) ∧ Real.cos (Real.pi / n) < 1 := by
  have hpos : 0 < Real.pi / n := div_pos Real.pi_pos (Nat.cast_pos.mpr (by omega))
  have hlt : Real.pi / n < Real.pi / 2 :=
    div_lt_div_of_pos_left Real.pi_pos (by norm_num) (by exact_mod_cast (by omega : 2 < n))
  refine ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith, hlt⟩, ?_⟩
  rw [← Real.cos_zero]
  exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hpos.le, by linarith [Real.pi_pos]⟩ hpos

/-- For `n ≥ 3`, the `4p + 2` energy formula is strictly lower than the `4p` energy formula:
`-4 / sin(π / n) < -4 * cos(π / n) / sin(π / n)`. -/
theorem four_p_plus_two_rule_lt (n : ℕ) (hn : 3 ≤ n) :
    -4 / Real.sin (Real.pi / n) < -4 * Real.cos (Real.pi / n) / Real.sin (Real.pi / n) := by
  have hsin := four_p_plus_two_rule_sin_pos n hn
  have hcos := (four_p_plus_two_rule_cos_bounds n hn).2
  exact div_lt_div_of_pos_right (by linarith) hsin

private lemma cos_symm_cycle (n k : ℕ) (hk : k ≤ n) (hn : 0 < n) :
    Real.cos (2 * Real.pi * ((n - k : ℕ) : ℝ) / n) = Real.cos (2 * Real.pi * k / n) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have harg : 2 * Real.pi * ((n - k : ℕ) : ℝ) / n = 2 * Real.pi - 2 * Real.pi * k / n := by
    rw [Nat.cast_sub hk]; field_simp [hn0]
  rw [harg, Real.cos_two_pi_sub]

private lemma cos_cycle_pos_of_four_mul_lt {n k : ℕ} (hn : 0 < n) (hk : 4 * k < n) :
    0 < Real.cos (2 * Real.pi * k / n) := by
  refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
  · have : 0 ≤ 2 * Real.pi * k / n := by positivity
    linarith [Real.pi_pos]
  · have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [div_lt_div_iff₀ hn0 (by norm_num : (0 : ℝ) < 2)]
    have hk' : (4 * k : ℝ) < n := by exact_mod_cast hk
    nlinarith [Real.pi_pos]

private lemma cos_cycle_neg_of_between {n k : ℕ} (h1 : n < 4 * k) (h2 : 4 * k < 3 * n) :
    Real.cos (2 * Real.pi * k / n) < 0 := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have h1' : (n : ℝ) < 4 * k := by exact_mod_cast h1
  have h2' : (4 * k : ℝ) < 3 * n := by exact_mod_cast h2
  refine Real.cos_neg_of_pi_div_two_lt_of_lt ?_ ?_
  · rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) hn0]; nlinarith [Real.pi_pos]
  · rw [show Real.pi + Real.pi / 2 = 3 * Real.pi / 2 by ring,
      div_lt_div_iff₀ hn0 (by norm_num : (0 : ℝ) < 2)]
    nlinarith [Real.pi_pos]

private lemma cyclicHuckelEvals_neg_filter_sum {n m : ℕ} (hn : 0 < n) (hm : 2 * m + 1 < n)
    (hpred : ∀ i : Fin n, -2 * Real.cos (2 * Real.pi * i.val / n) < 0 ↔
      i.val ≤ m ∨ n - m ≤ i.val) :
    ((cyclicHuckelEvals n).filter (· < 0)).card = 2 * m + 1 ∧
      ((cyclicHuckelEvals n).filter (· < 0)).sum =
        -2 * (1 + 2 * ∑ k ∈ Finset.range m, Real.cos (2 * Real.pi * (k + 1 : ℕ) / n)) := by
  let f : Fin n → ℝ := fun i ↦ -2 * Real.cos (2 * Real.pi * i.val / n)
  let sNeg : Finset (Fin n) := Finset.univ.filter fun i ↦ i.val ≤ m ∨ n - m ≤ i.val
  have hfilt : (cyclicHuckelEvals n).filter (· < 0) = sNeg.val.map f := by
    rw [cyclicHuckelEvals_def, Multiset.filter_map]
    congr 1
    change (Finset.univ.filter fun i : Fin n ↦ f i < 0).val = sNeg.val
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, sNeg, f]
    exact hpred i
  let s0 : Finset (Fin n) := {⟨0, hn⟩}
  let sL : Finset (Fin n) := (Finset.range m).attach.image fun ⟨k, hk⟩ ↦
    ⟨k + 1, by have := Finset.mem_range.mp hk; omega⟩
  let sR : Finset (Fin n) := (Finset.range m).attach.image fun ⟨k, hk⟩ ↦
    ⟨n - (k + 1), by have := Finset.mem_range.mp hk; omega⟩
  have hdisj0L : Disjoint s0 sL := Finset.disjoint_left.mpr fun x hx0 hxL ↦ by
    simp only [s0, Finset.mem_singleton] at hx0
    simp only [sL, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hxL
    rcases hxL with ⟨k, _, rfl⟩
    have := congrArg Fin.val hx0; simp at this
  have hdisj0R : Disjoint s0 sR := Finset.disjoint_left.mpr fun x hx0 hxR ↦ by
    simp only [s0, Finset.mem_singleton] at hx0
    simp only [sR, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hxR
    rcases hxR with ⟨k, hk, rfl⟩
    have hk' := Finset.mem_range.mp hk
    have := congrArg Fin.val hx0; simp at this; omega
  have hdisjLR : Disjoint sL sR := Finset.disjoint_left.mpr fun x hxL hxR ↦ by
    simp only [sL, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hxL
    simp only [sR, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hxR
    rcases hxL with ⟨k₁, hk₁, rfl⟩
    rcases hxR with ⟨k₂, hk₂, hEq⟩
    have hk₁' := Finset.mem_range.mp hk₁
    have hk₂' := Finset.mem_range.mp hk₂
    have := congrArg Fin.val hEq; simp at this; omega
  have hsNeg_eq : sNeg = s0 ∪ (sL ∪ sR) := by
    ext x
    simp only [sNeg, s0, sL, sR, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_singleton, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro (hx | hx)
      · rcases eq_or_ne x.val 0 with h0 | h0
        · exact Or.inl (Fin.ext h0)
        · exact Or.inr (Or.inl ⟨x.val - 1, Finset.mem_range.mpr (by omega),
            Fin.ext (by dsimp only; omega)⟩)
      · exact Or.inr (Or.inr ⟨n - x.val - 1, Finset.mem_range.mpr (by omega),
          Fin.ext (by dsimp only; omega)⟩)
    · rintro (rfl | ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩)
      · exact Or.inl (Nat.zero_le m)
      · have := Finset.mem_range.mp hk; exact Or.inl (by dsimp only; omega)
      · have := Finset.mem_range.mp hk; exact Or.inr (by dsimp only; omega)
  have hinjL : Function.Injective (fun p : {k // k ∈ Finset.range m} ↦
      (⟨p.1 + 1, by have := Finset.mem_range.mp p.2; omega⟩ : Fin n)) := fun a b h ↦
    Subtype.ext (by simpa using congrArg Fin.val h)
  have hinjR : Function.Injective (fun p : {k // k ∈ Finset.range m} ↦
      (⟨n - (p.1 + 1), by have := Finset.mem_range.mp p.2; omega⟩ : Fin n)) := fun a b h ↦ by
    have ha := Finset.mem_range.mp a.2
    have hb := Finset.mem_range.mp b.2
    have hv := congrArg Fin.val h
    dsimp only at hv
    exact Subtype.ext (by omega)
  have hcardL : sL.card = m := by rw [Finset.card_image_of_injective _ hinjL]; simp
  have hcardR : sR.card = m := by rw [Finset.card_image_of_injective _ hinjR]; simp
  have hsumL : ∑ x ∈ sL, f x =
      ∑ k ∈ Finset.range m, -2 * Real.cos (2 * Real.pi * (k + 1 : ℕ) / n) := by
    rw [Finset.sum_image (fun a _ b _ h ↦ hinjL h)]
    exact Finset.sum_attach (Finset.range m)
      fun k ↦ -2 * Real.cos (2 * Real.pi * (k + 1 : ℕ) / n)
  have hsumR : ∑ x ∈ sR, f x =
      ∑ k ∈ Finset.range m, -2 * Real.cos (2 * Real.pi * (k + 1 : ℕ) / n) := by
    rw [Finset.sum_image (fun a _ b _ h ↦ hinjR h)]
    calc ∑ x ∈ (Finset.range m).attach,
            -2 * Real.cos (2 * Real.pi * ((n - (x.1 + 1) : ℕ) : ℝ) / n)
        = ∑ x ∈ (Finset.range m).attach,
            -2 * Real.cos (2 * Real.pi * (x.1 + 1 : ℕ) / n) := by
          refine Finset.sum_congr rfl fun ⟨k, hk⟩ _ ↦ ?_
          have hk' := Finset.mem_range.mp hk
          rw [cos_symm_cycle n (k + 1) (by omega) hn]
      _ = ∑ k ∈ Finset.range m, -2 * Real.cos (2 * Real.pi * (k + 1 : ℕ) / n) :=
          Finset.sum_attach (Finset.range m)
            fun k ↦ -2 * Real.cos (2 * Real.pi * (k + 1 : ℕ) / n)
  rw [hfilt, Multiset.card_map]
  change sNeg.card = 2 * m + 1 ∧ ∑ x ∈ sNeg, f x = _
  rw [hsNeg_eq, Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hdisj0L, hdisj0R⟩),
    Finset.card_union_of_disjoint hdisjLR, hcardL, hcardR,
    Finset.sum_union (Finset.disjoint_union_right.mpr ⟨hdisj0L, hdisj0R⟩),
    Finset.sum_union hdisjLR, hsumL, hsumR]
  refine ⟨by simp [s0]; omega, ?_⟩
  simp only [s0, Finset.sum_singleton, f, Nat.cast_zero, mul_zero, zero_div, Real.cos_zero,
    ← Finset.mul_sum]
  ring

/-- General ground state energy formula for `n ≡ 2 (mod 4)` cyclic hydrocarbons (`n ≥ 3`):
`E_n = -4 / sin(π / n)` (Eq. (24), second branch). -/
theorem groundStateEnergy_cyclic_mod_four_eq_two (n : ℕ) (hn : 3 ≤ n) (hmod : n % 4 = 2) :
    groundStateEnergy (cyclicHuckelEvals n) n = -4 / Real.sin (Real.pi / n) := by
  let p := n / 4
  have hnp : n = 4 * p + 2 := by omega
  have hpred : ∀ i : Fin n, -2 * Real.cos (2 * Real.pi * i.val / n) < 0 ↔
      i.val ≤ p ∨ n - p ≤ i.val := by
    intro i
    have hcos_pos : ∀ k : ℕ, k ≤ p → 0 < Real.cos (2 * Real.pi * k / n) := fun k hk ↦
      cos_cycle_pos_of_four_mul_lt (by omega) (by omega)
    constructor
    · intro hi
      by_contra hnot
      push Not at hnot
      linarith [cos_cycle_neg_of_between (n := n) (k := i.val) (by omega) (by omega)]
    · rintro (hi | hi)
      · linarith [hcos_pos i.val hi]
      · have hsymm := cos_symm_cycle n (n - i.val) (by omega) (by omega)
        rw [Nat.sub_sub_self (le_of_lt i.isLt)] at hsymm
        rw [hsymm]
        linarith [hcos_pos (n - i.val) (by omega)]
  have hdata := cyclicHuckelEvals_neg_filter_sum (n := n) (m := p) (by omega) (by omega) hpred
  have h2 : groundStateEnergy (cyclicHuckelEvals n) n =
      groundStateEnergy (cyclicHuckelEvals n) (2 * (2 * p + 1)) := by
    congr 1; omega
  rw [h2, groundStateEnergy_two_mul_of_card_neg _ hdata.1, hdata.2]
  have hsin := four_p_plus_two_rule_sin_pos n hn
  have hdir := dirichlet_cos_sum n p
  have hsin_half : Real.sin ((2 * (p : ℝ) + 1) * Real.pi / n) = 1 := by
    have harg : (2 * (p : ℝ) + 1) * Real.pi / n = Real.pi / 2 := by
      have hn' : (n : ℝ) = 4 * p + 2 := by exact_mod_cast hnp
      rw [hn']
      have hne : (4 * (p : ℝ) + 2) ≠ 0 := by positivity
      field_simp [hne]; ring
    rw [harg, Real.sin_pi_div_two]
  rw [hsin_half] at hdir
  rw [eq_div_iff hsin.ne']
  linarith

/-- General ground state energy formula for `n ≡ 0 (mod 4)` cyclic hydrocarbons (`n ≥ 3`):
`E_n = -4 cos(π / n) / sin(π / n)` (Eq. (24), first branch). -/
theorem groundStateEnergy_cyclic_mod_four_eq_zero (n : ℕ) (hn : 3 ≤ n) (hmod : n % 4 = 0) :
    groundStateEnergy (cyclicHuckelEvals n) n =
      -4 * Real.cos (Real.pi / n) / Real.sin (Real.pi / n) := by
  let p := n / 4
  have hp1 : 1 ≤ p := by omega
  have hnp : n = 4 * p := by omega
  have hpred : ∀ i : Fin n, -2 * Real.cos (2 * Real.pi * i.val / n) < 0 ↔
      i.val ≤ p - 1 ∨ n - (p - 1) ≤ i.val := by
    intro i
    have hcos_pos : ∀ k : ℕ, k ≤ p - 1 → 0 < Real.cos (2 * Real.pi * k / n) := fun k hk ↦
      cos_cycle_pos_of_four_mul_lt (by omega) (by omega)
    constructor
    · intro hi
      by_contra hnot
      push Not at hnot
      rcases eq_or_ne i.val p with hEq | hne1
      · have harg : 2 * Real.pi * i.val / n = Real.pi / 2 := by
          have hn' : (n : ℝ) = 4 * p := by exact_mod_cast hnp
          rw [hEq, hn']
          have hp0 : (p : ℝ) ≠ 0 := by positivity
          field_simp [hp0]; ring
        rw [harg, Real.cos_pi_div_two] at hi; linarith
      · rcases eq_or_ne i.val (3 * p) with hEq3 | hne3
        · have harg : 2 * Real.pi * i.val / n = Real.pi / 2 + Real.pi := by
            have hn' : (n : ℝ) = 4 * p := by exact_mod_cast hnp
            rw [hEq3, hn']
            have hp0 : (p : ℝ) ≠ 0 := by positivity
            push_cast; field_simp [hp0]; ring
          rw [harg, Real.cos_add_pi, Real.cos_pi_div_two] at hi; linarith
        · linarith [cos_cycle_neg_of_between (n := n) (k := i.val) (by omega) (by omega)]
    · rintro (hi | hi)
      · linarith [hcos_pos i.val hi]
      · have hsymm := cos_symm_cycle n (n - i.val) (by omega) (by omega)
        rw [Nat.sub_sub_self (le_of_lt i.isLt)] at hsymm
        rw [hsymm]
        linarith [hcos_pos (n - i.val) (by omega)]
  have hdata := cyclicHuckelEvals_neg_filter_sum (n := n) (m := p - 1) (by omega) (by omega) hpred
  have hle_card : 2 * p ≤ ((cyclicHuckelEvals n).filter (· ≤ 0)).card := by
    let f : Fin n → ℝ := fun i ↦ -2 * Real.cos (2 * Real.pi * i.val / n)
    let sNeg : Finset (Fin n) := Finset.univ.filter fun i ↦ f i < 0
    let sLe : Finset (Fin n) := Finset.univ.filter fun i ↦ f i ≤ 0
    have hsNeg_card : sNeg.card = 2 * (p - 1) + 1 := by
      have : (cyclicHuckelEvals n).filter (· < 0) = sNeg.val.map f := by
        rw [cyclicHuckelEvals_def, Multiset.filter_map]; rfl
      rw [this, Multiset.card_map] at hdata; exact hdata.1
    have hsLe_card : ((cyclicHuckelEvals n).filter (· ≤ 0)).card = sLe.card := by
      have : (cyclicHuckelEvals n).filter (· ≤ 0) = sLe.val.map f := by
        rw [cyclicHuckelEvals_def, Multiset.filter_map]; rfl
      rw [this, Multiset.card_map]; rfl
    let ip : Fin n := ⟨p, by omega⟩
    have hip_zero : f ip = 0 := by
      simp only [f, ip]
      have harg : 2 * Real.pi * p / n = Real.pi / 2 := by
        have hn' : (n : ℝ) = 4 * p := by exact_mod_cast hnp
        have hp0 : (p : ℝ) ≠ 0 := by positivity
        rw [hn']
        field_simp [hp0]
        ring
      rw [harg, Real.cos_pi_div_two]; ring
    have hsub : insert ip sNeg ⊆ sLe := fun x hx ↦ by
      simp only [Finset.mem_insert, sNeg, sLe, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rcases hx with rfl | hx
      · exact hip_zero.le
      · exact hx.le
    have hnotmem : ip ∉ sNeg := by simp [sNeg, hip_zero]
    rw [hsLe_card, show 2 * p = (insert ip sNeg).card by
      rw [Finset.card_insert_of_notMem hnotmem, hsNeg_card]; omega]
    exact Finset.card_le_card hsub
  have h2 : groundStateEnergy (cyclicHuckelEvals n) n =
      groundStateEnergy (cyclicHuckelEvals n) (2 * (2 * p)) := by congr 1; omega
  rw [h2, groundStateEnergy_eq_two_mul_sum_neg _ (2 * p) (by rw [hdata.1]; omega) hle_card, hdata.2]
  have hsin := four_p_plus_two_rule_sin_pos n hn
  have hdir := dirichlet_cos_sum n (p - 1)
  have hsin_eq : Real.sin ((2 * ((p - 1 : ℕ) : ℝ) + 1) * Real.pi / n) = Real.cos (Real.pi / n) := by
    have harg : (2 * ((p - 1 : ℕ) : ℝ) + 1) * Real.pi / n = Real.pi / 2 - Real.pi / n := by
      have hn' : (n : ℝ) = 4 * p := by exact_mod_cast hnp
      have hp0 : (p : ℝ) ≠ 0 := by positivity
      rw [Nat.cast_sub hp1, Nat.cast_one, hn']
      field_simp [hp0]
      ring
    rw [harg, Real.sin_pi_div_two_sub]
  rw [hsin_eq] at hdir
  rw [eq_div_iff hsin.ne']
  linarith

/-- Eq. (24) (`n ≡ 2 (mod 4)`) stated directly on the Hückel matrix eigenvalues of
`SimpleGraph.cycleGraph n`. -/
theorem groundStateEnergy_cyclic_huckel_mod_four_eq_two (n : ℕ) [NeZero n] (hn : 3 ≤ n)
    (hmod : n % 4 = 2) :
    groundStateEnergy
        ((huckelMatrix (0 : ℝ) (-1) (SimpleGraph.cycleGraph n)).charpoly.roots) n =
      -4 / Real.sin (Real.pi / n) := by
  rw [roots_charpoly_huckelMatrix_cycleGraph_std n hn]
  exact groundStateEnergy_cyclic_mod_four_eq_two n hn hmod

/-- Eq. (24) (`n ≡ 0 (mod 4)`) stated directly on the Hückel matrix eigenvalues of
`SimpleGraph.cycleGraph n`. -/
theorem groundStateEnergy_cyclic_huckel_mod_four_eq_zero (n : ℕ) [NeZero n] (hn : 3 ≤ n)
    (hmod : n % 4 = 0) :
    groundStateEnergy
        ((huckelMatrix (0 : ℝ) (-1) (SimpleGraph.cycleGraph n)).charpoly.roots) n =
      -4 * Real.cos (Real.pi / n) / Real.sin (Real.pi / n) := by
  rw [roots_charpoly_huckelMatrix_cycleGraph_std n hn]
  exact groundStateEnergy_cyclic_mod_four_eq_zero n hn hmod

/-- Concrete check of Eq. (24) at cyclobutadiene (`n = 4`): `E_4 = -4`. -/
theorem groundStateEnergy_cyclic_four :
    groundStateEnergy (cyclicHuckelEvals 4) 4 = -4 := by
  rw [groundStateEnergy_cyclic_mod_four_eq_zero 4 (by decide) (by decide)]
  norm_num [Real.cos_pi_div_four, Real.sin_pi_div_four]
  field_simp

/-- Concrete check of Eq. (24) at benzene (`n = 6`): `E_6 = -8`. -/
theorem groundStateEnergy_cyclic_six :
    groundStateEnergy (cyclicHuckelEvals 6) 6 = -8 := by
  rw [groundStateEnergy_cyclic_mod_four_eq_two 6 (by decide) (by decide)]
  norm_num [Real.sin_pi_div_six]

end FourPPlusTwoRule

end Papers.arxiv_2609_03292

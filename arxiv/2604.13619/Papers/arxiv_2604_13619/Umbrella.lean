module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darij Grinberg, "Compositions of
   $n$-homomorphisms", arXiv:2604.13619 (v1), https://arxiv.org/abs/2604.13619. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2604.13619/README.md.
-/

public import Papers.arxiv_2604_13619.Defs
public import Papers.arxiv_2604_13619.RecursionSymmetry
public import Papers.arxiv_2604_13619.Sums
public import Papers.arxiv_2604_13619.Composition
public import Papers.arxiv_2604_13619.Examples

/-!
# Compositions of $n$-Homomorphisms (`arXiv:2604.13619v1`)

Complete, `sorry`-free Lean 4 formalization of Darij Grinberg, *Compositions of
$n$-homomorphisms* (`arXiv:2604.13619v1`, dated 14 April 2026;
`nfrobe.tex`), verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) over `Mathlib`, `TauCeti`, and the paper-independent library
modules `PaperLib.GroupTheory.Perm.FullCycle` and
`PaperLib.LinearAlgebra.Matrix.FundamentalTraceIdentity`.

## Scope & Foundational Assumptions

- Every compiled definition, lemma, proposition, theorem, example, and remark in
  `nfrobe.tex` is formalized under standard Lean axioms (`propext`,
  `Classical.choice`, `Quot.sound`) with zero `sorry`s, zero `megatheorem` axioms, and zero
  unproven conjectures.
- All results hold for arbitrary unital associative rings $A$ (not assumed commutative) and
  arbitrary commutative rings $B, C$, with no invertibility assumption on $n!$.

## Main declarations

- `Papers.«arxiv-2604.13619».Defs`: `reflectionPerm7`, `reflectionPerm7_allCycles`, `IsCentral`,
  `evalCycle`, `permCycleProd`, `frobeniusMapOn`, `frobeniusMap`, `frobeniusMultilinearMap`,
  `frobeniusMapFinset`, `IsFrobeniusHom` (cycle convention and Definition `\label{def.1}`).
- `Papers.«arxiv-2604.13619».RecursionSymmetry`: `frobeniusMap_succ`, `frobeniusMapRec`,
  `frobeniusMap_iff_rec`, `frobeniusMapFinset_insert`, `frobeniusMap_two`, `frobeniusMap_three`,
  `isFrobeniusHom_zero_iff`, `isFrobeniusHom_one_iff`, `frobHomOneEquivNonUnitalRingHom`,
  `isFrobeniusHom_two_iff`, `frobeniusMap_comp_perm`, `frobeniusMap_fin_equiv`,
  `frobeniusMap_intFinset_equiv`, `frobeniusMap_eq_zero_of_le`, `IsFrobeniusHom.mono`
  (Propositions `\label{prop.2}`, `\label{prop.3}`, `\label{prop.3g}`, Lemma `\label{lem.5}`).
- `Papers.«arxiv-2604.13619».Sums`: `frobeniusMapOn_add`, `frobeniusMap_add`,
  `frobeniusMap_add_bipartition`, `frobeniusMapFinset_add`, `IsFrobeniusHom.add`,
  `IsFrobeniusHom.sum`, `isFrobeniusHom_sum_nonUnitalRingHom` (Lemma `\label{lem.0}`, Theorem
  `\label{thm.1}`, Remark 1).
- `Papers.«arxiv-2604.13619».Composition`: `frobeniusMapFinset_comp`, `frobeniusMapOn_comp`,
  `frobeniusMap_comp`, `frobeniusMap_comp_two`, `frobeniusMap_comp_three`,
  `IsFrobeniusHom.comp` (Theorem `\label{thm.4}`, $n = 3$ Example, Theorem `\label{thm.6}`).
- `Papers.«arxiv-2604.13619».Examples`: `isFrobeniusHom_matrixTrace`,
  `isFrobeniusHom_finMatrixTrace`, `not_isFrobeniusHom_pred_finMatrixTrace`,
  `not_exists_sum_nonUnitalRingHom_eq_finMatrixTrace`, `isFrobeniusHom_repTrace`,
  `IsAlgebraPseudocharacter`, `tensorLift`, `isFrobeniusHom_tensorLift_iff`,
  `isAlgebraPseudocharacter_tensorLift_iff`, `frobeniusMap_const_one`, `isFrobeniusHom_nsmul_id`,
  `not_isFrobeniusHom_nsmul_id_pred`, `not_isFrobeniusHom_neg_id` (Matrix trace example,
  pseudocharacter correspondence, representation traces, and degree sharpness).
- Defined in this umbrella module:
  - `Papers.«arxiv-2604.13619».frobeniusMap_nonUnitalRingHom_comp`,
    `Papers.«arxiv-2604.13619».isFrobeniusHom_nonUnitalRingHom_comp`,
    `Papers.«arxiv-2604.13619».isFrobeniusHom_sum_nonUnitalRingHom_comp`: Remark 1 proof that
    composing a sum of $n$ non-unital ring homomorphisms with an $m$-homomorphism yields an
    $(nm)$-homomorphism via Theorem `\label{thm.1}`.
  - `Papers.«arxiv-2604.13619».frobeniusHom_noncomm_sum_comp_witness`: concrete non-degenerate
    joint witness on the noncommutative matrix ring $M_2(\mathbb{Z})$.

## Source correspondence

All references are to `nfrobe.tex`:
- Cycle convention example on $[7]$ (lines 195–205): `Defs`.
- `\label{def.1}` and `\label{eq.darij1.1}` (lines 213–288): `Defs`, `RecursionSymmetry`.
- Low-degree examples, matrix trace, and pseudocharacter bridge (lines 290–335):
  `RecursionSymmetry`, `Examples`.
- `\label{thm.1}` (lines 348–353, proof lines 1120–1177): `Sums`.
- `\label{thm.6}` (lines 361–366, proof lines 1646–1736): `Composition`.
- `Remark` on representations and sums of ring homomorphisms (lines 376–393):
  `Sums`, `Examples`, and `isFrobeniusHom_sum_nonUnitalRingHom_comp` below.
- `\label{prop.2}` (lines 400–632): `RecursionSymmetry`.
- `\label{prop.3}` and `\label{prop.3g}` (lines 638–815): `RecursionSymmetry`.
- `\label{lem.5}` and `\label{lem.0}` (lines 821–1118): `RecursionSymmetry`, `Sums`.
- `\label{thm.4}` and $n = 3$ `Example` (lines 1213–1642): `Composition`.
-/

public section

namespace Papers.arxiv_2604_13619

section RemarkComposition

/-- Left-composing a central map `g : A →+ B` with a non-unital ring homomorphism `φ : B →ₙ+* C`
commutes with the `k`-Frobenius map for all `k ≥ 1`. -/
theorem frobeniusMap_nonUnitalRingHom_comp {A B C : Type*} [Ring A] [CommRing B] [CommRing C]
    (φ : B →ₙ+* C) (g : A →+ B) (hg : IsCentral g) {k : ℕ} (hk : 1 ≤ k) (a : Fin k → A) :
    frobeniusMap (φ.toAddMonoidHom.comp g) (hg.comp φ.toAddMonoidHom) k a =
      φ (frobeniusMap g hg k a) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
  clear hk
  induction m with
  | zero =>
    rw [frobeniusMap_one, frobeniusMap_one]
    rfl
  | succ m ih =>
    rw [frobeniusMap_succ (φ.toAddMonoidHom.comp g) (hg.comp φ.toAddMonoidHom) (m + 1) a,
      frobeniusMap_succ g hg (m + 1) a, ih (a ∘ Fin.castSucc)]
    simp only [AddMonoidHom.comp_apply, NonUnitalRingHom.coe_toAddMonoidHom, map_sub, map_mul,
      map_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ ih _

/-- Left-composing a Frobenius `m`-homomorphism `g : A →+ B` with a non-unital ring homomorphism
`φ : B →ₙ+* C` yields a Frobenius `m`-homomorphism. -/
theorem isFrobeniusHom_nonUnitalRingHom_comp {A B C : Type*} [Ring A] [CommRing B] [CommRing C]
    (φ : B →ₙ+* C) {g : A →+ B} {m : ℕ} (hg : IsFrobeniusHom g m) :
    IsFrobeniusHom (φ.toAddMonoidHom.comp g) m := by
  refine isFrobeniusHom_of_isCentral (hg.isCentral.comp φ.toAddMonoidHom) fun a ↦ ?_
  rw [frobeniusMap_nonUnitalRingHom_comp φ g hg.isCentral (Nat.succ_pos m) a,
    hg.frobeniusMap_succ_eq_zero a, map_zero]

/-- If `f : B →+ C` is a finite sum of `s.card` non-unital ring homomorphisms and `g : A →+ B`
is a Frobenius `m`-homomorphism, then `f.comp g` is a Frobenius `(s.card * m)`-homomorphism. -/
theorem isFrobeniusHom_sum_nonUnitalRingHom_comp {A B C ι : Type*}
    [Ring A] [CommRing B] [CommRing C] (s : Finset ι) (φ : ι → B →ₙ+* C)
    {g : A →+ B} {m : ℕ} (hg : IsFrobeniusHom g m) :
    IsFrobeniusHom ((∑ i ∈ s, (φ i).toAddMonoidHom).comp g) (s.card * m) := by
  have hcomp : (∑ i ∈ s, (φ i).toAddMonoidHom).comp g =
      ∑ i ∈ s, (φ i).toAddMonoidHom.comp g := by
    ext a
    simp
  rw [hcomp]
  have hsum := IsFrobeniusHom.sum s
    (φ := fun i ↦ (φ i).toAddMonoidHom.comp g) (d := fun _ ↦ m)
    fun i _ ↦ isFrobeniusHom_nonUnitalRingHom_comp (φ i) hg
  simpa [Finset.sum_const, smul_eq_mul] using hsum

end RemarkComposition

/-- Non-degenerate intended-domain witness combining the noncommutative matrix trace
`tr := Matrix.traceAddMonoidHom (Fin 2) ℤ` on `M₂(ℤ)` with `s3 := (3 : ℕ) • AddMonoidHom.id ℤ`:
1. `tr` is a Frobenius `2`-homomorphism that is not a `1`-homomorphism.
2. `tr` cannot be written as any finite sum of non-unital ring homomorphisms `M₂(ℤ) →ₙ+* ℤ`.
3. `tensorLift tr : ℤ ⊗[ℤ] M₂(ℤ) →ₗ[ℤ] ℤ` is a degree-`2` algebra pseudocharacter.
4. `tr + tr` is a Frobenius `4`-homomorphism on `M₂(ℤ)`.
5. `s3.comp tr` is a Frobenius `6`-homomorphism on `M₂(ℤ)` that is not a `5`-homomorphism. -/
theorem frobeniusHom_noncomm_sum_comp_witness :
    let tr := Matrix.traceAddMonoidHom (Fin 2) ℤ
    let s3 := (3 : ℕ) • AddMonoidHom.id ℤ
    IsFrobeniusHom tr 2 ∧
      ¬ IsFrobeniusHom tr 1 ∧
      (¬ ∃ (k : ℕ) (φ : Fin k → Matrix (Fin 2) (Fin 2) ℤ →ₙ+* ℤ),
        tr = ∑ i, (φ i).toAddMonoidHom) ∧
      IsAlgebraPseudocharacter (tensorLift tr) 2 ∧
      IsFrobeniusHom (tr + tr) 4 ∧
      IsFrobeniusHom (s3.comp tr) 6 ∧
      ¬ IsFrobeniusHom (s3.comp tr) 5 := by
  intro tr s3
  have htr2 : IsFrobeniusHom tr 2 := isFrobeniusHom_finMatrixTrace 2 ℤ
  have htr1 : ¬ IsFrobeniusHom tr 1 := not_isFrobeniusHom_pred_finMatrixTrace 1 ℤ
  have hnosum : ¬ ∃ (k : ℕ) (φ : Fin k → Matrix (Fin 2) (Fin 2) ℤ →ₙ+* ℤ),
      tr = ∑ i, (φ i).toAddMonoidHom :=
    not_exists_sum_nonUnitalRingHom_eq_finMatrixTrace 0 ℤ
  have hpseudo : IsAlgebraPseudocharacter (tensorLift tr) 2 :=
    (isAlgebraPseudocharacter_tensorLift_iff tr 2).mpr htr2
  have hs3 : IsFrobeniusHom s3 3 := isFrobeniusHom_nsmul_id ℤ 3
  have hsum : IsFrobeniusHom (tr + tr) 4 := htr2.add htr2
  have hcomp : IsFrobeniusHom (s3.comp tr) 6 := hs3.comp htr2
  have hnot5 : ¬ IsFrobeniusHom (s3.comp tr) 5 := by
    intro h5
    have h0 := h5.frobeniusMap_succ_eq_zero (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℤ))
    rw [frobeniusMap_const_one] at h0
    have hval : (s3.comp tr) (1 : Matrix (Fin 2) (Fin 2) ℤ) = 6 := by
      simp [s3, tr]
    rw [hval] at h0
    have hne : (∏ j ∈ Finset.range 6, ((6 : ℤ) - (j : ℤ))) ≠ 0 := by decide
    exact hne h0
  exact ⟨htr2, htr1, hnosum, hpseudo, hsum, hcomp, hnot5⟩

end Papers.arxiv_2604_13619

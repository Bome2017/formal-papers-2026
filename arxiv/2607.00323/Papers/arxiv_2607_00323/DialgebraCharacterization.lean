module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiarou Jin, Yanyong Hong, "Solvability and
   nilpotency of transposed Novikov-Poisson algebras", arXiv:2607.00323,
   https://arxiv.org/abs/2607.00323. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_00323/README.md.
-/

public import Papers.arxiv_2607_00323.Dialgebra

import Mathlib.LinearAlgebra.Basis.Flag
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Dialgebra Series Transport, Underlying Parts, and Nilpotency Characterizations

Morphisms, underlying associative/Novikov part bridges, and Proposition 2.2 characterizations of
finite-dimensional nilpotent dialgebras for *Solvability and nilpotency of transposed
Novikov-Poisson algebras* (`arXiv:2607.00323`,
`Jin-Hong-3-7-1-Final.tex`):

1. **Morphism transport and underlying parts**:
   - Transport of `mulSubmodule`, `lowerPower`, `rightPower`, `leftPower`, and `derivedSeries`
     along dialgebra morphisms, and preservation of `IsNilpotent`, `IsRightNilpotent`,
     `IsLeftNilpotent`, and `IsSolvable` under surjective dialgebra morphisms.
   - Reduction bridges from dialgebra nilpotency, right nilpotency, left nilpotency, and
     solvability to `NonAssocAlgebra.IsNilpotent`, `IsRightNilpotent`, `IsLeftNilpotent`, and
     `IsSolvable` on `AssocPart R P` and `NovikovPart R P`.
2. **Proposition 2.2**:
   - `HasNilpotentIdealFlag`, `HasStrictlyUpperTriangularOps`, and the four-way equivalence
     `dialgebra_nil_tfae` for finite-dimensional dialgebras over an arbitrary field `K` (handling
     `finrank K P = 0` alongside all positive dimensions).

## Main declarations

- `Papers.arxiv_2607_00323.Dialgebra.mulSubmodule_map_hom`,
  `Papers.arxiv_2607_00323.Dialgebra.lowerPower_map_hom`,
  `Papers.arxiv_2607_00323.Dialgebra.rightPower_map_hom`,
  `Papers.arxiv_2607_00323.Dialgebra.leftPower_map_hom`,
  `Papers.arxiv_2607_00323.Dialgebra.derivedSeries_map_hom`
- `Papers.arxiv_2607_00323.Dialgebra.IsNilpotent.map_surjective`,
  `Papers.arxiv_2607_00323.Dialgebra.IsRightNilpotent.map_surjective`,
  `Papers.arxiv_2607_00323.Dialgebra.IsLeftNilpotent.map_surjective`,
  `Papers.arxiv_2607_00323.Dialgebra.IsSolvable.map_surjective`
- `Papers.arxiv_2607_00323.Dialgebra.IsNilpotent.toAssocPart`,
  `Papers.arxiv_2607_00323.Dialgebra.IsNilpotent.toNovikovPart`,
  `Papers.arxiv_2607_00323.Dialgebra.IsRightNilpotent.toNovikovPart`,
  `Papers.arxiv_2607_00323.Dialgebra.IsLeftNilpotent.toNovikovPart`,
  `Papers.arxiv_2607_00323.Dialgebra.IsSolvable.toAssocPart`,
  `Papers.arxiv_2607_00323.Dialgebra.IsSolvable.toNovikovPart`
- `Papers.arxiv_2607_00323.Dialgebra.HasNilpotentIdealFlag`,
  `Papers.arxiv_2607_00323.Dialgebra.HasStrictlyUpperTriangularOps`,
  `Papers.arxiv_2607_00323.Dialgebra.dialgebra_nil_tfae`

## Source correspondence

- `Jin-Hong-3-7-1-Final.tex` (compiled body, Section 2):
  - Proposition 2.2: `dialgebra_nil_tfae`.

## Formalization Notes

None for the declarations in this module.
-/

@[expose] public section

namespace Papers.arxiv_2607_00323

namespace Dialgebra

section TransportAndParts
variable (R P : Type*) [CommRing R] [AddCommGroup P] [Module R P] [Dialgebra R P]

theorem mulSubmodule_map_hom {Q : Type*} [AddCommGroup Q] [Module R Q] [Dialgebra R Q]
    (f : Hom R P Q) (I J : Submodule R P) :
    (mulSubmodule R I J).map f.toLinearMap =
      mulSubmodule R (I.map f.toLinearMap) (J.map f.toLinearMap) := by
  rw [mulSubmodule_eq_dotSubmodule_sup_circSubmodule,
    mulSubmodule_eq_dotSubmodule_sup_circSubmodule, Submodule.map_sup,
    dotSubmodule_def, dotSubmodule_def, circSubmodule_def, circSubmodule_def,
    Submodule.map_span, Submodule.map_span]
  congr 1
  · congr 1; ext q
    simp only [Set.mem_image, Set.mem_ofPred_eq, Submodule.mem_map]
    exact ⟨fun ⟨_, ⟨x, hx, y, hy, rfl⟩, h⟩ ↦
        ⟨f x, ⟨x, hx, rfl⟩, f y, ⟨y, hy, rfl⟩, h ▸ f.map_dot x y⟩,
      fun ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, h⟩ ↦
        ⟨x ⋆[R] y, ⟨x, hx, y, hy, rfl⟩, h ▸ f.map_dot x y⟩⟩
  · congr 1; ext q
    simp only [Set.mem_image, Set.mem_ofPred_eq, Submodule.mem_map]
    exact ⟨fun ⟨_, ⟨x, hx, y, hy, rfl⟩, h⟩ ↦
        ⟨f x, ⟨x, hx, rfl⟩, f y, ⟨y, hy, rfl⟩, h ▸ f.map_circ x y⟩,
      fun ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, h⟩ ↦
        ⟨x ⋄[R] y, ⟨x, hx, y, hy, rfl⟩, h ▸ f.map_circ x y⟩⟩

theorem lowerPower_map_hom {Q : Type*} [AddCommGroup Q] [Module R Q] [Dialgebra R Q]
    (f : Hom R P Q) (A : Submodule R P) (k : ℕ) :
    (lowerPower R P A k).map f.toLinearMap = lowerPower R Q (A.map f.toLinearMap) k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | k
    · simp [lowerPower_zero]
    · simp [lowerPower_one]
    · rw [lowerPower_eq_iSup R P A (by omega), lowerPower_eq_iSup R Q (A.map f.toLinearMap)
        (by omega), Submodule.map_iSup]
      refine iSup_congr fun i ↦ ?_; rw [Submodule.map_iSup]
      refine iSup_congr fun hi ↦ ?_; simp only [Finset.mem_Ico] at hi
      rw [mulSubmodule_map_hom, ih i (by omega), ih (k + 2 - i) (by omega)]

theorem rightPower_map_hom {Q : Type*} [AddCommGroup Q] [Module R Q] [Dialgebra R Q]
    (f : Hom R P Q) (A : Submodule R P) (k : ℕ) :
    (rightPower R P A k).map f.toLinearMap = rightPower R Q (A.map f.toLinearMap) k := by
  rcases k with _ | _ | k
  · simp [rightPower_zero]
  · simp [rightPower_one]
  · induction k with
    | zero => simp [rightPower_succ, mulSubmodule_map_hom]
    | succ k ih =>
      rw [rightPower_succ R P A (by omega), rightPower_succ R Q _ (by omega),
        mulSubmodule_map_hom, ih]

theorem leftPower_map_hom {Q : Type*} [AddCommGroup Q] [Module R Q] [Dialgebra R Q]
    (f : Hom R P Q) (A : Submodule R P) (k : ℕ) :
    (leftPower R P A k).map f.toLinearMap = leftPower R Q (A.map f.toLinearMap) k := by
  rcases k with _ | _ | k
  · simp [leftPower_zero]
  · simp [leftPower_one]
  · induction k with
    | zero => simp [leftPower_succ, mulSubmodule_map_hom]
    | succ k ih =>
      rw [leftPower_succ R P A (by omega), leftPower_succ R Q _ (by omega),
        mulSubmodule_map_hom, ih]

theorem derivedSeries_map_hom {Q : Type*} [AddCommGroup Q] [Module R Q] [Dialgebra R Q]
    (f : Hom R P Q) (A : Submodule R P) (m : ℕ) :
    (derivedSeries R P A m).map f.toLinearMap = derivedSeries R Q (A.map f.toLinearMap) m := by
  induction m with
  | zero => simp [derivedSeries_zero]
  | succ m ih => rw [derivedSeries_succ, derivedSeries_succ, mulSubmodule_map_hom, ih]

variable {R P} in
theorem IsNilpotent.map_surjective {Q : Type*} [AddCommGroup Q] [Module R Q] [Dialgebra R Q]
    {f : Hom R P Q} (hf : Function.Surjective f) (h : IsNilpotent R P ⊤) :
    IsNilpotent R Q ⊤ := by
  rcases h with ⟨k, hk, hbot⟩
  have htop : (⊤ : Submodule R P).map f.toLinearMap = ⊤ := by
    rw [Submodule.map_top]; exact LinearMap.range_eq_top.mpr hf
  refine ⟨k, hk, ?_⟩
  rw [← htop, ← lowerPower_map_hom R P f ⊤ k, hbot, Submodule.map_bot]

variable {R P} in
theorem IsRightNilpotent.map_surjective {Q : Type*} [AddCommGroup Q] [Module R Q] [Dialgebra R Q]
    {f : Hom R P Q} (hf : Function.Surjective f) (h : IsRightNilpotent R P ⊤) :
    IsRightNilpotent R Q ⊤ := by
  rcases h with ⟨k, hk, hbot⟩
  have htop : (⊤ : Submodule R P).map f.toLinearMap = ⊤ := by
    rw [Submodule.map_top]; exact LinearMap.range_eq_top.mpr hf
  refine ⟨k, hk, ?_⟩
  rw [← htop, ← rightPower_map_hom R P f ⊤ k, hbot, Submodule.map_bot]

variable {R P} in
theorem IsLeftNilpotent.map_surjective {Q : Type*} [AddCommGroup Q] [Module R Q] [Dialgebra R Q]
    {f : Hom R P Q} (hf : Function.Surjective f) (h : IsLeftNilpotent R P ⊤) :
    IsLeftNilpotent R Q ⊤ := by
  rcases h with ⟨k, hk, hbot⟩
  have htop : (⊤ : Submodule R P).map f.toLinearMap = ⊤ := by
    rw [Submodule.map_top]; exact LinearMap.range_eq_top.mpr hf
  refine ⟨k, hk, ?_⟩
  rw [← htop, ← leftPower_map_hom R P f ⊤ k, hbot, Submodule.map_bot]

variable {R P} in
theorem IsSolvable.map_surjective {Q : Type*} [AddCommGroup Q] [Module R Q] [Dialgebra R Q]
    {f : Hom R P Q} (hf : Function.Surjective f) (h : IsSolvable R P ⊤) :
    IsSolvable R Q ⊤ := by
  rcases h with ⟨m, hm⟩
  have htop : (⊤ : Submodule R P).map f.toLinearMap = ⊤ := by
    rw [Submodule.map_top]; exact LinearMap.range_eq_top.mpr hf
  refine ⟨m, ?_⟩
  rw [← htop, ← derivedSeries_map_hom R P f ⊤ m, hm, Submodule.map_bot]

omit [Dialgebra R P] in
private theorem map_symm_map_le {Q : Type*} [AddCommGroup Q] [Module R Q]
    (e : P ≃ₗ[R] Q) (A : Submodule R P) :
    (A.map e.toLinearMap).map e.symm.toLinearMap ≤ A := by
  intro x hx
  rcases Submodule.mem_map.mp hx with ⟨y, hy, rfl⟩
  rcases Submodule.mem_map.mp hy with ⟨z, hz, rfl⟩
  simpa using hz

omit [Dialgebra R P] in
private theorem eq_bot_of_map_symm_eq_bot {Q : Type*} [AddCommGroup Q] [Module R Q]
    (e : P ≃ₗ[R] Q) {S : Submodule R Q} (h : S.map e.symm.toLinearMap = ⊥) : S = ⊥ := by
  rw [eq_bot_iff]; intro q hq
  have hm : e.symm q ∈ S.map e.symm.toLinearMap := Submodule.mem_map.mpr ⟨q, hq, rfl⟩
  rw [h, Submodule.mem_bot] at hm
  exact e.symm.injective (by simp [hm])

private theorem subLowerPower_assocPart_le_lowerPower (A : Submodule R P) (k : ℕ) :
    (NonAssocAlgebra.subLowerPower R (A.map (toAssocPart R P).toLinearMap) k).map
      (toAssocPart R P).symm.toLinearMap ≤ lowerPower R P A k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | k
    · rw [NonAssocAlgebra.subLowerPower_zero, lowerPower_zero]
      exact map_symm_map_le R P (toAssocPart R P) A
    · rw [NonAssocAlgebra.subLowerPower_one, lowerPower_one]
      exact map_symm_map_le R P (toAssocPart R P) A
    · rw [NonAssocAlgebra.subLowerPower_eq_iSup R _ (by omega), lowerPower_eq_iSup R P A
        (by omega), Submodule.map_iSup]
      refine iSup_le fun i ↦ ?_; rw [Submodule.map_iSup]
      refine iSup_le fun hi ↦ ?_; have hi' := Finset.mem_Ico.mp hi
      refine le_trans ?_ (le_iSup₂ (f := fun j _ ↦
        mulSubmodule R (lowerPower R P A j) (lowerPower R P A (k + 2 - j))) i hi)
      rw [Submodule.map_le_iff_le_comap, NonAssocAlgebra.mulSubmodule_le_iff]
      intro u hu v hv
      have hu' : (toAssocPart R P).symm u ∈ lowerPower R P A i :=
        ih i (by omega) (Submodule.mem_map.mpr ⟨u, hu, rfl⟩)
      have hv' : (toAssocPart R P).symm v ∈ lowerPower R P A (k + 2 - i) :=
        ih (k + 2 - i) (by omega) (Submodule.mem_map.mpr ⟨v, hv, rfl⟩)
      exact dotMul_mem_mulSubmodule hu' hv'

private theorem subLowerPower_novikovPart_le_lowerPower (A : Submodule R P) (k : ℕ) :
    (NonAssocAlgebra.subLowerPower R (A.map (toNovikovPart R P).toLinearMap) k).map
      (toNovikovPart R P).symm.toLinearMap ≤ lowerPower R P A k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | k
    · rw [NonAssocAlgebra.subLowerPower_zero, lowerPower_zero]
      exact map_symm_map_le R P (toNovikovPart R P) A
    · rw [NonAssocAlgebra.subLowerPower_one, lowerPower_one]
      exact map_symm_map_le R P (toNovikovPart R P) A
    · rw [NonAssocAlgebra.subLowerPower_eq_iSup R _ (by omega), lowerPower_eq_iSup R P A
        (by omega), Submodule.map_iSup]
      refine iSup_le fun i ↦ ?_; rw [Submodule.map_iSup]
      refine iSup_le fun hi ↦ ?_; have hi' := Finset.mem_Ico.mp hi
      refine le_trans ?_ (le_iSup₂ (f := fun j _ ↦
        mulSubmodule R (lowerPower R P A j) (lowerPower R P A (k + 2 - j))) i hi)
      rw [Submodule.map_le_iff_le_comap, NonAssocAlgebra.mulSubmodule_le_iff]
      intro u hu v hv
      have hu' : (toNovikovPart R P).symm u ∈ lowerPower R P A i :=
        ih i (by omega) (Submodule.mem_map.mpr ⟨u, hu, rfl⟩)
      have hv' : (toNovikovPart R P).symm v ∈ lowerPower R P A (k + 2 - i) :=
        ih (k + 2 - i) (by omega) (Submodule.mem_map.mpr ⟨v, hv, rfl⟩)
      exact circMul_mem_mulSubmodule hu' hv'

private theorem subRightPower_novikovPart_le_rightPower (A : Submodule R P) (k : ℕ) :
    (NonAssocAlgebra.subRightPower R (A.map (toNovikovPart R P).toLinearMap) k).map
      (toNovikovPart R P).symm.toLinearMap ≤ rightPower R P A k := by
  rcases k with _ | _ | k
  · rw [NonAssocAlgebra.subRightPower_zero, rightPower_zero]
    exact map_symm_map_le R P (toNovikovPart R P) A
  · rw [NonAssocAlgebra.subRightPower_one, rightPower_one]
    exact map_symm_map_le R P (toNovikovPart R P) A
  · induction k with
    | zero =>
      rw [NonAssocAlgebra.subRightPower_succ R _ le_rfl, NonAssocAlgebra.subRightPower_one,
        rightPower_succ R P A le_rfl, rightPower_one, Submodule.map_le_iff_le_comap,
        NonAssocAlgebra.mulSubmodule_le_iff]
      intro u hu v hv
      rcases Submodule.mem_map.mp hu with ⟨x, hx, rfl⟩
      rcases Submodule.mem_map.mp hv with ⟨y, hy, rfl⟩
      exact circMul_mem_mulSubmodule hx hy
    | succ k ih =>
      rw [NonAssocAlgebra.subRightPower_succ R _ (by omega), rightPower_succ R P A (by omega),
        Submodule.map_le_iff_le_comap, NonAssocAlgebra.mulSubmodule_le_iff]
      intro u hu v hv
      rcases Submodule.mem_map.mp hv with ⟨y, hy, rfl⟩
      exact circMul_mem_mulSubmodule (ih (Submodule.mem_map.mpr ⟨u, hu, rfl⟩)) hy

private theorem subLeftPower_novikovPart_le_leftPower (A : Submodule R P) (k : ℕ) :
    (NonAssocAlgebra.subLeftPower R (A.map (toNovikovPart R P).toLinearMap) k).map
      (toNovikovPart R P).symm.toLinearMap ≤ leftPower R P A k := by
  rcases k with _ | _ | k
  · rw [NonAssocAlgebra.subLeftPower_zero, leftPower_zero]
    exact map_symm_map_le R P (toNovikovPart R P) A
  · rw [NonAssocAlgebra.subLeftPower_one, leftPower_one]
    exact map_symm_map_le R P (toNovikovPart R P) A
  · induction k with
    | zero =>
      rw [NonAssocAlgebra.subLeftPower_succ R _ le_rfl, NonAssocAlgebra.subLeftPower_one,
        leftPower_succ R P A le_rfl, leftPower_one, Submodule.map_le_iff_le_comap,
        NonAssocAlgebra.mulSubmodule_le_iff]
      intro u hu v hv
      rcases Submodule.mem_map.mp hu with ⟨x, hx, rfl⟩
      rcases Submodule.mem_map.mp hv with ⟨y, hy, rfl⟩
      exact circMul_mem_mulSubmodule hx hy
    | succ k ih =>
      rw [NonAssocAlgebra.subLeftPower_succ R _ (by omega), leftPower_succ R P A (by omega),
        Submodule.map_le_iff_le_comap, NonAssocAlgebra.mulSubmodule_le_iff]
      intro u hu v hv
      rcases Submodule.mem_map.mp hu with ⟨x, hx, rfl⟩
      exact circMul_mem_mulSubmodule hx (ih (Submodule.mem_map.mpr ⟨v, hv, rfl⟩))

private theorem subDerivedSeries_assocPart_le_derivedSeries (A : Submodule R P) (m : ℕ) :
    (NonAssocAlgebra.subDerivedSeries R (A.map (toAssocPart R P).toLinearMap) m).map
      (toAssocPart R P).symm.toLinearMap ≤ derivedSeries R P A m := by
  induction m with
  | zero =>
    rw [NonAssocAlgebra.subDerivedSeries_zero, derivedSeries_zero]
    exact map_symm_map_le R P (toAssocPart R P) A
  | succ m ih =>
    rw [NonAssocAlgebra.subDerivedSeries_succ, derivedSeries_succ,
      Submodule.map_le_iff_le_comap, NonAssocAlgebra.mulSubmodule_le_iff]
    intro u hu v hv
    exact dotMul_mem_mulSubmodule (ih (Submodule.mem_map.mpr ⟨u, hu, rfl⟩))
      (ih (Submodule.mem_map.mpr ⟨v, hv, rfl⟩))

private theorem subDerivedSeries_novikovPart_le_derivedSeries (A : Submodule R P) (m : ℕ) :
    (NonAssocAlgebra.subDerivedSeries R (A.map (toNovikovPart R P).toLinearMap) m).map
      (toNovikovPart R P).symm.toLinearMap ≤ derivedSeries R P A m := by
  induction m with
  | zero =>
    rw [NonAssocAlgebra.subDerivedSeries_zero, derivedSeries_zero]
    exact map_symm_map_le R P (toNovikovPart R P) A
  | succ m ih =>
    rw [NonAssocAlgebra.subDerivedSeries_succ, derivedSeries_succ,
      Submodule.map_le_iff_le_comap, NonAssocAlgebra.mulSubmodule_le_iff]
    intro u hu v hv
    exact circMul_mem_mulSubmodule (ih (Submodule.mem_map.mpr ⟨u, hu, rfl⟩))
      (ih (Submodule.mem_map.mpr ⟨v, hv, rfl⟩))

theorem subLowerPower_assocPart_eq_bot_of_lowerPower {A : Submodule R P} {k : ℕ}
    (hk : lowerPower R P A k = ⊥) :
    NonAssocAlgebra.subLowerPower R (A.map (toAssocPart R P).toLinearMap) k = ⊥ :=
  eq_bot_of_map_symm_eq_bot R P (toAssocPart R P)
    (le_bot_iff.mp (hk ▸ subLowerPower_assocPart_le_lowerPower R P A k))

theorem subLowerPower_novikovPart_eq_bot_of_lowerPower {A : Submodule R P} {k : ℕ}
    (hk : lowerPower R P A k = ⊥) :
    NonAssocAlgebra.subLowerPower R (A.map (toNovikovPart R P).toLinearMap) k = ⊥ :=
  eq_bot_of_map_symm_eq_bot R P (toNovikovPart R P)
    (le_bot_iff.mp (hk ▸ subLowerPower_novikovPart_le_lowerPower R P A k))

theorem subRightPower_novikovPart_eq_bot_of_rightPower {A : Submodule R P} {k : ℕ}
    (hk : rightPower R P A k = ⊥) :
    NonAssocAlgebra.subRightPower R (A.map (toNovikovPart R P).toLinearMap) k = ⊥ :=
  eq_bot_of_map_symm_eq_bot R P (toNovikovPart R P)
    (le_bot_iff.mp (hk ▸ subRightPower_novikovPart_le_rightPower R P A k))

theorem subLeftPower_novikovPart_eq_bot_of_leftPower {A : Submodule R P} {k : ℕ}
    (hk : leftPower R P A k = ⊥) :
    NonAssocAlgebra.subLeftPower R (A.map (toNovikovPart R P).toLinearMap) k = ⊥ :=
  eq_bot_of_map_symm_eq_bot R P (toNovikovPart R P)
    (le_bot_iff.mp (hk ▸ subLeftPower_novikovPart_le_leftPower R P A k))

variable {R P} in
theorem IsNilpotent.toAssocPart (h : IsNilpotent R P ⊤) :
    NonAssocAlgebra.IsNilpotent R (AssocPart R P) := by
  rcases h with ⟨k, hk, hbot⟩
  refine ⟨k, hk, ?_⟩
  rw [← NonAssocAlgebra.subLowerPower_top R hk]
  have htop : (⊤ : Submodule R P).map (Dialgebra.toAssocPart R P).toLinearMap = ⊤ :=
    Submodule.map_top _ |>.trans (LinearEquiv.range (Dialgebra.toAssocPart R P))
  rw [← htop]
  exact subLowerPower_assocPart_eq_bot_of_lowerPower R P hbot

variable {R P} in
theorem IsNilpotent.toNovikovPart (h : IsNilpotent R P ⊤) :
    NonAssocAlgebra.IsNilpotent R (NovikovPart R P) := by
  rcases h with ⟨k, hk, hbot⟩
  refine ⟨k, hk, ?_⟩
  rw [← NonAssocAlgebra.subLowerPower_top R hk]
  have htop : (⊤ : Submodule R P).map (Dialgebra.toNovikovPart R P).toLinearMap = ⊤ :=
    Submodule.map_top _ |>.trans (LinearEquiv.range (Dialgebra.toNovikovPart R P))
  rw [← htop]
  exact subLowerPower_novikovPart_eq_bot_of_lowerPower R P hbot

variable {R P} in
theorem IsRightNilpotent.toNovikovPart (h : IsRightNilpotent R P ⊤) :
    NonAssocAlgebra.IsRightNilpotent R (NovikovPart R P) := by
  rcases h with ⟨k, hk, hbot⟩
  refine ⟨k, hk, ?_⟩
  rw [← NonAssocAlgebra.subRightPower_top R k]
  have htop : (⊤ : Submodule R P).map (Dialgebra.toNovikovPart R P).toLinearMap = ⊤ :=
    Submodule.map_top _ |>.trans (LinearEquiv.range (Dialgebra.toNovikovPart R P))
  rw [← htop]
  exact subRightPower_novikovPart_eq_bot_of_rightPower R P hbot

variable {R P} in
theorem IsLeftNilpotent.toNovikovPart (h : IsLeftNilpotent R P ⊤) :
    NonAssocAlgebra.IsLeftNilpotent R (NovikovPart R P) := by
  rcases h with ⟨k, hk, hbot⟩
  refine ⟨k, hk, ?_⟩
  rw [← NonAssocAlgebra.subLeftPower_top R k]
  have htop : (⊤ : Submodule R P).map (Dialgebra.toNovikovPart R P).toLinearMap = ⊤ :=
    Submodule.map_top _ |>.trans (LinearEquiv.range (Dialgebra.toNovikovPart R P))
  rw [← htop]
  exact subLeftPower_novikovPart_eq_bot_of_leftPower R P hbot

variable {R P} in
theorem IsSolvable.toAssocPart (h : IsSolvable R P ⊤) :
    NonAssocAlgebra.IsSolvable R (AssocPart R P) := by
  rcases h with ⟨m, hm⟩
  refine ⟨m, ?_⟩
  rw [← NonAssocAlgebra.subDerivedSeries_top R m]
  have htop : (⊤ : Submodule R P).map (Dialgebra.toAssocPart R P).toLinearMap = ⊤ :=
    Submodule.map_top _ |>.trans (LinearEquiv.range (Dialgebra.toAssocPart R P))
  rw [← htop]
  exact eq_bot_of_map_symm_eq_bot R P (Dialgebra.toAssocPart R P)
    (le_bot_iff.mp (hm ▸ subDerivedSeries_assocPart_le_derivedSeries R P ⊤ m))

variable {R P} in
theorem IsSolvable.toNovikovPart (h : IsSolvable R P ⊤) :
    NonAssocAlgebra.IsSolvable R (NovikovPart R P) := by
  rcases h with ⟨m, hm⟩
  refine ⟨m, ?_⟩
  rw [← NonAssocAlgebra.subDerivedSeries_top R m]
  have htop : (⊤ : Submodule R P).map (Dialgebra.toNovikovPart R P).toLinearMap = ⊤ :=
    Submodule.map_top _ |>.trans (LinearEquiv.range (Dialgebra.toNovikovPart R P))
  rw [← htop]
  exact eq_bot_of_map_symm_eq_bot R P (Dialgebra.toNovikovPart R P)
    (le_bot_iff.mp (hm ▸ subDerivedSeries_novikovPart_le_derivedSeries R P ⊤ m))

end TransportAndParts

section Proposition22
variable (K P : Type*) [Field K] [AddCommGroup P] [Module K P] [Dialgebra K P]

/-- Predicate asserting that the chain of ideals `0 = P_{(0)} ⊂ P_{(1)} ⊂ ⋯ ⊂ P_{(n)} = P`
has `dim P_{(i)} = i` and satisfies
`P · P_{(i)} + P_{(i)} · P + P_{(i)} ∘ P + P ∘ P_{(i)} ⊆ P_{(i-1)}`
for `1 ≤ i ≤ n` (`n = finrank K P`). -/
def HasNilpotentIdealFlag : Prop :=
  ∃ F : Fin (Module.finrank K P + 1) → Submodule K P,
    F 0 = ⊥ ∧ F (Fin.last (Module.finrank K P)) = ⊤ ∧
    (∀ i, IsIdeal K (F i)) ∧
    (∀ i, Module.finrank K (F i) = i.val) ∧
    (∀ i : Fin (Module.finrank K P),
      F i.castSucc < F i.succ ∧
      mulSubmodule K ⊤ (F i.succ) ≤ F i.castSucc ∧
      mulSubmodule K (F i.succ) ⊤ ≤ F i.castSucc)

/-- Strictly upper-triangular matrix condition on a basis `b : Basis (Fin n) K P`
(`n = finrank K P`) for all operators `P_x, P'_x, Q_x, Q'_x` (`x ∈ P`):
`M i j = 0` whenever `j ≤ i`. -/
def HasStrictlyUpperTriangularOps : Prop :=
  ∃ b : Module.Basis (Fin (Module.finrank K P)) K P, ∀ x : P, ∀ i j : Fin (Module.finrank K P),
    j ≤ i →
      LinearMap.toMatrix b b (dotLeft K x) i j = 0 ∧
      LinearMap.toMatrix b b (dotRight K x) i j = 0 ∧
      LinearMap.toMatrix b b (circLeft K x) i j = 0 ∧
      LinearMap.toMatrix b b (circRight K x) i j = 0

private theorem exists_idealizer_elem_of_isNilpotent {B : Submodule K P}
    (hnil : IsNilpotent K P ⊤) (hBtop : B ≠ ⊤) :
    ∃ x : P, x ∉ B ∧ ∀ y : P,
      x ⋆[K] y ∈ B ∧ y ⋆[K] x ∈ B ∧ x ⋄[K] y ∈ B ∧ y ⋄[K] x ∈ B := by
  rcases hnil with ⟨m, hm1, hmbot⟩
  let S : Set ℕ := {r | 1 ≤ r ∧ lowerPower K P ⊤ r ≤ B}
  have hSne : S.Nonempty := ⟨m, hm1, hmbot.symm ▸ bot_le⟩
  let r := sInf S
  have hrMem : r ∈ S := Nat.sInf_mem hSne
  rcases hrMem with ⟨hr1, hrle⟩
  have hr2 : 2 ≤ r := by
    by_contra hrlt
    have hr_eq : r = 1 := by omega
    rw [hr_eq, lowerPower_one, top_le_iff] at hrle
    exact hBtop hrle
  have hprev_not : ¬ lowerPower K P ⊤ (r - 1) ≤ B := fun hle ↦ by
    have hmem : r - 1 ∈ S := ⟨by omega, hle⟩
    have := Nat.sInf_le hmem
    change r ≤ r - 1 at this
    omega
  obtain ⟨z, hzpow, hznot⟩ : ∃ z : P, z ∈ lowerPower K P ⊤ (r - 1) ∧ z ∉ B := by
    by_contra h; push Not at h; exact hprev_not h
  refine ⟨z, hznot, fun y ↦ ?_⟩
  have h1 : z ⋆[K] y ∈ lowerPower K P ⊤ r := by
    rw [show r = (r - 1) + 1 by omega]
    exact dotMul_mem_lowerPower (by omega) le_rfl hzpow (by simp)
  have h2 : y ⋆[K] z ∈ lowerPower K P ⊤ r := by
    rw [show r = 1 + (r - 1) by omega]
    exact dotMul_mem_lowerPower le_rfl (by omega) (by simp) hzpow
  have h3 : z ⋄[K] y ∈ lowerPower K P ⊤ r := by
    rw [show r = (r - 1) + 1 by omega]
    exact circMul_mem_lowerPower (by omega) le_rfl hzpow (by simp)
  have h4 : y ⋄[K] z ∈ lowerPower K P ⊤ r := by
    rw [show r = 1 + (r - 1) by omega]
    exact circMul_mem_lowerPower le_rfl (by omega) (by simp) hzpow
  exact ⟨hrle h1, hrle h2, hrle h3, hrle h4⟩

private theorem idealizer_chain_exists [FiniteDimensional K P]
    (hstep : ∀ B : Submodule K P, IsSubalgebra K B → B ≠ ⊤ →
      ∃ x : P, x ∉ B ∧ ∀ y : P,
        x ⋆[K] y ∈ B ∧ y ⋆[K] x ∈ B ∧ x ⋄[K] y ∈ B ∧ y ⋄[K] x ∈ B) :
    ∀ k : ℕ, k ≤ Module.finrank K P →
      ∃ (F : Fin (k + 1) → Submodule K P) (v : Fin k → P),
        F 0 = ⊥ ∧
        (∀ i, IsIdeal K (F i)) ∧
        (∀ i, Module.finrank K (F i) = i.val) ∧
        (∀ i : Fin k, F i.castSucc ≤ F i.succ ∧ v i ∉ F i.castSucc ∧
          F i.succ = F i.castSucc ⊔ Submodule.span K {v i} ∧
          ∀ y : P, v i ⋆[K] y ∈ F i.castSucc ∧ y ⋆[K] v i ∈ F i.castSucc ∧
            v i ⋄[K] y ∈ F i.castSucc ∧ y ⋄[K] v i ∈ F i.castSucc) := by
  intro k hk
  induction k with
  | zero =>
    refine ⟨fun _ ↦ ⊥, fun i ↦ Fin.elim0 i, rfl, fun _ ↦ isIdeal_bot K,
      fun i ↦ by simp, fun i ↦ Fin.elim0 i⟩
  | succ k ih =>
    rcases ih (by omega) with ⟨F, v, hF0, hFideal, hFrank, hFstep⟩
    have htop_ne : F (Fin.last k) ≠ ⊤ := by
      intro htop
      have hr := hFrank (Fin.last k)
      rw [htop, finrank_top] at hr
      simp only [Fin.val_last] at hr
      omega
    rcases hstep (F (Fin.last k)) (hFideal (Fin.last k)).isSubalgebra htop_ne with ⟨x, hxnot, hxmul⟩
    let F_k1 : Submodule K P := F (Fin.last k) ⊔ Submodule.span K {x}
    have hF_k1_ideal : IsIdeal K F_k1 := by
      intro z hz y
      rcases Submodule.mem_sup.mp hz with ⟨a, ha, b, hb, rfl⟩
      rcases Submodule.mem_span_singleton.mp hb with ⟨c, rfl⟩
      have haI := hFideal (Fin.last k) a ha y
      have hxy := hxmul y
      rw [add_dotMul, dotMul_add, add_circMul, circMul_add, smul_dotMul, dotMul_smul,
        smul_circMul, circMul_smul]
      exact ⟨Submodule.mem_sup_left ((F (Fin.last k)).add_mem haI.1
          ((F (Fin.last k)).smul_mem c hxy.1)),
        Submodule.mem_sup_left ((F (Fin.last k)).add_mem haI.2.1
          ((F (Fin.last k)).smul_mem c hxy.2.1)),
        Submodule.mem_sup_left ((F (Fin.last k)).add_mem haI.2.2.1
          ((F (Fin.last k)).smul_mem c hxy.2.2.1)),
        Submodule.mem_sup_left ((F (Fin.last k)).add_mem haI.2.2.2
          ((F (Fin.last k)).smul_mem c hxy.2.2.2))⟩
    have hF_k1_rank : Module.finrank K F_k1 = k + 1 := by
      rw [Submodule.finrank_sup_span_singleton hxnot, hFrank (Fin.last k), Fin.val_last]
    refine ⟨Fin.snoc F F_k1, Fin.snoc v x, ?_, ?_, ?_, ?_⟩
    · rw [← Fin.castSucc_zero, Fin.snoc_castSucc]; exact hF0
    · intro i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · rw [Fin.snoc_last]; exact hF_k1_ideal
      · rw [Fin.snoc_castSucc]; exact hFideal j
    · intro i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · rw [Fin.snoc_last]; simpa [Fin.val_last] using hF_k1_rank
      · rw [Fin.snoc_castSucc]; simpa [Fin.val_castSucc] using hFrank j
    · intro i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · rw [show (Fin.last k).castSucc = Fin.castSucc (Fin.last k) from rfl, Fin.snoc_castSucc,
          show (Fin.last k).succ = Fin.last (k + 1) from rfl, Fin.snoc_last,
          Fin.snoc_last]
        exact ⟨le_sup_left, hxnot, rfl, hxmul⟩
      · have hj := hFstep j
        have hsn1 : Fin.snoc (α := fun _ ↦ Submodule K P) F F_k1 j.castSucc.castSucc =
            F j.castSucc :=
          Fin.snoc_castSucc (α := fun _ ↦ Submodule K P) F_k1 F j.castSucc
        have hsn2 : Fin.snoc (α := fun _ ↦ Submodule K P) F F_k1 j.succ.castSucc = F j.succ :=
          Fin.snoc_castSucc (α := fun _ ↦ Submodule K P) F_k1 F j.succ
        have hsnv : Fin.snoc (α := fun _ ↦ P) v x j.castSucc = v j :=
          Fin.snoc_castSucc (α := fun _ ↦ P) x v j
        simpa only [Fin.succ_castSucc, hsn1, hsn2, hsnv] using hj

private theorem basis_of_idealizer_chain [FiniteDimensional K P]
    {F : Fin (Module.finrank K P + 1) → Submodule K P} {v : Fin (Module.finrank K P) → P}
    (hF0 : F 0 = ⊥)
    (hFrank : ∀ i, Module.finrank K (F i) = i.val)
    (hFstep : ∀ i : Fin (Module.finrank K P), F i.castSucc ≤ F i.succ ∧ v i ∉ F i.castSucc ∧
      F i.succ = F i.castSucc ⊔ Submodule.span K {v i} ∧
      ∀ y : P, v i ⋆[K] y ∈ F i.castSucc ∧ y ⋆[K] v i ∈ F i.castSucc ∧
        v i ⋄[K] y ∈ F i.castSucc ∧ y ⋄[K] v i ∈ F i.castSucc) :
    HasStrictlyUpperTriangularOps K P := by
  classical
  let n := Module.finrank K P
  have hmono : Monotone F := Fin.monotone_iff_le_succ.mpr fun i ↦ (hFstep i).1
  have hvmem : ∀ i : Fin n, v i ∈ F i.succ := fun i ↦ by
    rw [(hFstep i).2.2.1]; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have hspan_prefix : ∀ k : Fin (n + 1),
      Submodule.span K (v '' {j : Fin n | j.castSucc < k}) = F k := by
    intro k
    induction k using Fin.induction with
    | zero =>
      have hempty : {j : Fin n | j.castSucc < 0} = ∅ := by ext j; simp
      rw [hempty, Set.image_empty, Submodule.span_empty, hF0]
    | succ k ih =>
      have hFk : F k.succ = Submodule.span K {v k} ⊔ F k.castSucc := by
        rw [sup_comm]; exact (hFstep k).2.2.1
      rw [hFk, ← ih]
      have hset : {j : Fin n | j.castSucc < k.succ} =
          insert k {j : Fin n | j.castSucc < k.castSucc} := by
        ext j
        simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Fin.castSucc_lt_succ_iff,
          le_iff_eq_or_lt, Fin.castSucc_lt_castSucc_iff]
      rw [hset, Set.image_insert_eq, Submodule.span_insert]
  have hspan_top : Submodule.span K (Set.range v) = ⊤ := by
    have hlast := hspan_prefix (Fin.last n)
    have hFlast : F (Fin.last n) = ⊤ := Submodule.eq_top_of_finrank_eq (by
      rw [hFrank (Fin.last n), Fin.val_last])
    rw [hFlast] at hlast
    have hset : {j : Fin n | j.castSucc < Fin.last n} = Set.univ := by
      ext j; simp [Fin.castSucc_lt_last]
    rwa [hset, Set.image_univ] at hlast
  have hli : LinearIndependent K v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    by_contra hne
    let S : Finset (Fin n) := Finset.univ.filter fun m ↦ c m ≠ 0
    have hSne : S.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩⟩
    let m := S.max' hSne
    have hmS : m ∈ S := Finset.max'_mem S hSne
    have hcm : c m ≠ 0 := (Finset.mem_filter.mp hmS).2
    have hm_gt : ∀ j : Fin n, m < j → c j = 0 := fun j hj ↦ by
      by_contra hcj
      have hjle : j ≤ m := Finset.le_max' S j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hcj⟩)
      exact absurd hj (not_lt.mpr hjle)
    have hsum : c m • v m = -(∑ j ∈ Finset.univ.filter (· < m), c j • v j) := by
      have hsplit : ∑ j : Fin n, c j • v j =
          c m • v m + ∑ j ∈ Finset.univ.filter (· < m), c j • v j := by
        have hdecomp : Finset.univ =
            insert m (Finset.univ.filter (· < m)) ∪ Finset.univ.filter (m < ·) := by
          ext j; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_filter,
            Finset.mem_univ, true_and, true_iff]
          rcases lt_trichotomy j m with h1 | rfl | h3
          · exact Or.inl (Or.inr h1)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr h3
        have hdisj1 : Disjoint (insert m (Finset.univ.filter (· < m)))
            (Finset.univ.filter (m < ·)) := by
          rw [Finset.disjoint_left]; intro j hj1 hj2
          simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
          rcases hj1 with rfl | h1 <;> omega
        have hdisj2 : m ∉ Finset.univ.filter (· < m) := by simp
        have hzero : ∑ j ∈ Finset.univ.filter (m < ·), c j • v j = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by
            rw [hm_gt j (Finset.mem_filter.mp hj).2, zero_smul]
        calc
          ∑ j : Fin n, c j • v j
            = ∑ j ∈ insert m (Finset.univ.filter (· < m)) ∪ Finset.univ.filter (m < ·),
                c j • v j := by rw [← hdecomp]
          _ = (∑ j ∈ insert m (Finset.univ.filter (· < m)), c j • v j) +
                ∑ j ∈ Finset.univ.filter (m < ·), c j • v j := Finset.sum_union hdisj1
          _ = c m • v m + ∑ j ∈ Finset.univ.filter (· < m), c j • v j := by
                rw [hzero, add_zero, Finset.sum_insert hdisj2]
      rw [hsplit] at hc
      exact eq_neg_of_add_eq_zero_left hc
    have hmem_prev : -(∑ j ∈ Finset.univ.filter (· < m), c j • v j) ∈ F m.castSucc := by
      refine Submodule.neg_mem _ (Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _ ?_)
      have hjlt : j < m := (Finset.mem_filter.mp hj).2
      exact hmono (Fin.succ_le_castSucc_iff.mpr hjlt) (hvmem j)
    rw [← hsum] at hmem_prev
    have hvm : v m ∈ F m.castSucc := by
      have := (F m.castSucc).smul_mem (c m)⁻¹ hmem_prev
      rwa [smul_smul, inv_mul_cancel₀ hcm, one_smul] at this
    exact (hFstep m).2.1 hvm
  let b : Module.Basis (Fin n) K P := Module.Basis.mk hli (le_of_eq hspan_top.symm)
  have hflag : ∀ k : Fin (n + 1), b.flag k = F k := fun k ↦ by
    rw [← hspan_prefix k]
    change Submodule.span K (b '' {j : Fin n | j.castSucc < k}) =
      Submodule.span K (v '' {j : Fin n | j.castSucc < k})
    congr 1; ext w
    simp only [Set.mem_image, b, Module.Basis.coe_mk]; rfl
  refine ⟨b, fun x i j hij ↦ ?_⟩
  have hmem_sub : ∀ op : Module.End K P, op (v j) ∈ F j.castSucc →
      LinearMap.toMatrix b b op i j = 0 := by
    intro op hop
    have hop_flag : op (b j) ∈ b.flag j.castSucc := by
      rw [hflag j.castSucc]
      simpa [b, Module.Basis.coe_mk] using hop
    rw [LinearMap.toMatrix_apply]
    exact (Module.Basis.mem_flag_iff_repr_eq_zero b).mp hop_flag i
      (Fin.castSucc_le_castSucc_iff.mpr hij)
  have hj_mul := (hFstep j).2.2.2 x
  refine ⟨hmem_sub _ ?_, hmem_sub _ ?_, hmem_sub _ ?_, hmem_sub _ ?_⟩
  · simpa [dotLeft_apply] using hj_mul.2.1
  · simpa [dotRight_apply] using hj_mul.1
  · simpa [circLeft_apply] using hj_mul.2.2.2
  · simpa [circRight_apply] using hj_mul.2.2.1

omit [Dialgebra K P] in
private theorem mul_mem_flag_of_strictlyUpperTriangular
    (b : Module.Basis (Fin (Module.finrank K P)) K P)
    (op : P → Module.End K P)
    (hop : ∀ x (k l : Fin (Module.finrank K P)), l ≤ k → LinearMap.toMatrix b b (op x) k l = 0)
    {i j : Fin (Module.finrank K P + 1)} (hij : j.val ≤ i.val + 1)
    {y z : P} (hz : z ∈ b.flag j) :
    op y z ∈ b.flag i := by
  rw [Module.Basis.mem_flag_iff_repr_eq_zero b] at hz ⊢
  intro k hk
  rw [← LinearMap.toMatrix_mulVec_repr b b (op y) z, Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  by_cases hlk : l ≤ k
  · rw [hop y k l hlk, zero_mul]
  · have hkl : k < l := not_le.mp hlk
    have hj_le : j ≤ l.castSucc := by
      change j.val ≤ l.val
      have hik : i.val ≤ k.val := hk
      have hkl' : k.val < l.val := hkl
      omega
    rw [hz l hj_le, mul_zero]

private theorem idealFlag_of_strictlyUpperTriangular
    (hmat : HasStrictlyUpperTriangularOps K P) : HasNilpotentIdealFlag K P := by
  rcases hmat with ⟨b, hb⟩
  refine ⟨fun i ↦ b.flag i, b.flag_zero, b.flag_last, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · intro z hz y
    exact ⟨mul_mem_flag_of_strictlyUpperTriangular K P b (dotRight K)
        (fun x k l h ↦ (hb x k l h).2.1) (Nat.le_succ _) hz,
      mul_mem_flag_of_strictlyUpperTriangular K P b (dotLeft K)
        (fun x k l h ↦ (hb x k l h).1) (Nat.le_succ _) hz,
      mul_mem_flag_of_strictlyUpperTriangular K P b (circRight K)
        (fun x k l h ↦ (hb x k l h).2.2.2) (Nat.le_succ _) hz,
      mul_mem_flag_of_strictlyUpperTriangular K P b (circLeft K)
        (fun x k l h ↦ (hb x k l h).2.2.1) (Nat.le_succ _) hz⟩
  · change Module.finrank K ↥(b.flag i) = i.val
    have hflag_def : b.flag i =
        Submodule.span K (b '' {j : Fin (Module.finrank K P) | j.castSucc < i}) := rfl
    have hli : LinearIndependent K (fun j : {j : Fin (Module.finrank K P) | j.castSucc < i} ↦
        b j.1) := b.linearIndependent.comp _ Subtype.val_injective
    have himg : b.flag i = Submodule.span K
        (Set.range (fun j : {j : Fin (Module.finrank K P) | j.castSucc < i} ↦ b j.1)) := by
      rw [hflag_def]; congr 1; ext x; simp
    rw [(LinearEquiv.ofEq _ _ himg).finrank_eq, finrank_span_eq_card hli, Fintype.card_subtype]
    have hset : Finset.univ.filter (fun j : Fin (Module.finrank K P) ↦ j.castSucc < i) =
        Finset.univ.filter (fun j : Fin (Module.finrank K P) ↦ j.val < i.val) := by
      ext j; simp [Fin.lt_def]
    simp only [Set.mem_ofPred_eq]
    rw [hset]
    trans (Finset.univ : Finset (Fin i.val)).card
    · refine Finset.card_bij (fun j hj ↦ ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        fun k _ ↦ ⟨⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_of_lt_succ i.isLt)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, rfl⟩
    · simp
  · refine ⟨b.flag_strictMono i.castSucc_lt_succ, ?_, ?_⟩
    · rw [mulSubmodule_le_iff]; intro y _ z hz
      exact ⟨mul_mem_flag_of_strictlyUpperTriangular K P b (dotLeft K)
          (fun x k l h ↦ (hb x k l h).1) (by simp) hz,
        mul_mem_flag_of_strictlyUpperTriangular K P b (circLeft K)
          (fun x k l h ↦ (hb x k l h).2.2.1) (by simp) hz⟩
    · rw [mulSubmodule_le_iff]; intro z hz y _
      exact ⟨mul_mem_flag_of_strictlyUpperTriangular K P b (dotRight K)
          (fun x k l h ↦ (hb x k l h).2.1) (by simp) hz,
        mul_mem_flag_of_strictlyUpperTriangular K P b (circRight K)
          (fun x k l h ↦ (hb x k l h).2.2.2) (by simp) hz⟩

private theorem lowerPower_le_flag_sub
    (F : Fin (Module.finrank K P + 1) → Submodule K P)
    (hlast : F (Fin.last (Module.finrank K P)) = ⊤)
    (hstep : ∀ i : Fin (Module.finrank K P),
      F i.castSucc < F i.succ ∧
      mulSubmodule K ⊤ (F i.succ) ≤ F i.castSucc ∧
      mulSubmodule K (F i.succ) ⊤ ≤ F i.castSucc) :
    ∀ t : ℕ, t ≤ Module.finrank K P →
      ∀ k : ℕ, 2 ^ t ≤ k → lowerPower K P ⊤ k ≤ F ⟨Module.finrank K P - t, by omega⟩ := by
  let n := Module.finrank K P
  change ∀ t : ℕ, t ≤ n →
    ∀ k : ℕ, 2 ^ t ≤ k → lowerPower K P ⊤ k ≤ F ⟨n - t, by omega⟩
  intro t
  induction t with
  | zero =>
    intro _ k _
    have hlast' : F ⟨n - 0, Nat.lt_succ_of_le (Nat.sub_le n 0)⟩ = ⊤ := by
      simpa [Fin.last] using hlast
    rw [hlast']
    exact le_top
  | succ t ih =>
    intro ht k hk
    have hk2 : 2 ≤ k := by
      have h1 : 2 ^ 1 ≤ 2 ^ (t + 1) := Nat.pow_le_pow_right (by omega) (Nat.succ_pos t)
      omega
    rw [lowerPower_eq_iSup K P ⊤ hk2]
    refine iSup₂_le fun i hi ↦ ?_
    simp only [Finset.mem_Ico] at hi
    have hpow : 2 ^ t ≤ i ∨ 2 ^ t ≤ k - i := by
      rw [Nat.pow_succ, Nat.mul_two] at hk
      omega
    let idx : Fin n := ⟨n - (t + 1), by omega⟩
    have hsucc : (⟨n - t, by omega⟩ : Fin (n + 1)) = idx.succ := by
      ext; simp [idx]; omega
    rcases hpow with hle | hle
    · have ih_i : lowerPower K P ⊤ i ≤ F idx.succ :=
        (ih (by omega) i hle).trans (le_of_eq (congrArg F hsucc))
      exact (mulSubmodule_mono ih_i le_top).trans
        ((hstep idx).2.2.trans (le_of_eq (congrArg F (Fin.ext rfl))))
    · have ih_ki : lowerPower K P ⊤ (k - i) ≤ F idx.succ :=
        (ih (by omega) (k - i) hle).trans (le_of_eq (congrArg F hsucc))
      exact (mulSubmodule_mono le_top ih_ki).trans
        ((hstep idx).2.1.trans (le_of_eq (congrArg F (Fin.ext rfl))))

/-- **Proposition 2.2**: Equivalent characterizations of nilpotency
for a finite-dimensional dialgebra `(P, ·, ∘)` over a field `K`. Handles `finrank K P = 0`
alongside all positive dimensions. -/
theorem dialgebra_nil_tfae [FiniteDimensional K P] :
    List.TFAE
      [IsNilpotent K P ⊤,
       (∀ B : Submodule K P, IsSubalgebra K B → B ≠ ⊤ →
         ∃ x : P, x ∉ B ∧ ∀ y : P,
           x ⋆[K] y ∈ B ∧ y ⋆[K] x ∈ B ∧ x ⋄[K] y ∈ B ∧ y ⋄[K] x ∈ B),
       HasStrictlyUpperTriangularOps K P,
       HasNilpotentIdealFlag K P] := by
  tfae_have 1 → 2 := fun hnil B _ hBtop ↦ exists_idealizer_elem_of_isNilpotent K P hnil hBtop
  tfae_have 2 → 3 := fun hstep ↦ by
    rcases idealizer_chain_exists K P hstep (Module.finrank K P) le_rfl with
      ⟨F, v, hF0, _, hFrank, hFstep⟩
    exact basis_of_idealizer_chain K P hF0 hFrank hFstep
  tfae_have 3 → 4 := fun hmat ↦ idealFlag_of_strictlyUpperTriangular K P hmat
  tfae_have 4 → 1 := fun ⟨F, hF0, hFlast, _, _, hstep⟩ ↦ by
    refine ⟨2 ^ Module.finrank K P, Nat.one_le_pow _ _ (by omega), ?_⟩
    have hle := lowerPower_le_flag_sub K P F hFlast hstep
      (Module.finrank K P) le_rfl (2 ^ Module.finrank K P) le_rfl
    have hzero : (⟨Module.finrank K P - Module.finrank K P,
        Nat.lt_succ_of_le (Nat.sub_le _ _)⟩ : Fin (Module.finrank K P + 1)) = 0 := by
      ext; simp
    rw [hzero, hF0] at hle
    exact le_bot_iff.mp hle
  tfae_finish

end Proposition22

end Dialgebra

end Papers.arxiv_2607_00323

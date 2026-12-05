module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongchang Li, Zhihao Zhu, Weijun Fang, Jun
   Zhang, Sihuang Hu, "Duality and Reverse Self-Dual Constructions for Hyperderivative
   Reed-Solomon Codes", arXiv:2607.19905 (v1), https://arxiv.org/abs/2607.19905. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_19905/README.md.
-/

public import PaperLib.InformationTheory.Coding.ArrayCode
public import PaperLib.InformationTheory.Coding.PosetCode
public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Niederreiter–Rosenbloom–Tsfasman (NRT) Metric and Singleton Bound

This module formalizes the Niederreiter–Rosenbloom–Tsfasman (NRT) partial order `C(s, r)`, the NRT
weight and metric on `s × r` matrices over a ring or field via `PosetCode` and `TauCeti` array
flattening, the NRT-metric Singleton bound for general and linear matrix codes, and Maximum
Distance Separable (MDS) NRT codes.

## Main declarations

* `Papers.arxiv_2607_19905.nrtPartialOrder`: canonical NRT partial order `C(s, r)` on
  `Fin s × Fin r` as a disjoint union of `r` chains of length `s`.
* `Papers.arxiv_2607_19905.nrtColumnWeight`, `Papers.arxiv_2607_19905.nrtWeight`,
  `Papers.arxiv_2607_19905.nrtDist`: single-chain NRT column weight, matrix NRT weight, and NRT
  distance on `Matrix (Fin s) (Fin r) F`, with triangle inequality and metric axioms.
* `Papers.arxiv_2607_19905.nrtMinDist`, `Papers.arxiv_2607_19905.nrt_singleton_bound`,
  `Papers.arxiv_2607_19905.nrt_linear_singleton_bound`,
  `Papers.arxiv_2607_19905.IsMDSNRTCode`,
  `Papers.arxiv_2607_19905.isMDSNRTCode_iff_isMDSPosetCode`: minimum NRT distance, the Singleton
  bound `|C| ≤ q ^ (r * s - d_NRT(C) + 1)` and `d_NRT(C) ≤ r * s - k + 1`, and MDS NRT codes.
* `Papers.arxiv_2607_19905.example1_nrtColumnWeight`,
  `Papers.arxiv_2607_19905.example1_nrtPartialOrder_chain`: concrete weight calculation on
  `Fin 4 → F` verifying `ω_{C(4,1)}([0, v₃, v₂, 0]ᵀ) = 3` for `v₂, v₃ ≠ 0` and the Hasse chain
  `(3, 0) < (2, 0) < (1, 0) < (0, 0)` in `C(4, 1)`.

## Source correspondence

* `Duality_of_HRS_Codes.tex` (`arXiv:2607.19905v1`):
  Section II.A, Example 1, Theorem 1 (Hyun–Kim NRT
  Singleton bound), and Definition 2 (MDS NRT-metric code).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_19905

/-! ### Canonical NRT partial order `C(s, r)` -/

section NRTPoset

/-- The canonical NRT partial order `C(s, r)` on `Fin s × Fin r`, defined as a disjoint union of
`r` chains of length `s` where `(i₁, j₁) ≤ (i₂, j₂)` iff `j₁ = j₂` and `i₂ ≤ i₁`. -/
@[instance_reducible]
def nrtPartialOrder (s r : ℕ) : PartialOrder (Fin s × Fin r) where
  le p q := p.2 = q.2 ∧ q.1 ≤ p.1
  lt p q := p.2 = q.2 ∧ q.1 < p.1
  le_refl p := ⟨rfl, le_rfl⟩
  le_trans p q t hpq hqt := ⟨hpq.1.trans hqt.1, hqt.2.trans hpq.2⟩
  lt_iff_le_not_ge p q := by
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨⟨h1, h2.le⟩, fun hqp ↦ not_le_of_gt h2 hqp.2⟩
    · rintro ⟨⟨h1, h2⟩, hnot⟩
      refine ⟨h1, lt_of_le_of_ne h2 fun h ↦ hnot ⟨h1.symm, h.symm.le⟩⟩
  le_antisymm p q hpq hqp := Prod.ext (le_antisymm hqp.2 hpq.2) hpq.1

/-- Defining constructor equation for `nrtPartialOrder`. -/
theorem nrtPartialOrder_def (s r : ℕ) :
    nrtPartialOrder s r =
      { le := fun p q ↦ p.2 = q.2 ∧ q.1 ≤ p.1
        lt := fun p q ↦ p.2 = q.2 ∧ q.1 < p.1
        le_refl := fun _ ↦ ⟨rfl, le_rfl⟩
        le_trans := fun _ _ _ hpq hqt ↦ ⟨hpq.1.trans hqt.1, hqt.2.trans hpq.2⟩
        lt_iff_le_not_ge := fun p q ↦ by
          constructor
          · rintro ⟨h1, h2⟩
            refine ⟨⟨h1, h2.le⟩, fun hqp ↦ not_le_of_gt h2 hqp.2⟩
          · rintro ⟨⟨h1, h2⟩, hnot⟩
            refine ⟨h1, lt_of_le_of_ne h2 fun h ↦ hnot ⟨h1.symm, h.symm.le⟩⟩
        le_antisymm := fun _ _ hpq hqp ↦ Prod.ext (le_antisymm hqp.2 hpq.2) hpq.1 } :=
  (rfl)

/-- Comparison characterization for `nrtPartialOrder`. -/
@[simp, grind =]
theorem nrtPartialOrder_le_iff (s r : ℕ) (p q : Fin s × Fin r) :
    (nrtPartialOrder s r).le p q ↔ p.2 = q.2 ∧ q.1 ≤ p.1 :=
  Iff.rfl

/-- Strict comparison characterization for `nrtPartialOrder`. -/
@[simp, grind =]
theorem nrtPartialOrder_lt_iff (s r : ℕ) (p q : Fin s × Fin r) :
    (nrtPartialOrder s r).lt p q ↔ p.2 = q.2 ∧ q.1 < p.1 :=
  Iff.rfl

end NRTPoset

/-! ### NRT column weight, matrix weight, and NRT metric -/

section NRTMetric

variable {s r : ℕ} {F : Type*}

/-- The single-chain NRT weight `ω_{C(s,1)}(v)` of a column vector `v : Fin s → F`, equal to `0`
when `v = 0` and `s - i` where `i : Fin s` is the smallest index with `v i ≠ 0`. -/
noncomputable def nrtColumnWeight [Zero F] (v : Fin s → F) : ℕ :=
  PosetCode.posetWeight (inferInstance : PartialOrder (Fin s)ᵒᵈ) v

/-- Defining lower-ideal cardinality formula for `nrtColumnWeight`. -/
theorem nrtColumnWeight_def [Zero F] (v : Fin s → F) :
    nrtColumnWeight v = {j : Fin s | ∃ i : Fin s, v i ≠ 0 ∧ i ≤ j}.ncard := by
  let v' : (Fin s)ᵒᵈ → F := v
  have h :
      nrtColumnWeight v = PosetCode.posetWeight (inferInstance : PartialOrder (Fin s)ᵒᵈ) v' :=
    rfl
  rw [h, PosetCode.posetWeight_def]
  let e :
      PosetCode.posetSupport (inferInstance : PartialOrder (Fin s)ᵒᵈ) v' ≃
        {j : Fin s | ∃ i : Fin s, v i ≠ 0 ∧ i ≤ j} :=
    { toFun := fun x ↦ ⟨x.1, (PosetCode.mem_posetSupport_iff _ v' x.1).mp x.2⟩
      invFun := fun x ↦ ⟨x.1, (PosetCode.mem_posetSupport_iff _ v' x.1).mpr x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_coe_set_eq]

/-- The zero column has NRT weight `0`. -/
@[simp]
theorem nrtColumnWeight_zero [Zero F] : nrtColumnWeight (0 : Fin s → F) = 0 :=
  PosetCode.posetWeight_zero (inferInstance : PartialOrder (Fin s)ᵒᵈ)

/-- A column has NRT weight `0` if and only if it is zero. -/
@[simp]
theorem nrtColumnWeight_eq_zero_iff [Zero F] {v : Fin s → F} :
    nrtColumnWeight v = 0 ↔ v = 0 :=
  PosetCode.posetWeight_eq_zero_iff (inferInstance : PartialOrder (Fin s)ᵒᵈ) v

/-- Negation preserves NRT column weight. -/
@[simp]
theorem nrtColumnWeight_neg [AddGroup F] (v : Fin s → F) :
    nrtColumnWeight (-v) = nrtColumnWeight v :=
  PosetCode.posetWeight_neg (inferInstance : PartialOrder (Fin s)ᵒᵈ) v

/-- Subadditivity of NRT column weight. -/
theorem nrtColumnWeight_add_le [AddZeroClass F] (v w : Fin s → F) :
    nrtColumnWeight (v + w) ≤ nrtColumnWeight v + nrtColumnWeight w :=
  PosetCode.posetWeight_add_le (inferInstance : PartialOrder (Fin s)ᵒᵈ) v w

/-- Upper bound `nrtColumnWeight v ≤ s`. -/
theorem nrtColumnWeight_le [Zero F] (v : Fin s → F) : nrtColumnWeight v ≤ s := by
  have h :=
    PosetCode.posetWeight_le_card (inferInstance : PartialOrder (Fin s)ᵒᵈ) (v : (Fin s)ᵒᵈ → F)
  simpa [nrtColumnWeight] using h

/-- If `v i ≠ 0`, then `s - i.1 ≤ nrtColumnWeight v`. -/
theorem sub_le_nrtColumnWeight_of_ne_zero [Zero F] {v : Fin s → F} {i : Fin s} (hi : v i ≠ 0) :
    s - i.1 ≤ nrtColumnWeight v := by
  rw [nrtColumnWeight_def]
  have hsub : (Finset.Ici i : Set (Fin s)) ⊆ {j : Fin s | ∃ k : Fin s, v k ≠ 0 ∧ k ≤ j} := by
    intro j hj
    rw [Finset.mem_coe, Finset.mem_Ici] at hj
    exact ⟨i, hi, hj⟩
  have hcard : (Finset.Ici i : Set (Fin s)).ncard = s - i.1 := by
    rw [Set.ncard_coe_finset, Fin.card_Ici]
  rw [← hcard]
  exact Set.ncard_le_ncard hsub (Set.toFinite _)

/-- Formula `nrtColumnWeight v = s - i₀.1` when `i₀ : Fin s` is the first nonzero entry of `v`. -/
theorem nrtColumnWeight_eq_sub_of_first_ne_zero [Zero F] {v : Fin s → F} {i₀ : Fin s}
    (hi₀ : v i₀ ≠ 0) (hmin : ∀ i : Fin s, i < i₀ → v i = 0) :
    nrtColumnWeight v = s - i₀.1 := by
  rw [nrtColumnWeight_def]
  have heq : {j : Fin s | ∃ i : Fin s, v i ≠ 0 ∧ i ≤ j} = (Finset.Ici i₀ : Set (Fin s)) := by
    ext j
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_Ici]
    constructor
    · rintro ⟨i, hi, hij⟩
      by_cases hlt : i < i₀
      · exact absurd (hmin i hlt) hi
      · exact (not_lt.mp hlt).trans hij
    · intro hi₀j
      exact ⟨i₀, hi₀, hi₀j⟩
  rw [heq, Set.ncard_coe_finset, Fin.card_Ici]

/-- Characterization of `nrtColumnWeight v ≤ m`: all entries in the top `s - m` positions vanish. -/
theorem nrtColumnWeight_le_iff [Zero F] (v : Fin s → F) (m : ℕ) :
    nrtColumnWeight v ≤ m ↔ ∀ i : Fin s, i.1 + m < s → v i = 0 := by
  constructor
  · intro hm i hi
    by_contra hvi
    have hle := sub_le_nrtColumnWeight_of_ne_zero hvi
    omega
  · intro hall
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · have hv0 : v = 0 := by
        ext i
        exact hall i (by omega)
      simp [hv0]
    · by_cases hsm : s ≤ m
      · exact (nrtColumnWeight_le v).trans hsm
      · push Not at hsm
        rw [nrtColumnWeight_def]
        let i₀ : Fin s := ⟨s - m, by omega⟩
        have hsub : {j : Fin s | ∃ i : Fin s, v i ≠ 0 ∧ i ≤ j} ⊆ (Finset.Ici i₀ : Set (Fin s)) := by
          rintro j ⟨i, hvi, hij⟩
          rw [Finset.mem_coe, Finset.mem_Ici, Fin.le_def]
          have him : ¬ i.1 + m < s := fun h ↦ hvi (hall i h)
          dsimp [i₀]
          omega
        have hcard : (Finset.Ici i₀ : Set (Fin s)).ncard ≤ m := by
          rw [Set.ncard_coe_finset, Fin.card_Ici]
          simp only [i₀]
          omega
        exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans hcard

/-- The NRT weight `ω_NRT(V) = ω_{C(s,r)}(uncurry V)` of an `s × r` matrix `V`. -/
noncomputable def nrtWeight [Zero F] (V : Matrix (Fin s) (Fin r) F) : ℕ :=
  PosetCode.posetWeight (nrtPartialOrder s r) (Function.uncurry V)

/-- Column-sum decomposition `nrtWeight V = ∑ j : Fin r, nrtColumnWeight (fun i ↦ V i j)`. -/
theorem nrtWeight_def [Zero F] (V : Matrix (Fin s) (Fin r) F) :
    nrtWeight V = ∑ j : Fin r, nrtColumnWeight fun i : Fin s ↦ V i j := by
  let V' : Fin s → Fin r → F := V
  have h : nrtWeight V = PosetCode.posetWeight (nrtPartialOrder s r) (Function.uncurry V') := rfl
  rw [h, PosetCode.posetWeight_def]
  let S (j : Fin r) : Set (Fin s) := {i' : Fin s | ∃ i : Fin s, V i j ≠ 0 ∧ i ≤ i'}
  let e :
      PosetCode.posetSupport (nrtPartialOrder s r) (Function.uncurry V') ≃ Σ j : Fin r, S j :=
    { toFun := fun ⟨p, hp⟩ ↦ ⟨p.2, ⟨p.1, by
        rw [PosetCode.mem_posetSupport_iff] at hp
        obtain ⟨⟨i, j⟩, hij, hp2, hp1⟩ := hp
        dsimp only [nrtPartialOrder_le_iff, Function.uncurry_def] at hp2 hp1 hij
        exact ⟨i, hp2 ▸ hij, hp1⟩⟩⟩
      invFun := fun ⟨j, ⟨i', hi'⟩⟩ ↦ ⟨(i', j), by
        rw [PosetCode.mem_posetSupport_iff]
        obtain ⟨i, hij, hii'⟩ := hi'
        exact ⟨(i, j), hij, rfl, hii'⟩⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_sigma]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Nat.card_coe_set_eq, nrtColumnWeight_def]

/-- `nrtWeight V` coincides with `PosetCode.posetWeight` under `nrtPartialOrder s r` applied to
the flattened array `TauCeti.arrayFlattenLinearEquiv F (Fin s) (Fin r) V`. -/
theorem nrtWeight_eq_posetWeight_arrayFlatten [Semiring F] (V : Matrix (Fin s) (Fin r) F) :
    nrtWeight V =
      PosetCode.posetWeight (nrtPartialOrder s r)
        (TauCeti.arrayFlattenLinearEquiv F (Fin s) (Fin r) V) :=
  (rfl)

/-- The zero matrix has NRT weight `0`. -/
@[simp]
theorem nrtWeight_zero [Zero F] : nrtWeight (0 : Matrix (Fin s) (Fin r) F) = 0 := by
  have h0 : Function.uncurry (0 : Matrix (Fin s) (Fin r) F) = (0 : Fin s × Fin r → F) := rfl
  rw [nrtWeight, h0, PosetCode.posetWeight_zero]

/-- A matrix has NRT weight `0` if and only if it is the zero matrix. -/
@[simp]
theorem nrtWeight_eq_zero_iff [Zero F] {V : Matrix (Fin s) (Fin r) F} :
    nrtWeight V = 0 ↔ V = 0 := by
  rw [nrtWeight, PosetCode.posetWeight_eq_zero_iff]
  exact ⟨fun h ↦ Matrix.ext fun i j ↦ congrFun h (i, j), fun h ↦ h ▸ rfl⟩

/-- Negation preserves matrix NRT weight. -/
@[simp]
theorem nrtWeight_neg [AddGroup F] (V : Matrix (Fin s) (Fin r) F) :
    nrtWeight (-V) = nrtWeight V := by
  have hneg : Function.uncurry (-V) = -Function.uncurry V := rfl
  rw [nrtWeight, hneg, PosetCode.posetWeight_neg, nrtWeight]

/-- Subadditivity of matrix NRT weight. -/
theorem nrtWeight_add_le [AddZeroClass F] (V W : Matrix (Fin s) (Fin r) F) :
    nrtWeight (V + W) ≤ nrtWeight V + nrtWeight W := by
  have hadd : Function.uncurry (V + W) = Function.uncurry V + Function.uncurry W := rfl
  rw [nrtWeight, hadd]
  exact PosetCode.posetWeight_add_le (nrtPartialOrder s r) _ _

/-- Upper bound `nrtWeight V ≤ r * s`. -/
theorem nrtWeight_le [Zero F] (V : Matrix (Fin s) (Fin r) F) : nrtWeight V ≤ r * s := by
  have h := PosetCode.posetWeight_le_card (nrtPartialOrder s r) (Function.uncurry V)
  simpa [nrtWeight, mul_comm] using h

/-- The NRT distance `d_{C(s,r)}(V, W)` between `s × r` matrices. -/
noncomputable def nrtDist [Zero F] [Sub F] (V W : Matrix (Fin s) (Fin r) F) : ℕ :=
  PosetCode.posetDist (nrtPartialOrder s r) (Function.uncurry V) (Function.uncurry W)

/-- Weight-difference formula `nrtDist V W = nrtWeight (V - W)`. -/
theorem nrtDist_def [Zero F] [Sub F] (V W : Matrix (Fin s) (Fin r) F) :
    nrtDist V W = nrtWeight (V - W) :=
  (rfl)

/-- NRT distance from a matrix to itself is `0`. -/
@[simp]
theorem nrtDist_self [AddGroup F] (V : Matrix (Fin s) (Fin r) F) : nrtDist V V = 0 :=
  PosetCode.posetDist_self (nrtPartialOrder s r) (Function.uncurry V)

/-- Symmetry of NRT distance. -/
theorem nrtDist_comm [AddGroup F] (V W : Matrix (Fin s) (Fin r) F) :
    nrtDist V W = nrtDist W V :=
  PosetCode.posetDist_comm (nrtPartialOrder s r) (Function.uncurry V) (Function.uncurry W)

/-- Triangle inequality for NRT distance. -/
theorem nrtDist_triangle [AddGroup F] (U V W : Matrix (Fin s) (Fin r) F) :
    nrtDist U W ≤ nrtDist U V + nrtDist V W :=
  PosetCode.posetDist_triangle (nrtPartialOrder s r)
    (Function.uncurry U) (Function.uncurry V) (Function.uncurry W)

/-- Zero NRT distance implies matrix equality. -/
theorem eq_of_nrtDist_eq_zero [AddGroup F] {V W : Matrix (Fin s) (Fin r) F} (h : nrtDist V W = 0) :
    V = W := by
  have hfun := (PosetCode.posetDist_eq_zero_iff (nrtPartialOrder s r)
    (Function.uncurry V) (Function.uncurry W)).mp h
  exact Matrix.ext fun i j ↦ congrFun hfun (i, j)

/-! ### Minimum NRT distance, Singleton bound, and MDS NRT codes -/

/-- Minimum NRT distance `d_NRT(C)` of a matrix code `C ⊆ Matrix (Fin s) (Fin r) F`. -/
noncomputable def nrtMinDist [Zero F] [Sub F] (C : Set (Matrix (Fin s) (Fin r) F)) : ℕ :=
  PosetCode.posetMinDist (nrtPartialOrder s r) (Function.uncurry '' C)

/-- Defining equation for `nrtMinDist`. -/
theorem nrtMinDist_def [Zero F] [Sub F] (C : Set (Matrix (Fin s) (Fin r) F)) :
    nrtMinDist C = PosetCode.posetMinDist (nrtPartialOrder s r) (Function.uncurry '' C) :=
  (rfl)

private lemma uncurry_injective (s r : ℕ) (F : Type*) :
    Function.Injective (Function.uncurry : Matrix (Fin s) (Fin r) F → Fin s × Fin r → F) :=
  fun _ _ h ↦ Matrix.ext fun i j ↦ congrFun h (i, j)

/-- For a nonzero linear code `C`, `nrtMinDist` equals the infimum of `nrtWeight V` over nonzero
`V ∈ C`. -/
theorem nrtMinDist_submodule_eq [Ring F]
    {C : Submodule F (Matrix (Fin s) (Fin r) F)} (hne : C ≠ ⊥) :
    nrtMinDist (C : Set (Matrix (Fin s) (Fin r) F)) =
      sInf { d : ℕ | ∃ V ∈ C, V ≠ 0 ∧ nrtWeight V = d } := by
  let uncurryHom : Matrix (Fin s) (Fin r) F →+ (Fin s × Fin r → F) :=
    { toFun := Function.uncurry
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  let D : AddSubgroup (Fin s × Fin r → F) := C.toAddSubgroup.map uncurryHom
  have hD_coe : (D : Set (Fin s × Fin r → F)) =
      Function.uncurry '' (C : Set (Matrix (Fin s) (Fin r) F)) :=
    AddSubgroup.coe_map uncurryHom C.toAddSubgroup
  have hD_ne : D ≠ ⊥ := by
    obtain ⟨V₀, hV₀, hV₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    intro hbot
    have hmem : Function.uncurry V₀ ∈ D := ⟨V₀, hV₀, rfl⟩
    rw [hbot, AddSubgroup.mem_bot] at hmem
    exact hV₀0 (uncurry_injective s r F hmem)
  rw [nrtMinDist_def, ← hD_coe,
    PosetCode.posetMinDist_addSubgroup_eq_sInf (nrtPartialOrder s r) D hD_ne]
  congr 1
  ext d
  constructor
  · rintro ⟨u, ⟨V, hV, rfl⟩, hu0, rfl⟩
    exact ⟨V, hV, fun h ↦ hu0 (h ▸ rfl), rfl⟩
  · rintro ⟨V, hV, hV0, rfl⟩
    exact ⟨Function.uncurry V, ⟨V, hV, rfl⟩, fun h ↦ hV0 (uncurry_injective s r F h), rfl⟩

/-- Lower bound characterization for `nrtMinDist` of a nontrivial linear code. -/
theorem le_nrtMinDist_of_forall [Ring F] {C : Submodule F (Matrix (Fin s) (Fin r) F)}
    (hne : C ≠ ⊥) {d : ℕ} (hd : ∀ V ∈ C, V ≠ 0 → d ≤ nrtWeight V) :
    d ≤ nrtMinDist (C : Set (Matrix (Fin s) (Fin r) F)) := by
  rw [nrtMinDist_submodule_eq hne]
  obtain ⟨V₀, hV₀, hV₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine le_csInf ⟨nrtWeight V₀, V₀, hV₀, hV₀0, rfl⟩ ?_
  rintro _ ⟨V, hV, hV0, rfl⟩
  exact hd V hV hV0

/-- Upper bound `nrtMinDist C ≤ nrtWeight V` for any nonzero codeword `V ∈ C`. -/
theorem nrtMinDist_le_nrtWeight [Ring F] {C : Submodule F (Matrix (Fin s) (Fin r) F)}
    {V : Matrix (Fin s) (Fin r) F} (hV : V ∈ C) (hV0 : V ≠ 0) :
    nrtMinDist (C : Set (Matrix (Fin s) (Fin r) F)) ≤ nrtWeight V := by
  have hne : C ≠ ⊥ := fun hbot ↦ hV0 (by simpa [hbot] using hV)
  rw [nrtMinDist_submodule_eq hne]
  exact Nat.sInf_le ⟨V, hV, hV0, rfl⟩

/-- **NRT-metric Singleton bound** (Hyun–Kim 2008): any code `C ⊆ Matrix (Fin s) (Fin r) F` with at
least two codewords satisfies `|C| ≤ |F| ^ (r * s - d_NRT(C) + 1)`. -/
theorem nrt_singleton_bound [AddGroup F] [Fintype F]
    {C : Set (Matrix (Fin s) (Fin r) F)} [Fintype C] (hcard : 2 ≤ Fintype.card C) :
    Fintype.card C ≤ Fintype.card F ^ (r * s - nrtMinDist C + 1) := by
  obtain ⟨⟨V, hV⟩⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card C)
  have hC_ne : (Function.uncurry '' C).Nonempty := ⟨Function.uncurry V, V, hV, rfl⟩
  have hsb := PosetCode.natCard_le_pow_sub_posetMinDist_add_one (nrtPartialOrder s r) hC_ne
  have himg_card : Nat.card (Function.uncurry '' C) = Fintype.card C := by
    rw [Nat.card_congr (Equiv.Set.image Function.uncurry C (uncurry_injective s r F)).symm]
    exact (@Fintype.card_eq_nat_card C _).symm
  have hidx_card : Fintype.card (Fin s × Fin r) = r * s := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]
  rwa [himg_card, ← @Fintype.card_eq_nat_card F _, hidx_card, ← nrtMinDist_def] at hsb

/-- **Linear NRT-metric Singleton bound**: any linear code `C ≤ Matrix (Fin s) (Fin r) F` over a
finite field `F` of dimension `k = Module.finrank F C ≥ 1` satisfies `d_NRT(C) ≤ r * s - k + 1`. -/
theorem nrt_linear_singleton_bound [Field F] [Finite F]
    {C : Submodule F (Matrix (Fin s) (Fin r) F)} (hk : 1 ≤ Module.finrank F C) :
    nrtMinDist (C : Set (Matrix (Fin s) (Fin r) F)) ≤ r * s - Module.finrank F C + 1 := by
  classical
  obtain ⟨_⟩ := nonempty_fintype F
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hcardC : Fintype.card C = Fintype.card F ^ Module.finrank F C := by
    simpa [Nat.card_eq_fintype_card] using Module.natCard_eq_pow_finrank (K := F) (V := C)
  have hcard2 : 2 ≤ Fintype.card C := by
    rw [hcardC]
    calc
      2 ≤ Fintype.card F ^ 1 := by simpa using hq
      _ ≤ Fintype.card F ^ Module.finrank F C := Nat.pow_le_pow_right (by omega) hk
  let S_C : Set (Matrix (Fin s) (Fin r) F) := (C : Set (Matrix (Fin s) (Fin r) F))
  have hsb : Fintype.card C ≤ Fintype.card F ^ (r * s - nrtMinDist S_C + 1) :=
    nrt_singleton_bound hcard2
  rw [hcardC] at hsb
  have hpow : Module.finrank F C ≤ r * s - nrtMinDist S_C + 1 :=
    (Nat.pow_le_pow_iff_right (by omega : 1 < Fintype.card F)).mp hsb
  have hne : C ≠ ⊥ := by
    intro hbot
    rw [hbot, Module.finrank_zero_of_subsingleton] at hk
    omega
  obtain ⟨V₀, hV₀, hV₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hd_pos : 1 ≤ nrtMinDist S_C := by
    refine le_nrtMinDist_of_forall hne (fun V _ hV0 ↦ ?_)
    have hw0 : nrtWeight V ≠ 0 := mt nrtWeight_eq_zero_iff.mp hV0
    omega
  have hd_le : nrtMinDist S_C ≤ r * s :=
    (nrtMinDist_le_nrtWeight hV₀ hV₀0).trans (nrtWeight_le V₀)
  change nrtMinDist S_C ≤ r * s - Module.finrank F C + 1
  omega

/-- A linear matrix code `C ≤ Matrix (Fin s) (Fin r) F` of positive dimension `k` is an **MDS NRT
code** if its minimum NRT distance attains the Singleton bound `d_NRT(C) = r * s - k + 1`. -/
def IsMDSNRTCode [Field F] (C : Submodule F (Matrix (Fin s) (Fin r) F)) : Prop :=
  1 ≤ Module.finrank F C ∧
    nrtMinDist (C : Set (Matrix (Fin s) (Fin r) F)) = r * s - Module.finrank F C + 1

/-- Defining characterization of `IsMDSNRTCode`. -/
theorem isMDSNRTCode_def [Field F] (C : Submodule F (Matrix (Fin s) (Fin r) F)) :
    IsMDSNRTCode C ↔
      1 ≤ Module.finrank F C ∧
        nrtMinDist (C : Set (Matrix (Fin s) (Fin r) F)) = r * s - Module.finrank F C + 1 :=
  Iff.rfl

/-- For a positive-dimensional linear matrix code `C`, `IsMDSNRTCode C` is equivalent to
`PosetCode.IsMDSPosetCode (Fin s × Fin r) (nrtPartialOrder s r) F (Function.uncurry '' C)`. -/
theorem isMDSNRTCode_iff_isMDSPosetCode [Field F] [Finite F]
    {C : Submodule F (Matrix (Fin s) (Fin r) F)} (hk : 1 ≤ Module.finrank F C) :
    IsMDSNRTCode C ↔
      PosetCode.IsMDSPosetCode (Fin s × Fin r) (nrtPartialOrder s r) F
        (Function.uncurry '' (C : Set (Matrix (Fin s) (Fin r) F))) := by
  let S_C : Set (Matrix (Fin s) (Fin r) F) := (C : Set (Matrix (Fin s) (Fin r) F))
  have hne : C ≠ ⊥ := by
    intro hbot
    rw [hbot, Module.finrank_zero_of_subsingleton] at hk
    omega
  obtain ⟨V₀, hV₀, hV₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hd_pos : 1 ≤ nrtMinDist S_C := by
    refine le_nrtMinDist_of_forall hne fun V _ hV0 ↦ ?_
    have hw0 : nrtWeight V ≠ 0 := mt nrtWeight_eq_zero_iff.mp hV0
    omega
  have hd_le : nrtMinDist S_C ≤ r * s :=
    (nrtMinDist_le_nrtWeight hV₀ hV₀0).trans (nrtWeight_le V₀)
  have hidx_card : Fintype.card (Fin s × Fin r) = r * s := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]
  have hk_le : Module.finrank F C ≤ r * s := by
    have h1 : Module.finrank F C ≤ Module.finrank F (Matrix (Fin s) (Fin r) F) :=
      Submodule.finrank_le C
    have h2 : Module.finrank F (Matrix (Fin s) (Fin r) F) = r * s := by
      change Module.finrank F (Fin s → Fin r → F) = r * s
      rw [(TauCeti.arrayFlattenLinearEquiv F (Fin s) (Fin r)).finrank_eq,
        Module.finrank_fintype_fun_eq_card, hidx_card]
    omega
  have hne_img : (Function.uncurry '' S_C).Nonempty := ⟨0, 0, C.zero_mem, rfl⟩
  have himg_card : Nat.card (Function.uncurry '' S_C) = (Nat.card F) ^ Module.finrank F C := by
    rw [Nat.card_congr
      (Equiv.Set.image Function.uncurry S_C (uncurry_injective s r F)).symm]
    exact Module.natCard_eq_pow_finrank (K := F) (V := C)
  have hq : 1 < Nat.card F := Finite.one_lt_card
  rw [isMDSNRTCode_def, PosetCode.isMDSPosetCode_def]
  change (1 ≤ Module.finrank F C ∧ nrtMinDist S_C = r * s - Module.finrank F C + 1) ↔
    (Function.uncurry '' S_C).Nonempty ∧
      Nat.card (Function.uncurry '' S_C) =
        (Nat.card F) ^ (Fintype.card (Fin s × Fin r) + 1 - nrtMinDist S_C)
  rw [himg_card, hidx_card, (Nat.pow_right_injective hq).eq_iff]
  constructor
  · rintro ⟨_, hd_eq⟩
    refine ⟨hne_img, ?_⟩
    omega
  · rintro ⟨_, hk_eq⟩
    refine ⟨hk, ?_⟩
    omega

/-! ### Example 1: Single-chain NRT weight and Hasse chain on `C(4, 1)` -/

/-- **Example 1**: For `s = 4` and a column vector `V = ![0, v₃, v₂, 0]` with `v₂, v₃ ≠ 0`, the
single-chain NRT weight `ω_{C(4,1)}(V)` equals `3`. -/
theorem example1_nrtColumnWeight [Zero F] {v₂ v₃ : F} (hv₂ : v₂ ≠ 0) (hv₃ : v₃ ≠ 0) :
    nrtColumnWeight (![0, v₃, v₂, 0] : Fin 4 → F) = 3 ∧
      (![0, v₃, v₂, 0] : Fin 4 → F) 2 ≠ 0 := by
  refine ⟨?_, by simpa using hv₂⟩
  rw [nrtColumnWeight_eq_sub_of_first_ne_zero (i₀ := (1 : Fin 4)) (by simpa using hv₃)]
  · rfl
  · intro i hi
    fin_cases i
    · simp
    · exact absurd hi (lt_irrefl _)
    · exact absurd hi (by decide)
    · exact absurd hi (by decide)

/-- **Example 1 (Hasse chain `C(4, 1)`)**: in `nrtPartialOrder 4 1`, the four column positions
form the chain `(3, 0) < (2, 0) < (1, 0) < (0, 0)`. -/
theorem example1_nrtPartialOrder_chain :
    (nrtPartialOrder 4 1).lt (3, 0) (2, 0) ∧
      (nrtPartialOrder 4 1).lt (2, 0) (1, 0) ∧
      (nrtPartialOrder 4 1).lt (1, 0) (0, 0) := by
  simp [nrtPartialOrder_lt_iff]

end NRTMetric

end Papers.arxiv_2607_19905

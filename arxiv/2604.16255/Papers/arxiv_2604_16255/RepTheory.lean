/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radford Green, Cornell Holmes, Mee Seong
   Im, "Multisymmetric functions on eventually constant cyclic graphs", arXiv:2604.16255,
   https://arxiv.org/abs/2604.16255. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RepresentationTheory.Tensor.ExternalPi
public import Papers.arxiv_2604_16255.EventuallyConstant
public import Papers.arxiv_2604_16255.EventuallyCyclic
public import TauCeti.RepresentationTheory.ClassicalGroups.ExteriorPower
public import TauCeti.RepresentationTheory.ClassicalGroups.TensorPower.Basic
public import TauCeti.RepresentationTheory.RepresentationRing.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Representation-Theoretic Reformulations of Multisymmetric Generating Functions

Expresses the multisymmetric generating polynomials `ecPoly`, `ecNPoly`, and `ecLamPoly`
evaluated at diagonal elements `fun i ↦ TauCeti.diagGL (t i)` of `∏ i : Fin k, GL (Fin (n i)) ℂ`
as virtual characters in the representation ring `TauCeti.repRing ℂ (∀ i, GL (Fin (n i)) ℂ)`
via `TauCeti.repRingCharacter`.

## Main declarations

- `Papers.arxiv_2604_16255.eval_compEsymm_diagGL`,
  `Papers.arxiv_2604_16255.eval_compEsymm_one_diagGL`,
  `Papers.arxiv_2604_16255.eval_compEsymm_one_pow_diagGL`,
  `Papers.arxiv_2604_16255.repRingCharacter_externalPiTensor`,
  `Papers.arxiv_2604_16255.char_extPowerFDRep_eq_zero_of_lt`
- `Papers.arxiv_2604_16255.ecVirtualRep`, `Papers.arxiv_2604_16255.ecVirtualRep_def`,
  `Papers.arxiv_2604_16255.ecPoly_eq_repRingCharacter`,
  `Papers.arxiv_2604_16255.ecPoly_eq_repRingCharacter_of_exists_card_one`,
  `Papers.arxiv_2604_16255.ecPoly_eq_repRingCharacter_of_one_le`
- `Papers.arxiv_2604_16255.ecNVirtualRep`, `Papers.arxiv_2604_16255.ecNVirtualRep_def`,
  `Papers.arxiv_2604_16255.ecNPoly_eq_repRingCharacter`,
  `Papers.arxiv_2604_16255.ecNPoly_eq_repRingCharacter_of_exists_card_eq`,
  `Papers.arxiv_2604_16255.ecNPoly_eq_zero_of_exists_lt`
- `Papers.arxiv_2604_16255.ecLamPoly_eq_repRingCharacter`,
  `Papers.arxiv_2604_16255.ecLamPoly_eq_repRingCharacter_div`
- `Papers.arxiv_2604_16255.ecPoly_k2_rep`, `Papers.arxiv_2604_16255.ecPoly_k3_rep`,
  `Papers.arxiv_2604_16255.ecNPoly_k2_rep`, `Papers.arxiv_2604_16255.ecNPoly_k3_rep`

## Source correspondence

`main.tex` (`arXiv:2604.16255`):
- §1 (`L368–381`) and §3.2 (`L828–897`, `L902–903`): `ecVirtualRep`,
  `ecPoly_eq_repRingCharacter`, `ecPoly_eq_repRingCharacter_of_exists_card_one`.
- §1 (`L423–439`) and §4.2 (`L1165–1270`): `ecNVirtualRep`, `ecNPoly_eq_repRingCharacter`,
  `ecNPoly_eq_repRingCharacter_of_exists_card_eq`, `ecNPoly_eq_zero_of_exists_lt`.
- §5.1 Remark (`L1535–1537`):
  `ecLamPoly_eq_repRingCharacter`, `ecLamPoly_eq_repRingCharacter_div`.
- §3.4 (`L989–997`, `L1021–1036`) and repaired §4.4 (`L1394–1400`, `L1425–1438`):
  `ecPoly_k2_rep`, `ecPoly_k3_rep`, `ecNPoly_k2_rep`, `ecNPoly_k3_rep`.

## Formalization Notes

In `main.tex`, `L902` writes `\Lambda^2 V_i = 0` instead of `\Lambda^2 V_j = 0`; `L1394–1400` and
`L1425–1438` write `(n!)` instead of `(N!)`, and `V_i^{\otimes N}` instead of
`V_i \otimes \Lambda^N V_i` (additionally `L1396` matches the unswapped form while `L1392`
swapped exponents). `ecNPoly_k2_rep` and `ecNPoly_k3_rep` formalize the repaired formulas.
-/

public section

open scoped BigOperators Nat

namespace Papers.arxiv_2604_16255

open CategoryTheory.MonoidalCategory

section CharacterBridges

/-- Evaluating `compEsymm` of degree `d` in component `i` at diagonal entries `(t p.1 p.2 : ℂ)`
recovers the diagonal character of `TauCeti.extPowerFDRep ℂ (n i) d`. -/
theorem eval_compEsymm_diagGL {k : ℕ} (n : Fin k → ℕ) (i : Fin k)
    (t : ∀ j : Fin k, Fin (n j) → ℂˣ) (d : ℕ) :
    MvPolynomial.aeval (fun p ↦ (t p.1 p.2 : ℂ))
        (compEsymm (fun j ↦ Fin (n j)) i ℤ d) =
      (TauCeti.extPowerFDRep ℂ (n i) d).character (TauCeti.diagGL (t i)) := by
  rw [compEsymm_eq_rename, MvPolynomial.aeval_rename, MvPolynomial.aeval_def,
    MvPolynomial.eval₂_eq_eval_map, MvPolynomial.map_esymm]
  change MvPolynomial.eval (fun j ↦ (t i j : ℂ)) (MvPolynomial.esymm (Fin (n i)) ℂ d) = _
  rw [← TauCeti.char_extPowerRep_diagonal ℂ (n i) d (t i), ← FDRep.character_of]

/-- Evaluating `compEsymm` of degree `1` in component `i` at diagonal entries `(t p.1 p.2 : ℂ)`
recovers the diagonal character of the standard representation `TauCeti.stdFDRep ℂ (n i)`. -/
theorem eval_compEsymm_one_diagGL {k : ℕ} (n : Fin k → ℕ) (i : Fin k)
    (t : ∀ j : Fin k, Fin (n j) → ℂˣ) :
    MvPolynomial.aeval (fun p ↦ (t p.1 p.2 : ℂ))
        (compEsymm (fun j ↦ Fin (n j)) i ℤ 1) =
      (TauCeti.stdFDRep ℂ (n i)).character (TauCeti.diagGL (t i)) := by
  rw [compEsymm_one, map_sum, TauCeti.char_stdFDRep, TauCeti.diagGL_coe, Matrix.trace_diagonal]
  simp

/-- The `d`-th power of the degree-`1` elementary symmetric evaluation at diagonal entries
equals the diagonal character of the `d`-th tensor power `TauCeti.tensorPowerFDRep ℂ (n i) d`. -/
theorem eval_compEsymm_one_pow_diagGL {k : ℕ} (n : Fin k → ℕ) (i : Fin k)
    (t : ∀ j : Fin k, Fin (n j) → ℂˣ) (d : ℕ) :
    (MvPolynomial.aeval (fun p ↦ (t p.1 p.2 : ℂ))
        (compEsymm (fun j ↦ Fin (n j)) i ℤ 1)) ^ d =
      (TauCeti.tensorPowerFDRep ℂ (n i) d).character (TauCeti.diagGL (t i)) := by
  rw [eval_compEsymm_one_diagGL, TauCeti.char_stdFDRep, TauCeti.char_tensorPowerFDRep]

/-- The representation ring character of an external tensor product `FDRep.externalPiTensor W`
factors as the product of the componentwise characters. -/
theorem repRingCharacter_externalPiTensor {k : ℕ} (n : Fin k → ℕ)
    (W : ∀ i : Fin k, FDRep ℂ (GL (Fin (n i)) ℂ)) (g : ∀ i : Fin k, GL (Fin (n i)) ℂ) :
    TauCeti.repRingCharacter ℂ (∀ i : Fin k, GL (Fin (n i)) ℂ)
        (TauCeti.SplitK0.of (FDRep.externalPiTensor W)) g =
      ∏ i : Fin k, (W i).character (g i) := by
  rw [TauCeti.repRingCharacter_of, ← FDRep.character_ρ,
    Representation.char_iso (FDRep.externalPiTensorEquiv W), Representation.char_externalPiTensor]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact FDRep.character_ρ (W i) (g i)

/-- The character of the `d`-th exterior power of `ℂ^n` vanishes identically whenever `n < d`. -/
theorem char_extPowerFDRep_eq_zero_of_lt {n d : ℕ} (h : n < d) :
    (TauCeti.extPowerFDRep ℂ n d).character = 0 := by
  ext g
  have hlt : Module.finrank ℂ (Fin n → ℂ) < d := by simpa using h
  have hsub : Subsingleton (⋀[ℂ]^d (Fin n → ℂ)) :=
    ⟨fun x y ↦ by
      rw [exteriorPower.eq_zero_of_finrank_lt d hlt x,
        exteriorPower.eq_zero_of_finrank_lt d hlt y]⟩
  have hmap : (TauCeti.extPowerFDRep ℂ n d).ρ g = 0 :=
    LinearMap.ext fun x ↦ @Subsingleton.elim _ hsub _ _
  change LinearMap.trace ℂ _ ((TauCeti.extPowerFDRep ℂ n d).ρ g) = 0
  rw [hmap, map_zero]

end CharacterBridges

section EventuallyConstantRep

/-- Virtual representation of `∏ i, GL (Fin (n i)) ℂ` whose character matches the eventually
constant generating polynomial `ecPoly`. -/
noncomputable def ecVirtualRep {k : ℕ} [NeZero k] (n : Fin k → ℕ) :
    TauCeti.repRing ℂ (∀ i : Fin k, GL (Fin (n i)) ℂ) :=
  TauCeti.SplitK0.of
      (FDRep.externalPiTensor fun i ↦ TauCeti.tensorPowerFDRep ℂ (n i) (n (i - 1))) -
    ((2 : ℤ) ^ k) • TauCeti.SplitK0.of
      (FDRep.externalPiTensor fun i ↦
        TauCeti.tensorPowerFDRep ℂ (n i) (n (i - 1) - 2) ⊗ TauCeti.extPowerFDRep ℂ (n i) 2)

/-- Definitional expansion of `ecVirtualRep`. -/
theorem ecVirtualRep_def {k : ℕ} [NeZero k] (n : Fin k → ℕ) :
    ecVirtualRep n =
      TauCeti.SplitK0.of
          (FDRep.externalPiTensor fun i ↦ TauCeti.tensorPowerFDRep ℂ (n i) (n (i - 1))) -
        ((2 : ℤ) ^ k) • TauCeti.SplitK0.of
          (FDRep.externalPiTensor fun i ↦
            TauCeti.tensorPowerFDRep ℂ (n i) (n (i - 1) - 2) ⊗
              TauCeti.extPowerFDRep ℂ (n i) 2) := by
  rfl

/-- Representation-theoretic formula for `ecPoly` on diagonal matrices when `∀ i, 2 ≤ n i`. -/
theorem ecPoly_eq_repRingCharacter {k : ℕ} [NeZero k] (n : Fin k → ℕ)
    (hn : ∀ i : Fin k, 2 ≤ n i) (t : ∀ i : Fin k, Fin (n i) → ℂˣ) :
    MvPolynomial.aeval (fun p ↦ (t p.1 p.2 : ℂ)) (ecPoly (fun i ↦ Fin (n i))) =
      TauCeti.repRingCharacter ℂ (∀ i : Fin k, GL (Fin (n i)) ℂ)
        (ecVirtualRep n) (fun i ↦ TauCeti.diagGL (t i)) := by
  rw [ecPoly_eq_multisymm (fun i ↦ Fin (n i)) (fun i ↦ by simpa using hn i)]
  simp only [map_mul, map_sub, map_prod, map_pow, map_ofNat, Fintype.card_fin]
  rw [mul_sub, ecVirtualRep_def, map_sub, map_zsmul]
  change _ =
    TauCeti.repRingCharacter ℂ _ _ (fun i ↦ TauCeti.diagGL (t i)) -
      ((2 : ℤ) ^ k) • TauCeti.repRingCharacter ℂ _ _ (fun i ↦ TauCeti.diagGL (t i))
  rw [repRingCharacter_externalPiTensor, repRingCharacter_externalPiTensor, zsmul_eq_mul]
  congr 1
  · rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← pow_add, Nat.sub_add_cancel (hn (i - 1)), eval_compEsymm_one_pow_diagGL]
  · rw [mul_left_comm, ← Finset.prod_mul_distrib]
    push_cast
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [eval_compEsymm_one_pow_diagGL, eval_compEsymm_diagGL, FDRep.char_tensor, Pi.mul_apply]

/-- Boundary remark for `ecPoly` when all components are nonempty and at least one component has
cardinality `1`: the exterior square character on that component vanishes and `ecPoly` equals the
character of the positive tensor-power representation alone. -/
theorem ecPoly_eq_repRingCharacter_of_exists_card_one {k : ℕ} [NeZero k] (n : Fin k → ℕ)
    (hne : ∀ i : Fin k, 1 ≤ n i) (hj : ∃ j : Fin k, n j = 1)
    (t : ∀ i : Fin k, Fin (n i) → ℂˣ) :
    (∃ j : Fin k, n j = 1 ∧ (TauCeti.extPowerFDRep ℂ (n j) 2).character = 0) ∧
      MvPolynomial.aeval (fun p ↦ (t p.1 p.2 : ℂ)) (ecPoly (fun i ↦ Fin (n i))) =
        TauCeti.repRingCharacter ℂ (∀ i : Fin k, GL (Fin (n i)) ℂ)
          (TauCeti.SplitK0.of
            (FDRep.externalPiTensor fun i ↦ TauCeti.tensorPowerFDRep ℂ (n i) (n (i - 1))))
          (fun i ↦ TauCeti.diagGL (t i)) := by
  obtain ⟨j, hj1⟩ := hj
  refine ⟨⟨j, hj1, char_extPowerFDRep_eq_zero_of_lt (by omega)⟩, ?_⟩
  rw [ecPoly_eq_of_exists_card_one (fun i ↦ Fin (n i)) (fun i ↦ by simpa using hne i)
      ⟨j, by simpa using hj1⟩,
    map_prod, repRingCharacter_externalPiTensor]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [map_pow, Fintype.card_fin, eval_compEsymm_one_pow_diagGL]

/-- Unified diagonal character formula for `ecPoly` valid for all nonempty components
`1 ≤ n i`. -/
theorem ecPoly_eq_repRingCharacter_of_one_le {k : ℕ} [NeZero k] (n : Fin k → ℕ)
    (hne : ∀ i : Fin k, 1 ≤ n i) (t : ∀ i : Fin k, Fin (n i) → ℂˣ) :
    MvPolynomial.aeval (fun p ↦ (t p.1 p.2 : ℂ)) (ecPoly (fun i ↦ Fin (n i))) =
      TauCeti.repRingCharacter ℂ (∀ i : Fin k, GL (Fin (n i)) ℂ)
        (ecVirtualRep n) (fun i ↦ TauCeti.diagGL (t i)) := by
  by_cases h2 : ∀ i : Fin k, 2 ≤ n i
  · exact ecPoly_eq_repRingCharacter n h2 t
  · push Not at h2
    obtain ⟨j, hjlt⟩ := h2
    have hj1 : n j = 1 := by have := hne j; omega
    have hpos := (ecPoly_eq_repRingCharacter_of_exists_card_one n hne ⟨j, hj1⟩ t).2
    rw [hpos, ecVirtualRep_def, map_sub, map_zsmul]
    change TauCeti.repRingCharacter ℂ _ _ (fun i ↦ TauCeti.diagGL (t i)) =
      TauCeti.repRingCharacter ℂ _ _ (fun i ↦ TauCeti.diagGL (t i)) -
        ((2 : ℤ) ^ k) • TauCeti.repRingCharacter ℂ _ _ (fun i ↦ TauCeti.diagGL (t i))
    rw [repRingCharacter_externalPiTensor, repRingCharacter_externalPiTensor]
    have hzero :
        ∏ i : Fin k,
            (TauCeti.tensorPowerFDRep ℂ (n i) (n (i - 1) - 2) ⊗
              TauCeti.extPowerFDRep ℂ (n i) 2).character (TauCeti.diagGL (t i)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by
        rw [FDRep.char_tensor, Pi.mul_apply, char_extPowerFDRep_eq_zero_of_lt (by omega),
          Pi.zero_apply, mul_zero])
    rw [hzero, smul_zero, sub_zero]

end EventuallyConstantRep

section EventuallyNCyclicRep

/-- Virtual representation of `∏ i, GL (Fin (n i)) ℂ` whose scaled character matches the
eventually `N`-cyclic generating polynomial `ecNPoly`. -/
noncomputable def ecNVirtualRep {k : ℕ} [NeZero k] (N : ℕ) (n : Fin k → ℕ) :
    TauCeti.repRing ℂ (∀ i : Fin k, GL (Fin (n i)) ℂ) :=
  TauCeti.SplitK0.of
      (FDRep.externalPiTensor fun i ↦
        TauCeti.tensorPowerFDRep ℂ (n i) (n (i - 1) - N) ⊗ TauCeti.extPowerFDRep ℂ (n i) N) -
    (((N : ℤ) + 1) ^ k) • TauCeti.SplitK0.of
      (FDRep.externalPiTensor fun i ↦
        TauCeti.tensorPowerFDRep ℂ (n i) (n (i - 1) - (N + 1)) ⊗
          TauCeti.extPowerFDRep ℂ (n i) (N + 1))

/-- Definitional expansion of `ecNVirtualRep`. -/
theorem ecNVirtualRep_def {k : ℕ} [NeZero k] (N : ℕ) (n : Fin k → ℕ) :
    ecNVirtualRep N n =
      TauCeti.SplitK0.of
          (FDRep.externalPiTensor fun i ↦
            TauCeti.tensorPowerFDRep ℂ (n i) (n (i - 1) - N) ⊗ TauCeti.extPowerFDRep ℂ (n i) N) -
        (((N : ℤ) + 1) ^ k) • TauCeti.SplitK0.of
          (FDRep.externalPiTensor fun i ↦
            TauCeti.tensorPowerFDRep ℂ (n i) (n (i - 1) - (N + 1)) ⊗
              TauCeti.extPowerFDRep ℂ (n i) (N + 1)) := by
  rfl

/-- Representation-theoretic formula for `ecNPoly` on diagonal matrices when `0 < N` and
`∀ i, N + 1 ≤ n i`. -/
theorem ecNPoly_eq_repRingCharacter {k : ℕ} [NeZero k] (n : Fin k → ℕ) {N : ℕ} (hN : 0 < N)
    (hn : ∀ i : Fin k, N + 1 ≤ n i) (t : ∀ i : Fin k, Fin (n i) → ℂˣ) :
    MvPolynomial.aeval (fun p ↦ (t p.1 p.2 : ℂ)) (ecNPoly (fun i ↦ Fin (n i)) N) =
      ((N ! ^ (k - 1) * (N - 1)! : ℕ) : ℂ) *
        TauCeti.repRingCharacter ℂ (∀ i : Fin k, GL (Fin (n i)) ℂ)
          (ecNVirtualRep N n) (fun i ↦ TauCeti.diagGL (t i)) := by
  rw [ecNPoly_eq_multisymm (fun i ↦ Fin (n i)) hN (fun i ↦ by simpa using hn i)]
  simp only [map_mul, map_sub, map_prod, map_pow, map_add, map_one, map_intCast,
    Fintype.card_fin]
  have hfac :
      (((N ! : ℤ) ^ k / (N : ℤ) : ℤ) : ℂ) = ((N ! ^ (k - 1) * (N - 1)! : ℕ) : ℂ) := by
    rw [factorial_pow_div_eq hN]
    push_cast
    rfl
  rw [hfac, mul_assoc, mul_sub, ecNVirtualRep_def, map_sub, map_zsmul]
  change _ = _ *
    (TauCeti.repRingCharacter ℂ _ _ (fun i ↦ TauCeti.diagGL (t i)) -
      (((N : ℤ) + 1) ^ k) • TauCeti.repRingCharacter ℂ _ _ (fun i ↦ TauCeti.diagGL (t i)))
  rw [repRingCharacter_externalPiTensor, repRingCharacter_externalPiTensor, zsmul_eq_mul]
  congr 2
  · rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [FDRep.char_tensor, Pi.mul_apply, ← eval_compEsymm_one_pow_diagGL,
      ← eval_compEsymm_diagGL]
    have hexp : n (i - 1) - (N + 1) + 1 = n (i - 1) - N := by have := hn (i - 1); omega
    rw [← mul_assoc, ← pow_succ, hexp]
  · rw [mul_left_comm, ← Finset.prod_mul_distrib]
    push_cast
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [eval_compEsymm_one_pow_diagGL, eval_compEsymm_diagGL, FDRep.char_tensor, Pi.mul_apply]

/-- Boundary remark for `ecNPoly` when `0 < N`, `∀ i, N ≤ n i`, and `∃ j, n j = N`:
the `(N + 1)`-th exterior power vanishes on component `j`, and `ecNPoly` matches the positive
virtual representation with no `N + 1` truncation term. -/
theorem ecNPoly_eq_repRingCharacter_of_exists_card_eq {k : ℕ} [NeZero k] (n : Fin k → ℕ)
    {N : ℕ} (hN : 0 < N) (hn : ∀ i : Fin k, N ≤ n i) (hj : ∃ j : Fin k, n j = N)
    (t : ∀ i : Fin k, Fin (n i) → ℂˣ) :
    (∃ j : Fin k, n j = N ∧ (TauCeti.extPowerFDRep ℂ (n j) (N + 1)).character = 0) ∧
      MvPolynomial.aeval (fun p ↦ (t p.1 p.2 : ℂ)) (ecNPoly (fun i ↦ Fin (n i)) N) =
        ((N ! ^ (k - 1) * (N - 1)! : ℕ) : ℂ) *
          TauCeti.repRingCharacter ℂ (∀ i : Fin k, GL (Fin (n i)) ℂ)
            (TauCeti.SplitK0.of
              (FDRep.externalPiTensor fun i ↦
                TauCeti.tensorPowerFDRep ℂ (n i) (n (i - 1) - N) ⊗
                  TauCeti.extPowerFDRep ℂ (n i) N))
            (fun i ↦ TauCeti.diagGL (t i)) := by
  obtain ⟨j, hjN⟩ := hj
  refine ⟨⟨j, hjN, char_extPowerFDRep_eq_zero_of_lt (by omega)⟩, ?_⟩
  rw [ecNPoly_eq_of_exists_card_eq (fun i ↦ Fin (n i)) hN (fun i ↦ by simpa using hn i)
      ⟨j, by simpa using hjN⟩,
    map_mul, map_intCast, map_prod, repRingCharacter_externalPiTensor]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [map_mul, map_pow, Fintype.card_fin]
  rw [eval_compEsymm_one_pow_diagGL, eval_compEsymm_diagGL, FDRep.char_tensor, Pi.mul_apply]

/-- When some component has cardinality strictly less than `N`, `ecNPoly` vanishes identically. -/
theorem ecNPoly_eq_zero_of_exists_lt {k : ℕ} [NeZero k] (n : Fin k → ℕ) (N : ℕ)
    (hj : ∃ j : Fin k, n j < N) :
    ecNPoly (fun i ↦ Fin (n i)) N = 0 :=
  (ecNPoly_eq_zero_of_exists_card_lt (fun i ↦ Fin (n i)) N
    (by simpa [Fintype.card_fin] using hj)).2

end EventuallyNCyclicRep

section EventuallyLamCyclicRep

private lemma prod_Icc_count_ne_zero {N : ℕ} (lam : Nat.Partition N) :
    (∏ l ∈ Finset.Icc 1 N, (l : ℂ) ^ (lam.parts.count l) * ((lam.parts.count l)! : ℂ)) ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun l hl ↦ mul_ne_zero ?_ ?_
  · exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hl).1; omega))
  · exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)

/-- Representation-theoretic formula for `ecLamPoly` via the ratio identity with `ecNPoly`
(`(∏ l, l^{m_l} m_l!) * P_λ = (N!)^k * χ(ecNVirtualRep N n)`). -/
theorem ecLamPoly_eq_repRingCharacter {k : ℕ} [NeZero k] (n : Fin k → ℕ) {N : ℕ} (hN : 0 < N)
    (lam : Nat.Partition N) (hn : ∀ i : Fin k, N + 1 ≤ n i)
    (t : ∀ i : Fin k, Fin (n i) → ℂˣ) :
    ((∏ l ∈ Finset.Icc 1 N, l ^ (lam.parts.count l) * (lam.parts.count l)! : ℕ) : ℂ) *
        MvPolynomial.aeval (fun p ↦ (t p.1 p.2 : ℂ))
          (ecLamPoly (fun i ↦ Fin (n i)) lam) =
      ((N ! ^ k : ℕ) : ℂ) *
        TauCeti.repRingCharacter ℂ (∀ i : Fin k, GL (Fin (n i)) ℂ)
          (ecNVirtualRep N n) (fun i ↦ TauCeti.diagGL (t i)) := by
  have hratio := congrArg
    (MvPolynomial.aeval (fun p : Σ i : Fin k, Fin (n i) ↦ (t p.1 p.2 : ℂ)))
    (plambda_pn_ratio_nsmul (fun i ↦ Fin (n i)) hN lam)
  simp only [nsmul_eq_mul, map_mul, map_natCast] at hratio
  rw [hratio, ecNPoly_eq_repRingCharacter n hN hn t, ← mul_assoc]
  congr 1
  have hnat : N * (N ! ^ (k - 1) * (N - 1)!) = N ! ^ k := by
    have hk : k = (k - 1) + 1 := (Nat.sub_add_cancel (NeZero.pos k)).symm
    rw [mul_left_comm, Nat.mul_factorial_pred hN.ne', ← pow_succ, ← hk]
  exact_mod_cast hnat

/-- Quotient form over `ℂ` of the virtual-character formula for `ecLamPoly`. -/
theorem ecLamPoly_eq_repRingCharacter_div {k : ℕ} [NeZero k] (n : Fin k → ℕ) {N : ℕ}
    (hN : 0 < N) (lam : Nat.Partition N) (hn : ∀ i : Fin k, N + 1 ≤ n i)
    (t : ∀ i : Fin k, Fin (n i) → ℂˣ) :
    MvPolynomial.aeval (fun p ↦ (t p.1 p.2 : ℂ)) (ecLamPoly (fun i ↦ Fin (n i)) lam) =
      (((N ! ^ k : ℕ) : ℂ) /
          ∏ l ∈ Finset.Icc 1 N,
            (l : ℂ) ^ (lam.parts.count l) * ((lam.parts.count l)! : ℂ)) *
        TauCeti.repRingCharacter ℂ (∀ i : Fin k, GL (Fin (n i)) ℂ)
          (ecNVirtualRep N n) (fun i ↦ TauCeti.diagGL (t i)) := by
  have hne :
      (∏ l ∈ Finset.Icc 1 N,
        (l : ℂ) ^ (lam.parts.count l) * ((lam.parts.count l)! : ℂ)) ≠ 0 :=
    prod_Icc_count_ne_zero lam
  have heq := ecLamPoly_eq_repRingCharacter n hN lam hn t
  push_cast at heq
  rw [div_mul_eq_mul_div, eq_div_iff hne, mul_comm]
  push_cast
  exact heq

end EventuallyLamCyclicRep

section ExamplesRep

private lemma fin3_cons_two {α : Fin 3 → Sort*} (a : α 0) (b : α 1) (c : α 2) :
    Fin.cons a (Fin.cons b (Fin.cons c finZeroElim)) 2 = c := rfl

/-- Example `k = 2`: representation-theoretic virtual-character expression for `ecPoly`. -/
theorem ecPoly_k2_rep (n : Fin 2 → ℕ) (hn : ∀ i : Fin 2, 2 ≤ n i)
    (t : ∀ i : Fin 2, Fin (n i) → ℂˣ) :
    MvPolynomial.aeval (fun p ↦ (t p.1 p.2 : ℂ)) (ecPoly (fun i ↦ Fin (n i))) =
      TauCeti.repRingCharacter ℂ (∀ i : Fin 2, GL (Fin (n i)) ℂ)
        (TauCeti.SplitK0.of
            (FDRep.externalPiTensor (k := ℂ) (G := fun i : Fin 2 ↦ GL (Fin (n i)) ℂ)
              (Fin.cons (TauCeti.tensorPowerFDRep ℂ (n 0) (n 1 - 2))
                (Fin.cons (TauCeti.tensorPowerFDRep ℂ (n 1) (n 0 - 2)) finZeroElim))) *
          (TauCeti.SplitK0.of
              (FDRep.externalPiTensor (k := ℂ) (G := fun i : Fin 2 ↦ GL (Fin (n i)) ℂ)
                (Fin.cons (TauCeti.tensorPowerFDRep ℂ (n 0) 2)
                  (Fin.cons (TauCeti.tensorPowerFDRep ℂ (n 1) 2) finZeroElim))) -
            (4 : ℤ) • TauCeti.SplitK0.of
              (FDRep.externalPiTensor (k := ℂ) (G := fun i : Fin 2 ↦ GL (Fin (n i)) ℂ)
                (Fin.cons (TauCeti.extPowerFDRep ℂ (n 0) 2)
                  (Fin.cons (TauCeti.extPowerFDRep ℂ (n 1) 2) finZeroElim)))))
        (fun i ↦ TauCeti.diagGL (t i)) := by
  rw [ecPoly_k2 (fun i ↦ Fin (n i)) (fun i ↦ by simpa using hn i)]
  simp only [map_mul, map_sub, map_pow, map_ofNat, Fintype.card_fin]
  rw [map_zsmul]
  change _ =
    TauCeti.repRingCharacter ℂ _ _ (fun i ↦ TauCeti.diagGL (t i)) *
      (TauCeti.repRingCharacter ℂ _ _ (fun i ↦ TauCeti.diagGL (t i)) -
        (4 : ℤ) • TauCeti.repRingCharacter ℂ _ _ (fun i ↦ TauCeti.diagGL (t i)))
  rw [repRingCharacter_externalPiTensor, repRingCharacter_externalPiTensor,
    repRingCharacter_externalPiTensor, Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_two,
    zsmul_eq_mul]
  simp only [Fin.cons_zero, Fin.cons_one, ← eval_compEsymm_one_pow_diagGL,
    ← eval_compEsymm_diagGL]
  norm_num [mul_assoc]

/-- Example `k = 3`: representation-theoretic virtual-character expression for `ecPoly`. -/
theorem ecPoly_k3_rep (n : Fin 3 → ℕ) (hn : ∀ i : Fin 3, 2 ≤ n i)
    (t : ∀ i : Fin 3, Fin (n i) → ℂˣ) :
    MvPolynomial.aeval (fun p ↦ (t p.1 p.2 : ℂ)) (ecPoly (fun i ↦ Fin (n i))) =
      TauCeti.repRingCharacter ℂ (∀ i : Fin 3, GL (Fin (n i)) ℂ)
        (TauCeti.SplitK0.of
            (FDRep.externalPiTensor (k := ℂ) (G := fun i : Fin 3 ↦ GL (Fin (n i)) ℂ)
              (Fin.cons (TauCeti.tensorPowerFDRep ℂ (n 0) (n 2 - 2))
                (Fin.cons (TauCeti.tensorPowerFDRep ℂ (n 1) (n 0 - 2))
                  (Fin.cons (TauCeti.tensorPowerFDRep ℂ (n 2) (n 1 - 2)) finZeroElim)))) *
          (TauCeti.SplitK0.of
              (FDRep.externalPiTensor (k := ℂ) (G := fun i : Fin 3 ↦ GL (Fin (n i)) ℂ)
                (Fin.cons (TauCeti.tensorPowerFDRep ℂ (n 0) 2)
                  (Fin.cons (TauCeti.tensorPowerFDRep ℂ (n 1) 2)
                    (Fin.cons (TauCeti.tensorPowerFDRep ℂ (n 2) 2) finZeroElim)))) -
            (8 : ℤ) • TauCeti.SplitK0.of
              (FDRep.externalPiTensor (k := ℂ) (G := fun i : Fin 3 ↦ GL (Fin (n i)) ℂ)
                (Fin.cons (TauCeti.extPowerFDRep ℂ (n 0) 2)
                  (Fin.cons (TauCeti.extPowerFDRep ℂ (n 1) 2)
                    (Fin.cons (TauCeti.extPowerFDRep ℂ (n 2) 2) finZeroElim))))))
        (fun i ↦ TauCeti.diagGL (t i)) := by
  rw [ecPoly_k3 (fun i ↦ Fin (n i)) (fun i ↦ by simpa using hn i)]
  simp only [map_mul, map_sub, map_prod, map_pow, map_ofNat, Fintype.card_fin]
  rw [map_zsmul]
  change _ =
    TauCeti.repRingCharacter ℂ _ _ (fun i ↦ TauCeti.diagGL (t i)) *
      (TauCeti.repRingCharacter ℂ _ _ (fun i ↦ TauCeti.diagGL (t i)) -
        (8 : ℤ) • TauCeti.repRingCharacter ℂ _ _ (fun i ↦ TauCeti.diagGL (t i)))
  rw [repRingCharacter_externalPiTensor, repRingCharacter_externalPiTensor,
    repRingCharacter_externalPiTensor, Fin.prod_univ_three, Fin.prod_univ_three,
    Fin.prod_univ_three, Fin.prod_univ_three, Fin.prod_univ_three, zsmul_eq_mul]
  simp only [Fin.cons_zero, Fin.cons_one, fin3_cons_two, ← eval_compEsymm_one_pow_diagGL,
    ← eval_compEsymm_diagGL]
  norm_num [mul_assoc]

/-- Repaired example `k = 2`: representation-theoretic virtual-character expression for `ecNPoly`,
using coefficient `N ! * (N - 1)!`, unswapped exponents `n 1 - (N + 1)` and `n 0 - (N + 1)`, and
factors `V_i ⊗ Λ^N V_i`. -/
theorem ecNPoly_k2_rep (n : Fin 2 → ℕ) {N : ℕ} (hN : 0 < N)
    (hn : ∀ i : Fin 2, N + 1 ≤ n i) (t : ∀ i : Fin 2, Fin (n i) → ℂˣ) :
    MvPolynomial.aeval (fun p ↦ (t p.1 p.2 : ℂ)) (ecNPoly (fun i ↦ Fin (n i)) N) =
      ((N ! * (N - 1)! : ℕ) : ℂ) *
        TauCeti.repRingCharacter ℂ (∀ i : Fin 2, GL (Fin (n i)) ℂ)
          (TauCeti.SplitK0.of
              (FDRep.externalPiTensor (k := ℂ) (G := fun i : Fin 2 ↦ GL (Fin (n i)) ℂ)
                (Fin.cons (TauCeti.tensorPowerFDRep ℂ (n 0) (n 1 - (N + 1)))
                  (Fin.cons (TauCeti.tensorPowerFDRep ℂ (n 1) (n 0 - (N + 1))) finZeroElim))) *
            (TauCeti.SplitK0.of
                (FDRep.externalPiTensor (k := ℂ) (G := fun i : Fin 2 ↦ GL (Fin (n i)) ℂ)
                  (Fin.cons (TauCeti.stdFDRep ℂ (n 0) ⊗ TauCeti.extPowerFDRep ℂ (n 0) N)
                    (Fin.cons (TauCeti.stdFDRep ℂ (n 1) ⊗ TauCeti.extPowerFDRep ℂ (n 1) N)
                      finZeroElim))) -
              (((N : ℤ) + 1) ^ 2) • TauCeti.SplitK0.of
                (FDRep.externalPiTensor (k := ℂ) (G := fun i : Fin 2 ↦ GL (Fin (n i)) ℂ)
                  (Fin.cons (TauCeti.extPowerFDRep ℂ (n 0) (N + 1))
                    (Fin.cons (TauCeti.extPowerFDRep ℂ (n 1) (N + 1)) finZeroElim)))))
          (fun i ↦ TauCeti.diagGL (t i)) := by
  rw [ecNPoly_k2 (fun i ↦ Fin (n i)) hN (by simpa using hn 0) (by simpa using hn 1)]
  simp only [map_mul, map_sub, map_pow, map_add, map_one, map_intCast, Fintype.card_fin]
  have hfac :
      (((N ! : ℤ) ^ 2 / (N : ℤ) : ℤ) : ℂ) = ((N ! * (N - 1)! : ℕ) : ℂ) := by
    have hdiv := factorial_pow_div_eq (k := 2) hN
    simp only [Nat.reduceSub, pow_one] at hdiv
    rw [hdiv]
    push_cast
    rfl
  rw [hfac, map_zsmul]
  change _ = _ *
    (TauCeti.repRingCharacter ℂ _ _ (fun i ↦ TauCeti.diagGL (t i)) *
      (TauCeti.repRingCharacter ℂ _ _ (fun i ↦ TauCeti.diagGL (t i)) -
        (((N : ℤ) + 1) ^ 2) • TauCeti.repRingCharacter ℂ _ _ (fun i ↦ TauCeti.diagGL (t i))))
  rw [repRingCharacter_externalPiTensor, repRingCharacter_externalPiTensor,
    repRingCharacter_externalPiTensor, Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_two,
    zsmul_eq_mul]
  simp only [Fin.cons_zero, Fin.cons_one, FDRep.char_tensor, Pi.mul_apply,
    ← eval_compEsymm_one_pow_diagGL, ← eval_compEsymm_one_diagGL, ← eval_compEsymm_diagGL]
  push_cast
  ring

/-- Repaired example `k = 3`: representation-theoretic virtual-character expression for `ecNPoly`,
using coefficient `N ! ^ 2 * (N - 1)!`, cyclic exponents `n_{i-1} - (N + 1)`, and factors
`V_i ⊗ Λ^N V_i`. -/
theorem ecNPoly_k3_rep (n : Fin 3 → ℕ) {N : ℕ} (hN : 0 < N)
    (hn : ∀ i : Fin 3, N + 1 ≤ n i) (t : ∀ i : Fin 3, Fin (n i) → ℂˣ) :
    MvPolynomial.aeval (fun p ↦ (t p.1 p.2 : ℂ)) (ecNPoly (fun i ↦ Fin (n i)) N) =
      ((N ! ^ 2 * (N - 1)! : ℕ) : ℂ) *
        TauCeti.repRingCharacter ℂ (∀ i : Fin 3, GL (Fin (n i)) ℂ)
          (TauCeti.SplitK0.of
              (FDRep.externalPiTensor (k := ℂ) (G := fun i : Fin 3 ↦ GL (Fin (n i)) ℂ)
                (Fin.cons (TauCeti.tensorPowerFDRep ℂ (n 0) (n 2 - (N + 1)))
                  (Fin.cons (TauCeti.tensorPowerFDRep ℂ (n 1) (n 0 - (N + 1)))
                    (Fin.cons (TauCeti.tensorPowerFDRep ℂ (n 2) (n 1 - (N + 1)))
                      finZeroElim)))) *
            (TauCeti.SplitK0.of
                (FDRep.externalPiTensor (k := ℂ) (G := fun i : Fin 3 ↦ GL (Fin (n i)) ℂ)
                  (Fin.cons (TauCeti.stdFDRep ℂ (n 0) ⊗ TauCeti.extPowerFDRep ℂ (n 0) N)
                    (Fin.cons (TauCeti.stdFDRep ℂ (n 1) ⊗ TauCeti.extPowerFDRep ℂ (n 1) N)
                      (Fin.cons (TauCeti.stdFDRep ℂ (n 2) ⊗ TauCeti.extPowerFDRep ℂ (n 2) N)
                        finZeroElim)))) -
              (((N : ℤ) + 1) ^ 3) • TauCeti.SplitK0.of
                (FDRep.externalPiTensor (k := ℂ) (G := fun i : Fin 3 ↦ GL (Fin (n i)) ℂ)
                  (Fin.cons (TauCeti.extPowerFDRep ℂ (n 0) (N + 1))
                    (Fin.cons (TauCeti.extPowerFDRep ℂ (n 1) (N + 1))
                      (Fin.cons (TauCeti.extPowerFDRep ℂ (n 2) (N + 1)) finZeroElim))))))
          (fun i ↦ TauCeti.diagGL (t i)) := by
  rw [ecNPoly_k3 (fun i ↦ Fin (n i)) hN (fun i ↦ by simpa using hn i)]
  simp only [map_mul, map_sub, map_prod, map_pow, map_add, map_one, map_intCast,
    Fintype.card_fin]
  have hfac :
      (((N ! : ℤ) ^ 3 / (N : ℤ) : ℤ) : ℂ) = ((N ! ^ 2 * (N - 1)! : ℕ) : ℂ) := by
    have hdiv := factorial_pow_div_eq (k := 3) hN
    simp only [Nat.reduceSub] at hdiv
    rw [hdiv]
    push_cast
    rfl
  rw [hfac, map_zsmul]
  change _ = _ *
    (TauCeti.repRingCharacter ℂ _ _ (fun i ↦ TauCeti.diagGL (t i)) *
      (TauCeti.repRingCharacter ℂ _ _ (fun i ↦ TauCeti.diagGL (t i)) -
        (((N : ℤ) + 1) ^ 3) • TauCeti.repRingCharacter ℂ _ _ (fun i ↦ TauCeti.diagGL (t i))))
  rw [repRingCharacter_externalPiTensor, repRingCharacter_externalPiTensor,
    repRingCharacter_externalPiTensor, Fin.prod_univ_three, Fin.prod_univ_three,
    Fin.prod_univ_three, Fin.prod_univ_three, Fin.prod_univ_three, zsmul_eq_mul]
  simp only [Fin.cons_zero, Fin.cons_one, fin3_cons_two, FDRep.char_tensor, Pi.mul_apply,
    ← eval_compEsymm_one_pow_diagGL, ← eval_compEsymm_one_diagGL, ← eval_compEsymm_diagGL]
  push_cast
  ring

end ExamplesRep

end Papers.arxiv_2604_16255

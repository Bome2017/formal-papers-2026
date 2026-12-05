module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin T. Luu, "Weyl orbit particles",
   arXiv:2606.23887, https://arxiv.org/abs/2606.23887, DOI:
   https://doi.org/10.1088/1751-8121/ae02cd. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.LinearAlgebra.RootSystem.ClassicalTypeD
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.D.Basic
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.LieAlgebra.BaseChange
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Group

import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Assembly
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Rational

/-!
# Pinned Type-$D_{2n}$ Setup and the Reflection Element $\sigma = \sigma_+ \sigma_-$

This module sets up the pinned complex root system `typeDRootSystem n hn` of type $D_{2n}$
($n \ge 2$), Bourbaki simple-root indices `typeDSimpleIdx`, the reflection root
$\beta = e_n + e_{n+1}$ (`typeDBeta`), and the representative $\sigma = \sigma_+ \sigma_-$
(`typeDSigma`) of the conjugacy class $D_{2n}(a_{n-1})$ from Section 3 of Martin T. Luu,
*Weyl orbit particles* (`arXiv:2606.23887`, `JPA-Toda-mathematics-revised.tex`).

## Main declarations

* `Papers.arxiv_2606_23887.typeDValid`, `Papers.arxiv_2606_23887.typeDRootSystem`,
  `Papers.arxiv_2606_23887.typeDSimpleIdx`, `Papers.arxiv_2606_23887.typeDBeta`:
  the pinned type-$D_{2n}$ root system over `ℂ`, simple-root indices, and $\beta = e_n + e_{n+1}$.
* `Papers.arxiv_2606_23887.typeDBeta_root_eq_sum`: simple-root expansion
  $\beta = \alpha_n + 2\sum_{i=n+1}^{2n-2}\alpha_i + \alpha_{2n-1} + \alpha_{2n}$.
* `Papers.arxiv_2606_23887.typeDRootSystem_root_apply`,
  `Papers.arxiv_2606_23887.typeDRootSystem_pairing_eq_dotProduct`,
  `Papers.arxiv_2606_23887.typeDRootSystem_reflectionPerm_eq`: root coordinates, pairing, and
  reflection permutation formulas in terms of `TypeDRoot (2 * n)`.
* `Papers.arxiv_2606_23887.typeDSigmaPlus`, `Papers.arxiv_2606_23887.typeDSigmaMinus`,
  `Papers.arxiv_2606_23887.typeDSigma`: the product $\sigma = \sigma_+ \sigma_-$ together with
  pairwise orthogonality of its commuting reflection factors.

## Source correspondence

* `\label{orbit-lemma}` (`JPA-Toda-mathematics-revised.tex:356-365`) and
  `JPA-Toda-mathematics-revised.tex:424-427`: definitions of $\beta$, $\sigma_+$, $\sigma_-$,
  and $\sigma$.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2606_23887

open TauCeti TauCeti.DynkinType RootPairing

private abbrev eVec {m : ℕ} (k : Fin m) : Fin m → ℤ := Pi.single k 1

/-! ### 1. Pinned Type-$D_{2n}$ Root System, Simple Roots, and $\beta$ -/

section RootSystemSetup

/-- For `n ≥ 2`, the Dynkin type `D (2 * n)` is valid (`2 * n ≥ 4`). -/
theorem typeDValid {n : ℕ} (hn : 2 ≤ n) : (DynkinType.D (2 * n)).Valid :=
  valid_D.mpr (by omega)

/-- The canonical complex root system of type `D_{2n}` obtained by base change of the pinned
simply connected integral root datum (`n ≥ 2`). -/
noncomputable abbrev typeDRootSystem (n : ℕ) (hn : 2 ≤ n) :=
  (DynkinType.D (2 * n)).rootSystemBaseChange (typeDValid hn) ℂ

theorem typeDRootSystem_def (n : ℕ) (hn : 2 ≤ n) :
    typeDRootSystem n hn = (DynkinType.D (2 * n)).rootSystemBaseChange (typeDValid hn) ℂ := rfl

/-- The index of the `i`-th Bourbaki simple root (`0`-based `i : Fin (2 * n)`, corresponding to
`\alpha_{i+1}` in Bourbaki numbering) in `typeDRootSystem n hn`. -/
def typeDSimpleIdx (n : ℕ) (hn : 2 ≤ n) (i : Fin (2 * n)) :
    Fin (DynkinType.D (2 * n)).numRoots :=
  (DynkinType.D (2 * n)).simpleIndex (typeDValid hn) i

theorem typeDSimpleIdx_def (n : ℕ) (hn : 2 ≤ n) (i : Fin (2 * n)) :
    typeDSimpleIdx n hn i = (DynkinType.D (2 * n)).simpleIndex (typeDValid hn) i := rfl

@[simp] theorem typeDSimpleIdx_val (n : ℕ) (hn : 2 ≤ n) (i : Fin (2 * n)) :
    (typeDSimpleIdx n hn i : ℕ) = i :=
  TauCeti.DynkinType.simpleIndex_val (DynkinType.D (2 * n)) (typeDValid hn) i

theorem typeDSimpleIdx_injective (n : ℕ) (hn : 2 ≤ n) :
    Function.Injective (typeDSimpleIdx n hn) := fun _ _ hij ↦
  Fin.ext (by simpa [typeDSimpleIdx_val] using congrArg Fin.val hij)

private lemma typeDSimpleIdx_eq_typeDSimpleIndex (n : ℕ) (hn : 2 ≤ n) (i : Fin (2 * n)) :
    typeDSimpleIdx n hn i = typeDSimpleIndex (2 * n) (by omega) i :=
  Fin.ext (by rw [typeDSimpleIdx_val, typeDSimpleIndex_val])

@[simp] theorem typeDRootEquiv_typeDSimpleIdx (n : ℕ) (hn : 2 ≤ n) (i : Fin (2 * n)) :
    (typeDRootEquiv (2 * n) (by omega) (typeDSimpleIdx n hn i)).1 =
      typeDSimpleRoot (2 * n) (by omega) i := by
  rw [typeDSimpleIdx_eq_typeDSimpleIndex, typeDRootEquiv_apply_typeDSimpleIndex]

/-- Vector form `e_k - e_{k+1}` of simple root index `k` when `k + 1 < 2 * n`. -/
theorem typeDSimpleIdx_vec_of_lt (n : ℕ) (hn : 2 ≤ n) {k : ℕ} (hk : k + 1 < 2 * n) :
    (typeDRootEquiv (2 * n) (by omega) (typeDSimpleIdx n hn ⟨k, by omega⟩)).1 =
      Pi.single (⟨k, by omega⟩ : Fin (2 * n)) (1 : ℤ) -
        Pi.single (⟨k + 1, hk⟩ : Fin (2 * n)) (1 : ℤ) := by
  rw [typeDRootEquiv_typeDSimpleIdx,
    typeDSimpleRoot_of_add_one_lt (by omega) (i := ⟨k, by omega⟩) (by simpa using hk)]

/-- The root-coroot pairing of `typeDSimplyConnectedRootDatum m hm` equals the classical dot
product of the underlying `TypeDRoot m` vectors. -/
theorem pairing_typeDSimplyConnectedRootDatum_eq_dotProduct {m : ℕ} (hm : 4 ≤ m)
    (k l : Fin (2 * m * (m - 1))) :
    (typeDSimplyConnectedRootDatum m hm).pairing k l =
      (typeDRootEquiv m hm k).1 ⬝ᵥ (typeDRootEquiv m hm l).1 := by
  rw [← root_coroot_eq_pairing, toLinearMap_typeDSimplyConnectedRootDatum]
  have hsum : ∑ j : Fin m,
      ((typeDSimplyConnectedRootDatum m hm).root k j) *
        ((typeDSimplyConnectedRootDatum m hm).coroot l j) =
      (typeDRootEquiv m hm k).1 ⬝ᵥ ∑ j : Fin m,
        typeDSimpleRootCoordinates m hm (typeDRootEquiv m hm l) j •
          typeDSimpleRoot m hm j := by
    rw [dotProduct_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [root_typeDSimplyConnectedRootDatum, coroot_typeDSimplyConnectedRootDatum,
      dotProduct_smul, smul_eq_mul, mul_comm]
  change (typeDSimplyConnectedRootDatum m hm).root k ⬝ᵥ
      (typeDSimplyConnectedRootDatum m hm).coroot l = _
  rw [dotProduct] at hsum ⊢
  rw [hsum, sum_smul_typeDSimpleRootCoordinates hm (even_sum_typeDRoot _)]
  rfl

/-- Every root of `typeDRootSystem n hn` in fundamental-weight coordinates is given by dotting its
classical `TypeDRoot (2 * n)` vector against the Bourbaki simple roots. -/
theorem typeDRootSystem_root_apply (n : ℕ) (hn : 2 ≤ n)
    (k : Fin (DynkinType.D (2 * n)).numRoots) (j : Fin (2 * n)) :
    (typeDRootSystem n hn).root k j =
      (((typeDRootEquiv (2 * n) (by omega) k).1 ⬝ᵥ
        typeDSimpleRoot (2 * n) (by omega) j : ℤ) : ℂ) := by
  have hbc : (typeDRootSystem n hn).root k =
      Pi.algebraMap (Fin (DynkinType.D (2 * n)).rank) ℚ ℂ
        (((DynkinType.D (2 * n)).rationalRootSystem (typeDValid hn)).root k) :=
    TauCeti.root_rootPairingBaseChange ℂ _ _ k
  let j' : Fin (DynkinType.D (2 * n)).rank := j
  have h1 := congrFun hbc j'
  rw [piAlgebraMap_apply, root_rationalRootSystem] at h1
  have hcast :
      (((DynkinType.D (2 * n)).simplyConnectedRootDatum (typeDValid hn)).root k j' : ℤ) =
        (typeDRootEquiv (2 * n) (by omega) k).1 ⬝ᵥ
          typeDSimpleRoot (2 * n) (by omega) j := by
    simp only [simplyConnectedRootDatum_D]
    exact root_typeDSimplyConnectedRootDatum (by omega) k j
  have hcastQ :
      ((((DynkinType.D (2 * n)).simplyConnectedRootDatum (typeDValid hn)).root k j' : ℤ) : ℚ) =
        ((typeDRootEquiv (2 * n) (by omega) k).1 ⬝ᵥ
          typeDSimpleRoot (2 * n) (by omega) j : ℤ) := by
    exact_mod_cast hcast
  change (typeDRootSystem n hn).root k j' = _
  rw [h1, hcastQ]
  simp only [map_intCast]

/-- Coordinate extensionality for roots of `typeDRootSystem n hn` from integer dot products. -/
theorem typeDRootSystem_root_eq_of_dotProduct_eq (n : ℕ) (hn : 2 ≤ n)
    {k : Fin (DynkinType.D (2 * n)).numRoots} {v : Fin (DynkinType.D (2 * n)).rank → ℂ}
    (hv : ∀ j : Fin (2 * n),
      (((typeDRootEquiv (2 * n) (by omega) k).1 ⬝ᵥ
        typeDSimpleRoot (2 * n) (by omega) j : ℤ) : ℂ) = v j) :
    (typeDRootSystem n hn).root k = v := by
  ext j
  exact (typeDRootSystem_root_apply n hn k j).trans (hv j)

/-- The pairing in `typeDRootSystem n hn` is the classical integer dot product cast to `ℂ`. -/
theorem typeDRootSystem_pairing_eq_dotProduct (n : ℕ) (hn : 2 ≤ n)
    (k l : Fin (DynkinType.D (2 * n)).numRoots) :
    (typeDRootSystem n hn).pairing k l =
      (((typeDRootEquiv (2 * n) (by omega) k).1 ⬝ᵥ
        (typeDRootEquiv (2 * n) (by omega) l).1 : ℤ) : ℂ) := by
  have hbc : (typeDRootSystem n hn).pairing k l =
      algebraMap ℚ ℂ
        (((DynkinType.D (2 * n)).rationalRootSystem (typeDValid hn)).pairing k l) :=
    TauCeti.pairing_rootPairingBaseChange ℂ _ _ k l
  rw [pairing_rationalRootSystem] at hbc
  have h1 : ((DynkinType.D (2 * n)).simplyConnectedRootDatum (typeDValid hn)).pairing k l =
      (typeDRootEquiv (2 * n) (by omega) k).1 ⬝ᵥ
        (typeDRootEquiv (2 * n) (by omega) l).1 := by
    simp only [simplyConnectedRootDatum_D]
    exact pairing_typeDSimplyConnectedRootDatum_eq_dotProduct (by omega) k l
  have h1Q :
      ((((DynkinType.D (2 * n)).simplyConnectedRootDatum (typeDValid hn)).pairing k l : ℤ) : ℚ) =
        ((typeDRootEquiv (2 * n) (by omega) k).1 ⬝ᵥ
          (typeDRootEquiv (2 * n) (by omega) l).1 : ℤ) := by
    exact_mod_cast h1
  rw [hbc, h1Q]
  simp only [map_intCast]

/-- Two root indices in `typeDRootSystem n hn` are orthogonal iff their classical vectors have zero
dot product. -/
theorem typeDRootSystem_isOrthogonal_iff (n : ℕ) (hn : 2 ≤ n)
    (k l : Fin (DynkinType.D (2 * n)).numRoots) :
    (typeDRootSystem n hn).IsOrthogonal k l ↔
      (typeDRootEquiv (2 * n) (by omega) k).1 ⬝ᵥ
        (typeDRootEquiv (2 * n) (by omega) l).1 = 0 := by
  rw [RootPairing.IsOrthogonal, typeDRootSystem_pairing_eq_dotProduct,
    typeDRootSystem_pairing_eq_dotProduct, dotProduct_comm (typeDRootEquiv _ _ l).1]
  norm_cast
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h⟩⟩

/-- In `typeDSimplyConnectedRootDatum m hm`, `reflectionPerm` is `typeDRootEquiv`-conjugation of
`typeDRootReflection`. -/
theorem typeDSimplyConnectedRootDatum_reflectionPerm_eq {m : ℕ} (hm : 4 ≤ m)
    (k l : Fin (2 * m * (m - 1))) :
    (typeDSimplyConnectedRootDatum m hm).reflectionPerm k l =
      (typeDRootEquiv m hm).symm
        (typeDRootReflection (typeDRootEquiv m hm k) (typeDRootEquiv m hm l)) := by
  apply (typeDSimplyConnectedRootDatum m hm).root.injective
  ext j
  rw [root_reflectionPerm, reflection_apply_root, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    root_typeDSimplyConnectedRootDatum, root_typeDSimplyConnectedRootDatum,
    root_typeDSimplyConnectedRootDatum, pairing_typeDSimplyConnectedRootDatum_eq_dotProduct,
    Equiv.apply_symm_apply, typeDRootReflection_val, sub_dotProduct, smul_dotProduct, smul_eq_mul]

/-- In `typeDRootSystem n hn`, `reflectionPerm` is `typeDRootEquiv`-conjugation of
`typeDRootReflection`. -/
theorem typeDRootSystem_reflectionPerm_eq (n : ℕ) (hn : 2 ≤ n)
    (k l : Fin (DynkinType.D (2 * n)).numRoots) :
    (typeDRootSystem n hn).reflectionPerm k l =
      (typeDRootEquiv (2 * n) (by omega)).symm
        (typeDRootReflection (typeDRootEquiv (2 * n) (by omega) k)
          (typeDRootEquiv (2 * n) (by omega) l)) := by
  have hbc : (typeDRootSystem n hn).reflectionPerm =
      ((DynkinType.D (2 * n)).rationalRootSystem (typeDValid hn)).reflectionPerm :=
    TauCeti.reflectionPerm_rootPairingBaseChange ℂ _ _
  rw [hbc, reflectionPerm_rationalRootSystem]
  simp only [simplyConnectedRootDatum_D]
  exact typeDSimplyConnectedRootDatum_reflectionPerm_eq (by omega) k l

/-- Telescoping sum of Bourbaki simple roots on `Finset.Ico a b` (`a ≤ b ≤ 2 * n - 1`). -/
theorem sum_Ico_typeDSimpleRoot (n : ℕ) (hn : 2 ≤ n) {a b : ℕ}
    (hab : a ≤ b) (hb : b ≤ 2 * n - 1) :
    ∑ i ∈ Finset.Ico (⟨a, by omega⟩ : Fin (2 * n)) ⟨b, by omega⟩,
        typeDSimpleRoot (2 * n) (by omega) i =
      Pi.single (⟨a, by omega⟩ : Fin (2 * n)) (1 : ℤ) -
        Pi.single (⟨b, by omega⟩ : Fin (2 * n)) (1 : ℤ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction k with
  | zero => simp
  | succ k ih =>
    have hsucc : Finset.Ico (⟨a, by omega⟩ : Fin (2 * n)) ⟨a + (k + 1), by omega⟩ =
        insert ⟨a + k, by omega⟩
          (Finset.Ico (⟨a, by omega⟩ : Fin (2 * n)) ⟨a + k, by omega⟩) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert, Fin.le_def, Fin.lt_def, Fin.ext_iff]
      omega
    have hnotmem : (⟨a + k, by omega⟩ : Fin (2 * n)) ∉
        Finset.Ico (⟨a, by omega⟩ : Fin (2 * n)) ⟨a + k, by omega⟩ := by
      simp [Finset.mem_Ico]
    rw [hsucc, Finset.sum_insert hnotmem, ih (by omega) (by omega),
      typeDSimpleRoot_of_add_one_lt (by omega) (i := ⟨a + k, by omega⟩) (by simp; omega)]
    have hnext : (⟨(⟨a + k, by omega⟩ : Fin (2 * n)).val + 1, by simp; omega⟩ : Fin (2 * n)) =
        ⟨a + (k + 1), by omega⟩ := Fin.ext (by simp; omega)
    rw [hnext]
    change (eVec ⟨a + k, by omega⟩ - eVec ⟨a + (k + 1), by omega⟩) +
      (eVec ⟨a, by omega⟩ - eVec ⟨a + k, by omega⟩) = _
    abel

/-- The extra reflection root `\beta = e_n + e_{n+1}` (`1`-based; `e_{n-1} + e_n` in `0`-based
coordinates) from Lemma `\ref{orbit-lemma}`. -/
noncomputable def typeDBeta (n : ℕ) (hn : 2 ≤ n) : Fin (DynkinType.D (2 * n)).numRoots :=
  (typeDRootEquiv (2 * n) (by omega)).symm
    ⟨(Pi.single ⟨n - 1, by omega⟩ (1 : ℤ) : Fin (2 * n) → ℤ) +
        (Pi.single ⟨n, by omega⟩ (1 : ℤ) : Fin (2 * n) → ℤ), by
      have hne : (⟨n - 1, by omega⟩ : Fin (2 * n)) ≠ ⟨n, by omega⟩ := by
        simp [Fin.ext_iff]; omega
      simp [hne, hne.symm]⟩

@[simp] theorem typeDRootEquiv_typeDBeta (n : ℕ) (hn : 2 ≤ n) :
    (typeDRootEquiv (2 * n) (by omega) (typeDBeta n hn)).1 =
      (Pi.single ⟨n - 1, by omega⟩ (1 : ℤ) : Fin (2 * n) → ℤ) +
        (Pi.single ⟨n, by omega⟩ (1 : ℤ) : Fin (2 * n) → ℤ) := by
  rw [typeDBeta, Equiv.apply_symm_apply]

/-- Expansion `\beta = \alpha_n + 2 \sum_{i=n+1}^{2n-2} \alpha_i + \alpha_{2n-1} + \alpha_{2n}`
in `typeDRootSystem n hn` (`0`-based indices `n - 1`, `Ico n (2 * n - 2)`, `2 * n - 2`,
`2 * n - 1`). -/
theorem typeDBeta_root_eq_sum (n : ℕ) (hn : 2 ≤ n) :
    (typeDRootSystem n hn).root (typeDBeta n hn) =
      (typeDRootSystem n hn).root (typeDSimpleIdx n hn ⟨n - 1, by omega⟩) +
        (2 : ℂ) • ∑ i ∈ Finset.Ico (⟨n, by omega⟩ : Fin (2 * n)) ⟨2 * n - 2, by omega⟩,
          (typeDRootSystem n hn).root (typeDSimpleIdx n hn i) +
        (typeDRootSystem n hn).root (typeDSimpleIdx n hn ⟨2 * n - 2, by omega⟩) +
        (typeDRootSystem n hn).root (typeDSimpleIdx n hn ⟨2 * n - 1, by omega⟩) := by
  have hvec : (typeDRootEquiv (2 * n) (by omega) (typeDBeta n hn)).1 =
      (typeDRootEquiv (2 * n) (by omega) (typeDSimpleIdx n hn ⟨n - 1, by omega⟩)).1 +
        (2 : ℤ) • ∑ i ∈ Finset.Ico (⟨n, by omega⟩ : Fin (2 * n)) ⟨2 * n - 2, by omega⟩,
          (typeDRootEquiv (2 * n) (by omega) (typeDSimpleIdx n hn i)).1 +
        (typeDRootEquiv (2 * n) (by omega) (typeDSimpleIdx n hn ⟨2 * n - 2, by omega⟩)).1 +
        (typeDRootEquiv (2 * n) (by omega) (typeDSimpleIdx n hn ⟨2 * n - 1, by omega⟩)).1 := by
    simp only [typeDRootEquiv_typeDBeta, typeDRootEquiv_typeDSimpleIdx]
    rw [sum_Ico_typeDSimpleRoot n hn (by omega) (by omega),
      typeDSimpleRoot_of_add_one_lt (by omega) (i := ⟨n - 1, by omega⟩) (by simp; omega),
      typeDSimpleRoot_of_add_one_lt (by omega) (i := ⟨2 * n - 2, by omega⟩) (by simp; omega),
      typeDSimpleRoot_of_not_add_one_lt (by omega) (i := ⟨2 * n - 1, by omega⟩) (by simp; omega)]
    have h1 : (⟨(⟨n - 1, by omega⟩ : Fin (2 * n)).val + 1, by simp; omega⟩ : Fin (2 * n)) =
        ⟨n, by omega⟩ := Fin.ext (by simp; omega)
    have h2 : (⟨(⟨2 * n - 2, by omega⟩ : Fin (2 * n)).val + 1, by simp; omega⟩ : Fin (2 * n)) =
        ⟨2 * n - 1, by omega⟩ := Fin.ext (by simp; omega)
    rw [h1, h2]
    change eVec ⟨n - 1, by omega⟩ + eVec ⟨n, by omega⟩ =
      (eVec ⟨n - 1, by omega⟩ - eVec ⟨n, by omega⟩) +
        (2 : ℤ) • (eVec ⟨n, by omega⟩ - eVec ⟨2 * n - 2, by omega⟩) +
        (eVec ⟨2 * n - 2, by omega⟩ - eVec ⟨2 * n - 1, by omega⟩) +
        (eVec ⟨2 * n - 2, by omega⟩ + eVec ⟨2 * n - 1, by omega⟩)
    rw [two_smul]
    abel
  refine typeDRootSystem_root_eq_of_dotProduct_eq n hn fun j ↦ ?_
  rw [hvec]
  simp only [add_dotProduct, smul_dotProduct, sum_dotProduct, smul_eq_mul, Int.cast_add,
    Int.cast_mul, Int.cast_ofNat, Int.cast_sum]
  let j' : Fin (DynkinType.D (2 * n)).rank := j
  change _ =
    ((typeDRootSystem n hn).root (typeDSimpleIdx n hn ⟨n - 1, by omega⟩) +
      (2 : ℂ) • ∑ i ∈ Finset.Ico (⟨n, by omega⟩ : Fin (2 * n)) ⟨2 * n - 2, by omega⟩,
        (typeDRootSystem n hn).root (typeDSimpleIdx n hn i) +
      (typeDRootSystem n hn).root (typeDSimpleIdx n hn ⟨2 * n - 2, by omega⟩) +
      (typeDRootSystem n hn).root (typeDSimpleIdx n hn ⟨2 * n - 1, by omega⟩)) j'
  simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  simp_rw [← typeDRootSystem_root_apply n hn _ j]
  rfl

end RootSystemSetup

/-! ### 2. The Element $\sigma = \sigma_+ \sigma_-$ and Pairwise Orthogonality -/

section SigmaDefinition

/-- The factor `\sigma_+ = r_{\alpha_1} r_{\alpha_3} \cdots r_{\alpha_{2n-1}} r_\beta` in
`(typeDRootSystem n hn).weylGroup` (`0`-based simple indices `2 * k` for `k : Fin n`, times
`ofIdx (typeDBeta n hn)`). -/
noncomputable def typeDSigmaPlus (n : ℕ) (hn : 2 ≤ n) : (typeDRootSystem n hn).weylGroup :=
  (List.ofFn (fun k : Fin n ↦
    weylGroup.ofIdx (typeDRootSystem n hn)
      (typeDSimpleIdx n hn ⟨2 * k.val, by omega⟩))).prod *
    weylGroup.ofIdx (typeDRootSystem n hn) (typeDBeta n hn)

/-- The factor `\sigma_- = r_{\alpha_2} r_{\alpha_4} \cdots r_{\alpha_{2n-2}}` in
`(typeDRootSystem n hn).weylGroup` (`0`-based simple indices `2 * k + 1` for
`k : Fin (n - 1)`). -/
noncomputable def typeDSigmaMinus (n : ℕ) (hn : 2 ≤ n) : (typeDRootSystem n hn).weylGroup :=
  (List.ofFn (fun k : Fin (n - 1) ↦
    weylGroup.ofIdx (typeDRootSystem n hn)
      (typeDSimpleIdx n hn ⟨2 * k.val + 1, by omega⟩))).prod

/-- The representative `\sigma = \sigma_+ \sigma_-` of `D_{2n}(a_{n-1})`. -/
noncomputable def typeDSigma (n : ℕ) (hn : 2 ≤ n) : (typeDRootSystem n hn).weylGroup :=
  typeDSigmaPlus n hn * typeDSigmaMinus n hn

theorem typeDSigmaPlus_def (n : ℕ) (hn : 2 ≤ n) :
    typeDSigmaPlus n hn =
      (List.ofFn (fun k : Fin n ↦
        weylGroup.ofIdx (typeDRootSystem n hn)
          (typeDSimpleIdx n hn ⟨2 * k.val, by omega⟩))).prod *
        weylGroup.ofIdx (typeDRootSystem n hn) (typeDBeta n hn) := rfl

theorem typeDSigmaMinus_def (n : ℕ) (hn : 2 ≤ n) :
    typeDSigmaMinus n hn =
      (List.ofFn (fun k : Fin (n - 1) ↦
        weylGroup.ofIdx (typeDRootSystem n hn)
          (typeDSimpleIdx n hn ⟨2 * k.val + 1, by omega⟩))).prod := rfl

theorem typeDSigma_def (n : ℕ) (hn : 2 ≤ n) :
    typeDSigma n hn = typeDSigmaPlus n hn * typeDSigmaMinus n hn := rfl

private lemma dotProduct_eVec_sub (m : ℕ) (a b c d : Fin m) :
    (eVec a - eVec b) ⬝ᵥ (eVec c - eVec d) =
      (if a = c then (1 : ℤ) else 0) - (if a = d then 1 else 0) -
        ((if b = c then 1 else 0) - (if b = d then 1 else 0)) := by
  simp only [eVec, sub_dotProduct, dotProduct_sub, single_dotProduct, Pi.single_apply]
  ring

private lemma dotProduct_eVec_add_sub (m : ℕ) (a b c d : Fin m) :
    (eVec a + eVec b) ⬝ᵥ (eVec c - eVec d) =
      (if a = c then (1 : ℤ) else 0) - (if a = d then 1 else 0) +
        ((if b = c then 1 else 0) - (if b = d then 1 else 0)) := by
  simp only [eVec, add_dotProduct, dotProduct_sub, single_dotProduct, Pi.single_apply]
  ring

/-- Distinct odd-numbered Bourbaki simple roots (`0`-based indices `2 * k`) are orthogonal. -/
theorem isOrthogonal_typeDSimpleIdx_even (n : ℕ) (hn : 2 ≤ n) {k₁ k₂ : Fin n}
    (hk : k₁ ≠ k₂) :
    (typeDRootSystem n hn).IsOrthogonal
      (typeDSimpleIdx n hn ⟨2 * k₁.val, by omega⟩)
      (typeDSimpleIdx n hn ⟨2 * k₂.val, by omega⟩) := by
  rw [typeDRootSystem_isOrthogonal_iff, typeDSimpleIdx_vec_of_lt n hn (by omega),
    typeDSimpleIdx_vec_of_lt n hn (by omega), dotProduct_eVec_sub]
  have hne : k₁.val ≠ k₂.val := fun h ↦ hk (Fin.ext h)
  simp only [Fin.ext_iff]
  split_ifs <;> omega

/-- Distinct even-numbered Bourbaki simple roots (`0`-based indices `2 * k + 1`) are orthogonal. -/
theorem isOrthogonal_typeDSimpleIdx_odd (n : ℕ) (hn : 2 ≤ n) {k₁ k₂ : Fin (n - 1)}
    (hk : k₁ ≠ k₂) :
    (typeDRootSystem n hn).IsOrthogonal
      (typeDSimpleIdx n hn ⟨2 * k₁.val + 1, by omega⟩)
      (typeDSimpleIdx n hn ⟨2 * k₂.val + 1, by omega⟩) := by
  rw [typeDRootSystem_isOrthogonal_iff, typeDSimpleIdx_vec_of_lt n hn (by omega),
    typeDSimpleIdx_vec_of_lt n hn (by omega), dotProduct_eVec_sub]
  have hne : k₁.val ≠ k₂.val := fun h ↦ hk (Fin.ext h)
  simp only [Fin.ext_iff]
  split_ifs <;> omega

/-- When `n` is odd, `\beta` is orthogonal to every odd-numbered Bourbaki simple root (`0`-based
`2 * k`), so all `n + 1` reflection factors of `\sigma_+` are pairwise orthogonal. -/
theorem isOrthogonal_typeDBeta_even_of_odd (n : ℕ) (hn : 2 ≤ n) (hodd : Odd n) (k : Fin n) :
    (typeDRootSystem n hn).IsOrthogonal
      (typeDBeta n hn) (typeDSimpleIdx n hn ⟨2 * k.val, by omega⟩) := by
  rw [typeDRootSystem_isOrthogonal_iff, typeDRootEquiv_typeDBeta,
    typeDSimpleIdx_vec_of_lt n hn (by omega)]
  change (eVec _ + eVec _) ⬝ᵥ (eVec _ - eVec _) = 0
  rw [dotProduct_eVec_add_sub]
  obtain ⟨m, rfl⟩ := hodd
  simp only [Fin.ext_iff]
  split_ifs <;> omega

/-- When `n` is even, `\beta` is orthogonal to every even-numbered Bourbaki simple root (`0`-based
`2 * k + 1`), so `r_\beta` commutes with `\sigma_-`. -/
theorem isOrthogonal_typeDBeta_odd_of_even (n : ℕ) (hn : 2 ≤ n) (heven : Even n)
    (k : Fin (n - 1)) :
    (typeDRootSystem n hn).IsOrthogonal
      (typeDBeta n hn) (typeDSimpleIdx n hn ⟨2 * k.val + 1, by omega⟩) := by
  rw [typeDRootSystem_isOrthogonal_iff, typeDRootEquiv_typeDBeta,
    typeDSimpleIdx_vec_of_lt n hn (by omega)]
  change (eVec _ + eVec _) ⬝ᵥ (eVec _ - eVec _) = 0
  rw [dotProduct_eVec_add_sub]
  obtain ⟨m, hm⟩ := heven
  subst hm
  simp only [Fin.ext_iff]
  split_ifs <;> omega

theorem pairing_typeDSimpleIdx_even_eq_zero (n : ℕ) (hn : 2 ≤ n) {k₁ k₂ : Fin n}
    (hk : k₁ ≠ k₂) :
    (typeDRootSystem n hn).pairing
      (typeDSimpleIdx n hn ⟨2 * k₁.val, by omega⟩)
      (typeDSimpleIdx n hn ⟨2 * k₂.val, by omega⟩) = 0 :=
  (isOrthogonal_typeDSimpleIdx_even n hn hk).1

theorem pairing_typeDSimpleIdx_odd_eq_zero (n : ℕ) (hn : 2 ≤ n) {k₁ k₂ : Fin (n - 1)}
    (hk : k₁ ≠ k₂) :
    (typeDRootSystem n hn).pairing
      (typeDSimpleIdx n hn ⟨2 * k₁.val + 1, by omega⟩)
      (typeDSimpleIdx n hn ⟨2 * k₂.val + 1, by omega⟩) = 0 :=
  (isOrthogonal_typeDSimpleIdx_odd n hn hk).1

end SigmaDefinition

end Papers.arxiv_2606_23887

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brecht F. Verbeken, "Cyclic-by-abelian
   counterexamples to the second and third Zassenhaus conjectures", arXiv:2608.03254v1,
   https://arxiv.org/abs/2608.03254v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_03254.StandardPullback
public import PaperLib.Algebra.Group.RingUnits.GroupBasis

import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Ideals, Rational Idempotents, and Double-Quotient Pullbacks for Verbeken's Construction

This module formalizes the ideals `I_M`, `I_N`, `I = I_M I_N`, and `J = (M̂, N̂)` inside `ℤ[G_r]`,
the quotient rings `Γ`, `Λ`, and `Ω` (`\eqref{eq:I-J}`), the rational central idempotents `e_M`,
`e_N`, and `f`, and Parts 1–3 of the double-quotient pullback lemma (`\label{lem:globalpullback}`)
from Section 4 of Brecht F. Verbeken's paper (`arXiv:2608.03254v1`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2608.03254».IntG`, `Papers.«arxiv-2608.03254».idealIM`,
  `Papers.«arxiv-2608.03254».idealIN`, `Papers.«arxiv-2608.03254».idealI`,
  `Papers.«arxiv-2608.03254».idealJ`, `Papers.«arxiv-2608.03254».GammaRing`,
  `Papers.«arxiv-2608.03254».LambdaRing`, `Papers.«arxiv-2608.03254».OmegaRing`.
- `Papers.«arxiv-2608.03254».ratEM`, `Papers.«arxiv-2608.03254».ratEN`,
  `Papers.«arxiv-2608.03254».ratF`,
  `Papers.«arxiv-2608.03254».subgroupNorm_m_sub_five_mem_idealIM`,
  `Papers.«arxiv-2608.03254».subgroupNorm_n_sub_three_mem_idealIN`.
- `Papers.«arxiv-2608.03254».idealIM_inf_idealIN`,
  `Papers.«arxiv-2608.03254».idealIM_sup_idealIN`,
  `Papers.«arxiv-2608.03254».gammaPullbackEquiv`,
  `Papers.«arxiv-2608.03254».idealI_inf_idealJ`,
  `Papers.«arxiv-2608.03254».intGPullbackEquiv`.

## Source correspondence (`arXiv:2608.03254v1`)

- `\eqref{eq:I-J}`: `IntG`, `idealIM`, `idealIN`, `idealI`, `idealJ`, `GammaRing`, `LambdaRing`,
  `OmegaRing`, `ratEM`, `ratEN`, `ratF`.
- `\label{lem:globalpullback}` (Parts 1–3): `idealIM_inf_idealIN`, `idealIM_sup_idealIN`,
  `gammaPullbackEquiv`, `idealI_inf_idealJ`, `intGPullbackEquiv`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_03254

/-! ### 1. Ideals and Quotient Rings (`\eqref{eq:I-J}`) -/

/-- Integral group ring `A = ℤ[G_r]`. -/
abbrev IntG (r : ℕ) : Type := MonoidAlgebra ℤ (VerbekenGroup r)

/-- Kernel ideal `I_M = Δ(G_r, M)` of `ℤ[G_r] →+* ℤ[G₃]`. -/
noncomputable def idealIM (r : ℕ) : Ideal (IntG r) :=
  MonoidAlgebra.leftSubgroupAugIdeal ℤ (mSubgroup r)
theorem idealIM_def (r : ℕ) :
    idealIM r = MonoidAlgebra.leftSubgroupAugIdeal ℤ (mSubgroup r) := by rfl
/-- `idealIM r` is a two-sided ideal of `ℤ[G_r]`. -/
instance instIsTwoSidedIdealIM (r : ℕ) : (idealIM r).IsTwoSided := by
  rw [idealIM_def]; infer_instance

/-- `idealIM r` equals the kernel of `ℤ[G_r] →+* ℤ[G₃]`. -/
theorem idealIM_eq_ker (r : ℕ) :
    idealIM r = RingHom.ker (MonoidAlgebra.mapDomainRingHom ℤ (toG3Hom r)) := by
  rw [idealIM_def, MonoidAlgebra.leftSubgroupAugIdeal_eq_ker_quotient]
  ext a
  have hcomp :
      MonoidAlgebra.mapDomainRingHom ℤ (toG3Hom r) =
        (MonoidAlgebra.mapDomainRingEquiv ℤ (quotientMSubgroupEquivG3 r)).toRingHom.comp
          (MonoidAlgebra.mapDomainRingHom ℤ (QuotientGroup.mk' (mSubgroup r))) := by
    apply MonoidAlgebra.ringHom_ext
    · intro n; simp
    · intro g
      simp [MonoidAlgebra.mapDomainRingHom_apply, quotientMSubgroupEquivG3_mk]
  rw [RingHom.mem_ker, RingHom.mem_ker, hcomp, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingHom.coe_coe, map_eq_zero_iff _ (RingEquiv.injective _)]

/-- Kernel ideal `I_N = Δ(G_r, N)` of `ℤ[G_r] →+* ℤ[G₅]`. -/
noncomputable def idealIN (r : ℕ) : Ideal (IntG r) :=
  MonoidAlgebra.leftSubgroupAugIdeal ℤ (nSubgroup r)
theorem idealIN_def (r : ℕ) :
    idealIN r = MonoidAlgebra.leftSubgroupAugIdeal ℤ (nSubgroup r) := by rfl
/-- `idealIN r` is a two-sided ideal of `ℤ[G_r]`. -/
instance instIsTwoSidedIdealIN (r : ℕ) : (idealIN r).IsTwoSided := by
  rw [idealIN_def]; infer_instance

/-- `idealIN r` equals the kernel of `ℤ[G_r] →+* ℤ[G₅]`. -/
theorem idealIN_eq_ker (r : ℕ) :
    idealIN r = RingHom.ker (MonoidAlgebra.mapDomainRingHom ℤ (toG5Hom r)) := by
  rw [idealIN_def, MonoidAlgebra.leftSubgroupAugIdeal_eq_ker_quotient]
  ext a
  have hcomp :
      MonoidAlgebra.mapDomainRingHom ℤ (toG5Hom r) =
        (MonoidAlgebra.mapDomainRingEquiv ℤ (quotientNSubgroupEquivG5 r)).toRingHom.comp
          (MonoidAlgebra.mapDomainRingHom ℤ (QuotientGroup.mk' (nSubgroup r))) := by
    apply MonoidAlgebra.ringHom_ext
    · intro n; simp
    · intro g
      simp [MonoidAlgebra.mapDomainRingHom_apply, quotientNSubgroupEquivG5_mk]
  rw [RingHom.mem_ker, RingHom.mem_ker, hcomp, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingHom.coe_coe, map_eq_zero_iff _ (RingEquiv.injective _)]

/-- Product ideal `I = I_M * I_N` in `ℤ[G_r]`. -/
noncomputable def idealI (r : ℕ) : Ideal (IntG r) := idealIM r * idealIN r
theorem idealI_def (r : ℕ) : idealI r = idealIM r * idealIN r := by rfl
/-- `idealI r` is a two-sided ideal of `ℤ[G_r]`. -/
instance instIsTwoSidedIdealI (r : ℕ) : (idealI r).IsTwoSided := by
  rw [idealI_def]; infer_instance

/-- Norm ideal `J = (M̂, N̂)` in `ℤ[G_r]`. -/
noncomputable def idealJ (r : ℕ) : Ideal (IntG r) :=
  Ideal.span
    {MonoidAlgebra.subgroupNorm ℤ (mSubgroup r), MonoidAlgebra.subgroupNorm ℤ (nSubgroup r)}

theorem idealJ_def (r : ℕ) :
    idealJ r = Ideal.span
      {MonoidAlgebra.subgroupNorm ℤ (mSubgroup r),
        MonoidAlgebra.subgroupNorm ℤ (nSubgroup r)} := by rfl

/-- `idealJ r` is a two-sided ideal of `ℤ[G_r]`. -/
instance instIsTwoSidedIdealJ (r : ℕ) : (idealJ r).IsTwoSided := by
  rw [idealJ_def]
  apply Ideal.isTwoSided_span_of_subset_center
  rintro x (rfl | rfl)
  · exact MonoidAlgebra.subgroupNorm_mem_center ℤ (mSubgroup r)
  · exact MonoidAlgebra.subgroupNorm_mem_center ℤ (nSubgroup r)

/-- Quotient ring `Γ = ℤ[G_r] ⧸ I`. -/
abbrev GammaRing (r : ℕ) : Type := IntG r ⧸ idealI r
/-- Quotient ring `Λ = ℤ[G_r] ⧸ J`. -/
abbrev LambdaRing (r : ℕ) : Type := IntG r ⧸ idealJ r
/-- Boundary quotient ring `Ω = ℤ[G_r] ⧸ (I ⊔ J)`. -/
abbrev OmegaRing (r : ℕ) : Type := IntG r ⧸ (idealI r ⊔ idealJ r)

/-! ### 2. Rational Central Idempotents and Norm Congruences -/

/-- Rational central idempotent `e_M = (1/5) • M̂` in `ℚ[G_r]`. -/
noncomputable def ratEM (r : ℕ) : MonoidAlgebra ℚ (VerbekenGroup r) :=
  (1 / 5 : ℚ) • MonoidAlgebra.subgroupNorm ℚ (mSubgroup r)
theorem ratEM_def (r : ℕ) :
    ratEM r = (1 / 5 : ℚ) • MonoidAlgebra.subgroupNorm ℚ (mSubgroup r) := by rfl

/-- Rational central idempotent `e_N = (1/3) • N̂` in `ℚ[G_r]`. -/
noncomputable def ratEN (r : ℕ) : MonoidAlgebra ℚ (VerbekenGroup r) :=
  (1 / 3 : ℚ) • MonoidAlgebra.subgroupNorm ℚ (nSubgroup r)
theorem ratEN_def (r : ℕ) :
    ratEN r = (1 / 3 : ℚ) • MonoidAlgebra.subgroupNorm ℚ (nSubgroup r) := by rfl

/-- Rational central idempotent `f = (1 - e_M) * (1 - e_N)` in `ℚ[G_r]`. -/
noncomputable def ratF (r : ℕ) : MonoidAlgebra ℚ (VerbekenGroup r) :=
  (1 - ratEM r) * (1 - ratEN r)
theorem ratF_def (r : ℕ) : ratF r = (1 - ratEM r) * (1 - ratEN r) := by rfl

/-- `ratEM r` lies in `Set.center (ℚ[G_r])`. -/
theorem ratEM_mem_center (r : ℕ) :
    ratEM r ∈ Set.center (MonoidAlgebra ℚ (VerbekenGroup r)) := by
  rw [ratEM_def, _root_.Semigroup.mem_center_iff]; intro a
  rw [smul_mul_assoc, mul_smul_comm,
    _root_.Semigroup.mem_center_iff.mp (MonoidAlgebra.subgroupNorm_mem_center ℚ (mSubgroup r)) a]

/-- `ratEN r` lies in `Set.center (ℚ[G_r])`. -/
theorem ratEN_mem_center (r : ℕ) :
    ratEN r ∈ Set.center (MonoidAlgebra ℚ (VerbekenGroup r)) := by
  rw [ratEN_def, _root_.Semigroup.mem_center_iff]; intro a
  rw [smul_mul_assoc, mul_smul_comm,
    _root_.Semigroup.mem_center_iff.mp (MonoidAlgebra.subgroupNorm_mem_center ℚ (nSubgroup r)) a]

/-- `ratF r` lies in `Set.center (ℚ[G_r])`. -/
theorem ratF_mem_center (r : ℕ) :
    ratF r ∈ Set.center (MonoidAlgebra ℚ (VerbekenGroup r)) := by
  rw [ratF_def]
  exact Set.mul_mem_center (sub_mem_center Set.one_mem_center (ratEM_mem_center r))
    (sub_mem_center Set.one_mem_center (ratEN_mem_center r))

/-- `ratEM r` is idempotent in `ℚ[G_r]`. -/
@[simp] theorem ratEM_mul_self (r : ℕ) : ratEM r * ratEM r = ratEM r := by
  rw [ratEM_def, smul_mul_smul_comm, MonoidAlgebra.subgroupNorm_mul_self, natCard_mSubgroup r,
    ← Nat.cast_smul_eq_nsmul ℚ 5, smul_smul]
  norm_num

/-- `ratEN r` is idempotent in `ℚ[G_r]`. -/
@[simp] theorem ratEN_mul_self (r : ℕ) : ratEN r * ratEN r = ratEN r := by
  rw [ratEN_def, smul_mul_smul_comm, MonoidAlgebra.subgroupNorm_mul_self, natCard_nSubgroup r,
    ← Nat.cast_smul_eq_nsmul ℚ 3, smul_smul]
  norm_num

/-- `ratEM r` and `ratEN r` commute in `ℚ[G_r]`. -/
theorem ratEM_mul_ratEN_comm (r : ℕ) : ratEM r * ratEN r = ratEN r * ratEM r :=
  (_root_.Semigroup.mem_center_iff.mp (ratEM_mem_center r) (ratEN r)).symm

/-- `ratF r` is idempotent in `ℚ[G_r]`. -/
@[simp] theorem ratF_mul_self (r : ℕ) : ratF r * ratF r = ratF r := by
  rw [ratF_def]
  have h1m : (1 - ratEM r) * (1 - ratEM r) = 1 - ratEM r := by
    simp only [sub_mul, mul_sub, one_mul, mul_one, ratEM_mul_self, sub_self, sub_zero]
  have h1n : (1 - ratEN r) * (1 - ratEN r) = 1 - ratEN r := by
    simp only [sub_mul, mul_sub, one_mul, mul_one, ratEN_mul_self, sub_self, sub_zero]
  have hcomm : (1 - ratEM r) * (1 - ratEN r) = (1 - ratEN r) * (1 - ratEM r) :=
    (_root_.Semigroup.mem_center_iff.mp
      (sub_mem_center Set.one_mem_center (ratEM_mem_center r)) (1 - ratEN r)).symm
  calc ((1 - ratEM r) * (1 - ratEN r)) * ((1 - ratEM r) * (1 - ratEN r))
    _ = (1 - ratEM r) * ((1 - ratEN r) * (1 - ratEM r)) * (1 - ratEN r) := by
        simp only [mul_assoc]
    _ = (1 - ratEM r) * ((1 - ratEM r) * (1 - ratEN r)) * (1 - ratEN r) := by rw [← hcomm]
    _ = ((1 - ratEM r) * (1 - ratEM r)) * ((1 - ratEN r) * (1 - ratEN r)) := by
        simp only [mul_assoc]
    _ = (1 - ratEM r) * (1 - ratEN r) := by rw [h1m, h1n]

@[simp] theorem ratEM_mul_ratF (r : ℕ) : ratEM r * ratF r = 0 := by
  have hm : ratEM r * (1 - ratEM r) = 0 := by rw [mul_sub, mul_one, ratEM_mul_self, sub_self]
  rw [ratF_def, ← mul_assoc, hm, zero_mul]

@[simp] theorem ratEN_mul_ratF (r : ℕ) : ratEN r * ratF r = 0 := by
  have hn : ratEN r * (1 - ratEN r) = 0 := by rw [mul_sub, mul_one, ratEN_mul_self, sub_self]
  rw [ratF_def, ← mul_assoc,
    (_root_.Semigroup.mem_center_iff.mp (ratEN_mem_center r) (1 - ratEM r)).symm,
    mul_assoc, hn, mul_zero]

@[simp] theorem ratF_mul_ratEM (r : ℕ) : ratF r * ratEM r = 0 := by
  rw [_root_.Semigroup.mem_center_iff.mp (ratEM_mem_center r) (ratF r), ratEM_mul_ratF]

@[simp] theorem ratF_mul_ratEN (r : ℕ) : ratF r * ratEN r = 0 := by
  rw [_root_.Semigroup.mem_center_iff.mp (ratEN_mem_center r) (ratF r), ratEN_mul_ratF]

/-- `M̂ - 5 ∈ I_M` in `ℤ[G_r]`. -/
theorem subgroupNorm_m_sub_five_mem_idealIM (r : ℕ) :
    MonoidAlgebra.subgroupNorm ℤ (mSubgroup r) - (5 : IntG r) ∈ idealIM r := by
  rw [idealIM_eq_ker, RingHom.mem_ker, map_sub, map_ofNat, MonoidAlgebra.subgroupNorm_def,
    map_sum]
  have hsum :
      (∑ x : mSubgroup r, MonoidAlgebra.mapDomainRingHom ℤ (toG3Hom r)
        (MonoidAlgebra.single (x : VerbekenGroup r) (1 : ℤ))) =
      ((5 : ℕ) : MonoidAlgebra ℤ (G3Group r)) := by
    have hterm : ∀ x : mSubgroup r,
        MonoidAlgebra.mapDomainRingHom ℤ (toG3Hom r)
          (MonoidAlgebra.single (x : VerbekenGroup r) (1 : ℤ)) = 1 := fun x ↦ by
      rw [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single,
        show toG3Hom r (x : VerbekenGroup r) = 1 from
          MonoidHom.mem_ker.mp ((ker_toG3Hom r).symm ▸ x.2),
        MonoidAlgebra.one_def]
    rw [Finset.sum_congr rfl fun x _ ↦ hterm x, Finset.sum_const, Finset.card_univ,
      ← Nat.card_eq_fintype_card, natCard_mSubgroup r, nsmul_one]
  rw [hsum]; norm_num

/-- `N̂ - 3 ∈ I_N` in `ℤ[G_r]`. -/
theorem subgroupNorm_n_sub_three_mem_idealIN (r : ℕ) :
    MonoidAlgebra.subgroupNorm ℤ (nSubgroup r) - (3 : IntG r) ∈ idealIN r := by
  rw [idealIN_eq_ker, RingHom.mem_ker, map_sub, map_ofNat, MonoidAlgebra.subgroupNorm_def,
    map_sum]
  have hsum :
      (∑ x : nSubgroup r, MonoidAlgebra.mapDomainRingHom ℤ (toG5Hom r)
        (MonoidAlgebra.single (x : VerbekenGroup r) (1 : ℤ))) =
      ((3 : ℕ) : MonoidAlgebra ℤ (G5Group r)) := by
    have hterm : ∀ x : nSubgroup r,
        MonoidAlgebra.mapDomainRingHom ℤ (toG5Hom r)
          (MonoidAlgebra.single (x : VerbekenGroup r) (1 : ℤ)) = 1 := fun x ↦ by
      rw [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single,
        show toG5Hom r (x : VerbekenGroup r) = 1 from
          MonoidHom.mem_ker.mp ((ker_toG5Hom r).symm ▸ x.2),
        MonoidAlgebra.one_def]
    rw [Finset.sum_congr rfl fun x _ ↦ hterm x, Finset.sum_const, Finset.card_univ,
      ← Nat.card_eq_fintype_card, natCard_nSubgroup r, nsmul_one]
  rw [hsum]; norm_num

private lemma single_sub_one_mul_ratEM {r : ℕ} {g : VerbekenGroup r} (hg : g ∈ mSubgroup r) :
    (MonoidAlgebra.single g (1 : ℚ) - 1) * ratEM r = 0 := by
  rw [ratEM_def, mul_smul_comm, sub_mul, one_mul,
    MonoidAlgebra.single_mul_subgroupNorm hg, sub_self, smul_zero]

private lemma single_sub_one_mul_ratEN {r : ℕ} {g : VerbekenGroup r} (hg : g ∈ nSubgroup r) :
    (MonoidAlgebra.single g (1 : ℚ) - 1) * ratEN r = 0 := by
  rw [ratEN_def, mul_smul_comm, sub_mul, one_mul,
    MonoidAlgebra.single_mul_subgroupNorm hg, sub_self, smul_zero]

/-- Elements of `I_M` are annihilated by `ratEM r` in `ℚ[G_r]`. -/
theorem intToRatRingHom_mul_ratEM_of_mem_idealIM {r : ℕ} {y : IntG r}
    (hy : y ∈ idealIM r) :
    MonoidAlgebra.intToRatRingHom (VerbekenGroup r) y * ratEM r = 0 := by
  rw [idealIM_def, MonoidAlgebra.leftSubgroupAugIdeal_def] at hy
  induction hy using Submodule.span_induction with
  | mem _ hg =>
    obtain ⟨g, hg_mem, rfl⟩ := hg
    rw [map_sub, map_one, MonoidAlgebra.intToRatRingHom_single, Int.cast_one]
    exact single_sub_one_mul_ratEM hg_mem
  | zero => simp
  | add _ _ _ _ hu hv => rw [map_add, add_mul, hu, hv, add_zero]
  | smul c _ _ hu => rw [smul_eq_mul, map_mul, mul_assoc, hu, mul_zero]

/-- Elements of `I_N` are annihilated by `ratEN r` in `ℚ[G_r]`. -/
theorem intToRatRingHom_mul_ratEN_of_mem_idealIN {r : ℕ} {z : IntG r}
    (hz : z ∈ idealIN r) :
    MonoidAlgebra.intToRatRingHom (VerbekenGroup r) z * ratEN r = 0 := by
  rw [idealIN_def, MonoidAlgebra.leftSubgroupAugIdeal_def] at hz
  induction hz using Submodule.span_induction with
  | mem _ hg =>
    obtain ⟨g, hg_mem, rfl⟩ := hg
    rw [map_sub, map_one, MonoidAlgebra.intToRatRingHom_single, Int.cast_one]
    exact single_sub_one_mul_ratEN hg_mem
  | zero => simp
  | add _ _ _ _ hu hv => rw [map_add, add_mul, hu, hv, add_zero]
  | smul c _ _ hu => rw [smul_eq_mul, map_mul, mul_assoc, hu, mul_zero]

/-- Multiplication by `ratF r` fixes every element of `I` inside `ℚ[G_r]`. -/
theorem intToRatRingHom_mul_ratF_eq_self {r : ℕ} {x : IntG r} (hx : x ∈ idealI r) :
    MonoidAlgebra.intToRatRingHom (VerbekenGroup r) x * ratF r =
      MonoidAlgebra.intToRatRingHom (VerbekenGroup r) x := by
  rw [idealI_def] at hx
  refine Submodule.mul_induction_on hx ?_ ?_
  · intro y hy z hz
    have hy1 : MonoidAlgebra.intToRatRingHom (VerbekenGroup r) y * (1 - ratEM r) =
        MonoidAlgebra.intToRatRingHom (VerbekenGroup r) y := by
      rw [mul_sub, mul_one, intToRatRingHom_mul_ratEM_of_mem_idealIM hy, sub_zero]
    have hz1 : MonoidAlgebra.intToRatRingHom (VerbekenGroup r) z * (1 - ratEN r) =
        MonoidAlgebra.intToRatRingHom (VerbekenGroup r) z := by
      rw [mul_sub, mul_one, intToRatRingHom_mul_ratEN_of_mem_idealIN hz, sub_zero]
    have hcomm : (1 - ratEM r) * MonoidAlgebra.intToRatRingHom (VerbekenGroup r) z =
        MonoidAlgebra.intToRatRingHom (VerbekenGroup r) z * (1 - ratEM r) :=
      (_root_.Semigroup.mem_center_iff.mp
        (sub_mem_center Set.one_mem_center (ratEM_mem_center r)) _).symm
    rw [map_mul, ratF_def, ← mul_assoc, mul_assoc (MonoidAlgebra.intToRatRingHom _ y),
      ← hcomm, ← mul_assoc, hy1, mul_assoc, hz1]
  · intro a b ha hb; rw [map_add, add_mul, ha, hb]

/-- Image of `M̂` in `ℚ[G_r]` equals `(5 : ℚ) • ratEM r`. -/
theorem intToRatRingHom_subgroupNorm_m (r : ℕ) :
    MonoidAlgebra.intToRatRingHom (VerbekenGroup r) (MonoidAlgebra.subgroupNorm ℤ (mSubgroup r)) =
      (5 : ℚ) • ratEM r := by
  rw [ratEM_def, smul_smul, show (5 : ℚ) * (1 / 5 : ℚ) = 1 by norm_num, one_smul,
    MonoidAlgebra.subgroupNorm_def, MonoidAlgebra.subgroupNorm_def, map_sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [MonoidAlgebra.intToRatRingHom_single, Int.cast_one]

/-- Image of `N̂` in `ℚ[G_r]` equals `(3 : ℚ) • ratEN r`. -/
theorem intToRatRingHom_subgroupNorm_n (r : ℕ) :
    MonoidAlgebra.intToRatRingHom (VerbekenGroup r) (MonoidAlgebra.subgroupNorm ℤ (nSubgroup r)) =
      (3 : ℚ) • ratEN r := by
  rw [ratEN_def, smul_smul, show (3 : ℚ) * (1 / 3 : ℚ) = 1 by norm_num, one_smul,
    MonoidAlgebra.subgroupNorm_def, MonoidAlgebra.subgroupNorm_def, map_sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [MonoidAlgebra.intToRatRingHom_single, Int.cast_one]

/-- Elements of `J` are annihilated by `ratF r` in `ℚ[G_r]`. -/
theorem intToRatRingHom_mul_ratF_eq_zero {r : ℕ} {x : IntG r} (hx : x ∈ idealJ r) :
    MonoidAlgebra.intToRatRingHom (VerbekenGroup r) x * ratF r = 0 := by
  rw [idealJ_def] at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    rcases hy with rfl | rfl
    · rw [intToRatRingHom_subgroupNorm_m, smul_mul_assoc, ratEM_mul_ratF, smul_zero]
    · rw [intToRatRingHom_subgroupNorm_n, smul_mul_assoc, ratEN_mul_ratF, smul_zero]
  | zero => simp
  | add _ _ _ _ hu hv => rw [map_add, add_mul, hu, hv, add_zero]
  | smul c _ _ hu => rw [smul_eq_mul, map_mul, mul_assoc, hu, mul_zero]

/-! ### 3. Parts 1–3 of the Double-Quotient Pullback (`\label{lem:globalpullback}`) -/

private def mPart {r : ℕ} (g : VerbekenGroup r) : VerbekenGroup r :=
  SemidirectProduct.inl (g.left.1, 1, 1)

private def nPart {r : ℕ} (g : VerbekenGroup r) : VerbekenGroup r :=
  SemidirectProduct.inl (1, g.left.2.1, 1)

private def hPart {r : ℕ} (g : VerbekenGroup r) : VerbekenGroup r :=
  ⟨(1, 1, g.left.2.2), g.right⟩

private lemma mPart_mem {r : ℕ} (g : VerbekenGroup r) : mPart g ∈ mSubgroup r := by simp [mPart]
private lemma nPart_mem {r : ℕ} (g : VerbekenGroup r) : nPart g ∈ nSubgroup r := by simp [nPart]

private lemma mPart_mul_nPart_mul_hPart {r : ℕ} (g : VerbekenGroup r) :
    mPart g * nPart g * hPart g = g := by
  ext <;> simp [mPart, nPart, hPart]

private def sectionG3 (r : ℕ) : G3Group r →* VerbekenGroup r :=
  SemidirectProduct.map
    { toFun := fun x ↦ (1, x), map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
    (MonoidHom.id W)
    (w_hom_eq_of_gens _ (fun _ ↦ by simp) (fun _ ↦ by simp) (fun _ ↦ by simp))

private def sectionG5 (r : ℕ) : G5Group r →* VerbekenGroup r :=
  SemidirectProduct.map
    { toFun := fun x ↦ (x.1, 1, x.2), map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
    (MonoidHom.id W)
    (w_hom_eq_of_gens _ (fun _ ↦ by simp) (fun _ ↦ by simp) (fun _ ↦ by simp))

private def sectionH (r : ℕ) : HGroup r →* VerbekenGroup r :=
  SemidirectProduct.map
    { toFun := fun q ↦ (1, 1, q), map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
    (MonoidHom.id W)
    (w_hom_eq_of_gens _ (fun _ ↦ by simp) (fun _ ↦ by simp) (fun _ ↦ by simp))

@[simp] private lemma toG3Hom_mPart {r : ℕ} (g : VerbekenGroup r) : toG3Hom r (mPart g) = 1 := by
  ext <;> simp [mPart]
@[simp] private lemma toG5Hom_nPart {r : ℕ} (g : VerbekenGroup r) : toG5Hom r (nPart g) = 1 := by
  ext <;> simp [nPart]
@[simp] private lemma toHHom_mPart {r : ℕ} (g : VerbekenGroup r) : toHHom r (mPart g) = 1 := by
  ext <;> simp [mPart]
@[simp] private lemma toHHom_nPart {r : ℕ} (g : VerbekenGroup r) : toHHom r (nPart g) = 1 := by
  ext <;> simp [nPart]
@[simp] private lemma sectionH_toHHom {r : ℕ} (g : VerbekenGroup r) :
    sectionH r (toHHom r g) = hPart g := by
  ext <;> simp [sectionH, hPart]
@[simp] private lemma sectionG3_toG3Hom_nPart {r : ℕ} (g : VerbekenGroup r) :
    sectionG3 r (toG3Hom r (nPart g)) = nPart g := by
  ext <;> simp [sectionG3, nPart]
@[simp] private lemma sectionG3_toG3Hom_hPart {r : ℕ} (g : VerbekenGroup r) :
    sectionG3 r (toG3Hom r (hPart g)) = hPart g := by
  ext <;> simp [sectionG3, hPart]
@[simp] private lemma sectionG5_toG5Hom_mPart {r : ℕ} (g : VerbekenGroup r) :
    sectionG5 r (toG5Hom r (mPart g)) = mPart g := by
  ext <;> simp [sectionG5, mPart]
@[simp] private lemma sectionG5_toG5Hom_hPart {r : ℕ} (g : VerbekenGroup r) :
    sectionG5 r (toG5Hom r (hPart g)) = hPart g := by
  ext <;> simp [sectionG5, hPart]

private lemma single_telescope_three {r : ℕ} (g : VerbekenGroup r) (c : ℤ) :
    MonoidAlgebra.single g c =
      c • ((MonoidAlgebra.single (mPart g) (1 : ℤ) - 1) *
        (MonoidAlgebra.single (nPart g) (1 : ℤ) - 1) *
        MonoidAlgebra.single (hPart g) (1 : ℤ)) +
      c • ((MonoidAlgebra.single (mPart g) (1 : ℤ) - 1) *
        MonoidAlgebra.single (hPart g) (1 : ℤ)) +
      c • ((MonoidAlgebra.single (nPart g) (1 : ℤ) - 1) *
        MonoidAlgebra.single (hPart g) (1 : ℤ)) +
      c • MonoidAlgebra.single (hPart g) (1 : ℤ) := by
  have h1 :
      ((MonoidAlgebra.single (mPart g) (1 : ℤ) - 1) *
          (MonoidAlgebra.single (nPart g) (1 : ℤ) - 1) *
          MonoidAlgebra.single (hPart g) (1 : ℤ)) +
        ((MonoidAlgebra.single (mPart g) (1 : ℤ) - 1) *
          MonoidAlgebra.single (hPart g) (1 : ℤ)) +
        ((MonoidAlgebra.single (nPart g) (1 : ℤ) - 1) *
          MonoidAlgebra.single (hPart g) (1 : ℤ)) +
        MonoidAlgebra.single (hPart g) (1 : ℤ) =
      MonoidAlgebra.single g (1 : ℤ) := by
    simp only [sub_mul, mul_sub, one_mul, mul_one, MonoidAlgebra.single_mul_single,
      mPart_mul_nPart_mul_hPart]
    abel
  rw [← smul_add, ← smul_add, ← smul_add, h1]
  simp [MonoidAlgebra.smul_single]

private lemma single_telescope_two {r : ℕ} (g : VerbekenGroup r) (c : ℤ) :
    MonoidAlgebra.single g c - MonoidAlgebra.single (hPart g) c =
      c • ((MonoidAlgebra.single (mPart g) (1 : ℤ) - 1) *
        MonoidAlgebra.single (nPart g * hPart g) (1 : ℤ)) +
      c • ((MonoidAlgebra.single (nPart g) (1 : ℤ) - 1) *
        MonoidAlgebra.single (hPart g) (1 : ℤ)) := by
  have h1 :
      (MonoidAlgebra.single (mPart g) (1 : ℤ) - 1) *
          MonoidAlgebra.single (nPart g * hPart g) (1 : ℤ) +
        (MonoidAlgebra.single (nPart g) (1 : ℤ) - 1) *
          MonoidAlgebra.single (hPart g) (1 : ℤ) =
      MonoidAlgebra.single g (1 : ℤ) - MonoidAlgebra.single (hPart g) (1 : ℤ) := by
    simp only [sub_mul, one_mul, MonoidAlgebra.single_mul_single, ← mul_assoc,
      mPart_mul_nPart_mul_hPart]
    abel
  rw [← smul_add, h1, smul_sub]
  simp [MonoidAlgebra.smul_single]

/-- Part 1 of `\label{lem:globalpullback}`: `I_M ⊓ I_N = I_M * I_N = I` in `ℤ[G_r]`. -/
theorem idealIM_inf_idealIN (r : ℕ) : idealIM r ⊓ idealIN r = idealI r := by
  apply le_antisymm _ (by rw [idealI_def]; exact Ideal.mul_le_inf)
  intro x hx
  obtain ⟨hxM, hxN⟩ := Submodule.mem_inf.mp hx
  have hx3 : MonoidAlgebra.mapDomainRingHom ℤ (toG3Hom r) x = 0 :=
    RingHom.mem_ker.mp ((idealIM_eq_ker r) ▸ hxM)
  have hx5 : MonoidAlgebra.mapDomainRingHom ℤ (toG5Hom r) x = 0 :=
    RingHom.mem_ker.mp ((idealIN_eq_ker r) ▸ hxN)
  have hxH : MonoidAlgebra.mapDomainRingHom ℤ (toHHom r) x = 0 := by
    rw [← g3ToHHom_comp_toG3Hom r, MonoidAlgebra.mapDomainRingHom_comp, RingHom.comp_apply,
      hx3, map_zero]
  let S := x.coeff.support
  let A : IntG r := ∑ g ∈ S, x.coeff g •
    ((MonoidAlgebra.single (mPart g) (1 : ℤ) - 1) *
      (MonoidAlgebra.single (nPart g) (1 : ℤ) - 1) *
      MonoidAlgebra.single (hPart g) (1 : ℤ))
  let B : IntG r := ∑ g ∈ S, x.coeff g •
    ((MonoidAlgebra.single (mPart g) (1 : ℤ) - 1) * MonoidAlgebra.single (hPart g) (1 : ℤ))
  let C : IntG r := ∑ g ∈ S, x.coeff g •
    ((MonoidAlgebra.single (nPart g) (1 : ℤ) - 1) * MonoidAlgebra.single (hPart g) (1 : ℤ))
  let D : IntG r := ∑ g ∈ S, x.coeff g • MonoidAlgebra.single (hPart g) (1 : ℤ)
  have hx_eq : x = A + B + C + D := by
    calc x = ∑ g ∈ S, MonoidAlgebra.single g (x.coeff g) :=
          (MonoidAlgebra.sum_coeff_single x).symm
      _ = ∑ g ∈ S,
          (x.coeff g • ((MonoidAlgebra.single (mPart g) (1 : ℤ) - 1) *
            (MonoidAlgebra.single (nPart g) (1 : ℤ) - 1) *
            MonoidAlgebra.single (hPart g) (1 : ℤ)) +
          x.coeff g • ((MonoidAlgebra.single (mPart g) (1 : ℤ) - 1) *
            MonoidAlgebra.single (hPart g) (1 : ℤ)) +
          x.coeff g • ((MonoidAlgebra.single (nPart g) (1 : ℤ) - 1) *
            MonoidAlgebra.single (hPart g) (1 : ℤ)) +
          x.coeff g • MonoidAlgebra.single (hPart g) (1 : ℤ)) :=
          Finset.sum_congr rfl fun g _ ↦ single_telescope_three g (x.coeff g)
      _ = A + B + C + D := by simp only [A, B, C, D, Finset.sum_add_distrib]
  have hD_eq : D = MonoidAlgebra.mapDomainRingHom ℤ (sectionH r)
      (MonoidAlgebra.mapDomainRingHom ℤ (toHHom r) x) := by
    conv_rhs => rw [← MonoidAlgebra.sum_coeff_single x]
    change _ = MonoidAlgebra.mapDomainRingHom ℤ (sectionH r)
      (MonoidAlgebra.mapDomainRingHom ℤ (toHHom r) (∑ g ∈ S, MonoidAlgebra.single g (x.coeff g)))
    simp only [D, map_sum, MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single,
      MonoidAlgebra.smul_single, smul_eq_mul, mul_one, sectionH_toHHom]
  have hD0 : D = 0 := by rw [hD_eq, hxH, map_zero]
  have hA3 : MonoidAlgebra.mapDomainRingHom ℤ (toG3Hom r) A = 0 := by
    simp only [A, map_sum, map_zsmul, map_mul, map_sub, map_one,
      MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single, toG3Hom_mPart,
      ← MonoidAlgebra.one_def, sub_self, zero_mul, smul_zero, Finset.sum_const_zero]
  have hB3 : MonoidAlgebra.mapDomainRingHom ℤ (toG3Hom r) B = 0 := by
    simp only [B, map_sum, map_zsmul, map_mul, map_sub, map_one,
      MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single, toG3Hom_mPart,
      ← MonoidAlgebra.one_def, sub_self, zero_mul, smul_zero, Finset.sum_const_zero]
  have hC3 : MonoidAlgebra.mapDomainRingHom ℤ (toG3Hom r) C = 0 := by
    have hsum := congrArg (MonoidAlgebra.mapDomainRingHom ℤ (toG3Hom r)) hx_eq
    rw [hx3, map_add, map_add, map_add, hA3, hB3, hD0, map_zero, zero_add, zero_add, add_zero]
      at hsum
    exact hsum.symm
  have hC_eq : C = MonoidAlgebra.mapDomainRingHom ℤ (sectionG3 r)
      (MonoidAlgebra.mapDomainRingHom ℤ (toG3Hom r) C) := by
    simp only [C, map_sum, map_zsmul, map_mul, map_sub, map_one,
      MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single,
      sectionG3_toG3Hom_nPart, sectionG3_toG3Hom_hPart]
  have hC0 : C = 0 := by rw [hC_eq, hC3, map_zero]
  have hA5 : MonoidAlgebra.mapDomainRingHom ℤ (toG5Hom r) A = 0 := by
    simp only [A, map_sum, map_zsmul, map_mul, map_sub, map_one,
      MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single, toG5Hom_nPart,
      ← MonoidAlgebra.one_def, sub_self, mul_zero, zero_mul, smul_zero, Finset.sum_const_zero]
  have hB5 : MonoidAlgebra.mapDomainRingHom ℤ (toG5Hom r) B = 0 := by
    have hsum := congrArg (MonoidAlgebra.mapDomainRingHom ℤ (toG5Hom r)) hx_eq
    rw [hx5, map_add, map_add, map_add, hA5, hC0, hD0, map_zero, zero_add, add_zero, add_zero]
      at hsum
    exact hsum.symm
  have hB_eq : B = MonoidAlgebra.mapDomainRingHom ℤ (sectionG5 r)
      (MonoidAlgebra.mapDomainRingHom ℤ (toG5Hom r) B) := by
    simp only [B, map_sum, map_zsmul, map_mul, map_sub, map_one,
      MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single,
      sectionG5_toG5Hom_mPart, sectionG5_toG5Hom_hPart]
  have hB0 : B = 0 := by rw [hB_eq, hB5, map_zero]
  rw [hx_eq, hB0, hC0, hD0, add_zero, add_zero, add_zero, idealI_def]
  refine sum_mem fun g _ ↦ zsmul_mem ?_ _
  rw [mul_assoc]
  exact Ideal.mul_mem_mul (MonoidAlgebra.single_sub_one_mem_leftSubgroupAugIdeal (mPart_mem g))
    ((idealIN r).mul_mem_right _
      (MonoidAlgebra.single_sub_one_mem_leftSubgroupAugIdeal (nPart_mem g)))

/-- Sum identity `I_M ⊔ I_N = ker (ℤ[G_r] →+* ℤ[H])` in `ℤ[G_r]`. -/
theorem idealIM_sup_idealIN (r : ℕ) :
    idealIM r ⊔ idealIN r = RingHom.ker (MonoidAlgebra.mapDomainRingHom ℤ (toHHom r)) := by
  apply le_antisymm
  · refine sup_le ?_ ?_
    · rw [idealIM_eq_ker]
      intro x hx
      rw [RingHom.mem_ker, ← g3ToHHom_comp_toG3Hom r, MonoidAlgebra.mapDomainRingHom_comp,
        RingHom.comp_apply, RingHom.mem_ker.mp hx, map_zero]
    · rw [idealIN_eq_ker]
      intro x hx
      rw [RingHom.mem_ker, ← g5ToHHom_comp_toG5Hom r, MonoidAlgebra.mapDomainRingHom_comp,
        RingHom.comp_apply, RingHom.mem_ker.mp hx, map_zero]
  · intro x hx
    rw [RingHom.mem_ker] at hx
    let S := x.coeff.support
    let D : IntG r := ∑ g ∈ S, MonoidAlgebra.single (hPart g) (x.coeff g)
    have hD_eq : D = MonoidAlgebra.mapDomainRingHom ℤ (sectionH r)
        (MonoidAlgebra.mapDomainRingHom ℤ (toHHom r) x) := by
      conv_rhs => rw [← MonoidAlgebra.sum_coeff_single x]
      change _ = MonoidAlgebra.mapDomainRingHom ℤ (sectionH r)
        (MonoidAlgebra.mapDomainRingHom ℤ (toHHom r)
          (∑ g ∈ S, MonoidAlgebra.single g (x.coeff g)))
      simp only [D, map_sum, MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single,
        sectionH_toHHom]
    have hD0 : D = 0 := by rw [hD_eq, hx, map_zero]
    have hx_eq :
        x = ∑ g ∈ S, (x.coeff g • ((MonoidAlgebra.single (mPart g) (1 : ℤ) - 1) *
              MonoidAlgebra.single (nPart g * hPart g) (1 : ℤ)) +
            x.coeff g • ((MonoidAlgebra.single (nPart g) (1 : ℤ) - 1) *
              MonoidAlgebra.single (hPart g) (1 : ℤ))) := by
      calc x = x - D := by rw [hD0, sub_zero]
        _ = (∑ g ∈ S, MonoidAlgebra.single g (x.coeff g)) - D :=
            congrArg (· - D) (MonoidAlgebra.sum_coeff_single x).symm
        _ = ∑ g ∈ S, (MonoidAlgebra.single g (x.coeff g) -
              MonoidAlgebra.single (hPart g) (x.coeff g)) := by
            simp only [D, Finset.sum_sub_distrib]
        _ = _ := Finset.sum_congr rfl fun g _ ↦ single_telescope_two g (x.coeff g)
    rw [hx_eq, Finset.sum_add_distrib]
    refine Submodule.add_mem_sup (sum_mem fun g _ ↦ zsmul_mem ?_ _)
      (sum_mem fun g _ ↦ zsmul_mem ?_ _)
    · exact (idealIM r).mul_mem_right _
        (MonoidAlgebra.single_sub_one_mem_leftSubgroupAugIdeal (mPart_mem g))
    · exact (idealIN r).mul_mem_right _
        (MonoidAlgebra.single_sub_one_mem_leftSubgroupAugIdeal (nPart_mem g))

private noncomputable def quotientIMEquivG3 (r : ℕ) :
    (IntG r ⧸ idealIM r) ≃+* MonoidAlgebra ℤ (G3Group r) :=
  (Ideal.quotEquivOfEq (idealIM_eq_ker r)).trans
    (RingHom.quotientKerEquivOfSurjective
      (mapDomainRingHom_surjective_of_surjective (toG3Hom r) (toG3Hom_surjective r)))
@[simp] private lemma quotientIMEquivG3_mk (r : ℕ) (a : IntG r) :
    quotientIMEquivG3 r (Ideal.Quotient.mk (idealIM r) a) =
      MonoidAlgebra.mapDomainRingHom ℤ (toG3Hom r) a := by rfl

private noncomputable def quotientINEquivG5 (r : ℕ) :
    (IntG r ⧸ idealIN r) ≃+* MonoidAlgebra ℤ (G5Group r) :=
  (Ideal.quotEquivOfEq (idealIN_eq_ker r)).trans
    (RingHom.quotientKerEquivOfSurjective
      (mapDomainRingHom_surjective_of_surjective (toG5Hom r) (toG5Hom_surjective r)))
@[simp] private lemma quotientINEquivG5_mk (r : ℕ) (a : IntG r) :
    quotientINEquivG5 r (Ideal.Quotient.mk (idealIN r) a) =
      MonoidAlgebra.mapDomainRingHom ℤ (toG5Hom r) a := by rfl

private noncomputable def quotientIMSupINEquivH (r : ℕ) :
    (IntG r ⧸ (idealIM r ⊔ idealIN r)) ≃+* MonoidAlgebra ℤ (HGroup r) :=
  (Ideal.quotEquivOfEq (idealIM_sup_idealIN r)).trans
    (RingHom.quotientKerEquivOfSurjective
      (mapDomainRingHom_surjective_of_surjective (toHHom r) (toHHom_surjective r)))
@[simp] private lemma quotientIMSupINEquivH_mk (r : ℕ) (a : IntG r) :
    quotientIMSupINEquivH r (Ideal.Quotient.mk (idealIM r ⊔ idealIN r) a) =
      MonoidAlgebra.mapDomainRingHom ℤ (toHHom r) a := by rfl

/-- Part 2 of `\label{lem:globalpullback}`: `Γ ≃+* ℤ[G₃] ×_{ℤ[H]} ℤ[G₅]`. -/
noncomputable def gammaPullbackEquiv (r : ℕ) :
    GammaRing r ≃+*
      (MonoidAlgebra.mapDomainRingHom ℤ (g3ToHHom r)).pullback
        (MonoidAlgebra.mapDomainRingHom ℤ (g5ToHHom r)) :=
  have _ : (idealIM r ⊓ idealIN r).IsTwoSided := Ideal.isTwoSided_inf (idealIM r) (idealIN r)
  (Ideal.quotEquivOfEq (idealIM_inf_idealIN r).symm).trans <|
    (Ideal.quotientInfEquivPullback (idealIM r) (idealIN r)).trans <|
      pullbackCongrEquiv
        (Ideal.quotientMapSupLeft (idealIM r) (idealIN r))
        (Ideal.quotientMapSupRight (idealIM r) (idealIN r))
        (MonoidAlgebra.mapDomainRingHom ℤ (g3ToHHom r))
        (MonoidAlgebra.mapDomainRingHom ℤ (g5ToHHom r))
        (quotientIMEquivG3 r) (quotientINEquivG5 r) (quotientIMSupINEquivH r)
        (fun x ↦ by
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
          rw [Ideal.quotientMapSupLeft_mk, quotientIMSupINEquivH_mk, quotientIMEquivG3_mk,
            ← RingHom.comp_apply, ← MonoidAlgebra.mapDomainRingHom_comp, g3ToHHom_comp_toG3Hom])
        (fun y ↦ by
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
          rw [Ideal.quotientMapSupRight_mk, quotientIMSupINEquivH_mk, quotientINEquivG5_mk,
            ← RingHom.comp_apply, ← MonoidAlgebra.mapDomainRingHom_comp, g5ToHHom_comp_toG5Hom])

@[simp, grind =] theorem pullbackFst_gammaPullbackEquiv_mk (r : ℕ) (a : IntG r) :
    (MonoidAlgebra.mapDomainRingHom ℤ (g3ToHHom r)).pullbackFst
        (MonoidAlgebra.mapDomainRingHom ℤ (g5ToHHom r))
        (gammaPullbackEquiv r (Ideal.Quotient.mk (idealI r) a)) =
      MonoidAlgebra.mapDomainRingHom ℤ (toG3Hom r) a := by
  have _ : (idealIM r ⊓ idealIN r).IsTwoSided := Ideal.isTwoSided_inf (idealIM r) (idealIN r)
  rw [gammaPullbackEquiv, RingEquiv.trans_apply, RingEquiv.trans_apply,
    pullbackFst_pullbackCongrEquiv, Ideal.quotEquivOfEq_mk,
    Ideal.pullbackFst_quotientInfEquivPullback_mk, quotientIMEquivG3_mk]

@[simp, grind =] theorem pullbackSnd_gammaPullbackEquiv_mk (r : ℕ) (a : IntG r) :
    (MonoidAlgebra.mapDomainRingHom ℤ (g3ToHHom r)).pullbackSnd
        (MonoidAlgebra.mapDomainRingHom ℤ (g5ToHHom r))
        (gammaPullbackEquiv r (Ideal.Quotient.mk (idealI r) a)) =
      MonoidAlgebra.mapDomainRingHom ℤ (toG5Hom r) a := by
  have _ : (idealIM r ⊓ idealIN r).IsTwoSided := Ideal.isTwoSided_inf (idealIM r) (idealIN r)
  rw [gammaPullbackEquiv, RingEquiv.trans_apply, RingEquiv.trans_apply,
    pullbackSnd_pullbackCongrEquiv, Ideal.quotEquivOfEq_mk,
    Ideal.pullbackSnd_quotientInfEquivPullback_mk, quotientINEquivG5_mk]

/-- Part 3 of `\label{lem:globalpullback}`: `I ⊓ J = ⊥` in `ℤ[G_r]`. -/
theorem idealI_inf_idealJ (r : ℕ) : idealI r ⊓ idealJ r = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  obtain ⟨hxI, hxJ⟩ := Submodule.mem_inf.mp hx
  have hrat : MonoidAlgebra.intToRatRingHom (VerbekenGroup r) x = 0 :=
    (intToRatRingHom_mul_ratF_eq_self hxI).symm.trans (intToRatRingHom_mul_ratF_eq_zero hxJ)
  rw [Submodule.mem_bot]
  exact MonoidAlgebra.intToRatRingHom_injective (VerbekenGroup r) (hrat.trans (map_zero _).symm)

/-- Part 3 of `\label{lem:globalpullback}`: `ℤ[G_r] ≃+* Γ ×_Ω Λ`. -/
noncomputable def intGPullbackEquiv (r : ℕ) :
    IntG r ≃+*
      (Ideal.quotientMapSupLeft (idealI r) (idealJ r)).pullback
        (Ideal.quotientMapSupRight (idealI r) (idealJ r)) :=
  Ideal.equivPullbackOfInfEqBot (idealI_inf_idealJ r)
theorem intGPullbackEquiv_def (r : ℕ) :
    intGPullbackEquiv r = Ideal.equivPullbackOfInfEqBot (idealI_inf_idealJ r) := by rfl
@[simp, grind =] theorem pullbackFst_intGPullbackEquiv (r : ℕ) (a : IntG r) :
    (Ideal.quotientMapSupLeft (idealI r) (idealJ r)).pullbackFst
        (Ideal.quotientMapSupRight (idealI r) (idealJ r)) (intGPullbackEquiv r a) =
      Ideal.Quotient.mk (idealI r) a := by
  rw [intGPullbackEquiv_def, Ideal.pullbackFst_equivPullbackOfInfEqBot]
@[simp, grind =] theorem pullbackSnd_intGPullbackEquiv (r : ℕ) (a : IntG r) :
    (Ideal.quotientMapSupLeft (idealI r) (idealJ r)).pullbackSnd
        (Ideal.quotientMapSupRight (idealI r) (idealJ r)) (intGPullbackEquiv r a) =
      Ideal.Quotient.mk (idealJ r) a := by
  rw [intGPullbackEquiv_def, Ideal.pullbackSnd_equivPullbackOfInfEqBot]

end Papers.arxiv_2608_03254

module
/- Source paper attribution (adapted work):
   Adapted from: Mario DeFranco, "On recurrence relations arising from NRS(2)
   applied to a cubic polynomial", arXiv:2602.12494 (v1),
   https://arxiv.org/abs/2602.12494. Copyright (c) 2026 Mario DeFranco,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (CC BY 4.0 Section 5). Modifications: AI-generated Lean 4
   formalization; no endorsement by the original author is implied.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.LinearAlgebra.Span.Defs
public import Papers.arxiv_2602_12494.CH2Ring
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Finsupp.SMulWithZero
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Non-Unital Complete Homogeneous Ring $\tilde{\mathrm{CH}}_2$

This module formalizes the non-commutative non-unital ring $\tilde{\mathrm{CH}}_2$ and its
operator identities from Section 3 of Mario DeFranco, *"On recurrence relations arising from
NRS(2) applied to a cubic polynomial"* (`arXiv:2602.12494v1`): the non-unital ring
`Papers.arxiv_2602_12494.TildeCH2` ($\tilde{\mathrm{CH}}_2$), the shift operators
`Papers.arxiv_2602_12494.TildeCH2.shift` ($S_k$), the projection homomorphism
`Papers.arxiv_2602_12494.TildeCH2.projL` ($L$) and its kernel
`Papers.arxiv_2602_12494.TildeCH2.kerLSubmodule`, left annihilation by $\ker(L)$, contiguous
product-difference identities, and the signed sums `Papers.arxiv_2602_12494.TildeCH2.tildeU`
($U(a, b, c)$) with their commutator-like and $\ker(L)$-membership identities.

## Main declarations

* `Papers.arxiv_2602_12494.TildeCH2`, `Papers.arxiv_2602_12494.TildeCH2.tildeH`,
  `Papers.arxiv_2602_12494.TildeCH2.tildeH_mul_unified`: the non-unital ring
  $\tilde{\mathrm{CH}}_2$, its basis elements $\tilde{h}_i$, and unified product formula.
* `Papers.arxiv_2602_12494.TildeCH2.shift`, `Papers.arxiv_2602_12494.TildeCH2.projL`,
  `Papers.arxiv_2602_12494.TildeCH2.kerLSubmodule`: the shift operators $S_k$, projection
  homomorphism $L$, and explicit span of $\ker(L)$.
* `Papers.arxiv_2602_12494.TildeCH2.mul_eq_zero_of_projL_eq_zero`: left annihilation by $\ker(L)$.
* `Papers.arxiv_2602_12494.TildeCH2.tildeH_mul_sub_pred_mul_pred`,
  `Papers.arxiv_2602_12494.TildeCH2.tildeH_mul_sub_sub_two_mul`: difference identities for
  products of $\tilde{h}_i$.
* `Papers.arxiv_2602_12494.TildeCH2.tildeU`,
  `Papers.arxiv_2602_12494.TildeCH2.tildeH_add_mul_sub_mul_add`,
  `Papers.arxiv_2602_12494.TildeCH2.tildeH_add_add_sub_mul_sub_mul`: definition and
  product-difference identities for $U(a, b, c)$.
* `Papers.arxiv_2602_12494.TildeCH2.projL_tildeU_add_tildeU_eq_zero`,
  `Papers.arxiv_2602_12494.TildeCH2.projL_tildeU_self_eq_zero`: membership of paired and diagonal
  $U$-elements in $\ker(L)$.

## Source correspondence

* Section 3 (lines 341–354): `Papers.arxiv_2602_12494.TildeCH2`,
  `Papers.arxiv_2602_12494.TildeCH2.instNonUnitalRing`,
  `Papers.arxiv_2602_12494.TildeCH2.tildeH_mul_unified`.
* Section 3 (lines 356–374): `Papers.arxiv_2602_12494.TildeCH2.shift`,
  `Papers.arxiv_2602_12494.TildeCH2.projL`, `Papers.arxiv_2602_12494.TildeCH2.kerLSubmodule`,
  `Papers.arxiv_2602_12494.TildeCH2.mem_kerLSubmodule_iff`.
* Section 3 (`\label{l T g action}`, lines 379–387):
  `Papers.arxiv_2602_12494.TildeCH2.mul_eq_zero_of_projL_eq_zero`.
* Section 3 (`\label{l oe cont}`, lines 389–397):
  `Papers.arxiv_2602_12494.TildeCH2.tildeH_mul_sub_pred_mul_pred`,
  `Papers.arxiv_2602_12494.TildeCH2.tildeH_mul_sub_sub_two_mul`.
* Section 3 (`U(a,b,c)`, lines 399–406): `Papers.arxiv_2602_12494.TildeCH2.tildeU`.
* Section 3 (`\label{l U}`, lines 408–474):
  `Papers.arxiv_2602_12494.TildeCH2.tildeH_add_mul_sub_mul_add`,
  `Papers.arxiv_2602_12494.TildeCH2.tildeH_add_add_sub_mul_sub_mul`.
* Section 3 (`\label{l U ker}`, lines 477–507):
  `Papers.arxiv_2602_12494.TildeCH2.projL_tildeU_add_tildeU_eq_zero`,
  `Papers.arxiv_2602_12494.TildeCH2.projL_tildeU_self_eq_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_12494

private noncomputable def liftIntFinsupp {ι M : Type*} [AddCommGroup M] (f : ι → M) :
    (ι →₀ ℤ) →ₗ[ℤ] M where
  toFun x := x.sum fun i c ↦ c • f i
  map_add' x y := Finsupp.sum_add_index' (fun _ ↦ zero_smul ℤ _) (fun _ _ _ ↦ add_smul _ _ _)
  map_smul' c x := by
    simpa using
      (AddMonoidHom.mk' (fun z : ι →₀ ℤ ↦ z.sum fun i d ↦ d • f i)
        (fun z₁ z₂ ↦ Finsupp.sum_add_index' (fun _ ↦ zero_smul ℤ _)
          (fun _ _ _ ↦ add_smul _ _ _))).map_zsmul c x

private lemma liftIntFinsupp_apply {ι M : Type*} [AddCommGroup M] (f : ι → M) (x : ι →₀ ℤ) :
    liftIntFinsupp f x = x.sum fun i c ↦ c • f i := by simp [liftIntFinsupp]

@[simp]
private lemma liftIntFinsupp_single_one {ι M : Type*} [AddCommGroup M] (f : ι → M) (i : ι) :
    liftIntFinsupp f (Finsupp.single i 1) = f i := by
  simp [liftIntFinsupp_apply, Finsupp.sum_single_index]

private noncomputable def liftIntFinsupp₂ {ι₁ ι₂ M : Type*} [AddCommGroup M] (f : ι₁ → ι₂ → M) :
    (ι₁ →₀ ℤ) →ₗ[ℤ] (ι₂ →₀ ℤ) →ₗ[ℤ] M := liftIntFinsupp fun i ↦ liftIntFinsupp (f i)

@[simp]
private lemma liftIntFinsupp₂_single_one {ι₁ ι₂ M : Type*} [AddCommGroup M]
    (f : ι₁ → ι₂ → M) (i : ι₁) (j : ι₂) :
    liftIntFinsupp₂ f (Finsupp.single i 1) (Finsupp.single j 1) = f i j := by
  simp [liftIntFinsupp₂]

private lemma linearMap_ext_finsupp {ι M : Type*} [AddCommGroup M]
    {f g : (ι →₀ ℤ) →ₗ[ℤ] M} (hfg : ∀ i, f (Finsupp.single i 1) = g (Finsupp.single i 1))
    (x : ι →₀ ℤ) : f x = g x := by
  classical
  induction x using Finsupp.induction with
  | zero => simp
  | single_add i c y _ _ ih =>
    rw [map_add, map_add, show Finsupp.single i c = c • Finsupp.single i (1 : ℤ) by simp,
      LinearMap.map_smul, LinearMap.map_smul, hfg i, ih]

private lemma diag_shift_eq {M : Type*} (F : ℤ → ℤ → M)
    (hstep : ∀ x y : ℤ, F x y = F (x - 1) (y - 1)) (k x y : ℤ) : F (x + k) (y + k) = F x y := by
  have hnat : ∀ (n : ℕ) (u v : ℤ), F (u + n) (v + n) = F u v := fun n u v ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [hstep (u + ((n + 1 : ℕ) : ℤ)) (v + ((n + 1 : ℕ) : ℤ)),
        show u + ((n + 1 : ℕ) : ℤ) - 1 = u + (n : ℤ) by push_cast; ring,
        show v + ((n + 1 : ℕ) : ℤ) - 1 = v + (n : ℤ) by push_cast; ring, ih]
  rcases le_or_gt 0 k with hk | hk
  · rw [← Int.toNat_of_nonneg hk, hnat]
  · set m := (-k).toNat
    have hm : (m : ℤ) = -k := Int.toNat_of_nonneg (by omega)
    rw [← hnat m (x + k) (y + k), show x + k + (m : ℤ) = x by omega,
      show y + k + (m : ℤ) = y by omega]

/-- The associative, non-commutative, non-unital ring $\tilde{\mathrm{CH}}_2$ freely spanned over
$\mathbb{Z}$ by basis elements $\tilde{h}_i$ ($i \in \mathbb{Z}$) with signed reflected
multiplication. -/
@[ext]
structure TildeCH2 where
  /-- Underlying finitely supported coefficient function $\mathbb{Z} \to_0 \mathbb{Z}$. -/
  toFinsupp : ℤ →₀ ℤ

namespace TildeCH2

/-- Coefficient of $\tilde{h}_i$ in an element of $\tilde{\mathrm{CH}}_2$. -/
def coeff (x : TildeCH2) (i : ℤ) : ℤ := x.toFinsupp i

/-- Definitional expansion of `TildeCH2.coeff`. -/
theorem coeff_def (x : TildeCH2) (i : ℤ) : x.coeff i = x.toFinsupp i := by rfl

/-- Two elements of $\tilde{\mathrm{CH}}_2$ are equal if and only if all their
$\tilde{h}_i$-coefficients agree. -/
@[ext]
theorem ext_coeff {x y : TildeCH2} (h : ∀ i, x.coeff i = y.coeff i) : x = y := by ext i; exact h i

/-- Support of an element of $\tilde{\mathrm{CH}}_2$ as a finite set of indices
$i \in \mathbb{Z}$. -/
def support (x : TildeCH2) : Finset ℤ := x.toFinsupp.support

/-- Definitional expansion of `TildeCH2.support`. -/
theorem support_def (x : TildeCH2) : x.support = x.toFinsupp.support := by rfl

@[simp, grind =]
theorem mem_support_iff {x : TildeCH2} {i : ℤ} : i ∈ x.support ↔ x.coeff i ≠ 0 := by
  rw [support_def, coeff_def, Finsupp.mem_support_iff]

/-- The $i$-th basis generator $\tilde{h}_i \in \tilde{\mathrm{CH}}_2$ ($i \in \mathbb{Z}$). -/
noncomputable def tildeH (i : ℤ) : TildeCH2 := ⟨Finsupp.single i 1⟩

/-- Definitional expansion of `TildeCH2.tildeH`. -/
theorem tildeH_def (i : ℤ) : tildeH i = ⟨Finsupp.single i 1⟩ := by rfl

section PrivateRingSetup

@[instance_reducible]
private noncomputable def addCommGroupAux : AddCommGroup TildeCH2 where
  zero := ⟨0⟩; add x y := ⟨x.toFinsupp + y.toFinsupp⟩; neg x := ⟨-x.toFinsupp⟩
  sub x y := ⟨x.toFinsupp - y.toFinsupp⟩; nsmul n x := ⟨n • x.toFinsupp⟩
  zsmul n x := ⟨n • x.toFinsupp⟩; add_assoc _ _ _ := TildeCH2.ext (add_assoc _ _ _)
  zero_add _ := TildeCH2.ext (zero_add _); add_zero _ := TildeCH2.ext (add_zero _)
  neg_add_cancel _ := TildeCH2.ext (neg_add_cancel _); add_comm _ _ := TildeCH2.ext (add_comm _ _)
  sub_eq_add_neg _ _ := TildeCH2.ext (sub_eq_add_neg _ _)
  nsmul_zero _ := TildeCH2.ext (zero_smul ℕ _); nsmul_succ n _ := TildeCH2.ext (succ_nsmul _ n)
  zsmul_zero' _ := TildeCH2.ext (zero_smul ℤ _)
  zsmul_succ' n _ := TildeCH2.ext (SubNegMonoid.zsmul_succ' n _)
  zsmul_neg' n _ := TildeCH2.ext (SubNegMonoid.zsmul_neg' n _)

attribute [local instance] addCommGroupAux

private noncomputable def ofLinearAux : (ℤ →₀ ℤ) →ₗ[ℤ] TildeCH2 where
  toFun := TildeCH2.mk; map_add' _ _ := rfl; map_smul' _ _ := rfl

@[simp]
private lemma ofLinearAux_apply (u : ℤ →₀ ℤ) : ofLinearAux u = ⟨u⟩ := by simp [ofLinearAux]

private noncomputable def toLinearAux : TildeCH2 →ₗ[ℤ] ℤ →₀ ℤ where
  toFun := toFinsupp; map_add' _ _ := rfl; map_smul' _ _ := rfl

@[simp]
private lemma toLinearAux_apply (x : TildeCH2) : toLinearAux x = x.toFinsupp := by
  simp [toLinearAux]

private noncomputable def mulBasisAux (i j : ℤ) : TildeCH2 :=
  Int.sign (i + 1) •
    ∑ k ∈ Finset.range ((tau i).toNat + 1), tildeH (j - tau i + 2 * (k : ℤ))

private noncomputable def mulFinsuppAux : (ℤ →₀ ℤ) →ₗ[ℤ] (ℤ →₀ ℤ) →ₗ[ℤ] TildeCH2 :=
  liftIntFinsupp₂ mulBasisAux

private lemma mulFinsuppAux_single (i j : ℤ) :
    mulFinsuppAux (Finsupp.single i 1) (Finsupp.single j 1) = mulBasisAux i j := by
  simp [mulFinsuppAux]

private lemma neg_one_single_mulFinsuppAux (v : ℤ →₀ ℤ) :
    mulFinsuppAux (Finsupp.single (-1) 1) v = 0 :=
  linearMap_ext_finsupp (g := 0) (fun j ↦ by simp [mulFinsuppAux_single, mulBasisAux]) v

private lemma nonneg_single_mulFinsuppAux_single {i : ℤ} (hi : 0 ≤ i) (j : ℤ) :
    mulFinsuppAux (Finsupp.single i 1) (Finsupp.single j 1) =
      ∑ k ∈ Finset.range (i.toNat + 1), tildeH (j - i + 2 * (k : ℤ)) := by
  rw [mulFinsuppAux_single, mulBasisAux, tau_of_nonneg hi,
    Int.sign_eq_one_of_pos (by omega), one_smul]

private lemma zero_single_mulFinsuppAux (v : ℤ →₀ ℤ) :
    mulFinsuppAux (Finsupp.single 0 1) v = ⟨v⟩ := by
  simpa only [ofLinearAux_apply] using linearMap_ext_finsupp
    (f := mulFinsuppAux (Finsupp.single 0 1)) (g := ofLinearAux)
    (fun j ↦ by simp [nonneg_single_mulFinsuppAux_single (le_refl 0), tildeH_def]) v

private lemma one_single_mulFinsuppAux_single (j : ℤ) :
    mulFinsuppAux (Finsupp.single 1 1) (Finsupp.single j 1) = tildeH (j - 1) + tildeH (j + 1) := by
  rw [nonneg_single_mulFinsuppAux_single (by omega : (0 : ℤ) ≤ 1)]
  simp only [Int.toNat_one, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Nat.cast_zero, mul_zero, add_zero, Nat.cast_one, mul_one, show j - 1 + 2 = j + 1 by ring]

private lemma lt_neg_one_single_mulFinsuppAux {i : ℤ} (hi : i < -1) (v : ℤ →₀ ℤ) :
    mulFinsuppAux (Finsupp.single i 1) v = -mulFinsuppAux (Finsupp.single (tau i) 1) v := by
  refine linearMap_ext_finsupp (f := mulFinsuppAux (Finsupp.single i 1))
    (g := -mulFinsuppAux (Finsupp.single (tau i) 1)) (fun j ↦ ?_) v
  simp only [LinearMap.neg_apply, mulFinsuppAux_single, mulBasisAux]
  have htau0 : 0 ≤ tau i := tau_nonneg_of_ne_neg_one (by omega)
  rw [tau_of_nonneg htau0, Int.sign_eq_neg_one_of_neg (by omega : i + 1 < 0),
    Int.sign_eq_one_of_pos (by omega : 0 < tau i + 1), one_smul, neg_one_smul]

private lemma tildeH_one_assoc_nat (n : ℕ) (m : ℤ) :
    mulFinsuppAux (mulFinsuppAux (Finsupp.single 1 1) (Finsupp.single (n : ℤ) 1)).toFinsupp
        (Finsupp.single m 1) =
      mulFinsuppAux (Finsupp.single 1 1)
        (mulFinsuppAux (Finsupp.single (n : ℤ) 1) (Finsupp.single m 1)).toFinsupp := by
  rw [one_single_mulFinsuppAux_single,
    nonneg_single_mulFinsuppAux_single (Nat.cast_nonneg n), Int.toNat_natCast]
  have htf_add : ∀ p q : TildeCH2, (p + q).toFinsupp = p.toFinsupp + q.toFinsupp := fun _ _ ↦ rfl
  have htf_sum : ∀ (s : Finset ℕ) (g : ℕ → TildeCH2),
      (∑ k ∈ s, g k).toFinsupp = ∑ k ∈ s, (g k).toFinsupp := fun s g ↦ by
    simpa only [toLinearAux_apply] using map_sum toLinearAux g s
  rw [htf_add, map_add, LinearMap.add_apply, htf_sum, map_sum, tildeH_def ((n : ℤ) - 1),
    tildeH_def ((n : ℤ) + 1)]
  have hsum : ∑ k ∈ Finset.range (n + 1),
      mulFinsuppAux (Finsupp.single 1 1) (tildeH (m - (n : ℤ) + 2 * (k : ℤ))).toFinsupp =
      ∑ k ∈ Finset.range (n + 1),
        (tildeH (m - (n : ℤ) - 1 + 2 * (k : ℤ)) + tildeH (m - (n : ℤ) + 1 + 2 * (k : ℤ))) :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [tildeH_def (m - (n : ℤ) + 2 * (k : ℤ)), one_single_mulFinsuppAux_single,
        show m - (n : ℤ) + 2 * (k : ℤ) - 1 = m - (n : ℤ) - 1 + 2 * (k : ℤ) by ring,
        show m - (n : ℤ) + 2 * (k : ℤ) + 1 = m - (n : ℤ) + 1 + 2 * (k : ℤ) by ring]
  rw [hsum]; rcases n with _ | d
  · simp [neg_one_single_mulFinsuppAux, one_single_mulFinsuppAux_single]
  · rw [nonneg_single_mulFinsuppAux_single (by omega : 0 ≤ ((d + 1 : ℕ) : ℤ) - 1),
      nonneg_single_mulFinsuppAux_single (by omega : 0 ≤ ((d + 1 : ℕ) : ℤ) + 1),
      show (((d + 1 : ℕ) : ℤ) - 1).toNat = d by omega,
      show (((d + 1 : ℕ) : ℤ) + 1).toNat = d + 2 by omega, Finset.sum_add_distrib]
    simp_rw [show ∀ k : ℕ, tildeH (m - (((d + 1 : ℕ) : ℤ) - 1) + 2 * (k : ℤ)) =
        tildeH (m - ((d + 1 : ℕ) : ℤ) + 1 + 2 * (k : ℤ)) from fun _ ↦ by congr 1; ring,
      show ∀ k : ℕ, tildeH (m - (((d + 1 : ℕ) : ℤ) + 1) + 2 * (k : ℤ)) =
        tildeH (m - ((d + 1 : ℕ) : ℤ) - 1 + 2 * (k : ℤ)) from fun _ ↦ by congr 1; ring]
    rw [Finset.sum_range_succ (n := d + 2),
      Finset.sum_range_succ (f := fun k ↦ tildeH (m - ((d + 1 : ℕ) : ℤ) + 1 + 2 * (k : ℤ)))
        (n := d + 1),
      show m - ((d + 1 : ℕ) : ℤ) - 1 + 2 * ((d + 2 : ℕ) : ℤ) =
        m - ((d + 1 : ℕ) : ℤ) + 1 + 2 * ((d + 1 : ℕ) : ℤ) by push_cast; ring]; abel

private lemma tildeH_one_assoc_basis (j m : ℤ) :
    mulFinsuppAux (mulFinsuppAux (Finsupp.single 1 1) (Finsupp.single j 1)).toFinsupp
        (Finsupp.single m 1) =
      mulFinsuppAux (Finsupp.single 1 1)
        (mulFinsuppAux (Finsupp.single j 1) (Finsupp.single m 1)).toFinsupp := by
  have htf_add : ∀ p q : TildeCH2, (p + q).toFinsupp = p.toFinsupp + q.toFinsupp := fun _ _ ↦ rfl
  have hneg_tf : ∀ p : TildeCH2, (-p).toFinsupp = -p.toFinsupp := fun _ ↦ rfl
  rcases lt_trichotomy j (-1) with hjlt | rfl | hjgt
  · rcases eq_or_lt_of_le (by omega : j ≤ -2) with rfl | hjlt2
    · rw [one_single_mulFinsuppAux_single, htf_add, map_add, LinearMap.add_apply,
        show (-2 : ℤ) - 1 = -3 by norm_num, show (-2 : ℤ) + 1 = -1 by norm_num,
        tildeH_def (-3), tildeH_def (-1), neg_one_single_mulFinsuppAux, add_zero,
        lt_neg_one_single_mulFinsuppAux (by omega : (-3 : ℤ) < -1),
        lt_neg_one_single_mulFinsuppAux (by omega : (-2 : ℤ) < -1),
        show tau (-3) = 1 by rw [tau_def]; norm_num,
        show tau (-2) = 0 by rw [tau_def]; norm_num,
        zero_single_mulFinsuppAux, hneg_tf, map_neg]
    · rw [one_single_mulFinsuppAux_single, htf_add, map_add, LinearMap.add_apply,
        tildeH_def (j - 1), tildeH_def (j + 1),
        lt_neg_one_single_mulFinsuppAux (by omega : j - 1 < -1),
        lt_neg_one_single_mulFinsuppAux (by omega : j + 1 < -1),
        lt_neg_one_single_mulFinsuppAux hjlt]
      set n := (-j - 2).toNat
      have hn : (n : ℤ) = -j - 2 := Int.toNat_of_nonneg (by omega)
      rw [show tau j = (n : ℤ) by rw [tau_of_lt_neg_one hjlt, hn],
        show tau (j - 1) = (n : ℤ) + 1 by rw [tau_of_lt_neg_one (by omega), hn]; ring,
        show tau (j + 1) = (n : ℤ) - 1 by rw [tau_of_lt_neg_one (by omega), hn]; ring,
        hneg_tf, map_neg, ← tildeH_one_assoc_nat n m, one_single_mulFinsuppAux_single,
        htf_add, map_add, LinearMap.add_apply, tildeH_def, tildeH_def]; abel
  · rw [one_single_mulFinsuppAux_single, htf_add, map_add, LinearMap.add_apply,
      show (-1 : ℤ) - 1 = -2 by norm_num, show (-1 : ℤ) + 1 = 0 by norm_num,
      tildeH_def (-2), tildeH_def 0, neg_one_single_mulFinsuppAux,
      lt_neg_one_single_mulFinsuppAux (by omega : (-2 : ℤ) < -1),
      show tau (-2) = 0 by rw [tau_def]; norm_num, zero_single_mulFinsuppAux,
      neg_add_cancel]; exact (map_zero (mulFinsuppAux (Finsupp.single 1 1))).symm
  · rw [← Int.toNat_of_nonneg (by omega : 0 ≤ j)]; exact tildeH_one_assoc_nat j.toNat m

private lemma one_single_mulFinsuppAux_assoc (v w : ℤ →₀ ℤ) :
    mulFinsuppAux (mulFinsuppAux (Finsupp.single 1 1) v).toFinsupp w =
      mulFinsuppAux (Finsupp.single 1 1) (mulFinsuppAux v w).toFinsupp := by
  simpa only [LinearMap.comp_apply, LinearMap.flip_apply, toLinearAux_apply] using
    linearMap_ext_finsupp
      (f := mulFinsuppAux.flip w ∘ₗ toLinearAux ∘ₗ mulFinsuppAux (Finsupp.single 1 1))
      (g := mulFinsuppAux (Finsupp.single 1 1) ∘ₗ toLinearAux ∘ₗ mulFinsuppAux.flip w) (fun j ↦ by
        simpa only [LinearMap.comp_apply, LinearMap.flip_apply, toLinearAux_apply] using
          linearMap_ext_finsupp
            (f := mulFinsuppAux (mulFinsuppAux (Finsupp.single 1 1) (Finsupp.single j 1)).toFinsupp)
            (g := mulFinsuppAux (Finsupp.single 1 1) ∘ₗ toLinearAux ∘ₗ
              mulFinsuppAux (Finsupp.single j 1))
            (fun m ↦ by simpa only [LinearMap.comp_apply, toLinearAux_apply] using
              tildeH_one_assoc_basis j m) w) v

private lemma nat_single_mulFinsuppAux_assoc :
    ∀ (n : ℕ) (v w : ℤ →₀ ℤ),
      mulFinsuppAux (mulFinsuppAux (Finsupp.single (n : ℤ) 1) v).toFinsupp w =
        mulFinsuppAux (Finsupp.single (n : ℤ) 1) (mulFinsuppAux v w).toFinsupp
  | 0, v, w => by simp [zero_single_mulFinsuppAux]
  | 1, v, w => by simpa using one_single_mulFinsuppAux_assoc v w
  | n + 2, v, w => by
    have hrec : Finsupp.single ((n + 2 : ℕ) : ℤ) (1 : ℤ) =
        (mulFinsuppAux (Finsupp.single 1 1) (Finsupp.single ((n + 1 : ℕ) : ℤ) 1)).toFinsupp -
          Finsupp.single (n : ℤ) 1 := by
      have h1 := congrArg TildeCH2.toFinsupp (one_single_mulFinsuppAux_single ((n + 1 : ℕ) : ℤ))
      have htf : ∀ p q : TildeCH2, (p + q).toFinsupp = p.toFinsupp + q.toFinsupp := fun _ _ ↦ rfl
      rw [h1, htf, show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by push_cast; ring,
        show ((n + 1 : ℕ) : ℤ) + 1 = ((n + 2 : ℕ) : ℤ) by push_cast; ring,
        tildeH_def, tildeH_def]; abel
    have hsub : ∀ p q : TildeCH2, (p - q).toFinsupp = p.toFinsupp - q.toFinsupp := fun _ _ ↦ rfl
    rw [hrec, map_sub, LinearMap.sub_apply, hsub, map_sub, LinearMap.sub_apply,
      one_single_mulFinsuppAux_assoc (Finsupp.single ((n + 1 : ℕ) : ℤ) 1) v,
      one_single_mulFinsuppAux_assoc
        (mulFinsuppAux (Finsupp.single ((n + 1 : ℕ) : ℤ) 1) v).toFinsupp w,
      nat_single_mulFinsuppAux_assoc (n + 1) v w, nat_single_mulFinsuppAux_assoc n v w,
      ← one_single_mulFinsuppAux_assoc (Finsupp.single ((n + 1 : ℕ) : ℤ) 1)
        (mulFinsuppAux v w).toFinsupp, ← LinearMap.sub_apply, ← map_sub]

private lemma single_mulFinsuppAux_assoc (i : ℤ) (v w : ℤ →₀ ℤ) :
    mulFinsuppAux (mulFinsuppAux (Finsupp.single i 1) v).toFinsupp w =
      mulFinsuppAux (Finsupp.single i 1) (mulFinsuppAux v w).toFinsupp := by
  have hneg_tf : ∀ p : TildeCH2, (-p).toFinsupp = -p.toFinsupp := fun _ ↦ rfl
  rcases lt_trichotomy i (-1) with hilt | rfl | higt
  · rw [lt_neg_one_single_mulFinsuppAux hilt, lt_neg_one_single_mulFinsuppAux hilt, hneg_tf,
      map_neg, LinearMap.neg_apply,
      ← Int.toNat_of_nonneg (tau_nonneg_of_ne_neg_one (by omega)),
      nat_single_mulFinsuppAux_assoc]
  · rw [neg_one_single_mulFinsuppAux, neg_one_single_mulFinsuppAux]
    exact map_zero (mulFinsuppAux.flip w)
  · rw [← Int.toNat_of_nonneg (by omega : 0 ≤ i)]; exact nat_single_mulFinsuppAux_assoc i.toNat v w

private lemma mulFinsuppAux_assoc (u v w : ℤ →₀ ℤ) :
    mulFinsuppAux (mulFinsuppAux u v).toFinsupp w =
      mulFinsuppAux u (mulFinsuppAux v w).toFinsupp := by
  simpa only [LinearMap.comp_apply, LinearMap.flip_apply, toLinearAux_apply] using
    linearMap_ext_finsupp
      (f := mulFinsuppAux.flip w ∘ₗ toLinearAux ∘ₗ mulFinsuppAux.flip v)
      (g := mulFinsuppAux.flip (mulFinsuppAux v w).toFinsupp)
      (fun i ↦ by simpa only [LinearMap.comp_apply, LinearMap.flip_apply, toLinearAux_apply] using
        single_mulFinsuppAux_assoc i v w) u

private lemma rawMul_eq_mulFinsuppAux (x y : TildeCH2) :
    (⟨x.toFinsupp.sum fun i a ↦ a • y.toFinsupp.sum fun j b ↦
      b • Int.sign (i + 1) • ∑ k ∈ Finset.range ((tau i).toNat + 1),
        Finsupp.single (j - tau i + 2 * (k : ℤ)) 1⟩ : TildeCH2) =
      mulFinsuppAux x.toFinsupp y.toFinsupp := TildeCH2.ext <| by
  have htf : ∀ i j : ℤ, (mulBasisAux i j).toFinsupp =
      Int.sign (i + 1) • ∑ k ∈ Finset.range ((tau i).toNat + 1),
        Finsupp.single (j - tau i + 2 * (k : ℤ)) 1 := fun i j ↦ by
    rw [mulBasisAux, ← toLinearAux_apply, LinearMap.map_smul, map_sum]; simp [tildeH_def]
  rw [← toLinearAux_apply (mulFinsuppAux x.toFinsupp y.toFinsupp)]
  simp only [mulFinsuppAux, liftIntFinsupp₂, liftIntFinsupp_apply, Finsupp.sum,
    LinearMap.sum_apply, LinearMap.smul_apply, map_sum, LinearMap.map_smul]
  simp only [toLinearAux_apply]
  exact Finset.sum_congr rfl fun i _ ↦
    congrArg _ (Finset.sum_congr rfl fun j _ ↦ congrArg _ (htf i j).symm)

private lemma rawMul_zero_left (v : ℤ →₀ ℤ) : mulFinsuppAux 0 v = ⟨0⟩ :=
  LinearMap.map_zero₂ mulFinsuppAux v
private lemma rawMul_zero_right (u : ℤ →₀ ℤ) : mulFinsuppAux u 0 = ⟨0⟩ := map_zero (mulFinsuppAux u)
private lemma rawMul_add_left (u v₁ v₂ : ℤ →₀ ℤ) : mulFinsuppAux u (v₁ + v₂) =
    ⟨(mulFinsuppAux u v₁).toFinsupp + (mulFinsuppAux u v₂).toFinsupp⟩ :=
  map_add (mulFinsuppAux u) v₁ v₂
private lemma rawMul_add_right (u₁ u₂ v : ℤ →₀ ℤ) : mulFinsuppAux (u₁ + u₂) v =
    ⟨(mulFinsuppAux u₁ v).toFinsupp + (mulFinsuppAux u₂ v).toFinsupp⟩ :=
  LinearMap.map_add₂ mulFinsuppAux u₁ u₂ v
private lemma rawMul_smul_left (c : ℤ) (u v : ℤ →₀ ℤ) :
    mulFinsuppAux (c • u) v = ⟨c • (mulFinsuppAux u v).toFinsupp⟩ :=
  LinearMap.map_smul₂ mulFinsuppAux c u v
private lemma rawMul_smul_right (c : ℤ) (u v : ℤ →₀ ℤ) :
    mulFinsuppAux u (c • v) = ⟨c • (mulFinsuppAux u v).toFinsupp⟩ :=
  LinearMap.map_smul (mulFinsuppAux u) c v
private lemma rawMul_lt_neg_one {i : ℤ} (hi : i < -1) (v : ℤ →₀ ℤ) :
    mulFinsuppAux (Finsupp.single i 1) v =
      ⟨-(mulFinsuppAux (Finsupp.single (tau i) 1) v).toFinsupp⟩ :=
  lt_neg_one_single_mulFinsuppAux hi v
private lemma rawMul_single_single (i j : ℤ) :
    (mulFinsuppAux (Finsupp.single i 1) (Finsupp.single j 1)).toFinsupp =
      Int.sign (i + 1) • ∑ k ∈ Finset.range ((tau i).toNat + 1),
        Finsupp.single (j - tau i + 2 * (k : ℤ)) 1 := by
  rw [mulFinsuppAux_single, mulBasisAux, ← toLinearAux_apply, LinearMap.map_smul, map_sum]
  simp [tildeH_def]

end PrivateRingSetup

/-- Non-unital associative ring structure on $\tilde{\mathrm{CH}}_2$. -/
noncomputable instance instNonUnitalRing : NonUnitalRing TildeCH2 where
  zero := ⟨0⟩; add x y := ⟨x.toFinsupp + y.toFinsupp⟩; neg x := ⟨-x.toFinsupp⟩
  sub x y := ⟨x.toFinsupp - y.toFinsupp⟩; nsmul n x := ⟨n • x.toFinsupp⟩
  zsmul n x := ⟨n • x.toFinsupp⟩
  mul x y := ⟨x.toFinsupp.sum fun i a ↦ a • y.toFinsupp.sum fun j b ↦
    b • Int.sign (i + 1) • ∑ k ∈ Finset.range ((tau i).toNat + 1),
      Finsupp.single (j - tau i + 2 * (k : ℤ)) 1⟩
  add_assoc _ _ _ := by exact TildeCH2.ext (add_assoc _ _ _)
  zero_add _ := by exact TildeCH2.ext (zero_add _)
  add_zero _ := by exact TildeCH2.ext (add_zero _)
  neg_add_cancel _ := by exact TildeCH2.ext (neg_add_cancel _)
  add_comm _ _ := by exact TildeCH2.ext (add_comm _ _)
  sub_eq_add_neg _ _ := by exact TildeCH2.ext (sub_eq_add_neg _ _)
  nsmul_zero _ := by exact TildeCH2.ext (zero_smul ℕ _)
  nsmul_succ n _ := by exact TildeCH2.ext (succ_nsmul _ n)
  zsmul_zero' _ := by exact TildeCH2.ext (zero_smul ℤ _)
  zsmul_succ' n _ := by exact TildeCH2.ext (SubNegMonoid.zsmul_succ' n _)
  zsmul_neg' n _ := by exact TildeCH2.ext (SubNegMonoid.zsmul_neg' n _)
  left_distrib x y z := by
    exact (rawMul_eq_mulFinsuppAux x ⟨y.toFinsupp + z.toFinsupp⟩).trans
      ((rawMul_add_left x.toFinsupp y.toFinsupp z.toFinsupp).trans
      (TildeCH2.ext (congrArg₂ (· + ·)
        (congrArg TildeCH2.toFinsupp (rawMul_eq_mulFinsuppAux x y)).symm
        (congrArg TildeCH2.toFinsupp (rawMul_eq_mulFinsuppAux x z)).symm)))
  right_distrib x y z := by
    exact (rawMul_eq_mulFinsuppAux ⟨x.toFinsupp + y.toFinsupp⟩ z).trans
      ((rawMul_add_right x.toFinsupp y.toFinsupp z.toFinsupp).trans
      (TildeCH2.ext (congrArg₂ (· + ·)
        (congrArg TildeCH2.toFinsupp (rawMul_eq_mulFinsuppAux x z)).symm
        (congrArg TildeCH2.toFinsupp (rawMul_eq_mulFinsuppAux y z)).symm)))
  zero_mul y := by exact (rawMul_eq_mulFinsuppAux ⟨0⟩ y).trans (rawMul_zero_left y.toFinsupp)
  mul_zero x := by exact (rawMul_eq_mulFinsuppAux x ⟨0⟩).trans (rawMul_zero_right x.toFinsupp)
  mul_assoc x y z := by
    exact (rawMul_eq_mulFinsuppAux _ z).trans ((congrArg (mulFinsuppAux · z.toFinsupp)
      (congrArg TildeCH2.toFinsupp (rawMul_eq_mulFinsuppAux x y))).trans
      ((mulFinsuppAux_assoc x.toFinsupp y.toFinsupp z.toFinsupp).trans
      ((congrArg (mulFinsuppAux x.toFinsupp)
        (congrArg TildeCH2.toFinsupp (rawMul_eq_mulFinsuppAux y z)).symm).trans
      (rawMul_eq_mulFinsuppAux x _).symm)))

@[simp] private theorem toFinsupp_zero : (0 : TildeCH2).toFinsupp = 0 := rfl
@[simp] private theorem toFinsupp_add (x y : TildeCH2) :
    (x + y).toFinsupp = x.toFinsupp + y.toFinsupp := rfl
@[simp] private theorem toFinsupp_neg (x : TildeCH2) : (-x).toFinsupp = -x.toFinsupp := rfl
@[simp] private theorem toFinsupp_zsmul (c : ℤ) (x : TildeCH2) :
    (c • x).toFinsupp = c • x.toFinsupp := rfl
@[simp] private theorem toFinsupp_nsmul (n : ℕ) (x : TildeCH2) :
    (n • x).toFinsupp = n • x.toFinsupp := rfl
private theorem mul_eq_mulFinsuppAux (x y : TildeCH2) :
    x * y = mulFinsuppAux x.toFinsupp y.toFinsupp := rawMul_eq_mulFinsuppAux x y

/-- Left $\mathbb{Z}$-scalar compatibility $(c \cdot x) y = c \cdot (x y)$ on
$\tilde{\mathrm{CH}}_2$. -/
instance instIsScalarTowerInt : IsScalarTower ℤ TildeCH2 TildeCH2 where
  smul_assoc c x y := by
    change (c • x) * y = c • (x * y)
    rw [mul_eq_mulFinsuppAux, mul_eq_mulFinsuppAux, toFinsupp_zsmul]
    exact rawMul_smul_left c x.toFinsupp y.toFinsupp

/-- Right $\mathbb{Z}$-scalar compatibility $x (c \cdot y) = c \cdot (x y)$ on
$\tilde{\mathrm{CH}}_2$. -/
instance instSMulCommClassInt : SMulCommClass ℤ TildeCH2 TildeCH2 where
  smul_comm c x y := by
    change c • (x * y) = x * (c • y)
    rw [mul_eq_mulFinsuppAux, mul_eq_mulFinsuppAux, toFinsupp_zsmul]
    exact (rawMul_smul_right c x.toFinsupp y.toFinsupp).symm

@[simp, grind =] theorem coeff_zero (i : ℤ) : (0 : TildeCH2).coeff i = 0 := by rfl
@[simp, grind =] theorem coeff_add (x y : TildeCH2) (i : ℤ) :
    (x + y).coeff i = x.coeff i + y.coeff i := by rfl
@[simp, grind =] theorem coeff_sub (x y : TildeCH2) (i : ℤ) :
    (x - y).coeff i = x.coeff i - y.coeff i := by rfl
@[simp, grind =] theorem coeff_neg (x : TildeCH2) (i : ℤ) : (-x).coeff i = -x.coeff i := by rfl
@[simp, grind =] theorem coeff_smul (c : ℤ) (x : TildeCH2) (i : ℤ) :
    (c • x).coeff i = c * x.coeff i := by simp [coeff_def]
@[simp, grind =] theorem coeff_nsmul (n : ℕ) (x : TildeCH2) (i : ℤ) :
    (n • x).coeff i = n • x.coeff i := by simp [coeff_def]

@[simp, grind =]
theorem coeff_sum {ι : Type*} (s : Finset ι) (f : ι → TildeCH2) (i : ℤ) :
    (∑ a ∈ s, f a).coeff i = ∑ a ∈ s, (f a).coeff i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

@[simp, grind =]
theorem coeff_tildeH (i j : ℤ) : (tildeH i).coeff j = if i = j then 1 else 0 := by
  simp [coeff_def, tildeH_def, Finsupp.single_apply]

/-- Every element of $\tilde{\mathrm{CH}}_2$ expands uniquely as a finite $\mathbb{Z}$-linear
combination of basis elements $\tilde{h}_i$. -/
theorem eq_sum_tildeH (x : TildeCH2) : x = ∑ i ∈ x.support, x.coeff i • tildeH i := by
  ext j; rw [coeff_sum]; simp only [coeff_smul, coeff_tildeH, mul_ite, mul_one, mul_zero]
  classical
  by_cases hj : j ∈ x.support
  · rw [Finset.sum_eq_single j (fun b _ hbj ↦ by simp [hbj]) (fun hnot ↦ absurd hj hnot)]; simp
  · rw [Finset.sum_eq_zero (fun b hb ↦ by simp [show b ≠ j from fun h ↦ hj (h ▸ hb)])]
    simpa [mem_support_iff] using hj

/-- Induction principle for $\tilde{\mathrm{CH}}_2$ along the $\mathbb{Z}$-basis
$\{\tilde{h}_i\}_{i \in \mathbb{Z}}$. -/
theorem induction_on {P : TildeCH2 → Prop} (x : TildeCH2) (h0 : P 0)
    (hadd : ∀ i (c : ℤ) y, P y → P (c • tildeH i + y)) : P x := by
  rw [eq_sum_tildeH x]; classical
  induction x.support using Finset.induction_on with
  | empty => simpa using h0
  | insert i s hi ih => rw [Finset.sum_insert hi]; exact hadd i (x.coeff i) _ ih

private noncomputable def toLinear : TildeCH2 →ₗ[ℤ] ℤ →₀ ℤ where
  toFun := toFinsupp; map_add' _ _ := rfl; map_smul' _ _ := rfl

@[simp]
private lemma toLinear_apply (x : TildeCH2) : toLinear x = x.toFinsupp := by simp [toLinear]

private lemma linearMap_ext_tildeH {M : Type*} [AddCommGroup M] {f g : TildeCH2 →ₗ[ℤ] M}
    (hfg : ∀ i, f (tildeH i) = g (tildeH i)) (x : TildeCH2) : f x = g x := by
  induction x using TildeCH2.induction_on with
  | h0 => simp
  | hadd i c y ih => rw [map_add, map_add, LinearMap.map_smul, LinearMap.map_smul, hfg i, ih]

/-- Unified product formula for basis elements $\tilde{h}_i$ and $\tilde{h}_j$ in
$\tilde{\mathrm{CH}}_2$ across all $i, j \in \mathbb{Z}$. -/
theorem tildeH_mul_unified (i j : ℤ) :
    tildeH i * tildeH j = Int.sign (i + 1) •
      ∑ k ∈ Finset.range ((tau i).toNat + 1), tildeH (j - tau i + 2 * (k : ℤ)) := by
  refine TildeCH2.ext ?_
  rw [mul_eq_mulFinsuppAux, tildeH_def i, tildeH_def j, rawMul_single_single,
    ← toLinear_apply, LinearMap.map_smul, map_sum]; simp [tildeH_def]

/-- Left multiplication by $\tilde{h}_{-1}$ annihilates $\tilde{\mathrm{CH}}_2$. -/
@[simp, grind =]
theorem tildeH_neg_one_mul (x : TildeCH2) : tildeH (-1) * x = 0 := by
  rw [mul_eq_mulFinsuppAux, tildeH_def]; exact neg_one_single_mulFinsuppAux x.toFinsupp

/-- Product of $\tilde{h}_i$ and $\tilde{h}_j$ in $\tilde{\mathrm{CH}}_2$ for $i \ge 0$. -/
theorem tildeH_mul_of_nonneg {i : ℤ} (hi : 0 ≤ i) (j : ℤ) :
    tildeH i * tildeH j = ∑ k ∈ Finset.range (i.toNat + 1), tildeH (j - i + 2 * (k : ℤ)) := by
  rw [tildeH_mul_unified, tau_of_nonneg hi, Int.sign_eq_one_of_pos (by omega), one_smul]

/-- Left multiplication by $\tilde{h}_i$ for $i < -1$ equals minus left multiplication by
$\tilde{h}_{\tau(i)}$. -/
theorem tildeH_mul_of_lt_neg_one {i : ℤ} (hi : i < -1) (x : TildeCH2) :
    tildeH i * x = -(tildeH (tau i) * x) := by
  rw [mul_eq_mulFinsuppAux, mul_eq_mulFinsuppAux, tildeH_def, tildeH_def]
  exact rawMul_lt_neg_one hi x.toFinsupp

/-- The basis element $\tilde{h}_0$ is a left multiplicative identity on $\tilde{\mathrm{CH}}_2$. -/
@[simp, grind =]
theorem tildeH_zero_mul (x : TildeCH2) : tildeH 0 * x = x := by
  rw [mul_eq_mulFinsuppAux, tildeH_def, zero_single_mulFinsuppAux]

private lemma tildeH_one_mul_tildeH (j : ℤ) :
    tildeH 1 * tildeH j = tildeH (j - 1) + tildeH (j + 1) := by
  rw [tildeH_mul_of_nonneg (by omega : (0 : ℤ) ≤ 1)]
  simp only [Int.toNat_one, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Nat.cast_zero, mul_zero, add_zero, Nat.cast_one, mul_one, show j - 1 + 2 = j + 1 by ring]

/-- Sanity witness that $\tilde{\mathrm{CH}}_2$ is non-commutative and $\tilde{h}_0$ is not a
right multiplicative identity: $\tilde{h}_0 \tilde{h}_1 \ne \tilde{h}_1 \tilde{h}_0$. -/
theorem tildeH_zero_mul_tildeH_one_ne_comm :
    tildeH 0 * tildeH 1 ≠ tildeH 1 * tildeH 0 := by
  intro hEq; have hc := congrArg (fun x ↦ x.coeff (-1)) hEq
  rw [tildeH_zero_mul, tildeH_one_mul_tildeH 0] at hc; simp at hc

/-- The $\mathbb{Z}$-linear index-shift operator $S_k : \tilde{\mathrm{CH}}_2 \to
\tilde{\mathrm{CH}}_2$ sending $\tilde{h}_i \mapsto \tilde{h}_{i + k}$. -/
noncomputable def shift (k : ℤ) : TildeCH2 →ₗ[ℤ] TildeCH2 :=
  (liftIntFinsupp fun i : ℤ ↦ tildeH (i + k)).comp toLinear

/-- Expansion of `TildeCH2.shift` over `TildeCH2.support`. -/
theorem shift_def (k : ℤ) (x : TildeCH2) :
    shift k x = ∑ i ∈ x.support, x.coeff i • tildeH (i + k) := by
  simp [shift, liftIntFinsupp_apply, Finsupp.sum, support_def, coeff_def]

@[simp, grind =]
theorem shift_tildeH (k i : ℤ) : shift k (tildeH i) = tildeH (i + k) := by simp [shift, tildeH_def]

/-- The zero shift $S_0$ acts as the identity on $\tilde{\mathrm{CH}}_2$. -/
@[simp, grind =]
theorem shift_zero (x : TildeCH2) : shift 0 x = x := by
  simpa only [LinearMap.id_apply] using
    linearMap_ext_tildeH (f := shift 0) (g := LinearMap.id) (fun i ↦ by simp) x

/-- Addition of shift parameters corresponds to composition of shift operators. -/
theorem shift_add (k₁ k₂ : ℤ) (x : TildeCH2) :
    shift (k₁ + k₂) x = shift k₁ (shift k₂ x) := by
  simpa only [LinearMap.comp_apply] using
    linearMap_ext_tildeH (f := shift (k₁ + k₂)) (g := shift k₁ ∘ₗ shift k₂)
      (fun i ↦ by simp only [LinearMap.comp_apply, shift_tildeH]; congr 1; ring) x

@[simp, grind =]
theorem shift_shift (k₁ k₂ : ℤ) (x : TildeCH2) :
    shift k₁ (shift k₂ x) = shift (k₁ + k₂) x := (shift_add k₁ k₂ x).symm

/-- Left multiplication by $\tilde{h}_1$ decomposes as the sum of shifts $S_{-1} + S_1$. -/
theorem tildeH_one_mul_eq_shift (x : TildeCH2) :
    tildeH 1 * x = shift (-1) x + shift 1 x := by
  simpa only [LinearMap.mulLeft_apply, LinearMap.add_apply] using
    linearMap_ext_tildeH (f := LinearMap.mulLeft ℤ (tildeH 1)) (g := shift (-1) + shift 1)
      (fun j ↦ by simp [tildeH_one_mul_tildeH, sub_eq_add_neg]) x

/-- The $\mathbb{Z}$-linear projection $L : \tilde{\mathrm{CH}}_2 \to \mathrm{CH}_2$ sending
$\tilde{h}_i \mapsto \mathrm{sgn}(i + 1) h_{\tau(i)}$. -/
noncomputable def projLLinear : TildeCH2 →ₗ[ℤ] CH2 :=
  (liftIntFinsupp fun i : ℤ ↦ Int.sign (i + 1) • CH2.h (tau i).toNat).comp toLinear

private lemma projLLinear_tildeH (i : ℤ) :
    projLLinear (tildeH i) = Int.sign (i + 1) • CH2.h (tau i).toNat := by
  simp [projLLinear, tildeH_def]

private lemma projLLinear_tildeH_nonneg {i : ℤ} (hi : 0 ≤ i) :
    projLLinear (tildeH i) = CH2.h i.toNat := by
  rw [projLLinear_tildeH, tau_of_nonneg hi, Int.sign_eq_one_of_pos (by omega), one_smul]

private lemma projLLinear_tildeH_lt_neg_one {i : ℤ} (hi : i < -1) :
    projLLinear (tildeH i) = -CH2.h (tau i).toNat := by
  rw [projLLinear_tildeH, Int.sign_eq_neg_one_of_neg (by omega), neg_one_smul]

private lemma projLLinear_tildeH_one_mul_basis (j : ℤ) :
    projLLinear (tildeH 1 * tildeH j) = CH2.h 1 * projLLinear (tildeH j) := by
  rw [tildeH_one_mul_tildeH j, map_add]
  have ch1 : ∀ d : ℕ, CH2.h 1 * CH2.h (d + 1) = CH2.h d + CH2.h (d + 2) := fun d ↦ by
    rw [CH2.h_mul_h_min, show min 1 (d + 1) = 1 by omega,
      show Int.natAbs (((d + 1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) = d by omega,
      Finset.sum_range_succ, Finset.sum_range_one]; simp
  rcases lt_trichotomy j (-1) with hjlt | rfl | hjgt
  · rcases eq_or_lt_of_le (by omega : j ≤ -2) with rfl | hjlt2
    · rw [show (-2 : ℤ) - 1 = -3 by norm_num, show (-2 : ℤ) + 1 = -1 by norm_num,
        projLLinear_tildeH_lt_neg_one (by omega), projLLinear_tildeH (-1),
        projLLinear_tildeH_lt_neg_one (by omega),
        show (tau (-3)).toNat = 1 by rw [tau_def]; norm_num,
        show (tau (-2)).toNat = 0 by rw [tau_def]; norm_num]; simp [← CH2.one_eq_h_zero]
    · rw [projLLinear_tildeH_lt_neg_one (by omega : j - 1 < -1),
        projLLinear_tildeH_lt_neg_one (by omega : j + 1 < -1), projLLinear_tildeH_lt_neg_one hjlt]
      set d := (-j - 3).toNat
      have hd : (d : ℤ) = -j - 3 := Int.toNat_of_nonneg (by omega)
      rw [show (tau j).toNat = d + 1 by rw [tau_of_lt_neg_one hjlt]; omega,
        show (tau (j - 1)).toNat = d + 2 by rw [tau_of_lt_neg_one (by omega)]; omega,
        show (tau (j + 1)).toNat = d by rw [tau_of_lt_neg_one (by omega)]; omega,
        mul_neg, ch1 d]; abel
  · rw [show (-1 : ℤ) - 1 = -2 by norm_num, show (-1 : ℤ) + 1 = 0 by norm_num,
      projLLinear_tildeH_lt_neg_one (by omega), projLLinear_tildeH_nonneg (le_refl 0),
      projLLinear_tildeH (-1), show (tau (-2)).toNat = 0 by rw [tau_def]; norm_num]; simp
  · rcases eq_or_lt_of_le (by omega : 0 ≤ j) with rfl | hjpos
    · simp [projLLinear_tildeH (-1), projLLinear_tildeH_nonneg (by omega : (0 : ℤ) ≤ 1),
        projLLinear_tildeH_nonneg (le_refl 0), ← CH2.one_eq_h_zero]
    · rw [projLLinear_tildeH_nonneg (by omega : 0 ≤ j - 1),
        projLLinear_tildeH_nonneg (by omega : 0 ≤ j + 1),
        projLLinear_tildeH_nonneg (by omega : 0 ≤ j)]
      set d := (j - 1).toNat
      rw [show j.toNat = d + 1 by omega, show (j + 1).toNat = d + 2 by omega, ch1 d]

private lemma projLLinear_tildeH_one_mul (y : TildeCH2) :
    projLLinear (tildeH 1 * y) = CH2.h 1 * projLLinear y := by
  simpa only [LinearMap.comp_apply, LinearMap.mulLeft_apply] using
    linearMap_ext_tildeH (f := projLLinear ∘ₗ LinearMap.mulLeft ℤ (tildeH 1))
      (g := LinearMap.mulLeft ℤ (CH2.h 1) ∘ₗ projLLinear)
      (fun j ↦ by simpa only [LinearMap.comp_apply, LinearMap.mulLeft_apply] using
        projLLinear_tildeH_one_mul_basis j) y

private lemma projLLinear_tildeH_nat_mul :
    ∀ (n : ℕ) (y : TildeCH2), projLLinear (tildeH (n : ℤ) * y) = CH2.h n * projLLinear y
  | 0, y => by simp [← CH2.one_eq_h_zero]
  | 1, y => by simpa using projLLinear_tildeH_one_mul y
  | n + 2, y => by
    have hrecT : tildeH ((n + 2 : ℕ) : ℤ) =
        tildeH 1 * tildeH ((n + 1 : ℕ) : ℤ) - tildeH (n : ℤ) := by
      rw [tildeH_one_mul_tildeH, show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by push_cast; ring,
        show ((n + 1 : ℕ) : ℤ) + 1 = ((n + 2 : ℕ) : ℤ) by push_cast; ring]; abel
    have hrecC : CH2.h (n + 2) = CH2.h 1 * CH2.h (n + 1) - CH2.h n := by
      rw [CH2.h_mul_h_min, show min 1 (n + 1) = 1 by omega,
        show Int.natAbs (((n + 1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) = n by omega,
        Finset.sum_range_succ, Finset.sum_range_one]; simp only [mul_zero, add_zero, mul_one]; abel
    rw [hrecT, sub_mul, map_sub, mul_assoc, projLLinear_tildeH_one_mul,
      projLLinear_tildeH_nat_mul (n + 1) y, projLLinear_tildeH_nat_mul n y, hrecC,
      sub_mul, mul_assoc]

private lemma projLLinear_mul (x y : TildeCH2) :
    projLLinear (x * y) = projLLinear x * projLLinear y := by
  simpa only [LinearMap.comp_apply, LinearMap.mulRight_apply] using
    linearMap_ext_tildeH (f := projLLinear ∘ₗ LinearMap.mulRight ℤ y)
      (g := LinearMap.mulRight ℤ (projLLinear y) ∘ₗ projLLinear) (fun i ↦ by
        simp only [LinearMap.comp_apply, LinearMap.mulRight_apply]
        rcases lt_trichotomy i (-1) with hilt | rfl | higt
        · rw [tildeH_mul_of_lt_neg_one hilt, map_neg, projLLinear_tildeH_lt_neg_one hilt, neg_mul]
          set n := (tau i).toNat
          rw [← Int.toNat_of_nonneg (tau_nonneg_of_ne_neg_one (by omega : i ≠ -1)),
            projLLinear_tildeH_nat_mul n y]
        · simp [projLLinear_tildeH (-1)]
        · rw [projLLinear_tildeH_nonneg (by omega), ← Int.toNat_of_nonneg (by omega : 0 ≤ i),
            projLLinear_tildeH_nat_mul i.toNat y, Int.toNat_natCast]) x

/-- The non-unital ring homomorphism $L : \tilde{\mathrm{CH}}_2 \to \mathrm{CH}_2$ sending
$\tilde{h}_i \mapsto \mathrm{sgn}(i + 1) h_{\tau(i)}$. -/
noncomputable def projL : TildeCH2 →ₙ+* CH2 where
  toFun := projLLinear
  map_mul' x y := by exact projLLinear_mul x y
  map_zero' := by exact map_zero projLLinear
  map_add' x y := by exact map_add projLLinear x y

@[simp, grind =]
theorem projLLinear_apply (x : TildeCH2) : projLLinear x = projL x := by
  rw [← NonUnitalRingHom.coe_toMulHom, projL]; simp only [MulHom.coe_mk]

/-- Expansion of `TildeCH2.projL` over `TildeCH2.support`. -/
theorem projL_def (x : TildeCH2) :
    projL x = ∑ i ∈ x.support, x.coeff i • (Int.sign (i + 1) • CH2.h (tau i).toNat) := by
  rw [← projLLinear_apply]
  simp only [projLLinear, LinearMap.comp_apply, liftIntFinsupp_apply, toLinear_apply,
    Finsupp.sum, support_def, coeff_def]

@[simp, grind =]
theorem projL_tildeH (i : ℤ) :
    projL (tildeH i) = Int.sign (i + 1) • CH2.h (tau i).toNat := by
  rw [← projLLinear_apply, projLLinear_tildeH]

/-- `TildeCH2.projL` maps $0$ to $0$. -/
theorem projL_zero : projL 0 = 0 := map_zero projL

/-- `TildeCH2.projL` preserves addition. -/
theorem projL_add (x y : TildeCH2) : projL (x + y) = projL x + projL y := map_add projL x y

/-- `TildeCH2.projL` preserves subtraction. -/
theorem projL_sub (x y : TildeCH2) : projL (x - y) = projL x - projL y := map_sub projL x y

/-- `TildeCH2.projL` preserves negation. -/
theorem projL_neg (x : TildeCH2) : projL (-x) = -projL x := map_neg projL x

/-- `TildeCH2.projL` preserves multiplication. -/
theorem projL_mul (x y : TildeCH2) : projL (x * y) = projL x * projL y := map_mul projL x y

/-- `TildeCH2.projL` is $\mathbb{Z}$-linear. -/
theorem projL_smul (c : ℤ) (x : TildeCH2) : projL (c • x) = c • projL x := map_zsmul projL c x

/-- `TildeCH2.projL` commutes with finite sums. -/
theorem projL_sum {ι : Type*} (s : Finset ι) (f : ι → TildeCH2) :
    projL (∑ a ∈ s, f a) = ∑ a ∈ s, projL (f a) := map_sum projL f s

/-- The $\mathbb{Z}$-submodule of $\tilde{\mathrm{CH}}_2$ generated by $\tilde{h}_{-1}$ and all
reflection pairs $\tilde{h}_{-i} + \tilde{h}_{i - 2}$ ($i \in \mathbb{Z}$). -/
noncomputable def kerLSubmodule : Submodule ℤ TildeCH2 :=
  Submodule.span ℤ ({tildeH (-1)} ∪ Set.range fun i : ℤ ↦ tildeH (-i) + tildeH (i - 2))

/-- Definitional expansion of `TildeCH2.kerLSubmodule`. -/
theorem kerLSubmodule_def :
    kerLSubmodule =
      Submodule.span ℤ ({tildeH (-1)} ∪ Set.range fun i : ℤ ↦ tildeH (-i) + tildeH (i - 2)) := by
  rfl

private lemma projL_tildeH_add_reflect (u : ℤ) : projL (tildeH u + tildeH (-u - 2)) = 0 := by
  rw [map_add, projL_tildeH, projL_tildeH, tau_neg_sub_two,
    show -u - 2 + 1 = -(u + 1) by ring, Int.sign_neg, neg_smul, add_neg_cancel]

private noncomputable def ch2ToLinear : CH2 →ₗ[ℤ] ℕ →₀ ℤ where
  toFun := CH2.toFinsupp
  map_add' x y := by
    ext i
    simpa [CH2.coeff_def] using CH2.coeff_add x y i
  map_smul' c x := by
    ext i
    simpa [CH2.coeff_def] using CH2.coeff_smul c x i

private noncomputable def sectionCH2 : CH2 →ₗ[ℤ] TildeCH2 :=
  (liftIntFinsupp fun k : ℕ ↦ tildeH (k : ℤ)).comp ch2ToLinear

private lemma sectionCH2_h (k : ℕ) : sectionCH2 (CH2.h k) = tildeH (k : ℤ) := by
  simp [sectionCH2, ch2ToLinear, CH2.h_def]

/-- An element of $\tilde{\mathrm{CH}}_2$ belongs to the explicit span `kerLSubmodule` if and only
if it lies in the kernel of $L$. -/
theorem mem_kerLSubmodule_iff {x : TildeCH2} : x ∈ kerLSubmodule ↔ projL x = 0 := by
  constructor
  · intro hx; rw [kerLSubmodule_def] at hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      rcases hy with rfl | ⟨i, rfl⟩
      · simp
      · dsimp only; rw [show i - 2 = -(-i) - 2 by ring]; exact projL_tildeH_add_reflect (-i)
    | zero => simp
    | add y z _ _ ihy ihz => rw [map_add, ihy, ihz, add_zero]
    | smul c y _ ihy => rw [projL_smul, ihy, smul_zero]
  · intro hx
    have hmod : ∀ y : TildeCH2, y - sectionCH2 (projL y) ∈ kerLSubmodule := fun y ↦ by
      induction y using TildeCH2.induction_on with
      | h0 => simp
      | hadd i c y ih =>
        have hbase : tildeH i - sectionCH2 (projL (tildeH i)) ∈ kerLSubmodule := by
          rw [projL_tildeH, LinearMap.map_smul, sectionCH2_h]
          rcases lt_trichotomy i (-1) with hilt | rfl | higt
          · rw [Int.sign_eq_neg_one_of_neg (by omega), show ((tau i).toNat : ℤ) = -i - 2 by
                rw [tau_of_lt_neg_one hilt, Int.toNat_of_nonneg (by omega)],
              neg_one_smul, sub_neg_eq_add, kerLSubmodule_def]
            exact Submodule.subset_span (Or.inr ⟨-i, by simp⟩)
          · simp only [neg_add_cancel, Int.sign_zero, zero_smul, sub_zero, kerLSubmodule_def]
            exact Submodule.subset_span (Or.inl rfl)
          · rw [Int.sign_eq_one_of_pos (by omega), show ((tau i).toNat : ℤ) = i by
                rw [tau_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)],
              one_smul, sub_self]
            exact Submodule.zero_mem _
        have hlin : c • tildeH i + y - sectionCH2 (projL (c • tildeH i + y)) =
            c • (tildeH i - sectionCH2 (projL (tildeH i))) + (y - sectionCH2 (projL y)) := by
          rw [map_add, projL_smul, map_add, LinearMap.map_smul, smul_sub]; abel
        rw [hlin]; exact Submodule.add_mem _ (Submodule.smul_mem _ c hbase) ih
    have hmem := hmod x; rwa [hx, map_zero, sub_zero] at hmem

/-- Elements in the kernel of $L$ annihilate $\tilde{\mathrm{CH}}_2$ from the left:
if $L(g_1) = 0$, then $g_1 g_2 = 0$ for every $g_2 \in \tilde{\mathrm{CH}}_2$. -/
theorem mul_eq_zero_of_projL_eq_zero {g₁ : TildeCH2} (hg₁ : projL g₁ = 0) (g₂ : TildeCH2) :
    g₁ * g₂ = 0 := by
  have hmem : g₁ ∈ kerLSubmodule := mem_kerLSubmodule_iff.mpr hg₁
  clear hg₁; rw [kerLSubmodule_def] at hmem
  induction hmem using Submodule.span_induction with
  | mem y hy =>
    rcases hy with rfl | ⟨i, rfl⟩
    · simp
    · dsimp only; rw [add_mul]
      rcases lt_trichotomy i 1 with hilt | rfl | higt
      · have hi2 : i - 2 < -1 := by omega
        rw [tildeH_mul_of_lt_neg_one hi2,
          show tau (i - 2) = -i by rw [tau_of_lt_neg_one hi2]; ring, add_neg_cancel]
      · simp
      · have hni : -i < -1 := by omega
        rw [tildeH_mul_of_lt_neg_one hni,
          show tau (-i) = i - 2 by rw [tau_of_lt_neg_one hni]; ring, neg_add_cancel]
  | zero => exact zero_mul g₂
  | add x y _ _ ihx ihy => rw [add_mul, ihx, ihy, add_zero]
  | smul c x _ ihx => rw [smul_mul_assoc, ihx, smul_zero]

/-- Contiguous product difference identity:
$\tilde{h}_a \tilde{h}_b - \tilde{h}_{a - 1} \tilde{h}_{b - 1} = \tilde{h}_{a + b}$. -/
theorem tildeH_mul_sub_pred_mul_pred (a b : ℤ) :
    tildeH a * tildeH b - tildeH (a - 1) * tildeH (b - 1) = tildeH (a + b) := by
  rcases lt_trichotomy a (-1) with halt | rfl | hagt
  · rw [tildeH_mul_of_lt_neg_one halt, tildeH_mul_of_lt_neg_one (by omega : a - 1 < -1)]
    set d := (-a - 2).toNat
    have hd : (d : ℤ) = -a - 2 := Int.toNat_of_nonneg (by omega)
    rw [show tau a = (d : ℤ) by rw [tau_of_lt_neg_one halt, hd],
      show tau (a - 1) = (d : ℤ) + 1 by rw [tau_of_lt_neg_one (by omega), hd]; ring,
      tildeH_mul_of_nonneg (Nat.cast_nonneg d),
      tildeH_mul_of_nonneg (by omega : 0 ≤ (d : ℤ) + 1), sub_neg_eq_add,
      Int.toNat_natCast d, show ((d : ℤ) + 1).toNat = d + 1 by omega,
      Finset.sum_range_succ' (n := d + 1)]
    have hshift : ∑ k ∈ Finset.range (d + 1),
        tildeH (b - 1 - ((d : ℤ) + 1) + 2 * ((k + 1 : ℕ) : ℤ)) =
        ∑ k ∈ Finset.range (d + 1), tildeH (b - (d : ℤ) + 2 * (k : ℤ)) :=
      Finset.sum_congr rfl fun k _ ↦ by congr 1; push_cast; ring
    rw [hshift, show b - 1 - ((d : ℤ) + 1) + 2 * ((0 : ℕ) : ℤ) = a + b by omega]; abel
  · rw [tildeH_neg_one_mul, zero_sub, show (-1 : ℤ) - 1 = -2 by norm_num,
      tildeH_mul_of_lt_neg_one (by omega : (-2 : ℤ) < -1),
      show tau (-2) = 0 by rw [tau_def]; norm_num, tildeH_zero_mul, neg_neg]
    congr 1; ring
  · rcases eq_or_lt_of_le (by omega : 0 ≤ a) with rfl | hapos
    · simp
    · set d := (a - 1).toNat
      have hd : (d : ℤ) = a - 1 := Int.toNat_of_nonneg (by omega)
      rw [tildeH_mul_of_nonneg (by omega : 0 ≤ a), tildeH_mul_of_nonneg (by omega : 0 ≤ a - 1),
        show a.toNat = d + 1 by omega, show (a - 1).toNat = d from rfl,
        Finset.sum_range_succ (n := d + 1)]
      have hsame : ∑ k ∈ Finset.range (d + 1), tildeH (b - a + 2 * (k : ℤ)) =
          ∑ k ∈ Finset.range (d + 1), tildeH (b - 1 - (a - 1) + 2 * (k : ℤ)) :=
        Finset.sum_congr rfl fun k _ ↦ by congr 1; ring
      rw [hsame, show b - a + 2 * ((d + 1 : ℕ) : ℤ) = a + b by push_cast; omega]; abel

/-- Two-step product difference identity:
$\tilde{h}_a \tilde{h}_b - \tilde{h}_{a - 2} \tilde{h}_b =
\tilde{h}_{b + a} + \tilde{h}_{b - a}$. -/
theorem tildeH_mul_sub_sub_two_mul (a b : ℤ) :
    tildeH a * tildeH b - tildeH (a - 2) * tildeH b = tildeH (b + a) + tildeH (b - a) := by
  have h1 := tildeH_mul_sub_pred_mul_pred a b; have h2 := tildeH_mul_sub_pred_mul_pred (-a) b
  have hk1 : tildeH (-a) * tildeH b + tildeH (a - 2) * tildeH b = 0 := by
    rw [← add_mul]; exact mul_eq_zero_of_projL_eq_zero
      (by rw [show a - 2 = -(-a) - 2 by ring]; exact projL_tildeH_add_reflect (-a)) _
  have hk2 : tildeH (a - 1) * tildeH (b - 1) + tildeH (-a - 1) * tildeH (b - 1) = 0 := by
    rw [← add_mul]; exact mul_eq_zero_of_projL_eq_zero
      (by rw [show -a - 1 = -(a - 1) - 2 by ring]; exact projL_tildeH_add_reflect (a - 1)) _
  rw [show a + b = b + a by ring] at h1; rw [show -a + b = b - a by ring] at h2
  have hcomb : (tildeH a * tildeH b - tildeH (a - 1) * tildeH (b - 1)) +
      (tildeH (-a) * tildeH b - tildeH (-a - 1) * tildeH (b - 1)) -
      (tildeH (-a) * tildeH b + tildeH (a - 2) * tildeH b) +
      (tildeH (a - 1) * tildeH (b - 1) + tildeH (-a - 1) * tildeH (b - 1)) =
      tildeH a * tildeH b - tildeH (a - 2) * tildeH b := by abel
  rw [← hcomb, h1, h2, hk1, hk2]; abel

/-- The signed finite sum $U(a, b, c) = \mathrm{sgn}(a) \sum_{j = 0}^{|a| - 1}
\tilde{h}_{c - b - |a| + 2j}$ in $\tilde{\mathrm{CH}}_2$. -/
noncomputable def tildeU (a b c : ℤ) : TildeCH2 :=
  Int.sign a • ∑ j ∈ Finset.range a.natAbs, tildeH (c - b - (a.natAbs : ℤ) + 2 * (j : ℤ))

/-- Definitional expansion of `TildeCH2.tildeU`. -/
theorem tildeU_def (a b c : ℤ) :
    tildeU a b c = Int.sign a •
      ∑ j ∈ Finset.range a.natAbs, tildeH (c - b - (a.natAbs : ℤ) + 2 * (j : ℤ)) := by rfl

@[simp, grind =]
theorem tildeU_zero_left (b c : ℤ) : tildeU 0 b c = 0 := by simp [tildeU_def]

private lemma tildeU_shift (a b c k : ℤ) : tildeU a (b + k) (c + k) = tildeU a b c := by
  simp only [tildeU_def, show c + k - (b + k) = c - b by ring]

/-- First commutator-like identity for `TildeCH2.tildeU`:
$\tilde{h}_{a + b} \tilde{h}_c - \tilde{h}_b \tilde{h}_{a + c} = U(a, b, c)$. -/
theorem tildeH_add_mul_sub_mul_add (a b c : ℤ) :
    tildeH (a + b) * tildeH c - tildeH b * tildeH (a + c) = tildeU a b c := by
  let f : ℤ → ℤ → TildeCH2 := fun x y ↦ tildeH (a + x) * tildeH y - tildeH x * tildeH (a + y)
  have hstep : ∀ x y : ℤ, f x y = f (x - 1) (y - 1) := fun x y ↦ by
    have h1 := tildeH_mul_sub_pred_mul_pred (a + x) y
    have h2 := tildeH_mul_sub_pred_mul_pred x (a + y)
    dsimp only [f]; rw [show a + (x - 1) = a + x - 1 by ring, show a + (y - 1) = a + y - 1 by ring]
    have hdiff : (tildeH (a + x) * tildeH y - tildeH x * tildeH (a + y)) -
        (tildeH (a + x - 1) * tildeH (y - 1) - tildeH (x - 1) * tildeH (a + y - 1)) =
        (tildeH (a + x) * tildeH y - tildeH (a + x - 1) * tildeH (y - 1)) -
          (tildeH x * tildeH (a + y) - tildeH (x - 1) * tildeH (a + y - 1)) := by abel
    exact sub_eq_zero.mp (by rw [hdiff, h1, h2, show a + x + y = x + (a + y) by ring, sub_self])
  change f b c = tildeU a b c
  rw [show b = -1 + (b + 1) by ring, show c = (c - b - 1) + (b + 1) by ring,
    diag_shift_eq f hstep (b + 1) (-1) (c - b - 1), tildeU_shift a (-1) (c - b - 1) (b + 1)]
  dsimp only [f]; rw [show a + (-1 : ℤ) = a - 1 by ring, tildeH_neg_one_mul, sub_zero]
  by_cases ha0 : a = 0
  · subst ha0; simp
  · rw [tildeH_mul_unified, tildeU_def]
    have hsgn : a - 1 + 1 = a := by ring
    have htau : tau (a - 1) = (a.natAbs : ℤ) - 1 := by rw [tau_def, hsgn, Int.abs_eq_natAbs]
    have hpos : 1 ≤ a.natAbs := Int.natAbs_pos.mpr ha0
    rw [hsgn, show (tau (a - 1)).toNat + 1 = a.natAbs by omega]; congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by congr 1; rw [htau]; ring

/-- Second commutator-like identity for `TildeCH2.tildeU`:
$(\tilde{h}_{b + a} + \tilde{h}_{b - a}) \tilde{h}_{c - 1} - \tilde{h}_b \tilde{h}_{a + c - 1}
= U(b + 1, a, c)$. -/
theorem tildeH_add_add_sub_mul_sub_mul (a b c : ℤ) :
    (tildeH (b + a) + tildeH (b - a)) * tildeH (c - 1) - tildeH b * tildeH (a + c - 1) =
      tildeU (b + 1) a c := by
  have hu := tildeH_add_mul_sub_mul_add (b + 1) (a - 1) (c - 1)
  rw [show b + 1 + (a - 1) = b + a by ring, show b + 1 + (c - 1) = b + c by ring,
    show tildeU (b + 1) (a - 1) (c - 1) = tildeU (b + 1) a c by
      simpa using (tildeU_shift (b + 1) (a - 1) (c - 1) 1).symm] at hu
  let g : ℤ → ℤ → TildeCH2 := fun x y ↦
    tildeH (x - 1) * tildeH (y + c) + tildeH (y - x) * tildeH (c - 1) -
      tildeH y * tildeH (x + c - 1)
  have hg_step : ∀ x y : ℤ, g x y = g (x - 1) (y - 1) := fun x y ↦ by
    have h1 := tildeH_mul_sub_pred_mul_pred (x - 1) (y + c)
    have h2 := tildeH_mul_sub_pred_mul_pred y (x + c - 1)
    dsimp only [g]
    rw [show x - 1 - 1 = x - 2 by ring, show y - 1 + c = y + c - 1 by ring,
      show y - 1 - (x - 1) = y - x by ring, show x - 1 + c - 1 = x + c - 2 by ring]
    rw [show x - 1 - 1 = x - 2 by ring] at h1; rw [show x + c - 1 - 1 = x + c - 2 by ring] at h2
    have hdiff : (tildeH (x - 1) * tildeH (y + c) + tildeH (y - x) * tildeH (c - 1) -
        tildeH y * tildeH (x + c - 1)) -
        (tildeH (x - 2) * tildeH (y + c - 1) + tildeH (y - x) * tildeH (c - 1) -
          tildeH (y - 1) * tildeH (x + c - 2)) =
        (tildeH (x - 1) * tildeH (y + c) - tildeH (x - 2) * tildeH (y + c - 1)) -
          (tildeH y * tildeH (x + c - 1) - tildeH (y - 1) * tildeH (x + c - 2)) := by abel
    exact sub_eq_zero.mp
      (by rw [hdiff, h1, h2, show x - 1 + (y + c) = y + (x + c - 1) by ring, sub_self])
  have hg_all : g a b = 0 := by
    have hs := diag_shift_eq g hg_step a 0 (b - a)
    rw [zero_add, sub_add_cancel] at hs; rw [hs]; dsimp only [g]; simp [zero_add]
  dsimp only [g] at hg_all; rw [add_mul, ← hu]
  have hlin : tildeH (b + a) * tildeH (c - 1) + tildeH (b - a) * tildeH (c - 1) -
      tildeH b * tildeH (a + c - 1) =
      (tildeH (b + a) * tildeH (c - 1) - tildeH (a - 1) * tildeH (b + c)) +
        (tildeH (a - 1) * tildeH (b + c) + tildeH (b - a) * tildeH (c - 1) -
          tildeH b * tildeH (a + c - 1)) := by abel
  rw [hlin, hg_all, add_zero]

/-- Paired $U$-elements lie in the kernel of $L$:
$L(U(a, b, c_1) + U(a, c_1 + c_2 - b, c_2)) = 0$. -/
theorem projL_tildeU_add_tildeU_eq_zero (a b c₁ c₂ : ℤ) :
    projL (tildeU a b c₁ + tildeU a (c₁ + c₂ - b) c₂) = 0 := by
  rw [tildeU_def, tildeU_def, ← smul_add, projL_smul, show c₂ - (c₁ + c₂ - b) = -(c₁ - b) by ring]
  set n := a.natAbs; set d := c₁ - b
  rw [← Finset.sum_range_reflect (fun j ↦ tildeH (-d - (n : ℤ) + 2 * (j : ℤ))) n,
    ← Finset.sum_add_distrib, projL_sum]
  have hzero : ∑ j ∈ Finset.range n,
      projL (tildeH (d - (n : ℤ) + 2 * (j : ℤ)) +
        tildeH (-d - (n : ℤ) + 2 * ((n - 1 - j : ℕ) : ℤ))) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      have hjlt : j < n := Finset.mem_range.mp hj
      rw [show -d - (n : ℤ) + 2 * ((n - 1 - j : ℕ) : ℤ) =
        -(d - (n : ℤ) + 2 * (j : ℤ)) - 2 by omega]; exact projL_tildeH_add_reflect _
  rw [hzero, smul_zero]

/-- Diagonal $U$-elements lie in the kernel of $L$: $L(U(a, b, b)) = 0$. -/
theorem projL_tildeU_self_eq_zero (a b : ℤ) : projL (tildeU a b b) = 0 := by
  have h2 := projL_tildeU_add_tildeU_eq_zero a b b b
  rw [show b + b - b = b by ring, map_add] at h2; ext i
  have hi : (projL (tildeU a b b) + projL (tildeU a b b)).coeff i = (0 : CH2).coeff i :=
    congrArg (fun z ↦ z.coeff i) h2
  rw [CH2.coeff_add, CH2.coeff_zero] at hi; rw [CH2.coeff_zero]; omega

end TildeCH2

end Papers.arxiv_2602_12494

end

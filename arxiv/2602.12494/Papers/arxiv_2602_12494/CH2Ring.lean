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
import Mathlib.Data.Finsupp.SMulWithZero
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Complete Homogeneous Polynomial Ring $\mathrm{CH}_2$

This module formalizes the reflected index map and the commutative ring $\mathrm{CH}_2$ from
Section 3 of Mario DeFranco, *"On recurrence relations arising from NRS(2) applied to a cubic
polynomial"* (`arXiv:2602.12494v1`): the reflected index map `Papers.arxiv_2602_12494.tau`
($\tau(i) = |i + 1| - 1$), the commutative ring `Papers.arxiv_2602_12494.CH2` ($\mathrm{CH}_2$) of
complete homogeneous polynomials modulo powers of $u_1 u_2$, its product formula, and its
specialization `Papers.arxiv_2602_12494.CH2.evalOnes` at $(1, 1)$.

## Main declarations

* `Papers.arxiv_2602_12494.tau`: the reflected index map $\tau(i) = |i + 1| - 1$.
* `Papers.arxiv_2602_12494.CH2`, `Papers.arxiv_2602_12494.CH2.h`,
  `Papers.arxiv_2602_12494.CH2.h_mul_h`, `Papers.arxiv_2602_12494.CH2.evalOnes`: the
  commutative ring $\mathrm{CH}_2$, its basis elements $h_i$, product formula, and specialization
  at $(1, 1)$.

## Source correspondence

* Section 3 ($\tau$, lines 334–338): `Papers.arxiv_2602_12494.tau`.
* Section 3 (Definition 2, lines 324–330, 352–354): `Papers.arxiv_2602_12494.CH2`,
  `Papers.arxiv_2602_12494.CH2.instCommRing`, `Papers.arxiv_2602_12494.CH2.h_mul_h`.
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

/-- The reflected index map $\tau(i) = |i + 1| - 1$, symmetric around $i = -1$. -/
def tau (i : ℤ) : ℤ := |i + 1| - 1

/-- Definitional expansion of `Papers.arxiv_2602_12494.tau`. -/
theorem tau_def (i : ℤ) : tau i = |i + 1| - 1 := by rfl

@[simp, grind =]
theorem tau_neg_one : tau (-1) = -1 := by simp [tau_def]

/-- For $i \ge 0$, $\tau(i) = i$. -/
theorem tau_of_nonneg {i : ℤ} (hi : 0 ≤ i) : tau i = i := by
  rw [tau_def, abs_of_nonneg (by linarith)]; ring

@[simp, grind =]
theorem tau_natCast (n : ℕ) : tau (n : ℤ) = n :=
  tau_of_nonneg (Nat.cast_nonneg n)

/-- For $i < -1$, $\tau(i) = -i - 2$. -/
theorem tau_of_lt_neg_one {i : ℤ} (hi : i < -1) : tau i = -i - 2 := by
  rw [tau_def, abs_of_neg (by linarith)]; ring

/-- For $i \ne -1$, $\tau(i) \ge 0$. -/
theorem tau_nonneg_of_ne_neg_one {i : ℤ} (hi : i ≠ -1) : 0 ≤ tau i := by
  rcases lt_trichotomy i (-1) with hlt | rfl | hgt
  · rw [tau_of_lt_neg_one hlt]; omega
  · exact absurd rfl hi
  · rw [tau_of_nonneg (by omega)]; omega

/-- Reflection symmetry $\tau(-i - 2) = \tau(i)$ across $-1$. -/
@[simp, grind =]
theorem tau_neg_sub_two (i : ℤ) : tau (-i - 2) = tau i := by
  rw [tau_def, tau_def, show -i - 2 + 1 = -(i + 1) by ring, abs_neg]

/-- Parity preservation: $\tau(i)$ is even if and only if $i$ is even. -/
@[simp, grind =]
theorem even_tau_iff {i : ℤ} : Even (tau i) ↔ Even i := by
  rcases le_or_gt (-1) i with hge | hlt
  · rcases eq_or_lt_of_le hge with rfl | hgt
    · simp
    · rw [tau_of_nonneg (by omega)]
  · rw [tau_of_lt_neg_one hlt]
    constructor <;> rintro ⟨k, hk⟩ <;> exact ⟨-k - 1, by omega⟩

/-- The commutative ring $\mathrm{CH}_2$ freely spanned over $\mathbb{Z}$ by basis elements
$h_i$ ($i \in \mathbb{N}$) representing complete homogeneous symmetric polynomials in two
variables modulo powers of $u_1 u_2$. -/
@[ext]
structure CH2 where
  /-- Underlying finitely supported coefficient function $\mathbb{N} \to_0 \mathbb{Z}$. -/
  toFinsupp : ℕ →₀ ℤ

namespace CH2

/-- Coefficient of $h_i$ in an element of $\mathrm{CH}_2$. -/
def coeff (x : CH2) (i : ℕ) : ℤ := x.toFinsupp i

/-- Definitional expansion of `CH2.coeff`. -/
theorem coeff_def (x : CH2) (i : ℕ) : x.coeff i = x.toFinsupp i := by rfl

/-- Two elements of $\mathrm{CH}_2$ are equal if and only if all their $h_i$-coefficients agree. -/
@[ext]
theorem ext_coeff {x y : CH2} (h : ∀ i, x.coeff i = y.coeff i) : x = y := by
  ext i; exact h i

/-- Support of an element of $\mathrm{CH}_2$ as a finite set of indices $i \in \mathbb{N}$. -/
def support (x : CH2) : Finset ℕ := x.toFinsupp.support

/-- Definitional expansion of `CH2.support`. -/
theorem support_def (x : CH2) : x.support = x.toFinsupp.support := by rfl

@[simp, grind =]
theorem mem_support_iff {x : CH2} {i : ℕ} : i ∈ x.support ↔ x.coeff i ≠ 0 := by
  rw [support_def, coeff_def, Finsupp.mem_support_iff]

/-- The $i$-th complete homogeneous generator $h_i \in \mathrm{CH}_2$. -/
noncomputable def h (i : ℕ) : CH2 := ⟨Finsupp.single i 1⟩

/-- Definitional expansion of `CH2.h`. -/
theorem h_def (i : ℕ) : h i = ⟨Finsupp.single i 1⟩ := by rfl

section PrivateRingSetup

@[instance_reducible]
private noncomputable def addCommGroupAux : AddCommGroup CH2 where
  zero := ⟨0⟩; add x y := ⟨x.toFinsupp + y.toFinsupp⟩; neg x := ⟨-x.toFinsupp⟩
  sub x y := ⟨x.toFinsupp - y.toFinsupp⟩; nsmul n x := ⟨n • x.toFinsupp⟩
  zsmul n x := ⟨n • x.toFinsupp⟩; add_assoc _ _ _ := CH2.ext (add_assoc _ _ _)
  zero_add _ := CH2.ext (zero_add _); add_zero _ := CH2.ext (add_zero _)
  neg_add_cancel _ := CH2.ext (neg_add_cancel _); add_comm _ _ := CH2.ext (add_comm _ _)
  sub_eq_add_neg _ _ := CH2.ext (sub_eq_add_neg _ _); nsmul_zero _ := CH2.ext (zero_smul ℕ _)
  nsmul_succ n _ := CH2.ext (succ_nsmul _ n); zsmul_zero' _ := CH2.ext (zero_smul ℤ _)
  zsmul_succ' n _ := CH2.ext (SubNegMonoid.zsmul_succ' n _)
  zsmul_neg' n _ := CH2.ext (SubNegMonoid.zsmul_neg' n _)

attribute [local instance] addCommGroupAux

private noncomputable def ofLinearAux : (ℕ →₀ ℤ) →ₗ[ℤ] CH2 where
  toFun := CH2.mk; map_add' _ _ := rfl; map_smul' _ _ := rfl

@[simp]
private lemma ofLinearAux_apply (u : ℕ →₀ ℤ) : ofLinearAux u = ⟨u⟩ := by simp [ofLinearAux]

private noncomputable def toLinearAux : CH2 →ₗ[ℤ] ℕ →₀ ℤ where
  toFun := toFinsupp; map_add' _ _ := rfl; map_smul' _ _ := rfl

@[simp]
private lemma toLinearAux_apply (x : CH2) : toLinearAux x = x.toFinsupp := by simp [toLinearAux]

private noncomputable def mulBasisAux (i j : ℕ) : CH2 :=
  ∑ k ∈ Finset.range (min i j + 1), h (Int.natAbs ((j : ℤ) - (i : ℤ)) + 2 * k)

private lemma mulBasisAux_comm (i j : ℕ) : mulBasisAux i j = mulBasisAux j i := by
  simp only [mulBasisAux, min_comm i j]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [show Int.natAbs ((j : ℤ) - (i : ℤ)) = Int.natAbs ((i : ℤ) - (j : ℤ)) by omega]

private noncomputable def mulFinsuppAux : (ℕ →₀ ℤ) →ₗ[ℤ] (ℕ →₀ ℤ) →ₗ[ℤ] CH2 :=
  liftIntFinsupp₂ mulBasisAux

private lemma mulFinsuppAux_single (i j : ℕ) :
    mulFinsuppAux (Finsupp.single i 1) (Finsupp.single j 1) = mulBasisAux i j := by
  simp [mulFinsuppAux]

private lemma mulFinsuppAux_comm (u v : ℕ →₀ ℤ) : mulFinsuppAux u v = mulFinsuppAux v u := by
  have h := linearMap_ext_finsupp (f := mulFinsuppAux.flip v) (g := mulFinsuppAux v) (fun i ↦ by
    simpa only [LinearMap.flip_apply] using linearMap_ext_finsupp
      (f := mulFinsuppAux (Finsupp.single i 1)) (g := mulFinsuppAux.flip (Finsupp.single i 1))
      (fun j ↦ by simp [mulFinsuppAux_single, mulBasisAux_comm]) v) u
  simpa only [LinearMap.flip_apply] using h

private lemma zero_single_mulFinsuppAux (v : ℕ →₀ ℤ) :
    mulFinsuppAux (Finsupp.single 0 1) v = ⟨v⟩ := by
  simpa only [ofLinearAux_apply] using linearMap_ext_finsupp
    (f := mulFinsuppAux (Finsupp.single 0 1)) (g := ofLinearAux)
    (fun j ↦ by simp [mulFinsuppAux_single, mulBasisAux, h_def]) v

private lemma mulFinsuppAux_zero_single (u : ℕ →₀ ℤ) :
    mulFinsuppAux u (Finsupp.single 0 1) = ⟨u⟩ := by
  rw [mulFinsuppAux_comm, zero_single_mulFinsuppAux]

private lemma one_single_mulFinsuppAux_single (j : ℕ) :
    mulFinsuppAux (Finsupp.single 1 1) (Finsupp.single j 1) =
      if j = 0 then h 1 else h (j - 1) + h (j + 1) := by
  rw [mulFinsuppAux_single]; rcases j with _ | d
  · simp [mulBasisAux]
  · simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [mulBasisAux, show min 1 (d + 1) = 1 by omega,
      show Int.natAbs (((d + 1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) = d by omega,
      Finset.sum_range_succ, Finset.sum_range_one]; simp

private lemma one_single_mulFinsuppAux_sum_pos (d m : ℕ) :
    mulFinsuppAux (Finsupp.single 1 1) (∑ k ∈ Finset.range m, (h (d + 1 + 2 * k)).toFinsupp) =
      ∑ k ∈ Finset.range m, (h (d + 2 * k) + h (d + 2 + 2 * k)) := by
  rw [map_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [h_def, one_single_mulFinsuppAux_single]
  simp [show d + 1 + 2 * k - 1 = d + 2 * k by omega,
    show d + 1 + 2 * k + 1 = d + 2 + 2 * k by omega]

private lemma h_one_assoc_basis (j m : ℕ) :
    mulFinsuppAux (mulFinsuppAux (Finsupp.single 1 1) (Finsupp.single j 1)).toFinsupp
        (Finsupp.single m 1) =
      mulFinsuppAux (Finsupp.single 1 1)
        (mulFinsuppAux (Finsupp.single j 1) (Finsupp.single m 1)).toFinsupp := by
  rcases j with _ | a
  · rw [mulFinsuppAux_zero_single, zero_single_mulFinsuppAux]
  rcases m with _ | b
  · rw [mulFinsuppAux_zero_single, mulFinsuppAux_zero_single]
  rw [one_single_mulFinsuppAux_single (a + 1)]
  simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
  have htf_add : (h a + h (a + 2)).toFinsupp = (h a).toFinsupp + (h (a + 2)).toFinsupp := rfl
  rw [htf_add, map_add, LinearMap.add_apply, h_def a, h_def (a + 2), mulFinsuppAux_single,
    mulFinsuppAux_single, mulFinsuppAux_single]
  have hsum_tf : ∀ (s : Finset ℕ) (g : ℕ → CH2),
      (∑ k ∈ s, g k).toFinsupp = ∑ k ∈ s, (g k).toFinsupp := fun s g ↦ by
    simpa only [toLinearAux_apply] using map_sum toLinearAux g s
  rcases lt_trichotomy a b with hab | rfl | hba
  · obtain ⟨d, rfl⟩ : ∃ d, b = a + d + 1 := ⟨b - a - 1, by omega⟩
    simp only [mulBasisAux, show min a (a + d + 1 + 1) = a by omega,
      show Int.natAbs (((a + d + 1 + 1 : ℕ) : ℤ) - (a : ℤ)) = d + 2 by omega,
      show min (a + 2) (a + d + 1 + 1) = a + 2 by omega,
      show Int.natAbs (((a + d + 1 + 1 : ℕ) : ℤ) - ((a + 2 : ℕ) : ℤ)) = d by omega,
      show min (a + 1) (a + d + 1 + 1) = a + 1 by omega,
      show Int.natAbs (((a + d + 1 + 1 : ℕ) : ℤ) - ((a + 1 : ℕ) : ℤ)) = d + 1 by omega,
      hsum_tf]
    rw [one_single_mulFinsuppAux_sum_pos d (a + 2), Finset.sum_add_distrib,
      Finset.sum_range_succ (f := fun k ↦ h (d + 2 * k)) (n := a + 2),
      Finset.sum_range_succ (f := fun k ↦ h (d + 2 + 2 * k)) (n := a + 1),
      show d + 2 * (a + 2) = d + 2 + 2 * (a + 1) by omega]; abel
  · simp only [mulBasisAux, show min a (a + 1) = a by omega,
      show Int.natAbs (((a + 1 : ℕ) : ℤ) - (a : ℤ)) = 1 by omega,
      show min (a + 2) (a + 1) = a + 1 by omega,
      show Int.natAbs (((a + 1 : ℕ) : ℤ) - ((a + 2 : ℕ) : ℤ)) = 1 by omega,
      show min (a + 1) (a + 1) = a + 1 by omega,
      show Int.natAbs (((a + 1 : ℕ) : ℤ) - ((a + 1 : ℕ) : ℤ)) = 0 by omega, zero_add, hsum_tf]
    have hrhs : ∀ n : ℕ,
        mulFinsuppAux (Finsupp.single 1 1) (∑ k ∈ Finset.range (n + 1), (h (2 * k)).toFinsupp) =
          ∑ k ∈ Finset.range n, h (1 + 2 * k) + ∑ k ∈ Finset.range (n + 1), h (1 + 2 * k) := by
      intro n; induction n with
      | zero => simp [h_def, mulFinsuppAux_zero_single]
      | succ n ih =>
        rw [Finset.sum_range_succ (n := n + 1), map_add, ih, h_def (2 * (n + 1)),
          one_single_mulFinsuppAux_single]
        simp only [show 2 * (n + 1) ≠ 0 by omega, ↓reduceIte,
          show 2 * (n + 1) - 1 = 1 + 2 * n by omega,
          show 2 * (n + 1) + 1 = 1 + 2 * (n + 1) by omega]
        rw [Finset.sum_range_succ (fun k ↦ h (1 + 2 * k)) (n + 1),
          Finset.sum_range_succ (fun k ↦ h (1 + 2 * k)) n]; abel
    rw [hrhs (a + 1)]
  · obtain ⟨d, rfl⟩ : ∃ d, a = b + d + 1 := ⟨a - b - 1, by omega⟩
    simp only [mulBasisAux, show min (b + d + 1) (b + 1) = b + 1 by omega,
      show Int.natAbs (((b + 1 : ℕ) : ℤ) - ((b + d + 1 : ℕ) : ℤ)) = d by omega,
      show min (b + d + 1 + 2) (b + 1) = b + 1 by omega,
      show Int.natAbs (((b + 1 : ℕ) : ℤ) - ((b + d + 1 + 2 : ℕ) : ℤ)) = d + 2 by omega,
      show min (b + d + 1 + 1) (b + 1) = b + 1 by omega,
      show Int.natAbs (((b + 1 : ℕ) : ℤ) - ((b + d + 1 + 1 : ℕ) : ℤ)) = d + 1 by omega,
      hsum_tf]
    rw [one_single_mulFinsuppAux_sum_pos d (b + 2), Finset.sum_add_distrib]

private lemma one_single_mulFinsuppAux_assoc (v w : ℕ →₀ ℤ) :
    mulFinsuppAux (mulFinsuppAux (Finsupp.single 1 1) v).toFinsupp w =
      mulFinsuppAux (Finsupp.single 1 1) (mulFinsuppAux v w).toFinsupp := by
  have h1 := linearMap_ext_finsupp
    (f := mulFinsuppAux.flip w ∘ₗ toLinearAux ∘ₗ mulFinsuppAux (Finsupp.single 1 1))
    (g := mulFinsuppAux (Finsupp.single 1 1) ∘ₗ toLinearAux ∘ₗ mulFinsuppAux.flip w) (fun j ↦ by
      simpa only [LinearMap.comp_apply, LinearMap.flip_apply, toLinearAux_apply] using
        linearMap_ext_finsupp
          (f := mulFinsuppAux (mulFinsuppAux (Finsupp.single 1 1) (Finsupp.single j 1)).toFinsupp)
          (g := mulFinsuppAux (Finsupp.single 1 1) ∘ₗ toLinearAux ∘ₗ
            mulFinsuppAux (Finsupp.single j 1))
          (fun m ↦ by simpa only [LinearMap.comp_apply, toLinearAux_apply] using
            h_one_assoc_basis j m) w) v
  simpa only [LinearMap.comp_apply, LinearMap.flip_apply, toLinearAux_apply] using h1

private lemma single_mulFinsuppAux_assoc :
    ∀ (i : ℕ) (v w : ℕ →₀ ℤ),
      mulFinsuppAux (mulFinsuppAux (Finsupp.single i 1) v).toFinsupp w =
        mulFinsuppAux (Finsupp.single i 1) (mulFinsuppAux v w).toFinsupp
  | 0, v, w => by rw [zero_single_mulFinsuppAux, zero_single_mulFinsuppAux]
  | 1, v, w => one_single_mulFinsuppAux_assoc v w
  | n + 2, v, w => by
    have hrec : Finsupp.single (n + 2) (1 : ℤ) =
        (mulFinsuppAux (Finsupp.single 1 1) (Finsupp.single (n + 1) 1)).toFinsupp -
          Finsupp.single n 1 := by
      have h1 := congrArg CH2.toFinsupp (one_single_mulFinsuppAux_single (n + 1))
      simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at h1
      have htf : (h n + h (n + 2)).toFinsupp = (h n).toFinsupp + (h (n + 2)).toFinsupp := rfl
      rw [h1, htf, h_def, h_def]; abel
    have hsub : ∀ p q : CH2, (p - q).toFinsupp = p.toFinsupp - q.toFinsupp := fun _ _ ↦ rfl
    rw [hrec, map_sub, LinearMap.sub_apply, hsub, map_sub, LinearMap.sub_apply,
      one_single_mulFinsuppAux_assoc (Finsupp.single (n + 1) 1) v,
      one_single_mulFinsuppAux_assoc (mulFinsuppAux (Finsupp.single (n + 1) 1) v).toFinsupp w,
      single_mulFinsuppAux_assoc (n + 1) v w, single_mulFinsuppAux_assoc n v w,
      ← one_single_mulFinsuppAux_assoc (Finsupp.single (n + 1) 1) (mulFinsuppAux v w).toFinsupp,
      ← LinearMap.sub_apply, ← map_sub]

private lemma mulFinsuppAux_assoc (u v w : ℕ →₀ ℤ) :
    mulFinsuppAux (mulFinsuppAux u v).toFinsupp w =
      mulFinsuppAux u (mulFinsuppAux v w).toFinsupp := by
  simpa only [LinearMap.comp_apply, LinearMap.flip_apply, toLinearAux_apply] using
    linearMap_ext_finsupp
      (f := mulFinsuppAux.flip w ∘ₗ toLinearAux ∘ₗ mulFinsuppAux.flip v)
      (g := mulFinsuppAux.flip (mulFinsuppAux v w).toFinsupp)
      (fun i ↦ by simpa only [LinearMap.comp_apply, LinearMap.flip_apply, toLinearAux_apply] using
        single_mulFinsuppAux_assoc i v w) u

private lemma rawMul_eq_mulFinsuppAux (x y : CH2) :
    (⟨x.toFinsupp.sum fun i a ↦ a • y.toFinsupp.sum fun j b ↦
      b • ∑ k ∈ Finset.range (min i j + 1),
        Finsupp.single (Int.natAbs ((j : ℤ) - (i : ℤ)) + 2 * k) 1⟩ : CH2) =
      mulFinsuppAux x.toFinsupp y.toFinsupp := CH2.ext <| by
  have htf : ∀ i j : ℕ, (mulBasisAux i j).toFinsupp =
      ∑ k ∈ Finset.range (min i j + 1),
        Finsupp.single (Int.natAbs ((j : ℤ) - (i : ℤ)) + 2 * k) 1 := fun i j ↦ by
    rw [mulBasisAux]; simpa only [toLinearAux_apply, h_def] using
      map_sum toLinearAux (fun k ↦ h (Int.natAbs ((j : ℤ) - (i : ℤ)) + 2 * k))
        (Finset.range (min i j + 1))
  rw [← toLinearAux_apply (mulFinsuppAux x.toFinsupp y.toFinsupp)]
  simp only [mulFinsuppAux, liftIntFinsupp₂, liftIntFinsupp_apply, Finsupp.sum,
    LinearMap.sum_apply, LinearMap.smul_apply, map_sum, LinearMap.map_smul]
  simp only [toLinearAux_apply]
  exact Finset.sum_congr rfl fun i _ ↦
    congrArg _ (Finset.sum_congr rfl fun j _ ↦ congrArg _ (htf i j).symm)

private lemma rawMul_zero_left (v : ℕ →₀ ℤ) : mulFinsuppAux 0 v = ⟨0⟩ :=
  LinearMap.map_zero₂ mulFinsuppAux v
private lemma rawMul_zero_right (u : ℕ →₀ ℤ) : mulFinsuppAux u 0 = ⟨0⟩ := map_zero (mulFinsuppAux u)
private lemma rawMul_add_left (u v₁ v₂ : ℕ →₀ ℤ) : mulFinsuppAux u (v₁ + v₂) =
    ⟨(mulFinsuppAux u v₁).toFinsupp + (mulFinsuppAux u v₂).toFinsupp⟩ :=
  map_add (mulFinsuppAux u) v₁ v₂
private lemma rawMul_add_right (u₁ u₂ v : ℕ →₀ ℤ) : mulFinsuppAux (u₁ + u₂) v =
    ⟨(mulFinsuppAux u₁ v).toFinsupp + (mulFinsuppAux u₂ v).toFinsupp⟩ :=
  LinearMap.map_add₂ mulFinsuppAux u₁ u₂ v
private lemma rawMul_single_single (i j : ℕ) :
    (mulFinsuppAux (Finsupp.single i 1) (Finsupp.single j 1)).toFinsupp =
      ∑ k ∈ Finset.range (min i j + 1),
        Finsupp.single (Int.natAbs ((j : ℤ) - (i : ℤ)) + 2 * k) 1 := by
  rw [mulFinsuppAux_single, mulBasisAux]; simpa only [toLinearAux_apply, h_def] using
    map_sum toLinearAux (fun k ↦ h (Int.natAbs ((j : ℤ) - (i : ℤ)) + 2 * k))
      (Finset.range (min i j + 1))

end PrivateRingSetup

/-- Commutative ring structure on $\mathrm{CH}_2$ with multiplicative identity $h_0$ and
basis multiplication given by the Clebsch–Gordan expansion for complete homogeneous polynomials
in two variables. -/
noncomputable instance instCommRing : CommRing CH2 where
  zero := ⟨0⟩; one := h 0; add x y := ⟨x.toFinsupp + y.toFinsupp⟩; neg x := ⟨-x.toFinsupp⟩
  sub x y := ⟨x.toFinsupp - y.toFinsupp⟩; nsmul n x := ⟨n • x.toFinsupp⟩
  zsmul n x := ⟨n • x.toFinsupp⟩
  mul x y := ⟨x.toFinsupp.sum fun i a ↦ a • y.toFinsupp.sum fun j b ↦
    b • ∑ k ∈ Finset.range (min i j + 1),
      Finsupp.single (Int.natAbs ((j : ℤ) - (i : ℤ)) + 2 * k) 1⟩
  add_assoc _ _ _ := by exact CH2.ext (add_assoc _ _ _)
  zero_add _ := by exact CH2.ext (zero_add _)
  add_zero _ := by exact CH2.ext (add_zero _)
  neg_add_cancel _ := by exact CH2.ext (neg_add_cancel _)
  add_comm _ _ := by exact CH2.ext (add_comm _ _)
  sub_eq_add_neg _ _ := by exact CH2.ext (sub_eq_add_neg _ _)
  nsmul_zero _ := by exact CH2.ext (zero_smul ℕ _)
  nsmul_succ n _ := by exact CH2.ext (succ_nsmul _ n)
  zsmul_zero' _ := by exact CH2.ext (zero_smul ℤ _)
  zsmul_succ' n _ := by exact CH2.ext (SubNegMonoid.zsmul_succ' n _)
  zsmul_neg' n _ := by exact CH2.ext (SubNegMonoid.zsmul_neg' n _)
  mul_assoc x y z := by
    exact (rawMul_eq_mulFinsuppAux _ z).trans ((congrArg (mulFinsuppAux · z.toFinsupp)
      (congrArg CH2.toFinsupp (rawMul_eq_mulFinsuppAux x y))).trans
      ((mulFinsuppAux_assoc x.toFinsupp y.toFinsupp z.toFinsupp).trans
      ((congrArg (mulFinsuppAux x.toFinsupp)
        (congrArg CH2.toFinsupp (rawMul_eq_mulFinsuppAux y z)).symm).trans
      (rawMul_eq_mulFinsuppAux x _).symm)))
  one_mul x := by
    exact (rawMul_eq_mulFinsuppAux (h 0) x).trans
      (by rw [h_def]; exact zero_single_mulFinsuppAux x.toFinsupp)
  mul_one x := by
    exact (rawMul_eq_mulFinsuppAux x (h 0)).trans
      (by rw [h_def]; exact mulFinsuppAux_zero_single x.toFinsupp)
  zero_mul y := by exact (rawMul_eq_mulFinsuppAux ⟨0⟩ y).trans (rawMul_zero_left y.toFinsupp)
  mul_zero x := by exact (rawMul_eq_mulFinsuppAux x ⟨0⟩).trans (rawMul_zero_right x.toFinsupp)
  left_distrib x y z := by
    exact (rawMul_eq_mulFinsuppAux x ⟨y.toFinsupp + z.toFinsupp⟩).trans
      ((rawMul_add_left x.toFinsupp y.toFinsupp z.toFinsupp).trans
      (CH2.ext (congrArg₂ (· + ·) (congrArg CH2.toFinsupp (rawMul_eq_mulFinsuppAux x y)).symm
        (congrArg CH2.toFinsupp (rawMul_eq_mulFinsuppAux x z)).symm)))
  right_distrib x y z := by
    exact (rawMul_eq_mulFinsuppAux ⟨x.toFinsupp + y.toFinsupp⟩ z).trans
      ((rawMul_add_right x.toFinsupp y.toFinsupp z.toFinsupp).trans
      (CH2.ext (congrArg₂ (· + ·) (congrArg CH2.toFinsupp (rawMul_eq_mulFinsuppAux x z)).symm
        (congrArg CH2.toFinsupp (rawMul_eq_mulFinsuppAux y z)).symm)))
  mul_comm x y := by
    exact (rawMul_eq_mulFinsuppAux x y).trans
      ((mulFinsuppAux_comm x.toFinsupp y.toFinsupp).trans (rawMul_eq_mulFinsuppAux y x).symm)

@[simp] private theorem toFinsupp_zero : (0 : CH2).toFinsupp = 0 := rfl
@[simp] private theorem toFinsupp_add (x y : CH2) :
    (x + y).toFinsupp = x.toFinsupp + y.toFinsupp := rfl
@[simp] private theorem toFinsupp_zsmul (c : ℤ) (x : CH2) :
    (c • x).toFinsupp = c • x.toFinsupp := rfl
@[simp] private theorem toFinsupp_nsmul (n : ℕ) (x : CH2) :
    (n • x).toFinsupp = n • x.toFinsupp := rfl
private theorem mul_eq_mulFinsuppAux (x y : CH2) :
    x * y = mulFinsuppAux x.toFinsupp y.toFinsupp := rawMul_eq_mulFinsuppAux x y

@[simp, grind =] theorem coeff_zero (i : ℕ) : (0 : CH2).coeff i = 0 := by rfl
@[simp, grind =] theorem coeff_add (x y : CH2) (i : ℕ) :
    (x + y).coeff i = x.coeff i + y.coeff i := by rfl
@[simp, grind =] theorem coeff_sub (x y : CH2) (i : ℕ) :
    (x - y).coeff i = x.coeff i - y.coeff i := by rfl
@[simp, grind =] theorem coeff_neg (x : CH2) (i : ℕ) : (-x).coeff i = -x.coeff i := by rfl
@[grind =] theorem coeff_smul (c : ℤ) (x : CH2) (i : ℕ) :
    (c • x).coeff i = c * x.coeff i := by rw [coeff_def, toFinsupp_zsmul, coeff_def]; simp
@[grind =] theorem coeff_nsmul (n : ℕ) (x : CH2) (i : ℕ) :
    (n • x).coeff i = n • x.coeff i := by rw [coeff_def, toFinsupp_nsmul, coeff_def]; rfl
@[simp, grind =] theorem coeff_intCast_mul (c : ℤ) (x : CH2) (i : ℕ) :
    ((c : CH2) * x).coeff i = c * x.coeff i := by rw [← zsmul_eq_mul, coeff_smul]
@[simp, grind =] theorem coeff_natCast_mul (n : ℕ) (x : CH2) (i : ℕ) :
    ((n : CH2) * x).coeff i = n • x.coeff i := by rw [← nsmul_eq_mul, coeff_nsmul]
@[simp, grind =] theorem coeff_sum {ι : Type*} (s : Finset ι) (f : ι → CH2) (i : ℕ) :
    (∑ a ∈ s, f a).coeff i = ∑ a ∈ s, (f a).coeff i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]
@[simp, grind =] theorem coeff_h (i j : ℕ) : (h i).coeff j = if i = j then 1 else 0 := by
  simp [coeff_def, h_def, Finsupp.single_apply]

/-- Every element of $\mathrm{CH}_2$ expands uniquely as a finite $\mathbb{Z}$-linear combination
of basis elements $h_i$. -/
theorem eq_sum_h (x : CH2) : x = ∑ i ∈ x.support, x.coeff i • h i := by
  ext j
  rw [coeff_sum]
  simp only [coeff_smul, coeff_h, mul_ite, mul_one, mul_zero]
  classical
  by_cases hj : j ∈ x.support
  · rw [Finset.sum_eq_single j (fun b _ hbj ↦ by simp [hbj]) (fun hnot ↦ absurd hj hnot)]; simp
  · rw [Finset.sum_eq_zero (fun b hb ↦ by simp [show b ≠ j from fun h ↦ hj (h ▸ hb)])]
    simpa [mem_support_iff] using hj

/-- Induction principle for $\mathrm{CH}_2$ along the $\mathbb{Z}$-basis
$\{h_i\}_{i \in \mathbb{N}}$. -/
theorem induction_on {P : CH2 → Prop} (x : CH2) (h0 : P 0)
    (hadd : ∀ i (c : ℤ) y, P y → P (c • h i + y)) : P x := by
  rw [eq_sum_h x]
  classical
  induction x.support using Finset.induction_on with
  | empty => simpa using h0
  | insert i s hi ih => rw [Finset.sum_insert hi]; exact hadd i (x.coeff i) _ ih

private noncomputable def toLinear : CH2 →ₗ[ℤ] ℕ →₀ ℤ where
  toFun := toFinsupp; map_add' _ _ := rfl; map_smul' _ _ := rfl

@[simp]
private lemma toLinear_apply (x : CH2) : toLinear x = x.toFinsupp := by simp [toLinear]

private lemma linearMap_ext_h {M : Type*} [AddCommGroup M] {f g : CH2 →ₗ[ℤ] M}
    (hfg : ∀ i, f (h i) = g (h i)) (x : CH2) : f x = g x := by
  induction x using CH2.induction_on with
  | h0 => simp
  | hadd i c y ih => rw [map_add, map_add, LinearMap.map_smul, LinearMap.map_smul, hfg i, ih]

/-- The multiplicative identity of $\mathrm{CH}_2$ is $h_0$. -/
theorem one_eq_h_zero : (1 : CH2) = h 0 := by rfl

@[simp, grind =]
theorem coeff_one (i : ℕ) : (1 : CH2).coeff i = if 0 = i then 1 else 0 := coeff_h 0 i

/-- Product of basis elements $h_i$ and $h_j$ in $\mathrm{CH}_2$ indexed up to $\min(i, j)$. -/
theorem h_mul_h_min (i j : ℕ) :
    h i * h j = ∑ k ∈ Finset.range (min i j + 1), h (Int.natAbs ((j : ℤ) - (i : ℤ)) + 2 * k) := by
  refine CH2.ext ?_; rw [mul_eq_mulFinsuppAux, h_def i, h_def j, rawMul_single_single]; symm
  simpa only [toLinear_apply, h_def] using
    map_sum toLinear (fun k ↦ h (Int.natAbs ((j : ℤ) - (i : ℤ)) + 2 * k))
      (Finset.range (min i j + 1))

/-- Product formula for basis elements $h_i$ and $h_j$ in $\mathrm{CH}_2$ matching the upper
summation limit $((j + i) - |j - i|) / 2$ of the source paper. -/
theorem h_mul_h (i j : ℕ) :
    h i * h j = ∑ k ∈ Finset.range (((j + i) - Int.natAbs ((j : ℤ) - (i : ℤ))) / 2 + 1),
      h (Int.natAbs ((j : ℤ) - (i : ℤ)) + 2 * k) := by
  rw [show ((j + i) - Int.natAbs ((j : ℤ) - (i : ℤ))) / 2 = min i j by omega, h_mul_h_min]

private noncomputable def evalOnesLinear : CH2 →ₗ[ℤ] ℤ :=
  (liftIntFinsupp fun k : ℕ ↦ ((k : ℤ) + 1)).comp toLinear

private lemma evalOnesLinear_h (k : ℕ) : evalOnesLinear (h k) = (k : ℤ) + 1 := by
  simp [evalOnesLinear, h_def]

private lemma sum_arith_prog (d : ℤ) (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), (d + 2 * (k : ℤ) + 1) = ((m : ℤ) + 1) * (d + (m : ℤ) + 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- The specialization ring homomorphism $\mathrm{CH}_2 \to \mathbb{Z}$ at $(u_1, u_2) = (1, 1)$,
sending $h_k \mapsto k + 1$. -/
noncomputable def evalOnes : CH2 →+* ℤ where
  toFun := evalOnesLinear
  map_one' := by rw [one_eq_h_zero, evalOnesLinear_h]; norm_num
  map_zero' := by exact map_zero evalOnesLinear
  map_add' x y := by exact map_add evalOnesLinear x y
  map_mul' x y := by
    have h1 := linearMap_ext_h (f := evalOnesLinear ∘ₗ LinearMap.mulRight ℤ y)
      (g := LinearMap.mulRight ℤ (evalOnesLinear y) ∘ₗ evalOnesLinear) (fun i ↦ by
        simpa only [LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply] using
          linearMap_ext_h (f := evalOnesLinear ∘ₗ LinearMap.mulLeft ℤ (h i))
            (g := LinearMap.mulLeft ℤ (evalOnesLinear (h i)) ∘ₗ evalOnesLinear) (fun j ↦ by
              simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, h_mul_h_min,
                map_sum, evalOnesLinear_h]
              simp_rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]; rw [sum_arith_prog]
              rcases le_total i j with hij | hji
              · rw [min_eq_left hij,
                  show (Int.natAbs ((j : ℤ) - (i : ℤ)) : ℤ) = j - i by omega]; ring
              · rw [min_eq_right hji,
                  show (Int.natAbs ((j : ℤ) - (i : ℤ)) : ℤ) = i - j by omega]; ring) y) x
    simpa only [LinearMap.comp_apply, LinearMap.mulRight_apply] using h1

/-- Evaluation formula for `CH2.evalOnes` as a finite sum over `CH2.support`. -/
theorem evalOnes_def (x : CH2) : evalOnes x = ∑ k ∈ x.support, x.coeff k * ((k : ℤ) + 1) := by
  rw [← RingHom.toFun_eq_coe, evalOnes]
  simp [evalOnesLinear, liftIntFinsupp_apply, Finsupp.sum, support_def, coeff_def]

@[simp, grind =]
theorem evalOnes_h (k : ℕ) : evalOnes (h k) = (k : ℤ) + 1 := by
  rw [← RingHom.toFun_eq_coe]; exact evalOnesLinear_h k

end CH2

end Papers.arxiv_2602_12494

end

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinyu Lin, Xiaodong Wang, "Reconstruction
   of Torsion-Free Abelian Groups from Rational Group Fields", arXiv:2608.10381v1,
   https://arxiv.org/abs/2608.10381v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.NumberTheory.Zsqrtd.Basic
public import Papers.arxiv_2608_10381.Defs

import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.NumberTheory.Real.Irrational

/-!
# Rickard's Bounded Sequence Group over `ℤ[√2]`

This module formalizes Rickard's torsion-free abelian group
`A = {(a_n)_{n ≥ 0} ∈ ℤ[√2]^ℕ : sup_n |a_n| < ∞}` from Section 6 of Jinyu Lin and Xiaodong Wang,
*Reconstruction of Torsion-Free Abelian Groups from Rational Group Fields* (`arXiv:2608.10381`,
lines 881–896), under standard Lean axioms:

* The standard real embedding `zsqrtdTwoToReal : Zsqrtd 2 →+* ℝ` sending `a + b √2 ↦ a + b √2`
  and its injectivity (`zsqrtdTwoToReal_injective`).
* The bounded sequence subgroup `rickardSubgroup : AddSubgroup (ℕ → Zsqrtd 2)` and carrier type
  `RickardGroup`, together with its torsion-freeness (`instIsAddTorsionFreeRickardGroup`) and
  coordinatewise `Zsqrtd 2`-module structure (`instModuleZsqrtdRickardGroup`).
* The shift isomorphism `A ≃+ A × ℤ²` (`rickardGroupEquivProdIntSq`) and
  `A ≃+ A × (Fin 2 →₀ ℤ)` (`rickardGroupEquivProdFinsuppFinTwo`).
* The non-isomorphism `A ≇ A × ℤ` (`isEmpty_rickardGroup_addEquiv_prod_int` and
  `not_nonempty_rickardGroup_addEquiv_prod_finsupp_fin_one`), proved via finite support of
  `Hom_ℤ(A, ℤ)`, eventual `ℤ[√2]`-linearity of `End_ℤ(A)`, and determinants mod `3` on
  finite-prefix quotients.
-/

public section

namespace Papers.arxiv_2608_10381

open Function

/-! ### Part 1: Real Embedding of `ℤ[√2]` and Rickard's Group `A` -/

/-- The canonical real embedding `ℤ[√2] →+* ℝ` sending `a + b √2` to `(a : ℝ) + (b : ℝ) * √2`. -/
noncomputable def zsqrtdTwoToReal : Zsqrtd 2 →+* ℝ :=
  Zsqrtd.lift ⟨Real.sqrt 2, by rw [← sq, Real.sq_sqrt (by norm_num)]; norm_num⟩

@[simp]
theorem zsqrtdTwoToReal_apply (z : Zsqrtd 2) :
    zsqrtdTwoToReal z = (z.re : ℝ) + (z.im : ℝ) * Real.sqrt 2 := by
  rfl

theorem zsqrtdTwoToReal_mk (a b : ℤ) :
    zsqrtdTwoToReal ⟨a, b⟩ = (a : ℝ) + (b : ℝ) * Real.sqrt 2 := by
  rfl

/-- The real embedding `zsqrtdTwoToReal : Zsqrtd 2 →+* ℝ` is injective. -/
theorem zsqrtdTwoToReal_injective : Injective zsqrtdTwoToReal := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  rw [zsqrtdTwoToReal_apply] at hz
  have him : z.im = 0 := by
    by_contra hne
    have hneR : (z.im : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hne
    have hsqrt : ((((-z.re : ℚ) / (z.im : ℚ) : ℚ) : ℝ)) = Real.sqrt 2 := by
      push_cast
      rw [div_eq_iff hneR]
      linarith
    exact irrational_sqrt_two ⟨(-z.re : ℚ) / (z.im : ℚ), hsqrt⟩
  have hre : z.re = 0 := by
    rw [him, Int.cast_zero, zero_mul, add_zero] at hz
    exact Int.cast_eq_zero.mp hz
  ext <;> assumption

theorem zsqrtdTwoToReal_eq_zero_iff {z : Zsqrtd 2} :
    zsqrtdTwoToReal z = 0 ↔ z = 0 :=
  ⟨fun h ↦ zsqrtdTwoToReal_injective (by simpa using h), fun h ↦ by simp [h]⟩

/-- Rickard's subgroup `A ≤ (ℕ → Zsqrtd 2)` of sequences bounded under the standard real
embedding of `ℤ[√2]`. -/
def rickardSubgroup : AddSubgroup (ℕ → Zsqrtd 2) where
  carrier := {a : ℕ → Zsqrtd 2 | ∃ C : ℝ, ∀ n : ℕ, |zsqrtdTwoToReal (a n)| ≤ C}
  zero_mem' := ⟨0, fun n ↦ by simp⟩
  add_mem' := by
    rintro a b ⟨Ca, ha⟩ ⟨Cb, hb⟩
    refine ⟨Ca + Cb, fun n ↦ ?_⟩
    rw [Pi.add_apply, map_add]
    exact (abs_add_le _ _).trans (add_le_add (ha n) (hb n))
  neg_mem' := by
    rintro a ⟨Ca, ha⟩
    refine ⟨Ca, fun n ↦ ?_⟩
    rw [Pi.neg_apply, map_neg, abs_neg]
    exact ha n

@[simp]
theorem mem_rickardSubgroup_iff {a : ℕ → Zsqrtd 2} :
    a ∈ rickardSubgroup ↔ ∃ C : ℝ, ∀ n : ℕ, |zsqrtdTwoToReal (a n)| ≤ C :=
  Iff.rfl

/-- Rickard's group `A = {(a_n)_{n ≥ 0} ∈ ℤ[√2]^ℕ : sup_n |a_n| < ∞}`. -/
abbrev RickardGroup : Type :=
  rickardSubgroup

/-- `RickardGroup` is a torsion-free abelian group. -/
scoped instance instIsAddTorsionFreeRickardGroup : IsAddTorsionFree RickardGroup := by
  constructor
  intro k hk a b _ hab
  apply Subtype.ext
  funext n
  have hval : (k • a).1 n = (k • b).1 n := congrFun (congrArg Subtype.val hab) n
  change k • a.1 n = k • b.1 n at hval
  apply zsqrtdTwoToReal_injective
  have hR := congrArg zsqrtdTwoToReal hval
  rw [map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul] at hR
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hk) hR

/-- Coordinatewise scalar multiplication of `Zsqrtd 2` on `RickardGroup`. -/
scoped instance instSMulZsqrtdRickardGroup : SMul (Zsqrtd 2) RickardGroup where
  smul r a :=
    ⟨fun n ↦ r * a.1 n, by
      rcases a.2 with ⟨C, hC⟩
      refine ⟨|zsqrtdTwoToReal r| * max C 0, fun n ↦ ?_⟩
      rw [map_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left ((hC n).trans (le_max_left C 0)) (abs_nonneg _)⟩

@[simp]
theorem smul_val_apply (r : Zsqrtd 2) (a : RickardGroup) (n : ℕ) :
    (r • a).1 n = r * a.1 n :=
  rfl

/-- Coordinatewise `Zsqrtd 2`-module structure on `RickardGroup`. -/
scoped instance instModuleZsqrtdRickardGroup : Module (Zsqrtd 2) RickardGroup where
  one_smul a := Subtype.ext (funext fun n ↦ one_mul (a.1 n))
  mul_smul r s a := Subtype.ext (funext fun n ↦ mul_assoc r s (a.1 n))
  smul_zero r := Subtype.ext (funext fun _ ↦ mul_zero r)
  smul_add r a b := Subtype.ext (funext fun n ↦ mul_add r (a.1 n) (b.1 n))
  add_smul r s a := Subtype.ext (funext fun n ↦ add_mul r s (a.1 n))
  zero_smul a := Subtype.ext (funext fun n ↦ zero_mul (a.1 n))

/-! ### Part 2: First Isomorphism `A ≃+ A × ℤ²` -/

/-- The shift isomorphism `A ≃+ A × ℤ[√2]` separating the `0`-th coordinate from the shifted tail
`n ↦ a_{n+1}`. -/
def rickardShiftEquiv : RickardGroup ≃+ RickardGroup × Zsqrtd 2 where
  toFun a :=
    (⟨fun n ↦ a.1 (n + 1), by
        rcases a.2 with ⟨C, hC⟩
        exact ⟨C, fun n ↦ hC (n + 1)⟩⟩,
      a.1 0)
  invFun p :=
    ⟨fun n ↦ Nat.casesOn n p.2 p.1.1, by
      rcases p.1.2 with ⟨C, hC⟩
      refine ⟨max |zsqrtdTwoToReal p.2| C, fun n ↦ ?_⟩
      cases n with
      | zero => exact le_max_left _ _
      | succ m => exact (hC m).trans (le_max_right _ _)⟩
  left_inv a := by
    apply Subtype.ext
    funext n
    cases n <;> rfl
  right_inv p := by
    rcases p with ⟨b, x⟩
    exact Prod.ext (Subtype.ext (funext fun _ ↦ rfl)) rfl
  map_add' _ _ := Prod.ext (Subtype.ext (funext fun _ ↦ rfl)) rfl

/-- The additive isomorphism `ℤ[√2] ≃+ ℤ × ℤ` sending `a + b √2` to `(a, b)`. -/
def zsqrtdTwoAddEquiv : Zsqrtd 2 ≃+ ℤ × ℤ where
  toFun z := (z.re, z.im)
  invFun p := ⟨p.1, p.2⟩
  left_inv z := by cases z; rfl
  right_inv p := by cases p; rfl
  map_add' _ _ := rfl

/-- Rickard's first isomorphism `A ≃+ A × (ℤ × ℤ)`. -/
def rickardGroupEquivProdIntSq : RickardGroup ≃+ RickardGroup × (ℤ × ℤ) :=
  rickardShiftEquiv.trans (AddEquiv.prodCongr (AddEquiv.refl RickardGroup) zsqrtdTwoAddEquiv)

/-- The canonical additive equivalence `ℤ × ℤ ≃+ (Fin 2 →₀ ℤ)`. -/
noncomputable def intSqAddEquivFinsuppFinTwo : (ℤ × ℤ) ≃+ (Fin 2 →₀ ℤ) where
  toFun p := Finsupp.single 0 p.1 + Finsupp.single 1 p.2
  invFun f := (f 0, f 1)
  left_inv p := by ext <;> simp
  right_inv f := by ext i; fin_cases i <;> simp
  map_add' p q := by ext i; fin_cases i <;> simp [add_assoc, add_left_comm, add_comm]

/-- Rickard's first isomorphism in `Finsupp` form: `A ≃+ A × (Fin 2 →₀ ℤ)`. -/
noncomputable def rickardGroupEquivProdFinsuppFinTwo :
    RickardGroup ≃+ RickardGroup × (Fin 2 →₀ ℤ) :=
  rickardGroupEquivProdIntSq.trans
    (AddEquiv.prodCongr (AddEquiv.refl RickardGroup) intSqAddEquivFinsuppFinTwo)

/-! ### Part 3: Non-Isomorphism `A ≇ A × ℤ` -/

/-- The single-coordinate embedding `ℤ[√2] →+ A` placing `z` at index `n` and `0` elsewhere. -/
def rickardSingle (n : ℕ) : Zsqrtd 2 →+ RickardGroup where
  toFun z :=
    ⟨fun i ↦ if i = n then z else 0,
      ⟨|zsqrtdTwoToReal z|, fun i ↦ by dsimp only; split_ifs <;> simp⟩⟩
  map_zero' := Subtype.ext (funext fun i ↦ by simp)
  map_add' z w := Subtype.ext (funext fun i ↦ by
    change (if i = n then z + w else 0) = (if i = n then z else 0) + (if i = n then w else 0)
    split_ifs <;> simp)

@[simp]
theorem rickardSingle_apply (n : ℕ) (z : Zsqrtd 2) (i : ℕ) :
    (rickardSingle n z).1 i = if i = n then z else 0 := by
  rfl

private def tailHom (m : ℕ) : RickardGroup →+ RickardGroup where
  toFun a :=
    ⟨fun i ↦ if m ≤ i then a.1 i else 0, by
      rcases a.2 with ⟨C, hC⟩
      refine ⟨max C 0, fun i ↦ ?_⟩
      dsimp only
      split_ifs
      · exact (hC i).trans (le_max_left C 0)
      · simp⟩
  map_zero' := Subtype.ext (funext fun i ↦ by simp)
  map_add' a b := Subtype.ext (funext fun i ↦ by
    change (if m ≤ i then a.1 i + b.1 i else 0) =
      (if m ≤ i then a.1 i else 0) + (if m ≤ i then b.1 i else 0)
    split_ifs <;> simp)

private theorem tailHom_apply (m : ℕ) (a : RickardGroup) (i : ℕ) :
    (tailHom m a).1 i = if m ≤ i then a.1 i else 0 := rfl

private theorem val_sum_apply {ι : Type*} (s : Finset ι) (f : ι → RickardGroup) (n : ℕ) :
    (∑ i ∈ s, f i).1 n = ∑ i ∈ s, (f i).1 n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact congrArg ((f a).1 n + ·) ih

private theorem natAbs_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∑ i ∈ s, f i).natAbs ≤ ∑ i ∈ s, (f i).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)

private theorem int_eq_zero_of_dvd_of_natAbs_lt {k : ℕ} {x : ℤ}
    (hdvd : (k : ℤ) ∣ x) (hlt : x.natAbs < k) : x = 0 := by
  rcases hdvd with ⟨q, hq⟩
  have hN : k ∣ x.natAbs := by
    refine ⟨q.natAbs, ?_⟩
    have h := congrArg Int.natAbs hq
    rwa [Int.natAbs_mul, Int.natAbs_natCast] at h
  exact Int.natAbs_eq_zero.mp (Nat.eq_zero_of_dvd_of_lt hN hlt)

private theorem sub_tailHom_eq_sum_single (m : ℕ) (a : RickardGroup) :
    a - tailHom m a = ∑ i ∈ Finset.range m, rickardSingle i (a.1 i) := by
  apply Subtype.ext
  funext n
  rw [val_sum_apply]
  change a.1 n - (if m ≤ n then a.1 n else 0) =
    ∑ i ∈ Finset.range m, (if n = i then a.1 i else 0)
  by_cases hn : n < m
  · rw [ite_eq_right_iff.mpr (by omega), sub_zero, Finset.sum_eq_single n]
    · simp
    · intro i _ hne; simp [Ne.symm hne]
    · intro hmem; exact absurd (Finset.mem_range.mpr hn) hmem
  · rw [ite_eq_left_iff.mpr (by omega), sub_self, eq_comm]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hlt := Finset.mem_range.mp hi
    simp [show n ≠ i by omega]

private def unitU : Zsqrtd 2 := ⟨-1, 1⟩

private theorem unitU_mul_inv : unitU * ⟨1, 1⟩ = 1 := by
  ext <;> norm_num [unitU]

private theorem zsqrtdTwoToReal_unitU_pos : 0 < zsqrtdTwoToReal unitU := by
  have h1 : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  simp only [unitU, zsqrtdTwoToReal_mk, Int.cast_neg, Int.cast_one, one_mul]; linarith

private theorem zsqrtdTwoToReal_unitU_lt_half : zsqrtdTwoToReal unitU < 1 / 2 := by
  have h2 : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  simp only [unitU, zsqrtdTwoToReal_mk, Int.cast_neg, Int.cast_one, one_mul]; linarith

private theorem zsqrtdTwoToReal_unitU_pow_pos (k : ℕ) : 0 < zsqrtdTwoToReal (unitU ^ k) := by
  rw [map_pow]; exact pow_pos zsqrtdTwoToReal_unitU_pos k

private theorem zsqrtdTwoToReal_unitU_pow_le_one (k : ℕ) :
    |zsqrtdTwoToReal (unitU ^ k)| ≤ 1 := by
  rw [abs_of_pos (zsqrtdTwoToReal_unitU_pow_pos k), map_pow]
  exact pow_le_one₀ zsqrtdTwoToReal_unitU_pos.le (by linarith [zsqrtdTwoToReal_unitU_lt_half])

private theorem exists_zsqrtd_mul_approx (r : ℝ) {m : ℕ} (hm : 0 < m) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : Zsqrtd 2, |r - (m : ℝ) * zsqrtdTwoToReal q| ≤ ε := by
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hu1 : zsqrtdTwoToReal unitU < 1 := by linarith [zsqrtdTwoToReal_unitU_lt_half]
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hε hmR) hu1
  let δ : ℝ := (m : ℝ) * zsqrtdTwoToReal (unitU ^ k)
  have hδpos : 0 < δ := mul_pos hmR (zsqrtdTwoToReal_unitU_pow_pos k)
  have hδlt : δ < ε := by
    dsimp [δ]; rw [map_pow]; exact (lt_div_iff₀' hmR).mp hk
  let t : ℤ := ⌊r / δ⌋
  refine ⟨t • unitU ^ k, ?_⟩
  have h1' : (t : ℝ) * δ ≤ r := (le_div_iff₀ hδpos).mp (Int.floor_le (r / δ))
  have h2' : r < ((t : ℝ) + 1) * δ := (div_lt_iff₀ hδpos).mp (Int.lt_floor_add_one (r / δ))
  have hval : (m : ℝ) * zsqrtdTwoToReal (t • unitU ^ k) = (t : ℝ) * δ := by
    rw [map_zsmul, zsmul_eq_mul]; dsimp [δ]; ring
  rw [hval, abs_of_nonneg (by linarith)]
  linarith

private theorem density_decomposition (a : RickardGroup) {ε : ℝ} (hε : 0 < ε) :
    ∃ b r : RickardGroup,
      a = b + r ∧
      (∀ n : ℕ, |zsqrtdTwoToReal (r.1 n)| ≤ ε) ∧
      (∀ m : ℕ, 0 < m → ∃ w : RickardGroup, tailHom m b = m.factorial • w) := by
  have hq : ∀ n : ℕ, ∃ q : Zsqrtd 2,
      |zsqrtdTwoToReal (a.1 n) - ((n + 1).factorial : ℝ) * zsqrtdTwoToReal q| ≤ ε :=
    fun n ↦ exists_zsqrtd_mul_approx (zsqrtdTwoToReal (a.1 n)) (Nat.factorial_pos (n + 1)) hε
  choose q hq using hq
  let r : RickardGroup :=
    ⟨fun n ↦ a.1 n - (n + 1).factorial • q n, ⟨ε, fun n ↦ by
      dsimp only; rw [map_sub, map_nsmul, nsmul_eq_mul]; exact hq n⟩⟩
  let b : RickardGroup := a - r
  have hb_val : ∀ n : ℕ, b.1 n = (n + 1).factorial • q n := fun n ↦ by
    change a.1 n - (a.1 n - (n + 1).factorial • q n) = _; abel
  refine ⟨b, r, (sub_add_cancel a r).symm, fun n ↦ ?_, fun m hm ↦ ?_⟩
  · change |zsqrtdTwoToReal (a.1 n - (n + 1).factorial • q n)| ≤ ε
    rw [map_sub, map_nsmul, nsmul_eq_mul]; exact hq n
  · rcases b.2 with ⟨Cb, hCb⟩
    let w : RickardGroup :=
      ⟨fun n ↦ if m ≤ n then ((n + 1).factorial / m.factorial) • q n else 0,
        ⟨max Cb 0, fun n ↦ by
          dsimp only
          split_ifs with hmn
          · have hmul : m.factorial • (((n + 1).factorial / m.factorial) • q n) = b.1 n := by
              rw [← mul_smul, Nat.mul_div_cancel' (Nat.factorial_dvd_factorial (by omega)), hb_val]
            have hR := congrArg (fun x ↦ |zsqrtdTwoToReal x|) hmul
            rw [map_nsmul, nsmul_eq_mul, abs_mul, Nat.abs_cast] at hR
            have hmf : (1 : ℝ) ≤ m.factorial := by exact_mod_cast Nat.factorial_pos m
            exact (le_mul_of_one_le_left (abs_nonneg _) hmf).trans
              (hR.le.trans ((hCb n).trans (le_max_left Cb 0)))
          · simp⟩⟩
    refine ⟨w, Subtype.ext (funext fun n ↦ ?_)⟩
    change (if m ≤ n then b.1 n else 0) =
      m.factorial • (if m ≤ n then ((n + 1).factorial / m.factorial) • q n else 0)
    split_ifs with hmn
    · rw [← mul_smul, Nat.mul_div_cancel' (Nat.factorial_dvd_factorial (by omega)), hb_val]
    · simp

private theorem sum_inv_two_pow_le (N : ℕ) :
    ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ k ≤ 2 := by
  have h : ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ k = 2 - 2 * (1 / 2 : ℝ) ^ N := by
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ N := by positivity
  linarith

private theorem map_tailHom_eq_of_single_zero {G : Type*} [AddCommGroup G]
    (φ : RickardGroup →+ G) (hsingle : ∀ n z, φ (rickardSingle n z) = 0)
    (m : ℕ) (a : RickardGroup) : φ (tailHom m a) = φ a := by
  have h := congrArg φ (sub_tailHom_eq_sum_single m a)
  rw [map_sub, map_sum, Finset.sum_eq_zero (fun i _ ↦ hsingle i (a.1 i))] at h
  exact (sub_eq_zero.mp h).symm

/-- If `φ : A →+ ℤ` vanishes on all single-coordinate elements, then `φ = 0`. -/
theorem hom_int_eq_zero_of_eq_zero_on_single (φ : RickardGroup →+ ℤ)
    (hsingle : ∀ n z, φ (rickardSingle n z) = 0) : φ = 0 := by
  ext a
  change φ a = 0
  by_contra hne
  set d : ℤ := φ a
  have hdec : ∀ k : ℕ, ∃ y : RickardGroup,
      φ y = d ∧ (∀ n < k, y.1 n = 0) ∧
      ∀ n : ℕ, |zsqrtdTwoToReal (y.1 n)| ≤ 1 / ((2 : ℝ) ^ k * (k.factorial : ℝ) ^ 2) := by
    intro k
    have hε : (0 : ℝ) < 1 / ((2 : ℝ) ^ k * (k.factorial : ℝ) ^ 2) := by positivity
    obtain ⟨b, r, habr, hr, hdiv⟩ := density_decomposition a hε
    have hφb : φ b = 0 := by
      let m := (φ b).natAbs + 1
      obtain ⟨w, hw⟩ := hdiv m (Nat.succ_pos _)
      have hdvd : (m.factorial : ℤ) ∣ φ b := ⟨φ w, by
        rw [← map_tailHom_eq_of_single_zero φ hsingle m b, hw, map_nsmul, nsmul_eq_mul]⟩
      have hself : m ≤ m.factorial := Nat.self_le_factorial m
      exact int_eq_zero_of_dvd_of_natAbs_lt hdvd (by omega)
    have hφr : φ r = d := by
      have h := congrArg φ habr; rw [map_add, hφb, zero_add] at h; exact h.symm
    refine ⟨tailHom k r, ?_, fun n hn ↦ ?_, fun n ↦ ?_⟩
    · rw [map_tailHom_eq_of_single_zero φ hsingle k r, hφr]
    · rw [tailHom_apply, ite_eq_right_iff.mpr (by omega)]
    · rw [tailHom_apply]; split_ifs
      · exact hr n
      · simp only [map_zero, abs_zero]; exact hε.le
  choose y hyφ hyzero hybd using hdec
  let s : RickardGroup :=
    ⟨fun n ↦ ∑ k ∈ Finset.range (n + 1), (k.factorial ^ 2) • (y k).1 n,
      ⟨2, fun n ↦ by
        dsimp only; rw [map_sum]
        refine (Finset.abs_sum_le_sum_abs _ _).trans
          ((Finset.sum_le_sum fun k _ ↦ ?_).trans (sum_inv_two_pow_le (n + 1)))
        rw [map_nsmul, nsmul_eq_mul, abs_mul, Nat.abs_cast, Nat.cast_pow]
        have hpos : (0 : ℝ) < (k.factorial : ℝ) ^ 2 := by positivity
        calc (k.factorial : ℝ) ^ 2 * |zsqrtdTwoToReal ((y k).1 n)|
            ≤ (k.factorial : ℝ) ^ 2 * (1 / ((2 : ℝ) ^ k * (k.factorial : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left (hybd k n) hpos.le
          _ = (1 / 2 : ℝ) ^ k := by rw [one_div_pow]; field_simp⟩⟩
  have hdiv_all : ∀ m : ℕ,
      ((m.factorial ^ 2 : ℕ) : ℤ) ∣
        (φ s - d * ∑ k ∈ Finset.range m, ((k.factorial ^ 2 : ℕ) : ℤ)) := by
    intro m
    let w : RickardGroup :=
      ⟨fun n ↦ ∑ k ∈ Finset.Icc m n, ((k.factorial / m.factorial) ^ 2) • (y k).1 n,
        ⟨2, fun n ↦ by
          dsimp only; rw [map_sum]
          calc |∑ k ∈ Finset.Icc m n,
                zsqrtdTwoToReal (((k.factorial / m.factorial) ^ 2) • (y k).1 n)|
              ≤ ∑ k ∈ Finset.Icc m n,
                  |zsqrtdTwoToReal (((k.factorial / m.factorial) ^ 2) • (y k).1 n)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ k ∈ Finset.Icc m n, (1 / 2 : ℝ) ^ k := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              rw [map_nsmul, nsmul_eq_mul, abs_mul, Nat.abs_cast, Nat.cast_pow]
              have hdivle : ((k.factorial / m.factorial : ℕ) : ℝ) ≤ (k.factorial : ℝ) := by
                exact_mod_cast Nat.div_le_self k.factorial m.factorial
              have hsqle : ((k.factorial / m.factorial : ℕ) : ℝ) ^ 2 ≤ (k.factorial : ℝ) ^ 2 :=
                pow_le_pow_left₀ (by positivity) hdivle 2
              have hpos : (0 : ℝ) < (k.factorial : ℝ) ^ 2 := by positivity
              calc ((k.factorial / m.factorial : ℕ) : ℝ) ^ 2 * |zsqrtdTwoToReal ((y k).1 n)|
                  ≤ (k.factorial : ℝ) ^ 2 * |zsqrtdTwoToReal ((y k).1 n)| :=
                    mul_le_mul_of_nonneg_right hsqle (abs_nonneg _)
                _ ≤ (k.factorial : ℝ) ^ 2 * (1 / ((2 : ℝ) ^ k * (k.factorial : ℝ) ^ 2)) :=
                    mul_le_mul_of_nonneg_left (hybd k n) hpos.le
                _ = (1 / 2 : ℝ) ^ k := by rw [one_div_pow]; field_simp
            _ ≤ ∑ k ∈ Finset.range (n + 1), (1 / 2 : ℝ) ^ k := by
              refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_)
                (fun _ _ _ ↦ by positivity)
              rw [Finset.mem_Icc] at hk; exact Finset.mem_range.mpr (by omega)
            _ ≤ 2 := sum_inv_two_pow_le (n + 1)⟩⟩
    have hsplit :
        s = (∑ k ∈ Finset.range m, (k.factorial ^ 2) • y k) + (m.factorial ^ 2) • w := by
      apply Subtype.ext; funext n
      change (∑ k ∈ Finset.range (n + 1), (k.factorial ^ 2) • (y k).1 n) =
        (∑ k ∈ Finset.range m, (k.factorial ^ 2) • y k).1 n +
          (m.factorial ^ 2) • ∑ k ∈ Finset.Icc m n, ((k.factorial / m.factorial) ^ 2) • (y k).1 n
      rw [val_sum_apply, Finset.smul_sum]
      have hterm1 : ∑ k ∈ Finset.range m, ((k.factorial ^ 2) • y k).1 n =
          ∑ k ∈ Finset.range m, (k.factorial ^ 2) • (y k).1 n := rfl
      have hterm :
          ∑ k ∈ Finset.Icc m n,
              (m.factorial ^ 2) • (((k.factorial / m.factorial) ^ 2) • (y k).1 n) =
            ∑ k ∈ Finset.Icc m n, (k.factorial ^ 2) • (y k).1 n := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [← mul_smul, ← mul_pow,
          Nat.mul_div_cancel' (Nat.factorial_dvd_factorial (Finset.mem_Icc.mp hk).1)]
      rw [hterm1, hterm]
      by_cases hmn : m ≤ n
      · have hunion : Finset.range m ∪ Finset.Icc m n = Finset.range (n + 1) := by
          ext k; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Icc]; omega
        have hdisj : Disjoint (Finset.range m) (Finset.Icc m n) :=
          Finset.disjoint_left.mpr fun k h1 h2 ↦ by
            rw [Finset.mem_range] at h1; rw [Finset.mem_Icc] at h2; omega
        rw [← Finset.sum_union hdisj, hunion]
      · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, add_zero]
        refine Finset.sum_subset (fun k hk ↦ Finset.mem_range.mpr (by
          rw [Finset.mem_range] at hk; omega)) fun k _ hnot ↦ ?_
        rw [Finset.mem_range] at hnot
        rw [hyzero k n (by omega), smul_zero]
    have hφs := congrArg φ hsplit
    rw [map_add, map_sum, map_nsmul, nsmul_eq_mul] at hφs
    have hsumφ : ∑ k ∈ Finset.range m, φ ((k.factorial ^ 2) • y k) =
        d * ∑ k ∈ Finset.range m, ((k.factorial ^ 2 : ℕ) : ℤ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_nsmul, hyφ k, nsmul_eq_mul, mul_comm]
    rw [hsumφ] at hφs
    exact ⟨φ w, by linarith⟩
  have heq_large : ∀ n : ℕ, (φ s).natAbs + d.natAbs + 2 ≤ n →
      φ s = d * ∑ k ∈ Finset.range n, ((k.factorial ^ 2 : ℕ) : ℤ) := by
    intro n hn
    apply sub_eq_zero.mp
    refine int_eq_zero_of_dvd_of_natAbs_lt (hdiv_all n) ?_
    have hsum_le : ∑ k ∈ Finset.range n, k.factorial ^ 2 ≤ n * (n - 1).factorial ^ 2 := by
      calc ∑ k ∈ Finset.range n, k.factorial ^ 2
          ≤ ∑ _k ∈ Finset.range n, (n - 1).factorial ^ 2 :=
            Finset.sum_le_sum fun k hk ↦
              Nat.pow_le_pow_left (Nat.factorial_le (by have := Finset.mem_range.mp hk; omega)) 2
        _ = n * (n - 1).factorial ^ 2 := by simp
    have hnat : (φ s - d * ∑ k ∈ Finset.range n, ((k.factorial ^ 2 : ℕ) : ℤ)).natAbs ≤
        (φ s).natAbs + d.natAbs * (∑ k ∈ Finset.range n, k.factorial ^ 2) := by
      refine (Int.natAbs_sub_le _ _).trans ?_
      rw [Int.natAbs_mul, ← Nat.cast_sum, Int.natAbs_natCast]
    have hfac : n.factorial = n * (n - 1).factorial := by
      cases n with
      | zero => omega
      | succ p => simp [Nat.factorial_succ]
    have hfpos : 0 < (n - 1).factorial ^ 2 := by positivity
    have hquad : (φ s).natAbs + d.natAbs * n < n ^ 2 := by
      have h1 : ((φ s).natAbs + d.natAbs + 2) * n ≤ n * n := Nat.mul_le_mul_right n hn
      have h3 : (φ s).natAbs ≤ (φ s).natAbs * n := Nat.le_mul_of_pos_right _ (by omega)
      rw [add_mul, add_mul] at h1
      rw [sq]
      omega
    calc (φ s - d * ∑ k ∈ Finset.range n, ((k.factorial ^ 2 : ℕ) : ℤ)).natAbs
        ≤ (φ s).natAbs + d.natAbs * (n * (n - 1).factorial ^ 2) :=
          hnat.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hsum_le) _)
      _ ≤ ((φ s).natAbs + d.natAbs * n) * (n - 1).factorial ^ 2 := by
          rw [add_mul, mul_assoc]; exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ hfpos) _
      _ < n ^ 2 * (n - 1).factorial ^ 2 := Nat.mul_lt_mul_of_pos_right hquad hfpos
      _ = n.factorial ^ 2 := by rw [hfac, mul_pow]
  set M := (φ s).natAbs + d.natAbs + 2
  have h1 := heq_large M le_rfl
  have h2 := heq_large (M + 1) (Nat.le_succ M)
  rw [Finset.sum_range_succ, mul_add] at h2
  have hzero : d * ((M.factorial ^ 2 : ℕ) : ℤ) = 0 := by linarith
  exact hne ((mul_eq_zero.mp hzero).resolve_right (by positivity))

private theorem hom_int_eq_zero_on_tail_of_single (φ : RickardGroup →+ ℤ) (N : ℕ)
    (hN : ∀ n ≥ N, ∀ z : Zsqrtd 2, φ (rickardSingle n z) = 0)
    (a : RickardGroup) (ha : ∀ n < N, a.1 n = 0) : φ a = 0 := by
  have hcomp : φ.comp (tailHom N) = 0 := by
    apply hom_int_eq_zero_of_eq_zero_on_single
    intro n z
    change φ (tailHom N (rickardSingle n z)) = 0
    by_cases hn : N ≤ n
    · have heq : tailHom N (rickardSingle n z) = rickardSingle n z := Subtype.ext (funext fun i ↦ by
        change (if N ≤ i then if i = n then z else 0 else 0) = if i = n then z else 0
        split_ifs <;> first | rfl | omega)
      rw [heq, hN n hn z]
    · have heq : tailHom N (rickardSingle n z) = 0 := Subtype.ext (funext fun i ↦ by
        change (if N ≤ i then if i = n then z else 0 else 0) = 0
        split_ifs <;> first | rfl | omega)
      rw [heq, map_zero]
  have htail : tailHom N a = a := Subtype.ext (funext fun i ↦ by
    change (if N ≤ i then a.1 i else 0) = a.1 i
    split_ifs with h
    · rfl
    · exact (ha i (not_le.mp h)).symm)
  have h0 := congrArg (fun f : RickardGroup →+ ℤ ↦ f a) hcomp
  change φ (tailHom N a) = 0 at h0
  rwa [htail] at h0

private noncomputable def sparseSeq (n : ℕ → ℕ) (f : ℕ → Zsqrtd 2) (C : ℝ) (hC0 : 0 ≤ C)
    (hC : ∀ k, |zsqrtdTwoToReal (f k)| ≤ C) : RickardGroup := by
  classical
  exact ⟨fun i ↦ if h : ∃ k, n k = i then f (Classical.choose h) else 0,
    ⟨C, fun i ↦ by
      dsimp only
      split_ifs with h
      · exact hC (Classical.choose h)
      · simp [hC0]⟩⟩

private theorem sparseSeq_apply_eq {n : ℕ → ℕ} (hn : Injective n) (f : ℕ → Zsqrtd 2)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ k, |zsqrtdTwoToReal (f k)| ≤ C) (k : ℕ) :
    (sparseSeq n f C hC0 hC).1 (n k) = f k := by
  classical
  change (if h : ∃ j, n j = n k then f (Classical.choose h) else 0) = f k
  split_ifs with h
  · exact congrArg f (hn (Classical.choose_spec h))
  · exact absurd ⟨k, rfl⟩ h

private theorem sparseSeq_apply_of_not_mem {n : ℕ → ℕ} (f : ℕ → Zsqrtd 2)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ k, |zsqrtdTwoToReal (f k)| ≤ C) {i : ℕ} (hi : ∀ k, n k ≠ i) :
    (sparseSeq n f C hC0 hC).1 i = 0 := by
  classical
  change (if h : ∃ j, n j = i then f (Classical.choose h) else 0) = 0
  split_ifs with h
  · rcases h with ⟨k, hk⟩
    exact absurd hk (hi k)
  · rfl

private theorem sum_rickardSingle_apply_eq {n : ℕ → ℕ} (hn : Injective n) (f : ℕ → Zsqrtd 2)
    (m k : ℕ) (hk : k < m) :
    (∑ j ∈ Finset.range m, rickardSingle (n j) (f j)).1 (n k) = f k := by
  rw [val_sum_apply, Finset.sum_eq_single k]
  · simp
  · intro j _ hne
    rw [rickardSingle_apply]
    split_ifs with h
    · exact absurd (hn h).symm hne
    · rfl
  · intro hnot; exact absurd (Finset.mem_range.mpr hk) hnot

private theorem sum_rickardSingle_apply_zero {n : ℕ → ℕ} (f : ℕ → Zsqrtd 2) (m i : ℕ)
    (hi : ∀ j < m, n j ≠ i) :
    (∑ j ∈ Finset.range m, rickardSingle (n j) (f j)).1 i = 0 := by
  rw [val_sum_apply]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  rw [rickardSingle_apply]
  split_ifs with h
  · exact absurd h.symm (hi j (Finset.mem_range.mp hj))
  · rfl

private theorem zsqrtd_hom_eq_zero_of_unitU_pow (ψ : Zsqrtd 2 →+ ℤ) (J : ℕ)
    (h1 : ψ (unitU ^ J) = 0) (h2 : ψ (unitU ^ (J + 1)) = 0) : ∀ z : Zsqrtd 2, ψ z = 0 := by
  intro z
  set w : Zsqrtd 2 := z * (⟨1, 1⟩ : Zsqrtd 2) ^ J
  have hz : z = w * unitU ^ J := by
    dsimp [w]
    rw [mul_assoc, ← mul_pow, mul_comm (⟨1, 1⟩ : Zsqrtd 2) unitU, unitU_mul_inv, one_pow, mul_one]
  have hw : w = (w.re + w.im) • (1 : Zsqrtd 2) + w.im • unitU := by
    ext <;> simp [unitU]
  have hz' : z = (w.re + w.im) • unitU ^ J + w.im • unitU ^ (J + 1) := by
    conv_lhs => rw [hz, hw]
    rw [add_mul, smul_mul_assoc, one_mul, smul_mul_assoc, pow_succ']
  rw [hz', map_add, map_zsmul, map_zsmul, h1, h2, smul_zero, smul_zero, add_zero]

/-- Every homomorphism `φ : A →+ ℤ` vanishes on a tail `{a : ∀ n < N, a_n = 0}`. -/
theorem hom_int_finite_support (φ : RickardGroup →+ ℤ) :
    ∃ N : ℕ, ∀ a : RickardGroup, (∀ n < N, a.1 n = 0) → φ a = 0 := by
  classical
  have hfin : ∃ N : ℕ, ∀ n ≥ N, ∀ z : Zsqrtd 2, φ (rickardSingle n z) = 0 := by
    by_contra hinf
    push Not at hinf
    let n : ℕ → ℕ :=
      Nat.rec (Classical.choose (hinf 0)) fun _ prev ↦ Classical.choose (hinf (prev + 1))
    have hn_mono : StrictMono n := strictMono_nat_of_lt_succ fun k ↦ by
      have hge : n k + 1 ≤ n (k + 1) := (Classical.choose_spec (hinf (n k + 1))).1
      omega
    have hn_ne : ∀ k : ℕ, ∃ z : Zsqrtd 2, φ (rickardSingle (n k) z) ≠ 0 := fun k ↦ by
      cases k with
      | zero => exact (Classical.choose_spec (hinf 0)).2
      | succ k => exact (Classical.choose_spec (hinf (n k + 1))).2
    have hpick : ∀ (k c : ℕ), 0 < c → ∃ z : Zsqrtd 2,
        φ (rickardSingle (n k) z) ≠ 0 ∧ (c : ℝ) * |zsqrtdTwoToReal z| ≤ 1 := by
      intro k c hc
      have hcR : (0 : ℝ) < c := Nat.cast_pos.mpr hc
      have hu1 : zsqrtdTwoToReal unitU < 1 := by linarith [zsqrtdTwoToReal_unitU_lt_half]
      obtain ⟨J, hJ⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr hcR) hu1
      have hJle : (c : ℝ) * |zsqrtdTwoToReal (unitU ^ J)| ≤ 1 := by
        rw [abs_of_pos (zsqrtdTwoToReal_unitU_pow_pos J), map_pow]
        have h := mul_le_mul_of_nonneg_left hJ.le hcR.le
        rwa [mul_inv_cancel₀ hcR.ne'] at h
      by_cases h1 : φ (rickardSingle (n k) (unitU ^ J)) ≠ 0
      · exact ⟨unitU ^ J, h1, hJle⟩
      · by_cases h2 : φ (rickardSingle (n k) (unitU ^ (J + 1))) ≠ 0
        · refine ⟨unitU ^ (J + 1), h2, ?_⟩
          have hle : |zsqrtdTwoToReal (unitU ^ (J + 1))| ≤ |zsqrtdTwoToReal (unitU ^ J)| := by
            rw [abs_of_pos (zsqrtdTwoToReal_unitU_pow_pos _),
                abs_of_pos (zsqrtdTwoToReal_unitU_pow_pos _), map_pow, map_pow, pow_succ]
            exact mul_le_of_le_one_right (pow_nonneg zsqrtdTwoToReal_unitU_pos.le J) hu1.le
          exact (mul_le_mul_of_nonneg_left hle hcR.le).trans hJle
        · push Not at h1 h2
          rcases hn_ne k with ⟨z, hz⟩
          exact absurd (zsqrtd_hom_eq_zero_of_unitU_pow (φ.comp (rickardSingle (n k))) J h1 h2 z) hz
    let chooseZ (k c : ℕ) : Zsqrtd 2 :=
      if hc : 0 < c then Classical.choose (hpick k c hc) else 0
    let seq : ℕ → ℕ × ℕ :=
      Nat.rec (1, 0) fun k p ↦
        let S' := p.2 + p.1 * (φ (rickardSingle (n k) (chooseZ k p.1))).natAbs
        (p.1 * (S' + k + 2), S')
    let c (k : ℕ) : ℕ := (seq k).1
    let S (k : ℕ) : ℕ := (seq k).2
    let z (k : ℕ) : Zsqrtd 2 := chooseZ k (c k)
    let d (k : ℕ) : ℤ := φ (rickardSingle (n k) (z k))
    have hc_pos : ∀ k : ℕ, 0 < c k := fun k ↦ by
      induction k with
      | zero => exact Nat.one_pos
      | succ k ih =>
        change 0 < c k * (S (k + 1) + k + 2)
        exact Nat.mul_pos ih (by omega)
    have hd_ne : ∀ k : ℕ, d k ≠ 0 := fun k ↦ by
      dsimp [d, z, chooseZ]
      split_ifs with h
      · exact (Classical.choose_spec (hpick k (c k) h)).1
      · exact absurd (hc_pos k) h
    have hcz_bd : ∀ k : ℕ, |zsqrtdTwoToReal (c k • z k)| ≤ 1 := fun k ↦ by
      rw [map_nsmul, nsmul_eq_mul, abs_mul, Nat.abs_cast]
      dsimp [z, chooseZ]
      split_ifs with h
      · exact (Classical.choose_spec (hpick k (c k) h)).2
      · exact absurd (hc_pos k) h
    have hS_eq : ∀ m : ℕ, S m = ∑ k ∈ Finset.range m, c k * (d k).natAbs := fun m ↦ by
      induction m with
      | zero => rfl
      | succ m ih => rw [Finset.sum_range_succ, ← ih]
    have hc_dvd : ∀ m k : ℕ, m ≤ k → c m ∣ c k := fun m k hmk ↦ by
      induction hmk with
      | refl => exact dvd_refl _
      | @step k _ ih => exact dvd_trans ih (dvd_mul_right (c k) _)
    have hc_ge : ∀ m : ℕ, 0 < m → S m + m + 1 ≤ c m := fun m hm ↦ by
      cases m with
      | zero => omega
      | succ p =>
        change S (p + 1) + (p + 1) + 1 ≤ c p * (S (p + 1) + p + 2)
        have hcp : 1 ≤ c p := hc_pos p
        nlinarith
    let s : RickardGroup := sparseSeq n (fun k ↦ c k • z k) 1 zero_le_one hcz_bd
    have hdiv_all : ∀ m : ℕ,
        (c m : ℤ) ∣ (φ s - ∑ k ∈ Finset.range m, (c k : ℤ) * d k) := by
      intro m
      let w : RickardGroup :=
        sparseSeq n (fun k ↦ if m ≤ k then (c k / c m) • z k else 0) 1 zero_le_one fun k ↦ by
          split_ifs
          · rw [map_nsmul, nsmul_eq_mul, abs_mul, Nat.abs_cast]
            have hle : ((c k / c m : ℕ) : ℝ) ≤ (c k : ℝ) := by
              exact_mod_cast Nat.div_le_self (c k) (c m)
            have h2 := hcz_bd k
            rw [map_nsmul, nsmul_eq_mul, abs_mul, Nat.abs_cast] at h2
            exact (mul_le_mul_of_nonneg_right hle (abs_nonneg _)).trans h2
          · simp
      have hsplit : s = (∑ k ∈ Finset.range m, rickardSingle (n k) (c k • z k)) + c m • w := by
        apply Subtype.ext; funext i
        change s.1 i = (∑ k ∈ Finset.range m, rickardSingle (n k) (c k • z k)).1 i + c m • w.1 i
        rcases Classical.em (∃ k, n k = i) with ⟨k, rfl⟩ | hnot
        · rw [sparseSeq_apply_eq hn_mono.injective, sparseSeq_apply_eq hn_mono.injective]
          by_cases hkm : k < m
          · rw [sum_rickardSingle_apply_eq hn_mono.injective _ m k hkm]
            split_ifs
            · omega
            · rw [smul_zero, add_zero]
          · rw [sum_rickardSingle_apply_zero _ m (n k) (fun j hj h ↦ by
              have := hn_mono.injective h; omega), zero_add]
            split_ifs
            · rw [← mul_smul, Nat.mul_div_cancel' (hc_dvd m k (by omega))]
            · omega
        · have hne : ∀ k, n k ≠ i := not_exists.mp hnot
          rw [sparseSeq_apply_of_not_mem _ _ _ hne, sparseSeq_apply_of_not_mem _ _ _ hne,
            sum_rickardSingle_apply_zero _ m i (fun j _ ↦ hne j), smul_zero, add_zero]
      have hφs := congrArg φ hsplit
      rw [map_add, map_sum, map_nsmul, nsmul_eq_mul] at hφs
      have hsumφ : ∑ k ∈ Finset.range m, φ (rickardSingle (n k) (c k • z k)) =
          ∑ k ∈ Finset.range m, (c k : ℤ) * d k := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [map_nsmul, map_nsmul, nsmul_eq_mul]
      rw [hsumφ] at hφs
      exact ⟨φ w, by linarith⟩
    have heq_large : ∀ m : ℕ, (φ s).natAbs + 1 ≤ m →
        φ s = ∑ k ∈ Finset.range m, (c k : ℤ) * d k := by
      intro m hm
      apply sub_eq_zero.mp
      refine int_eq_zero_of_dvd_of_natAbs_lt (hdiv_all m) ?_
      have hsum_abs : (∑ k ∈ Finset.range m, (c k : ℤ) * d k).natAbs ≤ S m := by
        rw [hS_eq m]
        refine (natAbs_sum_le _ _).trans (le_of_eq ?_)
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Int.natAbs_mul, Int.natAbs_natCast]
      have h1 : (φ s - ∑ k ∈ Finset.range m, (c k : ℤ) * d k).natAbs ≤ (φ s).natAbs + S m :=
        (Int.natAbs_sub_le _ _).trans (Nat.add_le_add_left hsum_abs _)
      have h2 := hc_ge m (by omega)
      omega
    set M := (φ s).natAbs + 1
    have h1 := heq_large M le_rfl
    have h2 := heq_large (M + 1) (Nat.le_succ M)
    rw [Finset.sum_range_succ] at h2
    have hzero : (c M : ℤ) * d M = 0 := by linarith
    exact hd_ne M ((mul_eq_zero.mp hzero).resolve_left (Nat.cast_ne_zero.mpr (hc_pos M).ne'))
  rcases hfin with ⟨N, hN⟩
  exact ⟨N, hom_int_eq_zero_on_tail_of_single φ N hN⟩

private noncomputable def zsqrtdTwoConjToReal : Zsqrtd 2 →+* ℝ :=
  Zsqrtd.lift ⟨-Real.sqrt 2, by rw [neg_mul_neg, ← sq, Real.sq_sqrt (by norm_num)]; norm_num⟩

private theorem zsqrtdTwoConjToReal_apply (z : Zsqrtd 2) :
    zsqrtdTwoConjToReal z = (z.re : ℝ) - (z.im : ℝ) * Real.sqrt 2 := by
  change (z.re : ℝ) + (z.im : ℝ) * (-Real.sqrt 2) = _; ring

private theorem exists_unitU_pow_im_gt (B : ℝ) :
    ∃ k : ℕ, B < |((unitU ^ k).im : ℝ)| := by
  obtain ⟨k, hk⟩ := exists_nat_gt (3 * max B 0 + 2)
  refine ⟨k, ?_⟩
  have hdiff : zsqrtdTwoToReal (unitU ^ k) - zsqrtdTwoConjToReal (unitU ^ k) =
      2 * ((unitU ^ k).im : ℝ) * Real.sqrt 2 := by
    rw [zsqrtdTwoToReal_apply, zsqrtdTwoConjToReal_apply]; ring
  have hconj_u : 2 ≤ |zsqrtdTwoConjToReal unitU| := by
    rw [zsqrtdTwoConjToReal_apply]
    have h1 : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    simp only [unitU, Int.cast_neg, Int.cast_one, one_mul]
    rw [abs_of_neg (by linarith)]; linarith
  have hconj_pow : (2 : ℝ) ^ k ≤ |zsqrtdTwoConjToReal (unitU ^ k)| := by
    rw [map_pow, abs_pow]; exact pow_le_pow_left₀ (by norm_num) hconj_u k
  have htri : |zsqrtdTwoConjToReal (unitU ^ k)| - |zsqrtdTwoToReal (unitU ^ k)| ≤
      |zsqrtdTwoToReal (unitU ^ k) - zsqrtdTwoConjToReal (unitU ^ k)| := by
    have h := abs_sub_abs_le_abs_sub (zsqrtdTwoConjToReal (unitU ^ k))
      (zsqrtdTwoToReal (unitU ^ k))
    rwa [abs_sub_comm] at h
  have hsqrt_le : 2 * Real.sqrt 2 ≤ 3 := by
    have h : Real.sqrt 2 ≤ 3 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    linarith
  have h2pow : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self (n := k)
  have hupper : |zsqrtdTwoToReal (unitU ^ k) - zsqrtdTwoConjToReal (unitU ^ k)| ≤
      3 * |((unitU ^ k).im : ℝ)| := by
    rw [hdiff, show 2 * ((unitU ^ k).im : ℝ) * Real.sqrt 2 =
        (2 * Real.sqrt 2) * ((unitU ^ k).im : ℝ) by ring, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.sqrt 2)]
    exact mul_le_mul_of_nonneg_right hsqrt_le (abs_nonneg _)
  have hu_le := zsqrtdTwoToReal_unitU_pow_le_one k
  have hmax : B ≤ max B 0 := le_max_left B 0
  linarith

private theorem coord_finite_support (Φ : RickardGroup →+ RickardGroup) (m : ℕ) :
    ∃ N : ℕ, ∀ a : RickardGroup, (∀ n < N, a.1 n = 0) → (Φ a).1 m = 0 := by
  let φRe : RickardGroup →+ ℤ :=
    { toFun := fun a ↦ ((Φ a).1 m).re, map_zero' := by simp, map_add' := fun _ _ ↦ by simp }
  let φIm : RickardGroup →+ ℤ :=
    { toFun := fun a ↦ ((Φ a).1 m).im, map_zero' := by simp, map_add' := fun _ _ ↦ by simp }
  obtain ⟨N1, hN1⟩ := hom_int_finite_support φRe
  obtain ⟨N2, hN2⟩ := hom_int_finite_support φIm
  refine ⟨max N1 N2, fun a ha ↦ ?_⟩
  ext
  · exact hN1 a fun n hn ↦ ha n (lt_of_lt_of_le hn (le_max_left _ _))
  · exact hN2 a fun n hn ↦ ha n (lt_of_lt_of_le hn (le_max_right _ _))

/-- Every group endomorphism `Φ : A →+ A` is eventually `ℤ[√2]`-linear on a tail. -/
theorem end_eventually_zsqrtd_linear (Φ : RickardGroup →+ RickardGroup) :
    ∃ N : ℕ, ∀ a : RickardGroup, (∀ n < N, a.1 n = 0) →
      ∀ r : Zsqrtd 2, Φ (r • a) = r • Φ a := by
  let sqrt2 : Zsqrtd 2 := ⟨0, 1⟩
  let D : RickardGroup →+ RickardGroup :=
    { toFun := fun a ↦ Φ (sqrt2 • a) - sqrt2 • Φ a
      map_zero' := by simp
      map_add' := fun a b ↦ by simp only [smul_add, map_add]; abel }
  have hD_fin : ∃ N : ℕ, ∀ n ≥ N, ∀ z : Zsqrtd 2, D (rickardSingle n z) = 0 := by
    by_contra hinf
    push Not at hinf
    have hstep : ∀ M : ℕ, ∃ n m N' : ℕ, M ≤ n ∧ n < N' ∧
        (Φ (rickardSingle n sqrt2)).1 m - sqrt2 * (Φ (rickardSingle n 1)).1 m ≠ 0 ∧
        (∀ a : RickardGroup, (∀ i < N', a.1 i = 0) → (Φ a).1 m = 0) := by
      intro M
      obtain ⟨n, hnM, z, hz⟩ := hinf M
      have hexm : ∃ m : ℕ, (D (rickardSingle n z)).1 m ≠ 0 := by
        by_contra hall; push Not at hall; exact hz (Subtype.ext (funext hall))
      obtain ⟨m, hm⟩ := hexm
      have hδne : (Φ (rickardSingle n sqrt2)).1 m - sqrt2 * (Φ (rickardSingle n 1)).1 m ≠ 0 := by
        intro hδ
        apply hm
        have hd_eq := sub_eq_zero.mp hδ
        have hdecomp : z = z.re • (1 : Zsqrtd 2) + z.im • sqrt2 := by ext <;> simp [sqrt2]
        have hdecomp2 : sqrt2 * z = (2 * z.im) • (1 : Zsqrtd 2) + z.re • sqrt2 := by
          ext <;> simp [sqrt2]
        have hsmul_single : sqrt2 • rickardSingle n z = rickardSingle n (sqrt2 * z) :=
          Subtype.ext (funext fun i ↦ by
            change sqrt2 * (if i = n then z else 0) = if i = n then sqrt2 * z else 0
            split_ifs <;> simp)
        have h1 : (Φ (rickardSingle n z)).1 m =
            z.re • (Φ (rickardSingle n 1)).1 m + z.im • (Φ (rickardSingle n sqrt2)).1 m := by
          conv_lhs => rw [hdecomp, map_add, map_zsmul, map_zsmul, map_add, map_zsmul, map_zsmul]
          rfl
        have h2 : (Φ (sqrt2 • rickardSingle n z)).1 m =
            (2 * z.im) • (Φ (rickardSingle n 1)).1 m + z.re • (Φ (rickardSingle n sqrt2)).1 m := by
          rw [hsmul_single, hdecomp2, map_add, map_zsmul, map_zsmul, map_add, map_zsmul, map_zsmul]
          rfl
        have hsq : sqrt2 * sqrt2 = (2 : Zsqrtd 2) := by ext <;> simp [sqrt2]
        change (Φ (sqrt2 • rickardSingle n z)).1 m - sqrt2 * (Φ (rickardSingle n z)).1 m = 0
        rw [h1, h2, hd_eq]
        simp only [zsmul_eq_mul, Int.cast_mul, Int.cast_ofNat]
        calc 2 * (z.im : Zsqrtd 2) * (Φ (rickardSingle n 1)).1 m +
              (z.re : Zsqrtd 2) * (sqrt2 * (Φ (rickardSingle n 1)).1 m) -
              sqrt2 * ((z.re : Zsqrtd 2) * (Φ (rickardSingle n 1)).1 m +
                (z.im : Zsqrtd 2) * (sqrt2 * (Φ (rickardSingle n 1)).1 m))
            = (2 - sqrt2 * sqrt2) * (z.im : Zsqrtd 2) * (Φ (rickardSingle n 1)).1 m := by ring
          _ = 0 := by rw [hsq, sub_self, zero_mul, zero_mul]
      obtain ⟨Nm, hNm⟩ := coord_finite_support Φ m
      refine ⟨n, m, max (n + 1) Nm, hnM, lt_of_lt_of_le (Nat.lt_succ_self n) (le_max_left _ _),
        hδne, fun a ha ↦ hNm a fun i hi ↦ ha i (lt_of_lt_of_le hi (le_max_right _ _))⟩
    let pickStep (M : ℕ) : ℕ × ℕ × ℕ :=
      let h1 := hstep M
      let h2 := Classical.choose_spec h1
      let h3 := Classical.choose_spec h2
      (Classical.choose h1, Classical.choose h2, Classical.choose h3)
    let triples : ℕ → ℕ × ℕ × ℕ := Nat.rec (pickStep 0) fun _ prev ↦ pickStep prev.2.2
    let n (r : ℕ) : ℕ := (triples r).1
    let m (r : ℕ) : ℕ := (triples r).2.1
    let N (r : ℕ) : ℕ := (triples r).2.2
    have hspec : ∀ r : ℕ,
        (if r = 0 then 0 else N (r - 1)) ≤ n r ∧ n r < N r ∧
        (Φ (rickardSingle (n r) sqrt2)).1 (m r) - sqrt2 * (Φ (rickardSingle (n r) 1)).1 (m r) ≠ 0 ∧
        (∀ a : RickardGroup, (∀ i < N r, a.1 i = 0) → (Φ a).1 (m r) = 0) := fun r ↦ by
      cases r with
      | zero =>
        simp only [↓reduceIte]
        exact Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hstep 0)))
      | succ r =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        exact Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hstep (N r))))
    have hn_mono : StrictMono n := strictMono_nat_of_lt_succ fun r ↦ by
      have h1 := (hspec r).2.1
      have h2 := (hspec (r + 1)).1
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at h2
      omega
    have hN_le_n : ∀ r s : ℕ, r < s → N r ≤ n s := fun r s hrs ↦ by
      have hsucc : N r ≤ n (r + 1) := by simpa using (hspec (r + 1)).1
      exact hsucc.trans (hn_mono.monotone (Nat.succ_le_of_lt hrs))
    have hunbdd : ∀ r : ℕ, ∀ R : ℝ,
        ∃ k : ℕ, R < |zsqrtdTwoToReal ((Φ (rickardSingle (n r) (unitU ^ k))).1 (m r))| := by
      intro r R
      set c := (Φ (rickardSingle (n r) 1)).1 (m r)
      set d := (Φ (rickardSingle (n r) sqrt2)).1 (m r)
      set δ := d - sqrt2 * c
      have hδpos : 0 < |zsqrtdTwoToReal δ| :=
        abs_pos.mpr (mt zsqrtdTwoToReal_eq_zero_iff.mp (hspec r).2.2.1)
      obtain ⟨k, hk⟩ := exists_unitU_pow_im_gt ((R + |zsqrtdTwoToReal c|) / |zsqrtdTwoToReal δ|)
      refine ⟨k, ?_⟩
      have hdecomp : unitU ^ k = (unitU ^ k).re • (1 : Zsqrtd 2) + (unitU ^ k).im • sqrt2 := by
        ext <;> simp [sqrt2]
      have hval : (Φ (rickardSingle (n r) (unitU ^ k))).1 (m r) =
          (unitU ^ k).re • c + (unitU ^ k).im • d := by
        conv_lhs => rw [hdecomp, map_add, map_zsmul, map_zsmul, map_add, map_zsmul, map_zsmul]
        rfl
      have hreal : zsqrtdTwoToReal ((Φ (rickardSingle (n r) (unitU ^ k))).1 (m r)) =
          zsqrtdTwoToReal (unitU ^ k) * zsqrtdTwoToReal c +
            ((unitU ^ k).im : ℝ) * zsqrtdTwoToReal δ := by
        have hd_real : zsqrtdTwoToReal d = Real.sqrt 2 * zsqrtdTwoToReal c + zsqrtdTwoToReal δ := by
          have : d = sqrt2 * c + δ := by dsimp [δ]; abel
          rw [this, map_add, map_mul]; simp [sqrt2]
        rw [hval, map_add, map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul, hd_real,
          zsqrtdTwoToReal_apply (unitU ^ k)]
        ring
      have htri : |((unitU ^ k).im : ℝ) * zsqrtdTwoToReal δ| -
          |zsqrtdTwoToReal (unitU ^ k) * zsqrtdTwoToReal c| ≤
          |zsqrtdTwoToReal ((Φ (rickardSingle (n r) (unitU ^ k))).1 (m r))| := by
        rw [hreal, add_comm]
        have h := abs_sub_abs_le_abs_sub (((unitU ^ k).im : ℝ) * zsqrtdTwoToReal δ)
          (-(zsqrtdTwoToReal (unitU ^ k) * zsqrtdTwoToReal c))
        simpa [sub_neg_eq_add, abs_neg] using h
      have hterm1 : |zsqrtdTwoToReal (unitU ^ k) * zsqrtdTwoToReal c| ≤ |zsqrtdTwoToReal c| := by
        rw [abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (zsqrtdTwoToReal_unitU_pow_le_one k)
      have hterm2 : R + |zsqrtdTwoToReal c| < |((unitU ^ k).im : ℝ) * zsqrtdTwoToReal δ| := by
        rw [abs_mul]; exact (div_lt_iff₀ hδpos).mp hk
      linarith
    let nextK (f : ℕ → ℕ) (r : ℕ) : ℕ :=
      Classical.choose (hunbdd r
        (|zsqrtdTwoToReal (∑ i ∈ Finset.range r, (Φ (rickardSingle (n i) (unitU ^ f i))).1 (m r))|
          + r))
    let pref : ℕ → (ℕ → ℕ) :=
      Nat.rec (fun _ ↦ 0) fun r f i ↦ if i = r then nextK f r else f i
    let k (r : ℕ) : ℕ := pref (r + 1) r
    have hpref_stable : ∀ r s i : ℕ, i < r → r ≤ s → pref s i = pref r i := by
      intro r s i hir hrs
      induction s, hrs using Nat.le_induction with
      | base => rfl
      | succ t hrt ih =>
        change (if i = t then nextK (pref t) t else pref t i) = pref r i
        split_ifs
        · omega
        · exact ih
    have hk_gt : ∀ r : ℕ,
        |zsqrtdTwoToReal (∑ i ∈ Finset.range r, (Φ (rickardSingle (n i) (unitU ^ k i))).1 (m r))|
          + r < |zsqrtdTwoToReal ((Φ (rickardSingle (n r) (unitU ^ k r))).1 (m r))| := by
      intro r
      have hk_def : k r = nextK (pref r) r := by dsimp [k, pref]; simp
      have hsum_eq :
          ∑ i ∈ Finset.range r, (Φ (rickardSingle (n i) (unitU ^ pref r i))).1 (m r) =
            ∑ i ∈ Finset.range r, (Φ (rickardSingle (n i) (unitU ^ k i))).1 (m r) :=
        Finset.sum_congr rfl fun i hi ↦ by
          rw [hpref_stable (i + 1) r i (Nat.lt_succ_self i) (Finset.mem_range.mp hi)]
      rw [← hsum_eq, hk_def]
      exact Classical.choose_spec (hunbdd r _)
    let a : RickardGroup :=
      sparseSeq n (fun r ↦ unitU ^ k r) 1 zero_le_one fun r ↦ zsqrtdTwoToReal_unitU_pow_le_one (k r)
    rcases (Φ a).2 with ⟨C, hC⟩
    obtain ⟨r, hr⟩ := exists_nat_gt C
    let tailR : RickardGroup := a - ∑ i ∈ Finset.range (r + 1), rickardSingle (n i) (unitU ^ k i)
    have htailR_zero : ∀ j < N r, tailR.1 j = 0 := by
      intro j hj
      change a.1 j - (∑ i ∈ Finset.range (r + 1), rickardSingle (n i) (unitU ^ k i)).1 j = 0
      by_cases hex : ∃ s, n s = j
      · rcases hex with ⟨s, rfl⟩
        have hsle : s < r + 1 := by
          by_contra hgt
          have := hN_le_n r s (by omega); omega
        rw [sparseSeq_apply_eq hn_mono.injective,
          sum_rickardSingle_apply_eq hn_mono.injective _ (r + 1) s hsle, sub_self]
      · push Not at hex
        rw [sparseSeq_apply_of_not_mem _ _ _ hex,
          sum_rickardSingle_apply_zero _ (r + 1) j (fun i _ ↦ hex i), sub_self]
    have hΦtail : (Φ tailR).1 (m r) = 0 := (hspec r).2.2.2 tailR htailR_zero
    have ha_split :
        a = (∑ i ∈ Finset.range (r + 1), rickardSingle (n i) (unitU ^ k i)) + tailR := by
      dsimp [tailR]; abel
    have hΦa_val : (Φ a).1 (m r) =
        (∑ i ∈ Finset.range r, (Φ (rickardSingle (n i) (unitU ^ k i))).1 (m r)) +
          (Φ (rickardSingle (n r) (unitU ^ k r))).1 (m r) := by
      have h1 := congrArg (fun x : RickardGroup ↦ (Φ x).1 (m r)) ha_split
      rw [map_add, map_sum] at h1
      change (Φ a).1 (m r) =
        (∑ i ∈ Finset.range (r + 1), Φ (rickardSingle (n i) (unitU ^ k i))).1 (m r) +
          (Φ tailR).1 (m r) at h1
      rw [h1, val_sum_apply, hΦtail, add_zero, Finset.sum_range_succ]
    have hgt_r : (r : ℝ) < |zsqrtdTwoToReal ((Φ a).1 (m r))| := by
      rw [hΦa_val, map_add]
      have htri := abs_sub_abs_le_abs_sub
        (zsqrtdTwoToReal ((Φ (rickardSingle (n r) (unitU ^ k r))).1 (m r)))
        (-zsqrtdTwoToReal (∑ i ∈ Finset.range r, (Φ (rickardSingle (n i) (unitU ^ k i))).1 (m r)))
      rw [sub_neg_eq_add, abs_neg, add_comm] at htri
      linarith [hk_gt r]
    linarith [hC (m r)]
  obtain ⟨N, hN⟩ := hD_fin
  refine ⟨N, fun a ha r ↦ ?_⟩
  have hD_zero : D a = 0 := by
    apply Subtype.ext; funext m
    ext
    · let φ : RickardGroup →+ ℤ :=
        { toFun := fun x ↦ ((D x).1 m).re, map_zero' := by simp, map_add' := fun _ _ ↦ by simp }
      exact hom_int_eq_zero_on_tail_of_single φ N (fun n hn z ↦ by
        change ((D (rickardSingle n z)).1 m).re = 0; rw [hN n hn z]; rfl) a ha
    · let φ : RickardGroup →+ ℤ :=
        { toFun := fun x ↦ ((D x).1 m).im, map_zero' := by simp, map_add' := fun _ _ ↦ by simp }
      exact hom_int_eq_zero_on_tail_of_single φ N (fun n hn z ↦ by
        change ((D (rickardSingle n z)).1 m).im = 0; rw [hN n hn z]; rfl) a ha
  have hsqrt : Φ (sqrt2 • a) = sqrt2 • Φ a := sub_eq_zero.mp hD_zero
  have hr : r = r.re • (1 : Zsqrtd 2) + r.im • sqrt2 := by ext <;> simp [sqrt2]
  have hsmul_r : ∀ x : RickardGroup, r • x = r.re • x + r.im • (sqrt2 • x) := fun x ↦
    Subtype.ext (funext fun i ↦ by
      change r * x.1 i = r.re • x.1 i + r.im • (sqrt2 * x.1 i)
      conv_lhs => rw [hr]
      rw [add_mul, zsmul_eq_mul, zsmul_eq_mul, zsmul_eq_mul, zsmul_eq_mul]; ring)
  rw [hsmul_r a, map_add, map_zsmul, map_zsmul, hsqrt, ← hsmul_r (Φ a)]

private theorem no_square_eq_two_on_odd_free_abelian {ι : Type*} [Fintype ι]
    (hodd : Odd (Fintype.card ι)) (F : (ι → ℤ) →+ (ι → ℤ)) (hF : ∀ v, F (F v) = 2 • v) : False := by
  classical
  let A : Matrix ι ι (ZMod 3) := Matrix.of fun i j ↦ (F (Pi.single j 1) i : ZMod 3)
  have hFv : ∀ v : ι → ℤ, ∀ i : ι, F v i = ∑ k : ι, v k * F (Pi.single k 1) i := by
    intro v i
    have hv : v = ∑ k : ι, v k • Pi.single k (1 : ℤ) := by
      funext j
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simp
      · intro k _ hne; simp [Pi.single_eq_of_ne (Ne.symm hne)]
      · intro hnot; exact absurd (Finset.mem_univ j) hnot
    conv_lhs => rw [hv]
    rw [map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_zsmul, Pi.smul_apply, smul_eq_mul]
  have hAA : A * A = -1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.neg_apply, Matrix.one_apply]
    have h1 := congrFun (hF (Pi.single j (1 : ℤ))) i
    rw [hFv (F (Pi.single j 1)) i] at h1
    have h2 := congrArg (Int.cast : ℤ → ZMod 3) h1
    push_cast at h2
    have hsum : ∑ k : ι, A i k * A k j =
        ∑ k : ι, (F (Pi.single j 1) k : ZMod 3) * (F (Pi.single k 1) i : ZMod 3) :=
      Finset.sum_congr rfl fun k _ ↦ by dsimp [A]; ring
    rw [hsum, h2]
    by_cases hij : i = j
    · subst hij
      simp only [Pi.single_eq_same, Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat, mul_one,
        ↓reduceIte]
      decide
    · simp [hij]
  have hdet : A.det ^ 2 = (-1 : ZMod 3) := by
    have h1 := congrArg Matrix.det hAA
    rwa [Matrix.det_mul, ← sq, Matrix.det_neg, Matrix.det_one, mul_one, hodd.neg_one_pow] at h1
  generalize A.det = x at hdet
  fin_cases x <;> contradiction

/-- Rickard's group `A` is not isomorphic to `A × ℤ`. -/
theorem isEmpty_rickardGroup_addEquiv_prod_int :
    IsEmpty (RickardGroup ≃+ RickardGroup × ℤ) := by
  refine ⟨fun e ↦ ?_⟩
  let ιHom : RickardGroup →+ RickardGroup :=
    { toFun := fun a ↦ e.symm (a, 0)
      map_zero' := by simp
      map_add' := fun a b ↦ by rw [← map_add]; simp }
  obtain ⟨M, hM⟩ := end_eventually_zsqrtd_linear ιHom
  let sqrt2 : Zsqrtd 2 := ⟨0, 1⟩
  let π : RickardGroup →+ (Fin M → Zsqrtd 2) :=
    { toFun := fun a i ↦ a.1 i.1, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  let σ : (Fin M → Zsqrtd 2) →+ RickardGroup :=
    { toFun := fun v ↦
        ⟨fun n ↦ if h : n < M then v ⟨n, h⟩ else 0,
          ⟨∑ i : Fin M, |zsqrtdTwoToReal (v i)|, fun n ↦ by
            dsimp only
            split_ifs with h
            · exact Finset.single_le_sum (f := fun i : Fin M ↦ |zsqrtdTwoToReal (v i)|)
                (fun i _ ↦ abs_nonneg _) (Finset.mem_univ (⟨n, h⟩ : Fin M))
            · simp only [map_zero, abs_zero]
              exact Finset.sum_nonneg fun i _ ↦ abs_nonneg _⟩⟩
      map_zero' := Subtype.ext (funext fun n ↦ by
        change (if h : n < M then (0 : Fin M → Zsqrtd 2) ⟨n, h⟩ else 0) = 0
        split_ifs <;> rfl)
      map_add' := fun v w ↦ Subtype.ext (funext fun n ↦ by
        change (if h : n < M then v ⟨n, h⟩ + w ⟨n, h⟩ else 0) =
          (if h : n < M then v ⟨n, h⟩ else 0) + (if h : n < M then w ⟨n, h⟩ else 0)
        split_ifs <;> simp) }
  have hπσ : ∀ v : Fin M → Zsqrtd 2, π (σ v) = v := fun v ↦ funext fun i ↦ by
    change (if h : i.1 < M then v ⟨i.1, h⟩ else 0) = v i
    split_ifs with h
    · rfl
    · exact absurd i.2 h
  have hsub_tail : ∀ a : RickardGroup, ∀ n < M, (a - σ (π a)).1 n = 0 := fun a n hn ↦ by
    change a.1 n - (if h : n < M then a.1 n else 0) = 0
    split_ifs
    exact sub_self _
  let Ψ : ((Fin M → Zsqrtd 2) × ℤ) →+ ((Fin M → Zsqrtd 2) × ℤ) :=
    { toFun := fun p ↦ let y := e (sqrt2 • e.symm (σ p.1, p.2)); (π y.1, y.2)
      map_zero' := by
        change (π (e (sqrt2 • e.symm (σ 0, 0))).1, (e (sqrt2 • e.symm (σ 0, 0))).2) = (0, 0)
        simp only [map_zero, Prod.mk_zero_zero, smul_zero, Prod.fst_zero, Prod.snd_zero]
      map_add' := fun p q ↦ by
        dsimp only
        rw [Prod.fst_add, Prod.snd_add, map_add, ← Prod.mk_add_mk, map_add, smul_add, map_add,
          Prod.fst_add, Prod.snd_add, map_add]
        rfl }
  have hΨ2 : ∀ p : (Fin M → Zsqrtd 2) × ℤ, Ψ (Ψ p) = 2 • p := by
    intro p
    set x : RickardGroup := e.symm (σ p.1, p.2)
    set y : RickardGroup := sqrt2 • x
    set b : RickardGroup := (e y).1
    set l : ℤ := (e y).2
    set t : RickardGroup := b - σ (π b)
    have ht : ∀ n < M, t.1 n = 0 := hsub_tail b
    have hy : y = e.symm (σ (π b), l) + ιHom t := by
      have hbl : (b, l) = (σ (π b), l) + (t, 0) :=
        Prod.ext (by dsimp [t]; abel) (by simp)
      calc y = e.symm (e y) := (e.symm_apply_apply y).symm
        _ = e.symm ((σ (π b), l) + (t, 0)) := by rw [← hbl]
        _ = e.symm (σ (π b), l) + ιHom t := map_add e.symm _ _
    have hsq : sqrt2 • y = 2 • x := Subtype.ext (funext fun n ↦ by
      change sqrt2 * (sqrt2 * x.1 n) = (2 : ℕ) • x.1 n
      have h2 : sqrt2 * sqrt2 = (2 : Zsqrtd 2) := by ext <;> simp [sqrt2]
      rw [← mul_assoc, h2]; ext <;> simp [two_mul])
    have hkey : e (2 • x) = e (sqrt2 • e.symm (σ (π b), l)) + (sqrt2 • t, 0) := by
      rw [← hsq, hy, smul_add, (hM t ht sqrt2).symm, map_add]
      exact congrArg (_ + ·) (e.apply_symm_apply (sqrt2 • t, 0))
    have hlhs : e (2 • x) = (2 • σ p.1, 2 • p.2) := by
      rw [map_nsmul, e.apply_symm_apply]; rfl
    have hπt : π (sqrt2 • t) = 0 := funext fun i ↦ by
      change sqrt2 * t.1 i.1 = 0; rw [ht i.1 i.2, mul_zero]
    have h1 := congrArg Prod.fst hkey
    have h2 := congrArg Prod.snd hkey
    rw [hlhs] at h1 h2
    apply Prod.ext
    · change π (e (sqrt2 • e.symm (σ (π b), l))).1 = 2 • p.1
      have hπ1 := congrArg π h1
      rw [map_nsmul, hπσ, Prod.fst_add, map_add, hπt, add_zero] at hπ1
      exact hπ1.symm
    · change (e (sqrt2 • e.symm (σ (π b), l))).2 = 2 • p.2
      simp only [Prod.snd_add, add_zero] at h2
      exact h2.symm
  let equiv : ((Fin M → Zsqrtd 2) × ℤ) ≃+ (((Fin M × Bool) ⊕ Unit) → ℤ) :=
    { toFun := fun p idx ↦
        match idx with
        | Sum.inl (i, false) => (p.1 i).re
        | Sum.inl (i, true) => (p.1 i).im
        | Sum.inr () => p.2
      invFun := fun f ↦ (fun i ↦ ⟨f (Sum.inl (i, false)), f (Sum.inl (i, true))⟩, f (Sum.inr ()))
      left_inv := fun ⟨_, _⟩ ↦ Prod.ext (funext fun _ ↦ by ext <;> rfl) rfl
      right_inv := fun _ ↦ funext fun idx ↦ by
        rcases idx with ⟨_, b⟩ | ⟨⟩
        · cases b <;> rfl
        · rfl
      map_add' := fun _ _ ↦ funext fun idx ↦ by
        rcases idx with ⟨_, b⟩ | ⟨⟩
        · cases b <;> rfl
        · rfl }
  let F : (((Fin M × Bool) ⊕ Unit) → ℤ) →+ (((Fin M × Bool) ⊕ Unit) → ℤ) :=
    (equiv.toAddMonoidHom.comp Ψ).comp equiv.symm.toAddMonoidHom
  have hF2 : ∀ v, F (F v) = 2 • v := fun v ↦ by
    dsimp [F]
    rw [equiv.symm_apply_apply, hΨ2, map_nsmul, equiv.apply_symm_apply]
  have hodd : Odd (Fintype.card ((Fin M × Bool) ⊕ Unit)) :=
    ⟨M, by simp [Fintype.card_sum, Fintype.card_prod, mul_comm]⟩
  exact no_square_eq_two_on_odd_free_abelian hodd F hF2

private noncomputable def intAddEquivFinsuppFinOne : ℤ ≃+ (Fin 1 →₀ ℤ) where
  toFun n := Finsupp.single 0 n
  invFun f := f 0
  left_inv n := by simp
  right_inv f := Finsupp.ext fun i ↦ by fin_cases i; simp
  map_add' a b := Finsupp.ext fun i ↦ by fin_cases i; simp

/-- Rickard's group `A` is not isomorphic to `A × (Fin 1 →₀ ℤ)`. -/
theorem not_nonempty_rickardGroup_addEquiv_prod_finsupp_fin_one :
    ¬ Nonempty (RickardGroup ≃+ RickardGroup × (Fin 1 →₀ ℤ)) := by
  rintro ⟨e⟩
  exact isEmpty_rickardGroup_addEquiv_prod_int.false
    (e.trans (AddEquiv.prodCongr (AddEquiv.refl RickardGroup) intAddEquivFinsuppFinOne.symm))

end Papers.arxiv_2608_10381

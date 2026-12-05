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

public import PaperLib.Combinatorics.SignedPermutation.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Papers.arxiv_2606_23887.TypeDSetup

/-!
# Signed-Permutation Action Bridge for Type-$D_{2n}$

This module builds the faithful left action of `SignedPerm (2 * n)` on `TypeDRoot (2 * n)` and
root indices `Fin (DynkinType.D (2 * n)).numRoots`, identifies simple reflections and $r_\beta$
with signed transpositions, and establishes the cyclic orbit arithmetic of the standard signed
$n$-cycle `stdSignedCycle n`.

## Main declarations

* `Papers.arxiv_2606_23887.signedPermToRootPerm`,
  `Papers.arxiv_2606_23887.signedPermToRootPerm_injective`: faithful group homomorphism from
  `SignedPerm (2 * n)` into root-index permutations for $n \ge 2$.
* `Papers.arxiv_2606_23887.signedPermSwapPos`,
  `Papers.arxiv_2606_23887.signedPermSwapNeg`: signed transpositions realizing $r_{\alpha_i}$
  and $r_\beta$.
* `Papers.arxiv_2606_23887.pairEmbed`, `Papers.arxiv_2606_23887.stdSignedCycle`,
  `Papers.arxiv_2606_23887.conjSignedPerm`: block embedding of two $n$-coordinate blocks and
  cyclic shift congruence modulo $2n$.

## Source correspondence

* Supports `\label{orbit-lemma}` (`JPA-Toda-mathematics-revised.tex:370-417`).

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2606_23887

open TauCeti TauCeti.DynkinType RootPairing

private abbrev eVec {m : ℕ} (k : Fin m) : Fin m → ℤ := Pi.single k 1

/-! ### 1. Left Action of `SignedPerm m` and the Root-Permutation Bridge -/

section SignedPermBridge

/-- Left action of `SignedPerm m` on `Fin m → ℤ`. -/
scoped instance instMulActionSignedPermPi (m : ℕ) : MulAction (SignedPerm m) (Fin m → ℤ) where
  smul w v i := (if w⁻¹.sign i then (-1 : ℤ) else 1) * v (w.perm⁻¹ i)
  one_smul v := by
    ext i
    change (if (1 : SignedPerm m)⁻¹.sign i then (-1 : ℤ) else 1) *
        v ((1 : SignedPerm m).perm⁻¹ i) = v i
    simp
  mul_smul a b v := by
    ext i
    change (if (a * b)⁻¹.sign i then (-1 : ℤ) else 1) * v ((a * b).perm⁻¹ i) =
      (if a⁻¹.sign i then (-1 : ℤ) else 1) *
        ((if b⁻¹.sign (a.perm⁻¹ i) then (-1 : ℤ) else 1) * v (b.perm⁻¹ (a.perm⁻¹ i)))
    have hinv : (a * b)⁻¹ = b⁻¹ * a⁻¹ := mul_inv_rev a b
    have hperm : (a * b).perm⁻¹ i = b.perm⁻¹ (a.perm⁻¹ i) := by
      rw [SignedPerm.mul_perm, mul_inv_rev, Equiv.Perm.mul_apply]
    rw [hinv, hperm, SignedPerm.mul_sign, SignedPerm.inv_perm]
    cases a⁻¹.sign i <;> cases b⁻¹.sign (a.perm⁻¹ i) <;> simp

@[simp] theorem signedPerm_smul_apply {m : ℕ} (w : SignedPerm m) (v : Fin m → ℤ) (i : Fin m) :
    (w • v) i = (if w⁻¹.sign i then (-1 : ℤ) else 1) * v (w.perm⁻¹ i) := rfl

@[simp] theorem signedPerm_smul_single {m : ℕ} (w : SignedPerm m) (k : Fin m) :
    w • (Pi.single k (1 : ℤ) : Fin m → ℤ) =
      (if w.sign k then (-1 : ℤ) else 1) • (Pi.single (w.perm k) (1 : ℤ) : Fin m → ℤ) := by
  ext i
  rw [signedPerm_smul_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Pi.single_apply]
  by_cases hi : i = w.perm k
  · subst hi; simp [SignedPerm.inv_sign]
  · have hne : w.perm⁻¹ i ≠ k := fun h ↦
      hi (by rw [← h, Equiv.Perm.inv_def, Equiv.apply_symm_apply])
    simp only [hi, hne, ↓reduceIte, mul_zero]

theorem signedPerm_smul_add {m : ℕ} (w : SignedPerm m) (u v : Fin m → ℤ) :
    w • (u + v) = w • u + w • v := by
  ext i; simp [signedPerm_smul_apply, mul_add]

theorem signedPerm_smul_sub {m : ℕ} (w : SignedPerm m) (u v : Fin m → ℤ) :
    w • (u - v) = w • u - w • v := by
  ext i; simp [signedPerm_smul_apply, mul_sub]

theorem signedPerm_smul_neg {m : ℕ} (w : SignedPerm m) (u : Fin m → ℤ) :
    w • (-u) = -(w • u) := by
  ext i; simp [signedPerm_smul_apply]

theorem signedPerm_smul_zsmul {m : ℕ} (w : SignedPerm m) (c : ℤ) (u : Fin m → ℤ) :
    w • (c • u) = c • (w • u) := by
  ext i; simp only [signedPerm_smul_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem signedPerm_smul_dotProduct {m : ℕ} (w : SignedPerm m) (u v : Fin m → ℤ) :
    (w • u) ⬝ᵥ (w • v) = u ⬝ᵥ v := by
  simp only [dotProduct, signedPerm_smul_apply]
  have hterm : ∀ i : Fin m,
      ((if w⁻¹.sign i then (-1 : ℤ) else 1) * u (w.perm⁻¹ i)) *
        ((if w⁻¹.sign i then (-1 : ℤ) else 1) * v (w.perm⁻¹ i)) =
      u (w.perm⁻¹ i) * v (w.perm⁻¹ i) := fun i ↦ by cases w⁻¹.sign i <;> simp
  simp_rw [hterm]
  exact Equiv.sum_comp w.perm⁻¹ (fun j ↦ u j * v j)

/-- Left action of `SignedPerm m` on `TypeDRoot m`. -/
scoped instance instMulActionSignedPermTypeDRoot (m : ℕ) :
    MulAction (SignedPerm m) (TypeDRoot m) where
  smul w x := ⟨w • x.1, (signedPerm_smul_dotProduct w x.1 x.1).trans x.2⟩
  one_smul x := Subtype.ext (one_smul (SignedPerm m) x.1)
  mul_smul a b x := Subtype.ext (mul_smul a b x.1)

@[simp] theorem signedPerm_smul_typeDRoot_val {m : ℕ} (w : SignedPerm m) (x : TypeDRoot m) :
    (w • x).1 = w • x.1 := rfl

/-- The group homomorphism sending a signed permutation in `SignedPerm (2 * n)` to the
corresponding permutation of the root indices `Fin (DynkinType.D (2 * n)).numRoots`. -/
noncomputable def signedPermToRootPerm (n : ℕ) (hn : 2 ≤ n) :
    SignedPerm (2 * n) →* Equiv.Perm (Fin (DynkinType.D (2 * n)).numRoots) :=
  ((Equiv.permCongrHom (typeDRootEquiv (2 * n) (by omega)).symm).toMonoidHom).comp
    (MulAction.toPermHom (SignedPerm (2 * n)) (TypeDRoot (2 * n)))

theorem signedPermToRootPerm_apply (n : ℕ) (hn : 2 ≤ n) (w : SignedPerm (2 * n))
    (k : Fin (DynkinType.D (2 * n)).numRoots) :
    signedPermToRootPerm n hn w k =
      (typeDRootEquiv (2 * n) (by omega)).symm (w • typeDRootEquiv (2 * n) (by omega) k) := rfl

theorem typeDRootEquiv_signedPermToRootPerm (n : ℕ) (hn : 2 ≤ n) (w : SignedPerm (2 * n))
    (k : Fin (DynkinType.D (2 * n)).numRoots) :
    typeDRootEquiv (2 * n) (by omega) (signedPermToRootPerm n hn w k) =
      w • typeDRootEquiv (2 * n) (by omega) k := by
  rw [signedPermToRootPerm_apply, Equiv.apply_symm_apply]

/-- For `n ≥ 2` (so `2 * n ≥ 4`), `signedPermToRootPerm n hn` is injective. -/
theorem signedPermToRootPerm_injective (n : ℕ) (hn : 2 ≤ n) :
    Function.Injective (signedPermToRootPerm n hn) := by
  refine (injective_iff_map_eq_one (signedPermToRootPerm n hn)).mpr fun w hw ↦ ?_
  have hw_root : ∀ x : TypeDRoot (2 * n), w • x = x := fun x ↦ by
    let k : Fin (DynkinType.D (2 * n)).numRoots := (typeDRootEquiv (2 * n) (by omega)).symm x
    have hk := congrArg (typeDRootEquiv (2 * n) (by omega)) (Equiv.Perm.ext_iff.mp hw k)
    rw [Equiv.Perm.one_apply, typeDRootEquiv_signedPermToRootPerm] at hk
    simpa [k] using hk
  have hw_single : ∀ i : Fin (2 * n), w • eVec i = eVec i := fun i ↦ by
    obtain ⟨j, hj⟩ : ∃ j : Fin (2 * n), j ≠ i := by
      by_cases hi : i.val = 0
      · exact ⟨⟨1, by omega⟩, fun h ↦ by simp [Fin.ext_iff] at h; omega⟩
      · exact ⟨⟨0, by omega⟩, fun h ↦ hi (by simpa using congrArg Fin.val h.symm)⟩
    let r₁ : TypeDRoot (2 * n) := ⟨eVec i - eVec j, by simp [eVec, hj, hj.symm]⟩
    let r₂ : TypeDRoot (2 * n) := ⟨eVec i + eVec j, by simp [eVec, hj, hj.symm]⟩
    have h1 : w • r₁.1 = r₁.1 := congrArg Subtype.val (hw_root r₁)
    have h2 : w • r₂.1 = r₂.1 := congrArg Subtype.val (hw_root r₂)
    have hsum : w • (r₁.1 + r₂.1) = r₁.1 + r₂.1 := by rw [signedPerm_smul_add, h1, h2]
    have hrsum : r₁.1 + r₂.1 = (2 : ℤ) • eVec i := by simp only [r₁, r₂, two_smul]; abel
    rw [hrsum, signedPerm_smul_zsmul] at hsum
    ext k
    have hk := congrFun hsum k
    simp only [Pi.smul_apply, smul_eq_mul] at hk
    omega
  refine SignedPerm.eq_one_of_forall_signedVal fun i ↦ ?_
  have hsi := hw_single i
  rw [signedPerm_smul_single] at hsi
  have hval := congrFun hsi (w.perm i)
  simp only [eVec, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one] at hval
  have hperm : w.perm i = i := by
    by_contra hne
    rw [Pi.single_eq_of_ne hne] at hval
    split_ifs at hval; omega
  rw [hperm, Pi.single_eq_same] at hval
  have hsign : w.sign i = false := by cases hs : w.sign i <;> simp [hs] at hval ⊢
  rw [SignedPerm.signedVal_def, hperm, hsign]
  simp

/-- Positive signed transposition `(a b)` in `SignedPerm m`. -/
def signedPermSwapPos {m : ℕ} (a b : Fin m) : SignedPerm m :=
  ⟨Equiv.swap a b, fun _ ↦ false⟩

/-- Negative signed transposition `(a -b)` in `SignedPerm m`. -/
def signedPermSwapNeg {m : ℕ} (a b : Fin m) : SignedPerm m :=
  ⟨Equiv.swap a b, fun k ↦ decide (k = a ∨ k = b)⟩

@[simp] theorem signedPermSwapPos_inv {m : ℕ} (a b : Fin m) :
    (signedPermSwapPos a b)⁻¹ = signedPermSwapPos a b := by
  ext k <;> simp [signedPermSwapPos]

@[simp] theorem signedPermSwapNeg_inv {m : ℕ} (a b : Fin m) :
    (signedPermSwapNeg a b)⁻¹ = signedPermSwapNeg a b := by
  ext k
  · simp [signedPermSwapNeg]
  · simp only [SignedPerm.inv_sign, signedPermSwapNeg]
    by_cases hka : k = a <;> by_cases hkb : k = b <;>
      simp [hka, hkb, Equiv.swap_apply_of_ne_of_ne]

private lemma signedPermSwapPos_smul_eq_typeDRootReflection {m : ℕ} {a b : Fin m} (hab : a ≠ b)
    (u v : TypeDRoot m) (hu : u.1 = eVec a - eVec b) :
    signedPermSwapPos a b • v = typeDRootReflection u v := by
  ext i
  rw [signedPerm_smul_typeDRoot_val, signedPerm_smul_apply, signedPermSwapPos_inv,
    typeDRootReflection_val, hu, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  simp only [signedPermSwapPos, Bool.false_eq_true, ↓reduceIte, one_mul, Equiv.symm_swap,
    Equiv.Perm.inv_def, eVec, dotProduct_sub, dotProduct_single, mul_one, Pi.sub_apply]
  by_cases ha : i = a
  · subst ha; simp [Equiv.swap_apply_left, hab]
  · by_cases hb : i = b
    · subst hb; simp [Equiv.swap_apply_right, Ne.symm hab]
    · simp [Equiv.swap_apply_of_ne_of_ne ha hb, ha, hb]

private lemma signedPermSwapNeg_smul_eq_typeDRootReflection {m : ℕ} {a b : Fin m} (hab : a ≠ b)
    (u v : TypeDRoot m) (hu : u.1 = eVec a + eVec b) :
    signedPermSwapNeg a b • v = typeDRootReflection u v := by
  ext i
  rw [signedPerm_smul_typeDRoot_val, signedPerm_smul_apply, signedPermSwapNeg_inv,
    typeDRootReflection_val, hu, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  simp only [signedPermSwapNeg, decide_eq_true_eq, Equiv.symm_swap, Equiv.Perm.inv_def, eVec,
    dotProduct_add, dotProduct_single, mul_one, Pi.add_apply]
  by_cases ha : i = a
  · subst ha; simp [Equiv.swap_apply_left, hab]
  · by_cases hb : i = b
    · subst hb; simp [Equiv.swap_apply_right, Ne.symm hab]
    · simp [Equiv.swap_apply_of_ne_of_ne ha hb, ha, hb]

/-- Root-permutation of the simple reflection `r_{\alpha_{i+1}}` (`i + 1 < 2 * n`) equals the
positive swap `(i, i + 1)`. -/
theorem weylGroupToPerm_ofIdx_typeDSimpleIdx (n : ℕ) (hn : 2 ≤ n) {i : ℕ}
    (hi : i + 1 < 2 * n) :
    (typeDRootSystem n hn).weylGroupToPerm
        (weylGroup.ofIdx (typeDRootSystem n hn) (typeDSimpleIdx n hn ⟨i, by omega⟩)) =
      signedPermToRootPerm n hn (signedPermSwapPos ⟨i, by omega⟩ ⟨i + 1, hi⟩) := by
  refine Equiv.Perm.ext fun l ↦ ?_
  rw [weylGroupToPerm_ofIdx_apply, typeDRootSystem_reflectionPerm_eq, signedPermToRootPerm_apply]
  refine congrArg (typeDRootEquiv (2 * n) (by omega)).symm ?_
  have hab : (⟨i, by omega⟩ : Fin (2 * n)) ≠ ⟨i + 1, hi⟩ := by simp [Fin.ext_iff]
  exact (signedPermSwapPos_smul_eq_typeDRootReflection hab
    (typeDRootEquiv (2 * n) (by omega) (typeDSimpleIdx n hn ⟨i, by omega⟩))
    (typeDRootEquiv (2 * n) (by omega) l)
    (typeDSimpleIdx_vec_of_lt n hn hi)).symm

/-- Root-permutation of `r_\beta` equals the negative swap `(n - 1, -n)` (`0`-based). -/
theorem weylGroupToPerm_ofIdx_typeDBeta (n : ℕ) (hn : 2 ≤ n) :
    (typeDRootSystem n hn).weylGroupToPerm
        (weylGroup.ofIdx (typeDRootSystem n hn) (typeDBeta n hn)) =
      signedPermToRootPerm n hn (signedPermSwapNeg ⟨n - 1, by omega⟩ ⟨n, by omega⟩) := by
  refine Equiv.Perm.ext fun l ↦ ?_
  rw [weylGroupToPerm_ofIdx_apply, typeDRootSystem_reflectionPerm_eq, signedPermToRootPerm_apply]
  refine congrArg (typeDRootEquiv (2 * n) (by omega)).symm ?_
  have hab : (⟨n - 1, by omega⟩ : Fin (2 * n)) ≠ ⟨n, by omega⟩ := by
    simp [Fin.ext_iff]; omega
  exact (signedPermSwapNeg_smul_eq_typeDRootReflection hab
    (typeDRootEquiv (2 * n) (by omega) (typeDBeta n hn))
    (typeDRootEquiv (2 * n) (by omega) l)
    (typeDRootEquiv_typeDBeta n hn)).symm

@[simp] theorem signedPermSwapPos_perm {m : ℕ} (a b : Fin m) :
    (signedPermSwapPos a b).perm = Equiv.swap a b := rfl

@[simp] theorem signedPermSwapPos_sign {m : ℕ} (a b k : Fin m) :
    (signedPermSwapPos a b).sign k = false := rfl

@[simp] theorem signedPermSwapNeg_perm {m : ℕ} (a b : Fin m) :
    (signedPermSwapNeg a b).perm = Equiv.swap a b := rfl

@[simp] theorem signedPermSwapNeg_sign {m : ℕ} (a b k : Fin m) :
    (signedPermSwapNeg a b).sign k = decide (k = a ∨ k = b) := rfl

end SignedPermBridge

/-! ### 2. Block Embedding and Standard Signed $n$-Cycle Congruences -/

section SignedCycleTools

/-- Left block embedding `Fin n → Fin (2 * n)`. -/
def leftIdx (n : ℕ) (i : Fin n) : Fin (2 * n) := ⟨i.val, by omega⟩

/-- Right block embedding `Fin n → Fin (2 * n)`. -/
def rightIdx (n : ℕ) (i : Fin n) : Fin (2 * n) := ⟨n + i.val, by omega⟩

@[simp] theorem leftIdx_val (n : ℕ) (i : Fin n) : (leftIdx n i).val = i.val := rfl
@[simp] theorem rightIdx_val (n : ℕ) (i : Fin n) : (rightIdx n i).val = n + i.val := rfl

theorem leftIdx_ne_rightIdx {n : ℕ} (i j : Fin n) : leftIdx n i ≠ rightIdx n j := by
  simp [Fin.ext_iff]; omega

/-- Conjugation automorphism on `SignedPerm n` induced by a coordinate permutation `e`. -/
def conjSignedPerm {n : ℕ} (e : Fin n ≃ Fin n) : SignedPerm n ≃* SignedPerm n where
  toFun w := ⟨e.permCongr w.perm, fun i ↦ w.sign (e.symm i)⟩
  invFun w := ⟨e.symm.permCongr w.perm, fun i ↦ w.sign (e i)⟩
  left_inv w := SignedPerm.ext (by ext i; simp) (funext fun i ↦ by simp)
  right_inv w := SignedPerm.ext (by ext i; simp) (funext fun i ↦ by simp)
  map_mul' a b := SignedPerm.ext (Equiv.permCongr_mul e a.perm b.perm) (funext fun i ↦ by simp)

/-- Direct-product embedding `SignedPerm n × SignedPerm n →* SignedPerm (2 * n)`. -/
def pairEmbed (n : ℕ) : SignedPerm n × SignedPerm n →* SignedPerm (2 * n) where
  toFun p :=
    { perm :=
        { toFun := fun i ↦
            if h : i.val < n then leftIdx n (p.1.perm ⟨i.val, h⟩)
            else rightIdx n (p.2.perm ⟨i.val - n, by omega⟩)
          invFun := fun i ↦
            if h : i.val < n then leftIdx n (p.1.perm⁻¹ ⟨i.val, h⟩)
            else rightIdx n (p.2.perm⁻¹ ⟨i.val - n, by omega⟩)
          left_inv := fun i ↦ by
            dsimp only
            split_ifs with h1 h2 h3
            · ext; simp
            · exact False.elim (h2 (p.1.perm ⟨i.val, h1⟩).isLt)
            · simp only [rightIdx_val] at h3; omega
            · ext; simp only [rightIdx_val, Nat.add_sub_cancel_left, Fin.eta, Equiv.Perm.inv_def,
                Equiv.symm_apply_apply]; omega
          right_inv := fun i ↦ by
            dsimp only
            split_ifs with h1 h2 h3
            · ext; simp
            · exact False.elim (h2 (p.1.perm⁻¹ ⟨i.val, h1⟩).isLt)
            · simp only [rightIdx_val] at h3; omega
            · ext; simp only [rightIdx_val, Nat.add_sub_cancel_left, Fin.eta, Equiv.Perm.inv_def,
                Equiv.apply_symm_apply]; omega }
      sign := fun i ↦
        if h : i.val < n then p.1.sign ⟨i.val, h⟩ else p.2.sign ⟨i.val - n, by omega⟩ }
  map_one' := SignedPerm.ext (Equiv.Perm.ext fun i ↦ by
    dsimp only [SignedPerm.one_perm, Equiv.Perm.one_apply, Equiv.coe_fn_mk]
    by_cases h : i.val < n <;> simp [h, Fin.ext_iff]; omega)
    (funext fun i ↦ by dsimp; by_cases h : i.val < n <;> simp [h])
  map_mul' a b := SignedPerm.ext (Equiv.Perm.ext fun i ↦ by
    dsimp only [SignedPerm.mul_perm, Equiv.Perm.mul_apply, Equiv.coe_fn_mk]
    by_cases h1 : i.val < n
    · simp [h1]
    · simp [h1])
    (funext fun i ↦ by
      dsimp only [SignedPerm.mul_sign, Equiv.coe_fn_mk]
      by_cases h1 : i.val < n
      · simp [h1]
      · simp [h1])

theorem pairEmbed_smul_leftIdx_apply {n : ℕ} (w₁ w₂ : SignedPerm n)
    (v : Fin (2 * n) → ℤ) (i : Fin n) :
    (pairEmbed n (w₁, w₂) • v) (leftIdx n i) = (w₁ • fun t ↦ v (leftIdx n t)) i := by
  rw [signedPerm_smul_apply, signedPerm_smul_apply, SignedPerm.inv_sign, SignedPerm.inv_sign]
  have hinv_l : ∀ k : Fin n, (pairEmbed n (w₁, w₂)).perm⁻¹ (leftIdx n k) =
      leftIdx n (w₁.perm⁻¹ k) := fun k ↦ by
    dsimp only [pairEmbed, Equiv.Perm.inv_def]; simp [k.isLt]
  have hp : (pairEmbed n (w₁, w₂)).perm⁻¹ (leftIdx n i) = leftIdx n (w₁.perm⁻¹ i) := hinv_l i
  rw [hp]
  dsimp only [pairEmbed]
  simp

theorem pairEmbed_smul_rightIdx_apply {n : ℕ} (w₁ w₂ : SignedPerm n)
    (v : Fin (2 * n) → ℤ) (i : Fin n) :
    (pairEmbed n (w₁, w₂) • v) (rightIdx n i) = (w₂ • fun t ↦ v (rightIdx n t)) i := by
  rw [signedPerm_smul_apply, signedPerm_smul_apply, SignedPerm.inv_sign, SignedPerm.inv_sign]
  have hinv_r : ∀ k : Fin n, (pairEmbed n (w₁, w₂)).perm⁻¹ (rightIdx n k) =
      rightIdx n (w₂.perm⁻¹ k) := fun k ↦ by
    dsimp only [pairEmbed, Equiv.Perm.inv_def]; simp
  have hp : (pairEmbed n (w₁, w₂)).perm⁻¹ (rightIdx n i) = rightIdx n (w₂.perm⁻¹ i) := hinv_r i
  rw [hp]
  dsimp only [pairEmbed]
  simp

/-- The standard signed `n`-cycle `(0, 1, ..., n - 1)⁻` in `SignedPerm n`. -/
def stdSignedCycle (n : ℕ) : SignedPerm n :=
  ⟨finRotate n, fun t ↦ decide (t.val = n - 1)⟩

theorem finRotate_val {n : ℕ} (hn : 0 < n) (t : Fin n) :
    (finRotate n t).val = (t.val + 1) % n := by
  cases n with
  | zero => omega
  | succ m =>
    rw [coe_finRotate]
    split_ifs with hlast
    · have hv : t.val = m := by simpa [Fin.ext_iff] using hlast
      rw [hv, Nat.mod_self]
    · have hv : t.val ≠ m := fun h ↦ hlast (Fin.ext h)
      exact (Nat.mod_eq_of_lt (by omega)).symm

private lemma stdSignedCycle_pow_spec (n : ℕ) (hn : 2 ≤ n) (k : ℕ) (t : Fin n) :
    ((stdSignedCycle n ^ k).perm t).val = (t.val + k) % n ∧
      (stdSignedCycle n ^ k).sign t = decide (((t.val + k) / n) % 2 = 1) := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt t.isLt, Nat.div_eq_of_lt t.isLt]
  | succ k ih =>
    rw [pow_succ']
    simp only [SignedPerm.mul_perm, Equiv.Perm.mul_apply, SignedPerm.mul_sign]
    refine ⟨?_, ?_⟩
    · change (finRotate n ((stdSignedCycle n ^ k).perm t)).val = _
      rw [finRotate_val (by omega), ih.1, ← Nat.add_assoc, Nat.mod_add_mod]
    · have hsign1 : (stdSignedCycle n).sign ((stdSignedCycle n ^ k).perm t) =
          decide ((t.val + k) % n = n - 1) := by
        change decide (((stdSignedCycle n ^ k).perm t).val = n - 1) = _
        rw [ih.1]
      rw [hsign1, ih.2]
      have hdm := Nat.div_add_mod (t.val + k) n
      have hmod : (t.val + k) % n < n := Nat.mod_lt _ (by omega)
      have hdiv_step : (t.val + k + 1) / n =
          (t.val + k) / n + if (t.val + k) % n = n - 1 then 1 else 0 := by
        split_ifs with heq
        · have hsum : t.val + k + 1 = n * ((t.val + k) / n + 1) := by
            rw [Nat.mul_add, mul_one]; omega
          rw [hsum, Nat.mul_div_right _ (by omega)]
        · have hsum : t.val + k + 1 = n * ((t.val + k) / n) + ((t.val + k) % n + 1) := by omega
          rw [hsum, Nat.mul_add_div (by omega),
            Nat.div_eq_of_lt (show (t.val + k) % n + 1 < n by omega), add_zero]
      rw [← Nat.add_assoc, hdiv_step]
      by_cases heq : (t.val + k) % n = n - 1
      · simp only [heq, ↓reduceIte, decide_true, Bool.true_xor]
        rcases Nat.mod_two_eq_zero_or_one ((t.val + k) / n) with hp | hp <;>
          simp [hp, Nat.add_mod]
      · simp only [heq, ↓reduceIte, decide_false, Bool.false_xor, add_zero]

theorem stdSignedCycle_pow_n (n : ℕ) (hn : 2 ≤ n) :
    stdSignedCycle n ^ n = ⟨1, fun _ ↦ true⟩ := by
  ext t
  · change ((stdSignedCycle n ^ n).perm t).val = t.val
    rw [(stdSignedCycle_pow_spec n hn n t).1, Nat.add_mod_right, Nat.mod_eq_of_lt t.isLt]
  · rw [(stdSignedCycle_pow_spec n hn n t).2,
      Nat.add_div_right _ (by omega), Nat.div_eq_of_lt t.isLt]
    simp

theorem stdSignedCycle_pow_two_mul_n (n : ℕ) (hn : 2 ≤ n) :
    stdSignedCycle n ^ (2 * n) = 1 := by
  rw [two_mul, pow_add, stdSignedCycle_pow_n n hn]
  ext k <;> simp

theorem stdSignedCycle_zpow_iff (n : ℕ) (hn : 2 ≤ n) (k : ℤ)
    (t₁ t₂ : Fin n) (s₁ s₂ : Bool) :
    ((stdSignedCycle n ^ k).perm t₁ = t₂ ∧ xor s₁ ((stdSignedCycle n ^ k).sign t₁) = s₂) ↔
      (k : ZMod (2 * n)) =
        ((t₂.val + if s₂ then n else 0 : ℕ) : ZMod (2 * n)) -
          ((t₁.val + if s₁ then n else 0 : ℕ) : ZMod (2 * n)) := by
  let pos : Fin n → Bool → ℕ := fun t s ↦ t.val + if s then n else 0
  have h2n : 0 < (2 * n : ℤ) := by omega
  have hpow2n : stdSignedCycle n ^ (2 * n : ℤ) = 1 := by
    change stdSignedCycle n ^ ((2 * n : ℕ) : ℤ) = 1
    rw [zpow_natCast, stdSignedCycle_pow_two_mul_n n hn]
  let r : ℕ := (k % (2 * n : ℤ)).toNat
  have hr_lt : r < 2 * n := by
    have h1 := Int.emod_nonneg k (by omega : (2 * n : ℤ) ≠ 0)
    have h2 := Int.emod_lt_of_pos k h2n
    omega
  have hr_eq : (r : ℤ) = k % (2 * n : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have hzpow : stdSignedCycle n ^ k = stdSignedCycle n ^ r := by
    conv_lhs => rw [← Int.mul_ediv_add_emod k (2 * n : ℤ)]
    rw [zpow_add, zpow_mul, hpow2n, one_zpow, one_mul, ← hr_eq, zpow_natCast]
  have hr_zmod : (k : ZMod (2 * n)) = (r : ZMod (2 * n)) := by
    have hcast : ((r : ℤ) : ZMod (2 * n)) = (k : ZMod (2 * n)) := by
      have hk_eq : k = (2 * n : ℤ) * (k / (2 * n : ℤ)) + (r : ℤ) := by
        rw [hr_eq]; exact (Int.mul_ediv_add_emod k (2 * n : ℤ)).symm
      calc ((r : ℤ) : ZMod (2 * n))
          = ((2 * n : ℕ) : ZMod (2 * n)) * ((k / (2 * n : ℤ)) : ZMod (2 * n)) +
              ((r : ℤ) : ZMod (2 * n)) := by simp
        _ = (k : ZMod (2 * n)) := by
            conv_rhs => rw [hk_eq]
            push_cast
            rfl
    simpa using hcast.symm
  rw [hzpow, hr_zmod]
  have hspec := stdSignedCycle_pow_spec n hn r t₁
  have hpos_val : pos ((stdSignedCycle n ^ r).perm t₁)
        (xor s₁ ((stdSignedCycle n ^ r).sign t₁)) = (pos t₁ s₁ + r) % (2 * n) := by
    simp only [pos]
    rw [hspec.1, hspec.2]
    set q := (t₁.val + r) / n
    set m := (t₁.val + r) % n
    have hdm : n * q + m = t₁.val + r := Nat.div_add_mod (t₁.val + r) n
    have hm : m < n := Nat.mod_lt _ (by omega)
    have hq_decomp : q = 2 * (q / 2) + q % 2 := (Nat.div_add_mod q 2).symm
    have hsum : (t₁.val + if s₁ then n else 0) + r =
        2 * n * (q / 2) + ((if s₁ then n else 0) + n * (q % 2) + m) := by
      have h1 : n * q = 2 * n * (q / 2) + n * (q % 2) := by
        calc n * q = n * (2 * (q / 2) + q % 2) := by rw [← hq_decomp]
        _ = 2 * n * (q / 2) + n * (q % 2) := by ring
      omega
    rw [hsum, Nat.add_comm (2 * n * (q / 2)), Nat.mul_comm (2 * n) (q / 2),
      Nat.add_mul_mod_self_right]
    rcases Nat.mod_two_eq_zero_or_one q with hq | hq <;> cases s₁ <;> simp only [hq]
    · simp [Nat.mod_eq_of_lt (by omega : m < 2 * n)]
    · simp [Nat.mod_eq_of_lt (by omega : n + m < 2 * n), add_comm]
    · simp [Nat.mod_eq_of_lt (by omega : n + m < 2 * n), add_comm]
    · simp only [Bool.true_xor, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        add_zero, mul_one]
      rw [show n + n + m = m + 2 * n * 1 by omega, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (by omega : m < 2 * n)]
  have hpos_inj :
      ((stdSignedCycle n ^ r).perm t₁ = t₂ ∧ xor s₁ ((stdSignedCycle n ^ r).sign t₁) = s₂) ↔
      pos ((stdSignedCycle n ^ r).perm t₁) (xor s₁ ((stdSignedCycle n ^ r).sign t₁)) =
        pos t₂ s₂ := by
    constructor
    · rintro ⟨hp, hs⟩; rw [hp, hs]
    · intro hp
      simp only [pos] at hp
      have hlt1 : ((stdSignedCycle n ^ r).perm t₁).val < n := Fin.isLt _
      have hlt2 := t₂.isLt
      have hs : xor s₁ ((stdSignedCycle n ^ r).sign t₁) = s₂ := by
        cases hsig : (stdSignedCycle n ^ r).sign t₁ <;> cases s₁ <;> cases s₂ <;>
          simp [hsig] at hp ⊢ <;> omega
      rw [hs] at hp
      exact ⟨Fin.ext (by omega), hs⟩
  rw [hpos_inj, hpos_val]
  have hp2 : pos t₂ s₂ < 2 * n := by simp only [pos]; split_ifs <;> omega
  rw [eq_sub_iff_add_eq', ← Nat.cast_add, ZMod.natCast_eq_natCast_iff]
  dsimp only [Nat.ModEq]
  rw [Nat.mod_eq_of_lt hp2]

theorem conj_stdSignedCycle_zpow_iff (n : ℕ) (hn : 2 ≤ n) (e : Fin n ≃ Fin n)
    (k : ℤ) (a₁ a₂ : Fin n) (s₁ s₂ : Bool) :
    ((conjSignedPerm e (stdSignedCycle n) ^ k).perm a₁ = a₂ ∧
        xor s₁ ((conjSignedPerm e (stdSignedCycle n) ^ k).sign a₁) = s₂) ↔
      (k : ZMod (2 * n)) =
        (((e.symm a₂).val + if s₂ then n else 0 : ℕ) : ZMod (2 * n)) -
          (((e.symm a₁).val + if s₁ then n else 0 : ℕ) : ZMod (2 * n)) := by
  rw [← map_zpow, ← stdSignedCycle_zpow_iff n hn k (e.symm a₁) (e.symm a₂) s₁ s₂]
  have hp : (conjSignedPerm e (stdSignedCycle n ^ k)).perm a₁ = a₂ ↔
      (stdSignedCycle n ^ k).perm (e.symm a₁) = e.symm a₂ := by
    change (e.permCongr (stdSignedCycle n ^ k).perm) a₁ = a₂ ↔ _
    rw [Equiv.permCongr_apply, ← Equiv.eq_symm_apply, eq_comm]
  have hs : (conjSignedPerm e (stdSignedCycle n ^ k)).sign a₁ =
      (stdSignedCycle n ^ k).sign (e.symm a₁) := rfl
  rw [hp, hs]

@[simp] theorem conjSignedPerm_perm {n : ℕ} (e : Fin n ≃ Fin n) (w : SignedPerm n) :
    (conjSignedPerm e w).perm = e.permCongr w.perm := rfl

@[simp] theorem conjSignedPerm_sign {n : ℕ} (e : Fin n ≃ Fin n) (w : SignedPerm n) (i : Fin n) :
    (conjSignedPerm e w).sign i = w.sign (e.symm i) := rfl

@[simp] theorem stdSignedCycle_perm (n : ℕ) : (stdSignedCycle n).perm = finRotate n := rfl

@[simp] theorem stdSignedCycle_sign (n : ℕ) (t : Fin n) :
    (stdSignedCycle n).sign t = decide (t.val = n - 1) := rfl

@[simp] theorem pairEmbed_perm_lt {n : ℕ} (p : SignedPerm n × SignedPerm n)
    {i : Fin (2 * n)} (hi : i.val < n) :
    (pairEmbed n p).perm i = leftIdx n (p.1.perm ⟨i.val, hi⟩) := by
  dsimp [pairEmbed]; simp [hi]

@[simp] theorem pairEmbed_perm_ge {n : ℕ} (p : SignedPerm n × SignedPerm n)
    {i : Fin (2 * n)} (hi : ¬ i.val < n) :
    (pairEmbed n p).perm i = rightIdx n (p.2.perm ⟨i.val - n, by omega⟩) := by
  dsimp [pairEmbed]; simp [hi]

@[simp] theorem pairEmbed_sign_lt {n : ℕ} (p : SignedPerm n × SignedPerm n)
    {i : Fin (2 * n)} (hi : i.val < n) :
    (pairEmbed n p).sign i = p.1.sign ⟨i.val, hi⟩ := by
  dsimp [pairEmbed]; simp [hi]

@[simp] theorem pairEmbed_sign_ge {n : ℕ} (p : SignedPerm n × SignedPerm n)
    {i : Fin (2 * n)} (hi : ¬ i.val < n) :
    (pairEmbed n p).sign i = p.2.sign ⟨i.val - n, by omega⟩ := by
  dsimp [pairEmbed]; simp [hi]

end SignedCycleTools

end Papers.arxiv_2606_23887

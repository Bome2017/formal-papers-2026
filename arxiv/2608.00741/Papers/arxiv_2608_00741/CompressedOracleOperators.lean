module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengshen Gao, Yongzhen Xu, Shenggen Zheng,
   Lvzhou Li, "Quantum Speedups for Testing Similar Means", arXiv:2608.00741,
   https://arxiv.org/abs/2608.00741. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_00741.CompressedOracleCore

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Global Compressed Oracle Operators `oracleY` and `oracleN`

This module constructs the global compressed query unitaries `oracleY` and `oracleN`, proves their
exact single-site coordinate action formulas (`oracleY_apply`, `oracleN_apply`), and proves the
exact average-acceptance identities (`norm_sq_acc_runCompressedY`, `norm_sq_acc_runCompressedN`)
relating compressed runs to `𝔼_𝒴[C.acceptProb]` and `𝔼_𝒩[C.acceptProb]`.
-/

public section

namespace Papers.arxiv_2608_00741

open Cslib.Quantum
open scoped BigOperators ComplexConjugate

private theorem ket_prod_eq {α β : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq (α × β)]
    (a : α) (b : β) :
    ket (a, b) = prodState (ket a) (ket b) := by
  ext ⟨x, y⟩
  by_cases hx : x = a <;> by_cases hy : y = b <;>
    simp [prodState_apply, ket_apply, Prod.mk.injEq, hx, hy]

/-! ### Global Compressed Oracles `oracleY` and `oracleN` and Exact Average Acceptance -/

/-- Effective `ZMod m` phase frequency for algorithm basis state `s`. -/
def effU {m L : ℕ} {W : Type*} (s : ((ZMod m × Bool) × Fin L) × OracleMode × W) : ZMod m :=
  match s.2.1 with
  | OracleMode.id => 0
  | OracleMode.fwd => s.1.1.1
  | OracleMode.inv => -s.1.1.1

/-- Effective `Bool` phase flag for algorithm basis state `s`. -/
def effV {m L : ℕ} {W : Type*} (s : ((ZMod m × Bool) × Fin L) × OracleMode × W) : Bool :=
  match s.2.1 with
  | OracleMode.id => false
  | OracleMode.fwd => s.1.1.2
  | OracleMode.inv => s.1.1.2

/-- Query index `z : Fin L` for algorithm basis state `s`. -/
def effZ {m L : ℕ} {W : Type*} (s : ((ZMod m × Bool) × Fin L) × OracleMode × W) : Fin L :=
  s.1.2

/-- Conditional site unitary for `𝒴`: `stdDecomp m` when `d = false`, identity when `d = true`. -/
noncomputable def siteUY (m : ℕ) [NeZero m] (d : Bool) :
    EuclideanSpace ℂ (Option (ZMod m)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Option (ZMod m)) :=
  if d then LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ (Option (ZMod m))) else stdDecomp m

theorem siteUY_true (m : ℕ) [NeZero m] :
    siteUY m true = LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ (Option (ZMod m))) := by rfl

theorem siteUY_false (m : ℕ) [NeZero m] : siteUY m false = stdDecomp m := by rfl

theorem siteUY_symm (m : ℕ) [NeZero m] (d : Bool) : (siteUY m d).symm = siteUY m d := by
  cases d
  · exact stdDecomp_symm m
  · rfl

theorem siteUY_herm (m : ℕ) [NeZero m] (d : Bool) (a b : Option (ZMod m)) :
    (siteUY m d (ket a)).ofLp b = star ((siteUY m d (ket b)).ofLp a) := by
  cases d
  · simpa [siteUY] using stdDecomp_herm m a b
  · by_cases h : a = b <;> simp [siteUY, ket_apply, h, eq_comm]

/-- Global compression unitary `compY` on `(Fin L → Option (ZMod m)) × (Fin L → Bool)`:
applies `walshHadamard` to the boolean register, then `tensorAll (siteUY m ∘ D_b)` to `D`. -/
noncomputable def compY (m L : ℕ) [NeZero m] :
    EuclideanSpace ℂ ((Fin L → Option (ZMod m)) × (Fin L → Bool)) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ ((Fin L → Option (ZMod m)) × (Fin L → Bool)) :=
  let eC := Equiv.prodComm (Fin L → Option (ZMod m)) (Fin L → Bool)
  let stage1 := tensorUnitary
    (LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ (Fin L → Option (ZMod m))))
    (walshHadamard (Fin L))
  let stage2 := (reindexUnitary eC).trans
    ((ctrlUnitary fun Db : Fin L → Bool ↦
        tensorAll (fun z ↦ siteUY m (Db z)) (fun z ↦ siteUY_symm m (Db z))
          (fun z ↦ siteUY_herm m (Db z))).trans
      (reindexUnitary eC.symm))
  stage1.trans stage2

/-- Global compression unitary `compN` on `(Fin L → Option (ZMod m)) × (ZMod m → Bool)`:
applies `tensorAll (fun _ ↦ stdDecomp m)` to `D` and `walshHadamard` to `x`. -/
noncomputable def compN (m L : ℕ) [NeZero m] :
    EuclideanSpace ℂ ((Fin L → Option (ZMod m)) × (ZMod m → Bool)) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ ((Fin L → Option (ZMod m)) × (ZMod m → Bool)) :=
  tensorUnitary
    (tensorAll (fun _ : Fin L ↦ stdDecomp m) (fun _ ↦ stdDecomp_symm m)
      (fun _ ↦ stdDecomp_herm m))
    (walshHadamard (ZMod m))

/-- Uncompressed diagonal phase-call unitary on `HAlg × DbY`. -/
noncomputable def uncompOracleY {m L : ℕ} [NeZero m] {W : Type*} [Fintype W] :
    EuclideanSpace ℂ ((((ZMod m × Bool) × Fin L) × OracleMode × W) ×
        ((Fin L → Option (ZMod m)) × (Fin L → Bool))) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ ((((ZMod m × Bool) × Fin L) × OracleMode × W) ×
        ((Fin L → Option (ZMod m)) × (Fin L → Bool))) where
  toFun ψ := WithLp.toLp 2 fun ⟨s, D, b⟩ ↦
    (match D (effZ s) with
     | none => 1
     | some y => zmodChar m (effU s) y * (if effV s && b (effZ s) then (-1 : ℂ) else 1)) *
      ψ.ofLp (s, D, b)
  map_add' ψ₁ ψ₂ := by ext ⟨s, D, b⟩; simp [mul_add]
  map_smul' c ψ := by ext ⟨s, D, b⟩; simp; ring
  invFun ψ := WithLp.toLp 2 fun ⟨s, D, b⟩ ↦
    (match D (effZ s) with
     | none => 1
     | some y => zmodChar m (-(effU s)) y * (if effV s && b (effZ s) then (-1 : ℂ) else 1)) *
      ψ.ofLp (s, D, b)
  left_inv ψ := by
    ext ⟨s, D, b⟩
    change _ * (_ * ψ.ofLp (s, D, b)) = ψ.ofLp (s, D, b)
    cases hDz : D (effZ s) with
    | none => simp
    | some y =>
      have hch : zmodChar m (-(effU s)) y * zmodChar m (effU s) y = 1 := by
        rw [mul_comm, zmodChar_neg_left, Complex.star_def, Complex.mul_conj', zmodChar_norm]; simp
      have hb : (if effV s && b (effZ s) then (-1 : ℂ) else 1) ^ 2 = 1 := by
        cases effV s <;> cases b (effZ s) <;> norm_num
      linear_combination ψ.ofLp (s, D, b) * (if effV s && b (effZ s) then (-1 : ℂ) else 1) ^ 2 *
          hch + ψ.ofLp (s, D, b) * hb
  right_inv ψ := by
    ext ⟨s, D, b⟩
    change _ * (_ * ψ.ofLp (s, D, b)) = ψ.ofLp (s, D, b)
    cases hDz : D (effZ s) with
    | none => simp
    | some y =>
      have hch : zmodChar m (effU s) y * zmodChar m (-(effU s)) y = 1 := by
        rw [zmodChar_neg_left, Complex.star_def, Complex.mul_conj', zmodChar_norm]; simp
      have hb : (if effV s && b (effZ s) then (-1 : ℂ) else 1) ^ 2 = 1 := by
        cases effV s <;> cases b (effZ s) <;> norm_num
      linear_combination ψ.ofLp (s, D, b) * (if effV s && b (effZ s) then (-1 : ℂ) else 1) ^ 2 *
          hch + ψ.ofLp (s, D, b) * hb
  norm_map' ψ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl fun ⟨s, D, b⟩ _ ↦ ?_
    change ‖_ * ψ.ofLp (s, D, b)‖ ^ 2 = _
    cases D (effZ s) with
    | none => simp
    | some y =>
      have hb : ‖if effV s && b (effZ s) then (-1 : ℂ) else 1‖ = 1 := by
        cases effV s <;> cases b (effZ s) <;> simp
      rw [norm_mul, norm_mul, zmodChar_norm, hb, one_mul, one_mul]

/-- Uncompressed diagonal phase-call unitary on `HAlg × DbN`. -/
noncomputable def uncompOracleN {m L : ℕ} [NeZero m] {W : Type*} [Fintype W] :
    EuclideanSpace ℂ ((((ZMod m × Bool) × Fin L) × OracleMode × W) ×
        ((Fin L → Option (ZMod m)) × (ZMod m → Bool))) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ ((((ZMod m × Bool) × Fin L) × OracleMode × W) ×
        ((Fin L → Option (ZMod m)) × (ZMod m → Bool))) where
  toFun ψ := WithLp.toLp 2 fun ⟨s, D, x⟩ ↦
    (match D (effZ s) with
     | none => 1
     | some y => zmodChar m (effU s) y * (if effV s && x y then (-1 : ℂ) else 1)) *
      ψ.ofLp (s, D, x)
  map_add' ψ₁ ψ₂ := by ext ⟨s, D, x⟩; simp [mul_add]
  map_smul' c ψ := by ext ⟨s, D, x⟩; simp; ring
  invFun ψ := WithLp.toLp 2 fun ⟨s, D, x⟩ ↦
    (match D (effZ s) with
     | none => 1
     | some y => zmodChar m (-(effU s)) y * (if effV s && x y then (-1 : ℂ) else 1)) *
      ψ.ofLp (s, D, x)
  left_inv ψ := by
    ext ⟨s, D, x⟩
    change _ * (_ * ψ.ofLp (s, D, x)) = ψ.ofLp (s, D, x)
    cases hDz : D (effZ s) with
    | none => simp
    | some y =>
      have hch : zmodChar m (-(effU s)) y * zmodChar m (effU s) y = 1 := by
        rw [mul_comm, zmodChar_neg_left, Complex.star_def, Complex.mul_conj', zmodChar_norm]; simp
      have hb : (if effV s && x y then (-1 : ℂ) else 1) ^ 2 = 1 := by
        cases effV s <;> cases x y <;> norm_num
      linear_combination ψ.ofLp (s, D, x) * (if effV s && x y then (-1 : ℂ) else 1) ^ 2 * hch +
        ψ.ofLp (s, D, x) * hb
  right_inv ψ := by
    ext ⟨s, D, x⟩
    change _ * (_ * ψ.ofLp (s, D, x)) = ψ.ofLp (s, D, x)
    cases hDz : D (effZ s) with
    | none => simp
    | some y =>
      have hch : zmodChar m (effU s) y * zmodChar m (-(effU s)) y = 1 := by
        rw [zmodChar_neg_left, Complex.star_def, Complex.mul_conj', zmodChar_norm]; simp
      have hb : (if effV s && x y then (-1 : ℂ) else 1) ^ 2 = 1 := by
        cases effV s <;> cases x y <;> norm_num
      linear_combination ψ.ofLp (s, D, x) * (if effV s && x y then (-1 : ℂ) else 1) ^ 2 * hch +
        ψ.ofLp (s, D, x) * hb
  norm_map' ψ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl fun ⟨s, D, x⟩ _ ↦ ?_
    change ‖_ * ψ.ofLp (s, D, x)‖ ^ 2 = _
    cases D (effZ s) with
    | none => simp
    | some y =>
      have hb : ‖if effV s && x y then (-1 : ℂ) else 1‖ = 1 := by
        cases effV s <;> cases x y <;> simp
      rw [norm_mul, norm_mul, zmodChar_norm, hb, one_mul, one_mul]

/-- Compressed query unitary `oracleY` for the YES distribution `𝒴`. -/
noncomputable def oracleY {m L : ℕ} [NeZero m] {W : Type*} [Fintype W] :
    EuclideanSpace ℂ ((((ZMod m × Bool) × Fin L) × OracleMode × W) ×
        ((Fin L → Option (ZMod m)) × (Fin L → Bool))) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ ((((ZMod m × Bool) × Fin L) × OracleMode × W) ×
        ((Fin L → Option (ZMod m)) × (Fin L → Bool))) :=
  let Cext := tensorUnitary
    (LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ (((ZMod m × Bool) × Fin L) × OracleMode × W)))
    (compY m L)
  Cext.symm.trans (uncompOracleY.trans Cext)

/-- Compressed query unitary `oracleN` for the NO distribution `𝒩`. -/
noncomputable def oracleN {m L : ℕ} [NeZero m] {W : Type*} [Fintype W] :
    EuclideanSpace ℂ ((((ZMod m × Bool) × Fin L) × OracleMode × W) ×
        ((Fin L → Option (ZMod m)) × (ZMod m → Bool))) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ ((((ZMod m × Bool) × Fin L) × OracleMode × W) ×
        ((Fin L → Option (ZMod m)) × (ZMod m → Bool))) :=
  let Cext := tensorUnitary
    (LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ (((ZMod m × Bool) × Fin L) × OracleMode × W)))
    (compN m L)
  Cext.symm.trans (uncompOracleN.trans Cext)

/-- Exact local coordinate formula for `oracleY` on any state `ψ`: acts purely on `(D z, Db z)`
at `z = effZ s`. -/
theorem oracleY_apply {m L : ℕ} [NeZero m] {W : Type*} [Fintype W]
    (ψ : EuclideanSpace ℂ ((((ZMod m × Bool) × Fin L) × OracleMode × W) ×
      ((Fin L → Option (ZMod m)) × (Fin L → Bool))))
    (s : ((ZMod m × Bool) × Fin L) × OracleMode × W)
    (D : Fin L → Option (ZMod m)) (Db : Fin L → Bool) :
    (oracleY ψ).ofLp (s, D, Db) =
      let z := effZ s
      let u := effU s
      let v := effV s
      let Db' := if v then Function.update Db z (!Db z) else Db
      -- `none` entry stays at `Db` (no bit flip when `D z = none`); `some y` flips `Db z` when `v`!
      ∑ a : Option (ZMod m),
        ((siteUY m (Db z) (ket none)).ofLp (D z) * (siteUY m (Db z) (ket a)).ofLp none *
          ψ.ofLp (s, Function.update D z a, Db) +
         (∑ y : ZMod m, (siteUY m (Db z) (ket (some y))).ofLp (D z) * zmodChar m u y *
            (siteUY m (Db' z) (ket a)).ofLp (some y)) *
          ψ.ofLp (s, Function.update D z a, Db')) := by
  classical
  -- Unpack `oracleY = Cext.symm.trans (uncompOracleY.trans Cext)` on slice `s`
  let z := effZ s
  let u := effU s
  let v := effV s
  let Db' : Fin L → Bool := if v then Function.update Db z (!Db z) else Db
  let ψs : EuclideanSpace ℂ ((Fin L → Option (ZMod m)) × (Fin L → Bool)) := condState s ψ
  have hslice : ∀ φ : EuclideanSpace ℂ ((((ZMod m × Bool) × Fin L) × OracleMode × W) ×
      ((Fin L → Option (ZMod m)) × (Fin L → Bool))),
      ∀ (V : EuclideanSpace ℂ ((Fin L → Option (ZMod m)) × (Fin L → Bool)) ≃ₗᵢ[ℂ] _),
      condState s (tensorUnitary (LinearIsometryEquiv.refl ℂ _) V φ) = V (condState s φ) := by
    intro φ V
    ext p
    rw [condState_apply]
    conv_lhs => rw [← sum_smul_ket φ]
    simp only [map_sum, map_smul, ofLp_sum, ofLp_smul]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single s]
    · simp_rw [ket_prod_eq, tensorUnitary_prodState, LinearIsometryEquiv.coe_refl, id_eq,
        prodState_apply, ket_apply, ite_true, one_mul]
      have hv : V (condState s φ) = ∑ q, φ.ofLp (s, q) • V (ket q) := by
        conv_lhs => rw [← sum_smul_ket (condState s φ)]
        simp only [map_sum, map_smul, condState_apply]
      rw [hv, ofLp_sum]
      refine Finset.sum_congr rfl fun q _ ↦ by rw [ofLp_smul]
    · intro s' _ hs'
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      rw [ket_prod_eq, tensorUnitary_prodState, LinearIsometryEquiv.coe_refl, id_eq,
        prodState_apply, ket_apply]
      simp [hs'.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hcompY_apply : ∀ φ (D₀ : Fin L → Option (ZMod m)) (d₀ : Fin L → Bool),
      (compY m L φ).ofLp (D₀, d₀) =
        (tensorAll (fun i ↦ siteUY m (d₀ i)) (fun i ↦ siteUY_symm m (d₀ i))
          (fun i ↦ siteUY_herm m (d₀ i))
          (WithLp.toLp 2 fun D₁ ↦ (walshHadamard (Fin L)
            (WithLp.toLp 2 fun b ↦ φ.ofLp (D₁, b))).ofLp d₀)).ofLp D₀ := by
    intro φ D₀ d₀
    -- Evaluate `stage2 (stage1 φ)` directly on basis expansion
    let T (d : Fin L → Bool) := tensorAll (fun i ↦ siteUY m (d i)) (fun i ↦ siteUY_symm m (d i))
      (fun i ↦ siteUY_herm m (d i))
    have hbasis : ∀ (D₁ : Fin L → Option (ZMod m)) (b₁ : Fin L → Bool),
        (compY m L (ket (D₁, b₁))).ofLp (D₀, d₀) =
          (T d₀ (ket D₁)).ofLp D₀ * (walshHadamard (Fin L) (ket b₁)).ofLp d₀ := by
      intro D₁ b₁
      simp only [compY, LinearIsometryEquiv.trans_apply, ket_prod_eq, tensorUnitary_prodState,
        LinearIsometryEquiv.coe_refl, id_eq]
      have hre : reindexUnitary (Equiv.prodComm (Fin L → Option (ZMod m)) (Fin L → Bool))
          (prodState (ket D₁) (walshHadamard (Fin L) (ket b₁))) =
          prodState (walshHadamard (Fin L) (ket b₁)) (ket D₁) := by
        ext ⟨d', D'⟩; simp [reindexUnitary_apply, prodState_apply, mul_comm]
      rw [hre]
      conv_lhs =>
        arg 1; arg 2; arg 2; arg 1; rw [← sum_smul_ket (walshHadamard (Fin L) (ket b₁))]
      rw [prodState_sum_left, map_sum, map_sum, ofLp_sum]
      simp_rw [prodState_smul_left, map_smul, ctrlUnitary_prodState_ket]
      rw [Finset.sum_eq_single d₀]
      · simp [reindexUnitary_apply, prodState_apply, ket_apply, T, mul_comm]
      · intro d' _ hd'; simp [reindexUnitary_apply, prodState_apply, ket_apply, hd'.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    conv_lhs => rw [← sum_smul_ket φ]
    simp only [map_sum, map_smul, ofLp_sum, ofLp_smul]
    rw [Fintype.sum_prod_type]
    simp_rw [hbasis]
    rw [tensorAll_apply]
    refine Finset.sum_congr rfl fun D₁ _ ↦ ?_
    have hT : (T d₀ (ket D₁)).ofLp D₀ = ∏ i, (siteUY m (d₀ i) (ket (D₁ i))).ofLp (D₀ i) := by
      rw [tensorAll_apply, Finset.sum_eq_single D₁]
      · simp [ket_apply]
      · intro D' _ hne; simp [ket_apply, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hW : (walshHadamard (Fin L) (WithLp.toLp 2 fun b ↦ φ.ofLp (D₁, b))).ofLp d₀ =
        ∑ b₁, φ.ofLp (D₁, b₁) * (walshHadamard (Fin L) (ket b₁)).ofLp d₀ := by
      have hexp : (WithLp.toLp 2 fun b ↦ φ.ofLp (D₁, b)) =
          ∑ b₁, φ.ofLp (D₁, b₁) • ket b₁ := (sum_smul_ket _).symm
      rw [hexp, map_sum, ofLp_sum]
      refine Finset.sum_congr rfl fun b₁ _ ↦ by rw [map_smul, ofLp_smul]
    rw [hT, hW, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b₁ _ ↦ by ring
  have hcompY_symm_apply : ∀ φ (D₁ : Fin L → Option (ZMod m)) (b₁ : Fin L → Bool),
      ((compY m L).symm φ).ofLp (D₁, b₁) =
        (walshHadamard (Fin L) (WithLp.toLp 2 fun d₀ ↦
          (tensorAll (fun i ↦ siteUY m (d₀ i)) (fun i ↦ siteUY_symm m (d₀ i))
            (fun i ↦ siteUY_herm m (d₀ i))
            (WithLp.toLp 2 fun D₀ ↦ φ.ofLp (D₀, d₀))).ofLp D₁)).ofLp b₁ := by
    intro φ D₁ b₁
    set rhs : EuclideanSpace ℂ ((Fin L → Option (ZMod m)) × (Fin L → Bool)) :=
      WithLp.toLp 2 fun ⟨D', b'⟩ ↦
        (walshHadamard (Fin L) (WithLp.toLp 2 fun d₀ ↦
          (tensorAll (fun i ↦ siteUY m (d₀ i)) (fun i ↦ siteUY_symm m (d₀ i))
            (fun i ↦ siteUY_herm m (d₀ i))
            (WithLp.toLp 2 fun D₀ ↦ φ.ofLp (D₀, d₀))).ofLp D')).ofLp b'
    have hcomp_rhs : compY m L rhs = φ := by
      ext ⟨D₀, d₀⟩
      rw [hcompY_apply]
      have hmid : (WithLp.toLp 2 fun D' ↦
            (walshHadamard (Fin L) (WithLp.toLp 2 fun b' ↦ rhs.ofLp (D', b'))).ofLp d₀) =
          tensorAll (fun i ↦ siteUY m (d₀ i)) (fun i ↦ siteUY_symm m (d₀ i))
            (fun i ↦ siteUY_herm m (d₀ i)) (WithLp.toLp 2 fun D' ↦ φ.ofLp (D', d₀)) := by
        ext D'
        have hW2 := walshHadamard_invol (Fin L) (WithLp.toLp 2 fun d' ↦
          (tensorAll (fun i ↦ siteUY m (d' i)) (fun i ↦ siteUY_symm m (d' i))
            (fun i ↦ siteUY_herm m (d' i))
            (WithLp.toLp 2 fun D'' ↦ φ.ofLp (D'', d'))).ofLp D')
        exact congrArg (fun ξ : EuclideanSpace ℂ (Fin L → Bool) ↦ ξ.ofLp d₀) hW2
      rw [hmid]
      have hT2 := tensorAll_invol (fun i ↦ siteUY m (d₀ i)) (fun i ↦ siteUY_symm m (d₀ i))
        (fun i ↦ siteUY_herm m (d₀ i)) (WithLp.toLp 2 fun D' ↦ φ.ofLp (D', d₀))
      exact congrArg (fun ξ : EuclideanSpace ℂ (Fin L → Option (ZMod m)) ↦ ξ.ofLp D₀) hT2
    have heq : (compY m L).symm φ = rhs := by
      rw [← hcomp_rhs, LinearIsometryEquiv.symm_apply_apply]
    exact congrArg (fun ξ : EuclideanSpace ℂ _ ↦ ξ.ofLp (D₁, b₁)) heq
  -- Now evaluate `(oracleY ψ).ofLp (s, D, Db)` via `hslice`, `hcompY_apply`, `hcompY_symm_apply`!
  have hinner_eq : (oracleY ψ).ofLp (s, D, Db) =
      (compY m L (WithLp.toLp 2 fun ⟨D₁, b₁⟩ ↦
        (match D₁ z with
         | none => 1
         | some y => zmodChar m u y * (if v && b₁ z then (-1 : ℂ) else 1)) *
          ((compY m L).symm ψs).ofLp (D₁, b₁))).ofLp (D, Db) := by
    have h1 : condState s (oracleY ψ) =
        compY m L (condState s (uncompOracleY
          (tensorUnitary (LinearIsometryEquiv.refl ℂ _) (compY m L).symm ψ))) := by
      simp only [oracleY, LinearIsometryEquiv.trans_apply]
      have hsym : (tensorUnitary
            (LinearIsometryEquiv.refl ℂ
              (EuclideanSpace ℂ (((ZMod m × Bool) × Fin L) × OracleMode × W)))
            (compY m L)).symm =
          tensorUnitary
            (LinearIsometryEquiv.refl ℂ
              (EuclideanSpace ℂ (((ZMod m × Bool) × Fin L) × OracleMode × W)))
            (compY m L).symm := by
        ext φ p
        refine congrArg (fun ξ : EuclideanSpace ℂ _ ↦ ξ.ofLp p) ?_
        have hc : tensorUnitary
              (LinearIsometryEquiv.refl ℂ
                (EuclideanSpace ℂ (((ZMod m × Bool) × Fin L) × OracleMode × W)))
              (compY m L)
            (tensorUnitary
              (LinearIsometryEquiv.refl ℂ
                (EuclideanSpace ℂ (((ZMod m × Bool) × Fin L) × OracleMode × W)))
              (compY m L).symm φ) = φ := by
          conv_lhs => rw [← sum_smul_ket φ]
          conv_rhs => rw [← sum_smul_ket φ]
          simp only [map_sum, map_smul]
          refine Finset.sum_congr rfl fun ⟨a, b⟩ _ ↦ by
            rw [ket_prod_eq, tensorUnitary_prodState, tensorUnitary_prodState]; simp
        have := congrArg (tensorUnitary
          (LinearIsometryEquiv.refl ℂ
            (EuclideanSpace ℂ (((ZMod m × Bool) × Fin L) × OracleMode × W)))
          (compY m L)).symm hc
        simpa using this.symm
      rw [hslice, hsym]
    rw [← condState_apply s (oracleY ψ) (D, Db), h1]
    refine congrArg (fun ξ : EuclideanSpace ℂ _ ↦ (compY m L ξ).ofLp (D, Db)) ?_
    ext ⟨D₁, b₁⟩
    rw [condState_apply]
    change (match D₁ z with
      | none => 1
      | some y => zmodChar m u y * (if v && b₁ z then (-1 : ℂ) else 1)) *
        (tensorUnitary (LinearIsometryEquiv.refl ℂ _) (compY m L).symm ψ).ofLp (s, D₁, b₁) = _
    congr 1
    rw [← condState_apply s _ (D₁, b₁), hslice]
  rw [hinner_eq, hcompY_apply]
  -- Evaluate the inner Walsh–Hadamard on `b₁` for each `D₁`!
  have hmid : (WithLp.toLp 2 fun D₁ ↦
        (walshHadamard (Fin L) (WithLp.toLp 2 fun b₁ ↦
          (match D₁ z with
           | none => 1
           | some y => zmodChar m u y * (if v && b₁ z then (-1 : ℂ) else 1)) *
            ((compY m L).symm ψs).ofLp (D₁, b₁))).ofLp Db) =
      (WithLp.toLp 2 fun D₁ ↦
        (if D₁ z = none then (1 : ℂ) else 0) *
          (tensorAll (fun i ↦ siteUY m (Db i)) (fun i ↦ siteUY_symm m (Db i))
            (fun i ↦ siteUY_herm m (Db i)) (WithLp.toLp 2 fun D₀ ↦ ψs.ofLp (D₀, Db))).ofLp D₁) +
      (WithLp.toLp 2 fun D₁ ↦
        (match D₁ z with | none => (0 : ℂ) | some y => zmodChar m u y) *
          (tensorAll (fun i ↦ siteUY m (Db' i)) (fun i ↦ siteUY_symm m (Db' i))
            (fun i ↦ siteUY_herm m (Db' i))
            (WithLp.toLp 2 fun D₀ ↦ ψs.ofLp (D₀, Db'))).ofLp D₁) := by
    ext D₁
    simp only [PiLp.add_apply]
    have hsub : ∀ b₁, ((compY m L).symm ψs).ofLp (D₁, b₁) =
        (walshHadamard (Fin L) (WithLp.toLp 2 fun d₀ ↦
          (tensorAll (fun i ↦ siteUY m (d₀ i)) (fun i ↦ siteUY_symm m (d₀ i))
            (fun i ↦ siteUY_herm m (d₀ i))
            (WithLp.toLp 2 fun D₀ ↦ ψs.ofLp (D₀, d₀))).ofLp D₁)).ofLp b₁ :=
      fun b₁ ↦ hcompY_symm_apply ψs D₁ b₁
    simp_rw [hsub]
    cases hDz : D₁ z with
    | none =>
      simp only [one_mul, ite_true, zero_mul, add_zero]
      have hW2 := walshHadamard_invol (Fin L) (WithLp.toLp 2 fun d₀ ↦
        (tensorAll (fun i ↦ siteUY m (d₀ i)) (fun i ↦ siteUY_symm m (d₀ i))
          (fun i ↦ siteUY_herm m (d₀ i)) (WithLp.toLp 2 fun D₀ ↦ ψs.ofLp (D₀, d₀))).ofLp D₁)
      exact congrArg (fun ξ : EuclideanSpace ℂ (Fin L → Bool) ↦ ξ.ofLp Db) hW2
    | some y =>
      simp only [reduceCtorEq, ite_false, zero_mul, zero_add]
      have hsmul : (WithLp.toLp 2 fun b₁ ↦ zmodChar m u y * (if v && b₁ z then (-1 : ℂ) else 1) *
            (walshHadamard (Fin L) (WithLp.toLp 2 fun d₀ ↦
              (tensorAll (fun i ↦ siteUY m (d₀ i)) (fun i ↦ siteUY_symm m (d₀ i))
                (fun i ↦ siteUY_herm m (d₀ i))
                (WithLp.toLp 2 fun D₀ ↦ ψs.ofLp (D₀, d₀))).ofLp D₁)).ofLp b₁) =
          zmodChar m u y • (WithLp.toLp 2 fun b₁ ↦ (if v && b₁ z then (-1 : ℂ) else 1) *
            (walshHadamard (Fin L) (WithLp.toLp 2 fun d₀ ↦
              (tensorAll (fun i ↦ siteUY m (d₀ i)) (fun i ↦ siteUY_symm m (d₀ i))
                (fun i ↦ siteUY_herm m (d₀ i))
                (WithLp.toLp 2 fun D₀ ↦ ψs.ofLp (D₀, d₀))).ofLp D₁)).ofLp b₁) := by
        ext b₁; simp
      rw [hsmul, map_smul, PiLp.smul_apply, smul_eq_mul, walshHadamard_phase_conj z v]
  rw [hmid, map_add, PiLp.add_apply]
  have hagree : ∀ i : Fin L, i ≠ z → siteUY m (Db i) = siteUY m (Db' i) := fun i hi ↦ by
    dsimp [Db']; split_ifs <;> simp [Function.update_of_ne hi]
  rw [tensorAll_single_site_conj (f := fun c : Option (ZMod m) ↦ if c = none then (1 : ℂ) else 0)
      _ _ _ _ _ _ z (fun _ _ ↦ rfl),
    tensorAll_single_site_conj
      (f := fun c : Option (ZMod m) ↦ match c with | none => 0 | some y => zmodChar m u y)
      _ _ _ _ _ _ z hagree,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have h1 : ∑ c : Option (ZMod m),
        (siteUY m (Db z) (ket c)).ofLp (D z) * (if c = none then (1 : ℂ) else 0) *
          (siteUY m (Db z) (ket a)).ofLp c =
      (siteUY m (Db z) (ket none)).ofLp (D z) * (siteUY m (Db z) (ket a)).ofLp none := by
    rw [Finset.sum_eq_single none]
    · simp
    · intro c _ hc; simp [hc]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h2 : ∑ c : Option (ZMod m),
        (siteUY m (Db z) (ket c)).ofLp (D z) *
          (match c with | none => (0 : ℂ) | some y => zmodChar m u y) *
          (siteUY m (Db' z) (ket a)).ofLp c =
      ∑ y : ZMod m, (siteUY m (Db z) (ket (some y))).ofLp (D z) * zmodChar m u y *
        (siteUY m (Db' z) (ket a)).ofLp (some y) := by
    rw [Fintype.sum_option]; simp
  rw [h1, h2]
  simp only [ψs, condState_apply]; rfl

/-- Exact local coordinate formula for `oracleN` on any state `ψ`: acts purely on `D z` (via
`stdDecomp m`) and flips `Dx` at `y` when `D z = some y` and `v = true`. -/
theorem oracleN_apply {m L : ℕ} [NeZero m] {W : Type*} [Fintype W]
    (ψ : EuclideanSpace ℂ ((((ZMod m × Bool) × Fin L) × OracleMode × W) ×
      ((Fin L → Option (ZMod m)) × (ZMod m → Bool))))
    (s : ((ZMod m × Bool) × Fin L) × OracleMode × W)
    (D : Fin L → Option (ZMod m)) (Dx : ZMod m → Bool) :
    (oracleN ψ).ofLp (s, D, Dx) =
      let z := effZ s
      let u := effU s
      let v := effV s
      ∑ a : Option (ZMod m),
        ((stdDecomp m (ket none)).ofLp (D z) * (stdDecomp m (ket a)).ofLp none *
          ψ.ofLp (s, Function.update D z a, Dx) +
         ∑ y : ZMod m,
          (stdDecomp m (ket (some y))).ofLp (D z) * zmodChar m u y *
            (stdDecomp m (ket a)).ofLp (some y) *
            ψ.ofLp (s, Function.update D z a, if v then Function.update Dx y (!Dx y) else Dx)) := by
  classical
  let z := effZ s
  let u := effU s
  let v := effV s
  let ψs : EuclideanSpace ℂ ((Fin L → Option (ZMod m)) × (ZMod m → Bool)) := condState s ψ
  let TD := tensorAll (fun _ : Fin L ↦ stdDecomp m) (fun _ ↦ stdDecomp_symm m)
    (fun _ ↦ stdDecomp_herm m)
  have hslice : ∀ φ : EuclideanSpace ℂ ((((ZMod m × Bool) × Fin L) × OracleMode × W) ×
      ((Fin L → Option (ZMod m)) × (ZMod m → Bool))),
      ∀ (V : EuclideanSpace ℂ ((Fin L → Option (ZMod m)) × (ZMod m → Bool)) ≃ₗᵢ[ℂ] _),
      condState s (tensorUnitary (LinearIsometryEquiv.refl ℂ _) V φ) = V (condState s φ) := by
    intro φ V
    ext p; rw [condState_apply]
    conv_lhs => rw [← sum_smul_ket φ]
    simp only [map_sum, map_smul, ofLp_sum, ofLp_smul]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single s]
    · simp_rw [ket_prod_eq, tensorUnitary_prodState, LinearIsometryEquiv.coe_refl, id_eq,
        prodState_apply, ket_apply, ite_true, one_mul]
      have hv : V (condState s φ) = ∑ q, φ.ofLp (s, q) • V (ket q) := by
        conv_lhs => rw [← sum_smul_ket (condState s φ)]
        simp only [map_sum, map_smul, condState_apply]
      rw [hv, ofLp_sum]
      refine Finset.sum_congr rfl fun q _ ↦ by rw [ofLp_smul]
    · intro s' _ hs'
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      rw [ket_prod_eq, tensorUnitary_prodState, LinearIsometryEquiv.coe_refl, id_eq,
        prodState_apply, ket_apply]; simp [hs'.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hcompN_symm : (compN m L).symm = compN m L := by
    ext φ p
    refine congrArg (fun ξ : EuclideanSpace ℂ _ ↦ ξ.ofLp p) ?_
    have hc : compN m L (compN m L φ) = φ := by
      conv_lhs => rw [← sum_smul_ket φ]
      conv_rhs => rw [← sum_smul_ket φ]
      simp only [map_sum, map_smul]
      refine Finset.sum_congr rfl fun ⟨a, b⟩ _ ↦ by
        rw [ket_prod_eq, compN, tensorUnitary_prodState, tensorUnitary_prodState]
        have h1 : TD (TD (ket a)) = ket a := tensorAll_invol _ _ _ (ket a)
        have h2 : walshHadamard (ZMod m) (walshHadamard (ZMod m) (ket b)) = ket b :=
          walshHadamard_invol (ZMod m) (ket b)
        dsimp only [TD] at h1
        rw [h1, h2]
    have := congrArg (compN m L).symm hc
    simpa using this.symm
  have hcompN_apply : ∀ φ (D₀ : Fin L → Option (ZMod m)) (d₀ : ZMod m → Bool),
      (compN m L φ).ofLp (D₀, d₀) =
        (TD (WithLp.toLp 2 fun D₁ ↦
          (walshHadamard (ZMod m) (WithLp.toLp 2 fun x ↦ φ.ofLp (D₁, x))).ofLp d₀)).ofLp D₀ := by
    intro φ D₀ d₀
    have hbasis : ∀ (D₁ : Fin L → Option (ZMod m)) (x₁ : ZMod m → Bool),
        (compN m L (ket (D₁, x₁))).ofLp (D₀, d₀) =
          (TD (ket D₁)).ofLp D₀ * (walshHadamard (ZMod m) (ket x₁)).ofLp d₀ := by
      intro D₁ x₁
      rw [ket_prod_eq, compN, tensorUnitary_prodState, prodState_apply]
    conv_lhs => rw [← sum_smul_ket φ]
    simp only [map_sum, map_smul, ofLp_sum, ofLp_smul]
    rw [Fintype.sum_prod_type]
    simp_rw [hbasis]
    dsimp only [TD]
    rw [tensorAll_apply]
    refine Finset.sum_congr rfl fun D₁ _ ↦ ?_
    have hT : (TD (ket D₁)).ofLp D₀ = ∏ i, (stdDecomp m (ket (D₁ i))).ofLp (D₀ i) := by
      dsimp only [TD]
      rw [tensorAll_apply, Finset.sum_eq_single D₁]
      · simp [ket_apply]
      · intro D' _ hne; simp [ket_apply, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hW : (walshHadamard (ZMod m) (WithLp.toLp 2 fun x ↦ φ.ofLp (D₁, x))).ofLp d₀ =
        ∑ x₁, φ.ofLp (D₁, x₁) * (walshHadamard (ZMod m) (ket x₁)).ofLp d₀ := by
      have hexp : (WithLp.toLp 2 fun x ↦ φ.ofLp (D₁, x)) =
          ∑ x₁, φ.ofLp (D₁, x₁) • ket x₁ := (sum_smul_ket _).symm
      rw [hexp, map_sum, ofLp_sum]
      refine Finset.sum_congr rfl fun x₁ _ ↦ by rw [map_smul, ofLp_smul]
    rw [hT, hW, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₁ _ ↦ by ring
  have hcompN_apply' : ∀ φ (D₁ : Fin L → Option (ZMod m)) (x₁ : ZMod m → Bool),
      (compN m L φ).ofLp (D₁, x₁) =
        (walshHadamard (ZMod m) (WithLp.toLp 2 fun d₀ ↦
          (TD (WithLp.toLp 2 fun D₀ ↦ φ.ofLp (D₀, d₀))).ofLp D₁)).ofLp x₁ := by
    intro φ D₁ x₁
    rw [hcompN_apply]
    dsimp only [TD]
    rw [tensorAll_apply, walshHadamard_apply]
    simp_rw [walshHadamard_apply, tensorAll_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d₀ _ ↦ Finset.sum_congr rfl fun D₀ _ ↦ by ring
  have hinner_eq : (oracleN ψ).ofLp (s, D, Dx) =
      (compN m L (WithLp.toLp 2 fun ⟨D₁, x₁⟩ ↦
        (match D₁ z with
         | none => 1
         | some y => zmodChar m u y * (if v && x₁ y then (-1 : ℂ) else 1)) *
          (compN m L ψs).ofLp (D₁, x₁))).ofLp (D, Dx) := by
    have h1 : condState s (oracleN ψ) =
        compN m L (condState s (uncompOracleN
          (tensorUnitary (LinearIsometryEquiv.refl ℂ _) (compN m L) ψ))) := by
      simp only [oracleN, LinearIsometryEquiv.trans_apply]
      have hsym : (tensorUnitary
            (LinearIsometryEquiv.refl ℂ
              (EuclideanSpace ℂ (((ZMod m × Bool) × Fin L) × OracleMode × W)))
            (compN m L)).symm =
          tensorUnitary
            (LinearIsometryEquiv.refl ℂ
              (EuclideanSpace ℂ (((ZMod m × Bool) × Fin L) × OracleMode × W)))
            (compN m L) := by
        ext φ p
        refine congrArg (fun ξ : EuclideanSpace ℂ _ ↦ ξ.ofLp p) ?_
        have hc : tensorUnitary
              (LinearIsometryEquiv.refl ℂ
                (EuclideanSpace ℂ (((ZMod m × Bool) × Fin L) × OracleMode × W)))
              (compN m L)
            (tensorUnitary
              (LinearIsometryEquiv.refl ℂ
                (EuclideanSpace ℂ (((ZMod m × Bool) × Fin L) × OracleMode × W)))
              (compN m L) φ) = φ := by
          conv_lhs => rw [← sum_smul_ket φ]
          conv_rhs => rw [← sum_smul_ket φ]
          simp only [map_sum, map_smul]
          refine Finset.sum_congr rfl fun ⟨a, b⟩ _ ↦ by
            rw [ket_prod_eq, tensorUnitary_prodState, tensorUnitary_prodState,
              LinearIsometryEquiv.coe_refl, id_eq]
            have hinv : compN m L (compN m L (ket b)) = ket b := by
              conv_lhs => arg 1; rw [← hcompN_symm]
              exact (compN m L).symm_apply_apply _
            rw [hinv]; rfl
        have := congrArg (tensorUnitary
          (LinearIsometryEquiv.refl ℂ
            (EuclideanSpace ℂ (((ZMod m × Bool) × Fin L) × OracleMode × W)))
          (compN m L)).symm hc
        simpa using this.symm
      rw [hslice, hsym]
    rw [← condState_apply s (oracleN ψ) (D, Dx), h1]
    refine congrArg (fun ξ : EuclideanSpace ℂ _ ↦ (compN m L ξ).ofLp (D, Dx)) ?_
    ext ⟨D₁, x₁⟩
    rw [condState_apply]
    change (match D₁ z with
      | none => 1
      | some y => zmodChar m u y * (if v && x₁ y then (-1 : ℂ) else 1)) *
        (tensorUnitary (LinearIsometryEquiv.refl ℂ _) (compN m L) ψ).ofLp (s, D₁, x₁) = _
    congr 1
    rw [← condState_apply s _ (D₁, x₁), hslice]
  rw [hinner_eq, hcompN_apply]
  have hmid : (WithLp.toLp 2 fun D₁ ↦
        (walshHadamard (ZMod m) (WithLp.toLp 2 fun x₁ ↦
          (match D₁ z with
           | none => 1
           | some y => zmodChar m u y * (if v && x₁ y then (-1 : ℂ) else 1)) *
            (compN m L ψs).ofLp (D₁, x₁))).ofLp Dx) =
      (WithLp.toLp 2 fun D₁ ↦
        (if D₁ z = none then (1 : ℂ) else 0) *
          (TD (WithLp.toLp 2 fun D₀ ↦ ψs.ofLp (D₀, Dx))).ofLp D₁) +
      ∑ y : ZMod m, (WithLp.toLp 2 fun D₁ ↦
        (if D₁ z = some y then zmodChar m u y else 0) *
          (TD (WithLp.toLp 2 fun D₀ ↦
            ψs.ofLp (D₀, if v then Function.update Dx y (!Dx y) else Dx))).ofLp D₁) := by
    ext D₁
    simp only [PiLp.add_apply, ofLp_sum]
    simp_rw [hcompN_apply']
    cases hDz : D₁ z with
    | none =>
      simp only [one_mul, ite_true, reduceCtorEq, ite_false, zero_mul, Finset.sum_const_zero,
        add_zero]
      have hW2 := walshHadamard_invol (ZMod m) (WithLp.toLp 2 fun d₀ ↦
        (TD (WithLp.toLp 2 fun D₀ ↦ ψs.ofLp (D₀, d₀))).ofLp D₁)
      exact congrArg (fun ξ : EuclideanSpace ℂ (ZMod m → Bool) ↦ ξ.ofLp Dx) hW2
    | some y =>
      simp only [reduceCtorEq, ite_false, zero_mul, zero_add]
      rw [Finset.sum_eq_single y]
      · simp only [ite_true]
        have hsmul : (WithLp.toLp 2 fun x₁ ↦ zmodChar m u y * (if v && x₁ y then (-1 : ℂ) else 1) *
              (walshHadamard (ZMod m) (WithLp.toLp 2 fun d₀ ↦
                (TD (WithLp.toLp 2 fun D₀ ↦ ψs.ofLp (D₀, d₀))).ofLp D₁)).ofLp x₁) =
            zmodChar m u y • (WithLp.toLp 2 fun x₁ ↦ (if v && x₁ y then (-1 : ℂ) else 1) *
              (walshHadamard (ZMod m) (WithLp.toLp 2 fun d₀ ↦
                (TD (WithLp.toLp 2 fun D₀ ↦ ψs.ofLp (D₀, d₀))).ofLp D₁)).ofLp x₁) := by
          ext x₁; simp
        rw [hsmul, map_smul, PiLp.smul_apply, smul_eq_mul, walshHadamard_phase_conj y v]
      · intro y' _ hy'; simp [hy'.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
  rw [hmid, map_add, map_sum, PiLp.add_apply, ofLp_sum]
  dsimp only [TD]
  rw [tensorAll_single_site_conj (f := fun c : Option (ZMod m) ↦ if c = none then (1 : ℂ) else 0)
    _ _ _ _ _ _ z (fun _ _ ↦ rfl)]
  have hsum_y : ∑ y : ZMod m,
        (TD (WithLp.toLp 2 fun D₁ ↦
          (if D₁ z = some y then zmodChar m u y else 0) *
            (TD (WithLp.toLp 2 fun D₀ ↦
              ψs.ofLp (D₀, if v then Function.update Dx y (!Dx y) else Dx))).ofLp D₁)).ofLp D =
      ∑ a : Option (ZMod m), ∑ y : ZMod m,
        (stdDecomp m (ket (some y))).ofLp (D z) * zmodChar m u y *
          (stdDecomp m (ket a)).ofLp (some y) *
          ψs.ofLp (Function.update D z a, if v then Function.update Dx y (!Dx y) else Dx) := by
    have hterm : ∀ y : ZMod m,
        (TD (WithLp.toLp 2 fun D₁ ↦
          (if D₁ z = some y then zmodChar m u y else 0) *
            (TD (WithLp.toLp 2 fun D₀ ↦
              ψs.ofLp (D₀, if v then Function.update Dx y (!Dx y) else Dx))).ofLp D₁)).ofLp D =
        ∑ a : Option (ZMod m),
          (stdDecomp m (ket (some y))).ofLp (D z) * zmodChar m u y *
            (stdDecomp m (ket a)).ofLp (some y) *
            ψs.ofLp (Function.update D z a, if v then Function.update Dx y (!Dx y) else Dx) := by
      intro y
      dsimp only [TD]
      rw [tensorAll_single_site_conj
        (f := fun c : Option (ZMod m) ↦ if c = some y then zmodChar m u y else 0)
        _ _ _ _ _ _ z (fun _ _ ↦ rfl)]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      congr 1
      rw [Finset.sum_eq_single (some y)]
      · simp
      · intro c _ hc; simp [hc]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hterm]
    exact Finset.sum_comm
  rw [hsum_y, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have h1 : ∑ c : Option (ZMod m),
        (stdDecomp m (ket c)).ofLp (D z) * (if c = none then (1 : ℂ) else 0) *
          (stdDecomp m (ket a)).ofLp c =
      (stdDecomp m (ket none)).ofLp (D z) * (stdDecomp m (ket a)).ofLp none := by
    rw [Finset.sum_eq_single none]
    · simp
    · intro c _ hc; simp [hc]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h1]
  simp only [ψs, condState_apply]; rfl

/-- Compressed YES state after `t` queries (`0 ≤ t ≤ C.queries`) of a phase-oracle circuit `C`. -/
noncomputable def runCompressedY {m L : ℕ} [NeZero m] {W : Type*} [Fintype W]
    (C : QuantumOracleCircuit ((ZMod m × Bool) × Fin L) W) :
    (t : ℕ) → t ≤ C.queries →
      EuclideanSpace ℂ ((((ZMod m × Bool) × Fin L) × OracleMode × W) ×
        ((Fin L → Option (ZMod m)) × (Fin L → Bool)))
  | 0, _ => prodState C.init (ket (fun _ ↦ none, fun _ ↦ false))
  | t + 1, ht =>
      oracleY (tensorUnitary (C.step ⟨t, ht⟩) (LinearIsometryEquiv.refl ℂ _)
        (runCompressedY C t (Nat.le_of_succ_le ht)))

/-- Compressed NO state after `t` queries (`0 ≤ t ≤ C.queries`) of a phase-oracle circuit `C`. -/
noncomputable def runCompressedN {m L : ℕ} [NeZero m] {W : Type*} [Fintype W]
    (C : QuantumOracleCircuit ((ZMod m × Bool) × Fin L) W) :
    (t : ℕ) → t ≤ C.queries →
      EuclideanSpace ℂ ((((ZMod m × Bool) × Fin L) × OracleMode × W) ×
        ((Fin L → Option (ZMod m)) × (ZMod m → Bool)))
  | 0, _ => prodState C.init (ket (fun _ ↦ none, fun _ ↦ false))
  | t + 1, ht =>
      oracleN (tensorUnitary (C.step ⟨t, ht⟩) (LinearIsometryEquiv.refl ℂ _)
        (runCompressedN C t (Nat.le_of_succ_le ht)))

/-- Zero-query equation for `runCompressedY`. -/
theorem runCompressedY_zero {m L : ℕ} [NeZero m] {W : Type*} [Fintype W]
    (C : QuantumOracleCircuit ((ZMod m × Bool) × Fin L) W) (h0 : 0 ≤ C.queries) :
    runCompressedY C 0 h0 = prodState C.init (ket (fun _ ↦ none, fun _ ↦ false)) := by rfl

/-- Step equation for `runCompressedY`. -/
theorem runCompressedY_succ {m L : ℕ} [NeZero m] {W : Type*} [Fintype W]
    (C : QuantumOracleCircuit ((ZMod m × Bool) × Fin L) W) {t : ℕ} (ht : t + 1 ≤ C.queries) :
    runCompressedY C (t + 1) ht =
      oracleY (tensorUnitary (C.step ⟨t, ht⟩) (LinearIsometryEquiv.refl ℂ _)
        (runCompressedY C t (Nat.le_of_succ_le ht))) := by rfl

/-- Zero-query equation for `runCompressedN`. -/
theorem runCompressedN_zero {m L : ℕ} [NeZero m] {W : Type*} [Fintype W]
    (C : QuantumOracleCircuit ((ZMod m × Bool) × Fin L) W) (h0 : 0 ≤ C.queries) :
    runCompressedN C 0 h0 = prodState C.init (ket (fun _ ↦ none, fun _ ↦ false)) := by rfl

/-- Step equation for `runCompressedN`. -/
theorem runCompressedN_succ {m L : ℕ} [NeZero m] {W : Type*} [Fintype W]
    (C : QuantumOracleCircuit ((ZMod m × Bool) × Fin L) W) {t : ℕ} (ht : t + 1 ≤ C.queries) :
    runCompressedN C (t + 1) ht =
      oracleN (tensorUnitary (C.step ⟨t, ht⟩) (LinearIsometryEquiv.refl ℂ _)
        (runCompressedN C t (Nat.le_of_succ_le ht))) := by rfl

/-- Uncompressed YES joint evolution after `t` queries. -/
private noncomputable def uncompY {m L : ℕ} [NeZero m] {W : Type*} [Fintype W]
    (C : QuantumOracleCircuit ((ZMod m × Bool) × Fin L) W) :
    (t : ℕ) → t ≤ C.queries →
      EuclideanSpace ℂ ((((ZMod m × Bool) × Fin L) × OracleMode × W) ×
        ((Fin L → Option (ZMod m)) × (Fin L → Bool)))
  | 0, _ => prodState C.init (WithLp.toLp 2 fun ⟨D, _⟩ ↦
      if ∀ z, (D z).isSome then
        ((1 / Real.sqrt ((m : ℝ) ^ L * (2 : ℝ) ^ L) : ℝ) : ℂ)
      else 0)
  | t + 1, ht => uncompOracleY (tensorUnitary (C.step ⟨t, ht⟩) (LinearIsometryEquiv.refl ℂ _)
      (uncompY C t (Nat.le_of_succ_le ht)))

/-- Uncompressed NO joint evolution after `t` queries. -/
private noncomputable def uncompN {m L : ℕ} [NeZero m] {W : Type*} [Fintype W]
    (C : QuantumOracleCircuit ((ZMod m × Bool) × Fin L) W) :
    (t : ℕ) → t ≤ C.queries →
      EuclideanSpace ℂ ((((ZMod m × Bool) × Fin L) × OracleMode × W) ×
        ((Fin L → Option (ZMod m)) × (ZMod m → Bool)))
  | 0, _ => prodState C.init (WithLp.toLp 2 fun ⟨D, _⟩ ↦
      if ∀ z, (D z).isSome then
        ((1 / Real.sqrt ((m : ℝ) ^ L * (2 : ℝ) ^ m) : ℝ) : ℂ)
      else 0)
  | t + 1, ht => uncompOracleN (tensorUnitary (C.step ⟨t, ht⟩) (LinearIsometryEquiv.refl ℂ _)
      (uncompN C t (Nat.le_of_succ_le ht)))

/-- Exact average acceptance probability identity for `runCompressedY`. -/
theorem norm_sq_acc_runCompressedY {m L : ℕ} [NeZero m] {W : Type*} [Fintype W]
    (C : QuantumOracleCircuit ((ZMod m × Bool) × Fin L) W)
    (acc : Finset (((ZMod m × Bool) × Fin L) × OracleMode × W)) :
    let finalY := tensorUnitary C.final (LinearIsometryEquiv.refl ℂ _)
      (runCompressedY C C.queries le_rfl)
    ∑ s ∈ acc, ∑ p : (Fin L → Option (ZMod m)) × (Fin L → Bool), ‖finalY.ofLp (s, p)‖ ^ 2 =
      (1 / ((m : ℝ) ^ L * (2 : ℝ) ^ L)) *
        ∑ g : Fin L → ZMod m, ∑ b : Fin L → Bool, C.acceptProb acc (phaseOracle g b) := by
  classical
  dsimp only
  let H := ((ZMod m × Bool) × Fin L) × OracleMode × W
  let DbY := (Fin L → Option (ZMod m)) × (Fin L → Bool)
  let Cext : EuclideanSpace ℂ (H × DbY) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (H × DbY) :=
    tensorUnitary (LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ H)) (compY m L)
  have hsqrt_pow : Real.sqrt (m : ℝ) ^ L = Real.sqrt ((m : ℝ) ^ L) :=
    ((Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr (by
      rw [← pow_mul, mul_comm L 2, pow_mul, Real.sq_sqrt (Nat.cast_nonneg m)])).symm
  have hinit_comp : Cext (uncompY C 0 (Nat.zero_le _)) = runCompressedY C 0 (Nat.zero_le _) := by
    simp only [Cext, uncompY, runCompressedY, tensorUnitary_prodState, LinearIsometryEquiv.coe_refl,
      id_eq]
    congr 1
    have hcomp_ket : compY m L (WithLp.toLp 2 fun ⟨D, _⟩ ↦
        if ∀ z, (D z).isSome then ((1 / Real.sqrt ((m : ℝ) ^ L * (2 : ℝ) ^ L) : ℝ) : ℂ) else 0) =
        ket (fun _ : Fin L ↦ (none : Option (ZMod m)), fun _ : Fin L ↦ false) := by
      have hprod_eq : (WithLp.toLp 2 fun ⟨D, _⟩ ↦
            if ∀ z, (D z).isSome then ((1 / Real.sqrt ((m : ℝ) ^ L * (2 : ℝ) ^ L) : ℝ) : ℂ)
            else 0) =
          prodState (WithLp.toLp 2 fun D : Fin L → Option (ZMod m) ↦
              ∏ z : Fin L, (unifOptVec m).ofLp (D z))
            (walshHadamard (Fin L) (ket (fun _ : Fin L ↦ false))) := by
        ext ⟨D, b⟩
        rw [prodState_apply, walshHadamard_ket_false]
        dsimp only
        by_cases hall : ∀ z, (D z).isSome
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hall h]
          have hP : ∏ z : Fin L, (unifOptVec m).ofLp (D z) =
              ((1 / Real.sqrt ((m : ℝ) ^ L) : ℝ) : ℂ) := by
            have hterm : ∀ z : Fin L, (unifOptVec m).ofLp (D z) =
                ((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) := fun z ↦ by
              cases hDz : D z with
              | none => exact absurd (hall z) (by simp [hDz])
              | some y => exact unifOptVec_apply_some m y
            simp_rw [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            rw [← Complex.ofReal_pow, div_pow, one_pow, hsqrt_pow]
          rw [hP, Fintype.card_fin, ← Complex.ofReal_mul, div_mul_div_comm, one_mul,
            ← Real.sqrt_mul (by positivity)]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hall]
          push Not at hall; rcases hall with ⟨z₀, hz₀⟩
          have hDz0 : D z₀ = none := Option.not_isSome_iff_eq_none.mp hz₀
          have h0 : ∏ z : Fin L, (unifOptVec m).ofLp (D z) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ z₀) (by rw [hDz0]; exact unifOptVec_apply_none m)
          rw [h0, zero_mul]
      rw [hprod_eq]
      simp only [compY, LinearIsometryEquiv.trans_apply, tensorUnitary_prodState,
        LinearIsometryEquiv.coe_refl, id_eq, walshHadamard_invol]
      have hre : reindexUnitary (Equiv.prodComm (Fin L → Option (ZMod m)) (Fin L → Bool))
          (prodState (WithLp.toLp 2 fun D : Fin L → Option (ZMod m) ↦
            ∏ z : Fin L, (unifOptVec m).ofLp (D z)) (ket (fun _ : Fin L ↦ false))) =
          prodState (ket (fun _ : Fin L ↦ false))
            (WithLp.toLp 2 fun D : Fin L → Option (ZMod m) ↦
              ∏ z : Fin L, (unifOptVec m).ofLp (D z)) := by
        ext ⟨d', D'⟩; simp [reindexUnitary_apply, prodState_apply, mul_comm]
      rw [hre, ctrlUnitary_prodState_ket]
      have hTD : tensorAll (fun z : Fin L ↦ siteUY m ((fun _ ↦ false) z))
            (fun z ↦ siteUY_symm m _) (fun z ↦ siteUY_herm m _)
            (WithLp.toLp 2 fun D : Fin L → Option (ZMod m) ↦
              ∏ z : Fin L, (unifOptVec m).ofLp (D z)) =
          ket (fun _ : Fin L ↦ (none : Option (ZMod m))) := by
        ext D
        rw [tensorAll_prod]
        have hsite : ∀ z : Fin L, siteUY m false (unifOptVec m) = ket none := fun z ↦ by
          simp only [siteUY, Bool.false_eq_true, ite_false]
          rw [← stdDecomp_ket_none]
          conv_lhs => arg 1; rw [← stdDecomp_symm]
          exact (stdDecomp m).symm_apply_apply _
        rw [Finset.prod_congr rfl (fun z _ ↦ congrArg (fun ξ : EuclideanSpace ℂ _ ↦
          ξ.ofLp (D z)) (hsite z))]
        by_cases hD : D = fun _ ↦ none
        · subst hD; simp [ket_apply]
        · simp only [ket_apply, hD, ite_false]
          have hex : ∃ z : Fin L, D z ≠ none := by
            by_contra hall; push Not at hall; exact hD (funext hall)
          rcases hex with ⟨z₀, hz₀⟩
          exact Finset.prod_eq_zero (Finset.mem_univ z₀) (by simp [hz₀])
      rw [hTD]
      ext ⟨D, d⟩
      by_cases hD : D = fun _ ↦ none <;> by_cases hd : d = fun _ ↦ false <;>
        simp [reindexUnitary_apply, prodState_apply, ket_apply, hD, hd]
    exact hcomp_ket
  have hcomm_V : ∀ (V : EuclideanSpace ℂ H ≃ₗᵢ[ℂ] EuclideanSpace ℂ H) (φ : _),
      Cext (tensorUnitary V (LinearIsometryEquiv.refl ℂ _) φ) =
        tensorUnitary V (LinearIsometryEquiv.refl ℂ _) (Cext φ) := by
    intro V φ
    conv_lhs => rw [← sum_smul_ket φ]
    conv_rhs => rw [← sum_smul_ket φ]
    simp only [map_sum, map_smul]
    refine Finset.sum_congr rfl fun ⟨a, b⟩ _ ↦ by
      rw [ket_prod_eq]; simp [Cext, tensorUnitary_prodState]
  have hstep_comp : ∀ (t : ℕ) (ht : t ≤ C.queries),
      Cext (uncompY C t ht) = runCompressedY C t ht := by
    intro t
    induction t with
    | zero => intro _; exact hinit_comp
    | succ t ih =>
      intro ht
      simp only [uncompY, runCompressedY, oracleY, LinearIsometryEquiv.trans_apply]
      rw [← ih (Nat.le_of_succ_le ht), ← hcomm_V, LinearIsometryEquiv.symm_apply_apply]
  have huncomp_coord : ∀ (t : ℕ) (ht : t ≤ C.queries) (s : H)
      (D : Fin L → Option (ZMod m)) (b : Fin L → Bool),
      (uncompY C t ht).ofLp (s, D, b) =
        if h : ∀ z, (D z).isSome then
          ((1 / Real.sqrt ((m : ℝ) ^ L * (2 : ℝ) ^ L) : ℝ) : ℂ) *
            (C.runPrefix (phaseOracle (fun z ↦ Option.get (D z) (h z)) b) t ht).ofLp s
        else 0 := by
    intro t
    induction t with
    | zero =>
      intro _ s D b
      simp only [uncompY, prodState_apply, QuantumOracleCircuit.runPrefix_zero]
      split_ifs <;> ring
    | succ t ih =>
      intro ht s D b
      set prev := uncompY C t (Nat.le_of_succ_le ht)
      have hV : ∀ s', (tensorUnitary (C.step ⟨t, ht⟩) (LinearIsometryEquiv.refl ℂ _) prev).ofLp
          (s', D, b) =
          if h : ∀ z, (D z).isSome then
            ((1 / Real.sqrt ((m : ℝ) ^ L * (2 : ℝ) ^ L) : ℝ) : ℂ) *
              (C.step ⟨t, ht⟩ (C.runPrefix (phaseOracle (fun z ↦ Option.get (D z) (h z)) b) t
                (Nat.le_of_succ_le ht))).ofLp s'
          else 0 := by
        intro s'
        have hlin : (tensorUnitary (C.step ⟨t, ht⟩) (LinearIsometryEquiv.refl ℂ _) prev).ofLp
            (s', D, b) =
            (C.step ⟨t, ht⟩ (WithLp.toLp 2 fun x ↦ prev.ofLp (x, D, b))).ofLp s' := by
          conv_lhs => rw [← sum_smul_ket prev]
          simp only [map_sum, map_smul, ofLp_sum, ofLp_smul]
          rw [Fintype.sum_prod_type]
          have hterm : ∀ x : H, ∑ p : DbY, prev.ofLp (x, p) *
                (tensorUnitary (C.step ⟨t, ht⟩) (LinearIsometryEquiv.refl ℂ _) (ket (x, p))).ofLp
                  (s', D, b) =
              prev.ofLp (x, D, b) * (C.step ⟨t, ht⟩ (ket x)).ofLp s' := fun x ↦ by
            rw [Finset.sum_eq_single (D, b)]
            · rw [ket_prod_eq, tensorUnitary_prodState]; simp [prodState_apply, ket_apply]
            · intro p _ hp
              rw [ket_prod_eq, tensorUnitary_prodState]
              simp [prodState_apply, ket_apply, hp.symm]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [Finset.sum_congr rfl fun x _ ↦ hterm x]
          have hexp : (WithLp.toLp 2 fun x ↦ prev.ofLp (x, D, b)) =
              ∑ x : H, prev.ofLp (x, D, b) • ket x := (sum_smul_ket _).symm
          rw [hexp, map_sum, ofLp_sum]
          refine Finset.sum_congr rfl fun x _ ↦ by rw [map_smul, ofLp_smul]
        rw [hlin]
        split_ifs with hall
        · have hvec : (WithLp.toLp 2 fun x ↦ prev.ofLp (x, D, b)) =
              ((1 / Real.sqrt ((m : ℝ) ^ L * (2 : ℝ) ^ L) : ℝ) : ℂ) •
                C.runPrefix (phaseOracle (fun z ↦ Option.get (D z) (hall z)) b) t
                  (Nat.le_of_succ_le ht) := by
            ext x; rw [ih (Nat.le_of_succ_le ht) x D b]; split_ifs; rfl
          rw [hvec, map_smul, PiLp.smul_apply, smul_eq_mul]
        · have hvec : (WithLp.toLp 2 fun x ↦ prev.ofLp (x, D, b)) = 0 := by
            ext x; rw [ih (Nat.le_of_succ_le ht) x D b]; split_ifs; rfl
          rw [hvec, map_zero]; rfl
      change (match D (effZ s) with
        | none => 1
        | some y => zmodChar m (effU s) y * (if effV s && b (effZ s) then (-1 : ℂ) else 1)) *
          (tensorUnitary (C.step ⟨t, ht⟩) (LinearIsometryEquiv.refl ℂ _) prev).ofLp (s, D, b) = _
      rw [hV s]
      by_cases hall : ∀ z, (D z).isSome
      · rw [dite_eq_left_of_eq_true (eq_true hall), dite_eq_left_of_eq_true (eq_true hall)]
        rw [C.runPrefix_succ _ t ht]
        set g : Fin L → ZMod m := fun z ↦ Option.get (D z) (hall z)
        have hDz : D (effZ s) = some (g (effZ s)) := (Option.some_get (hall (effZ s))).symm
        rw [hDz]
        have horacle_s : ∀ φ : EuclideanSpace ℂ H,
            (oracleCall (phaseOracle g b) φ).ofLp s =
              zmodChar m (effU s) (g (effZ s)) *
                (if effV s && b (effZ s) then (-1 : ℂ) else 1) * φ.ofLp s := fun φ ↦ by
          rcases s with ⟨⟨⟨u, v⟩, z⟩, mode, w⟩
          conv_lhs => rw [← sum_smul_ket φ]
          simp only [map_sum, map_smul, ofLp_sum, ofLp_smul]
          rw [Finset.sum_eq_single (((u, v), z), mode, w)]
          · rw [ket_prod_eq, oracleCall_prodState_ket]
            cases mode with
            | id => simp [effU, effV, effZ, prodState_apply, ket_apply, zmodChar_zero_left]
            | fwd =>
              simp [effU, effV, effZ, prodState_apply, phaseOracle_apply, ket_apply, mul_comm]
            | inv =>
              simp [effU, effV, effZ, prodState_apply, phaseOracle_symm_apply, ket_apply, mul_comm]
          · intro ⟨s', m', w'⟩ _ hne
            rw [ket_prod_eq, oracleCall_prodState_ket]
            by_cases hmw : (m', w') = (mode, w)
            · rcases Prod.mk.inj hmw with ⟨rfl, rfl⟩
              have hsne : ((u, v), z) ≠ s' := fun hs ↦ hne (Prod.ext hs.symm rfl)
              cases m' <;>
                simp [prodState_apply, phaseOracle_apply, phaseOracle_symm_apply, ket_apply, hsne]
            · cases m' <;>
                simp [prodState_apply, ket_apply, Ne.symm hmw]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [horacle_s]; ring
      · rw [dite_eq_right_of_eq_false (eq_false hall),
          dite_eq_right_of_eq_false (eq_false hall), mul_zero]
  -- Now relate `finalY = Cext (tensorUnitary C.final id (uncompY C T))` to `C.acceptProb`!
  let finalUncomp := tensorUnitary C.final (LinearIsometryEquiv.refl ℂ _)
    (uncompY C C.queries le_rfl)
  have hfinal_eq : tensorUnitary C.final (LinearIsometryEquiv.refl ℂ _)
      (runCompressedY C C.queries le_rfl) = Cext finalUncomp := by
    rw [← hstep_comp C.queries le_rfl, hcomm_V]
  rw [hfinal_eq]
  have hslice_norm : ∀ s : H,
      ∑ p : DbY, ‖(Cext finalUncomp).ofLp (s, p)‖ ^ 2 =
        ∑ p : DbY, ‖finalUncomp.ofLp (s, p)‖ ^ 2 := fun s ↦ by
    have h1 : ‖condState s (Cext finalUncomp)‖ ^ 2 = ‖condState s finalUncomp‖ ^ 2 := by
      have hc : condState s (Cext finalUncomp) = compY m L (condState s finalUncomp) := by
        ext p; rw [condState_apply]
        conv_lhs => rw [← sum_smul_ket finalUncomp]
        simp only [map_sum, map_smul, ofLp_sum, ofLp_smul]
        rw [Fintype.sum_prod_type, Finset.sum_eq_single s]
        · dsimp only [Cext]
          simp_rw [ket_prod_eq, tensorUnitary_prodState, LinearIsometryEquiv.coe_refl,
            id_eq, prodState_apply, ket_apply, ite_true, one_mul]
          have hv : compY m L (condState s finalUncomp) =
              ∑ q, finalUncomp.ofLp (s, q) • compY m L (ket q) := by
            conv_lhs => rw [← sum_smul_ket (condState s finalUncomp)]
            simp only [map_sum, map_smul, condState_apply]
          rw [hv, ofLp_sum]
          refine Finset.sum_congr rfl fun q _ ↦ by rw [ofLp_smul]
        · intro s' _ hs'
          refine Finset.sum_eq_zero fun q _ ↦ ?_
          dsimp only [Cext]
          rw [ket_prod_eq, tensorUnitary_prodState, LinearIsometryEquiv.coe_refl,
            id_eq, prodState_apply, ket_apply]; simp [hs'.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hc, LinearIsometryEquiv.norm_map]
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h1
    simpa [condState_apply] using h1
  rw [Finset.sum_congr rfl fun s _ ↦ hslice_norm s]
  have hfin_coord : ∀ (s : H) (D : Fin L → Option (ZMod m)) (b : Fin L → Bool),
      finalUncomp.ofLp (s, D, b) =
        if h : ∀ z, (D z).isSome then
          ((1 / Real.sqrt ((m : ℝ) ^ L * (2 : ℝ) ^ L) : ℝ) : ℂ) *
            (C.run (phaseOracle (fun z ↦ Option.get (D z) (h z)) b)).ofLp s
        else 0 := by
    intro s D b
    have hlin : finalUncomp.ofLp (s, D, b) =
        (C.final (WithLp.toLp 2 fun x ↦ (uncompY C C.queries le_rfl).ofLp (x, D, b))).ofLp s := by
      dsimp [finalUncomp]
      conv_lhs => rw [← sum_smul_ket (uncompY C C.queries le_rfl)]
      simp only [map_sum, map_smul, ofLp_sum, ofLp_smul]
      rw [Fintype.sum_prod_type]
      have hterm : ∀ x : H, ∑ p : DbY, (uncompY C C.queries le_rfl).ofLp (x, p) *
            (tensorUnitary C.final (LinearIsometryEquiv.refl ℂ _) (ket (x, p))).ofLp (s, D, b) =
          (uncompY C C.queries le_rfl).ofLp (x, D, b) * (C.final (ket x)).ofLp s := fun x ↦ by
        rw [Finset.sum_eq_single (D, b)]
        · rw [ket_prod_eq, tensorUnitary_prodState]; simp [prodState_apply, ket_apply]
        · intro p _ hp
          rw [ket_prod_eq, tensorUnitary_prodState]; simp [prodState_apply, ket_apply, hp.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [Finset.sum_congr rfl fun x _ ↦ hterm x]
      have hexp : (WithLp.toLp 2 fun x ↦ (uncompY C C.queries le_rfl).ofLp (x, D, b)) =
          ∑ x : H, (uncompY C C.queries le_rfl).ofLp (x, D, b) • ket x := (sum_smul_ket _).symm
      rw [hexp, map_sum, ofLp_sum]
      refine Finset.sum_congr rfl fun x _ ↦ by rw [map_smul, ofLp_smul]
    rw [hlin]
    split_ifs with hall
    · have hvec : (WithLp.toLp 2 fun x ↦ (uncompY C C.queries le_rfl).ofLp (x, D, b)) =
          ((1 / Real.sqrt ((m : ℝ) ^ L * (2 : ℝ) ^ L) : ℝ) : ℂ) •
            C.runPrefix (phaseOracle (fun z ↦ Option.get (D z) (hall z)) b) C.queries le_rfl := by
        ext x; rw [huncomp_coord C.queries le_rfl x D b]; split_ifs; rfl
      rw [hvec, map_smul, PiLp.smul_apply, smul_eq_mul, C.run_eq]
    · have hvec : (WithLp.toLp 2 fun x ↦ (uncompY C C.queries le_rfl).ofLp (x, D, b)) = 0 := by
        ext x; rw [huncomp_coord C.queries le_rfl x D b]; split_ifs; rfl
      rw [hvec, map_zero]; rfl
  have hsum_DbY : ∀ s : H, ∑ p : DbY, ‖finalUncomp.ofLp (s, p)‖ ^ 2 =
      (1 / ((m : ℝ) ^ L * (2 : ℝ) ^ L)) *
        ∑ g : Fin L → ZMod m, ∑ b : Fin L → Bool, ‖(C.run (phaseOracle g b)).ofLp s‖ ^ 2 := by
    intro s
    rw [Fintype.sum_prod_type]
    have hsplit : ∑ D : Fin L → Option (ZMod m), ∑ b : Fin L → Bool,
          ‖finalUncomp.ofLp (s, D, b)‖ ^ 2 =
        ∑ D ∈ Finset.univ.filter (fun D : Fin L → Option (ZMod m) ↦ ∀ z, (D z).isSome),
          ∑ b : Fin L → Bool, ‖finalUncomp.ofLp (s, D, b)‖ ^ 2 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun D _ ↦ ?_
      by_cases hall : ∀ z, (D z).isSome
      · simp [hall]
      · simp only [hall, ite_false]
        exact Finset.sum_eq_zero fun b _ ↦ by
          rw [hfin_coord s D b]; split_ifs; simp
    rw [hsplit]
    let emb : (Fin L → ZMod m) → (Fin L → Option (ZMod m)) := fun g z ↦ some (g z)
    have hflt : (Finset.univ.filter fun D : Fin L → Option (ZMod m) ↦ ∀ z, (D z).isSome) =
        Finset.univ.image emb := by
      ext D
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro h; exact ⟨fun z ↦ Option.get (D z) (h z), funext fun z ↦ Option.some_get (h z)⟩
      · rintro ⟨g, rfl⟩ z; simp [emb]
    have hinj : Function.Injective emb := fun g₁ g₂ h ↦ funext fun z ↦
      Option.some.inj (congrFun h z)
    rw [hflt, Finset.sum_image (fun g₁ _ g₂ _ h ↦ hinj h), Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [hfin_coord s (emb g) b]
    have hall : ∀ z, (emb g z).isSome := fun _ ↦ rfl
    split_ifs
    simp only [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      div_pow, one_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ L * (2 : ℝ) ^ L)]
    rfl
  simp_rw [hsum_DbY, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ (C.acceptProb_eq_sum acc (phaseOracle g b)).symm

/-- Exact average acceptance probability identity for `runCompressedN`. -/
theorem norm_sq_acc_runCompressedN {m L : ℕ} [NeZero m] {W : Type*} [Fintype W]
    (C : QuantumOracleCircuit ((ZMod m × Bool) × Fin L) W)
    (acc : Finset (((ZMod m × Bool) × Fin L) × OracleMode × W)) :
    let finalN := tensorUnitary C.final (LinearIsometryEquiv.refl ℂ _)
      (runCompressedN C C.queries le_rfl)
    ∑ s ∈ acc, ∑ p : (Fin L → Option (ZMod m)) × (ZMod m → Bool), ‖finalN.ofLp (s, p)‖ ^ 2 =
      (1 / ((m : ℝ) ^ L * (2 : ℝ) ^ m)) *
        ∑ g : Fin L → ZMod m, ∑ x : ZMod m → Bool,
          C.acceptProb acc (phaseOracle g (fun z ↦ x (g z))) := by
  classical
  dsimp only
  let H := ((ZMod m × Bool) × Fin L) × OracleMode × W
  let DbN := (Fin L → Option (ZMod m)) × (ZMod m → Bool)
  let Cext : EuclideanSpace ℂ (H × DbN) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (H × DbN) :=
    tensorUnitary (LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ H)) (compN m L)
  have hsqrt_pow : Real.sqrt (m : ℝ) ^ L = Real.sqrt ((m : ℝ) ^ L) :=
    ((Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr (by
      rw [← pow_mul, mul_comm L 2, pow_mul, Real.sq_sqrt (Nat.cast_nonneg m)])).symm
  have hinit_comp : Cext (uncompN C 0 (Nat.zero_le _)) = runCompressedN C 0 (Nat.zero_le _) := by
    simp only [Cext, uncompN, runCompressedN, tensorUnitary_prodState, LinearIsometryEquiv.coe_refl,
      id_eq]
    congr 1
    have hprod_eq : (WithLp.toLp 2 fun ⟨D, _⟩ ↦
          if ∀ z, (D z).isSome then ((1 / Real.sqrt ((m : ℝ) ^ L * (2 : ℝ) ^ m) : ℝ) : ℂ)
          else 0) =
        prodState (WithLp.toLp 2 fun D : Fin L → Option (ZMod m) ↦
            ∏ z : Fin L, (unifOptVec m).ofLp (D z))
          (walshHadamard (ZMod m) (ket (fun _ : ZMod m ↦ false))) := by
      ext ⟨D, x⟩
      rw [prodState_apply, walshHadamard_ket_false, ZMod.card]
      dsimp only
      by_cases hall : ∀ z, (D z).isSome
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hall h]
        have hP : ∏ z : Fin L, (unifOptVec m).ofLp (D z) =
            ((1 / Real.sqrt ((m : ℝ) ^ L) : ℝ) : ℂ) := by
          have hterm : ∀ z : Fin L, (unifOptVec m).ofLp (D z) =
              ((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) := fun z ↦ by
            cases hDz : D z with
            | none => exact absurd (hall z) (by simp [hDz])
            | some y => exact unifOptVec_apply_some m y
          simp_rw [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          rw [← Complex.ofReal_pow, div_pow, one_pow, hsqrt_pow]
        rw [hP, ← Complex.ofReal_mul, div_mul_div_comm, one_mul,
          ← Real.sqrt_mul (by positivity)]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hall]
        push Not at hall; rcases hall with ⟨z₀, hz₀⟩
        have hDz0 : D z₀ = none := Option.not_isSome_iff_eq_none.mp hz₀
        have h0 : ∏ z : Fin L, (unifOptVec m).ofLp (D z) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ z₀) (by rw [hDz0]; exact unifOptVec_apply_none m)
        rw [h0, zero_mul]
    rw [hprod_eq, compN, tensorUnitary_prodState, walshHadamard_invol]
    have hTD : tensorAll (fun _ : Fin L ↦ stdDecomp m) (fun _ ↦ stdDecomp_symm m)
          (fun _ ↦ stdDecomp_herm m)
          (WithLp.toLp 2 fun D : Fin L → Option (ZMod m) ↦
            ∏ z : Fin L, (unifOptVec m).ofLp (D z)) =
        ket (fun _ : Fin L ↦ (none : Option (ZMod m))) := by
      ext D
      rw [tensorAll_prod]
      have hsite : stdDecomp m (unifOptVec m) = ket none := by
        rw [← stdDecomp_ket_none]
        conv_lhs => arg 1; rw [← stdDecomp_symm]
        exact (stdDecomp m).symm_apply_apply _
      simp_rw [hsite]
      by_cases hD : D = fun _ ↦ none
      · subst hD; simp [ket_apply]
      · simp only [ket_apply, hD, ite_false]
        have hex : ∃ z : Fin L, D z ≠ none := by
          by_contra hall; push Not at hall; exact hD (funext hall)
        rcases hex with ⟨z₀, hz₀⟩
        exact Finset.prod_eq_zero (Finset.mem_univ z₀) (by simp [hz₀])
    rw [hTD, ← ket_prod_eq]
  have hcomm_V : ∀ (V : EuclideanSpace ℂ H ≃ₗᵢ[ℂ] EuclideanSpace ℂ H) (φ : _),
      Cext (tensorUnitary V (LinearIsometryEquiv.refl ℂ _) φ) =
        tensorUnitary V (LinearIsometryEquiv.refl ℂ _) (Cext φ) := by
    intro V φ
    conv_lhs => rw [← sum_smul_ket φ]
    conv_rhs => rw [← sum_smul_ket φ]
    simp only [map_sum, map_smul]
    refine Finset.sum_congr rfl fun ⟨a, b⟩ _ ↦ by
      rw [ket_prod_eq]; simp [Cext, tensorUnitary_prodState]
  have hstep_comp : ∀ (t : ℕ) (ht : t ≤ C.queries),
      Cext (uncompN C t ht) = runCompressedN C t ht := by
    intro t
    induction t with
    | zero => intro _; exact hinit_comp
    | succ t ih =>
      intro ht
      simp only [uncompN, runCompressedN, oracleN, LinearIsometryEquiv.trans_apply]
      rw [← ih (Nat.le_of_succ_le ht), ← hcomm_V, LinearIsometryEquiv.symm_apply_apply]
  have huncomp_coord : ∀ (t : ℕ) (ht : t ≤ C.queries) (s : H)
      (D : Fin L → Option (ZMod m)) (x : ZMod m → Bool),
      (uncompN C t ht).ofLp (s, D, x) =
        if h : ∀ z, (D z).isSome then
          ((1 / Real.sqrt ((m : ℝ) ^ L * (2 : ℝ) ^ m) : ℝ) : ℂ) *
            (C.runPrefix (phaseOracle (fun z ↦ Option.get (D z) (h z))
              (fun z ↦ x (Option.get (D z) (h z)))) t ht).ofLp s
        else 0 := by
    intro t
    induction t with
    | zero =>
      intro _ s D x
      simp only [uncompN, prodState_apply, QuantumOracleCircuit.runPrefix_zero]
      split_ifs <;> ring
    | succ t ih =>
      intro ht s D x
      set prev := uncompN C t (Nat.le_of_succ_le ht)
      have hV : ∀ s', (tensorUnitary (C.step ⟨t, ht⟩) (LinearIsometryEquiv.refl ℂ _) prev).ofLp
          (s', D, x) =
          if h : ∀ z, (D z).isSome then
            ((1 / Real.sqrt ((m : ℝ) ^ L * (2 : ℝ) ^ m) : ℝ) : ℂ) *
              (C.step ⟨t, ht⟩ (C.runPrefix (phaseOracle (fun z ↦ Option.get (D z) (h z))
                (fun z ↦ x (Option.get (D z) (h z)))) t (Nat.le_of_succ_le ht))).ofLp s'
          else 0 := by
        intro s'
        have hlin : (tensorUnitary (C.step ⟨t, ht⟩) (LinearIsometryEquiv.refl ℂ _) prev).ofLp
            (s', D, x) =
            (C.step ⟨t, ht⟩ (WithLp.toLp 2 fun k ↦ prev.ofLp (k, D, x))).ofLp s' := by
          conv_lhs => rw [← sum_smul_ket prev]
          simp only [map_sum, map_smul, ofLp_sum, ofLp_smul]
          rw [Fintype.sum_prod_type]
          have hterm : ∀ k : H, ∑ p : DbN, prev.ofLp (k, p) *
                (tensorUnitary (C.step ⟨t, ht⟩) (LinearIsometryEquiv.refl ℂ _) (ket (k, p))).ofLp
                  (s', D, x) =
              prev.ofLp (k, D, x) * (C.step ⟨t, ht⟩ (ket k)).ofLp s' := fun k ↦ by
            rw [Finset.sum_eq_single (D, x)]
            · rw [ket_prod_eq, tensorUnitary_prodState]; simp [prodState_apply, ket_apply]
            · intro p _ hp
              rw [ket_prod_eq, tensorUnitary_prodState]
              simp [prodState_apply, ket_apply, hp.symm]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [Finset.sum_congr rfl fun k _ ↦ hterm k]
          have hexp : (WithLp.toLp 2 fun k ↦ prev.ofLp (k, D, x)) =
              ∑ k : H, prev.ofLp (k, D, x) • ket k := (sum_smul_ket _).symm
          rw [hexp, map_sum, ofLp_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, ofLp_smul]
        rw [hlin]
        split_ifs with hall
        · have hvec : (WithLp.toLp 2 fun k ↦ prev.ofLp (k, D, x)) =
              ((1 / Real.sqrt ((m : ℝ) ^ L * (2 : ℝ) ^ m) : ℝ) : ℂ) •
                C.runPrefix (phaseOracle (fun z ↦ Option.get (D z) (hall z))
                  (fun z ↦ x (Option.get (D z) (hall z)))) t (Nat.le_of_succ_le ht) := by
            ext k; rw [ih (Nat.le_of_succ_le ht) k D x]; split_ifs; rfl
          rw [hvec, map_smul, PiLp.smul_apply, smul_eq_mul]
        · have hvec : (WithLp.toLp 2 fun k ↦ prev.ofLp (k, D, x)) = 0 := by
            ext k; rw [ih (Nat.le_of_succ_le ht) k D x]; split_ifs; rfl
          rw [hvec, map_zero]; rfl
      change (match D (effZ s) with
        | none => 1
        | some y => zmodChar m (effU s) y * (if effV s && x y then (-1 : ℂ) else 1)) *
          (tensorUnitary (C.step ⟨t, ht⟩) (LinearIsometryEquiv.refl ℂ _) prev).ofLp (s, D, x) = _
      rw [hV s]
      by_cases hall : ∀ z, (D z).isSome
      · rw [dite_eq_left_of_eq_true (eq_true hall), dite_eq_left_of_eq_true (eq_true hall)]
        rw [C.runPrefix_succ _ t ht]
        set g : Fin L → ZMod m := fun z ↦ Option.get (D z) (hall z)
        have hDz : D (effZ s) = some (g (effZ s)) := (Option.some_get (hall (effZ s))).symm
        rw [hDz]
        have horacle_s : ∀ φ : EuclideanSpace ℂ H,
            (oracleCall (phaseOracle g (fun z ↦ x (g z))) φ).ofLp s =
              zmodChar m (effU s) (g (effZ s)) *
                (if effV s && x (g (effZ s)) then (-1 : ℂ) else 1) * φ.ofLp s := fun φ ↦ by
          rcases s with ⟨⟨⟨u, v⟩, z⟩, mode, w⟩
          conv_lhs => rw [← sum_smul_ket φ]
          simp only [map_sum, map_smul, ofLp_sum, ofLp_smul]
          rw [Finset.sum_eq_single (((u, v), z), mode, w)]
          · rw [ket_prod_eq, oracleCall_prodState_ket]
            cases mode with
            | id => simp [effU, effV, effZ, prodState_apply, ket_apply, zmodChar_zero_left]
            | fwd =>
              simp [effU, effV, effZ, prodState_apply, phaseOracle_apply, ket_apply, mul_comm]
            | inv =>
              simp [effU, effV, effZ, prodState_apply, phaseOracle_symm_apply, ket_apply, mul_comm]
          · intro ⟨s', m', w'⟩ _ hne
            rw [ket_prod_eq, oracleCall_prodState_ket]
            by_cases hmw : (m', w') = (mode, w)
            · rcases Prod.mk.inj hmw with ⟨rfl, rfl⟩
              have hsne : ((u, v), z) ≠ s' := fun hs ↦ hne (Prod.ext hs.symm rfl)
              cases m' <;>
                simp [prodState_apply, phaseOracle_apply, phaseOracle_symm_apply, ket_apply, hsne]
            · cases m' <;>
                simp [prodState_apply, ket_apply, Ne.symm hmw]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [horacle_s]; ring
      · rw [dite_eq_right_of_eq_false (eq_false hall),
          dite_eq_right_of_eq_false (eq_false hall), mul_zero]
  let finalUncomp := tensorUnitary C.final (LinearIsometryEquiv.refl ℂ _)
    (uncompN C C.queries le_rfl)
  have hfinal_eq : tensorUnitary C.final (LinearIsometryEquiv.refl ℂ _)
      (runCompressedN C C.queries le_rfl) = Cext finalUncomp := by
    rw [← hstep_comp C.queries le_rfl, hcomm_V]
  rw [hfinal_eq]
  have hslice_norm : ∀ s : H,
      ∑ p : DbN, ‖(Cext finalUncomp).ofLp (s, p)‖ ^ 2 =
        ∑ p : DbN, ‖finalUncomp.ofLp (s, p)‖ ^ 2 := fun s ↦ by
    have h1 : ‖condState s (Cext finalUncomp)‖ ^ 2 = ‖condState s finalUncomp‖ ^ 2 := by
      have hc : condState s (Cext finalUncomp) = compN m L (condState s finalUncomp) := by
        ext p; rw [condState_apply]
        conv_lhs => rw [← sum_smul_ket finalUncomp]
        simp only [map_sum, map_smul, ofLp_sum, ofLp_smul]
        rw [Fintype.sum_prod_type, Finset.sum_eq_single s]
        · dsimp only [Cext]
          simp_rw [ket_prod_eq, tensorUnitary_prodState, LinearIsometryEquiv.coe_refl,
            id_eq, prodState_apply, ket_apply, ite_true, one_mul]
          have hv : compN m L (condState s finalUncomp) =
              ∑ q, finalUncomp.ofLp (s, q) • compN m L (ket q) := by
            conv_lhs => rw [← sum_smul_ket (condState s finalUncomp)]
            simp only [map_sum, map_smul, condState_apply]
          rw [hv, ofLp_sum]
          refine Finset.sum_congr rfl fun q _ ↦ by rw [ofLp_smul]
        · intro s' _ hs'
          refine Finset.sum_eq_zero fun q _ ↦ ?_
          dsimp only [Cext]
          rw [ket_prod_eq, tensorUnitary_prodState, LinearIsometryEquiv.coe_refl,
            id_eq, prodState_apply, ket_apply]; simp [hs'.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hc, LinearIsometryEquiv.norm_map]
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h1
    simpa [condState_apply] using h1
  rw [Finset.sum_congr rfl fun s _ ↦ hslice_norm s]
  have hfin_coord : ∀ (s : H) (D : Fin L → Option (ZMod m)) (x : ZMod m → Bool),
      finalUncomp.ofLp (s, D, x) =
        if h : ∀ z, (D z).isSome then
          ((1 / Real.sqrt ((m : ℝ) ^ L * (2 : ℝ) ^ m) : ℝ) : ℂ) *
            (C.run (phaseOracle (fun z ↦ Option.get (D z) (h z))
              (fun z ↦ x (Option.get (D z) (h z))))).ofLp s
        else 0 := by
    intro s D x
    have hlin : finalUncomp.ofLp (s, D, x) =
        (C.final (WithLp.toLp 2 fun k ↦ (uncompN C C.queries le_rfl).ofLp (k, D, x))).ofLp s := by
      dsimp [finalUncomp]
      conv_lhs => rw [← sum_smul_ket (uncompN C C.queries le_rfl)]
      simp only [map_sum, map_smul, ofLp_sum, ofLp_smul]
      rw [Fintype.sum_prod_type]
      have hterm : ∀ k : H, ∑ p : DbN, (uncompN C C.queries le_rfl).ofLp (k, p) *
            (tensorUnitary C.final (LinearIsometryEquiv.refl ℂ _) (ket (k, p))).ofLp (s, D, x) =
          (uncompN C C.queries le_rfl).ofLp (k, D, x) * (C.final (ket k)).ofLp s := fun k ↦ by
        rw [Finset.sum_eq_single (D, x)]
        · rw [ket_prod_eq, tensorUnitary_prodState]; simp [prodState_apply, ket_apply]
        · intro p _ hp
          rw [ket_prod_eq, tensorUnitary_prodState]; simp [prodState_apply, ket_apply, hp.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [Finset.sum_congr rfl fun k _ ↦ hterm k]
      have hexp : (WithLp.toLp 2 fun k ↦ (uncompN C C.queries le_rfl).ofLp (k, D, x)) =
          ∑ k : H, (uncompN C C.queries le_rfl).ofLp (k, D, x) • ket k := (sum_smul_ket _).symm
      rw [hexp, map_sum, ofLp_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, ofLp_smul]
    rw [hlin]
    split_ifs with hall
    · have hvec : (WithLp.toLp 2 fun k ↦ (uncompN C C.queries le_rfl).ofLp (k, D, x)) =
          ((1 / Real.sqrt ((m : ℝ) ^ L * (2 : ℝ) ^ m) : ℝ) : ℂ) •
            C.runPrefix (phaseOracle (fun z ↦ Option.get (D z) (hall z))
              (fun z ↦ x (Option.get (D z) (hall z)))) C.queries le_rfl := by
        ext k; rw [huncomp_coord C.queries le_rfl k D x]; split_ifs; rfl
      rw [hvec, map_smul, PiLp.smul_apply, smul_eq_mul, C.run_eq]
    · have hvec : (WithLp.toLp 2 fun k ↦ (uncompN C C.queries le_rfl).ofLp (k, D, x)) = 0 := by
        ext k; rw [huncomp_coord C.queries le_rfl k D x]; split_ifs; rfl
      rw [hvec, map_zero]; rfl
  have hsum_DbN : ∀ s : H, ∑ p : DbN, ‖finalUncomp.ofLp (s, p)‖ ^ 2 =
      (1 / ((m : ℝ) ^ L * (2 : ℝ) ^ m)) *
        ∑ g : Fin L → ZMod m, ∑ x : ZMod m → Bool,
          ‖(C.run (phaseOracle g (fun z ↦ x (g z)))).ofLp s‖ ^ 2 := by
    intro s
    rw [Fintype.sum_prod_type]
    have hsplit : ∑ D : Fin L → Option (ZMod m), ∑ x : ZMod m → Bool,
          ‖finalUncomp.ofLp (s, D, x)‖ ^ 2 =
        ∑ D ∈ Finset.univ.filter (fun D : Fin L → Option (ZMod m) ↦ ∀ z, (D z).isSome),
          ∑ x : ZMod m → Bool, ‖finalUncomp.ofLp (s, D, x)‖ ^ 2 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun D _ ↦ ?_
      by_cases hall : ∀ z, (D z).isSome
      · simp [hall]
      · simp only [hall, ite_false]
        exact Finset.sum_eq_zero fun x _ ↦ by
          rw [hfin_coord s D x]; split_ifs; simp
    rw [hsplit]
    let emb : (Fin L → ZMod m) → (Fin L → Option (ZMod m)) := fun g z ↦ some (g z)
    have hflt : (Finset.univ.filter fun D : Fin L → Option (ZMod m) ↦ ∀ z, (D z).isSome) =
        Finset.univ.image emb := by
      ext D
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro h; exact ⟨fun z ↦ Option.get (D z) (h z), funext fun z ↦ Option.some_get (h z)⟩
      · rintro ⟨g, rfl⟩ z; simp [emb]
    have hinj : Function.Injective emb := fun g₁ g₂ h ↦ funext fun z ↦
      Option.some.inj (congrFun h z)
    rw [hflt, Finset.sum_image (fun g₁ _ g₂ _ h ↦ hinj h), Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [hfin_coord s (emb g) x]
    have hall : ∀ z, (emb g z).isSome := fun _ ↦ rfl
    split_ifs
    simp only [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      div_pow, one_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ L * (2 : ℝ) ^ m)]
    rfl
  simp_rw [hsum_DbN, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦
    (C.acceptProb_eq_sum acc (phaseOracle g (fun z ↦ x (g z)))).symm

end Papers.arxiv_2608_00741

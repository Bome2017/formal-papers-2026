module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Wang, Guodong Zhou, "A Symmetric
   Counterexample to the Snashall--Solberg Conjecture", arXiv:2608.17706,
   https://arxiv.org/abs/2608.17706. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_17706.KoszulMorse

import Mathlib.Tactic.FinCases

/-!
# Perturbed Discrete Morse Contracting Homotopy for the Koszul Resolution

This module proves that the discrete Morse perturbation error `koszulErr K n` has radical
right-coefficients (`KoszulChainInRad`), squares to zero (`koszulErr_comp_koszulErr`), and hence
yields the exact contracting homotopy `koszulHomotopy K n = koszulHomotopy0 K n ∘ₗ (id + errₙ)`
on `KoszulChain K n`, together with its generator evaluations.

## Main definitions

* `Papers.arxiv_2608_17706.KoszulChainInRad`: radical right-coordinate predicate on
  `KoszulChain K n`.
* `Papers.arxiv_2608_17706.koszulHomotopy`: perturbed contracting homotopy `sₙ : Pₙ → P_{n+1}`.

## Main results

* `Papers.arxiv_2608_17706.koszulErr_mem_rad`: `koszulErr K n x` always lies in
  `KoszulChainInRad K n`.
* `Papers.arxiv_2608_17706.koszulErr_comp_koszulErr`,
  `Papers.arxiv_2608_17706.koszulErr_cube`: `errₙ ∘ errₙ = 0` and `errₙ³ = 0`.
* `Papers.arxiv_2608_17706.koszulDiff_koszulHomotopy_zero`,
  `Papers.arxiv_2608_17706.koszulDiff_koszulHomotopy_succ`: contracting homotopy equations
  `d₀ s₀ + σ ε = id` and `d_{n+1} s_{n+1} + sₙ dₙ = id`.
* `Papers.arxiv_2608_17706.koszulHomotopy_op_smul_koszulGen0₁`,
  `Papers.arxiv_2608_17706.koszulHomotopy_op_smul_koszulGen0₂`,
  `Papers.arxiv_2608_17706.koszulHomotopy_op_smul_koszulGenG`,
  `Papers.arxiv_2608_17706.koszulHomotopy_op_smul_koszulGenK`,
  `Papers.arxiv_2608_17706.koszulHomotopy_a_gen0orG`,
  `Papers.arxiv_2608_17706.koszulHomotopy_b_gen0orG`,
  `Papers.arxiv_2608_17706.koszulHomotopy_c_gen0₂`,
  `Papers.arxiv_2608_17706.koszulHomotopy_a_genK`,
  `Papers.arxiv_2608_17706.koszulHomotopy_b_genK`: explicit generator evaluations of
  `koszulHomotopy`.

## Axioms

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

Supports `thm:xu-snashall` (`Counterexample.tex`, lines 86--100)
by completing the contracting homotopy of the Koszul resolution `P_• → A → 0`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_17706

open MulOpposite

/-! ### 1. Radical-valued Koszul chains and nilpotence of `koszulErr` -/

/-- Predicate asserting that every right-`A` coordinate of `x : KoszulChain K n` lies in the
radical ideal `xuSnashallRad K`. -/
def KoszulChainInRad (K : Type*) [CommRing K] : (n : ℕ) → KoszulChain K n → Prop
  | 0, x =>
      (∀ idx : KoszulLeftBasis .one, (x.rep.1.toFun idx).1 ∈ xuSnashallRad K) ∧
        (∀ idx : KoszulLeftBasis .two, (x.rep.2.toFun idx).1 ∈ xuSnashallRad K)
  | n + 1, x =>
      (∀ (q : Fin (n + 2)) (idx : KoszulLeftBasis .one),
          ((x.rep.1 q).toFun idx).1 ∈ xuSnashallRad K) ∧
        (∀ idx : KoszulLeftBasis .one, (x.rep.2.toFun idx).1 ∈ xuSnashallRad K)

private theorem smul_K_mem_xuSnashallRad {K : Type*} [CommRing K] (c : K)
    {r : XuSnashallAlgebra K} (hr : r ∈ xuSnashallRad K) : c • r ∈ xuSnashallRad K := by
  rw [Algebra.smul_def]
  exact (xuSnashallRad K).mul_mem_left _ _ hr

private theorem zsmul_mem_xuSnashallRad {K : Type*} [CommRing K] (k : ℤ)
    {r : XuSnashallAlgebra K} (hr : r ∈ xuSnashallRad K) : k • r ∈ xuSnashallRad K := by
  rw [← Int.cast_smul_eq_zsmul K]
  exact smul_K_mem_xuSnashallRad (k : K) hr

private theorem sum_mem_xuSnashallRad {K : Type*} [CommRing K] {ι : Type*} (s : Finset ι)
    {f : ι → XuSnashallAlgebra K} (hf : ∀ i ∈ s, f i ∈ xuSnashallRad K) :
    ∑ i ∈ s, f i ∈ xuSnashallRad K := by
  classical
  induction s using Finset.induction with
  | empty => simp [(xuSnashallRad K).zero_mem]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (xuSnashallRad K).add_mem (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Zero chain belongs to `KoszulChainInRad`. -/
theorem koszulChainInRad_zero (K : Type*) [CommRing K] (n : ℕ) :
    KoszulChainInRad K n 0 := by
  cases n with
  | zero => exact ⟨fun _ ↦ by simp [(xuSnashallRad K).zero_mem],
      fun _ ↦ by simp [(xuSnashallRad K).zero_mem]⟩
  | succ _ => exact ⟨fun _ _ ↦ by simp [(xuSnashallRad K).zero_mem],
      fun _ ↦ by simp [(xuSnashallRad K).zero_mem]⟩

/-- `KoszulChainInRad` is closed under addition. -/
theorem koszulChainInRad_add {K : Type*} [CommRing K] {n : ℕ} {x y : KoszulChain K n}
    (hx : KoszulChainInRad K n x) (hy : KoszulChainInRad K n y) :
    KoszulChainInRad K n (x + y) := by
  cases n with
  | zero => exact ⟨fun i ↦ by simpa using (xuSnashallRad K).add_mem (hx.1 i) (hy.1 i),
      fun i ↦ by simpa using (xuSnashallRad K).add_mem (hx.2 i) (hy.2 i)⟩
  | succ _ => exact ⟨fun q i ↦ by simpa using (xuSnashallRad K).add_mem (hx.1 q i) (hy.1 q i),
      fun i ↦ by simpa using (xuSnashallRad K).add_mem (hx.2 i) (hy.2 i)⟩

/-- `KoszulChainInRad` is closed under negation. -/
theorem koszulChainInRad_neg {K : Type*} [CommRing K] {n : ℕ} {x : KoszulChain K n}
    (hx : KoszulChainInRad K n x) : KoszulChainInRad K n (-x) := by
  cases n with
  | zero => exact ⟨fun i ↦ by simpa using (xuSnashallRad K).neg_mem (hx.1 i),
      fun i ↦ by simpa using (xuSnashallRad K).neg_mem (hx.2 i)⟩
  | succ _ => exact ⟨fun q i ↦ by simpa using (xuSnashallRad K).neg_mem (hx.1 q i),
      fun i ↦ by simpa using (xuSnashallRad K).neg_mem (hx.2 i)⟩

/-- `KoszulChainInRad` is closed under subtraction. -/
theorem koszulChainInRad_sub {K : Type*} [CommRing K] {n : ℕ} {x y : KoszulChain K n}
    (hx : KoszulChainInRad K n x) (hy : KoszulChainInRad K n y) :
    KoszulChainInRad K n (x - y) := by
  rw [sub_eq_add_neg]; exact koszulChainInRad_add hx (koszulChainInRad_neg hy)

/-- `KoszulChainInRad` is closed under `ℤ`-scaling. -/
theorem koszulChainInRad_zsmul {K : Type*} [CommRing K] {n : ℕ} (k : ℤ) {x : KoszulChain K n}
    (hx : KoszulChainInRad K n x) : KoszulChainInRad K n (k • x) := by
  cases n with
  | zero => exact ⟨fun i ↦ by simpa using zsmul_mem_xuSnashallRad k (hx.1 i),
      fun i ↦ by simpa using zsmul_mem_xuSnashallRad k (hx.2 i)⟩
  | succ _ => exact ⟨fun q i ↦ by simpa using zsmul_mem_xuSnashallRad k (hx.1 q i),
      fun i ↦ by simpa using zsmul_mem_xuSnashallRad k (hx.2 i)⟩

/-- `KoszulChainInRad` is closed under left `A`-action. -/
theorem koszulChainInRad_smul_left {K : Type*} [CommRing K] {n : ℕ} (a : XuSnashallAlgebra K)
    {x : KoszulChain K n} (hx : KoszulChainInRad K n x) : KoszulChainInRad K n (a • x) := by
  cases n with
  | zero =>
    refine ⟨fun b' ↦ ?_, fun b' ↦ ?_⟩
    · simp only [KoszulChain.rep_zero_smul, Prod.smul_fst, BimodSummand.toFun_smul,
        Submodule.coe_sum, SetLike.val_smul]
      exact sum_mem_xuSnashallRad _ fun idx _ ↦ smul_K_mem_xuSnashallRad _ (hx.1 idx)
    · simp only [KoszulChain.rep_zero_smul, Prod.smul_snd, BimodSummand.toFun_smul,
        Submodule.coe_sum, SetLike.val_smul]
      exact sum_mem_xuSnashallRad _ fun idx _ ↦ smul_K_mem_xuSnashallRad _ (hx.2 idx)
  | succ _ =>
    refine ⟨fun q b' ↦ ?_, fun b' ↦ ?_⟩
    · simp only [KoszulChain.rep_succ_smul, Prod.smul_fst, Pi.smul_apply,
        BimodSummand.toFun_smul, Submodule.coe_sum, SetLike.val_smul]
      exact sum_mem_xuSnashallRad _ fun idx _ ↦ smul_K_mem_xuSnashallRad _ (hx.1 q idx)
    · simp only [KoszulChain.rep_succ_smul, Prod.smul_snd, BimodSummand.toFun_smul,
        Submodule.coe_sum, SetLike.val_smul]
      exact sum_mem_xuSnashallRad _ fun idx _ ↦ smul_K_mem_xuSnashallRad _ (hx.2 idx)

/-- `KoszulChainInRad` is closed under right `A`-action. -/
theorem koszulChainInRad_smul_right {K : Type*} [CommRing K] {n : ℕ} (y : XuSnashallAlgebra K)
    {x : KoszulChain K n} (hx : KoszulChainInRad K n x) : KoszulChainInRad K n (op y • x) := by
  cases n with
  | zero => exact ⟨fun i ↦ by simpa using (xuSnashallRad K).mul_mem_right _ _ (hx.1 i),
      fun i ↦ by simpa using (xuSnashallRad K).mul_mem_right _ _ (hx.2 i)⟩
  | succ _ => exact ⟨fun q i ↦ by simpa using (xuSnashallRad K).mul_mem_right _ _ (hx.1 q i),
      fun i ↦ by simpa using (xuSnashallRad K).mul_mem_right _ _ (hx.2 i)⟩

/-- Right multiplication by any element of `xuSnashallRad K` lands in `KoszulChainInRad`. -/
theorem koszulChainInRad_op_smul_of_mem {K : Type*} [CommRing K] {n : ℕ}
    {y : XuSnashallAlgebra K} (hy : y ∈ xuSnashallRad K) (x : KoszulChain K n) :
    KoszulChainInRad K n (op y • x) := by
  cases n with
  | zero => exact ⟨fun i ↦ by simpa using (xuSnashallRad K).mul_mem_left _ _ hy,
      fun i ↦ by simpa using (xuSnashallRad K).mul_mem_left _ _ hy⟩
  | succ _ => exact ⟨fun q i ↦ by simpa using (xuSnashallRad K).mul_mem_left _ _ hy,
      fun i ↦ by simpa using (xuSnashallRad K).mul_mem_left _ _ hy⟩

/-- `KoszulChainInRad` is closed under finite sums. -/
theorem koszulChainInRad_sum {K : Type*} [CommRing K] {n : ℕ} {ι : Type*} (s : Finset ι)
    {g : ι → KoszulChain K n} (hg : ∀ i ∈ s, KoszulChainInRad K n (g i)) :
    KoszulChainInRad K n (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using koszulChainInRad_zero K n
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact koszulChainInRad_add (hg a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

/-- Every value of `koszulErr K n` has radical right-`A` coordinates. -/
theorem koszulErr_mem_rad (K : Type*) [CommRing K] (n : ℕ) (x : KoszulChain K n) :
    KoszulChainInRad K n (koszulErr K n x) := by
  cases n with
  | zero =>
    rw [koszulChain_zero_eq_sum x, map_add, map_sum, map_sum]
    refine koszulChainInRad_add
      (koszulChainInRad_sum _ fun idx _ ↦ ?_) (koszulChainInRad_sum _ fun idx _ ↦ ?_)
    · rw [← op_smul_left_smul, koszulErr_smul_right, koszulErr_zero_one]
      cases idx
      · simp [koszulChainInRad_zero]
      · simp [koszulChainInRad_zero]
      · simp [koszulChainInRad_zero]
      · exact koszulChainInRad_smul_right _ <| koszulChainInRad_sub
          (koszulChainInRad_op_smul_of_mem a_mem_xuSnashallRad _)
          (koszulChainInRad_op_smul_of_mem ab_mem_xuSnashallRad _)
    · rw [← op_smul_left_smul, koszulErr_smul_right, koszulErr_zero_two]
      cases idx
      · simp [koszulChainInRad_zero]
      · simp [koszulChainInRad_zero]
      · exact koszulChainInRad_smul_right _ <| koszulChainInRad_sub
          (koszulChainInRad_op_smul_of_mem c_mem_xuSnashallRad _)
          (koszulChainInRad_op_smul_of_mem bc_mem_xuSnashallRad _)
  | succ m =>
    rw [koszulChain_succ_eq_sum m x]; simp only [map_add, map_sum]
    refine koszulChainInRad_add
      (koszulChainInRad_sum _ fun q _ ↦ koszulChainInRad_sum _ fun idx _ ↦ ?_)
      (koszulChainInRad_sum _ fun idx _ ↦ ?_)
    · rw [← op_smul_left_smul, koszulErr_smul_right, koszulErr_succ_genG]
      cases idx
      · simp [koszulChainInRad_zero]
      · dsimp only; split_ifs
        · exact koszulChainInRad_smul_right _
            (koszulChainInRad_op_smul_of_mem a_mem_xuSnashallRad _)
        · simp [koszulChainInRad_zero]
      · dsimp only; split_ifs
        · exact koszulChainInRad_smul_right _
            (koszulChainInRad_op_smul_of_mem a_mem_xuSnashallRad _)
        · simp [koszulChainInRad_zero]
      · dsimp only; split_ifs
        · exact koszulChainInRad_smul_right _
            (koszulChainInRad_op_smul_of_mem a_mem_xuSnashallRad _)
        · simp [koszulChainInRad_zero]
    · rw [← op_smul_left_smul, koszulErr_smul_right, koszulErr_succ_genK]
      cases idx
      · simp [koszulChainInRad_zero]
      · simp [koszulChainInRad_zero]
      · dsimp only; split_ifs
        · subst_vars
          exact koszulChainInRad_smul_right _
            (koszulChainInRad_op_smul_of_mem c_mem_xuSnashallRad _)
        · simp [koszulChainInRad_zero]
      · simp [koszulChainInRad_zero]

private theorem koszulErr_twice_zero_one (K : Type*) [CommRing K] (idx : KoszulLeftBasis .one) :
    koszulErr K 0 (koszulErr K 0 (leftBasisVal K .one idx • koszulGen0₁ K)) = 0 := by
  rw [koszulErr_zero_one]
  cases idx
  · simp
  · simp
  · simp
  · rw [map_sub, koszulErr_smul_right, koszulErr_smul_right, ← leftBasisVal_one_b,
      koszulErr_zero_one, ← e₁_smul_koszulGen0₁ K, ← leftBasisVal_one_e1, koszulErr_zero_one]
    simp

private theorem koszulErr_twice_zero_two (K : Type*) [CommRing K] (idx : KoszulLeftBasis .two) :
    koszulErr K 0 (koszulErr K 0 (leftBasisVal K .two idx • koszulGen0₂ K)) = 0 := by
  rw [koszulErr_zero_two]
  cases idx
  · simp
  · simp
  · rw [map_sub, koszulErr_smul_right, koszulErr_smul_right, ← leftBasisVal_one_b,
      koszulErr_zero_one, ← e₁_smul_koszulGen0₁ K, ← leftBasisVal_one_e1, koszulErr_zero_one]
    simp

private theorem koszulErr_twice_succ_genG (K : Type*) [CommRing K] (n : ℕ) (q : Fin (n + 2))
    (idx : KoszulLeftBasis .one) :
    koszulErr K (n + 1) (koszulErr K (n + 1) (leftBasisVal K .one idx • koszulGenG K (n + 1) q)) =
      0 := by
  rw [koszulErr_succ_genG]
  cases idx
  · simp
  · dsimp only; split_ifs
    · rw [koszulErr_smul_right, ← e₁_smul_koszulGenG K (n + 1) q, ← leftBasisVal_one_e1,
        koszulErr_succ_genG, smul_zero]
    · simp
  · dsimp only; split_ifs
    · rw [koszulErr_smul_right, ← e₁_smul_koszulGenG K (n + 1) ⟨n + 1, by omega⟩,
        ← leftBasisVal_one_e1, koszulErr_succ_genG, smul_zero]
    · simp
  · dsimp only; split_ifs with hq
    · rw [koszulErr_smul_right, ← leftBasisVal_one_b, koszulErr_succ_genG]
      dsimp only; rw [ite_eq_right_iff.mpr fun h ↦ by omega, smul_zero]
    · simp

private theorem koszulErr_twice_succ_genK (K : Type*) [CommRing K] (n : ℕ)
    (idx : KoszulLeftBasis .one) :
    koszulErr K (n + 1) (koszulErr K (n + 1) (leftBasisVal K .one idx • koszulGenK K (n + 1))) =
      0 := by
  rw [koszulErr_succ_genK]
  cases idx
  · simp
  · simp
  · dsimp only; split_ifs with hn
    · subst hn
      rw [koszulErr_smul_right, ← e₁_smul_koszulGenG K 1 1, ← leftBasisVal_one_e1,
        koszulErr_succ_genG, smul_zero]
    · simp
  · simp

/-- Square-zero identity `errₙ ∘ errₙ = 0` for the perturbation error `koszulErr`. -/
theorem koszulErr_comp_koszulErr (K : Type*) [CommRing K] (n : ℕ) :
    koszulErr K n ∘ₗ koszulErr K n = 0 := by
  apply LinearMap.ext; intro x
  rw [LinearMap.comp_apply, LinearMap.zero_apply]
  cases n with
  | zero =>
    rw [koszulChain_zero_eq_sum x]; simp only [map_add, map_sum]
    have h1 : (∑ idx : KoszulLeftBasis .one,
        koszulErr K 0 (koszulErr K 0
          (leftBasisVal K .one idx • (op (x.rep.1.toFun idx).1 • koszulGen0₁ K)))) = 0 :=
      Finset.sum_eq_zero fun idx _ ↦ by
        rw [← op_smul_left_smul, koszulErr_smul_right, koszulErr_smul_right,
          koszulErr_twice_zero_one, smul_zero]
    have h2 : (∑ idx : KoszulLeftBasis .two,
        koszulErr K 0 (koszulErr K 0
          (leftBasisVal K .two idx • (op (x.rep.2.toFun idx).1 • koszulGen0₂ K)))) = 0 :=
      Finset.sum_eq_zero fun idx _ ↦ by
        rw [← op_smul_left_smul, koszulErr_smul_right, koszulErr_smul_right,
          koszulErr_twice_zero_two, smul_zero]
    rw [h1, h2, add_zero]
  | succ m =>
    rw [koszulChain_succ_eq_sum m x]; simp only [map_add, map_sum]
    have h1 : (∑ q : Fin (m + 2), ∑ idx : KoszulLeftBasis .one,
        koszulErr K (m + 1) (koszulErr K (m + 1)
          (leftBasisVal K .one idx • (op ((x.rep.1 q).toFun idx).1 •
            koszulGenG K (m + 1) q)))) = 0 :=
      Finset.sum_eq_zero fun q _ ↦ Finset.sum_eq_zero fun idx _ ↦ by
        rw [← op_smul_left_smul, koszulErr_smul_right, koszulErr_smul_right,
          koszulErr_twice_succ_genG, smul_zero]
    have h2 : (∑ idx : KoszulLeftBasis .one,
        koszulErr K (m + 1) (koszulErr K (m + 1)
          (leftBasisVal K .one idx • (op (x.rep.2.toFun idx).1 •
            koszulGenK K (m + 1))))) = 0 :=
      Finset.sum_eq_zero fun idx _ ↦ by
        rw [← op_smul_left_smul, koszulErr_smul_right, koszulErr_smul_right,
          koszulErr_twice_succ_genK, smul_zero]
    rw [h1, h2, add_zero]

/-- Pointwise square-zero identity `errₙ (errₙ x) = 0`. -/
theorem koszulErr_apply_koszulErr (K : Type*) [CommRing K] (n : ℕ) (x : KoszulChain K n) :
    koszulErr K n (koszulErr K n x) = 0 :=
  LinearMap.congr_fun (koszulErr_comp_koszulErr K n) x

/-- Cube-zero identity `errₙ³ x = 0`. -/
theorem koszulErr_cube (K : Type*) [CommRing K] (n : ℕ) (x : KoszulChain K n) :
    koszulErr K n (koszulErr K n (koszulErr K n x)) = 0 :=
  koszulErr_apply_koszulErr K n (koszulErr K n x)

/-! ### 2. Perturbed contracting homotopy `koszulHomotopy` and generator evaluations -/

/-- Perturbed right-`A`-linear contracting homotopy `sₙ = s⁰ₙ ∘ (id + errₙ) : Pₙ → P_{n+1}`. -/
noncomputable def koszulHomotopy (K : Type*) [CommRing K] (n : ℕ) :
    KoszulChain K n →ₗ[K] KoszulChain K (n + 1) :=
  koszulHomotopy0 K n ∘ₗ (LinearMap.id + koszulErr K n)

/-- Application formula for `koszulHomotopy`. -/
theorem koszulHomotopy_apply {K : Type*} [CommRing K] (n : ℕ) (x : KoszulChain K n) :
    koszulHomotopy K n x = koszulHomotopy0 K n (x + koszulErr K n x) := by rfl

/-- Right `A`-linearity of `koszulHomotopy`. -/
theorem koszulHomotopy_smul_right (K : Type*) [CommRing K] (n : ℕ) (y : XuSnashallAlgebra K)
    (x : KoszulChain K n) :
    koszulHomotopy K n (op y • x) = op y • koszulHomotopy K n x := by
  rw [koszulHomotopy_apply, koszulErr_smul_right, ← smul_add, koszulHomotopy0_smul_right,
    ← koszulHomotopy_apply]

/-- Degree-`0` homotopy identity `d₀ (s₀ x) + σ (ε x) = x`. -/
theorem koszulDiff_koszulHomotopy_zero (K : Type*) [CommRing K] (x : KoszulChain K 0) :
    koszulDiff K 0 (koszulHomotopy K 0 x) + koszulSec K (koszulAug K x) = x := by
  let y := x + koszulErr K 0 x
  have hy : koszulErr K 0 y = koszulErr K 0 x := by
    rw [map_add, koszulErr_apply_koszulErr, add_zero]
  have ha : koszulAug K y = koszulAug K x := by
    have hae : koszulAug K (koszulErr K 0 x) = 0 :=
      LinearMap.congr_fun (koszulAug_comp_koszulErr K) x
    rw [map_add, hae, add_zero]
  have herr := koszulErr_zero_apply y
  rw [koszulHomotopy_apply, ← ha]
  calc
    koszulDiff K 0 (koszulHomotopy0 K 0 y) + koszulSec K (koszulAug K y)
      = y - (y - (koszulDiff K 0 (koszulHomotopy0 K 0 y) + koszulSec K (koszulAug K y))) :=
        (sub_sub_cancel _ _).symm
    _ = y - koszulErr K 0 y := by rw [← herr]
    _ = x := by rw [hy, add_sub_cancel_right]

/-- Degree-`0` homotopy identity `d₀ ∘ s₀ + σ ∘ ε = id` as linear maps. -/
theorem koszulDiff_comp_koszulHomotopy_zero (K : Type*) [CommRing K] :
    koszulDiff K 0 ∘ₗ koszulHomotopy K 0 + koszulSec K ∘ₗ koszulAug K = LinearMap.id :=
  LinearMap.ext (koszulDiff_koszulHomotopy_zero K)

/-- Positive-degree homotopy identity `d_{n+1} (s_{n+1} x) + sₙ (dₙ x) = x`. -/
theorem koszulDiff_koszulHomotopy_succ (K : Type*) [CommRing K] (n : ℕ)
    (x : KoszulChain K (n + 1)) :
    koszulDiff K (n + 1) (koszulHomotopy K (n + 1) x) + koszulHomotopy K n (koszulDiff K n x) =
      x := by
  let y := x + koszulErr K (n + 1) x
  have hy : koszulErr K (n + 1) y = koszulErr K (n + 1) x := by
    rw [map_add, koszulErr_apply_koszulErr, add_zero]
  have hd : koszulDiff K n y = koszulDiff K n x + koszulErr K n (koszulDiff K n x) := by
    have hde : koszulDiff K n (koszulErr K (n + 1) x) = koszulErr K n (koszulDiff K n x) :=
      LinearMap.congr_fun (koszulDiff_comp_koszulErr K n) x
    rw [map_add, hde]
  have herr := koszulErr_succ_apply n y
  rw [koszulHomotopy_apply, koszulHomotopy_apply, ← hd]
  calc
    koszulDiff K (n + 1) (koszulHomotopy0 K (n + 1) y) + koszulHomotopy0 K n (koszulDiff K n y)
      = y - (y - (koszulDiff K (n + 1) (koszulHomotopy0 K (n + 1) y) +
          koszulHomotopy0 K n (koszulDiff K n y))) := (sub_sub_cancel _ _).symm
    _ = y - koszulErr K (n + 1) y := by rw [← herr]
    _ = x := by rw [hy, add_sub_cancel_right]

/-- Positive-degree homotopy identity `d_{n+1} ∘ s_{n+1} + sₙ ∘ dₙ = id` as linear maps. -/
theorem koszulDiff_comp_koszulHomotopy_succ (K : Type*) [CommRing K] (n : ℕ) :
    koszulDiff K (n + 1) ∘ₗ koszulHomotopy K (n + 1) + koszulHomotopy K n ∘ₗ koszulDiff K n =
      LinearMap.id :=
  LinearMap.ext (koszulDiff_koszulHomotopy_succ K n)

/-- `koszulHomotopy K 0 (op y • koszulGen0₁ K) = 0`. -/
theorem koszulHomotopy_op_smul_koszulGen0₁ (K : Type*) [CommRing K] (y : XuSnashallAlgebra K) :
    koszulHomotopy K 0 (op y • koszulGen0₁ K) = 0 := by
  rw [koszulHomotopy_smul_right, koszulHomotopy_apply, ← e₁_smul_koszulGen0₁ K,
    ← leftBasisVal_one_e1, koszulErr_zero_one, add_zero, leftBasisVal_one_e1,
    e₁_smul_koszulGen0₁, ← koszulGenG_zero K 0, koszulHomotopy0_e1_gen0orG, smul_zero]

/-- `koszulHomotopy K 0 (op y • koszulGen0₂ K) = 0`. -/
theorem koszulHomotopy_op_smul_koszulGen0₂ (K : Type*) [CommRing K] (y : XuSnashallAlgebra K) :
    koszulHomotopy K 0 (op y • koszulGen0₂ K) = 0 := by
  rw [koszulHomotopy_smul_right, koszulHomotopy_apply, ← e₂_smul_koszulGen0₂ K,
    ← leftBasisVal_two_e2, koszulErr_zero_two, add_zero, leftBasisVal_two_e2,
    e₂_smul_koszulGen0₂, koszulHomotopy0_e2_gen0₂, smul_zero]

/-- `koszulHomotopy K n (op y • koszulGenG K n q) = 0`. -/
theorem koszulHomotopy_op_smul_koszulGenG (K : Type*) [CommRing K] (n : ℕ) (q : Fin (n + 1))
    (y : XuSnashallAlgebra K) :
    koszulHomotopy K n (op y • koszulGenG K n q) = 0 := by
  cases n with
  | zero => rw [koszulGenG_zero]; exact koszulHomotopy_op_smul_koszulGen0₁ K y
  | succ m =>
    rw [koszulHomotopy_smul_right, koszulHomotopy_apply, ← e₁_smul_koszulGenG K (m + 1) q,
      ← leftBasisVal_one_e1, koszulErr_succ_genG, add_zero, leftBasisVal_one_e1,
      e₁_smul_koszulGenG, ← koszulGen0orG_def, koszulHomotopy0_e1_gen0orG, smul_zero]

/-- `koszulHomotopy K (n + 1) (op y • koszulGenK K (n + 1)) = 0`. -/
theorem koszulHomotopy_op_smul_koszulGenK (K : Type*) [CommRing K] (n : ℕ)
    (y : XuSnashallAlgebra K) :
    koszulHomotopy K (n + 1) (op y • koszulGenK K (n + 1)) = 0 := by
  rw [koszulHomotopy_smul_right, koszulHomotopy_apply, ← e₁_smul_koszulGenK K (n + 1),
    ← leftBasisVal_one_e1, koszulErr_succ_genK, add_zero, leftBasisVal_one_e1,
    e₁_smul_koszulGenK, koszulHomotopy0_e1_genK, smul_zero]

/-- `koszulHomotopy K 0 (koszulGen0₁ K) = 0`. -/
theorem koszulHomotopy_koszulGen0₁ (K : Type*) [CommRing K] :
    koszulHomotopy K 0 (koszulGen0₁ K) = 0 := by
  simpa using koszulHomotopy_op_smul_koszulGen0₁ K 1

/-- `koszulHomotopy K 0 (koszulGen0₂ K) = 0`. -/
theorem koszulHomotopy_koszulGen0₂ (K : Type*) [CommRing K] :
    koszulHomotopy K 0 (koszulGen0₂ K) = 0 := by
  simpa using koszulHomotopy_op_smul_koszulGen0₂ K 1

/-- `koszulHomotopy K n (koszulGenG K n q) = 0`. -/
theorem koszulHomotopy_koszulGenG (K : Type*) [CommRing K] (n : ℕ) (q : Fin (n + 1)) :
    koszulHomotopy K n (koszulGenG K n q) = 0 := by
  simpa using koszulHomotopy_op_smul_koszulGenG K n q 1

/-- `koszulHomotopy K (n + 1) (koszulGenK K (n + 1)) = 0`. -/
theorem koszulHomotopy_koszulGenK (K : Type*) [CommRing K] (n : ℕ) :
    koszulHomotopy K (n + 1) (koszulGenK K (n + 1)) = 0 := by
  simpa using koszulHomotopy_op_smul_koszulGenK K n 1

/-- `koszulHomotopy K n (a • koszulGen0orG K n q) = koszulGenG K (n + 1) ⟨q, _⟩`. -/
theorem koszulHomotopy_a_gen0orG (K : Type*) [CommRing K] (n : ℕ) (q : Fin (n + 1)) :
    koszulHomotopy K n (XuSnashallAlgebra.a (K := K) • koszulGen0orG K n q) =
      koszulGenG K (n + 1) ⟨q, Nat.lt_succ_of_lt q.isLt⟩ := by
  cases n with
  | zero =>
    fin_cases q; dsimp
    rw [koszulHomotopy_apply, koszulGen0orG_def, koszulGenG_zero, ← leftBasisVal_one_a,
      koszulErr_zero_one, add_zero, leftBasisVal_one_a, ← koszulGenG_zero K 0,
      ← koszulGen0orG_def, koszulHomotopy0_a_gen0orG]
    simp
  | succ m =>
    rw [koszulHomotopy_apply, koszulGen0orG_def, ← leftBasisVal_one_a, koszulErr_succ_genG,
      leftBasisVal_one_a, map_add, ← koszulGen0orG_def, koszulHomotopy0_a_gen0orG]
    by_cases hqs : (q : ℕ) = m + 1
    · simp [hqs, koszulHomotopy0_smul_right, ← koszulGen0orG_def, koszulHomotopy0_e1_gen0orG]
    · simp [hqs]

/-- `koszulHomotopy K n (b • koszulGen0orG K n q)`. -/
theorem koszulHomotopy_b_gen0orG (K : Type*) [CommRing K] (n : ℕ) (q : Fin (n + 1)) :
    koszulHomotopy K n (XuSnashallAlgebra.b (K := K) • koszulGen0orG K n q) =
      if (q : ℕ) = n then koszulGenG K (n + 1) ⟨q + 1, by omega⟩ else 0 := by
  cases n with
  | zero =>
    fin_cases q; dsimp
    rw [koszulHomotopy_apply, koszulGen0orG_def, koszulGenG_zero, ← leftBasisVal_one_b,
      koszulErr_zero_one, add_zero, leftBasisVal_one_b, ← koszulGenG_zero K 0,
      ← koszulGen0orG_def, koszulHomotopy0_b_gen0orG]
    simp
  | succ m =>
    rw [koszulHomotopy_apply, koszulGen0orG_def, ← leftBasisVal_one_b, koszulErr_succ_genG,
      leftBasisVal_one_b, map_add, ← koszulGen0orG_def, koszulHomotopy0_b_gen0orG]
    by_cases hqm : (q : ℕ) = m <;> by_cases hqs : (q : ℕ) = m + 1
    · omega
    · simp [hqm, koszulHomotopy0_smul_right, ← koszulGen0orG_def, koszulHomotopy0_e1_gen0orG]
    · simp [hqs]
    · simp [hqm, hqs]

/-- `koszulHomotopy K 0 (c • koszulGen0₂ K) = koszulGenK K 1`. -/
theorem koszulHomotopy_c_gen0₂ (K : Type*) [CommRing K] :
    koszulHomotopy K 0 (XuSnashallAlgebra.c (K := K) • koszulGen0₂ K) = koszulGenK K 1 := by
  rw [koszulHomotopy_apply, ← leftBasisVal_two_c, koszulErr_zero_two, add_zero,
    leftBasisVal_two_c, koszulHomotopy0_c_gen0₂]

/-- `koszulHomotopy K (n + 1) (a • koszulGenK K (n + 1)) = koszulGenK K (n + 2)`. -/
theorem koszulHomotopy_a_genK (K : Type*) [CommRing K] (n : ℕ) :
    koszulHomotopy K (n + 1) (XuSnashallAlgebra.a (K := K) • koszulGenK K (n + 1)) =
      koszulGenK K (n + 2) := by
  rw [koszulHomotopy_apply, ← leftBasisVal_one_a, koszulErr_succ_genK, add_zero,
    leftBasisVal_one_a, koszulHomotopy0_a_genK]

/-- `koszulHomotopy K (n + 1) (b • koszulGenK K (n + 1)) = 0`. -/
theorem koszulHomotopy_b_genK (K : Type*) [CommRing K] (n : ℕ) :
    koszulHomotopy K (n + 1) (XuSnashallAlgebra.b (K := K) • koszulGenK K (n + 1)) = 0 := by
  rw [koszulHomotopy_apply, ← leftBasisVal_one_b, koszulErr_succ_genK, leftBasisVal_one_b,
    map_add, koszulHomotopy0_b_genK, zero_add]
  dsimp only; split_ifs with hn
  · subst hn; rw [koszulHomotopy0_smul_right, ← koszulGen0orG_def K 1 1,
      koszulHomotopy0_e1_gen0orG, smul_zero]
  · simp

/-- `a • koszulGen0₂ K = 0`. -/
theorem a_smul_koszulGen0₂ (K : Type*) [CommRing K] :
    (XuSnashallAlgebra.a : XuSnashallAlgebra K) • koszulGen0₂ K = 0 := by
  rw [← e₂_smul_koszulGen0₂ K, ← mul_smul, XuSnashallAlgebra.a_mul_e₂, zero_smul]

/-- `b • koszulGen0₂ K = 0`. -/
theorem b_smul_koszulGen0₂ (K : Type*) [CommRing K] :
    (XuSnashallAlgebra.b : XuSnashallAlgebra K) • koszulGen0₂ K = 0 := by
  rw [← e₂_smul_koszulGen0₂ K, ← mul_smul, XuSnashallAlgebra.b_mul_e₂, zero_smul]

/-- `c • koszulGen0₁ K = 0`. -/
theorem c_smul_koszulGen0₁ (K : Type*) [CommRing K] :
    (XuSnashallAlgebra.c : XuSnashallAlgebra K) • koszulGen0₁ K = 0 := by
  rw [← e₁_smul_koszulGen0₁ K, ← mul_smul, XuSnashallAlgebra.c_mul_e₁, zero_smul]

/-- `c • koszulGenG K m q = 0`. -/
theorem c_smul_koszulGenG (K : Type*) [CommRing K] (m : ℕ) (q : Fin (m + 1)) :
    (XuSnashallAlgebra.c : XuSnashallAlgebra K) • koszulGenG K m q = 0 := by
  rw [← e₁_smul_koszulGenG K m q, ← mul_smul, XuSnashallAlgebra.c_mul_e₁, zero_smul]

/-- `c • koszulGenK K m = 0`. -/
theorem c_smul_koszulGenK (K : Type*) [CommRing K] (m : ℕ) :
    (XuSnashallAlgebra.c : XuSnashallAlgebra K) • koszulGenK K m = 0 := by
  rw [← e₁_smul_koszulGenK K m, ← mul_smul, XuSnashallAlgebra.c_mul_e₁, zero_smul]

end Papers.arxiv_2608_17706

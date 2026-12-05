module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Linghao Zhang, Ioana Dumitriu, and Jiawang Nie,
"Rank One Completion for Higher Order Tensors", arXiv:2604.23104 (v1),
https://arxiv.org/abs/2604.23104. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.LinearAlgebra.TensorProduct.OuterProduct
public import Mathlib.Order.PiLex
public import Papers.arxiv_2604_23104.ExtractableMatrix
public import Papers.arxiv_2604_23104.ModeLeastSquares
public import Papers.arxiv_2604_23104.SingularValueGap

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rank-One Determinable Tensors, Mode Flattening, and Unique Completion

Partially observed higher-order tensors, mode-`k` matricization and reshaping, recursive rank-one
determinability, and uniqueness of rank-one tensor completion under standard Lean axioms.

## Source correspondence

Formalizes Sections 1 and 3 of `arXiv:2604.23104v1`:
* `\label{tc_comp}`, `\label{detX}` (lines 279–314): `IsTensorRankOneCompletion`,
  `IsTensorRankOneCompletable`, `HasUniqueTensorRankOneCompletion`,
  `cubic_minor_eq_zero_of_isTensorRankOneCompletion`.
* `\label{vec_i}`–`\label{gm_k}` (lines 915–993): `FlatRowIdx`, `flatMatrix`, `flatObs`,
  `flatSysMatrix`, `reshapeEquiv`, `reshapeObsSet`, `reshapeObsTensor`.
* Definition 3.1, Definition 3.4, and Theorem 3.5
  (`\label{thm:det-->unique_comp}`, lines 996–1009, 1172–1247): `IsRankOneDeterminable`,
  `IsModeFull`, `hasUniqueTensorRankOneCompletion_of_isRankOneDeterminable`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_23104

open Matrix PaperLib.Matrix
open scoped InnerProductSpace

section TensorCompletion
variable {m : ℕ} {n : Fin m → ℕ}
section Semiring
variable {R : Type*} [CommSemiring R]
/-- Factor vectors `u` form a *rank-one completion* of `(A, Ω)` if `A = outerProd u` on `Ω`. -/
def IsTensorRankOneCompletion (A : ((t : Fin m) → Fin (n t)) → R)
    (Ω : Finset ((t : Fin m) → Fin (n t))) (u : (t : Fin m) → Fin (n t) → R) : Prop :=
  ∀ idx ∈ Ω, A idx = outerProd u idx
@[simp, grind =] theorem isTensorRankOneCompletion_iff {A : ((t : Fin m) → Fin (n t)) → R}
    {Ω : Finset ((t : Fin m) → Fin (n t))} {u : (t : Fin m) → Fin (n t) → R} :
    IsTensorRankOneCompletion A Ω u ↔ ∀ idx ∈ Ω, A idx = outerProd u idx := Iff.rfl
/-- `(A, Ω)` is *rank-one completable* if it admits a rank-one completion `u`. -/
def IsTensorRankOneCompletable (A : ((t : Fin m) → Fin (n t)) → R)
    (Ω : Finset ((t : Fin m) → Fin (n t))) : Prop := ∃ u, IsTensorRankOneCompletion A Ω u
@[simp, grind =] theorem isTensorRankOneCompletable_iff {A : ((t : Fin m) → Fin (n t)) → R}
    {Ω : Finset ((t : Fin m) → Fin (n t))} :
    IsTensorRankOneCompletable A Ω ↔ ∃ u, IsTensorRankOneCompletion A Ω u := Iff.rfl
/-- `(A, Ω)` has a *unique rank-one completion* up to nonzero modewise scalar factors. -/
def HasUniqueTensorRankOneCompletion (A : ((t : Fin m) → Fin (n t)) → R)
    (Ω : Finset ((t : Fin m) → Fin (n t))) : Prop :=
  IsTensorRankOneCompletable A Ω ∧ ∀ u v, IsTensorRankOneCompletion A Ω u →
    IsTensorRankOneCompletion A Ω v → ∀ t : Fin m, ∃ α : R, α ≠ 0 ∧ u t = α • v t
@[simp, grind =] theorem hasUniqueTensorRankOneCompletion_iff {A : ((t : Fin m) → Fin (n t)) → R}
    {Ω : Finset ((t : Fin m) → Fin (n t))} :
    HasUniqueTensorRankOneCompletion A Ω ↔ IsTensorRankOneCompletable A Ω ∧ ∀ u v,
      IsTensorRankOneCompletion A Ω u → IsTensorRankOneCompletion A Ω v →
        ∀ t : Fin m, ∃ α : R, α ≠ 0 ∧ u t = α • v t := Iff.rfl
end Semiring

theorem prod_smul_eq_one_and_outerProd_eq_of_completion {K : Type*} [Field K]
    {A : ((t : Fin m) → Fin (n t)) → K} {Ω : Finset ((t : Fin m) → Fin (n t))}
    {u v : (t : Fin m) → Fin (n t) → K} {α : Fin m → K} (hu : IsTensorRankOneCompletion A Ω u)
    (hv : IsTensorRankOneCompletion A Ω v) (hα : ∀ t, u t = α t • v t) (hΩ : ∃ i ∈ Ω, A i ≠ 0) :
    (∏ t : Fin m, α t) = 1 ∧ outerProd u = outerProd v := by
  have houter (idx) : outerProd u idx = (∏ t : Fin m, α t) * outerProd v idx := by
    simp only [outerProd_apply, hα, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]
  obtain ⟨idx₀, hidx₀, hne⟩ := hΩ
  have hprod : (∏ t : Fin m, α t) = 1 := mul_right_cancel₀ hne <| calc
    (∏ t, α t) * A idx₀ = (∏ t, α t) * outerProd v idx₀ := by rw [hv idx₀ hidx₀]
    _ = 1 * A idx₀ := by rw [← houter idx₀, ← hu idx₀ hidx₀, one_mul]
  exact ⟨hprod, funext fun idx ↦ by rw [houter idx, hprod, one_mul]⟩

theorem HasUniqueTensorRankOneCompletion.exists_smul_prod_eq_one_and_outerProd_eq {K : Type*}
    [Field K] {A : ((t : Fin m) → Fin (n t)) → K} {Ω : Finset ((t : Fin m) → Fin (n t))}
    (huniq : HasUniqueTensorRankOneCompletion A Ω) (hΩ : ∃ idx ∈ Ω, A idx ≠ 0)
    {u v : (t : Fin m) → Fin (n t) → K}
    (hu : IsTensorRankOneCompletion A Ω u) (hv : IsTensorRankOneCompletion A Ω v) :
    (∃ α : Fin m → K, (∀ t, α t ≠ 0) ∧ (∏ t, α t) = 1 ∧ ∀ t, u t = α t • v t) ∧
      outerProd u = outerProd v := by
  classical
  have hall := huniq.2 u v hu hv
  obtain ⟨hprod, hout⟩ := prod_smul_eq_one_and_outerProd_eq_of_completion hu hv
    (fun t ↦ (Classical.choose_spec (hall t)).2) hΩ
  exact ⟨⟨fun t ↦ Classical.choose (hall t), fun t ↦ (Classical.choose_spec (hall t)).1, hprod,
    fun t ↦ (Classical.choose_spec (hall t)).2⟩, hout⟩

variable (A B : ((t : Fin m) → Fin (n t)) → ℝ) (Ω : Finset ((t : Fin m) → Fin (n t)))
/-- Observed Euclidean seminorm `‖A‖_Ω = √(∑ idx ∈ Ω, (A idx) ^ 2)` of an order-`m` real tensor. -/
noncomputable def tensorObsNorm : ℝ := Real.sqrt (∑ idx ∈ Ω, (A idx) ^ 2)
theorem tensorObsNorm_def : tensorObsNorm A Ω = Real.sqrt (∑ idx ∈ Ω, (A idx) ^ 2) := by rfl
theorem tensorObsNorm_eq_norm_toLp :
    tensorObsNorm A Ω = ‖WithLp.toLp 2 (fun idx : Ω ↦ A idx.1)‖ := by
  rw [tensorObsNorm_def, ← Real.sqrt_sq (norm_nonneg (WithLp.toLp 2 (fun idx : Ω ↦ A idx.1))),
    PiLp.norm_sq_eq_of_L2]
  exact congrArg Real.sqrt (by simpa [Real.norm_eq_abs, sq_abs] using
    (Ω.sum_attach (fun idx ↦ (A idx) ^ 2)).symm)
theorem tensorObsNorm_nonneg : 0 ≤ tensorObsNorm A Ω := Real.sqrt_nonneg _
@[simp, grind =] theorem tensorObsNorm_neg : tensorObsNorm (-A) Ω = tensorObsNorm A Ω := by
  simp [tensorObsNorm_def]
@[simp, grind =] theorem tensorObsNorm_sq : tensorObsNorm A Ω ^ 2 = ∑ idx ∈ Ω, (A idx) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
@[simp] theorem tensorObsNorm_smul (c : ℝ) :
    tensorObsNorm (c • A) Ω = |c| * tensorObsNorm A Ω := by
  simp [tensorObsNorm_def, mul_pow, ← Finset.mul_sum, Real.sqrt_mul (sq_nonneg c),
    Real.sqrt_sq_eq_abs]
@[simp, grind =] theorem tensorObsNorm_eq_zero_iff :
    tensorObsNorm A Ω = 0 ↔ ∀ idx ∈ Ω, A idx = 0 := by
  rw [tensorObsNorm_def, Real.sqrt_eq_zero (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  exact forall₂_congr fun _ _ ↦ sq_eq_zero_iff
theorem tensorObsNorm_add_le :
    tensorObsNorm (A + B) Ω ≤ tensorObsNorm A Ω + tensorObsNorm B Ω := by
  simp_rw [tensorObsNorm_eq_norm_toLp]
  have h : WithLp.toLp 2 (fun idx : Ω ↦ (A + B) idx.1) =
      WithLp.toLp 2 (fun idx : Ω ↦ A idx.1) + WithLp.toLp 2 (fun idx : Ω ↦ B idx.1) := by ext; simp
  rw [h]; exact norm_add_le _ _
theorem tensorObsNorm_sub_le :
    tensorObsNorm (A - B) Ω ≤ tensorObsNorm A Ω + tensorObsNorm B Ω := by
  simpa [sub_eq_add_neg] using tensorObsNorm_add_le A (-B) Ω
theorem tensorObsNorm_le_frobeniusNorm : tensorObsNorm A Ω ≤ frobeniusNorm A := by
  rw [tensorObsNorm_def, frobeniusNorm_def, frobeniusInner_def]
  exact Real.sqrt_le_sqrt <| (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Ω)
    fun _ _ _ ↦ sq_nonneg _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ sq _)
@[simp] theorem tensorObsNorm_univ : tensorObsNorm A Finset.univ = frobeniusNorm A := by
  rw [tensorObsNorm_def, frobeniusNorm_def, frobeniusInner_def]
  exact congrArg Real.sqrt (Finset.sum_congr rfl fun _ _ ↦ sq _)
/-- An observation set `Ω` is *mode-`t` full* if every index in `Fin (n t)` occurs on `Ω`. -/
def IsModeFull (t : Fin m) : Prop := Ω.image (fun idx ↦ idx t) = Finset.univ
@[simp, grind =] theorem isModeFull_iff {Ω : Finset ((t : Fin m) → Fin (n t))} {t : Fin m} :
    IsModeFull Ω t ↔ ∀ c : Fin (n t), ∃ idx ∈ Ω, idx t = c := by
  simp [IsModeFull, Finset.eq_univ_iff_forall]
end TensorCompletion

theorem cubic_minor_eq_zero_of_isTensorRankOneCompletion {n : Fin 3 → ℕ} {R : Type*} [CommRing R]
    {A : ((t : Fin 3) → Fin (n t)) → R} {Ω : Finset ((t : Fin 3) → Fin (n t))}
    {u : (t : Fin 3) → Fin (n t) → R} (hu : IsTensorRankOneCompletion A Ω u)
    {p q : (t : Fin 3) → Fin (n t)} (hp : p ∈ Ω) (hq : q ∈ Ω) (hk : p 2 = q 2) :
    A p * (u 0 (q 0) * u 1 (q 1)) - A q * (u 0 (p 0) * u 1 (p 1)) = 0 ∧
      !![A p, u 0 (p 0) * u 1 (p 1); A q, u 0 (q 0) * u 1 (q 1)].det = 0 := by
  have hAp := (isTensorRankOneCompletion_iff.mp hu p hp).trans
    (by rw [outerProd_apply, Fin.prod_univ_three])
  have hAq := (isTensorRankOneCompletion_iff.mp hu q hq).trans
    (by rw [outerProd_apply, Fin.prod_univ_three])
  exact ⟨by rw [hAp, hAq, hk]; ring, by rw [Matrix.det_fin_two_of, hAp, hAq, hk]; ring⟩
section ModeSplittingAndFlattening

/-- Cast-free order-preserving embedding `Fin (m - 1) → Fin m` skipping mode `k : Fin m`. -/
@[expose] def succAbovePred {m : ℕ} (k : Fin m) (t : Fin (m - 1)) : Fin m :=
  if t.1 < k.1 then ⟨t.1, by omega⟩ else ⟨t.1 + 1, by omega⟩
theorem succAbovePred_def {m : ℕ} (k : Fin m) (t : Fin (m - 1)) :
    succAbovePred k t = if t.1 < k.1 then ⟨t.1, by omega⟩ else ⟨t.1 + 1, by omega⟩ := by rfl
theorem succAbovePred_ne {m : ℕ} (k : Fin m) (t : Fin (m - 1)) : succAbovePred k t ≠ k := by
  simp only [succAbovePred, ne_eq, Fin.ext_iff]; split_ifs <;> simp at * <;> omega
theorem strictMono_succAbovePred {m : ℕ} (k : Fin m) :
    StrictMono (succAbovePred k) := fun _ _ h ↦ by
  simp only [succAbovePred, Fin.lt_def] at h ⊢; split_ifs <;> simp at * <;> omega
theorem succAbovePred_injective {m : ℕ} (k : Fin m) : Function.Injective (succAbovePred k) :=
  (strictMono_succAbovePred k).injective

/-- Partial inverse to `succAbovePred k` mapping `t ≠ k` in `Fin m` into `Fin (m - 1)`. -/
@[expose] def predAbove {m : ℕ} (k t : Fin m) (hne : t ≠ k) : Fin (m - 1) :=
  if _ : t.1 < k.1 then ⟨t.1, by have := k.2; omega⟩
  else ⟨t.1 - 1, by have := t.2; have := Fin.val_ne_of_ne hne; omega⟩
@[simp] theorem succAbovePred_predAbove {m : ℕ} (k t : Fin m) (hne : t ≠ k) :
    succAbovePred k (predAbove k t hne) = t := by
  have := Fin.val_ne_of_ne hne
  simp only [predAbove, succAbovePred, Fin.ext_iff]; split_ifs <;> simp at * <;> omega
@[simp] theorem predAbove_succAbovePred {m : ℕ} (k : Fin m) (s : Fin (m - 1)) :
    predAbove k (succAbovePred k s) (succAbovePred_ne k s) = s := by
  by_cases hs : s.1 < k.1
  · simp [predAbove, succAbovePred, hs]
  · have hnot : ¬ s.1 + 1 < k.1 := by omega
    simp [predAbove, succAbovePred, hs, hnot]
theorem existsUnique_succAbovePred {m : ℕ} {k t : Fin m} (hne : t ≠ k) :
    ∃! s : Fin (m - 1), succAbovePred k s = t :=
  ⟨predAbove k t hne, succAbovePred_predAbove k t hne,
    fun s hs ↦ by subst hs; exact (predAbove_succAbovePred k s).symm⟩
theorem forall_fin_succAbovePred_iff {m : ℕ} (k : Fin m) {P : Fin m → Prop} :
    (∀ t : Fin m, P t) ↔ P k ∧ ∀ s : Fin (m - 1), P (succAbovePred k s) :=
  ⟨fun h ↦ ⟨h k, fun s ↦ h (succAbovePred k s)⟩, fun ⟨hk, hrem⟩ t ↦
    if h : t = k then h ▸ hk else succAbovePred_predAbove k t h ▸ hrem (predAbove k t h)⟩

private lemma prod_fin_eq_mul_prod_succAbovePred {m : ℕ} {R : Type*} [CommMonoid R] (k : Fin m)
    (f : Fin m → R) : (∏ t : Fin m, f t) = (∏ s : Fin (m - 1), f (succAbovePred k s)) * f k := by
  have hmap : Finset.univ.map ⟨succAbovePred k, succAbovePred_injective k⟩ =
      Finset.univ.erase k := by
    ext t; simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk,
      Finset.mem_erase, and_true, ne_eq]
    exact ⟨fun ⟨s, hs⟩ ↦ hs ▸ succAbovePred_ne k s,
      fun hne ↦ ⟨predAbove k t hne, succAbovePred_predAbove k t hne⟩⟩
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ k), mul_comm, ← hmap, Finset.prod_map]
  rfl
/-- Dimension tuple `(n₁, …, n_{k-1}, n_{k+1}, …, n_m)` obtained by omitting mode `k`. -/
abbrev dropModeDim {m : ℕ} (n : Fin m → ℕ) (k : Fin m) : Fin (m - 1) → ℕ :=
  fun t ↦ n (succAbovePred k t)
variable {m : ℕ}
/-- Canonical bijection splitting `idx` into its complementary slice and mode-`k` coordinate. -/
def modeSplitEquiv (n : Fin m → ℕ) (k : Fin m) :
    ((t : Fin m) → Fin (n t)) ≃ (((t : Fin (m - 1)) → Fin (dropModeDim n k t)) × Fin (n k)) where
  toFun idx := (fun t ↦ idx (succAbovePred k t), idx k)
  invFun p t := if h : t = k then Fin.cast (congrArg n h.symm) p.2
    else Fin.cast (congrArg n (succAbovePred_predAbove k t h)) (p.1 (predAbove k t h))
  left_inv idx := funext fun t ↦ Fin.ext <| by
    dsimp only; split_ifs with h
    · subst h; rfl
    · rw [Fin.val_cast, succAbovePred_predAbove]
  right_inv := fun ⟨slice, j⟩ ↦ Prod.ext (funext fun s ↦ Fin.ext <| by
    have hne := succAbovePred_ne k s; dsimp only; split_ifs with h
    · exact (hne h).elim
    · rw [Fin.val_cast, predAbove_succAbovePred]) (Fin.ext <| by simp)
@[simp, grind =] theorem modeSplitEquiv_fst (n : Fin m → ℕ) (k : Fin m)
    (idx : (t : Fin m) → Fin (n t)) (t : Fin (m - 1)) :
    (modeSplitEquiv n k idx).1 t = idx (succAbovePred k t) := by rfl
@[simp, grind =] theorem modeSplitEquiv_snd (n : Fin m → ℕ) (k : Fin m)
    (idx : (t : Fin m) → Fin (n t)) : (modeSplitEquiv n k idx).2 = idx k := by rfl
@[simp, grind =] theorem modeSplitEquiv_symm_self (n : Fin m → ℕ) (k : Fin m)
    (slice : (t : Fin (m - 1)) → Fin (dropModeDim n k t)) (j : Fin (n k)) :
    (modeSplitEquiv n k).symm (slice, j) k = j :=
  congrArg Prod.snd ((modeSplitEquiv n k).apply_symm_apply (slice, j))
@[simp, grind =] theorem modeSplitEquiv_symm_succAbovePred (n : Fin m → ℕ) (k : Fin m)
    (slice : (t : Fin (m - 1)) → Fin (dropModeDim n k t)) (j : Fin (n k)) (t : Fin (m - 1)) :
    (modeSplitEquiv n k).symm (slice, j) (succAbovePred k t) = slice t :=
  congrFun (congrArg Prod.fst ((modeSplitEquiv n k).apply_symm_apply (slice, j))) t

private lemma dep_apply_fin_eq {m' : ℕ} {d : Fin m' → ℕ} {R : Type*}
    (f : (s : Fin m') → Fin (d s) → R) {s₁ s₂ : Fin m'} (hs : s₁ = s₂)
    {x : Fin (d s₁)} {y : Fin (d s₂)} (hval : x.1 = y.1) : f s₁ x = f s₂ y := by
  subst hs; exact congrArg (f s₁) (Fin.ext hval)
variable {n : Fin m → ℕ}
/-- Inserts a mode-`k` vector `u_k` into an `(m - 1)`-mode factor tuple `u_rem` at position `k`. -/
def insertModeTuple {R : Type*} (k : Fin m)
    (u_rem : (t : Fin (m - 1)) → Fin (dropModeDim n k t) → R) (u_k : Fin (n k) → R)
    (t : Fin m) (i : Fin (n t)) : R :=
  if h : t = k then u_k (Fin.cast (congrArg n h) i)
  else u_rem (predAbove k t h) (Fin.cast (congrArg n (succAbovePred_predAbove k t h).symm) i)
theorem insertModeTuple_def {R : Type*} (k : Fin m)
    (u_rem : (t : Fin (m - 1)) → Fin (dropModeDim n k t) → R) (u_k : Fin (n k) → R) :
    insertModeTuple k u_rem u_k = fun t i ↦ if h : t = k then u_k (Fin.cast (congrArg n h) i)
      else u_rem (predAbove k t h)
        (Fin.cast (congrArg n (succAbovePred_predAbove k t h).symm) i) := by rfl
@[simp, grind =] theorem insertModeTuple_self {R : Type*} (k : Fin m)
    (u_rem : (t : Fin (m - 1)) → Fin (dropModeDim n k t) → R) (u_k : Fin (n k) → R) :
    insertModeTuple k u_rem u_k k = u_k := by ext i; simp [insertModeTuple]
@[simp, grind =] theorem insertModeTuple_succAbovePred {R : Type*} (k : Fin m)
    (u_rem : (t : Fin (m - 1)) → Fin (dropModeDim n k t) → R) (u_k : Fin (n k) → R)
    (t : Fin (m - 1)) : insertModeTuple k u_rem u_k (succAbovePred k t) = u_rem t := by
  have hne := succAbovePred_ne k t; ext i; dsimp only [insertModeTuple]; split_ifs with h
  · exact (hne h).elim
  · exact dep_apply_fin_eq u_rem (predAbove_succAbovePred k t) rfl
@[simp] theorem insertModeTuple_drop_self {R : Type*} (k : Fin m)
    (u : (t : Fin m) → Fin (n t) → R) :
    insertModeTuple k (fun s ↦ u (succAbovePred k s)) (u k) = u := by
  ext t i; dsimp only [insertModeTuple]; split_ifs with h
  · subst h; rfl
  · exact dep_apply_fin_eq u (succAbovePred_predAbove k t h) rfl
theorem outerProd_insertModeTuple_apply {R : Type*} [CommSemiring R] (k : Fin m)
    (u_rem : (t : Fin (m - 1)) → Fin (dropModeDim n k t) → R) (u_k : Fin (n k) → R)
    (idx : (t : Fin m) → Fin (n t)) : outerProd (insertModeTuple k u_rem u_k) idx =
      outerProd u_rem (fun s ↦ idx (succAbovePred k s)) * u_k (idx k) := by
  rw [outerProd_apply, prod_fin_eq_mul_prod_succAbovePred k, insertModeTuple_self, outerProd_apply]
  exact congrArg (· * u_k (idx k)) (Finset.prod_congr rfl fun s _ ↦ by simp)
theorem outerProd_insertModeTuple_symm {R : Type*} [CommSemiring R] (k : Fin m)
    (u_rem : (t : Fin (m - 1)) → Fin (dropModeDim n k t) → R) (u_k : Fin (n k) → R)
    (slice : (t : Fin (m - 1)) → Fin (dropModeDim n k t)) (j : Fin (n k)) :
    outerProd (insertModeTuple k u_rem u_k) ((modeSplitEquiv n k).symm (slice, j)) =
      outerProd u_rem slice * u_k j := by
  rw [outerProd_insertModeTuple_apply, modeSplitEquiv_symm_self]
  exact congrArg (outerProd u_rem · * u_k j) (funext fun s ↦ by simp)
/-- Lexicographically ordered row index type `I_k` for the mode-`k` flattening matrix. -/
abbrev FlatRowIdx {m : ℕ} (n : Fin m → ℕ) (k : Fin m) : Type :=
  Lex ((t : Fin (m - 1)) → Fin (dropModeDim n k t))
/-- Mode-`k` flattening matrix `Flat_k(A) : Matrix (FlatRowIdx n k) (Fin (n k)) R`. -/
def flatMatrix {R : Type*} (A : ((t : Fin m) → Fin (n t)) → R) (k : Fin m) :
    Matrix (FlatRowIdx n k) (Fin (n k)) R :=
  Matrix.of fun r j ↦ A ((modeSplitEquiv n k).symm (ofLex r, j))
theorem flatMatrix_def {R : Type*} (A : ((t : Fin m) → Fin (n t)) → R) (k : Fin m) :
    flatMatrix A k = Matrix.of fun r j ↦ A ((modeSplitEquiv n k).symm (ofLex r, j)) := by rfl
@[simp, grind =] theorem flatMatrix_apply {R : Type*} (A : ((t : Fin m) → Fin (n t)) → R)
    (k : Fin m) (r : FlatRowIdx n k) (j : Fin (n k)) :
    flatMatrix A k r j = A ((modeSplitEquiv n k).symm (ofLex r, j)) := by rfl
@[simp] theorem flatMatrix_add {R : Type*} [Add R] (A B : ((t : Fin m) → Fin (n t)) → R)
    (k : Fin m) : flatMatrix (A + B) k = flatMatrix A k + flatMatrix B k := by ext; rfl
theorem flatMatrix_sub {R : Type*} [Sub R] (A B : ((t : Fin m) → Fin (n t)) → R) (k : Fin m) :
    flatMatrix (A - B) k = flatMatrix A k - flatMatrix B k := by ext; rfl
@[simp] theorem flatMatrix_smul {R : Type*} [SMul ℝ R] (c : ℝ)
    (A : ((t : Fin m) → Fin (n t)) → R) (k : Fin m) :
    flatMatrix (c • A) k = c • flatMatrix A k := by ext; rfl
theorem flatMatrix_outerProd_insertModeTuple {R : Type*} [CommSemiring R] (k : Fin m)
    (u_rem : (t : Fin (m - 1)) → Fin (dropModeDim n k t) → R) (u_k : Fin (n k) → R) :
    flatMatrix (outerProd (insertModeTuple k u_rem u_k)) k =
      Matrix.vecMulVec (fun r ↦ outerProd u_rem (ofLex r)) u_k := by
  ext; simp only [flatMatrix_apply, outerProd_insertModeTuple_symm, Matrix.vecMulVec_apply]
/-- Bijection between tensor multi-indices and `FlatRowIdx n k × Fin (n k)`. -/
def flatIdxEquiv (n : Fin m → ℕ) (k : Fin m) :
    ((t : Fin m) → Fin (n t)) ≃ (FlatRowIdx n k × Fin (n k)) :=
  (modeSplitEquiv n k).trans (Equiv.prodCongr toLex (Equiv.refl (Fin (n k))))
/-- Mode-`k` flattened observation set `Ω^{(k)} ⊆ FlatRowIdx n k × Fin (n k)`. -/
def flatObs (Ω : Finset ((t : Fin m) → Fin (n t))) (k : Fin m) :
    Finset (FlatRowIdx n k × Fin (n k)) := Ω.map (flatIdxEquiv n k).toEmbedding
theorem flatObs_def (Ω : Finset ((t : Fin m) → Fin (n t))) (k : Fin m) :
    flatObs Ω k = Ω.map (flatIdxEquiv n k).toEmbedding := by rfl
variable {Ω : Finset ((t : Fin m) → Fin (n t))} {k : Fin m}
@[simp, grind =] theorem mem_flatObs {p : FlatRowIdx n k × Fin (n k)} :
    p ∈ flatObs Ω k ↔ (modeSplitEquiv n k).symm (ofLex p.1, p.2) ∈ Ω := by
  rw [flatObs_def, Finset.mem_map_equiv]; rfl
@[simp] theorem card_flatObs (Ω : Finset ((t : Fin m) → Fin (n t))) (k : Fin m) :
    (flatObs Ω k).card = Ω.card := Finset.card_map _
@[simp] theorem flatObs_nonempty_iff : (flatObs Ω k).Nonempty ↔ Ω.Nonempty := Finset.map_nonempty
@[simp] theorem matObsNorm_flatMatrix (A : ((t : Fin m) → Fin (n t)) → ℝ)
    (Ω : Finset ((t : Fin m) → Fin (n t))) (k : Fin m) :
    matObsNorm (flatMatrix A k) (flatObs Ω k) = tensorObsNorm A Ω := by
  rw [matObsNorm_def, tensorObsNorm_def, flatObs_def, Finset.sum_map]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun idx _ ↦ ?_)
  have heq : (modeSplitEquiv n k).symm (ofLex (flatIdxEquiv n k idx).1, (flatIdxEquiv n k idx).2) =
      idx := (flatIdxEquiv n k).symm_apply_apply idx
  simp [flatMatrix_apply, heq]
theorem isColFull_flatObs_iff : IsColFull (flatObs Ω k) ↔ IsModeFull Ω k := by
  rw [isColFull_iff, isModeFull_iff]
  refine forall_congr' fun j ↦ ⟨fun ⟨r, hr⟩ ↦ ?_, fun ⟨idx, hidx, hj⟩ ↦ ?_⟩
  · exact ⟨(modeSplitEquiv n k).symm (ofLex r, j), mem_flatObs.mp hr,
      modeSplitEquiv_symm_self n k (ofLex r) j⟩
  · refine ⟨toLex (modeSplitEquiv n k idx).1, mem_flatObs.mpr ?_⟩
    rw [ofLex_toLex, show ((modeSplitEquiv n k idx).1, j) = modeSplitEquiv n k idx from
      Prod.ext rfl hj.symm, (modeSplitEquiv n k).symm_apply_apply]; exact hidx
theorem isMatrixRankOneCompletion_flatMatrix_iff {A : ((t : Fin m) → Fin (n t)) → ℝ}
    {u_rem : (t : Fin (m - 1)) → Fin (dropModeDim n k t) → ℝ} {u_k : Fin (n k) → ℝ} :
    IsMatrixRankOneCompletion (flatMatrix A k) (flatObs Ω k)
        (fun r ↦ outerProd u_rem (ofLex r)) u_k ↔
      IsTensorRankOneCompletion A Ω (insertModeTuple k u_rem u_k) := by
  simp only [isMatrixRankOneCompletion_iff, isTensorRankOneCompletion_iff, Prod.forall, mem_flatObs,
    flatMatrix_apply]
  refine ⟨fun h idx hidx ↦ ?_, fun h r j hr ↦ by rw [h _ hr, outerProd_insertModeTuple_symm]⟩
  let p := modeSplitEquiv n k idx
  have hsplit : (modeSplitEquiv n k).symm p = idx := (modeSplitEquiv n k).symm_apply_apply idx
  have hm := h (toLex p.1) p.2 (by rw [ofLex_toLex]; exact hsplit.symm ▸ hidx)
  rw [ofLex_toLex, ← outerProd_insertModeTuple_symm k u_rem u_k p.1 p.2] at hm
  exact hsplit ▸ hm
/-- Mode-`k` minor system matrix `B^{(k)} = extractableSysMatrix (flatMatrix A k) (flatObs Ω k)`. -/
noncomputable def flatSysMatrix (A : ((t : Fin m) → Fin (n t)) → ℝ)
    (Ω : Finset ((t : Fin m) → Fin (n t))) (k : Fin m) :
    Matrix (ExtractableRowIdx (flatObs Ω k)) (obsRows (flatObs Ω k)) ℝ :=
  extractableSysMatrix (flatMatrix A k) (flatObs Ω k)
theorem flatSysMatrix_def (A : ((t : Fin m) → Fin (n t)) → ℝ)
    (Ω : Finset ((t : Fin m) → Fin (n t))) (k : Fin m) :
    flatSysMatrix A Ω k = extractableSysMatrix (flatMatrix A k) (flatObs Ω k) := by rfl
@[simp] theorem flatSysMatrix_add (A B : ((t : Fin m) → Fin (n t)) → ℝ)
    (Ω : Finset ((t : Fin m) → Fin (n t))) (k : Fin m) :
    flatSysMatrix (A + B) Ω k = flatSysMatrix A Ω k + flatSysMatrix B Ω k := by
  simp [flatSysMatrix_def, extractableSysMatrix_add]
theorem flatSysMatrix_sub (A B : ((t : Fin m) → Fin (n t)) → ℝ)
    (Ω : Finset ((t : Fin m) → Fin (n t))) (k : Fin m) :
    flatSysMatrix (A - B) Ω k = flatSysMatrix A Ω k - flatSysMatrix B Ω k := by
  simp [flatSysMatrix_def, flatMatrix_sub, extractableSysMatrix_sub]
theorem maxSingularValue_flatSysMatrix_sub_le (A B : ((t : Fin m) → Fin (n t)) → ℝ)
    (Ω : Finset ((t : Fin m) → Fin (n t))) (k : Fin m) :
    maxSingularValue (flatSysMatrix A Ω k - flatSysMatrix B Ω k) ≤
      extractableSysPerturbConst (flatObs Ω k) * tensorObsNorm (A - B) Ω := by
  rw [flatSysMatrix_def, flatSysMatrix_def, ← matObsNorm_flatMatrix (A - B) Ω k, flatMatrix_sub]
  exact maxSingularValue_extractableSysMatrix_sub_le (flatMatrix A k) (flatMatrix B k) (flatObs Ω k)
/-- Reshaping linear isomorphism `Γ_k` from `FlatRowIdx n k → ℝ` to order-`(m - 1)` full tensors. -/
def reshapeEquiv (n : Fin m → ℕ) (k : Fin m) :
    (FlatRowIdx n k → ℝ) ≃ₗ[ℝ] (((t : Fin (m - 1)) → Fin (dropModeDim n k t)) → ℝ) :=
  LinearEquiv.funCongrLeft ℝ ℝ toLex
@[simp, grind =] theorem reshapeEquiv_apply (n : Fin m → ℕ) (k : Fin m)
    (u : FlatRowIdx n k → ℝ) (slice : (t : Fin (m - 1)) → Fin (dropModeDim n k t)) :
    reshapeEquiv n k u slice = u (toLex slice) := by rfl
@[simp, grind =] theorem reshapeEquiv_symm_apply (n : Fin m → ℕ) (k : Fin m)
    (T : ((t : Fin (m - 1)) → Fin (dropModeDim n k t)) → ℝ) (r : FlatRowIdx n k) :
    (reshapeEquiv n k).symm T r = T (ofLex r) := by rfl
/-- Reshaped `(m - 1)`-mode observation set `S_1^{(k)}` corresponding to `obsRows (flatObs Ω k)`. -/
def reshapeObsSet (Ω : Finset ((t : Fin m) → Fin (n t))) (k : Fin m) :
    Finset ((t : Fin (m - 1)) → Fin (dropModeDim n k t)) :=
  (obsRows (flatObs Ω k)).map ofLex.toEmbedding
theorem reshapeObsSet_def (Ω : Finset ((t : Fin m) → Fin (n t))) (k : Fin m) :
    reshapeObsSet Ω k = (obsRows (flatObs Ω k)).map ofLex.toEmbedding := by rfl
@[simp, grind =] theorem mem_reshapeObsSet {slice : (t : Fin (m - 1)) → Fin (dropModeDim n k t)} :
    slice ∈ reshapeObsSet Ω k ↔ toLex slice ∈ obsRows (flatObs Ω k) := by
  rw [reshapeObsSet_def, Finset.mem_map_equiv]; rfl
@[simp] theorem reshapeObsSet_nonempty_iff : (reshapeObsSet Ω k).Nonempty ↔ Ω.Nonempty := by
  rw [reshapeObsSet_def, Finset.map_nonempty, obsRows_nonempty_iff, flatObs_nonempty_iff]
theorem isModeFull_reshapeObsSet_iff (Ω : Finset ((t : Fin m) → Fin (n t))) (k : Fin m)
    (t : Fin (m - 1)) : IsModeFull (reshapeObsSet Ω k) t ↔ IsModeFull Ω (succAbovePred k t) := by
  simp only [isModeFull_iff, mem_reshapeObsSet, mem_obsRows, mem_flatObs, ofLex_toLex]
  refine forall_congr' fun c ↦ ⟨fun ⟨slice, ⟨j, hj⟩, hc⟩ ↦ ⟨(modeSplitEquiv n k).symm (slice, j),
    hj, (modeSplitEquiv_symm_succAbovePred n k slice j t).trans hc⟩, fun ⟨idx, hidx, hc⟩ ↦ ?_⟩
  let p := modeSplitEquiv n k idx
  exact ⟨p.1, ⟨p.2, ((modeSplitEquiv n k).symm_apply_apply idx).symm ▸ hidx⟩, hc⟩

/-- Reshaped order-`(m - 1)` tensor `T_k(x) = reshapeEquiv n k (extendObsRows x)`. -/
def reshapeObsTensor (x : obsRows (flatObs Ω k) → ℝ) :
    ((t : Fin (m - 1)) → Fin (dropModeDim n k t)) → ℝ := reshapeEquiv n k (extendObsRows x)
theorem reshapeObsTensor_def (x : obsRows (flatObs Ω k) → ℝ) :
    reshapeObsTensor x = reshapeEquiv n k (extendObsRows x) := by rfl
theorem reshapeObsTensor_apply (x : obsRows (flatObs Ω k) → ℝ)
    (slice : (t : Fin (m - 1)) → Fin (dropModeDim n k t)) :
    reshapeObsTensor x slice = extendObsRows x (toLex slice) := by rfl
@[simp, grind =] theorem reshapeObsTensor_ofLex_coe (x : obsRows (flatObs Ω k) → ℝ)
    (r : obsRows (flatObs Ω k)) : reshapeObsTensor x (ofLex r.1) = x r := by
  simp [reshapeObsTensor_apply]
theorem reshapeObsTensor_of_mem (x : obsRows (flatObs Ω k) → ℝ)
    {slice : (t : Fin (m - 1)) → Fin (dropModeDim n k t)} (h : slice ∈ reshapeObsSet Ω k) :
    reshapeObsTensor x slice = x ⟨toLex slice, mem_reshapeObsSet.mp h⟩ := by
  rw [reshapeObsTensor_apply, extendObsRows_of_mem x (mem_reshapeObsSet.mp h)]
@[simp] theorem reshapeObsTensor_smul (c : ℝ) (x : obsRows (flatObs Ω k) → ℝ) :
    reshapeObsTensor (c • x) = c • reshapeObsTensor x := by simp [reshapeObsTensor_def]
theorem reshapeObsTensor_sub (x y : obsRows (flatObs Ω k) → ℝ) :
    reshapeObsTensor (x - y) = reshapeObsTensor x - reshapeObsTensor y := by
  simp [reshapeObsTensor_def, extendObsRows_sub]
@[simp] theorem tensorObsNorm_reshapeObsTensor (x : obsRows (flatObs Ω k) → ℝ) :
    tensorObsNorm (reshapeObsTensor x) (reshapeObsSet Ω k) = ‖WithLp.toLp 2 x‖ := by
  refine (sq_eq_sq₀ (tensorObsNorm_nonneg _ _) (norm_nonneg _)).mp ?_
  rw [tensorObsNorm_sq, reshapeObsSet_def, Finset.sum_map, PiLp.norm_sq_eq_of_L2,
    Equiv.coe_toEmbedding,
    ← (obsRows (flatObs Ω k)).sum_attach (fun r ↦ (reshapeObsTensor x (ofLex r)) ^ 2)]
  exact Finset.sum_congr rfl fun r _ ↦ by simp [Real.norm_eq_abs, sq_abs]
theorem tensorObsNorm_reshapeObsTensor_sub (x y : obsRows (flatObs Ω k) → ℝ) :
    tensorObsNorm (reshapeObsTensor x - reshapeObsTensor y) (reshapeObsSet Ω k) =
      ‖WithLp.toLp 2 (x - y)‖ := by rw [← reshapeObsTensor_sub, tensorObsNorm_reshapeObsTensor]
end ModeSplittingAndFlattening

section OrderTwoBridge

private lemma extractableSys_invariance_of_orderIso {R₁ C₁ R₂ C₂ : Type*}
    [Fintype R₁] [DecidableEq R₁] [LinearOrder R₁] [Fintype C₁] [DecidableEq C₁]
    [Fintype R₂] [DecidableEq R₂] [LinearOrder R₂] [Fintype C₂] [DecidableEq C₂]
    (eR : R₁ ≃o R₂) (eC : C₁ ≃ C₂) {A₁ : Matrix R₁ C₁ ℝ} {Ω₁ : Finset (R₁ × C₁)}
    {A₂ : Matrix R₂ C₂ ℝ} {Ω₂ : Finset (R₂ × C₂)}
    (hΩ : ∀ i j, (i, j) ∈ Ω₁ ↔ (eR i, eC j) ∈ Ω₂) (hA : ∀ i j, A₁ i j = A₂ (eR i) (eC j)) :
    let B₁ := extractableSysMatrix A₁ Ω₁; let B₂ := extractableSysMatrix A₂ Ω₂
    Module.finrank ℝ (extractableSolSubspace A₁ Ω₁) =
        Module.finrank ℝ (extractableSolSubspace A₂ Ω₂) ∧
      (IsRankOneExtractable A₁ Ω₁ ↔ IsRankOneExtractable A₂ Ω₂) ∧
      B₁.toEuclideanLin.singularValues = B₂.toEuclideanLin.singularValues ∧
      B₁.minSingularValue = B₂.minSingularValue ∧ singularValueGap B₁ = singularValueGap B₂ := by
  let eObsR : obsRows Ω₁ ≃ obsRows Ω₂ := eR.toEquiv.subtypeEquiv fun i ↦ by
    simp only [mem_obsRows]; exact ⟨fun ⟨j, hj⟩ ↦ ⟨eC j, (hΩ i j).mp hj⟩,
      fun ⟨j', hj'⟩ ↦ ⟨eC.symm j', (hΩ i _).mpr (by simpa using hj')⟩⟩
  let eObsC : obsCols Ω₁ ≃ obsCols Ω₂ := eC.subtypeEquiv fun j ↦ by
    simp only [mem_obsCols]; exact ⟨fun ⟨i, hi⟩ ↦ ⟨eR i, (hΩ i j).mp hi⟩,
      fun ⟨i', hi'⟩ ↦ ⟨eR.symm i', (hΩ _ j).mpr (by simpa using hi')⟩⟩
  let eTriple := Equiv.prodCongr eC (Equiv.prodCongr eR.toEquiv eR.toEquiv)
  let eSysR : ExtractableRowIdx Ω₁ ≃ ExtractableRowIdx Ω₂ := eTriple.subtypeEquiv fun r ↦ by
    simp [eTriple, hΩ, eR.lt_iff_lt]
  have hfin := finrank_extractableSolSubspace_eq_of_obsEquiv eObsR eObsC
    (fun i j ↦ hΩ i.1 j.1) (fun i j _ ↦ hA i.1 j.1)
  have hsub : extractableSysMatrix A₁ Ω₁ =
      (extractableSysMatrix A₂ Ω₂).submatrix eSysR eObsR := by
    ext r s; simp [extractableSysMatrix_apply, eSysR, eTriple, eObsR, eR.injective.eq_iff, hA]
  refine ⟨hfin, by rw [isRankOneExtractable_iff, isRankOneExtractable_iff, hfin], ?_, ?_, ?_⟩ <;>
    rw [hsub]
  · exact singularValues_toEuclideanLin_submatrix_equiv eSysR eObsR _
  · exact minSingularValue_submatrix_equiv eSysR eObsR _
  · exact singularValueGap_submatrix_equiv eSysR eObsR _

variable {n : Fin 2 → ℕ}

/-- Constructs an order-`2` multi-index from row and column coordinates `(i, j)`. -/
@[expose] def orderTwoIdx (i : Fin (n 0)) (j : Fin (n 1)) : (t : Fin 2) → Fin (n t)
  | ⟨0, _⟩ => i | ⟨1, _⟩ => j

/-- Canonical equivalence between order-`2` multi-indices and `Fin (n 0) × Fin (n 1)`. -/
def orderTwoEquiv (n : Fin 2 → ℕ) : ((t : Fin 2) → Fin (n t)) ≃ (Fin (n 0) × Fin (n 1)) :=
  ⟨fun idx ↦ (idx 0, idx 1), fun p ↦ orderTwoIdx p.1 p.2,
    fun _ ↦ funext fun ⟨t, ht⟩ ↦ match t, ht with | 0, _ | 1, _ => rfl, fun ⟨_, _⟩ ↦ rfl⟩

/-- Matrix `Fin (n 0) × Fin (n 1) → R` canonically associated with an order-`2` tensor `A`. -/
def orderTwoMatrix {R : Type*} (A : ((t : Fin 2) → Fin (n t)) → R) :
    Matrix (Fin (n 0)) (Fin (n 1)) R := Matrix.of fun i j ↦ A (orderTwoIdx i j)
theorem orderTwoMatrix_def {R : Type*} (A : ((t : Fin 2) → Fin (n t)) → R) :
    orderTwoMatrix A = Matrix.of fun i j ↦ A (orderTwoIdx i j) := by rfl
@[simp, grind =] theorem orderTwoMatrix_apply {R : Type*} (A : ((t : Fin 2) → Fin (n t)) → R)
    (i : Fin (n 0)) (j : Fin (n 1)) : orderTwoMatrix A i j = A (orderTwoIdx i j) := by rfl
@[simp] theorem orderTwoMatrix_smul (c : ℝ) (A : ((t : Fin 2) → Fin (n t)) → ℝ) :
    orderTwoMatrix (c • A) = c • orderTwoMatrix A := by ext; rfl

/-- Matrix observation set in `Fin (n 0) × Fin (n 1)` canonically associated with `Ω` at `m = 2`. -/
def orderTwoObs (Ω : Finset ((t : Fin 2) → Fin (n t))) : Finset (Fin (n 0) × Fin (n 1)) :=
  Ω.map (orderTwoEquiv n).toEmbedding
theorem orderTwoObs_def (Ω : Finset ((t : Fin 2) → Fin (n t))) :
    orderTwoObs Ω = Ω.map (orderTwoEquiv n).toEmbedding := by rfl

variable {A : ((t : Fin 2) → Fin (n t)) → ℝ} {Ω : Finset ((t : Fin 2) → Fin (n t))}

@[simp, grind =] theorem mem_orderTwoObs {p : Fin (n 0) × Fin (n 1)} :
    p ∈ orderTwoObs Ω ↔ orderTwoIdx p.1 p.2 ∈ Ω := by
  rw [orderTwoObs_def, Finset.mem_map_equiv]; rfl
theorem isRowFull_orderTwoObs_iff : IsRowFull (orderTwoObs Ω) ↔ IsModeFull Ω 0 := by
  simp only [isRowFull_iff, isModeFull_iff, mem_orderTwoObs]
  refine forall_congr' fun i ↦ ⟨fun ⟨j, hj⟩ ↦ ⟨orderTwoIdx i j, hj, rfl⟩,
    fun ⟨idx, hidx, hi⟩ ↦ ⟨idx 1, ?_⟩⟩
  rw [← hi, show orderTwoIdx (idx 0) (idx 1) = idx from (orderTwoEquiv n).symm_apply_apply idx]
  exact hidx
theorem isColFull_orderTwoObs_iff : IsColFull (orderTwoObs Ω) ↔ IsModeFull Ω 1 := by
  simp only [isColFull_iff, isModeFull_iff, mem_orderTwoObs]
  refine forall_congr' fun j ↦ ⟨fun ⟨i, hi⟩ ↦ ⟨orderTwoIdx i j, hi, rfl⟩,
    fun ⟨idx, hidx, hj⟩ ↦ ⟨idx 0, ?_⟩⟩
  rw [← hj, show orderTwoIdx (idx 0) (idx 1) = idx from (orderTwoEquiv n).symm_apply_apply idx]
  exact hidx
theorem isTensorRankOneCompletion_two_iff {u : (t : Fin 2) → Fin (n t) → ℝ} :
    IsTensorRankOneCompletion A Ω u ↔
      IsMatrixRankOneCompletion (orderTwoMatrix A) (orderTwoObs Ω) (u 0) (u 1) := by
  simp only [isTensorRankOneCompletion_iff, isMatrixRankOneCompletion_iff, Prod.forall,
    mem_orderTwoObs, orderTwoMatrix_apply]
  refine ⟨fun h i j hij ↦ by rw [h _ hij, outerProd_apply, Fin.prod_univ_two]; rfl,
    fun h idx hi ↦ ?_⟩
  have heq : orderTwoIdx (idx 0) (idx 1) = idx := (orderTwoEquiv n).symm_apply_apply idx
  rw [outerProd_apply, Fin.prod_univ_two, ← h (idx 0) (idx 1) (heq.symm ▸ hi), heq]
theorem isTensorRankOneCompletable_two_iff :
    IsTensorRankOneCompletable A Ω ↔
      IsMatrixRankOneCompletable (orderTwoMatrix A) (orderTwoObs Ω) := by
  simp only [isTensorRankOneCompletable_iff, isMatrixRankOneCompletable_iff,
    isTensorRankOneCompletion_two_iff]
  exact ⟨fun ⟨u, hu⟩ ↦ ⟨u 0, u 1, hu⟩,
    fun ⟨a, b, hab⟩ ↦ ⟨fun | ⟨0, _⟩ => a | ⟨1, _⟩ => b, hab⟩⟩
theorem hasUniqueTensorRankOneCompletion_two_iff :
    HasUniqueTensorRankOneCompletion A Ω ↔
      HasUniqueMatrixRankOneCompletion (orderTwoMatrix A) (orderTwoObs Ω) := by
  simp only [hasUniqueTensorRankOneCompletion_iff, hasUniqueMatrixRankOneCompletion_iff,
    isTensorRankOneCompletable_two_iff]
  refine and_congr_right fun _ ↦ ⟨fun h u₁ v₁ u₂ v₂ hu hv ↦ ?_, fun h u v hu hv t ↦ ?_⟩
  · have hall := h (fun | ⟨0, _⟩ => u₁ | ⟨1, _⟩ => u₂) (fun | ⟨0, _⟩ => v₁ | ⟨1, _⟩ => v₂)
      (isTensorRankOneCompletion_two_iff.mpr hu) (isTensorRankOneCompletion_two_iff.mpr hv)
    exact ⟨hall 0, hall 1⟩
  · obtain ⟨h0, h1⟩ := h (u 0) (v 0) (u 1) (v 1) (isTensorRankOneCompletion_two_iff.mp hu)
      (isTensorRankOneCompletion_two_iff.mp hv)
    fin_cases t <;> assumption
/-- Order isomorphism `FlatRowIdx n k ≃o Fin (dropModeDim n k 0)` at `m = 2`. -/
def flatRowOrderIso (n : Fin 2 → ℕ) (k : Fin 2) : FlatRowIdx n k ≃o Fin (dropModeDim n k 0) :=
  ⟨⟨fun r ↦ ofLex r 0, fun i ↦ toLex (fun | ⟨0, _⟩ => i),
    fun _ ↦ congrArg toLex (funext fun ⟨t, ht⟩ ↦ match t, ht with | 0, _ => rfl), fun _ ↦ rfl⟩,
    (Pi.lex_le_iff_of_unique (ι := Fin 1)).symm⟩
/-- Order isomorphism `FlatRowIdx n 1 ≃o Fin (n 0)` at `m = 2`. -/
abbrev flatRowOrderIsoOne (n : Fin 2 → ℕ) : FlatRowIdx n 1 ≃o Fin (n 0) := flatRowOrderIso n 1
/-- Order isomorphism `FlatRowIdx n 0 ≃o Fin (n 1)` at `m = 2`. -/
abbrev flatRowOrderIsoZero (n : Fin 2 → ℕ) : FlatRowIdx n 0 ≃o Fin (n 1) := flatRowOrderIso n 0

theorem flat_two_one_invariance (A : ((t : Fin 2) → Fin (n t)) → ℝ)
    (Ω : Finset ((t : Fin 2) → Fin (n t))) :
    let B₂ := extractableSysMatrix (orderTwoMatrix A) (orderTwoObs Ω)
    Module.finrank ℝ (extractableSolSubspace (flatMatrix A 1) (flatObs Ω 1)) =
        Module.finrank ℝ (extractableSolSubspace (orderTwoMatrix A) (orderTwoObs Ω)) ∧
      (IsRankOneExtractable (flatMatrix A 1) (flatObs Ω 1) ↔
        IsRankOneExtractable (orderTwoMatrix A) (orderTwoObs Ω)) ∧
      (flatSysMatrix A Ω 1).toEuclideanLin.singularValues = B₂.toEuclideanLin.singularValues ∧
      (flatSysMatrix A Ω 1).minSingularValue = B₂.minSingularValue ∧
      singularValueGap (flatSysMatrix A Ω 1) = singularValueGap B₂ := by
  have hidx (r : FlatRowIdx n 1) (j : Fin (n 1)) :
      (modeSplitEquiv n 1).symm (ofLex r, j) = orderTwoIdx (ofLex r 0) j :=
    funext fun ⟨t, ht⟩ ↦ match t, ht with
      | 0, _ => modeSplitEquiv_symm_succAbovePred n 1 (ofLex r) j 0
      | 1, _ => modeSplitEquiv_symm_self n 1 (ofLex r) j
  exact extractableSys_invariance_of_orderIso (flatRowOrderIsoOne n) (Equiv.refl _)
    (fun r j ↦ by simp [hidx r j]; rfl) (fun r j ↦ by rw [flatMatrix_apply, hidx r j]; rfl)

theorem flat_two_zero_invariance (A : ((t : Fin 2) → Fin (n t)) → ℝ)
    (Ω : Finset ((t : Fin 2) → Fin (n t))) :
    let B₂ := extractableSysMatrix (orderTwoMatrix A)ᵀ (transposeObs (orderTwoObs Ω))
    Module.finrank ℝ (extractableSolSubspace (flatMatrix A 0) (flatObs Ω 0)) =
        Module.finrank ℝ
          (extractableSolSubspace (orderTwoMatrix A)ᵀ (transposeObs (orderTwoObs Ω))) ∧
      (IsRankOneExtractable (flatMatrix A 0) (flatObs Ω 0) ↔
        IsRankOneExtractable (orderTwoMatrix A)ᵀ (transposeObs (orderTwoObs Ω))) ∧
      (flatSysMatrix A Ω 0).toEuclideanLin.singularValues = B₂.toEuclideanLin.singularValues ∧
      (flatSysMatrix A Ω 0).minSingularValue = B₂.minSingularValue ∧
      singularValueGap (flatSysMatrix A Ω 0) = singularValueGap B₂ := by
  have hidx (r : FlatRowIdx n 0) (i : Fin (n 0)) :
      (modeSplitEquiv n 0).symm (ofLex r, i) = orderTwoIdx i (ofLex r 0) :=
    funext fun ⟨t, ht⟩ ↦ match t, ht with
      | 0, _ => modeSplitEquiv_symm_self n 0 (ofLex r) i
      | 1, _ => modeSplitEquiv_symm_succAbovePred n 0 (ofLex r) i 0
  exact extractableSys_invariance_of_orderIso (flatRowOrderIsoZero n) (Equiv.refl _)
    (fun r i ↦ by simp [hidx r i]; rfl) (fun r i ↦ by rw [flatMatrix_apply, hidx r i]; rfl)
theorem isRankOneExtractable_flatMatrix_two_one_iff :
    IsRankOneExtractable (flatMatrix A 1) (flatObs Ω 1) ↔
      IsRankOneExtractable (orderTwoMatrix A) (orderTwoObs Ω) := (flat_two_one_invariance A Ω).2.1
theorem isRankOneExtractable_flatMatrix_two_zero_iff :
    IsRankOneExtractable (flatMatrix A 0) (flatObs Ω 0) ↔
      IsRankOneExtractable (orderTwoMatrix A)ᵀ (transposeObs (orderTwoObs Ω)) :=
  (flat_two_zero_invariance A Ω).2.1
end OrderTwoBridge

section RankOneDeterminable
theorem IsRankOneExtractable.obsRows_nonempty {R_idx C_idx : Type*} [DecidableEq R_idx]
    [LinearOrder R_idx] {A : Matrix R_idx C_idx ℝ} {Ω : Finset (R_idx × C_idx)}
    (hext : IsRankOneExtractable A Ω) : (obsRows Ω).Nonempty := by
  by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
  have : IsEmpty (obsRows Ω) := ⟨fun ⟨_, hr⟩ ↦ by simp [h] at hr⟩
  exact Nat.zero_ne_one (Module.finrank_zero_of_subsingleton.symm.trans
    (isRankOneExtractable_iff.mp hext))

theorem obsRow_factor_mem_extractableSolSubspace_and_entirelyNonzero {R_idx C_idx : Type*}
    [DecidableEq R_idx] [LinearOrder R_idx] {A : Matrix R_idx C_idx ℝ}
    {Ω : Finset (R_idx × C_idx)} {a : R_idx → ℝ} {b : C_idx → ℝ}
    (hab : IsMatrixRankOneCompletion A Ω a b) (hA : ∀ p ∈ Ω, A p.1 p.2 ≠ 0) :
    (fun r : obsRows Ω ↦ a r.1) ∈ extractableSolSubspace A Ω ∧
      IsEntirelyNonzero (fun r : obsRows Ω ↦ a r.1) := by
  rw [isMatrixRankOneCompletion_iff] at hab
  refine ⟨mem_extractableSolSubspace_iff_forall.mpr fun r r' j hr hr' ↦ by
    rw [hab (r.1, j) hr, hab (r'.1, j) hr']; ring, isEntirelyNonzero_iff.mpr fun ⟨i, hi⟩ ↦ ?_⟩
  obtain ⟨j, hij⟩ := mem_obsRows.mp hi
  exact left_ne_zero_of_mul (hab (i, j) hij ▸ hA (i, j) hij)

/-- Recursive predicate defining *rank-one determinability* of `(A, Ω)`. -/
def IsRankOneDeterminable : {m : ℕ} → {n : Fin m → ℕ} → (((t : Fin m) → Fin (n t)) → ℝ) →
    Finset ((t : Fin m) → Fin (n t)) → Prop
  | 0, _, _, _ | 1, _, _, _ => False
  | 2, _, A, Ω => IsRankOneExtractable (orderTwoMatrix A) (orderTwoObs Ω) ∨
      IsRankOneExtractable (orderTwoMatrix A)ᵀ (transposeObs (orderTwoObs Ω))
  | d + 3, _, A, Ω => ∃ k : Fin (d + 3), IsRankOneExtractable (flatMatrix A k) (flatObs Ω k) ∧
      ∀ xStar ∈ extractableSolSubspace (flatMatrix A k) (flatObs Ω k),
        xStar ≠ 0 → IsRankOneDeterminable (reshapeObsTensor xStar) (reshapeObsSet Ω k)
@[simp] theorem not_isRankOneDeterminable_zero {n : Fin 0 → ℕ}
    (A : ((t : Fin 0) → Fin (n t)) → ℝ) (Ω : Finset ((t : Fin 0) → Fin (n t))) :
    ¬ IsRankOneDeterminable A Ω := id
@[simp] theorem not_isRankOneDeterminable_one {n : Fin 1 → ℕ}
    (A : ((t : Fin 1) → Fin (n t)) → ℝ) (Ω : Finset ((t : Fin 1) → Fin (n t))) :
    ¬ IsRankOneDeterminable A Ω := id
@[simp, grind =] theorem isRankOneDeterminable_two_iff {n : Fin 2 → ℕ}
    {A : ((t : Fin 2) → Fin (n t)) → ℝ} {Ω : Finset ((t : Fin 2) → Fin (n t))} :
    IsRankOneDeterminable A Ω ↔ IsRankOneExtractable (orderTwoMatrix A) (orderTwoObs Ω) ∨
      IsRankOneExtractable (orderTwoMatrix A)ᵀ (transposeObs (orderTwoObs Ω)) := Iff.rfl
theorem isRankOneDeterminable_two_iff_exists_flat {n : Fin 2 → ℕ}
    {A : ((t : Fin 2) → Fin (n t)) → ℝ} {Ω : Finset ((t : Fin 2) → Fin (n t))} :
    IsRankOneDeterminable A Ω ↔ ∃ k : Fin 2, IsRankOneExtractable (flatMatrix A k) (flatObs Ω k) :=
  by rw [isRankOneDeterminable_two_iff, Fin.exists_fin_two,
      isRankOneExtractable_flatMatrix_two_zero_iff, isRankOneExtractable_flatMatrix_two_one_iff,
      or_comm]
@[simp, grind =] theorem isRankOneDeterminable_add_three_iff {d : ℕ} {n : Fin (d + 3) → ℕ}
    {A : ((t : Fin (d + 3)) → Fin (n t)) → ℝ} {Ω : Finset ((t : Fin (d + 3)) → Fin (n t))} :
    IsRankOneDeterminable A Ω ↔ ∃ k : Fin (d + 3),
      IsRankOneExtractable (flatMatrix A k) (flatObs Ω k) ∧
        ∀ xStar ∈ extractableSolSubspace (flatMatrix A k) (flatObs Ω k),
          xStar ≠ 0 → IsRankOneDeterminable (reshapeObsTensor xStar) (reshapeObsSet Ω k) := Iff.rfl

variable {m : ℕ} {n : Fin m → ℕ} {A : ((t : Fin m) → Fin (n t)) → ℝ}
  {Ω : Finset ((t : Fin m) → Fin (n t))}

theorem isRankOneDeterminable_of_three_le_iff (hm : 3 ≤ m) :
    IsRankOneDeterminable A Ω ↔ ∃ k : Fin m, IsRankOneExtractable (flatMatrix A k) (flatObs Ω k) ∧
      ∀ xStar ∈ extractableSolSubspace (flatMatrix A k) (flatObs Ω k),
        xStar ≠ 0 → IsRankOneDeterminable (reshapeObsTensor xStar) (reshapeObsSet Ω k) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hm; rfl
theorem IsRankOneDeterminable.two_le_and_nonempty (hdet : IsRankOneDeterminable A Ω) :
    2 ≤ m ∧ Ω.Nonempty := by
  match m with
  | 0 | 1 => exact False.elim hdet
  | 2 => obtain ⟨_, hext⟩ := isRankOneDeterminable_two_iff_exists_flat.mp hdet
         exact ⟨le_rfl, flatObs_nonempty_iff.mp (obsRows_nonempty_iff.mp hext.obsRows_nonempty)⟩
  | d + 3 => obtain ⟨_, hext, _⟩ := hdet
             exact ⟨by omega,
               flatObs_nonempty_iff.mp (obsRows_nonempty_iff.mp hext.obsRows_nonempty)⟩
theorem isRankOneDeterminable_smul_iff {c : ℝ} (hc : c ≠ 0)
    (A : ((t : Fin m) → Fin (n t)) → ℝ) (Ω : Finset ((t : Fin m) → Fin (n t))) :
    IsRankOneDeterminable (c • A) Ω ↔ IsRankOneDeterminable A Ω := by
  match m with
  | 0 | 1 => rfl
  | 2 =>
    rw [isRankOneDeterminable_two_iff, isRankOneDeterminable_two_iff, orderTwoMatrix_smul,
      transpose_smul, isRankOneExtractable_smul_iff hc, isRankOneExtractable_smul_iff hc]
  | d + 3 => simp only [isRankOneDeterminable_add_three_iff, flatMatrix_smul,
      isRankOneExtractable_smul_iff hc, extractableSolSubspace_smul_of_ne_zero hc]
theorem isRankOneDeterminable_iff_exists_of_three_le (hm : 3 ≤ m) :
    IsRankOneDeterminable A Ω ↔ ∃ k : Fin m, IsRankOneExtractable (flatMatrix A k) (flatObs Ω k) ∧
      ∃ xStar ∈ extractableSolSubspace (flatMatrix A k) (flatObs Ω k),
        xStar ≠ 0 ∧ IsRankOneDeterminable (reshapeObsTensor xStar) (reshapeObsSet Ω k) := by
  rw [isRankOneDeterminable_of_three_le_iff hm]
  refine exists_congr fun k ↦ and_congr_right fun hext ↦ ⟨fun hall ↦ ?_,
    fun ⟨x₀, hx₀, hne₀, hdet₀⟩ xStar hxStar hne ↦ ?_⟩
  · obtain ⟨xStar, hxStar, hne⟩ := hext.exists_ne_zero
    exact ⟨xStar, hxStar, hne, hall xStar hxStar hne⟩
  · obtain ⟨c, rfl⟩ := hext.exists_smul_eq hx₀ hne₀ hxStar
    rw [reshapeObsTensor_smul]
    exact (isRankOneDeterminable_smul_iff (fun h0 ↦ hne (by simp [h0])) _ _).mpr hdet₀

theorem hasUniqueTensorRankOneCompletion_of_isRankOneDeterminable
    (hfull : ∀ t : Fin m, IsModeFull Ω t) (hA : ∀ idx ∈ Ω, A idx ≠ 0)
    (hdet : IsRankOneDeterminable A Ω) (hcomp : IsTensorRankOneCompletable A Ω) :
    HasUniqueTensorRankOneCompletion A Ω := by
  induction m with
  | zero => exact False.elim hdet
  | succ m' ih =>
    match m' with
    | 0 => exact False.elim hdet
    | 1 =>
      obtain ⟨_, idx₀, _⟩ := hdet.two_le_and_nonempty
      have : Nonempty (Fin (n 0)) := ⟨idx₀ 0⟩; have : Nonempty (Fin (n 1)) := ⟨idx₀ 1⟩
      have hA₂ : ∀ p ∈ orderTwoObs Ω, orderTwoMatrix A p.1 p.2 ≠ 0 :=
        fun p hp ↦ hA _ (mem_orderTwoObs.mp hp)
      have hcomp₂ := isTensorRankOneCompletable_two_iff.mp hcomp
      have hext₂ := (isRankOneDeterminable_two_iff.mp hdet).elim id
        (isRankOneExtractable_iff_transpose_of_completable hA₂ hcomp₂).mpr
      exact hasUniqueTensorRankOneCompletion_two_iff.mpr
        ((isRankOneExtractable_iff_hasUniqueMatrixRankOneCompletion hA₂
          (isRowFull_orderTwoObs_iff.mpr (hfull 0))
          (isColFull_orderTwoObs_iff.mpr (hfull 1)) hcomp₂).mp hext₂)
    | d + 2 =>
      obtain ⟨k, hext, hdet_sub⟩ := isRankOneDeterminable_add_three_iff.mp hdet
      refine hasUniqueTensorRankOneCompletion_iff.mpr ⟨hcomp, fun u v hu hv ↦ ?_⟩
      rw [forall_fin_succAbovePred_iff k]
      let u_rem : (s : Fin (d + 2)) → Fin (dropModeDim n k s) → ℝ := fun s ↦ u (succAbovePred k s)
      let v_rem : (s : Fin (d + 2)) → Fin (dropModeDim n k s) → ℝ := fun s ↦ v (succAbovePred k s)
      have hA_flat : ∀ p ∈ flatObs Ω k, flatMatrix A k p.1 p.2 ≠ 0 :=
        fun p hp ↦ hA _ (mem_flatObs.mp hp)
      obtain ⟨r₀, hr₀⟩ := hext.obsRows_nonempty
      have hfac (w : (t : Fin (d + 3)) → Fin (n t) → ℝ) (hw : IsTensorRankOneCompletion A Ω w) :
          let w_rem := fun s : Fin (d + 2) ↦ w (succAbovePred k s)
          let W : obsRows (flatObs Ω k) → ℝ := fun r ↦ outerProd w_rem (ofLex r.1)
          IsMatrixRankOneCompletion (flatMatrix A k) (flatObs Ω k)
              (fun r ↦ outerProd w_rem (ofLex r)) (w k) ∧
            W ∈ extractableSolSubspace (flatMatrix A k) (flatObs Ω k) ∧
            IsEntirelyNonzero W ∧ W ≠ 0 := by
        intro w_rem W
        have hmat := isMatrixRankOneCompletion_flatMatrix_iff.mpr
          ((insertModeTuple_drop_self k w).symm ▸ hw)
        obtain ⟨hm, hnz⟩ :=
          obsRow_factor_mem_extractableSolSubspace_and_entirelyNonzero hmat hA_flat
        exact ⟨hmat, hm, hnz, fun h0 ↦ isEntirelyNonzero_iff.mp hnz ⟨r₀, hr₀⟩ (congrFun h0 _)⟩
      obtain ⟨hu_mat, hU_mem, hU_nz, hU_ne⟩ := hfac u hu
      obtain ⟨hv_mat, hV_mem, hV_nz, hV_ne⟩ := hfac v hv
      set U : obsRows (flatObs Ω k) → ℝ := fun r ↦ outerProd u_rem (ofLex r.1)
      set V : obsRows (flatObs Ω k) → ℝ := fun r ↦ outerProd v_rem (ofLex r.1)
      obtain ⟨α_k, hUV⟩ := hext.exists_smul_eq hV_mem hV_ne hU_mem
      have hα_k : α_k ≠ 0 := fun h0 ↦ hU_ne (by simp [hUV, h0])
      refine ⟨⟨α_k⁻¹, inv_ne_zero hα_k, ?_⟩, ?_⟩
      · ext j; obtain ⟨r, hr⟩ := isColFull_iff.mp (isColFull_flatObs_iff.mpr (hfull k)) j
        let r' : obsRows (flatObs Ω k) := ⟨r, mem_obsRows.mpr ⟨j, hr⟩⟩
        have hprod_eq : U r' * u k j = V r' * v k j :=
          (isMatrixRankOneCompletion_iff.mp hu_mat (r, j) hr).symm.trans
            (isMatrixRankOneCompletion_iff.mp hv_mat (r, j) hr)
        have hmul : V r' * (α_k * u k j) = V r' * v k j := by
          rw [← hprod_eq, show U r' = α_k * V r' from congrFun hUV r']; ring
        simp [← mul_left_cancel₀ (isEntirelyNonzero_iff.mp hV_nz r') hmul,
          inv_mul_cancel_left₀ hα_k]
      · have hfull_rem (s : Fin (d + 2)) :=
          (isModeFull_reshapeObsSet_iff Ω k s).mpr (hfull (succAbovePred k s))
        have hA_rem (slice) (hs : slice ∈ reshapeObsSet Ω k) : reshapeObsTensor U slice ≠ 0 := by
          rw [reshapeObsTensor_of_mem U hs]; exact isEntirelyNonzero_iff.mp hU_nz _
        have hu_rem_comp :
            IsTensorRankOneCompletion (reshapeObsTensor U) (reshapeObsSet Ω k) u_rem :=
          isTensorRankOneCompletion_iff.mpr fun _ hs ↦ by rw [reshapeObsTensor_of_mem U hs]; rfl
        let v_rem' := Function.update v_rem 0 (α_k • v_rem 0)
        have hv_rem'_comp :
            IsTensorRankOneCompletion (reshapeObsTensor U) (reshapeObsSet Ω k) v_rem' :=
          isTensorRankOneCompletion_iff.mpr fun slice hs ↦ by
            have hout := congrFun (Matrix.outerProd_update_smul v_rem 0 α_k (v_rem 0)) slice
            rw [Function.update_eq_self] at hout; rw [reshapeObsTensor_of_mem U hs, hout]
            exact congrFun hUV ⟨toLex slice, mem_reshapeObsSet.mp hs⟩
        have huniq_rem := ih hfull_rem hA_rem (hdet_sub U hU_mem hU_ne) ⟨u_rem, hu_rem_comp⟩
        intro (s : Fin (d + 2))
        obtain ⟨γ, hγ, hs_eq⟩ := (hasUniqueTensorRankOneCompletion_iff.mp huniq_rem).2
          u_rem v_rem' hu_rem_comp hv_rem'_comp s
        by_cases hs0 : s = 0
        · subst hs0; exact ⟨γ * α_k, mul_ne_zero hγ hα_k,
            by simpa [u_rem, v_rem, v_rem', smul_smul] using hs_eq⟩
        · exact ⟨γ, hγ, by simpa [u_rem, v_rem, v_rem', Function.update_of_ne hs0] using hs_eq⟩
end RankOneDeterminable

end Papers.arxiv_2604_23104

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitaly Tarasov, Alexander Varchenko,
   "Monodromy Eigenvectors for Difference Equations with Root-of-Unity Step", arXiv:2609.17742
   (v2), https://arxiv.org/abs/2609.17742v2. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_17742.MultConnection
public import Papers.arxiv_2609_17742.WeightIntertwining

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import all Papers.arxiv_2609_17742.MultConnection

/-!
# Site-Cycle Intertwining Chains and One-Site Coboundary Identity

This module provides the two algebraic pillars of the multiplicative integral representation
(Theorem `\ref{thm 7.4}` of Tarasov--Varchenko, `arXiv:2609.17742v2`):

1. **Adjacent `R`-matrix intertwining chains**:
   - `qkzRightProd_weightVec`: applying `qkzRightProd` to `weightVec` cycles site `m` to the last
     position `n - 1` via `rightCyclePerm`.
   - `qkzLeftProd_perm_weightVec`: applying `qkzLeftProd` to the `p`-shifted weight vector with
     site `m` placed at position `0` returns `weightVec q μ t (mulShift z m p)`.
   - `permWeightSpace_conj_twistOp`: conjugation of `twistOp` by `permWeightSpace`.
2. **One-site coboundary identity at the last site `n - 1`**:
   - `shiftSet`, `phiChain`, its exact cancellation formula (`phiChain_eq`), and its telescoping
     coboundary identity (`phiChain_telescope`).
   - `oneSiteB`, `oneSiteCoboundaryCoord`, `oneSiteCoboundaryVec`, and the exact one-site
     coboundary identity (`oneSite_coboundary_identity`).

All results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2609_17742

public section

open scoped BigOperators

/-! ### Part 1: Site Cycle Permutations and Adjacent R-Matrix Intertwining Chains -/

section SitePermutations

/-- The last site `⟨n - 1, _⟩ : Fin n` for `n > 0`. -/
def lastSite {n : ℕ} (hn : 0 < n) : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩

theorem lastSite_val {n : ℕ} (hn : 0 < n) : (lastSite hn).1 = n - 1 := by rfl

theorem lt_lastSite_of_ne {n : ℕ} (hn : 0 < n) {i : Fin n} (hi : i ≠ lastSite hn) :
    i < lastSite hn := by
  have hne : i.1 ≠ n - 1 := fun h ↦ hi (Fin.ext h)
  rw [Fin.lt_def, lastSite_val]; omega

/-- Cyclic shift on `Fin n` sending `0 ↦ n - 1` and `k + 1 ↦ k`. -/
def cycleLastToZero {n : ℕ} (hn : 0 < n) : Equiv.Perm (Fin n) where
  toFun i := if h : i.1 = 0 then lastSite hn else ⟨i.1 - 1, by omega⟩
  invFun i := if h : i.1 + 1 < n then ⟨i.1 + 1, h⟩ else ⟨0, hn⟩
  left_inv i := by
    by_cases h0 : i.1 = 0
    · have hnot : ¬ ((lastSite hn).1 + 1 < n) := by simp [lastSite_val]; omega
      simp [h0, hnot, Fin.ext_iff]
    · have hlt : i.1 - 1 + 1 < n := by omega
      simp only [h0, ↓reduceDIte, hlt, Fin.ext_iff]; omega
  right_inv i := by
    by_cases hlt : i.1 + 1 < n
    · have h0 : ¬ (i.1 + 1 = 0) := by omega
      simp only [hlt, ↓reduceDIte, h0, Fin.ext_iff]; omega
    · simp only [hlt, ↓reduceDIte, Fin.ext_iff, lastSite_val]; omega

theorem cycleLastToZero_zero {n : ℕ} (hn : 0 < n) :
    cycleLastToZero hn ⟨0, hn⟩ = lastSite hn := by
  simp [cycleLastToZero]

theorem cycleLastToZero_apply_of_pos {n : ℕ} (hn : 0 < n) {i : Fin n} (hi : 0 < i.1) :
    cycleLastToZero hn i = ⟨i.1 - 1, by omega⟩ := by
  simp [cycleLastToZero, Nat.ne_of_gt hi]

theorem cycleLastToZero_symm_lastSite {n : ℕ} (hn : 0 < n) :
    (cycleLastToZero hn).symm (lastSite hn) = ⟨0, hn⟩ := by
  have hnot : ¬ ((lastSite hn).1 + 1 < n) := by simp [lastSite_val]; omega
  simp [cycleLastToZero, hnot]

theorem cycleLastToZero_symm_val_of_ne {n : ℕ} (hn : 0 < n) {i : Fin n} (hi : i ≠ lastSite hn) :
    ((cycleLastToZero hn).symm i).1 = i.1 + 1 := by
  have hlt : i.1 + 1 < n := by
    have h := lt_lastSite_of_ne hn hi; rw [Fin.lt_def, lastSite_val] at h; omega
  simp [cycleLastToZero, hlt]

theorem zero_lt_cycleLastToZero_symm_of_ne {n : ℕ} (hn : 0 < n) {i : Fin n}
    (hi : i ≠ lastSite hn) : (⟨0, hn⟩ : Fin n) < (cycleLastToZero hn).symm i := by
  rw [Fin.lt_def, cycleLastToZero_symm_val_of_ne hn hi]; simp

theorem cycleLastToZero_symm_lt_iff {n : ℕ} (hn : 0 < n) {i j : Fin n}
    (hi : i ≠ lastSite hn) (hj : j ≠ lastSite hn) :
    (cycleLastToZero hn).symm i < (cycleLastToZero hn).symm j ↔ i < j := by
  rw [Fin.lt_def, Fin.lt_def, cycleLastToZero_symm_val_of_ne hn hi,
    cycleLastToZero_symm_val_of_ne hn hj]; omega

/-- Partial right-cycle permutation moving site `m` rightward by `d` adjacent swaps. -/
def rightCyclePerm {n : ℕ} (m : Fin n) : ℕ → Equiv.Perm (Fin n)
  | 0 => 1
  | d + 1 => if hd : m.1 + 1 + d < n then
      rightCyclePerm m d * Equiv.swap ⟨m.1 + d, by omega⟩ ⟨m.1 + 1 + d, hd⟩
    else rightCyclePerm m d

@[simp]
theorem rightCyclePerm_zero {n : ℕ} (m : Fin n) : rightCyclePerm m 0 = 1 := by rfl

theorem rightCyclePerm_succ_of_lt {n : ℕ} (m : Fin n) {d : ℕ} (hd : m.1 + 1 + d < n) :
    rightCyclePerm m (d + 1) =
      rightCyclePerm m d * Equiv.swap ⟨m.1 + d, by omega⟩ ⟨m.1 + 1 + d, hd⟩ := by
  simp [rightCyclePerm, hd]

theorem rightCyclePerm_apply {n : ℕ} (m : Fin n) {d : ℕ} (hd : m.1 + d < n) (i : Fin n) :
    (i.1 < m.1 → rightCyclePerm m d i = i) ∧
    (m.1 ≤ i.1 → ∀ hi : i.1 < m.1 + d, rightCyclePerm m d i = ⟨i.1 + 1, by omega⟩) ∧
    (i.1 = m.1 + d → rightCyclePerm m d i = m) ∧
    (m.1 + d < i.1 → rightCyclePerm m d i = i) := by
  induction d generalizing i with
  | zero =>
    refine ⟨fun _ ↦ rfl, fun h1 h2 ↦ by omega, fun h ↦ Fin.ext (by simpa using h), fun _ ↦ rfl⟩
  | succ d ih =>
    have hd' : m.1 + 1 + d < n := by omega
    rw [rightCyclePerm_succ_of_lt m hd']
    let a : Fin n := ⟨m.1 + d, by omega⟩
    let b : Fin n := ⟨m.1 + 1 + d, hd'⟩
    have hstep : ∀ x, (rightCyclePerm m d * Equiv.swap a b) x =
        rightCyclePerm m d (Equiv.swap a b x) := fun _ ↦ rfl
    refine ⟨fun hlt ↦ ?_, fun hle hlt ↦ ?_, fun heq ↦ ?_, fun hgt ↦ ?_⟩
    · rw [hstep, Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_lt (Fin.lt_def.mpr (by dsimp [a]; omega)))
        (Fin.ne_of_lt (Fin.lt_def.mpr (by dsimp [b]; omega)))]
      exact (ih (by omega) i).1 hlt
    · by_cases hi : i.1 = m.1 + d
      · have hia : i = a := Fin.ext hi
        rw [hstep, show Equiv.swap a b i = b by rw [hia, Equiv.swap_apply_left]]
        have hb := (ih (by omega) b).2.2.2 (by dsimp [b]; omega)
        rw [hb]; exact Fin.ext (by dsimp [b]; omega)
      · rw [hstep, Equiv.swap_apply_of_ne_of_ne (fun h ↦ hi (congrArg Fin.val h))
          (fun h ↦ by have := congrArg Fin.val h; dsimp [b] at this; omega)]
        exact (ih (by omega) i).2.1 hle (by omega)
    · have hib : i = b := Fin.ext (by dsimp [b]; omega)
      rw [hstep, hib, Equiv.swap_apply_right]
      exact (ih (by omega) a).2.2.1 rfl
    · rw [hstep, Equiv.swap_apply_of_ne_of_ne
        (fun h ↦ by have := congrArg Fin.val h; dsimp [a] at this; omega)
        (fun h ↦ by have := congrArg Fin.val h; dsimp [b] at this; omega)]
      exact (ih (by omega) i).2.2.2 (by omega)

/-- Full right-cycle permutation moving site `m` to the last position `n - 1`. -/
def rightCycleFull {n : ℕ} (m : Fin n) : Equiv.Perm (Fin n) :=
  rightCyclePerm m (n - (m.1 + 1))

theorem rightCycleFull_lastSite {n : ℕ} (m : Fin n) :
    rightCycleFull m (lastSite (Nat.zero_lt_of_lt m.2)) = m := by
  have hd : m.1 + (n - (m.1 + 1)) < n := by omega
  exact (rightCyclePerm_apply m hd _).2.2.1 (by simp [lastSite_val]; omega)

/-- Partial left-cycle permutation starting from `rightCycleFull m * cycleLastToZero` and
advancing site `m` rightward from position `0` to position `s ≤ m`. -/
def leftCyclePerm {n : ℕ} (m : Fin n) : ℕ → Equiv.Perm (Fin n)
  | 0 => rightCycleFull m * cycleLastToZero (Nat.zero_lt_of_lt m.2)
  | s + 1 => if hs : s < m.1 then
      leftCyclePerm m s * Equiv.swap ⟨s, lt_trans hs m.2⟩ ⟨s + 1, by omega⟩
    else leftCyclePerm m s

theorem leftCyclePerm_zero {n : ℕ} (m : Fin n) :
    leftCyclePerm m 0 = rightCycleFull m * cycleLastToZero (Nat.zero_lt_of_lt m.2) := by rfl

theorem leftCyclePerm_succ_of_lt {n : ℕ} (m : Fin n) {s : ℕ} (hs : s < m.1) :
    leftCyclePerm m (s + 1) =
      leftCyclePerm m s * Equiv.swap ⟨s, lt_trans hs m.2⟩ ⟨s + 1, by omega⟩ := by
  simp [leftCyclePerm, hs]

theorem leftCyclePerm_apply {n : ℕ} (m : Fin n) {s : ℕ} (hs : s ≤ m.1) (i : Fin n) :
    (i.1 < s → leftCyclePerm m s i = i) ∧
    (i.1 = s → leftCyclePerm m s i = m) ∧
    (s < i.1 → i.1 ≤ m.1 → leftCyclePerm m s i = ⟨i.1 - 1, by omega⟩) ∧
    (m.1 < i.1 → leftCyclePerm m s i = i) := by
  induction s generalizing i with
  | zero =>
    have hn : 0 < n := Nat.zero_lt_of_lt m.2
    have hd : m.1 + (n - (m.1 + 1)) < n := by omega
    refine ⟨fun h ↦ by omega, fun h0 ↦ ?_, fun hpos hle ↦ ?_, fun hgt ↦ ?_⟩
    · have hi : i = ⟨0, hn⟩ := Fin.ext h0
      rw [leftCyclePerm_zero, Equiv.Perm.mul_apply, hi, cycleLastToZero_zero,
        rightCycleFull_lastSite]
    · rw [leftCyclePerm_zero, Equiv.Perm.mul_apply, cycleLastToZero_apply_of_pos hn hpos]
      exact (rightCyclePerm_apply m hd ⟨i.1 - 1, by omega⟩).1 (by dsimp; omega)
    · rw [leftCyclePerm_zero, Equiv.Perm.mul_apply, cycleLastToZero_apply_of_pos hn (by omega)]
      have h2 := (rightCyclePerm_apply m hd ⟨i.1 - 1, by omega⟩).2.1 (by dsimp; omega)
        (by dsimp; omega)
      rw [rightCycleFull, h2]; exact Fin.ext (by dsimp; omega)
  | succ s ih =>
    have hslt : s < m.1 := by omega
    rw [leftCyclePerm_succ_of_lt m hslt]
    let a : Fin n := ⟨s, lt_trans hslt m.2⟩
    let b : Fin n := ⟨s + 1, by omega⟩
    have hstep : ∀ x, (leftCyclePerm m s * Equiv.swap a b) x =
        leftCyclePerm m s (Equiv.swap a b x) := fun _ ↦ rfl
    refine ⟨fun hlt ↦ ?_, fun heq ↦ ?_, fun hgt hle ↦ ?_, fun hgt ↦ ?_⟩
    · by_cases his : i.1 = s
      · have hia : i = a := Fin.ext his
        rw [hstep, hia, Equiv.swap_apply_left]
        exact (ih (by omega) b).2.2.1 (by dsimp [b]; omega) (by dsimp [b]; omega)
      · rw [hstep, Equiv.swap_apply_of_ne_of_ne (fun h ↦ his (congrArg Fin.val h))
          (fun h ↦ by have := congrArg Fin.val h; dsimp [b] at this; omega)]
        exact (ih (by omega) i).1 (by omega)
    · have hib : i = b := Fin.ext heq
      rw [hstep, hib, Equiv.swap_apply_right]
      exact (ih (by omega) a).2.1 rfl
    · rw [hstep, Equiv.swap_apply_of_ne_of_ne
        (fun h ↦ by have := congrArg Fin.val h; dsimp [a] at this; omega)
        (fun h ↦ by have := congrArg Fin.val h; dsimp [b] at this; omega)]
      exact (ih (by omega) i).2.2.1 (by omega) hle
    · rw [hstep, Equiv.swap_apply_of_ne_of_ne
        (fun h ↦ by have := congrArg Fin.val h; dsimp [a] at this; omega)
        (fun h ↦ by have := congrArg Fin.val h; dsimp [b] at this; omega)]
      exact (ih (by omega) i).2.2.2 hgt

theorem leftCyclePerm_end {n : ℕ} (m : Fin n) : leftCyclePerm m m.1 = 1 := by
  ext i
  rcases lt_trichotomy i.1 m.1 with hlt | heq | hgt
  · exact congrArg Fin.val ((leftCyclePerm_apply m le_rfl i).1 hlt)
  · rw [(leftCyclePerm_apply m le_rfl i).2.1 heq]; exact heq.symm
  · exact congrArg Fin.val ((leftCyclePerm_apply m le_rfl i).2.2.2 hgt)

end SitePermutations

section IntertwiningChains
variable {q : ℂ} {n r : ℕ} {μ : Fin n → ℂ}

private theorem rMatrixOnWeight_congr (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) (r : ℕ)
    {a₁ a₂ b₁ b₂ : Fin n} (ha : a₁ = a₂) (hb : b₁ = b₂) (h1 : a₁ ≠ b₁) (h2 : a₂ ≠ b₂)
    {x₁ x₂ : ℂ} (hx : x₁ = x₂) :
    rMatrixOnWeight hq hμ r a₁ b₁ h1 x₁ = rMatrixOnWeight hq hμ r a₂ b₂ h2 x₂ := by
  subst ha; subst hb; subst hx; rfl

theorem permWeightSpace_one (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) (r : ℕ)
    (v : WeightSpace q (μ ∘ (1 : Equiv.Perm (Fin n))) r) :
    permWeightSpace hq hμ r 1 v = v := by
  apply (weightSpaceBasis hq hμ r).repr.injective; ext idx
  rw [weightSpaceBasis_repr_permWeightSpace,
    show (1 : Equiv.Perm (Fin n)).symm = 1 from rfl, permWeightIdx_one]; rfl

/-- Conjugation of `twistOp` by `permWeightSpace`. -/
theorem permWeightSpace_conj_twistOp (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) (κ : ℂ) (r : ℕ)
    (σ : Equiv.Perm (Fin n)) (i : Fin n) (v : WeightSpace q (μ ∘ σ) r) :
    permWeightSpace hq hμ r σ (twistOp hq (fun j ↦ hμ (σ j)) κ r i v) =
      twistOp hq hμ κ r (σ i) (permWeightSpace hq hμ r σ v) := by
  have hlin : (permWeightSpace hq hμ r σ).toLinearMap ∘ₗ
        twistOp hq (fun j ↦ hμ (σ j)) κ r i =
      twistOp hq hμ κ r (σ i) ∘ₗ (permWeightSpace hq hμ r σ).toLinearMap := by
    apply (weightSpaceBasis (μ := μ ∘ σ) hq (fun j ↦ hμ (σ j)) r).ext; intro idx
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, twistOp_basis_apply,
      map_smul, permWeightSpace_basis_apply, twistOp_basis_apply, permWeightIdx_apply,
      Equiv.symm_apply_apply]
  exact LinearMap.congr_fun hlin v

/-- Action of `qkzRightProd` on `weightVec`: moves site `m` to the last position `n - 1`. -/
theorem qkzRightProd_weightVec (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) {z : Fin n → ℂ}
    {t : Fin r → ℂ} (ht0 : ∀ j, t j ≠ 0) (hinj : Function.Injective t) (m : Fin n) {p : ℂ}
    (hz : z ∈ qkzDomain q μ p r) :
    qkzRightProd hq hμ r m z (weightVec q μ t z) =
      permWeightSpace hq hμ r (rightCycleFull m)
        (weightVec q (μ ∘ rightCycleFull m) t (z ∘ rightCycleFull m)) := by
  rw [qkzRightProd_def, rightCycleFull]
  suffices hstep : ∀ d : ℕ, m.1 + d < n →
      qkzRightProdUpto hq hμ r m z d (weightVec q μ t z) =
        permWeightSpace hq hμ r (rightCyclePerm m d)
          (weightVec q (μ ∘ rightCyclePerm m d) t (z ∘ rightCyclePerm m d)) by
    exact hstep (n - (m.1 + 1)) (by omega)
  intro d; induction d with
  | zero =>
    intro _
    rw [qkzRightProdUpto_zero, rightCyclePerm_zero, one_apply_eq_self]
    exact (permWeightSpace_one hq hμ r _).symm
  | succ d ih =>
    intro hlt
    have hd : m.1 + 1 + d < n := by omega
    rw [qkzRightProdUpto_succ_of_lt hq hμ r m z hd, mul_apply_eq_comp, ih (by omega)]
    set σ := rightCyclePerm m d
    let a : Fin n := ⟨m.1 + d, by omega⟩
    let b : Fin n := ⟨a.1 + 1, by dsimp [a]; omega⟩
    have hbe : b = ⟨m.1 + 1 + d, hd⟩ := Fin.ext (by dsimp [a, b]; omega)
    have hσa : σ a = m := (rightCyclePerm_apply m (by omega) a).2.2.1 rfl
    have hσb : σ b = b := (rightCyclePerm_apply m (by omega) b).2.2.2 (by dsimp [a, b]; omega)
    have hab : a ≠ b := Fin.ne_of_lt (Fin.lt_def.mpr (by dsimp [a, b]; omega))
    have hmb : m ≠ ⟨m.1 + 1 + d, hd⟩ := fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
    have hrcongr := rMatrixOnWeight_congr hq hμ r hσa.symm (hbe.symm.trans hσb.symm) hmb
      (σ.injective.ne hab)
      (show z m / z ⟨m.1 + 1 + d, hd⟩ = (z ∘ σ) a / (z ∘ σ) b by
        rw [Function.comp_apply, Function.comp_apply, hσa, hσb, hbe])
    rw [hrcongr, ← permWeightSpace_conj_rMatrixOnWeight hq hμ r σ hab]
    have hden : rMatrixDenom q ((μ ∘ σ) a) ((μ ∘ σ) b) ((z ∘ σ) a / (z ∘ σ) b) r ≠ 0 := by
      rw [Function.comp_apply, Function.comp_apply, Function.comp_apply, Function.comp_apply,
        hσa, hσb, hbe]
      simpa using hz.2 m ⟨m.1 + 1 + d, hd⟩ hmb 0
    have hadj := rMatrixOnWeight_adj_weightVec (μ := μ ∘ σ) (z := z ∘ σ) hq (fun j ↦ hμ (σ j))
      (fun j ↦ hz.1 (σ j)) ht0 hinj a (by dsimp [a]; omega) hden
    rw [hadj]
    have hperm : σ * Equiv.swap a b = rightCyclePerm m (d + 1) := by
      rw [rightCyclePerm_succ_of_lt m hd, hbe]
    exact (permWeightSpace_trans hq hμ r σ (Equiv.swap a b)
      (weightVec q (μ ∘ ⇑(σ * Equiv.swap a b)) t (z ∘ ⇑(σ * Equiv.swap a b)))).trans
      (by rw [hperm])

/-- Action of `qkzLeftProd` on the cycled `p`-shifted weight vector recovers
`weightVec q μ t (mulShift z m p)`. -/
theorem qkzLeftProd_perm_weightVec (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) {z : Fin n → ℂ}
    {t : Fin r → ℂ} (ht0 : ∀ j, t j ≠ 0) (hinj : Function.Injective t) (m : Fin n) {p : ℂ}
    (hp : p ≠ 0) (hz : z ∈ qkzDomain q μ p r) :
    let σ₀ := leftCyclePerm m 0
    qkzLeftProd hq hμ p r m z
        (permWeightSpace hq hμ r σ₀
          (weightVec q (μ ∘ σ₀) t (mulShift (z ∘ σ₀) ⟨0, Nat.zero_lt_of_lt m.2⟩ p))) =
      weightVec q μ t (mulShift z m p) := by
  intro σ₀
  have hshift_eq : mulShift (z ∘ σ₀) ⟨0, Nat.zero_lt_of_lt m.2⟩ p = (mulShift z m p) ∘ σ₀ := by
    ext i
    have h0 : σ₀ ⟨0, Nat.zero_lt_of_lt m.2⟩ = m :=
      (leftCyclePerm_apply m (Nat.zero_le m.1) ⟨0, Nat.zero_lt_of_lt m.2⟩).2.1 rfl
    by_cases hi : i = ⟨0, Nat.zero_lt_of_lt m.2⟩
    · subst hi; simp [h0]
    · have hne : σ₀ i ≠ m := fun h ↦ hi (σ₀.injective (h.trans h0.symm))
      simp [hi, hne]
  rw [hshift_eq]
  suffices hstep : ∀ s : ℕ, s ≤ m.1 →
      qkzLeftProdUpto hq hμ p r m z s
          (permWeightSpace hq hμ r σ₀ (weightVec q (μ ∘ σ₀) t ((mulShift z m p) ∘ σ₀))) =
        permWeightSpace hq hμ r (leftCyclePerm m s)
          (weightVec q (μ ∘ leftCyclePerm m s) t ((mulShift z m p) ∘ leftCyclePerm m s)) by
    have hfinal := hstep m.1 le_rfl
    rw [qkzLeftProd_def, hfinal, leftCyclePerm_end m, permWeightSpace_one]; rfl
  intro s; induction s with
  | zero => intro _; simp [qkzLeftProdUpto_zero, σ₀]
  | succ s ih =>
    intro hsle
    have hslt : s < m.1 := by omega
    rw [qkzLeftProdUpto_succ_of_lt hq hμ p r m z hslt, mul_apply_eq_comp, ih (by omega)]
    set σ := leftCyclePerm m s
    let a : Fin n := ⟨s, lt_trans hslt m.2⟩
    let b : Fin n := ⟨a.1 + 1, by dsimp [a]; omega⟩
    let zShift := mulShift z m p
    have hσa : σ a = m := (leftCyclePerm_apply m (le_of_lt hslt) a).2.1 rfl
    have hσb : σ b = a := by
      have h := (leftCyclePerm_apply m (le_of_lt hslt) b).2.2.1 (by dsimp [a, b]; omega)
        (by dsimp [a, b]; omega)
      rw [show σ b = leftCyclePerm m s b from rfl, h]; exact Fin.ext rfl
    have hab : a ≠ b := Fin.ne_of_lt (Fin.lt_def.mpr (by dsimp [a, b]; omega))
    have hma : m ≠ a := fun h ↦ by have := congrArg Fin.val h; dsimp [a] at this; omega
    have hzShift_eq : p * z m / z a = (zShift ∘ σ) a / (zShift ∘ σ) b := by
      simp [zShift, Function.comp_apply, hσa, hσb, hma.symm]
    have hrcongr := rMatrixOnWeight_congr hq hμ r hσa.symm hσb.symm hma (σ.injective.ne hab)
      hzShift_eq
    rw [hrcongr, ← permWeightSpace_conj_rMatrixOnWeight hq hμ r σ hab]
    have hzShift0 : ∀ j, (zShift ∘ σ) j ≠ 0 := fun j ↦ by
      by_cases hj : σ j = m <;> simp [zShift, Function.comp_apply, hj, hp, hz.1]
    have hden : rMatrixDenom q ((μ ∘ σ) a) ((μ ∘ σ) b) ((zShift ∘ σ) a / (zShift ∘ σ) b) r ≠ 0 := by
      rw [← hzShift_eq]; simp only [Function.comp_apply, hσa, hσb]; simpa using hz.2 m a hma 1
    have hadj := rMatrixOnWeight_adj_weightVec (μ := μ ∘ σ) (z := zShift ∘ σ) hq
      (fun j ↦ hμ (σ j)) hzShift0 ht0 hinj a (by dsimp [a]; omega) hden
    rw [hadj]
    have hperm : σ * Equiv.swap a b = leftCyclePerm m (s + 1) := by
      rw [leftCyclePerm_succ_of_lt m hslt]
    exact (permWeightSpace_trans hq hμ r σ (Equiv.swap a b)
      (weightVec q (μ ∘ ⇑(σ * Equiv.swap a b)) t (zShift ∘ ⇑(σ * Equiv.swap a b)))).trans
      (by rw [hperm])

theorem masterPhi_perm_sites (q : ℂ) (μ : Fin n → ℂ) (κ p : ℂ) (l : Fin r)
    (t : Fin r → ℂ) (z : Fin n → ℂ) (σ : Equiv.Perm (Fin n)) :
    masterPhi q (μ ∘ σ) κ p l t (z ∘ σ) = masterPhi q μ κ p l t z := by
  simp only [masterPhi_def, Function.comp_apply]
  congr 2
  exact Equiv.prod_comp σ (fun i ↦ (1 - μ i * (t l / z i)) / (μ i - p * (t l / z i)))

theorem masterPsi_perm_sites (μ : Fin n → ℂ) (p : ℂ) (m : Fin n)
    (t : Fin r → ℂ) (z : Fin n → ℂ) (σ : Equiv.Perm (Fin n)) :
    masterPsi (μ ∘ σ) p m t (z ∘ σ) = masterPsi μ p (σ m) t z := by
  simp [masterPsi_def]

theorem mem_masterDomain_perm_sites {p : ℂ} {t : Fin r → ℂ} {z : Fin n → ℂ}
    (hmem : (t, z) ∈ masterDomain q μ p) (σ : Equiv.Perm (Fin n)) :
    (t, z ∘ σ) ∈ masterDomain q (μ ∘ σ) p :=
  ⟨hmem.1, fun i ↦ hmem.2.1 (σ i), fun l i c ↦ hmem.2.2.1 l (σ i) c, hmem.2.2.2⟩

theorem injective_of_mem_masterDomain {p : ℂ} {t : Fin r → ℂ} {z : Fin n → ℂ}
    (hmem : (t, z) ∈ masterDomain q μ p) : Function.Injective t := by
  intro a b hab
  by_contra hne
  have h1 := (hmem.2.2.2 a b hne 0).1
  simp only [zpow_zero, one_mul, hab, div_self (hmem.1 b), sub_self, ne_eq, not_true_eq_false] at h1

end IntertwiningChains

/-! ### Part 2: One-Site Coboundary at the Last Site -/

section PhiChainAndTelescope

/-- Multiplicative shift of `t : Fin r → ℂ` on all indices in `S : Finset (Fin r)` by `p`. -/
def shiftSet {r : ℕ} (S : Finset (Fin r)) (p : ℂ) (t : Fin r → ℂ) : Fin r → ℂ :=
  fun j ↦ if j ∈ S then p * t j else t j

theorem shiftSet_def {r : ℕ} (S : Finset (Fin r)) (p : ℂ) (t : Fin r → ℂ) :
    shiftSet S p t = fun j ↦ if j ∈ S then p * t j else t j := by rfl

@[simp]
theorem shiftSet_apply {r : ℕ} (S : Finset (Fin r)) (p : ℂ) (t : Fin r → ℂ) (j : Fin r) :
    shiftSet S p t j = if j ∈ S then p * t j else t j := by rfl

@[simp]
theorem shiftSet_empty {r : ℕ} (p : ℂ) (t : Fin r → ℂ) : shiftSet ∅ p t = t := by
  ext j; simp

theorem shiftSet_insert {r : ℕ} {S : Finset (Fin r)} {m : Fin r} (hm : m ∉ S) (p : ℂ)
    (t : Fin r → ℂ) : shiftSet (insert m S) p t = shiftSet S p (mulShift t m p) := by
  ext j; by_cases hjm : j = m
  · subst hjm; simp [hm]
  · simp [hjm]

/-- Ordered product of `masterPhi` along the variables in `S : Finset (Fin r)` in increasing order:
`∏ b ∈ S, Φ_b(shift_{j ∈ S, j < b} t; z)`. -/
noncomputable def phiChain (q : ℂ) {n r : ℕ} (μ : Fin n → ℂ) (κ p : ℂ)
    (S : Finset (Fin r)) (t : Fin r → ℂ) (z : Fin n → ℂ) : ℂ :=
  ∏ b ∈ S, masterPhi q μ κ p b (shiftSet (S.filter (fun j ↦ j < b)) p t) z

theorem phiChain_def (q : ℂ) {n r : ℕ} (μ : Fin n → ℂ) (κ p : ℂ)
    (S : Finset (Fin r)) (t : Fin r → ℂ) (z : Fin n → ℂ) :
    phiChain q μ κ p S t z =
      ∏ b ∈ S, masterPhi q μ κ p b (shiftSet (S.filter (fun j ↦ j < b)) p t) z := by rfl

@[simp]
theorem phiChain_empty (q : ℂ) {n r : ℕ} (μ : Fin n → ℂ) (κ p : ℂ)
    (t : Fin r → ℂ) (z : Fin n → ℂ) : phiChain q μ κ p ∅ t z = 1 := by
  simp [phiChain]

theorem phiChain_eq_min_mul (q : ℂ) {n r : ℕ} (μ : Fin n → ℂ) (κ p : ℂ)
    {S : Finset (Fin r)} (hS : S.Nonempty) (t : Fin r → ℂ) (z : Fin n → ℂ) :
    let m := S.min' hS
    phiChain q μ κ p S t z =
      masterPhi q μ κ p m t z * phiChain q μ κ p (S.erase m) (mulShift t m p) z := by
  intro m
  have hmS : m ∈ S := Finset.min'_mem S hS
  rw [phiChain_def, ← Finset.mul_prod_erase S _ hmS]
  congr 1
  · have hemp : S.filter (fun j ↦ j < m) = ∅ := by
      ext j; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_lt]
      exact fun hj ↦ Finset.min'_le S j hj
    rw [hemp, shiftSet_empty]
  · rw [phiChain_def]
    refine Finset.prod_congr rfl fun b hb ↦ ?_
    have hmb : m < b := lt_of_le_of_ne (Finset.min'_le S b (Finset.mem_erase.mp hb).2)
      (Ne.symm (Finset.mem_erase.mp hb).1)
    have hflt : S.filter (fun j ↦ j < b) = insert m ((S.erase m).filter (fun j ↦ j < b)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
      by_cases hjm : j = m
      · subst hjm; simp [hmS, hmb]
      · simp [hjm]
    rw [hflt, shiftSet_insert (by simp)]

/-- Telescoping coboundary identity for `phiChain` over any subset `S : Finset (Fin r)`. -/
theorem phiChain_telescope (q : ℂ) {n r : ℕ} (μ : Fin n → ℂ) (κ p : ℂ)
    (S : Finset (Fin r)) (B : (Fin r → ℂ) → ℂ) (t : Fin r → ℂ) (z : Fin n → ℂ) :
    B t - phiChain q μ κ p S t z * B (shiftSet S p t) =
      ∑ l ∈ S,
        (masterPhi q μ κ p l t z *
            (-(phiChain q μ κ p (S.filter (fun j ↦ l < j)) (mulShift t l p) z *
              B (shiftSet (S.filter (fun j ↦ l < j)) p (mulShift t l p)))) -
          (-(phiChain q μ κ p (S.filter (fun j ↦ l < j)) t z *
            B (shiftSet (S.filter (fun j ↦ l < j)) p t)))) := by
  suffices ∀ k : ℕ, ∀ S : Finset (Fin r), S.card = k →
      B t - phiChain q μ κ p S t z * B (shiftSet S p t) =
        ∑ l ∈ S,
          (masterPhi q μ κ p l t z *
              (-(phiChain q μ κ p (S.filter (fun j ↦ l < j)) (mulShift t l p) z *
                B (shiftSet (S.filter (fun j ↦ l < j)) p (mulShift t l p)))) -
            (-(phiChain q μ κ p (S.filter (fun j ↦ l < j)) t z *
              B (shiftSet (S.filter (fun j ↦ l < j)) p t)))) from this S.card S rfl
  intro k; induction k with
  | zero =>
    intro S hcard; rw [Finset.card_eq_zero.mp hcard]; simp
  | succ k ih =>
    intro S hcard
    have hS : S.Nonempty := Finset.card_pos.mp (by omega)
    set m := S.min' hS
    have hmS : m ∈ S := Finset.min'_mem S hS
    set S' := S.erase m
    have hcard' : S'.card = k := by rw [Finset.card_erase_of_mem hmS, hcard]; omega
    have hSm : S.filter (fun j ↦ m < j) = S' := by
      ext j; simp only [Finset.mem_filter, S', Finset.mem_erase]
      refine ⟨fun ⟨hj, hlt⟩ ↦ ⟨ne_of_gt hlt, hj⟩, fun ⟨hne, hj⟩ ↦ ⟨hj, ?_⟩⟩
      exact lt_of_le_of_ne (Finset.min'_le S j hj) (Ne.symm hne)
    have hSl : ∀ l ∈ S', S.filter (fun j ↦ l < j) = S'.filter (fun j ↦ l < j) := fun l hl ↦ by
      ext j; simp only [Finset.mem_filter, S', Finset.mem_erase]
      have hml : m < l := lt_of_le_of_ne (Finset.min'_le S l (Finset.mem_erase.mp hl).2)
        (Ne.symm (Finset.mem_erase.mp hl).1)
      exact ⟨fun ⟨hj, hlj⟩ ↦ ⟨⟨ne_of_gt (lt_trans hml hlj), hj⟩, hlj⟩,
        fun ⟨⟨_, hj⟩, hlj⟩ ↦ ⟨hj, hlj⟩⟩
    rw [← Finset.add_sum_erase S _ hmS, hSm]
    have hsum' : (∑ l ∈ S',
        (masterPhi q μ κ p l t z *
            (-(phiChain q μ κ p (S.filter (fun j ↦ l < j)) (mulShift t l p) z *
              B (shiftSet (S.filter (fun j ↦ l < j)) p (mulShift t l p)))) -
          (-(phiChain q μ κ p (S.filter (fun j ↦ l < j)) t z *
            B (shiftSet (S.filter (fun j ↦ l < j)) p t))))) =
        B t - phiChain q μ κ p S' t z * B (shiftSet S' p t) := by
      rw [ih S' hcard']
      exact Finset.sum_congr rfl fun l hl ↦ by rw [hSl l hl]
    rw [hsum', phiChain_eq_min_mul q μ κ p hS t z,
      show shiftSet S p t = shiftSet S' p (mulShift t m p) by
        rw [← shiftSet_insert (Finset.notMem_erase m S), Finset.insert_erase hmS]]
    ring

private lemma pair_tt_cancel {q p u : ℂ} (hp : p ≠ 0) (hu : u ≠ 0)
    (hd1 : 1 - u / p ≠ 0) (hd2 : 1 - q ^ 2 * u ≠ 0) (hd3 : 1 - u⁻¹ ≠ 0)
    (hd4 : 1 - p * q ^ 2 * u⁻¹ ≠ 0) :
    (((1 - p * (u / p)) * (q ^ 2 - u / p)) / ((1 - u / p) * (1 - p * q ^ 2 * (u / p)))) *
      (((1 - p * u⁻¹) * (q ^ 2 - u⁻¹)) / ((1 - u⁻¹) * (1 - p * q ^ 2 * u⁻¹))) = 1 := by
  have e1 : 1 - p * (u / p) = -u * (1 - u⁻¹) := by field_simp [hp, hu]; ring
  have e2 : q ^ 2 - u / p = -(p⁻¹ * u) * (1 - p * q ^ 2 * u⁻¹) := by field_simp [hp, hu]; ring
  have e3 : 1 - u / p = -(p⁻¹ * u) * (1 - p * u⁻¹) := by field_simp [hp, hu]; ring
  have e4 : 1 - p * q ^ 2 * (u / p) = -u * (q ^ 2 - u⁻¹) := by field_simp [hp, hu]; ring
  have hpu : 1 - p * u⁻¹ ≠ 0 := fun h0 ↦ hd1 (by rw [h0, mul_zero] at e3; exact e3)
  have hqu : q ^ 2 - u⁻¹ ≠ 0 := fun h0 ↦
    hd2 (by rw [h0, mul_zero] at e4; convert e4 using 1; field_simp [hp])
  rw [e1, e2, e3, e4, div_mul_div_comm]
  rw [show -u * (1 - u⁻¹) * (-(p⁻¹ * u) * (1 - p * q ^ 2 * u⁻¹)) * ((1 - p * u⁻¹) * (q ^ 2 - u⁻¹)) =
      (-(p⁻¹ * u) * (1 - p * u⁻¹) * (-u * (q ^ 2 - u⁻¹))) * ((1 - u⁻¹) * (1 - p * q ^ 2 * u⁻¹))
      by ring, div_self (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero
    (inv_ne_zero hp) hu)) hpu) (mul_ne_zero (neg_ne_zero.mpr hu) hqu)) (mul_ne_zero hd3 hd4))]

/-- Exact evaluation of `phiChain`: all intra-`S` `t`-interaction factors cancel pairwise to `1`,
leaving only `κ ^ |S|`, the `S`-site factors, and the `S × Sᶜ` cross factors. -/
theorem phiChain_eq (q : ℂ) {n r : ℕ} (μ : Fin n → ℂ) (κ : ℂ) {p : ℂ} (hp : p ≠ 0)
    (S : Finset (Fin r)) {t : Fin r → ℂ} {z : Fin n → ℂ} (hmem : (t, z) ∈ masterDomain q μ p) :
    phiChain q μ κ p S t z =
      κ ^ S.card *
        (∏ b ∈ S, ∏ i : Fin n, (1 - μ i * (t b / z i)) / (μ i - p * (t b / z i))) *
        (∏ b ∈ S, ∏ j ∈ Finset.univ.filter (fun j ↦ j ∉ S),
          ((1 - p * (t b / t j)) * (q ^ 2 - t b / t j)) /
            ((1 - t b / t j) * (1 - p * q ^ 2 * (t b / t j)))) := by
  let F : ℂ → ℂ := fun u ↦ ((1 - p * u) * (q ^ 2 - u)) / ((1 - u) * (1 - p * q ^ 2 * u))
  have hF1 : ∀ a b : Fin r, a ≠ b → F (t a / (p * t b)) * F (t b / t a) = 1 := fun a b hab ↦ by
    rw [show t a / (p * t b) = (t a / t b) / p by rw [div_mul_eq_div_div_swap],
      show t b / t a = (t a / t b)⁻¹ from (inv_div (t a) (t b)).symm]
    refine pair_tt_cancel hp (div_ne_zero (hmem.1 a) (hmem.1 b)) ?_
      (by simpa using (hmem.2.2.2 a b hab 0).2.2)
      (by simpa [inv_div] using (hmem.2.2.2 b a hab.symm 0).1) ?_
    · have h := (hmem.2.2.2 a b hab (-1)).1; rw [zpow_neg_one] at h; convert h using 1; ring
    · have h := (hmem.2.2.2 b a hab.symm 1).2.2
      rw [zpow_one] at h; convert h using 1; simp [inv_div]; ring
  rw [phiChain_def]
  have hrew : ∀ b ∈ S,
      masterPhi q μ κ p b (shiftSet (S.filter (fun j ↦ j < b)) p t) z =
        κ * (∏ i : Fin n, (1 - μ i * (t b / z i)) / (μ i - p * (t b / z i))) *
          ((∏ j ∈ Finset.univ.filter (fun j ↦ j ∉ S), F (t b / t j)) *
            ((∏ j ∈ S.filter (fun j ↦ j < b), F (t b / (p * t j))) *
              (∏ j ∈ S.filter (fun j ↦ b < j), F (t b / t j)))) := fun b hb ↦ by
    rw [masterPhi_def]
    have hself : shiftSet (S.filter (fun j ↦ j < b)) p t b = t b := by simp
    simp only [hself]
    congr 1
    have hunion : Finset.univ.erase b =
        Finset.univ.filter (fun j ↦ j ∉ S) ∪
          (S.filter (fun j ↦ j < b) ∪ S.filter (fun j ↦ b < j)) := by
      ext j; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
        Finset.mem_filter, true_and]
      by_cases hjS : j ∈ S
      · simp only [hjS, not_true_eq_false, false_or, true_and]
        exact ne_iff_lt_or_gt
      · simp only [hjS, not_false_eq_true, true_or, iff_true]
        exact fun hjb ↦ hjS (hjb ▸ hb)
    have hd1 : Disjoint (Finset.univ.filter (fun j ↦ j ∉ S))
        (S.filter (fun j ↦ j < b) ∪ S.filter (fun j ↦ b < j)) :=
      Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1
        rcases Finset.mem_union.mp hj2 with h | h <;> exact hj1 (Finset.mem_filter.mp h).1
    have hd2 : Disjoint (S.filter (fun j ↦ j < b)) (S.filter (fun j ↦ b < j)) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2
    rw [hunion, Finset.prod_union hd1, Finset.prod_union hd2]
    refine congrArg₂ (· * ·)
      (Finset.prod_congr rfl fun j hj ↦ by
        have hnot : j ∉ S.filter (fun j ↦ j < b) := fun h ↦
          (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp h).1
        simp [F, hnot])
      (congrArg₂ (· * ·)
        (Finset.prod_congr rfl fun j hj ↦ by simp [F, hj])
        (Finset.prod_congr rfl fun j hj ↦ by
          have hnot : j ∉ S.filter (fun j ↦ j < b) := fun h ↦
            lt_asymm (Finset.mem_filter.mp h).2 (Finset.mem_filter.mp hj).2
          simp [F, hnot]))
  rw [Finset.prod_congr rfl hrew, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const]
  have hintra :
      (∏ b ∈ S, ∏ j ∈ S.filter (fun j ↦ j < b), F (t b / (p * t j))) *
        (∏ b ∈ S, ∏ j ∈ S.filter (fun j ↦ b < j), F (t b / t j)) = 1 := by
    have hL : (∏ b ∈ S, ∏ j ∈ S.filter (fun j ↦ j < b), F (t b / (p * t j))) =
        ∏ x ∈ (S ×ˢ S).filter (fun x ↦ x.1 < x.2), F (t x.2 / (p * t x.1)) := by
      have h1 : (∏ b ∈ S, ∏ j ∈ S.filter (fun j ↦ j < b), F (t b / (p * t j))) =
          ∏ x ∈ (S ×ˢ S).filter (fun x ↦ x.2 < x.1), F (t x.1 / (p * t x.2)) := by
        rw [Finset.prod_filter, Finset.prod_product]
        exact Finset.prod_congr rfl fun b _ ↦ by rw [Finset.prod_filter]
      rw [h1]
      exact Finset.prod_bij (fun x _ ↦ (x.2, x.1))
        (fun x hx ↦ by
          simp only [Finset.mem_filter, Finset.mem_product] at hx ⊢
          exact ⟨⟨hx.1.2, hx.1.1⟩, hx.2⟩)
        (fun _ _ _ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
        (fun y hy ↦ ⟨(y.2, y.1), by
          simp only [Finset.mem_filter, Finset.mem_product] at hy ⊢
          exact ⟨⟨hy.1.2, hy.1.1⟩, hy.2⟩, rfl⟩)
        (fun _ _ ↦ rfl)
    have hR : (∏ b ∈ S, ∏ j ∈ S.filter (fun j ↦ b < j), F (t b / t j)) =
        ∏ x ∈ (S ×ˢ S).filter (fun x ↦ x.1 < x.2), F (t x.1 / t x.2) := by
      rw [Finset.prod_filter, Finset.prod_product]
      exact Finset.prod_congr rfl fun b _ ↦ by rw [Finset.prod_filter]
    rw [hL, hR, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun x hx ↦ hF1 x.2 x.1 (ne_of_gt (Finset.mem_filter.mp hx).2)
  rw [hintra, mul_one]

end PhiChainAndTelescope

section OneSiteCoboundary

/-- Single-assignment contribution `B_f(t; z)` to the `idx`-coordinate of
`\Psi_{n-1}(t; z) \tau W(t; z')` at the last site `n - 1`. -/
noncomputable def oneSiteB {n r : ℕ} (hn : 0 < n) (q : ℂ) (μ : Fin n → ℂ) (p : ℂ)
    (idx : WeightIdx n r) (f : WeightAssign idx) (t : Fin r → ℂ) (z : Fin n → ℂ) : ℂ :=
  let τ := cycleLastToZero hn
  let last := lastSite hn
  let z' := mulShift (z ∘ τ) ⟨0, hn⟩ p
  (∏ i : Fin n, q ^ (idx.1 i * (idx.1 i - 1))) *
    masterPsi μ p last t z *
    (∏ j : Fin r, weightSiteFactor (μ ∘ τ) (τ.symm (f.1 j)) (t j) z') *
    (∏ a : Fin r, ∏ b ∈ Finset.univ.filter (fun b ↦ τ.symm (f.1 a) < τ.symm (f.1 b)),
      (1 - q ^ 2 * (t a / t b)) / (1 - t a / t b))

theorem oneSiteB_def {n r : ℕ} (hn : 0 < n) (q : ℂ) (μ : Fin n → ℂ) (p : ℂ)
    (idx : WeightIdx n r) (f : WeightAssign idx) (t : Fin r → ℂ) (z : Fin n → ℂ) :
    oneSiteB hn q μ p idx f t z =
      (∏ i : Fin n, q ^ (idx.1 i * (idx.1 i - 1))) *
        masterPsi μ p (lastSite hn) t z *
        (∏ j : Fin r, weightSiteFactor (μ ∘ cycleLastToZero hn)
          ((cycleLastToZero hn).symm (f.1 j)) (t j)
          (mulShift (z ∘ cycleLastToZero hn) ⟨0, hn⟩ p)) *
        (∏ a : Fin r,
          ∏ b ∈ Finset.univ.filter (fun b ↦
            (cycleLastToZero hn).symm (f.1 a) < (cycleLastToZero hn).symm (f.1 b)),
          (1 - q ^ 2 * (t a / t b)) / (1 - t a / t b)) := by rfl

/-- Single-assignment contribution `A_f(t; z)` to the `idx`-coordinate of
`\kappa^{r_{n-1}} W(t; z)`. -/
noncomputable def oneSiteA {n r : ℕ} (hn : 0 < n) (q : ℂ) (μ : Fin n → ℂ) (κ : ℂ)
    (idx : WeightIdx n r) (f : WeightAssign idx) (t : Fin r → ℂ) (z : Fin n → ℂ) : ℂ :=
  (∏ i : Fin n, q ^ (idx.1 i * (idx.1 i - 1))) *
    κ ^ (idx.1 (lastSite hn)) *
    (∏ j : Fin r, weightSiteFactor μ (f.1 j) (t j) z) *
    (∏ a : Fin r, ∏ b ∈ Finset.univ.filter (fun b ↦ f.1 a < f.1 b),
      (1 - q ^ 2 * (t a / t b)) / (1 - t a / t b))

private lemma oneSite_siteFactor_mem {n : ℕ} (hn : 0 < n) (μ : Fin n → ℂ) {p : ℂ} (hp : p ≠ 0)
    {u : ℂ} {z : Fin n → ℂ} (hz : ∀ i, z i ≠ 0)
    (h1 : 1 - μ (lastSite hn) * (u / z (lastSite hn)) ≠ 0)
    (h2 : ∀ i : Fin n, μ i - p * (u / z i) ≠ 0) :
    let τ := cycleLastToZero hn
    let last := lastSite hn
    let z' := mulShift (z ∘ τ) ⟨0, hn⟩ p
    (∏ i : Fin n, (1 - μ i * (u / z i)) / (μ i - p * (u / z i))) *
      ((μ last - p * u / z last) / (1 - μ last * (p * u) / (p * z last))) *
      weightSiteFactor (μ ∘ τ) (τ.symm last) (p * u) z' =
    weightSiteFactor μ last u z := by
  intro τ last z'
  rw [cycleLastToZero_symm_lastSite hn, weightSiteFactor_def, weightSiteFactor_def]
  have hlt0 : Finset.univ.filter (fun i' : Fin n ↦ i' < ⟨0, hn⟩) = ∅ := by
    ext i; simp [Fin.lt_def]
  have hgt_last : Finset.univ.filter (fun i'' : Fin n ↦ last < i'') = ∅ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
      iff_false, not_lt]
    exact Fin.le_def.mpr (by rw [lastSite_val]; omega)
  have hgt0 : (∏ i'' ∈ Finset.univ.filter (fun i'' : Fin n ↦ (⟨0, hn⟩ : Fin n) < i''),
        ((μ ∘ τ) i'' - (p * u) / z' i'')) =
      ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i < last), (μ i - p * (u / z i)) := by
    refine (Finset.prod_bij (fun i _ ↦ τ.symm i) ?_ (fun _ _ _ _ h ↦ τ.symm.injective h) ?_ ?_).symm
    · intro i hi
      have hne : i ≠ last := ne_of_lt (Finset.mem_filter.mp hi).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, zero_lt_cycleLastToZero_symm_of_ne hn hne⟩
    · intro i'' hi''
      have hne0 : i'' ≠ ⟨0, hn⟩ := ne_of_gt (Finset.mem_filter.mp hi'').2
      have hne_last : τ i'' ≠ last := fun h ↦ hne0 (by
        have h1 := congrArg τ.symm h
        simpa [τ, last, cycleLastToZero_symm_lastSite] using h1)
      exact ⟨τ i'', Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_lastSite_of_ne hn hne_last⟩,
        by simp⟩
    · intro i hi
      have hne : i ≠ last := ne_of_lt (Finset.mem_filter.mp hi).2
      have hne0 : τ.symm i ≠ ⟨0, hn⟩ := ne_of_gt (zero_lt_cycleLastToZero_symm_of_ne hn hne)
      simp [z', Function.comp_apply, hne0, mul_div_assoc]
  rw [hlt0, hgt_last, Finset.prod_empty, Finset.prod_empty, mul_one, mul_one, hgt0]
  have hleading : p * u / z' ⟨0, hn⟩ = u / z last := by
    have h0 : z' ⟨0, hn⟩ = p * z last := by
      simp [z', τ, last, cycleLastToZero_zero]
    rw [h0]
    have hzl : z last ≠ 0 := hz last
    field_simp [hp, hzl]
  rw [hleading]
  have hpsi_simp : (μ last - p * u / z last) / (1 - μ last * (p * u) / (p * z last)) =
      (μ last - p * (u / z last)) / (1 - μ last * (u / z last)) := by
    have hzl : z last ≠ 0 := hz last
    rw [mul_div_assoc p u (z last),
      show μ last * (p * u) / (p * z last) = μ last * (u / z last) by field_simp [hp, hzl]]
  rw [hpsi_simp, ← Finset.mul_prod_erase Finset.univ
    (fun i ↦ (1 - μ i * (u / z i)) / (μ i - p * (u / z i))) (Finset.mem_univ last)]
  have herase : Finset.univ.erase last = Finset.univ.filter (fun i : Fin n ↦ i < last) := by
    ext i; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter, true_and]
    exact ⟨fun hne ↦ lt_lastSite_of_ne hn hne, ne_of_lt⟩
  rw [herase]
  have hcancel_last : ((1 - μ last * (u / z last)) / (μ last - p * (u / z last))) *
      ((μ last - p * (u / z last)) / (1 - μ last * (u / z last))) = 1 := by
    rw [div_mul_div_cancel₀ (h2 last), div_self h1]
  have hcancel_lt : (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i < last),
        (1 - μ i * (u / z i)) / (μ i - p * (u / z i))) *
      (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i < last), (μ i - p * (u / z i))) =
      ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i < last), (1 - μ i * (u / z i)) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ div_mul_cancel₀ _ (h2 i)
  calc ((1 - μ last * (u / z last)) / (μ last - p * (u / z last)) *
          ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i < last),
            (1 - μ i * (u / z i)) / (μ i - p * (u / z i))) *
        ((μ last - p * (u / z last)) / (1 - μ last * (u / z last))) *
        (u / z last * ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i < last), (μ i - p * (u / z i)))
      = (((1 - μ last * (u / z last)) / (μ last - p * (u / z last))) *
          ((μ last - p * (u / z last)) / (1 - μ last * (u / z last)))) *
        (u / z last) *
        ((∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i < last),
            (1 - μ i * (u / z i)) / (μ i - p * (u / z i))) *
          (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i < last), (μ i - p * (u / z i)))) := by
        ring
    _ = u / z last *
          ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i < last), (1 - μ i * (u / z i)) := by
        rw [hcancel_last, one_mul, hcancel_lt]

private lemma oneSite_siteFactor_notMem {n : ℕ} (hn : 0 < n) (μ : Fin n → ℂ) (p : ℂ)
    {i : Fin n} (hi : i ≠ lastSite hn) (u : ℂ) (z : Fin n → ℂ)
    (hden : 1 - μ (lastSite hn) * u / (p * z (lastSite hn)) ≠ 0) :
    let τ := cycleLastToZero hn
    let last := lastSite hn
    let z' := mulShift (z ∘ τ) ⟨0, hn⟩ p
    ((μ last - u / z last) / (1 - μ last * u / (p * z last))) *
      weightSiteFactor (μ ∘ τ) (τ.symm i) u z' =
    weightSiteFactor μ i u z := by
  intro τ last z'
  have hne0 : τ.symm i ≠ ⟨0, hn⟩ := ne_of_gt (zero_lt_cycleLastToZero_symm_of_ne hn hi)
  have h0lt : (⟨0, hn⟩ : Fin n) < τ.symm i := zero_lt_cycleLastToZero_symm_of_ne hn hi
  have hilt : i < last := lt_lastSite_of_ne hn hi
  rw [weightSiteFactor_def, weightSiteFactor_def]
  have hlead : u / z' (τ.symm i) = u / z i := by simp [z', hne0]
  have hlt_prod : (∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ k < τ.symm i),
        (1 - (μ ∘ τ) k * (u / z' k))) =
      (1 - μ last * u / (p * z last)) *
        ∏ i' ∈ Finset.univ.filter (fun i' : Fin n ↦ i' < i), (1 - μ i' * (u / z i')) := by
    have hmem0 : (⟨0, hn⟩ : Fin n) ∈ Finset.univ.filter (fun k : Fin n ↦ k < τ.symm i) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0lt⟩
    rw [← Finset.mul_prod_erase (Finset.univ.filter (fun k : Fin n ↦ k < τ.symm i))
      (fun k ↦ 1 - (μ ∘ τ) k * (u / z' k)) hmem0]
    congr 1
    · simp only [z', τ, last, mulShift_same, Function.comp_apply, cycleLastToZero_zero,
        mul_div_assoc]
    · refine (Finset.prod_bij (fun i' _ ↦ τ.symm i') ?_ (fun _ _ _ _ h ↦ τ.symm.injective h)
        ?_ ?_).symm
      · intro i' hi'
        have hi'lt : i' < i := (Finset.mem_filter.mp hi').2
        have hi'ne : i' ≠ last := ne_of_lt (lt_trans hi'lt hilt)
        exact Finset.mem_erase.mpr ⟨ne_of_gt (zero_lt_cycleLastToZero_symm_of_ne hn hi'ne),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (cycleLastToZero_symm_lt_iff hn hi'ne hi).mpr hi'lt⟩⟩
      · intro k hk
        have hk0 : k ≠ ⟨0, hn⟩ := (Finset.mem_erase.mp hk).1
        have hklt : k < τ.symm i := (Finset.mem_filter.mp (Finset.mem_erase.mp hk).2).2
        have hkne : τ k ≠ last := fun h ↦ hk0 (by
          have h1 := congrArg τ.symm h
          simpa [τ, last, cycleLastToZero_symm_lastSite] using h1)
        refine ⟨τ k, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (cycleLastToZero_symm_lt_iff hn hkne hi).mp (by simpa [τ] using hklt)⟩, by simp⟩
      · intro i' hi'
        have hi'ne : i' ≠ last := ne_of_lt (lt_trans (Finset.mem_filter.mp hi').2 hilt)
        have hne0' : τ.symm i' ≠ ⟨0, hn⟩ := ne_of_gt (zero_lt_cycleLastToZero_symm_of_ne hn hi'ne)
        simp [z', hne0']
  have hgt_prod : (∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ τ.symm i < k),
        ((μ ∘ τ) k - u / z' k)) =
      ∏ i'' ∈ (Finset.univ.filter (fun i'' : Fin n ↦ i < i'')).erase last,
        (μ i'' - u / z i'') := by
    refine (Finset.prod_bij (fun i'' _ ↦ τ.symm i'') ?_ (fun _ _ _ _ h ↦ τ.symm.injective h)
      ?_ ?_).symm
    · intro i'' hi''
      have hi''ne : i'' ≠ last := (Finset.mem_erase.mp hi'').1
      have hi''gt : i < i'' := (Finset.mem_filter.mp (Finset.mem_erase.mp hi'').2).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (cycleLastToZero_symm_lt_iff hn hi hi''ne).mpr hi''gt⟩
    · intro k hk
      have hkgt : τ.symm i < k := (Finset.mem_filter.mp hk).2
      have hk0 : k ≠ ⟨0, hn⟩ := ne_of_gt (lt_trans h0lt hkgt)
      have hkne : τ k ≠ last := fun h ↦ hk0 (by
        have h1 := congrArg τ.symm h
        simpa [τ, last, cycleLastToZero_symm_lastSite] using h1)
      refine ⟨τ k, Finset.mem_erase.mpr ⟨hkne, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (cycleLastToZero_symm_lt_iff hn hi hkne).mp (by simpa [τ] using hkgt)⟩⟩, by simp⟩
    · intro i'' hi''
      have hi''ne : i'' ≠ last := (Finset.mem_erase.mp hi'').1
      have hne0'' : τ.symm i'' ≠ ⟨0, hn⟩ := ne_of_gt (zero_lt_cycleLastToZero_symm_of_ne hn hi''ne)
      simp [z', hne0'']
  rw [hlead, hlt_prod, hgt_prod,
    ← Finset.mul_prod_erase (Finset.univ.filter (fun i'' : Fin n ↦ i < i''))
      (fun i'' ↦ μ i'' - u / z i'') (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hilt⟩)]
  have hc : ((μ last - u / z last) / (1 - μ last * u / (p * z last))) *
      (1 - μ last * u / (p * z last)) = μ last - u / z last := div_mul_cancel₀ _ hden
  calc ((μ last - u / z last) / (1 - μ last * u / (p * z last))) *
        (u / z i * ((1 - μ last * u / (p * z last)) *
          ∏ i' ∈ Finset.univ.filter (fun i' : Fin n ↦ i' < i), (1 - μ i' * (u / z i'))) *
          ∏ i'' ∈ (Finset.univ.filter (fun i'' : Fin n ↦ i < i'')).erase last,
            (μ i'' - u / z i''))
      = (((μ last - u / z last) / (1 - μ last * u / (p * z last))) *
          (1 - μ last * u / (p * z last))) *
        (u / z i * (∏ i' ∈ Finset.univ.filter (fun i' : Fin n ↦ i' < i), (1 - μ i' * (u / z i'))) *
          ∏ i'' ∈ (Finset.univ.filter (fun i'' : Fin n ↦ i < i'')).erase last,
            (μ i'' - u / z i'')) := by ring
    _ = u / z i * (∏ i' ∈ Finset.univ.filter (fun i' : Fin n ↦ i' < i), (1 - μ i' * (u / z i'))) *
        ((μ last - u / z last) *
          ∏ i'' ∈ (Finset.univ.filter (fun i'' : Fin n ↦ i < i'')).erase last,
            (μ i'' - u / z i'')) := by rw [hc]; ring

private lemma oneSite_cross_cancel {q p x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0)
    (h3 : 1 - p * (x / y) ≠ 0) (h4 : 1 - p * q ^ 2 * (x / y) ≠ 0) :
    (((1 - p * (x / y)) * (q ^ 2 - x / y)) / ((1 - x / y) * (1 - p * q ^ 2 * (x / y)))) *
      ((1 - q ^ 2 * (p * x / y)) / (1 - p * x / y)) =
    (1 - q ^ 2 * (y / x)) / (1 - y / x) := by
  have hq : (q ^ 2 - x / y) / (1 - x / y) = (1 - q ^ 2 * (y / x)) / (1 - y / x) := by
    have ha : 1 - q ^ 2 * (y / x) = -(y / x) * (q ^ 2 - x / y) := by field_simp [hx, hy]; ring
    have hb : 1 - y / x = -(y / x) * (1 - x / y) := by field_simp [hx, hy]; ring
    rw [ha, hb, mul_div_mul_left _ _ (neg_ne_zero.mpr (div_ne_zero hy hx))]
  have h5 : 1 - q ^ 2 * (p * x / y) = 1 - p * q ^ 2 * (x / y) := by ring
  have h6 : 1 - p * x / y = 1 - p * (x / y) := by ring
  rw [← hq, h5, h6, div_mul_div_comm]
  rw [show (1 - p * (x / y)) * (q ^ 2 - x / y) * (1 - p * q ^ 2 * (x / y)) =
      ((1 - p * (x / y)) * (1 - p * q ^ 2 * (x / y))) * (q ^ 2 - x / y) by ring,
    show (1 - x / y) * (1 - p * q ^ 2 * (x / y)) * (1 - p * (x / y)) =
      ((1 - p * (x / y)) * (1 - p * q ^ 2 * (x / y))) * (1 - x / y) by ring,
    mul_div_mul_left _ _ (mul_ne_zero h3 h4)]

/-- Key algebraic miracle at the last site: shifting all `t_j` assigned to `lastSite` by `p`
and multiplying by `phiChain` turns `oneSiteB` into `oneSiteA`. -/
theorem oneSiteA_eq_phiChain_mul_oneSiteB {n r : ℕ} (hn : 0 < n) (q : ℂ) (μ : Fin n → ℂ)
    (κ : ℂ) {p : ℂ} (hp : p ≠ 0) (idx : WeightIdx n r) (f : WeightAssign idx)
    {t : Fin r → ℂ} {z : Fin n → ℂ} (hmem : (t, z) ∈ masterDomain q μ p) :
    let S := Finset.univ.filter (fun j : Fin r ↦ f.1 j = lastSite hn)
    phiChain q μ κ p S t z * oneSiteB hn q μ p idx f (shiftSet S p t) z =
      oneSiteA hn q μ κ idx f t z := by
  intro S
  set τ := cycleLastToZero hn
  set last := lastSite hn
  set z' := mulShift (z ∘ τ) ⟨0, hn⟩ p
  set tS := shiftSet S p t
  have hScard : S.card = idx.1 last := f.2 last
  rw [phiChain_eq q μ κ hp S hmem, hScard, oneSiteB_def, oneSiteA]
  have hpsi_split : masterPsi μ p last tS z =
      (∏ j ∈ S, (μ last - p * t j / z last) / (1 - μ last * (p * t j) / (p * z last))) *
        (∏ j ∈ Finset.univ.filter (fun j ↦ j ∉ S),
          (μ last - t j / z last) / (1 - μ last * t j / (p * z last))) := by
    rw [masterPsi_def, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin r ↦ j ∈ S)]
    have hfs : Finset.univ.filter (fun j : Fin r ↦ j ∈ S) = S := by ext j; simp
    rw [hfs]
    exact congrArg₂ (· * ·)
      (Finset.prod_congr rfl fun j hj ↦ by simp [tS, hj])
      (Finset.prod_congr rfl fun j hj ↦ by simp [tS, (Finset.mem_filter.mp hj).2])
  have hwsf_split : (∏ j : Fin r, weightSiteFactor (μ ∘ τ) (τ.symm (f.1 j)) (tS j) z') =
      (∏ j ∈ S, weightSiteFactor (μ ∘ τ) (τ.symm last) (p * t j) z') *
        (∏ j ∈ Finset.univ.filter (fun j ↦ j ∉ S),
          weightSiteFactor (μ ∘ τ) (τ.symm (f.1 j)) (t j) z') := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin r ↦ j ∈ S)]
    have hfs : Finset.univ.filter (fun j : Fin r ↦ j ∈ S) = S := by ext j; simp
    rw [hfs]
    exact congrArg₂ (· * ·)
      (Finset.prod_congr rfl fun j hj ↦ by
        have hfj : f.1 j = last := (Finset.mem_filter.mp hj).2
        simp [tS, hj, hfj])
      (Finset.prod_congr rfl fun j hj ↦ by simp [tS, (Finset.mem_filter.mp hj).2])
  have hsite_comb :
      (∏ b ∈ S, ∏ i : Fin n, (1 - μ i * (t b / z i)) / (μ i - p * (t b / z i))) *
        masterPsi μ p last tS z *
        (∏ j : Fin r, weightSiteFactor (μ ∘ τ) (τ.symm (f.1 j)) (tS j) z') =
      ∏ j : Fin r, weightSiteFactor μ (f.1 j) (t j) z := by
    rw [hpsi_split, hwsf_split,
      ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin r ↦ j ∈ S)]
    have hfs : Finset.univ.filter (fun j : Fin r ↦ j ∈ S) = S := by ext j; simp
    rw [hfs]
    have hS_part : (∏ b ∈ S, ∏ i : Fin n, (1 - μ i * (t b / z i)) / (μ i - p * (t b / z i))) *
          (∏ j ∈ S, (μ last - p * t j / z last) / (1 - μ last * (p * t j) / (p * z last))) *
          (∏ j ∈ S, weightSiteFactor (μ ∘ τ) (τ.symm last) (p * t j) z') =
        ∏ j ∈ S, weightSiteFactor μ (f.1 j) (t j) z := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hfj : f.1 j = last := (Finset.mem_filter.mp hj).2
      rw [hfj]
      exact oneSite_siteFactor_mem hn μ hp hmem.2.1 (by simpa using (hmem.2.2.1 j last 0).1)
        (fun i ↦ by simpa using (hmem.2.2.1 j i 1).2)
    have hSc_part : (∏ j ∈ Finset.univ.filter (fun j ↦ j ∉ S),
          (μ last - t j / z last) / (1 - μ last * t j / (p * z last))) *
          (∏ j ∈ Finset.univ.filter (fun j ↦ j ∉ S),
            weightSiteFactor (μ ∘ τ) (τ.symm (f.1 j)) (t j) z') =
        ∏ j ∈ Finset.univ.filter (fun j ↦ j ∉ S), weightSiteFactor μ (f.1 j) (t j) z := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hfj : f.1 j ≠ last := by simpa [S, last] using (Finset.mem_filter.mp hj).2
      have hden : 1 - μ last * t j / (p * z last) ≠ 0 := by
        have h := (hmem.2.2.1 j last (-1)).1; rw [zpow_neg_one] at h
        convert h using 1; field_simp [hp, hmem.2.1 last]
      exact oneSite_siteFactor_notMem hn μ p hfj (t j) z hden
    calc (∏ b ∈ S, ∏ i : Fin n, (1 - μ i * (t b / z i)) / (μ i - p * (t b / z i))) *
          ((∏ j ∈ S, (μ last - p * t j / z last) / (1 - μ last * (p * t j) / (p * z last))) *
            ∏ j ∈ Finset.univ.filter (fun j ↦ j ∉ S),
              (μ last - t j / z last) / (1 - μ last * t j / (p * z last))) *
          ((∏ j ∈ S, weightSiteFactor (μ ∘ τ) (τ.symm last) (p * t j) z') *
            ∏ j ∈ Finset.univ.filter (fun j ↦ j ∉ S),
              weightSiteFactor (μ ∘ τ) (τ.symm (f.1 j)) (t j) z')
        = ((∏ b ∈ S, ∏ i : Fin n, (1 - μ i * (t b / z i)) / (μ i - p * (t b / z i))) *
            (∏ j ∈ S, (μ last - p * t j / z last) / (1 - μ last * (p * t j) / (p * z last))) *
            (∏ j ∈ S, weightSiteFactor (μ ∘ τ) (τ.symm last) (p * t j) z')) *
          ((∏ j ∈ Finset.univ.filter (fun j ↦ j ∉ S),
              (μ last - t j / z last) / (1 - μ last * t j / (p * z last))) *
            (∏ j ∈ Finset.univ.filter (fun j ↦ j ∉ S),
              weightSiteFactor (μ ∘ τ) (τ.symm (f.1 j)) (t j) z')) := by ring
      _ = (∏ j ∈ S, weightSiteFactor μ (f.1 j) (t j) z) *
          (∏ j ∈ Finset.univ.filter (fun j ↦ j ∉ S), weightSiteFactor μ (f.1 j) (t j) z) := by
          rw [hS_part, hSc_part]
  have hpair_comb :
      (∏ b ∈ S, ∏ j ∈ Finset.univ.filter (fun j ↦ j ∉ S),
        ((1 - p * (t b / t j)) * (q ^ 2 - t b / t j)) /
          ((1 - t b / t j) * (1 - p * q ^ 2 * (t b / t j)))) *
        (∏ a : Fin r, ∏ b ∈ Finset.univ.filter (fun b ↦ τ.symm (f.1 a) < τ.symm (f.1 b)),
          (1 - q ^ 2 * (tS a / tS b)) / (1 - tS a / tS b)) =
      ∏ a : Fin r, ∏ b ∈ Finset.univ.filter (fun b ↦ f.1 a < f.1 b),
        (1 - q ^ 2 * (t a / t b)) / (1 - t a / t b) := by
    have hB_split : (∏ a : Fin r,
          ∏ b ∈ Finset.univ.filter (fun b ↦ τ.symm (f.1 a) < τ.symm (f.1 b)),
            (1 - q ^ 2 * (tS a / tS b)) / (1 - tS a / tS b)) =
        (∏ a ∈ S, ∏ b ∈ Finset.univ.filter (fun b ↦ b ∉ S),
          (1 - q ^ 2 * (p * t a / t b)) / (1 - p * t a / t b)) *
        (∏ a ∈ Finset.univ.filter (fun a ↦ a ∉ S),
          ∏ b ∈ Finset.univ.filter (fun b ↦ b ∉ S ∧ f.1 a < f.1 b),
            (1 - q ^ 2 * (t a / t b)) / (1 - t a / t b)) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun a : Fin r ↦ a ∈ S)]
      have hfs : Finset.univ.filter (fun a : Fin r ↦ a ∈ S) = S := by ext a; simp
      rw [hfs]
      refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun a ha ↦ ?_)
        (Finset.prod_congr rfl fun a ha ↦ ?_)
      · have hfa : f.1 a = last := (Finset.mem_filter.mp ha).2
        have hflt : Finset.univ.filter (fun b : Fin r ↦ τ.symm (f.1 a) < τ.symm (f.1 b)) =
            Finset.univ.filter (fun b : Fin r ↦ b ∉ S) := by
          ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hfa, S]
          by_cases hfb : f.1 b = last
          · simp [hfb, last]
          · simp [hfb, τ, last, cycleLastToZero_symm_lastSite,
              zero_lt_cycleLastToZero_symm_of_ne hn hfb]
        rw [hflt]
        exact Finset.prod_congr rfl fun b hb ↦ by simp [tS, ha, (Finset.mem_filter.mp hb).2]
      · have hfa : f.1 a ≠ last := by simpa [S, last] using (Finset.mem_filter.mp ha).2
        have hflt : Finset.univ.filter (fun b : Fin r ↦ τ.symm (f.1 a) < τ.symm (f.1 b)) =
            Finset.univ.filter (fun b : Fin r ↦ b ∉ S ∧ f.1 a < f.1 b) := by
          ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, S]
          by_cases hfb : f.1 b = last
          · rw [hfb]; simp only [τ, last, cycleLastToZero_symm_lastSite, not_true_eq_false,
              false_and, iff_false]
            exact not_lt_of_ge (Fin.le_def.mpr (Nat.zero_le _))
          · simp [hfb, τ, last, cycleLastToZero_symm_lt_iff hn hfa hfb]
        rw [hflt]
        exact Finset.prod_congr rfl fun b hb ↦ by
          simp [tS, (Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2.1]
    have hA_split : (∏ a : Fin r, ∏ b ∈ Finset.univ.filter (fun b ↦ f.1 a < f.1 b),
          (1 - q ^ 2 * (t a / t b)) / (1 - t a / t b)) =
        (∏ a ∈ Finset.univ.filter (fun a ↦ a ∉ S), ∏ b ∈ S,
          (1 - q ^ 2 * (t a / t b)) / (1 - t a / t b)) *
        (∏ a ∈ Finset.univ.filter (fun a ↦ a ∉ S),
          ∏ b ∈ Finset.univ.filter (fun b ↦ b ∉ S ∧ f.1 a < f.1 b),
            (1 - q ^ 2 * (t a / t b)) / (1 - t a / t b)) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun a : Fin r ↦ a ∈ S)]
      have hS1 : (∏ a ∈ Finset.univ.filter (fun a : Fin r ↦ a ∈ S),
          ∏ b ∈ Finset.univ.filter (fun b ↦ f.1 a < f.1 b),
            (1 - q ^ 2 * (t a / t b)) / (1 - t a / t b)) = 1 :=
        Finset.prod_eq_one fun a ha ↦ by
          have hfa : f.1 a = last := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).2).2
          have hemp : Finset.univ.filter (fun b : Fin r ↦ f.1 a < f.1 b) = ∅ := by
            ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false, not_lt, hfa]
            exact Fin.le_def.mpr (by rw [lastSite_val]; omega)
          rw [hemp, Finset.prod_empty]
      rw [hS1, one_mul, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun a ha ↦ ?_
      have hfa : f.1 a ≠ last := by simpa [S, last] using (Finset.mem_filter.mp ha).2
      have hu : Finset.univ.filter (fun b : Fin r ↦ f.1 a < f.1 b) =
          S ∪ Finset.univ.filter (fun b : Fin r ↦ b ∉ S ∧ f.1 a < f.1 b) := by
        ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, S]
        by_cases hfb : f.1 b = last
        · rw [hfb]; simp [last, lt_lastSite_of_ne hn hfa]
        · simp [hfb, last]
      have hdisj : Disjoint S (Finset.univ.filter (fun b : Fin r ↦ b ∉ S ∧ f.1 a < f.1 b)) :=
        Finset.disjoint_left.mpr fun b hb1 hb2 ↦ (Finset.mem_filter.mp hb2).2.1 hb1
      rw [hu, Finset.prod_union hdisj]
    rw [hB_split, hA_split, ← mul_assoc]
    congr 1
    rw [← Finset.prod_mul_distrib]
    have hmerge : (∏ b ∈ S,
          (∏ j ∈ Finset.univ.filter (fun j ↦ j ∉ S),
            ((1 - p * (t b / t j)) * (q ^ 2 - t b / t j)) /
              ((1 - t b / t j) * (1 - p * q ^ 2 * (t b / t j)))) *
          (∏ j ∈ Finset.univ.filter (fun j ↦ j ∉ S),
            (1 - q ^ 2 * (p * t b / t j)) / (1 - p * t b / t j))) =
        ∏ b ∈ S, ∏ j ∈ Finset.univ.filter (fun j ↦ j ∉ S),
          (1 - q ^ 2 * (t j / t b)) / (1 - t j / t b) := by
      refine Finset.prod_congr rfl fun b hb ↦ ?_
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hbj : b ≠ j := fun h ↦ (Finset.mem_filter.mp hj).2 (h ▸ hb)
      exact oneSite_cross_cancel (hmem.1 b) (hmem.1 j)
        (by simpa using (hmem.2.2.2 b j hbj 1).1)
        (by have h := (hmem.2.2.2 b j hbj 1).2.2; rw [zpow_one] at h; convert h using 1; ring)
    rw [hmerge, Finset.prod_comm]
  calc κ ^ idx.1 last *
        (∏ b ∈ S, ∏ i : Fin n, (1 - μ i * (t b / z i)) / (μ i - p * (t b / z i))) *
        (∏ b ∈ S, ∏ j ∈ Finset.univ.filter (fun j ↦ j ∉ S),
          ((1 - p * (t b / t j)) * (q ^ 2 - t b / t j)) /
            ((1 - t b / t j) * (1 - p * q ^ 2 * (t b / t j)))) *
        ((∏ i : Fin n, q ^ (idx.1 i * (idx.1 i - 1))) * masterPsi μ p last tS z *
          (∏ j : Fin r, weightSiteFactor (μ ∘ τ) (τ.symm (f.1 j)) (tS j) z') *
          (∏ a : Fin r, ∏ b ∈ Finset.univ.filter (fun b ↦ τ.symm (f.1 a) < τ.symm (f.1 b)),
            (1 - q ^ 2 * (tS a / tS b)) / (1 - tS a / tS b)))
      = (∏ i : Fin n, q ^ (idx.1 i * (idx.1 i - 1))) * κ ^ idx.1 last *
        ((∏ b ∈ S, ∏ i : Fin n, (1 - μ i * (t b / z i)) / (μ i - p * (t b / z i))) *
          masterPsi μ p last tS z *
          (∏ j : Fin r, weightSiteFactor (μ ∘ τ) (τ.symm (f.1 j)) (tS j) z')) *
        ((∏ b ∈ S, ∏ j ∈ Finset.univ.filter (fun j ↦ j ∉ S),
            ((1 - p * (t b / t j)) * (q ^ 2 - t b / t j)) /
              ((1 - t b / t j) * (1 - p * q ^ 2 * (t b / t j)))) *
          (∏ a : Fin r, ∏ b ∈ Finset.univ.filter (fun b ↦ τ.symm (f.1 a) < τ.symm (f.1 b)),
            (1 - q ^ 2 * (tS a / tS b)) / (1 - tS a / tS b))) := by ring
    _ = _ := by rw [hsite_comb, hpair_comb]

/-- Explicit `idx`-coordinate of the one-site coboundary vector `\tilde G_l(t; z)` at `n - 1`. -/
noncomputable def oneSiteCoboundaryCoord {n r : ℕ} (hn : 0 < n) (q : ℂ) (μ : Fin n → ℂ)
    (κ p : ℂ) (l : Fin r) (t : Fin r → ℂ) (z : Fin n → ℂ) (idx : WeightIdx n r) : ℂ :=
  ∑ f ∈ Finset.univ.filter (fun f : WeightAssign idx ↦ f.1 l = lastSite hn),
    -(phiChain q μ κ p (Finset.univ.filter (fun j : Fin r ↦ f.1 j = lastSite hn ∧ l < j)) t z *
      oneSiteB hn q μ p idx f
        (shiftSet (Finset.univ.filter (fun j : Fin r ↦ f.1 j = lastSite hn ∧ l < j)) p t) z)

theorem oneSiteCoboundaryCoord_def {n r : ℕ} (hn : 0 < n) (q : ℂ) (μ : Fin n → ℂ)
    (κ p : ℂ) (l : Fin r) (t : Fin r → ℂ) (z : Fin n → ℂ) (idx : WeightIdx n r) :
    oneSiteCoboundaryCoord hn q μ κ p l t z idx =
      ∑ f ∈ Finset.univ.filter (fun f : WeightAssign idx ↦ f.1 l = lastSite hn),
        -(phiChain q μ κ p (Finset.univ.filter (fun j : Fin r ↦ f.1 j = lastSite hn ∧ l < j)) t z *
          oneSiteB hn q μ p idx f
            (shiftSet (Finset.univ.filter (fun j : Fin r ↦ f.1 j = lastSite hn ∧ l < j)) p t) z) :=
  by rfl

/-- Coordinate-level one-site coboundary identity at `lastSite`. -/
theorem oneSite_coboundary_coord_identity {n r : ℕ} (hn : 0 < n) (q : ℂ) (μ : Fin n → ℂ)
    (κ : ℂ) {p : ℂ} (hp : p ≠ 0) {t : Fin r → ℂ} {z : Fin n → ℂ}
    (hmem : (t, z) ∈ masterDomain q μ p) (idx : WeightIdx n r) :
    let τ := cycleLastToZero hn
    let last := lastSite hn
    let z' := mulShift (z ∘ τ) ⟨0, hn⟩ p
    masterPsi μ p last t z * weightCoeffPart q (μ ∘ τ) (permWeightIdx τ.symm idx) t z' =
      κ ^ (idx.1 last) * weightCoeffPart q μ idx t z +
        ∑ l : Fin r,
          (masterPhi q μ κ p l t z * oneSiteCoboundaryCoord hn q μ κ p l (mulShift t l p) z idx -
            oneSiteCoboundaryCoord hn q μ κ p l t z idx) := by
  intro τ last z'
  have hLHS : masterPsi μ p last t z * weightCoeffPart q (μ ∘ τ) (permWeightIdx τ.symm idx) t z' =
      ∑ f : WeightAssign idx, oneSiteB hn q μ p idx f t z := by
    rw [weightCoeffPart_def, Finset.mul_sum, Finset.mul_sum]
    have hpre : (∏ i : Fin n, q ^ ((permWeightIdx τ.symm idx).1 i *
          ((permWeightIdx τ.symm idx).1 i - 1))) =
        ∏ i : Fin n, q ^ (idx.1 i * (idx.1 i - 1)) := by
      simpa [permWeightIdx_apply] using
        Equiv.prod_comp τ (fun i ↦ q ^ (idx.1 i * (idx.1 i - 1)))
    rw [hpre]
    refine (Finset.sum_bij (fun f _ ↦
        (⟨fun j ↦ τ.symm (f.1 j), fun i ↦ by
          have heq : Finset.univ.filter (fun j : Fin r ↦ τ.symm (f.1 j) = i) =
              Finset.univ.filter (fun j : Fin r ↦ f.1 j = τ i) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun h ↦ by rw [← h, Equiv.apply_symm_apply], fun h ↦ by rw [h,
              Equiv.symm_apply_apply]⟩
          rw [heq, f.2 (τ i)]; simp [permWeightIdx_apply]⟩ :
            WeightAssign (permWeightIdx τ.symm idx)))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun f₁ _ f₂ _ heq ↦ Subtype.ext (funext fun j ↦
        τ.symm.injective (congrFun (congrArg Subtype.val heq) j)))
      (fun g _ ↦ ⟨⟨fun j ↦ τ (g.1 j), fun i ↦ by
          have heq : Finset.univ.filter (fun j : Fin r ↦ τ (g.1 j) = i) =
              Finset.univ.filter (fun j : Fin r ↦ g.1 j = τ.symm i) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun h ↦ by rw [← h, Equiv.symm_apply_apply], fun h ↦ by rw [h,
              Equiv.apply_symm_apply]⟩
          rw [heq, g.2 (τ.symm i)]; simp [permWeightIdx_apply]⟩,
        Finset.mem_univ _, Subtype.ext (funext fun j ↦ by simp)⟩)
      (fun f _ ↦ by dsimp only; rw [oneSiteB_def]; ring)).symm
  have hRHS1 : κ ^ (idx.1 last) * weightCoeffPart q μ idx t z =
      ∑ f : WeightAssign idx, oneSiteA hn q μ κ idx f t z := by
    rw [weightCoeffPart_def, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ ↦ by rw [oneSiteA]; ring
  have hsum : (∑ l : Fin r,
        (masterPhi q μ κ p l t z * oneSiteCoboundaryCoord hn q μ κ p l (mulShift t l p) z idx -
          oneSiteCoboundaryCoord hn q μ κ p l t z idx)) =
      ∑ f : WeightAssign idx, (oneSiteB hn q μ p idx f t z - oneSiteA hn q μ κ idx f t z) := by
    have h1 : ∀ l : Fin r,
        masterPhi q μ κ p l t z * oneSiteCoboundaryCoord hn q μ κ p l (mulShift t l p) z idx -
          oneSiteCoboundaryCoord hn q μ κ p l t z idx =
        ∑ f : WeightAssign idx,
          if f.1 l = last then
            let T := Finset.univ.filter (fun j : Fin r ↦ f.1 j = last ∧ l < j)
            masterPhi q μ κ p l t z *
              (-(phiChain q μ κ p T (mulShift t l p) z *
                oneSiteB hn q μ p idx f (shiftSet T p (mulShift t l p)) z)) -
              (-(phiChain q μ κ p T t z * oneSiteB hn q μ p idx f (shiftSet T p t) z))
          else 0 := fun l ↦ by
      rw [oneSiteCoboundaryCoord_def, oneSiteCoboundaryCoord_def, Finset.mul_sum,
        ← Finset.sum_sub_distrib, ← Finset.sum_filter]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [← Finset.sum_filter]
    set S := Finset.univ.filter (fun l : Fin r ↦ f.1 l = last)
    rw [← oneSiteA_eq_phiChain_mul_oneSiteB hn q μ κ hp idx f hmem,
      phiChain_telescope q μ κ p S (fun u ↦ oneSiteB hn q μ p idx f u z) t z]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hflt : S.filter (fun j ↦ l < j) =
        Finset.univ.filter (fun j : Fin r ↦ f.1 j = last ∧ l < j) := by
      ext j; simp [S]
    rw [hflt]
  rw [hLHS, hRHS1, hsum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun f _ ↦ by ring

/-- Explicit one-site coboundary vector `\tilde G_l(t; z)` in `WeightSpace q μ r`. -/
noncomputable def oneSiteCoboundaryVec {n r : ℕ} (hn : 0 < n) {q : ℂ} {μ : Fin n → ℂ}
    (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) (κ p : ℂ) (l : Fin r)
    (t : Fin r → ℂ) (z : Fin n → ℂ) : WeightSpace q μ r :=
  ∑ idx : WeightIdx n r,
    oneSiteCoboundaryCoord hn q μ κ p l t z idx • weightSpaceBasis hq hμ r idx

theorem weightSpaceBasis_repr_oneSiteCoboundaryVec {n r : ℕ} (hn : 0 < n) {q : ℂ} {μ : Fin n → ℂ}
    (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) (κ p : ℂ) (l : Fin r)
    (t : Fin r → ℂ) (z : Fin n → ℂ) (idx : WeightIdx n r) :
    (weightSpaceBasis hq hμ r).repr (oneSiteCoboundaryVec hn hq hμ κ p l t z) idx =
      oneSiteCoboundaryCoord hn q μ κ p l t z idx := by
  rw [oneSiteCoboundaryVec, map_sum, Finset.sum_apply', Finset.sum_eq_single idx]
  · simp
  · intro j _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_univ idx) h

/-- Vector-level one-site coboundary identity at `lastSite` on `WeightSpace q μ r`. -/
theorem oneSite_coboundary_identity {n r : ℕ} (hn : 0 < n) {q : ℂ} {μ : Fin n → ℂ}
    (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) (κ : ℂ) {p : ℂ} (hp : p ≠ 0)
    {t : Fin r → ℂ} {z : Fin n → ℂ} (hmem : (t, z) ∈ masterDomain q μ p) :
    let τ := cycleLastToZero hn
    let last := lastSite hn
    let z' := mulShift (z ∘ τ) ⟨0, hn⟩ p
    masterPsi μ p last t z •
        permWeightSpace hq hμ r τ (weightVec q (μ ∘ τ) t z') =
      twistOp hq hμ κ r last (weightVec q μ t z) +
        ∑ l : Fin r,
          (masterPhi q μ κ p l t z •
              oneSiteCoboundaryVec hn hq hμ κ p l (mulShift t l p) z -
            oneSiteCoboundaryVec hn hq hμ κ p l t z) := by
  intro τ last z'
  apply (weightSpaceBasis hq hμ r).repr.injective; ext idx
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul, weightSpaceBasis_repr_permWeightSpace,
    weightSpaceBasis_repr_weightVec (μ := μ ∘ τ) hq (fun j ↦ hμ (τ j)), map_add, map_sum,
    Finsupp.add_apply, Finset.sum_apply']
  have htw : (weightSpaceBasis hq hμ r).repr (twistOp hq hμ κ r last (weightVec q μ t z)) idx =
      κ ^ (idx.1 last) * weightCoeffPart q μ idx t z := by
    have hv : weightVec q μ t z =
        ∑ j : WeightIdx n r, weightCoeffPart q μ j t z • weightSpaceBasis hq hμ r j := by
      rw [weightVec_def]; exact Finset.sum_congr rfl fun j _ ↦ by congr 1; apply Subtype.ext; simp
    rw [hv, map_sum, map_sum, Finset.sum_apply', Finset.sum_eq_single idx]
    · simp [mul_comm]
    · intro j _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ idx) h
  rw [htw]
  have hsum : (∑ l : Fin r, (weightSpaceBasis hq hμ r).repr
        (masterPhi q μ κ p l t z • oneSiteCoboundaryVec hn hq hμ κ p l (mulShift t l p) z -
          oneSiteCoboundaryVec hn hq hμ κ p l t z) idx) =
      ∑ l : Fin r,
        (masterPhi q μ κ p l t z * oneSiteCoboundaryCoord hn q μ κ p l (mulShift t l p) z idx -
          oneSiteCoboundaryCoord hn q μ κ p l t z idx) :=
    Finset.sum_congr rfl fun l _ ↦ by
      simp [weightSpaceBasis_repr_oneSiteCoboundaryVec]
  rw [hsum]
  exact oneSite_coboundary_coord_identity hn q μ κ hp hmem idx

end OneSiteCoboundary

end

end Papers.arxiv_2609_17742

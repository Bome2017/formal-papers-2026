module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Severin Schraven, Simone Warzel,
   "Fractional Quantum Hall States: Infinite Matrix Product Representation and its
   Implications", arXiv:2601.12165 (v3), https://arxiv.org/abs/2601.12165. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_12165.Partitions

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import TauCeti.Algebra.BigOperators.Fin

/-!
# Root Partitions, Renewal Decomposition, and Partition Counting Bounds

Formalization of Section 3.2–3.3 partition renewal theory from Severin Schraven and Simone Warzel,
*Fractional Quantum Hall States: Infinite Matrix Product Representation and its Implications*
(`arXiv:2601.12165v3`). Main declarations: `rootPart`, `deltaWeight`, `gammaWeight`,
`sum_by_parts`, `gammaWeight_le_deltaWeight`, `bConcat`, `partConcat`, `voidSegment`,
`hasRenewalAt`, `isIrreducible`, `hasRenewalAt_iff_prefixSum_eq`, `partConcat_domLE_rootPart`,
`deltaWeight_partConcat`, `IrredDecomp`, `existsUnique_irredDecomp`, `deltaWeight_irred_ge`,
`card_domLE_rootPart_le_exp`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_12165

open Finset
open scoped Papers.arxiv_2601_12165

/-! ### Root Partitions, `Δ_b`, `Γ_b`, and `Γ_b ≤ Δ_b` -/

/-- Root partition `λ^{(q)}_N(b)_j = q j + b_j` (`0 ≤ j < N`). -/
@[expose] def rootPart (q N : ℕ) (b : OrdPartition N) : OrdPartition N where
  toFun j := q * j.1 + b j
  monotone' _ _ hij := Nat.add_le_add (Nat.mul_le_mul_left q hij) (b.monotone hij)
/-- Evaluation of the root partition at an index. -/
@[simp] theorem rootPart_apply (q N : ℕ) (b : OrdPartition N) (j : Fin N) :
    rootPart q N b j = q * j.1 + b j := rfl
/-- For `q ≥ 1`, the root partition is strictly increasing. -/
theorem rootPart_strictMono {q N : ℕ} (hq : 1 ≤ q) (b : OrdPartition N) :
    StrictMono (rootPart q N b) := fun _ _ hij ↦
  Nat.add_lt_add_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hij hq) (b.monotone hij.le)

/-- Quadratic displacement `Δ_b(μ) = ∑ ((q j + b_j)^2 - μ_j^2)`. -/
@[expose] def deltaWeight (q : ℕ) {N : ℕ} (b mu : OrdPartition N) : ℤ :=
  ∑ j : Fin N, (((rootPart q N b j : ℤ) ^ 2) - (mu j : ℤ) ^ 2)
/-- Linearized weight `Γ_b(μ) = ∑ (N - 1/2 - j)(μ_j - (q j + b_j))`. -/
@[expose] noncomputable def gammaWeight (q : ℕ) {N : ℕ} (b mu : OrdPartition N) : ℝ :=
  ∑ j : Fin N, ((N : ℝ) - 1 / 2 - (j.1 : ℝ)) * ((mu j : ℝ) - (rootPart q N b j : ℝ))
/-- Quadratic displacement vanishes on the root partition. -/
@[simp] theorem deltaWeight_self (q : ℕ) {N : ℕ} (b : OrdPartition N) :
    deltaWeight q b (rootPart q N b) = 0 := by simp [deltaWeight]
/-- Linearized weight vanishes on the root partition. -/
@[simp] theorem gammaWeight_self (q : ℕ) {N : ℕ} (b : OrdPartition N) :
    gammaWeight q b (rootPart q N b) = 0 := by simp [gammaWeight]

/-- Change in quadratic displacement `Δ_b` under a squeezing move `R_{ij}^s`. -/
theorem deltaWeight_squeezeAt (q : ℕ) {N : ℕ} (b mu : OrdPartition N) {i j : Fin N}
    (hij : i < j) {s : ℕ} (hs : 2 * s ≤ mu j - mu i) :
    deltaWeight q b (squeezeAt mu i j s) =
      deltaWeight q b mu + 2 * (s : ℤ) * ((mu j : ℤ) - (mu i : ℤ) - s) := by
  have hslam : s ≤ mu j := by have := mu.monotone hij.le; omega
  have hsq : ∑ r : Fin N, (squeezeAt mu i j s r : ℤ) ^ 2 =
      ∑ r : Fin N, (squeezeRaw mu i j s r : ℤ) ^ 2 :=
    Equiv.sum_comp (Tuple.sort (squeezeRaw mu i j s)) (fun r ↦ (squeezeRaw mu i j s r : ℤ) ^ 2)
  have hz := sum_squeezeRaw_ite mu hij.ne s (fun x : ℕ ↦ (x : ℤ) ^ 2) Finset.univ
  simp only [Finset.mem_univ, ↓reduceIte, Nat.cast_add, Nat.cast_sub hslam] at hz
  simp only [deltaWeight, Finset.sum_sub_distrib, hsq]; linarith
/-- Strict increase of `Δ_b` under a nontrivial squeezing move. -/
theorem deltaWeight_squeezeAt_lt (q : ℕ) {N : ℕ} (b mu : OrdPartition N) {i j : Fin N}
    (hij : i < j) {s : ℕ} (hs1 : 1 ≤ s) (hs : 2 * s ≤ mu j - mu i) :
    deltaWeight q b mu < deltaWeight q b (squeezeAt mu i j s) := by
  rw [deltaWeight_squeezeAt q b mu hij hs]
  nlinarith [show (s : ℤ) ≤ (mu j : ℤ) - (mu i : ℤ) - s by omega]

/-- Summation by parts for suffix sums `s_k = ∑_{j ≥ k} c_j` over any commutative ring. -/
theorem sum_by_parts {R : Type*} [CommRing R] {N : ℕ} (c : Fin N → R) (d : Fin (N + 1) → R) :
    ∑ k : Fin N, c k * (d k.succ - d 0) =
      ∑ k : Fin N, (∑ j ∈ Finset.Ici k, c j) * (d k.succ - d k.castSucc) := by
  have htel (j : Fin N) : d j.succ - d 0 = ∑ k ∈ Finset.Iic j, (d k.succ - d k.castSucc) :=
    (Fin.sum_Iic_sub j d).symm
  simp_rw [htel, Finset.mul_sum]
  have hL (j : Fin N) : ∑ k ∈ Finset.Iic j, c j * (d k.succ - d k.castSucc) =
      ∑ k : Fin N, if k ≤ j then c j * (d k.succ - d k.castSucc) else 0 := by
    rw [show Finset.Iic j = Finset.univ.filter (· ≤ j) by ext; simp, Finset.sum_filter]
  have hR (k : Fin N) : (∑ j ∈ Finset.Ici k, c j) * (d k.succ - d k.castSucc) =
      ∑ j : Fin N, if k ≤ j then c j * (d k.succ - d k.castSucc) else 0 := by
    rw [show Finset.Ici k = Finset.univ.filter (k ≤ ·) by ext; simp, Finset.sum_filter,
      Finset.sum_mul]; simp_rw [ite_mul, zero_mul]
  simp_rw [hL, hR]; exact Finset.sum_comm

/-- Strict monotonicity of `Γ_b` down strict dominance `μ' ≺ μ`. -/
theorem gammaWeight_lt_of_domLE_ne (q : ℕ) {N : ℕ} (b : OrdPartition N) {mu' mu : OrdPartition N}
    (hdom : mu' ⪯ mu) (hne : mu' ≠ mu) : gammaWeight q b mu < gammaWeight q b mu' := by
  let a : Fin N → ℝ := fun j ↦ (mu j : ℝ) - (mu' j : ℝ)
  have ha_sum : ∑ j : Fin N, a j = 0 := by
    have hw : (mu.weight : ℝ) = (mu'.weight : ℝ) := congrArg Nat.cast hdom.1.symm
    simpa [a, OrdPartition.weight_def, Finset.sum_sub_distrib, sub_eq_zero] using hw
  have hdiff : gammaWeight q b mu' - gammaWeight q b mu = ∑ j : Fin N, (j.1 : ℝ) * a j := by
    simp only [gammaWeight, ← Finset.sum_sub_distrib]
    have hpt (j : Fin N) :
        ((N : ℝ) - 1 / 2 - (j.1 : ℝ)) * ((mu' j : ℝ) - (rootPart q N b j : ℝ)) -
        ((N : ℝ) - 1 / 2 - (j.1 : ℝ)) * ((mu j : ℝ) - (rootPart q N b j : ℝ)) =
        -((N : ℝ) - 1 / 2) * a j + (j.1 : ℝ) * a j := by dsimp [a]; ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, ha_sum, mul_zero, zero_add]
  have hsuf_eq : ∑ j : Fin N, (j.1 : ℝ) * a j = ∑ k : Fin N, ∑ j ∈ Finset.Ici k, a j := by
    have h1 := sum_by_parts a (fun i : Fin (N + 1) ↦ (i.1 : ℝ))
    have h2 : ∑ k : Fin N, a k * (((k.succ : Fin (N + 1)).1 : ℝ) - ((0 : Fin (N + 1)).1 : ℝ)) =
        ∑ k : Fin N, (k.1 : ℝ) * a k + ∑ k : Fin N, a k := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by simp; ring
    have h3 : ∑ k : Fin N, (∑ j ∈ Finset.Ici k, a j) *
        (((k.succ : Fin (N + 1)).1 : ℝ) - ((k.castSucc : Fin (N + 1)).1 : ℝ)) =
        ∑ k : Fin N, ∑ j ∈ Finset.Ici k, a j := Finset.sum_congr rfl fun k _ ↦ by simp
    linarith
  have hnonneg (k : Fin N) : 0 ≤ ∑ j ∈ Finset.Ici k, a j := by
    simp only [a, Finset.sum_sub_distrib, sub_nonneg]; exact_mod_cast hdom.2 k
  have hstrict : ∃ k ∈ Finset.univ, 0 < ∑ j ∈ Finset.Ici k, a j := by
    by_contra! hle; exact hne <| domLE_antisymm hdom ⟨hdom.1.symm, fun k ↦ by
      have hk := hle k (Finset.mem_univ k)
      simp only [a, Finset.sum_sub_distrib, sub_nonpos] at hk; exact_mod_cast hk⟩
  linarith [Finset.sum_pos' (fun k _ ↦ hnonneg k) hstrict]

/-- Strict increase of `Γ_b` under a nontrivial squeezing move. -/
theorem gammaWeight_squeezeAt_lt (q : ℕ) {N : ℕ} (b mu : OrdPartition N) {i j : Fin N}
    (hij : i < j) {s : ℕ} (hs1 : 1 ≤ s) (hs : 2 * s ≤ mu j - mu i) :
    gammaWeight q b mu < gammaWeight q b (squeezeAt mu i j s) :=
  gammaWeight_lt_of_domLE_ne q b (squeezeAt_domLE mu hij hs) (squeezeAt_ne_of_pos mu hij hs1 hs)

/-- For `q ≥ 1` and `μ ⪯ λ^{(q)}_N(b)`, `Γ_b(μ) ≤ Δ_b(μ)`. -/
theorem gammaWeight_le_deltaWeight {q N : ℕ} (hq : 1 ≤ q) {b mu : OrdPartition N}
    (hdom : mu ⪯ rootPart q N b) : gammaWeight q b mu ≤ (deltaWeight q b mu : ℝ) := by
  let lam := rootPart q N b; let c : Fin N → ℝ := fun j ↦ (lam j : ℝ) - (mu j : ℝ)
  let d : Fin (N + 1) → ℝ := Fin.cases 0 fun j : Fin N ↦
    (N : ℝ) - 1 / 2 - (j.1 : ℝ) + (lam j : ℝ) + (mu j : ℝ)
  have hdiff : (deltaWeight q b mu : ℝ) - gammaWeight q b mu =
      ∑ j : Fin N, c j * (d j.succ - d 0) := by
    simp only [deltaWeight, gammaWeight, Int.cast_sum, Int.cast_sub, Int.cast_pow,
      Int.cast_natCast, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [show d j.succ = (N : ℝ) - 1 / 2 - (j.1 : ℝ) + (lam j : ℝ) + (mu j : ℝ) from rfl,
        show d 0 = 0 from rfl]; dsimp only [c, lam]; ring
  suffices 0 ≤ (deltaWeight q b mu : ℝ) - gammaWeight q b mu by linarith
  rw [hdiff, sum_by_parts]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  rcases Nat.eq_zero_or_pos k.1 with hk0 | hkpos
  · have htop : Finset.Ici k = Finset.univ := by ext j; simp; simp only [Fin.le_def]; omega
    have hz : ∑ j : Fin N, c j = 0 := by
      have hw : (lam.weight : ℝ) = (mu.weight : ℝ) := congrArg Nat.cast hdom.1.symm
      simpa [c, OrdPartition.weight_def, Finset.sum_sub_distrib, sub_eq_zero] using hw
    rw [htop, hz, zero_mul]
  · have hs : 0 ≤ ∑ j ∈ Finset.Ici k, c j := by
      simp only [c, Finset.sum_sub_distrib, sub_nonneg]; exact_mod_cast hdom.2 k
    let k' : Fin N := ⟨k.1 - 1, by omega⟩
    have hd : 0 ≤ d k.succ - d k.castSucc := by
      rw [show k.castSucc = k'.succ from Fin.ext (by simp [k']; omega)]
      simp only [d, Fin.cases_succ]
      have hk1 : (k.1 : ℝ) = (k'.1 : ℝ) + 1 := by norm_cast; dsimp [k']; omega
      have hb : (b k' : ℝ) ≤ (b k : ℝ) :=
        by exact_mod_cast b.monotone (Fin.mk_le_mk.mpr (Nat.sub_le _ 1))
      have hmu : (mu k' : ℝ) ≤ (mu k : ℝ) :=
        by exact_mod_cast mu.monotone (Fin.mk_le_mk.mpr (Nat.sub_le _ 1))
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      simp only [lam, rootPart_apply, Nat.cast_add, Nat.cast_mul, hk1]; nlinarith
    exact mul_nonneg hs hd

/-! ### Concatenation, Void Segments, Renewal Points, and Factorization -/

/-- Concatenation `(b₁, b₂)` shifting `b₂` by `b₁.lastVal`. -/
@[expose] def bConcat {N₁ N₂ : ℕ} (b₁ : OrdPartition N₁) (b₂ : OrdPartition N₂) :
    OrdPartition (N₁ + N₂) where
  toFun k := if h : k.1 < N₁ then b₁ ⟨k.1, h⟩ else b₁.lastVal + b₂ ⟨k.1 - N₁, by omega⟩
  monotone' i j hij := by
    dsimp only; split_ifs with hi hj hj
    · exact b₁.monotone (Fin.mk_le_mk.mpr hij)
    · exact (b₁.le_lastVal ⟨i.1, hi⟩).trans (Nat.le_add_right _ _)
    · omega
    · exact Nat.add_le_add_left (b₂.monotone (Fin.mk_le_mk.mpr (by omega))) _
/-- Evaluation of `bConcat` on the left block. -/
@[simp] theorem bConcat_apply_lt {N₁ N₂ : ℕ} (b₁ : OrdPartition N₁) (b₂ : OrdPartition N₂)
    {k : Fin (N₁ + N₂)} (hk : k.1 < N₁) : bConcat b₁ b₂ k = b₁ ⟨k.1, hk⟩ := by simp [bConcat, hk]
/-- Evaluation of `bConcat` on the shifted right block. -/
@[simp] theorem bConcat_apply_ge {N₁ N₂ : ℕ} (b₁ : OrdPartition N₁) (b₂ : OrdPartition N₂)
    {k : Fin (N₁ + N₂)} (hk : N₁ ≤ k.1) :
    bConcat b₁ b₂ k = b₁.lastVal + b₂ ⟨k.1 - N₁, by omega⟩ := by simp [bConcat, not_lt.mpr hk]

/-- Concatenation `μ₁ ∪ μ₂` shifting `μ₂` by `q N₁ + b₁.lastVal`. -/
@[expose] def partConcat (q : ℕ) {N₁ N₂ : ℕ} (b₁ : OrdPartition N₁) (mu₁ : OrdPartition N₁)
    (mu₂ : OrdPartition N₂) (h₁ : mu₁ ⪯ rootPart q N₁ b₁) : OrdPartition (N₁ + N₂) where
  toFun k := if h : k.1 < N₁ then mu₁ ⟨k.1, h⟩
    else q * N₁ + b₁.lastVal + mu₂ ⟨k.1 - N₁, by omega⟩
  monotone' i j hij := by
    dsimp only; split_ifs with hi hj hj
    · exact mu₁.monotone (Fin.mk_le_mk.mpr hij)
    · have hlast := domLE_lastVal_le h₁
      have hrl : (rootPart q N₁ b₁).lastVal ≤ q * N₁ + b₁.lastVal := by
        rw [(rootPart q N₁ b₁).lastVal_of_pos (Nat.zero_lt_of_lt hi),
          b₁.lastVal_of_pos (Nat.zero_lt_of_lt hi), rootPart_apply]
        exact Nat.add_le_add_right (Nat.mul_le_mul_left q (Nat.sub_le _ _)) _
      exact (mu₁.le_lastVal ⟨i.1, hi⟩).trans (hlast.trans (hrl.trans (Nat.le_add_right _ _)))
    · omega
    · exact Nat.add_le_add_left (mu₂.monotone (Fin.mk_le_mk.mpr (by omega))) _
/-- Evaluation of `partConcat` on the left block. -/
@[simp] theorem partConcat_apply_lt (q : ℕ) {N₁ N₂ : ℕ} (b₁ : OrdPartition N₁)
    (mu₁ : OrdPartition N₁) (mu₂ : OrdPartition N₂) (h₁ : mu₁ ⪯ rootPart q N₁ b₁)
    {k : Fin (N₁ + N₂)} (hk : k.1 < N₁) : partConcat q b₁ mu₁ mu₂ h₁ k = mu₁ ⟨k.1, hk⟩ := by
  simp [partConcat, hk]
/-- Evaluation of `partConcat` on the shifted right block. -/
@[simp] theorem partConcat_apply_ge (q : ℕ) {N₁ N₂ : ℕ} (b₁ : OrdPartition N₁)
    (mu₁ : OrdPartition N₁) (mu₂ : OrdPartition N₂) (h₁ : mu₁ ⪯ rootPart q N₁ b₁)
    {k : Fin (N₁ + N₂)} (hk : N₁ ≤ k.1) :
    partConcat q b₁ mu₁ mu₂ h₁ k = q * N₁ + b₁.lastVal + mu₂ ⟨k.1 - N₁, by omega⟩ := by
  simp [partConcat, not_lt.mpr hk]

/-- Root partition of a concatenated void partition equals `partConcat` of the two roots. -/
theorem rootPart_bConcat (q : ℕ) {N₁ N₂ : ℕ} (b₁ : OrdPartition N₁) (b₂ : OrdPartition N₂) :
    rootPart q (N₁ + N₂) (bConcat b₁ b₂) =
      partConcat q b₁ (rootPart q N₁ b₁) (rootPart q N₂ b₂) (domLE_refl _) := by
  ext k; by_cases hk : k.1 < N₁
  · simp [hk]
  · have hge := not_lt.mp hk
    simp only [rootPart_apply, bConcat_apply_ge _ _ hge, partConcat_apply_ge _ _ _ _ _ hge]
    nth_rw 1 [show k.1 = N₁ + (k.1 - N₁) by omega]; rw [mul_add]; ring

/-- Void sub-partition on half-open block `[i, j)` (`0 ≤ i ≤ j ≤ N`), subtracting `b_{i-1}`. -/
@[expose] def voidSegment {N : ℕ} (b : OrdPartition N) (i j : ℕ) (hj : j ≤ N) :
    OrdPartition (j - i) where
  toFun r := b ⟨i + r.1, by omega⟩ - if h : 0 < i ∧ i ≤ N then b ⟨i - 1, by omega⟩ else 0
  monotone' _ _ h := Nat.sub_le_sub_right (b.monotone (Fin.mk_le_mk.mpr (by omega))) _
/-- Evaluation of a void sub-partition on `[i, j)`. -/
@[simp] theorem voidSegment_apply {N : ℕ} (b : OrdPartition N) (i j : ℕ) (hj : j ≤ N)
    (r : Fin (j - i)) : voidSegment b i j hj r =
      b ⟨i + r.1, by omega⟩ - if h : 0 < i ∧ i ≤ N then b ⟨i - 1, by omega⟩ else 0 := rfl

/-- Recombining complementary void segments recovers the original void partition. -/
theorem bConcat_voidSegment {N s : ℕ} (b : OrdPartition N) (hs : s ≤ N) :
    (bConcat (voidSegment b 0 s hs) (voidSegment b s N le_rfl)).cast (by omega) = b := by
  ext k; simp only [OrdPartition.cast_apply]; by_cases hks : k.1 < s
  · rw [bConcat_apply_lt _ _ (by simpa using hks)]; simp
  · rw [bConcat_apply_ge _ _ (by simpa using not_lt.mp hks)]
    rcases Nat.eq_zero_or_pos s with rfl | hspos; · simp
    have hlast : (voidSegment b 0 s hs).lastVal = b ⟨s - 1, by omega⟩ := by
      rw [OrdPartition.lastVal_of_pos _ (by omega)]; simp
    have hle : b ⟨s - 1, by omega⟩ ≤ b k := b.monotone (Fin.mk_le_mk.mpr (by omega))
    simp only [voidSegment_apply, hlast, hspos, hs, and_self, ↓reduceDIte]
    rw [show (⟨s + ((Fin.cast (by omega : N = s - 0 + (N - s)) k).1 - (s - 0)), by
        simp; omega⟩ : Fin N) = k from Fin.ext (by simp; omega)]; omega

/-- `μ` has a renewal point at `s ∈ [1, N-1]` relative to root `(N, b)`. -/
@[expose] def hasRenewalAt (q : ℕ) {N : ℕ} (b mu : OrdPartition N) (s : ℕ) : Prop :=
  1 ≤ s ∧ ∃ (hs : s < N) (b₁ : OrdPartition s) (b₂ : OrdPartition (N - s))
    (mu₁ : OrdPartition s) (mu₂ : OrdPartition (N - s))
    (h₁ : mu₁ ⪯ rootPart q s b₁) (_h₂ : mu₂ ⪯ rootPart q (N - s) b₂),
    b = (bConcat b₁ b₂).cast (by omega) ∧ mu = (partConcat q b₁ mu₁ mu₂ h₁).cast (by omega)
/-- `μ` is irreducible relative to root `(N, b)` if it has no renewal point in `[1, N-1]`. -/
@[expose] def isIrreducible (q : ℕ) {N : ℕ} (b mu : OrdPartition N) : Prop :=
  ∀ s : ℕ, ¬ hasRenewalAt q b mu s

private lemma sum_Iic_embed {s N : ℕ} (hsN : s < N) (i : Fin s) (f : Fin s → ℕ) (g : Fin N → ℕ)
    (hfg : ∀ j : Fin s, f j = g ⟨j.1, j.isLt.trans hsN⟩) :
    ∑ j ∈ Finset.Iic i, f j = ∑ j ∈ Finset.Iic (⟨i.1, i.isLt.trans hsN⟩ : Fin N), g j :=
  Finset.sum_nbij' (fun j ↦ ⟨j.1, j.isLt.trans hsN⟩)
    (fun r ↦ ⟨min r.1 i.1, (min_le_right _ _).trans_lt i.isLt⟩)
    (fun _ hj ↦ Finset.mem_Iic.mpr (Fin.mk_le_mk.mpr (Fin.le_def.mp (Finset.mem_Iic.mp hj))))
    (fun _ _ ↦ Finset.mem_Iic.mpr (Fin.mk_le_mk.mpr (min_le_right _ _)))
    (fun j hj ↦ Fin.ext (by
      have := Fin.le_def.mp (Finset.mem_Iic.mp hj); simp [min_eq_left this]))
    (fun r hr ↦ Fin.ext (by
      have := Fin.le_def.mp (Finset.mem_Iic.mp hr); simp [min_eq_left this]))
    (fun j _ ↦ hfg j)

private lemma sum_Ici_shift {s N C : ℕ} (i : Fin (N - s)) (f : Fin N → ℕ) (g : Fin (N - s) → ℕ)
    (hg : ∀ r ∈ Finset.Ici i, g r + C = f ⟨s + r.1, by omega⟩) :
    ∑ r ∈ Finset.Ici i, g r + (Finset.Ici i).card * C =
      ∑ j ∈ Finset.Ici (⟨s + i.1, by omega⟩ : Fin N), f j := by
  rw [← smul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
  exact Finset.sum_nbij' (fun r ↦ ⟨s + r.1, by omega⟩)
    (fun j ↦ ⟨max (j.1 - s) i.1, max_lt (by have hj := j.isLt; have hi := i.isLt; omega) i.isLt⟩)
    (fun _ hr ↦ Finset.mem_Ici.mpr (Fin.mk_le_mk.mpr (by
      have := Fin.le_def.mp (Finset.mem_Ici.mp hr); omega)))
    (fun _ _ ↦ Finset.mem_Ici.mpr (Fin.mk_le_mk.mpr (le_max_right _ _)))
    (fun r hr ↦ Fin.ext (by
      have := Fin.le_def.mp (Finset.mem_Ici.mp hr); simp [max_eq_left this]))
    (fun j hj ↦ Fin.ext (by
      have hj' := Fin.le_def.mp (Finset.mem_Ici.mp hj); dsimp only at hj'; simp; omega))
    (fun r hr ↦ hg r hr)

/-- Renewal criterion: `s ∈ [1, N-1]` is a renewal point iff
`∑_{j<s} μ_j = ∑_{j<s} (rootPart q N b)_j`. -/
theorem hasRenewalAt_iff_prefixSum_eq {q N : ℕ} {b mu : OrdPartition N}
    (hmu : mu ⪯ rootPart q N b) {s : ℕ} (hs1 : 1 ≤ s) (hsN : s < N) :
    hasRenewalAt q b mu s ↔
      ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.1 < s), mu j =
        ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.1 < s), rootPart q N b j := by
  rw [← sum_castLE_eq_filter hsN.le, ← sum_castLE_eq_filter hsN.le]
  refine ⟨fun ⟨_, _, b₁, b₂, mu₁, mu₂, h₁, _, hb, hmu_eq⟩ ↦ ?_, fun heq ↦ ?_⟩
  · subst hb; rw [hmu_eq]
    have hm1 :
        ∑ j : Fin s, ((partConcat q b₁ mu₁ mu₂ h₁).cast (by omega)) (Fin.castLE hsN.le j) =
          mu₁.weight := Finset.sum_congr rfl fun j _ ↦ by
      rw [OrdPartition.cast_apply, partConcat_apply_lt _ _ _ _ _ (by simp [j.isLt])]
      exact congrArg mu₁ (Fin.ext (by simp))
    have hr1 : ∑ j : Fin s, rootPart q N ((bConcat b₁ b₂).cast (by omega)) (Fin.castLE hsN.le j) =
        (rootPart q s b₁).weight := Finset.sum_congr rfl fun j _ ↦ by
      simp only [rootPart_apply, OrdPartition.cast_apply]
      rw [bConcat_apply_lt _ _ (by simp [j.isLt])]; rfl
    rw [hm1, hr1, h₁.1]
  · let b₁ := voidSegment b 0 s hsN.le; let b₂ := voidSegment b s N le_rfl
    have hpb : (if h : 0 < s ∧ s ≤ N then b ⟨s - 1, by omega⟩ else 0) = b₁.lastVal := by
      rw [b₁.lastVal_of_pos hs1]; simp [b₁, hsN.le, show 0 < s from hs1]
    have hlow : q * s + b₁.lastVal ≤ mu ⟨s, hsN⟩ := by
      have hpre := (domLE_iff_prefix.mp hmu).2 ⟨s, hsN⟩
      have hsuf : Finset.Iic (⟨s, hsN⟩ : Fin N) =
          insert ⟨s, hsN⟩ (Finset.univ.filter fun j : Fin N ↦ j.1 < s) := by
        ext j; simp [Fin.ext_iff]; simp only [Fin.le_def]; omega
      have hnot : (⟨s, hsN⟩ : Fin N) ∉ Finset.univ.filter (fun j : Fin N ↦ j.1 < s) := by simp
      rw [hsuf, Finset.sum_insert hnot, Finset.sum_insert hnot, ← sum_castLE_eq_filter hsN.le,
        ← sum_castLE_eq_filter hsN.le, heq] at hpre
      have hble : b₁.lastVal ≤ b ⟨s, hsN⟩ := by
        rw [b₁.lastVal_of_pos hs1, voidSegment_apply]
        simpa using b.monotone (Fin.mk_le_mk.mpr (by omega : s - 1 ≤ s))
      simp only [rootPart_apply] at hpre; omega
    let mu₁ : OrdPartition s :=
      ⟨fun i ↦ mu ⟨i.1, by omega⟩, fun _ _ h ↦ mu.monotone (Fin.mk_le_mk.mpr h)⟩
    let mu₂ : OrdPartition (N - s) :=
      ⟨fun i ↦ mu ⟨s + i.1, by omega⟩ - (q * s + b₁.lastVal),
        fun _ _ h ↦ Nat.sub_le_sub_right (mu.monotone (Fin.mk_le_mk.mpr (by omega))) _⟩
    have h₁ : mu₁ ⪯ rootPart q s b₁ := domLE_iff_prefix.mpr ⟨by
      have h2 : (rootPart q s b₁).weight = ∑ j : Fin s, rootPart q N b (Fin.castLE hsN.le j) :=
        Finset.sum_congr rfl fun j _ ↦ by simp [rootPart_apply, b₁, voidSegment_apply]; rfl
      exact heq.trans h2.symm, fun i ↦ by
      rw [sum_Iic_embed hsN i _ (rootPart q N b) (fun j ↦ by
            simp [rootPart_apply, b₁, voidSegment_apply]),
          sum_Iic_embed hsN i _ mu (fun _ ↦ rfl)]
      exact (domLE_iff_prefix.mp hmu).2 ⟨i.1, i.isLt.trans hsN⟩⟩
    have hble (r : Fin (N - s)) : b₁.lastVal ≤ b ⟨s + r.1, by omega⟩ := by
      rw [b₁.lastVal_of_pos hs1, voidSegment_apply]
      simpa using b.monotone (Fin.mk_le_mk.mpr (by omega : s - 1 ≤ s + r.1))
    have hge_lam (r : Fin (N - s)) :
        q * s + b₁.lastVal ≤ rootPart q N b ⟨s + r.1, by omega⟩ := by
      have hbr := hble r
      have hqle : q * s ≤ q * (s + r.1) := Nat.mul_le_mul_left q (Nat.le_add_right _ _)
      simp only [rootPart_apply]; omega
    have hroot_shift (r : Fin (N - s)) :
        rootPart q (N - s) b₂ r = rootPart q N b ⟨s + r.1, by omega⟩ - (q * s + b₁.lastVal) := by
      have hge := hge_lam r; have hbr := hble r
      simp only [rootPart_apply, b₂, voidSegment_apply, hpb, mul_add] at hge hbr ⊢; omega
    have hsuf_eq : ∑ j ∈ Finset.Ici (⟨s, hsN⟩ : Fin N), mu j =
        ∑ j ∈ Finset.Ici (⟨s, hsN⟩ : Fin N), rootPart q N b j := by
      have hsp (f : Fin N → ℕ) : ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.1 < s), f j +
          ∑ j ∈ Finset.Ici (⟨s, hsN⟩ : Fin N), f j = ∑ j : Fin N, f j := by
        rw [show Finset.Ici (⟨s, hsN⟩ : Fin N) = Finset.univ.filter (fun j : Fin N ↦ ¬j.1 < s) by
          ext; simp; simp only [Fin.le_def]]
        exact Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin N ↦ j.1 < s) f
      have hsm := hsp mu.toFun; have hsl := hsp (rootPart q N b).toFun
      have heq' : ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.1 < s), mu j =
          ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.1 < s), rootPart q N b j := by
        rw [← sum_castLE_eq_filter hsN.le, ← sum_castLE_eq_filter hsN.le]; exact heq
      have hw : ∑ j : Fin N, mu.toFun j = ∑ j : Fin N, (rootPart q N b).toFun j := hmu.1; omega
    have hm_sh (i : Fin (N - s)) := sum_Ici_shift i mu.toFun mu₂.toFun fun r _ ↦
      Nat.sub_add_cancel (hlow.trans (mu.monotone (Fin.mk_le_mk.mpr (by omega))))
    have hl_sh (i : Fin (N - s)) := sum_Ici_shift i (rootPart q N b).toFun
      (rootPart q (N - s) b₂).toFun fun r _ ↦ by
        rw [hroot_shift]; exact Nat.sub_add_cancel (hge_lam r)
    have h₂ : mu₂ ⪯ rootPart q (N - s) b₂ := ⟨by
      have h0m := hm_sh ⟨0, Nat.sub_pos_of_lt hsN⟩; have h0l := hl_sh ⟨0, Nat.sub_pos_of_lt hsN⟩
      have hI : Finset.Ici (⟨0, Nat.sub_pos_of_lt hsN⟩ : Fin (N - s)) = Finset.univ := by
        ext r; simp [Fin.le_def]
      have hIs : (⟨s + 0, by omega⟩ : Fin N) = ⟨s, hsN⟩ := Fin.ext (by simp)
      rw [hI, hIs] at h0m h0l
      change ∑ r : Fin (N - s), mu₂ r = ∑ r : Fin (N - s), rootPart q (N - s) b₂ r; omega,
      fun i ↦ by
        have hm' := hm_sh i; have hl' := hl_sh i; have hd := hmu.2 ⟨s + i.1, by omega⟩; omega⟩
    refine ⟨hs1, hsN, b₁, b₂, mu₁, mu₂, h₁, h₂, (bConcat_voidSegment b hsN.le).symm, ?_⟩
    ext k; simp only [OrdPartition.cast_apply]; by_cases hks : k.1 < s
    · rw [partConcat_apply_lt _ _ _ _ _ hks]; rfl
    · have hkge := not_lt.mp hks; rw [partConcat_apply_ge _ _ _ _ _ hkge]
      have hle : q * s + b₁.lastVal ≤ mu k :=
        hlow.trans (mu.monotone (show (⟨s, hsN⟩ : Fin N) ≤ k from hkge))
      have hidx : (⟨s + (k.1 - s), by omega⟩ : Fin N) = k := Fin.ext (by dsimp; omega)
      change mu k = (q * s + b₁.lastVal) + (mu ⟨s + (k.1 - s), by omega⟩ - (q * s + b₁.lastVal))
      rw [hidx, Nat.add_sub_of_le hle]

/-- `partConcat` preserves dominance under `rootPart q (N₁+N₂) (bConcat b₁ b₂)`. -/
theorem partConcat_domLE_rootPart (q : ℕ) {N₁ N₂ : ℕ} (b₁ : OrdPartition N₁)
    (b₂ : OrdPartition N₂) (mu₁ : OrdPartition N₁) (mu₂ : OrdPartition N₂)
    (h₁ : mu₁ ⪯ rootPart q N₁ b₁) (h₂ : mu₂ ⪯ rootPart q N₂ b₂) :
    partConcat q b₁ mu₁ mu₂ h₁ ⪯ rootPart q (N₁ + N₂) (bConcat b₁ b₂) := by
  rw [rootPart_bConcat]; let C := q * N₁ + b₁.lastVal
  have hsuf_split (m1 : OrdPartition N₁) (m2 : OrdPartition N₂) (hm1 : m1 ⪯ rootPart q N₁ b₁)
      (P : Fin (N₁ + N₂) → Prop) [DecidablePred P] :
      ∑ j ∈ Finset.univ.filter P, partConcat q b₁ m1 m2 hm1 j =
        (∑ a : Fin N₁, if P (Fin.castAdd N₂ a) then m1 a else 0) +
          ∑ b : Fin N₂, if P (Fin.natAdd N₁ b) then C + m2 b else 0 := by
    rw [Finset.sum_filter, Fin.sum_univ_add]; congr 1
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [partConcat_apply_lt _ _ _ _ _ (Fin.castAdd_lt N₂ a)]; rfl
    · refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [partConcat_apply_ge _ _ _ _ _ (Nat.le_add_right N₁ b.1)]
      simp only [Fin.natAdd, show (⟨N₁ + b.1 - N₁, by omega⟩ : Fin N₂) = b from Fin.ext (by simp),
        C]
  refine ⟨?_, fun i ↦ ?_⟩
  · have hL := hsuf_split mu₁ mu₂ h₁ (fun _ ↦ True)
    have hR := hsuf_split (rootPart q N₁ b₁) (rootPart q N₂ b₂) (domLE_refl _) (fun _ ↦ True)
    simp only [Finset.filter_true, ↓reduceIte, Finset.sum_add_distrib] at hL hR
    have hw1 : ∑ a : Fin N₁, mu₁ a = ∑ a : Fin N₁, rootPart q N₁ b₁ a := h₁.1
    have hw2 : ∑ b : Fin N₂, mu₂ b = ∑ b : Fin N₂, rootPart q N₂ b₂ b := h₂.1
    change ∑ j : Fin (N₁ + N₂), partConcat q b₁ mu₁ mu₂ h₁ j =
      ∑ j : Fin (N₁ + N₂), partConcat q b₁ (rootPart q N₁ b₁) (rootPart q N₂ b₂) (domLE_refl _) j
    omega
  · have hsp (m1 : OrdPartition N₁) (m2 : OrdPartition N₂) (hm1 : m1 ⪯ rootPart q N₁ b₁) :
        ∑ j ∈ Finset.Ici i, partConcat q b₁ m1 m2 hm1 j =
          (∑ a : Fin N₁, if i.1 ≤ a.1 then m1 a else 0) +
            ∑ b : Fin N₂, if i.1 ≤ N₁ + b.1 then C + m2 b else 0 := by
      rw [show Finset.Ici i = Finset.univ.filter (i ≤ ·) by ext; simp]
      exact hsuf_split m1 m2 hm1 (i ≤ ·)
    rw [hsp, hsp]
    refine Nat.add_le_add ?_ ?_
    · by_cases hi : i.1 < N₁
      · have hcv (f : Fin N₁ → ℕ) : (∑ a : Fin N₁, if i.1 ≤ a.1 then f a else 0) =
            ∑ a ∈ Finset.Ici (⟨i.1, hi⟩ : Fin N₁), f a := by
          rw [show Finset.Ici (⟨i.1, hi⟩ : Fin N₁) = Finset.univ.filter (⟨i.1, hi⟩ ≤ ·) by
            ext; simp, Finset.sum_filter]; rfl
        rw [hcv, hcv]; exact h₁.2 ⟨i.1, hi⟩
      · simp [show ∀ a : Fin N₁, ¬ i.1 ≤ a.1 from fun a ↦ by omega]
    · by_cases hi : i.1 < N₁
      · have hcv (f : Fin N₂ → ℕ) : (∑ b : Fin N₂, if i.1 ≤ N₁ + b.1 then C + f b else 0) =
            ∑ _b : Fin N₂, C + ∑ b : Fin N₂, f b := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun b _ ↦ by simp [show i.1 ≤ N₁ + b.1 by omega]
        rw [hcv, hcv]; exact Nat.add_le_add_left h₂.1.le _
      · have hcv (f : Fin N₂ → ℕ) : (∑ b : Fin N₂, if i.1 ≤ N₁ + b.1 then C + f b else 0) =
            ∑ b ∈ Finset.Ici (⟨i.1 - N₁, by omega⟩ : Fin N₂), C +
              ∑ b ∈ Finset.Ici (⟨i.1 - N₁, by omega⟩ : Fin N₂), f b := by
          rw [← Finset.sum_add_distrib, show Finset.Ici (⟨i.1 - N₁, by omega⟩ : Fin N₂) =
            Finset.univ.filter (⟨i.1 - N₁, by omega⟩ ≤ ·) by ext; simp, Finset.sum_filter]
          refine Finset.sum_congr rfl fun b _ ↦ by
            by_cases hb : i.1 ≤ N₁ + b.1
            · simp [hb, show (⟨i.1 - N₁, by omega⟩ : Fin N₂) ≤ b from Fin.mk_le_mk.mpr (by omega)]
            · simp [hb, show ¬(⟨i.1 - N₁, by omega⟩ : Fin N₂) ≤ b from
                not_le.mpr (Fin.mk_lt_mk.mpr (by omega))]
        rw [hcv, hcv]; exact Nat.add_le_add_left (h₂.2 ⟨i.1 - N₁, by omega⟩) _

/-- Additivity of `Δ_b` under concatenation. -/
theorem deltaWeight_partConcat (q : ℕ) {N₁ N₂ : ℕ} (b₁ : OrdPartition N₁) (b₂ : OrdPartition N₂)
    (mu₁ : OrdPartition N₁) (mu₂ : OrdPartition N₂)
    (h₁ : mu₁ ⪯ rootPart q N₁ b₁) (h₂ : mu₂ ⪯ rootPart q N₂ b₂) :
    deltaWeight q (bConcat b₁ b₂) (partConcat q b₁ mu₁ mu₂ h₁) =
      deltaWeight q b₁ mu₁ + deltaWeight q b₂ mu₂ := by
  simp only [deltaWeight, Fin.sum_univ_add, rootPart_bConcat]
  congr 1
  · exact Finset.sum_congr rfl fun i _ ↦ by
      rw [partConcat_apply_lt _ _ _ _ _ (Fin.castAdd_lt N₂ i),
        partConcat_apply_lt _ _ _ _ _ (Fin.castAdd_lt N₂ i)]; rfl
  · let C : ℤ := (q * N₁ + b₁.lastVal : ℕ)
    have hterm (i : Fin N₂) :
        ((partConcat q b₁ (rootPart q N₁ b₁) (rootPart q N₂ b₂) (domLE_refl _)
            (Fin.natAdd N₁ i) : ℤ) ^ 2) -
          (partConcat q b₁ mu₁ mu₂ h₁ (Fin.natAdd N₁ i) : ℤ) ^ 2 =
          ((rootPart q N₂ b₂ i : ℤ) ^ 2 - (mu₂ i : ℤ) ^ 2) +
            2 * C * ((rootPart q N₂ b₂ i : ℤ) - (mu₂ i : ℤ)) := by
      rw [partConcat_apply_ge _ _ _ _ _ (Nat.le_add_right N₁ i.1),
        partConcat_apply_ge _ _ _ _ _ (Nat.le_add_right N₁ i.1)]
      simp only [Fin.natAdd, Nat.cast_add]
      rw [show (⟨N₁ + i.1 - N₁, by omega⟩ : Fin N₂) = i from Fin.ext (by simp)]
      change (C + (rootPart q N₂ b₂ i : ℤ)) ^ 2 - (C + (mu₂ i : ℤ)) ^ 2 = _; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hw : ∑ i : Fin N₂, ((rootPart q N₂ b₂ i : ℤ) - (mu₂ i : ℤ)) = 0 := by
      have := congrArg Int.ofNat h₂.1.symm
      simpa [OrdPartition.weight_def, Finset.sum_sub_distrib, sub_eq_zero] using this
    rw [hw, mul_zero, add_zero]

/-- Inductive canonical decomposition into irreducible segments `(N₁, ..., N_r)`. -/
inductive IrredDecomp (q : ℕ) : {N : ℕ} → OrdPartition N → OrdPartition N → List ℕ → Prop
  | single {N : ℕ} (hN : 1 ≤ N) (b mu : OrdPartition N)
      (hdom : mu ⪯ rootPart q N b) (hirr : isIrreducible q b mu) : IrredDecomp q b mu [N]
  | cons {N N₁ N₂ : ℕ} (hN : N₁ + N₂ = N) (hN₁ : 1 ≤ N₁) (hN₂ : 1 ≤ N₂)
      (b mu : OrdPartition N) (b₁ mu₁ : OrdPartition N₁) (b₂ mu₂ : OrdPartition N₂)
      (h₁ : mu₁ ⪯ rootPart q N₁ b₁) (hirr₁ : isIrreducible q b₁ mu₁)
      (hb : b = (bConcat b₁ b₂).cast hN) (hmu : mu = (partConcat q b₁ mu₁ mu₂ h₁).cast hN)
      {Ns₂ : List ℕ} (hrest : IrredDecomp q b₂ mu₂ Ns₂) : IrredDecomp q b mu (N₁ :: Ns₂)

private lemma prefixSum_partConcat_lt {q M N₁ N₂ : ℕ} (hN : N₁ + N₂ = M) {t : ℕ} (ht : t ≤ N₁)
    (b₁ : OrdPartition N₁) (b₂ : OrdPartition N₂) (mu₁ : OrdPartition N₁)
    (mu₂ : OrdPartition N₂) (h₁ : mu₁ ⪯ rootPart q N₁ b₁) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ j.1 < t), (partConcat q b₁ mu₁ mu₂ h₁).cast hN j =
      ∑ j ∈ Finset.univ.filter (fun j : Fin N₁ ↦ j.1 < t), mu₁ j ∧
    ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ j.1 < t),
        rootPart q M ((bConcat b₁ b₂).cast hN) j =
      ∑ j ∈ Finset.univ.filter (fun j : Fin N₁ ↦ j.1 < t), rootPart q N₁ b₁ j := by
  rw [← sum_castLE_eq_filter (ht.trans (by omega)), ← sum_castLE_eq_filter ht,
    ← sum_castLE_eq_filter (ht.trans (by omega)), ← sum_castLE_eq_filter ht]
  exact ⟨Finset.sum_congr rfl fun j _ ↦ by
      rw [OrdPartition.cast_apply, partConcat_apply_lt _ _ _ _ _ (by simp; omega)]
      exact congrArg mu₁ (Fin.ext (by simp)),
    Finset.sum_congr rfl fun j _ ↦ by
      simp only [rootPart_apply, OrdPartition.cast_apply]
      rw [bConcat_apply_lt _ _ (by simp; omega)]; rfl⟩

private lemma not_irred_of_cons {q M N₁ N₂ : ℕ} (hN : N₁ + N₂ = M) (hN₁ : 1 ≤ N₁) (hN₂ : 1 ≤ N₂)
    {b mu : OrdPartition M} (hdom : mu ⪯ rootPart q M b)
    {b₁ mu₁ : OrdPartition N₁} {b₂ mu₂ : OrdPartition N₂} (h₁ : mu₁ ⪯ rootPart q N₁ b₁)
    (hb : b = (bConcat b₁ b₂).cast hN) (hmu : mu = (partConcat q b₁ mu₁ mu₂ h₁).cast hN)
    (hirr : isIrreducible q b mu) : False := by
  have hp := prefixSum_partConcat_lt hN le_rfl b₁ b₂ mu₁ mu₂ h₁
  have hpre : ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ j.1 < N₁), mu j =
      ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ j.1 < N₁), rootPart q M b j := by
    rw [hmu, hb, hp.1, hp.2]
    simpa [OrdPartition.weight_def, Finset.filter_true_of_mem (fun (j : Fin N₁) _ ↦ j.isLt)]
      using h₁.1
  exact hirr N₁ ((hasRenewalAt_iff_prefixSum_eq hdom hN₁ (by omega)).mpr hpre)

/-- Unique canonical decomposition of every `μ ⪯ λ^{(q)}_N(b)` (`N ≥ 1`) into
irreducible segments. -/
theorem existsUnique_irredDecomp {q N : ℕ} (hN : 1 ≤ N) {b mu : OrdPartition N}
    (hmu : mu ⪯ rootPart q N b) : ∃! Ns : List ℕ, IrredDecomp q b mu Ns := by
  classical
  have hex : ∀ M : ℕ, 1 ≤ M → ∀ (b' mu' : OrdPartition M), mu' ⪯ rootPart q M b' →
      ∃ Ns : List ℕ, IrredDecomp q b' mu' Ns := by
    intro M; induction M using Nat.strong_induction_on with
    | ind M ih =>
      intro hM b' mu' hmu'
      by_cases hirr : isIrreducible q b' mu'
      · exact ⟨[M], IrredDecomp.single hM b' mu' hmu' hirr⟩
      · let renSet := Finset.Ioo 0 M |>.filter fun s ↦ hasRenewalAt q b' mu' s
        have hren : renSet.Nonempty := by
          obtain ⟨s, hs⟩ := not_forall.mp hirr; have hs' := not_not.mp hs
          exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hs'.1, hs'.2.1⟩, hs'⟩⟩
        let s := renSet.min' hren
        obtain ⟨hs1, hsM, b₁, b₂, mu₁, mu₂, h₁, h₂, hb', hmu_eq⟩ :=
          (Finset.mem_filter.mp (renSet.min'_mem hren)).2
        have hirr₁ : isIrreducible q b₁ mu₁ := fun t ht ↦ by
          rcases ht with ⟨ht1, ht_lt', rest⟩
          have hp1 := prefixSum_partConcat_lt (by omega : s + (M - s) = M) ht_lt'.le
            b₁ b₂ mu₁ mu₂ h₁
          have hpre_mu₁ := (hasRenewalAt_iff_prefixSum_eq h₁ ht1 ht_lt').mp ⟨ht1, ht_lt', rest⟩
          have hpre_t : ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ j.1 < t), mu' j =
              ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ j.1 < t), rootPart q M b' j := by
            rw [hmu_eq, hb', hp1.1, hp1.2]; exact hpre_mu₁
          exact absurd (renSet.min'_le t (Finset.mem_filter.mpr
            ⟨Finset.mem_Ioo.mpr ⟨ht1, ht_lt'.trans hsM⟩,
              (hasRenewalAt_iff_prefixSum_eq hmu' ht1 (ht_lt'.trans hsM)).mpr hpre_t⟩))
            (not_le_of_gt ht_lt')
        obtain ⟨Ns₂, hrest⟩ := ih (M - s) (Nat.sub_lt (by omega) hs1) (by omega) b₂ mu₂ h₂
        exact ⟨s :: Ns₂, IrredDecomp.cons (by omega) hs1 (by omega) b' mu' b₁ mu₁ b₂ mu₂
          h₁ hirr₁ hb' hmu_eq hrest⟩
  obtain ⟨Ns, hNs⟩ := hex N hN b mu hmu
  refine ⟨Ns, hNs, fun Ns' hNs' ↦ ?_⟩
  have hno_lt {M P₁ P₂ Q₁ Q₂ : ℕ} (hP : P₁ + P₂ = M) (hQ : Q₁ + Q₂ = M)
      (hQ1 : 1 ≤ Q₁) (hlt : Q₁ < P₁) {b' mu' : OrdPartition M}
      {b₁ mu₁ : OrdPartition P₁} {b₂ : OrdPartition P₂} {mu₂ : OrdPartition P₂}
      {c₁ nu₁ : OrdPartition Q₁} {c₂ : OrdPartition Q₂} {nu₂ : OrdPartition Q₂}
      (h₁ : mu₁ ⪯ rootPart q P₁ b₁) (hirr₁ : isIrreducible q b₁ mu₁)
      (hc₁ : nu₁ ⪯ rootPart q Q₁ c₁)
      (hb₁ : b' = (bConcat b₁ b₂).cast hP) (hmu₁ : mu' = (partConcat q b₁ mu₁ mu₂ h₁).cast hP)
      (hb₂ : b' = (bConcat c₁ c₂).cast hQ) (hmu₂ : mu' = (partConcat q c₁ nu₁ nu₂ hc₁).cast hQ) :
      False := by
    have hp1 := prefixSum_partConcat_lt hP hlt.le b₁ b₂ mu₁ mu₂ h₁
    have hp2 := prefixSum_partConcat_lt hQ le_rfl c₁ c₂ nu₁ nu₂ hc₁
    have hpre_eq : ∑ j ∈ Finset.univ.filter (fun j : Fin P₁ ↦ j.1 < Q₁), mu₁ j =
        ∑ j ∈ Finset.univ.filter (fun j : Fin P₁ ↦ j.1 < Q₁), rootPart q P₁ b₁ j := by
      rw [← hp1.1, ← hp1.2, ← hmu₁, ← hb₁, hmu₂, hb₂, hp2.1, hp2.2]
      simpa [OrdPartition.weight_def, Finset.filter_true_of_mem (fun (j : Fin Q₁) _ ↦ j.isLt)]
        using hc₁.1
    exact hirr₁ Q₁ ((hasRenewalAt_iff_prefixSum_eq h₁ hQ1 hlt).mpr hpre_eq)
  have huniq : ∀ {M : ℕ} {b' mu' : OrdPartition M} {Ns₁ Ns₂ : List ℕ},
      IrredDecomp q b' mu' Ns₁ → IrredDecomp q b' mu' Ns₂ → Ns₁ = Ns₂ := by
    intro M b' mu' Ns₁ Ns₂ d₁
    induction d₁ generalizing Ns₂ with
    | single _ _ _ hdom hirr =>
      intro d₂; cases d₂ with
      | single => rfl
      | @cons _ N₁ N₂ hNeq hN₁ hN₂ _ _ b₁ mu₁ b₂ mu₂ h₁ _ hb hmu _ _ =>
        exact False.elim (not_irred_of_cons hNeq hN₁ hN₂ hdom h₁ hb hmu hirr)
    | @cons M N₁ N₂ hNeq hN₁ hN₂ b' mu' b₁ mu₁ b₂ mu₂ h₁ hirr₁ hb₁ hmu₁ _ hrest₁ ih =>
      intro d₂; cases d₂ with
      | single _ _ _ hdom hirr =>
        exact False.elim (not_irred_of_cons hNeq hN₁ hN₂ hdom h₁ hb₁ hmu₁ hirr)
      | @cons _ M₁ M₂ hMeq hM₁ hM₂ _ _ c₁ nu₁ c₂ nu₂ hc₁ hcirr₁ hb₂ hmu₂ _ hrest₂ =>
        have hmin_eq : N₁ = M₁ := by
          rcases lt_trichotomy M₁ N₁ with hlt | heq | hgt
          · exact False.elim (hno_lt hNeq hMeq hM₁ hlt h₁ hirr₁ hc₁ hb₁ hmu₁ hb₂ hmu₂)
          · exact heq.symm
          · exact False.elim (hno_lt hMeq hNeq hN₁ hgt hc₁ hcirr₁ h₁ hb₂ hmu₂ hb₁ hmu₁)
        subst hmin_eq; obtain rfl : N₂ = M₂ := by omega
        have heqb := hb₁.symm.trans hb₂; have heqmu := hmu₁.symm.trans hmu₂
        have hb_eq : b₁ = c₁ := OrdPartition.ext (funext fun i ↦ by
          have hi := congrArg (fun p : OrdPartition M ↦ p ⟨i.1, by omega⟩) heqb
          simp only [OrdPartition.cast_apply] at hi
          rw [bConcat_apply_lt _ _ (by simp), bConcat_apply_lt _ _ (by simp)] at hi; exact hi)
        have hmu_eq : mu₁ = nu₁ := OrdPartition.ext (funext fun i ↦ by
          have hi := congrArg (fun p : OrdPartition M ↦ p ⟨i.1, by omega⟩) heqmu
          simp only [OrdPartition.cast_apply] at hi
          rw [partConcat_apply_lt _ _ _ _ _ (by simp),
            partConcat_apply_lt _ _ _ _ _ (by simp)] at hi; exact hi)
        subst hb_eq; subst hmu_eq
        have hb2_eq : b₂ = c₂ := OrdPartition.ext (funext fun i ↦ by
          have hi := congrArg (fun p : OrdPartition M ↦ p ⟨N₁ + i.1, by omega⟩) heqb
          simp only [OrdPartition.cast_apply] at hi
          rw [bConcat_apply_ge _ _ (by simp), bConcat_apply_ge _ _ (by simp)] at hi
          have hi' : b₁.lastVal + b₂ i = b₁.lastVal + c₂ i := by simpa using hi
          exact Nat.add_left_cancel hi')
        have hmu2_eq : mu₂ = nu₂ := OrdPartition.ext (funext fun i ↦ by
          have hi := congrArg (fun p : OrdPartition M ↦ p ⟨N₁ + i.1, by omega⟩) heqmu
          simp only [OrdPartition.cast_apply] at hi
          rw [partConcat_apply_ge _ _ _ _ _ (by simp),
            partConcat_apply_ge _ _ _ _ _ (by simp)] at hi
          have hi' : q * N₁ + b₁.lastVal + mu₂ i = q * N₁ + b₁.lastVal + nu₂ i := by
            simpa using hi
          exact Nat.add_left_cancel hi')
        subst hb2_eq; subst hmu2_eq; exact congrArg (N₁ :: ·) (ih hrest₂)
  exact huniq hNs' hNs

/-- Quadratic displacement vanishes for any length-`1` dominated partition. -/
theorem deltaWeight_eq_zero_of_length_one (q : ℕ) {b mu : OrdPartition 1}
    (hmu : mu ⪯ rootPart q 1 b) : deltaWeight q b mu = 0 := by
  have heq : mu = rootPart q 1 b := by
    ext i; have hi : i = 0 := Fin.ext (by omega)
    rw [hi]; simpa [OrdPartition.weight_def] using hmu.1
  rw [heq, deltaWeight_self]

/-- Lower bound `Δ_b(μ) ≥ q(N - 1) + (b_{N-1} - b_0)` for irreducible `μ ⪯ λ^{(q)}_N(b)`. -/
theorem deltaWeight_irred_ge {q N : ℕ} (hq : 1 ≤ q) (hN : 1 ≤ N) {b mu : OrdPartition N}
    (hmu : mu ⪯ rootPart q N b) (hirr : isIrreducible q b mu) :
    (q * (N - 1) + (b.lastVal - b.headVal) : ℤ) ≤ deltaWeight q b mu := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  let lam := rootPart q (M + 1) b
  let c : Fin (M + 1) → ℤ := fun j ↦ (lam j : ℤ) - (mu j : ℤ)
  let d : Fin (M + 2) → ℤ := Fin.cases 0 fun j : Fin (M + 1) ↦ (lam j : ℤ) + (mu j : ℤ)
  have hΔ : deltaWeight q b mu =
      ∑ k : Fin (M + 1), (∑ j ∈ Finset.Ici k, c j) * (d k.succ - d k.castSucc) := by
    rw [← sum_by_parts c d]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [show d j.succ = (lam j : ℤ) + (mu j : ℤ) from rfl, show d 0 = 0 from rfl]
      dsimp only [c, lam]; ring
  rw [hΔ, Fin.sum_univ_succ]
  have htot : ∑ j : Fin (M + 1), c j = 0 := by
    have hw : (lam.weight : ℤ) = (mu.weight : ℤ) := congrArg Int.ofNat hmu.1.symm
    simpa [c, OrdPartition.weight_def, Finset.sum_sub_distrib, sub_eq_zero] using hw
  have hz0 : ∑ j ∈ Finset.Ici (0 : Fin (M + 1)), c j = 0 := by
    rw [show Finset.Ici (0 : Fin (M + 1)) = Finset.univ by ext j; simp, htot]
  rw [hz0, zero_mul, zero_add]
  have hc_pos (k : Fin M) : (1 : ℤ) ≤ ∑ j ∈ Finset.Ici k.succ, c j := by
    have hnn : (0 : ℤ) ≤ ∑ j ∈ Finset.Ici k.succ, c j := by
      simp only [c, Finset.sum_sub_distrib, sub_nonneg]; exact_mod_cast hmu.2 k.succ
    have hne : ∑ j ∈ Finset.Ici k.succ, c j ≠ 0 := fun h0 ↦ by
      have hsp : ∑ j ∈ Finset.Iio k.succ, c j + ∑ j ∈ Finset.Ici k.succ, c j =
          ∑ j : Fin (M + 1), c j := by
        rw [← Finset.sum_union (Finset.disjoint_left.mpr fun j a b' ↦
          not_le_of_gt (Finset.mem_Iio.mp a) (Finset.mem_Ici.mp b'))]
        congr 1; ext j; simp [lt_or_ge]
      have hI0 : ∑ j ∈ Finset.Iio k.succ, c j = 0 := by linarith
      have hIio :
          Finset.Iio k.succ = Finset.univ.filter (fun j : Fin (M + 1) ↦ j.1 < k.succ.1) := by
        ext j; simp only [Finset.mem_Iio, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
      have hpre : ∑ j ∈ Finset.univ.filter (fun j : Fin (M + 1) ↦ j.1 < k.succ.1), (mu j : ℤ) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin (M + 1) ↦ j.1 < k.succ.1), (lam j : ℤ) := by
        rw [← hIio]; simp only [c, Finset.sum_sub_distrib, sub_eq_zero] at hI0; exact hI0.symm
      exact hirr k.succ.1 <| (hasRenewalAt_iff_prefixSum_eq hmu (by simp) k.succ.isLt).mpr
        (by exact_mod_cast hpre)
    omega
  have hterm (k : Fin M) :
      (q : ℤ) + (b k.succ : ℤ) - (b k.castSucc : ℤ) ≤
        (∑ j ∈ Finset.Ici k.succ, c j) * (d k.succ.succ - d k.succ.castSucc) := by
    have hcast : k.succ.castSucc = k.castSucc.succ := Fin.ext rfl
    have hd_eq : d k.succ.succ - d k.succ.castSucc =
        ((lam k.succ : ℤ) + (mu k.succ : ℤ)) - ((lam k.castSucc : ℤ) + (mu k.castSucc : ℤ)) := by
      rw [hcast]; simp only [d, Fin.cases_succ]
    have hmu_le := Int.ofNat_le.mpr (mu.monotone (Fin.castSucc_le_succ k))
    have hb_le := Int.ofNat_le.mpr (b.monotone (Fin.castSucc_le_succ k))
    have h1 : (q : ℤ) + (b k.succ : ℤ) - (b k.castSucc : ℤ) ≤ d k.succ.succ - d k.succ.castSucc :=
      by simp only [hd_eq, lam, rootPart_apply, Fin.val_succ, Fin.val_castSucc, Nat.cast_add,
           Nat.cast_mul, Nat.cast_one]; nlinarith
    have hnn : 0 ≤ (q : ℤ) + (b k.succ : ℤ) - (b k.castSucc : ℤ) := by omega
    exact h1.trans (le_mul_of_one_le_left (hnn.trans h1) (hc_pos k))
  have hsum : ∑ k : Fin M, ((q : ℤ) + (b k.succ : ℤ) - (b k.castSucc : ℤ)) =
      (q * (M + 1 - 1) + (b.lastVal - b.headVal) : ℤ) := by
    have hsplit : ∑ k : Fin M, ((q : ℤ) + (b k.succ : ℤ) - (b k.castSucc : ℤ)) =
        ∑ _k : Fin M, (q : ℤ) + ∑ k : Fin M, ((b k.succ : ℤ) - (b k.castSucc : ℤ)) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsplit, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      Fin.sum_univ_succ_sub_castSucc (fun j ↦ (b j : ℤ))]
    simp only [b.lastVal_of_pos (Nat.succ_pos M), b.headVal_of_pos (Nat.succ_pos M)]
    have hl : (⟨M + 1 - 1, Nat.sub_lt (Nat.succ_pos M) zero_lt_one⟩ : Fin (M + 1)) =
        Fin.last M := rfl
    rw [hl, show (⟨0, Nat.succ_pos M⟩ : Fin (M + 1)) = 0 from rfl]; simp; ring
  exact hsum.symm.le.trans (Finset.sum_le_sum fun k _ ↦ hterm k)

/-- Bound `|{μ ⪯ λ^{(q)}_N(b)}| ≤ p(q N (N - 1) / 2 + (N - 1)(b_{N-1} - b_0))`. -/
theorem card_domLE_rootPart_le (q N : ℕ) (b : OrdPartition N) :
    Fintype.card { mu : OrdPartition N // mu ⪯ rootPart q N b } ≤
      Fintype.card (Nat.Partition (q * N * (N - 1) / 2 + (N - 1) * (b.lastVal - b.headVal))) := by
  let w := (rootPart q N b).weight - N * b.headVal
  have hle_mu (mu : OrdPartition N) (hmu : mu ⪯ rootPart q N b) (i : Fin N) :
      b.headVal ≤ mu i := by
    have hN : 0 < N := Nat.zero_lt_of_lt i.isLt; have h0 := domLE_headVal_le hmu
    rw [(rootPart q N b).headVal_of_pos hN, rootPart_apply, mul_zero, zero_add] at h0
    rw [b.headVal_of_pos hN]; exact h0.trans (mu.headVal_le i)
  have hinj : Function.Injective (fun x : { mu : OrdPartition N // mu ⪯ rootPart q N b } ↦
      (⟨⟨fun i ↦ x.1 i - b.headVal, fun _ _ h ↦ Nat.sub_le_sub_right (x.1.monotone h) _⟩, by
        have hsum : ∑ i : Fin N, (x.1 i - b.headVal) + N * b.headVal = x.1.weight := by
          rw [show N * b.headVal = ∑ _i : Fin N, b.headVal by simp, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hle_mu x.1 x.2 i)
        have hwx : x.1.weight = (rootPart q N b).weight := x.2.1
        change ∑ i : Fin N, (x.1 i - b.headVal) = w; omega⟩ :
        { nu : OrdPartition N // nu.weight = w })) := by
    rintro ⟨m1, hm1⟩ ⟨m2, hm2⟩ h
    refine Subtype.ext (OrdPartition.ext (funext fun i ↦ ?_))
    have hi := congrArg (fun z : { nu : OrdPartition N // nu.weight = w } ↦ z.1 i) h
    have hi' : m1 i - b.headVal = m2 i - b.headVal := by simpa using hi
    have hm1i := hle_mu m1 hm1 i; have hm2i := hle_mu m2 hm2 i
    calc m1 i = (m1 i - b.headVal) + b.headVal := (Nat.sub_add_cancel hm1i).symm
      _ = (m2 i - b.headVal) + b.headVal := congrArg (· + b.headVal) hi'
      _ = m2 i := Nat.sub_add_cancel hm2i
  have hw_le : w ≤ q * N * (N - 1) / 2 + (N - 1) * (b.lastVal - b.headVal) := by
    rcases Nat.eq_zero_or_pos N with rfl | hN; · simp [w, OrdPartition.weight_def]
    have hroot : (rootPart q N b).weight = q * (N * (N - 1) / 2) + ∑ i : Fin N, b i := by
      simp only [OrdPartition.weight_def, rootPart_apply, Finset.sum_add_distrib,
        ← Finset.mul_sum]
      congr 2; rw [← Finset.sum_range_id N]; exact Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ i) N
    have hsub : ∑ i : Fin N, (b i - b.headVal) + N * b.headVal = ∑ i : Fin N, b i := by
      rw [show N * b.headVal = ∑ _i : Fin N, b.headVal by simp, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (b.headVal_le i)
    have hb_sum : ∑ i : Fin N, (b i - b.headVal) ≤ (N - 1) * (b.lastVal - b.headVal) := by
      obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
      rw [Fin.sum_univ_succ, b.headVal_of_pos (Nat.succ_pos M)]
      simp only [show (⟨0, Nat.succ_pos M⟩ : Fin (M + 1)) = 0 from rfl, Nat.sub_self, zero_add]
      calc ∑ i : Fin M, (b i.succ - b 0) ≤ ∑ _i : Fin M, (b.lastVal - b 0) :=
            Finset.sum_le_sum fun i _ ↦ Nat.sub_le_sub_right (b.le_lastVal i.succ) _
        _ = M * (b.lastVal - b 0) := by simp
    have hmul : q * (N * (N - 1) / 2) = q * N * (N - 1) / 2 :=
      (Nat.mul_div_assoc q (Nat.even_mul_pred_self N).two_dvd).symm.trans (by ring_nf)
    omega
  exact (Fintype.card_le_of_injective _ hinj).trans
    ((card_ordPartition_weight_le_partition N w).trans (Nat.Partition.card_partition_mono hw_le))

/-- Exponential bound on `|{μ ⪯ λ^{(q)}_N(b)}|` for `q ≥ 1` and `N ≥ 1`. -/
theorem card_domLE_rootPart_le_exp {q N : ℕ} (hq : 1 ≤ q) (hN : 1 ≤ N) (b : OrdPartition N) :
    (Fintype.card { mu : OrdPartition N // mu ⪯ rootPart q N b } : ℝ) ≤
      Real.exp (Real.pi * Real.sqrt (2 / 3) *
        ((q : ℝ) * ((N : ℝ) - 1) + ((b.lastVal : ℝ) - (b.headVal : ℝ)))) := by
  let M : ℕ := q * N * (N - 1) / 2 + (N - 1) * (b.lastVal - b.headVal)
  have hcard : (Fintype.card { mu : OrdPartition N // mu ⪯ rootPart q N b } : ℝ) ≤
      Real.exp (Real.pi * Real.sqrt (2 * (M : ℝ) / 3)) :=
    (Nat.cast_le.mpr (card_domLE_rootPart_le q N b)).trans (Nat.Partition.card_partition_le_exp M)
  refine hcard.trans (Real.exp_le_exp.mpr ?_)
  have hM_nat : M ≤ (q * (N - 1) + (b.lastVal - b.headVal)) ^ 2 := by
    obtain ⟨K, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
    have htri : (K + 1) * K ≤ 2 * K ^ 2 := by
      rcases Nat.eq_zero_or_pos K with rfl | hK <;> nlinarith
    have h1 : q * (K + 1) * K / 2 ≤ q * K ^ 2 := Nat.div_le_of_le_mul <| by
      simpa [mul_assoc, mul_left_comm] using Nat.mul_le_mul_left q htri
    have h2 : q * K ^ 2 ≤ q ^ 2 * K ^ 2 := by
      have : q ≤ q * q := Nat.le_mul_of_pos_right q hq; nlinarith
    have h3 : K * (b.lastVal - b.headVal) ≤ 2 * q * K * (b.lastVal - b.headVal) :=
      Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left K (by omega))
    have : M ≤ q ^ 2 * K ^ 2 + 2 * q * K * (b.lastVal - b.headVal) := by
      change q * (K + 1) * ((K + 1) - 1) / 2 + ((K + 1) - 1) * (b.lastVal - b.headVal) ≤ _
      simp only [Nat.add_sub_cancel]; omega
    simp only [Nat.succ_sub_one]; nlinarith
  have hM_le : (M : ℝ) ≤ ((q : ℝ) * ((N : ℝ) - 1) + ((b.lastVal : ℝ) - (b.headVal : ℝ))) ^ 2 := by
    have hcast : (M : ℝ) ≤ (((q * (N - 1) + (b.lastVal - b.headVal)) ^ 2 : ℕ) : ℝ) :=
      Nat.cast_le.mpr hM_nat
    push_cast [Nat.cast_sub hN, Nat.cast_sub b.headVal_le_lastVal] at hcast; exact hcast
  have hrhs_nn : 0 ≤ (q : ℝ) * ((N : ℝ) - 1) + ((b.lastVal : ℝ) - (b.headVal : ℝ)) := by
    have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have h2 : (b.headVal : ℝ) ≤ b.lastVal := by exact_mod_cast b.headVal_le_lastVal
    nlinarith
  rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le
  rw [show 2 * (M : ℝ) / 3 = (2 / 3) * (M : ℝ) by ring, Real.sqrt_mul (by norm_num)]
  exact mul_le_mul_of_nonneg_left
    ((Real.sqrt_le_sqrt hM_le).trans_eq (Real.sqrt_sq hrhs_nn)) (Real.sqrt_nonneg _)

end Papers.arxiv_2601_12165

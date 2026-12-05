module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shi-Qiang Chen, "On a problem of Nathanson
   related to strongly minimal asymptotic bases of order $h$", arXiv:2609.38865,
   https://arxiv.org/abs/2609.38865. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.IntegerSumset.Affine
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.Order.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Digit Block Placement, Interval Decomposition, and Subinterval Isolation

This module formalizes the combinatorial and real-to-discrete interval placement lemmas for
`arXiv:2609.38865` under standard Lean axioms:

1. **Base-`M` digit block sets and interval placement**: constructs the `i`-th base-`M` digit
   block `digitBlockSet Q M i R = R + Q M^i [0, M - 1]`, establishes exact cardinality, interval
   enclosure, and modular-sumset coverage on `[m Q, S - Q]`, and places boundedly many `Q`-shifts
   of the blocks inside prescribed target integer intervals `[u_i + K Q, v_i - K Q]` so their
   sumsets cover every admissible residue in `[u, v]`.
2. **Real-to-integer interval covering with sumset margin**: decomposes any compact real interval
   `[A, B]` strictly inside `(∑ a_i, ∑ b_i)` into `N ≤ 2 + (B - A) / c` closed intervals `U_j`
   paired with interior subintervals `V_{i,j} ⊆ \mathrm{int}[a_i, b_i]` such that scaling by any
   `X` with `X c ≥ 1` yields discrete intervals satisfying `U_j(X) + [-c X, c X] ⊆ ∑_i V_{i,j}(X)`.
3. **Block covering and interior subinterval isolation**: analyzes overlapping integer blocks
   `I_m = [b_* + m G, b_* + (m + 1) G]` intersecting `J`, bounds the number of active indices by
   `2 + #J / G`, selects a well-centered block `J_0 ⊆ K` at distance at least `2 G` from the
   endpoints of `K`, and isolates an inner subinterval `J_1 ⊆ J_0` disjoint from any `Δ`-thickening
   of the remaining block coverings while `(J \ J_0) ∩ 𝒯` stays covered.

## Main declarations

* `Papers.arxiv_2609_38865.digitBlockSet`, `digitBlockSet_def`, `mem_digitBlockSet`,
  `digitBlockSet_nonempty`, `digitBlockSet_subset_Ico`, `digitBlockSet_mod_mem`.
* `Papers.arxiv_2609_38865.lem25_base`, `lem25_placement`, `lem25`.
* `Papers.arxiv_2609_38865.lem26`.
* `Papers.arxiv_2609_38865.lem29_activeIndices`, `lem29_activeIndices_def`,
  `mem_lem29_activeIndices`, `lem29`.

## Source correspondence

Corresponds to `Chen20260930.tex`:

*  (including –):
  `digitBlockSet`, `lem25_base`, `lem25_placement`, `lem25`.
*  (including ): `lem26`.
*  (including –):
  `lem29_activeIndices`, `mem_lem29_activeIndices`, `lem29`.

## Formalization Notes

None.
-/

public section

open scoped Finset Pointwise

namespace Papers.arxiv_2609_38865

/-! ### Helper Lemmas on Finite Sums, Euclidean Division, and Intervals -/

private lemma int_ediv_bounds {w Q : ℤ} (hQ : 0 < Q) :
    Q * (w / Q) ≤ w ∧ w - (Q - 1) ≤ Q * (w / Q) := by
  have hdiv := Int.mul_ediv_add_emod w Q
  have hnn := Int.emod_nonneg w hQ.ne'
  have hlt : w % Q ≤ Q - 1 := Int.le_sub_one_of_lt (Int.emod_lt_of_pos w hQ)
  exact ⟨by linarith, by linarith⟩

private lemma int_ceil_ediv_bounds {w Q : ℤ} (hQ : 0 < Q) :
    w ≤ Q * (-((-w) / Q)) ∧ Q * (-((-w) / Q)) ≤ w + (Q - 1) := by
  have hdiv := Int.mul_ediv_add_emod (-w) Q
  have hnn := Int.emod_nonneg (-w) hQ.ne'
  have hlt : (-w) % Q ≤ Q - 1 := Int.le_sub_one_of_lt (Int.emod_lt_of_pos (-w) hQ)
  have hneg : Q * (-((-w) / Q)) = -(Q * ((-w) / Q)) := by ring
  exact ⟨by linarith, by linarith⟩

private lemma sum_mem_univ_sum : ∀ {k : ℕ} (F : Fin k → Finset ℤ) (x : Fin k → ℤ),
    (∀ i, x i ∈ F i) → (∑ i, x i) ∈ ∑ i, F i
  | 0, _, _, _ => by simp
  | k + 1, F, x, hx => by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    exact Finset.add_mem_add (sum_mem_univ_sum _ _ fun i ↦ hx i.castSucc) (hx (Fin.last k))

private lemma mem_univ_sum_iff : ∀ {k : ℕ} (F : Fin k → Finset ℤ) (z : ℤ),
    z ∈ ∑ i, F i ↔ ∃ x : Fin k → ℤ, (∀ i, x i ∈ F i) ∧ ∑ i, x i = z
  | 0, _, z => by
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Finset.mem_zero, IsEmpty.forall_iff,
      true_and]
    exact ⟨fun h ↦ ⟨fun i ↦ i.elim0, h.symm⟩, fun ⟨_, h⟩ ↦ h.symm⟩
  | k + 1, F, z => by
    rw [Fin.sum_univ_castSucc]
    refine ⟨fun hz ↦ ?_, fun ⟨x, hx, hsum⟩ ↦ ?_⟩
    · obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp hz
      obtain ⟨g, hg, rfl⟩ := (mem_univ_sum_iff _ u).mp hu
      exact ⟨Fin.snoc g v, fun i ↦ i.lastCases (by simpa using hv) (fun j ↦ by simpa using hg j),
        by simp [Fin.sum_univ_castSucc]⟩
    · rw [← hsum, Fin.sum_univ_castSucc]
      exact Finset.add_mem_add
        ((mem_univ_sum_iff _ _).mpr ⟨fun i ↦ x i.castSucc, fun i ↦ hx i.castSucc, rfl⟩)
        (hx (Fin.last k))

private lemma sum_Icc_fin_int {m : ℕ} (hm : 1 ≤ m) (a b : Fin m → ℤ) (hab : ∀ i, a i ≤ b i) :
    ∑ i : Fin m, Finset.Icc (a i) (b i) = Finset.Icc (∑ i, a i) (∑ i, b i) := by
  induction m, hm using Nat.le_induction with
  | base => rw [Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one]
  | succ k _ ih =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
      ih (fun i ↦ a i.castSucc) (fun i ↦ b i.castSucc) (fun i ↦ hab i.castSucc)]
    exact PaperLib.Finset.Icc_add_Icc_int
      (Finset.sum_le_sum fun i _ ↦ hab i.castSucc) (hab (Fin.last k))

private lemma real_Icc_add_Icc {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) :
    Set.Icc a₁ b₁ + Set.Icc a₂ b₂ = Set.Icc (a₁ + a₂) (b₁ + b₂) := by
  ext z; simp only [Set.mem_add, Set.mem_Icc]
  refine ⟨fun ⟨x, hx, y, hy, hxy⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨hlo, hhi⟩ ↦ ?_⟩
  by_cases hmid : z ≤ b₁ + a₂
  · exact ⟨z - a₂, ⟨by linarith, by linarith⟩, a₂, ⟨le_rfl, h₂⟩, by ring⟩
  · exact ⟨b₁, ⟨h₁, le_rfl⟩, z - b₁, ⟨by linarith, by linarith⟩, by ring⟩

private lemma sum_Icc_fin_real {m : ℕ} (hm : 1 ≤ m) (a b : Fin m → ℝ) (hab : ∀ i, a i ≤ b i) :
    ∑ i : Fin m, Set.Icc (a i) (b i) = Set.Icc (∑ i, a i) (∑ i, b i) := by
  induction m, hm using Nat.le_induction with
  | base => rw [Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one]
  | succ k _ ih =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
      ih (fun i ↦ a i.castSucc) (fun i ↦ b i.castSucc) (fun i ↦ hab i.castSucc)]
    exact real_Icc_add_Icc (Finset.sum_le_sum fun i _ ↦ hab i.castSucc) (hab (Fin.last k))

/-! ### Base-`M` Digit Block Sets and Placement -/

/-- The `i`-th base-`M` digit block `R + Q M^i [0, M - 1]` in `ℤ`, consisting of sums
`r + Q M^i d` with `r ∈ R` and `0 ≤ d < M`. -/
def digitBlockSet (Q M i : ℕ) (R : Finset ℤ) : Finset ℤ :=
  R + (Finset.Ico (0 : ℤ) (M : ℤ)).image (fun d ↦ (Q : ℤ) * ((M : ℤ) ^ i) * d)

/-- Definitional unfolding of `digitBlockSet`. -/
theorem digitBlockSet_def (Q M i : ℕ) (R : Finset ℤ) :
    digitBlockSet Q M i R =
      R + (Finset.Ico (0 : ℤ) (M : ℤ)).image (fun d ↦ (Q : ℤ) * ((M : ℤ) ^ i) * d) := by
  rfl

@[simp, grind =]
theorem mem_digitBlockSet {Q M i : ℕ} {R : Finset ℤ} {z : ℤ} :
    z ∈ digitBlockSet Q M i R ↔
      ∃ r ∈ R, ∃ d : ℤ, 0 ≤ d ∧ d < (M : ℤ) ∧ z = r + (Q : ℤ) * (M : ℤ) ^ i * d := by
  simp only [digitBlockSet_def, Finset.mem_add, Finset.mem_image, Finset.mem_Ico]
  exact ⟨fun ⟨r, hr, _, ⟨d, ⟨hd0, hdM⟩, rfl⟩, h⟩ ↦ ⟨r, hr, d, hd0, hdM, h.symm⟩,
    fun ⟨r, hr, d, hd0, hdM, h⟩ ↦ ⟨r, hr, _, ⟨d, ⟨hd0, hdM⟩, rfl⟩, h.symm⟩⟩

/-- When `1 ≤ M` and `R` is nonempty, `digitBlockSet Q M i R` is nonempty. -/
theorem digitBlockSet_nonempty {Q M i : ℕ} {R : Finset ℤ} (hM : 1 ≤ M) (hR : R.Nonempty) :
    (digitBlockSet Q M i R).Nonempty := by
  have hIco : (Finset.Ico (0 : ℤ) (M : ℤ)).Nonempty :=
    ⟨0, Finset.mem_Ico.mpr ⟨le_rfl, Nat.cast_pos.mpr hM⟩⟩
  exact hR.add (hIco.image _)

/-- If `R ⊆ [0, Q)`, then `digitBlockSet Q M i R ⊆ [0, Q M^(i + 1))`. -/
theorem digitBlockSet_subset_Ico {Q M i : ℕ} {R : Finset ℤ} (hR : R ⊆ Finset.Ico 0 (Q : ℤ)) :
    digitBlockSet Q M i R ⊆ Finset.Ico 0 ((Q : ℤ) * (M : ℤ) ^ (i + 1)) := by
  intro z hz
  obtain ⟨r, hr, d, hd0, hdM, rfl⟩ := mem_digitBlockSet.mp hz
  obtain ⟨hr0, hrQ⟩ := Finset.mem_Ico.mp (hR hr)
  have hpow1 : (1 : ℤ) ≤ (M : ℤ) ^ i := one_le_pow₀ (by omega)
  have hQM_nn : (0 : ℤ) ≤ (Q : ℤ) * (M : ℤ) ^ i := by positivity
  have hQ_le : (Q : ℤ) ≤ (Q : ℤ) * (M : ℤ) ^ i := by nlinarith [Nat.cast_nonneg (α := ℤ) Q]
  have hprod : (Q : ℤ) * (M : ℤ) ^ i * (d + 1) ≤ (Q : ℤ) * (M : ℤ) ^ (i + 1) := by
    rw [pow_succ, ← mul_assoc]; exact mul_le_mul_of_nonneg_left (by omega) hQM_nn
  exact Finset.mem_Ico.mpr ⟨by nlinarith, by nlinarith⟩

/-- For `1 ≤ Q` and `R ⊆ [0, Q)`, every element `z ∈ digitBlockSet Q M i R` reduces modulo `Q`
into `R`. -/
theorem digitBlockSet_mod_mem {Q M i : ℕ} {R : Finset ℤ} {z : ℤ} (hQ : 1 ≤ Q)
    (hR : R ⊆ Finset.Ico 0 (Q : ℤ)) (hz : z ∈ digitBlockSet Q M i R) :
    z % (Q : ℤ) ∈ R := by
  obtain ⟨r, hr, d, _, _, rfl⟩ := mem_digitBlockSet.mp hz
  obtain ⟨hr0, hrQ⟩ := Finset.mem_Ico.mp (hR hr)
  have hQ_pos : (0 : ℤ) < (Q : ℤ) := Nat.cast_pos.mpr hQ
  let z0 : ℤ := r + (Q : ℤ) * (M : ℤ) ^ i * d
  have hmod_nn : 0 ≤ z0 % (Q : ℤ) := Int.emod_nonneg z0 hQ_pos.ne'
  have hmod_lt : z0 % (Q : ℤ) < (Q : ℤ) := Int.emod_lt_of_pos z0 hQ_pos
  have hdvd : (Q : ℤ) ∣ z0 % (Q : ℤ) - r := by
    refine ⟨(M : ℤ) ^ i * d - z0 / (Q : ℤ), ?_⟩
    have hdiv := Int.mul_ediv_add_emod z0 (Q : ℤ); dsimp only [z0] at hdiv ⊢; linarith
  rwa [sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd hdvd (abs_lt.mpr ⟨by omega, by omega⟩))]

private lemma nat_base_sum (M : ℕ) (hM : 2 ≤ M) :
    ∀ (k v : ℕ), ∑ i : Fin k, ((v / M ^ i.val) % M) * M ^ i.val = v % (M ^ k)
  | 0, v => by simp [Nat.mod_one]
  | k + 1, v => by
    have hM_pos : 0 < M := Nat.lt_of_lt_of_le Nat.zero_lt_two hM
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
    rw [nat_base_sum M hM k v]
    let q := v / M ^ k; let r := v % M ^ k
    have hv_eq : v = (q / M) * M ^ (k + 1) + ((q % M) * M ^ k + r) := by
      have h1 := Nat.div_add_mod v (M ^ k); have h2 := Nat.div_add_mod q M
      calc v = (M ^ k) * (M * (q / M) + q % M) + r := by dsimp only [q, r] at h1 h2 ⊢; rw [h2, h1]
        _ = (q / M) * M ^ (k + 1) + ((q % M) * M ^ k + r) := by rw [pow_succ]; ring
    have hrem_lt : (q % M) * M ^ k + r < M ^ (k + 1) := by
      have hr_lt : r < M ^ k := Nat.mod_lt v (pow_pos hM_pos k)
      have hq_lt : q % M + 1 ≤ M := Nat.succ_le_of_lt (Nat.mod_lt q hM_pos)
      calc (q % M) * M ^ k + r < (q % M + 1) * M ^ k := by linarith
        _ ≤ M * M ^ k := Nat.mul_le_mul_right (M ^ k) hq_lt
        _ = M ^ (k + 1) := by rw [pow_succ]; ring
    have hmod : v % M ^ (k + 1) = (q % M) * M ^ k + r := by
      rw [hv_eq, Nat.add_comm ((q / M) * M ^ (k + 1)), Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt hrem_lt]
    dsimp only [q, r] at hmod; omega

private lemma geom_sum_fin_int (M : ℤ) :
    ∀ m : ℕ, (M - 1) * (∑ i : Fin m, M ^ i.val) = M ^ m - 1
  | 0 => by simp
  | k + 1 => by
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
    rw [mul_add, geom_sum_fin_int M k, pow_succ]; ring

/-- Base-`M` digit block representation, interval enclosure, and cardinality formula:
for `m ≥ 2`, `M ≥ 2`, `Q ≥ 1`, and nonempty residue sets `R i ⊆ [0, Q)`, putting
`Ω = (∑ i, R i) mod Q`, `S = Q M^m`, and `F i = R i + Q M^i [0, M - 1]`, every integer in
`[m Q, S - Q]` whose residue mod `Q` belongs to `Ω` lies in `∑ i, F i`, the sumset `∑ i, F i`
is contained in `[0, S + (m - 1) Q]`, and `#(F i) = M * #(R i)`. -/
theorem lem25_base {m M Q : ℕ} (hm : 2 ≤ m) (hM : 2 ≤ M) (hQ : 1 ≤ Q)
    {R : Fin m → Finset ℤ} (hR_ne : ∀ i, (R i).Nonempty)
    (hR_sub : ∀ i, R i ⊆ Finset.Ico 0 (Q : ℤ)) :
    let Ω : Finset (ZMod Q) := (∑ i : Fin m, R i).image (Int.cast : ℤ → ZMod Q)
    let S : ℕ := Q * M ^ m
    let F : Fin m → Finset ℤ := fun i ↦ digitBlockSet Q M i.val (R i)
    (∀ n ∈ Finset.Icc ((m : ℤ) * (Q : ℤ)) ((S : ℤ) - (Q : ℤ)), (n : ZMod Q) ∈ Ω →
      n ∈ ∑ i : Fin m, F i) ∧
    (∑ i : Fin m, F i ⊆ Finset.Icc 0 ((S : ℤ) + ((m : ℤ) - 1) * (Q : ℤ))) ∧
    (∀ i : Fin m, #(F i) = M * #(R i)) := by
  intro Ω S F
  have hm_pos : (0 : ℤ) < (m : ℤ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_two hm)
  have hM1 : 1 ≤ M := Nat.le_trans (by decide : 1 ≤ 2) hM
  have hQ_pos : (0 : ℤ) < (Q : ℤ) := Nat.cast_pos.mpr hQ
  refine ⟨?_, ?_, ?_⟩
  · intro n hn hΩ
    obtain ⟨hn_lo, hn_hi⟩ := Finset.mem_Icc.mp hn
    obtain ⟨s, hs_mem, hs_eq⟩ := Finset.mem_image.mp hΩ
    obtain ⟨r, hr_mem, rfl⟩ := (mem_univ_sum_iff R s).mp hs_mem
    have hr_bds : ∀ i : Fin m, 0 ≤ r i ∧ r i ≤ (Q : ℤ) - 1 := fun i ↦ by
      obtain ⟨h0, hlt⟩ := Finset.mem_Ico.mp (hR_sub i (hr_mem i)); exact ⟨h0, by omega⟩
    have hsum_nn : 0 ≤ ∑ i : Fin m, r i := Finset.sum_nonneg fun i _ ↦ (hr_bds i).1
    have hsum_ub : ∑ i : Fin m, r i ≤ (m : ℤ) * ((Q : ℤ) - 1) :=
      (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ (hr_bds i).2).trans_eq
        (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
    have hdvd : (Q : ℤ) ∣ n - ∑ i : Fin m, r i :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub (∑ i : Fin m, r i) n Q).mp hs_eq
    let v_int : ℤ := (n - ∑ i : Fin m, r i) / (Q : ℤ)
    have hv_mul : (Q : ℤ) * v_int = n - ∑ i : Fin m, r i := Int.mul_ediv_cancel' hdvd
    have hv_nn : 0 ≤ v_int := Int.ediv_nonneg (by linarith) hQ_pos.le
    have hv_lt : v_int < (M : ℤ) ^ m := by
      have hS_cast : (S : ℤ) = (Q : ℤ) * (M : ℤ) ^ m := by simp [S]
      exact lt_of_mul_lt_mul_left (by linarith : (Q : ℤ) * v_int < (Q : ℤ) * (M : ℤ) ^ m) hQ_pos.le
    let v : ℕ := v_int.toNat
    have hv_cast : (v : ℤ) = v_int := Int.toNat_of_nonneg hv_nn
    have hv_nat_lt : v < M ^ m :=
      Int.ofNat_lt.mp (by simpa [hv_cast] using hv_lt : (v : ℤ) < ((M ^ m : ℕ) : ℤ))
    let d : Fin m → ℕ := fun i ↦ (v / M ^ i.val) % M
    have hd_sum : ∑ i : Fin m, d i * M ^ i.val = v := by
      simpa [d, Nat.mod_eq_of_lt hv_nat_lt] using nat_base_sum M hM m v
    let x : Fin m → ℤ := fun i ↦ r i + (Q : ℤ) * (M : ℤ) ^ i.val * (d i : ℤ)
    have hx_mem : ∀ i : Fin m, x i ∈ F i := fun i ↦
      mem_digitBlockSet.mpr ⟨r i, hr_mem i, (d i : ℤ), Nat.cast_nonneg _,
        by exact_mod_cast Nat.mod_lt _ (Nat.lt_of_lt_of_le Nat.zero_lt_two hM), rfl⟩
    have hd_sum_int : ∑ i : Fin m, (M : ℤ) ^ i.val * (d i : ℤ) = v_int := by
      rw [← hv_cast, ← hd_sum, Nat.cast_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by push_cast; ring
    have hx_sum : ∑ i : Fin m, x i = n := by
      have hsplit : ∑ i : Fin m, x i =
          (∑ i : Fin m, r i) + (Q : ℤ) * ∑ i : Fin m, (M : ℤ) ^ i.val * (d i : ℤ) := by
        simp only [x, Finset.sum_add_distrib, Finset.mul_sum]
        exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by ring)
      rw [hsplit, hd_sum_int, hv_mul]; ring
    exact hx_sum ▸ sum_mem_univ_sum F x hx_mem
  · have hF_ne : ∀ i : Fin m, (F i).Nonempty := fun i ↦ digitBlockSet_nonempty hM1 (hR_ne i)
    have hF_min_nn : ∀ i : Fin m, 0 ≤ (F i).min' (hF_ne i) := fun i ↦
      (Finset.mem_Ico.mp (digitBlockSet_subset_Ico (hR_sub i) (Finset.min'_mem (F i) (hF_ne i)))).1
    have hF_max_ub : ∀ i : Fin m,
        (F i).max' (hF_ne i) ≤ ((Q : ℤ) - 1) + (Q : ℤ) * ((M : ℤ) - 1) * (M : ℤ) ^ i.val := by
      intro i
      obtain ⟨r, hr, d, _, hdM, hmax_eq⟩ := mem_digitBlockSet.mp (Finset.max'_mem (F i) (hF_ne i))
      have hrQ : r ≤ (Q : ℤ) - 1 := by have := (Finset.mem_Ico.mp (hR_sub i hr)).2; omega
      have hmul : (Q : ℤ) * (M : ℤ) ^ i.val * d ≤ (Q : ℤ) * (M : ℤ) ^ i.val * ((M : ℤ) - 1) :=
        mul_le_mul_of_nonneg_left (by omega) (by positivity)
      linarith
    intro z hz
    obtain ⟨x, hx_mem, rfl⟩ := (mem_univ_sum_iff F z).mp hz
    have hlo : 0 ≤ ∑ i : Fin m, x i := Finset.sum_nonneg fun i _ ↦
      le_trans (hF_min_nn i) (Finset.min'_le (F i) (x i) (hx_mem i))
    have h1 : ∑ i : Fin m, x i ≤
        ∑ i : Fin m, (((Q : ℤ) - 1) + (Q : ℤ) * ((M : ℤ) - 1) * (M : ℤ) ^ i.val) :=
      Finset.sum_le_sum fun i _ ↦ le_trans (Finset.le_max' (F i) (x i) (hx_mem i)) (hF_max_ub i)
    have h2 : ∑ i : Fin m, (((Q : ℤ) - 1) + (Q : ℤ) * ((M : ℤ) - 1) * (M : ℤ) ^ i.val) =
        (m : ℤ) * ((Q : ℤ) - 1) + (Q : ℤ) * ((M : ℤ) ^ m - 1) := by
      rw [Finset.sum_add_distrib, ← geom_sum_fin_int (M : ℤ) m]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
      exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by ring)
    have hS_cast : (S : ℤ) = (Q : ℤ) * (M : ℤ) ^ m := by simp [S]
    exact Finset.mem_Icc.mpr ⟨hlo, by linarith⟩
  · intro i
    let D : Finset ℤ := Finset.Ico 0 (M : ℤ)
    let φ : ℤ × ℤ → ℤ := fun p ↦ p.1 + (Q : ℤ) * (M : ℤ) ^ i.val * p.2
    have hF_eq : F i = ((R i) ×ˢ D).image φ := by
      ext z; simp only [F, mem_digitBlockSet, Finset.mem_image, Finset.mem_product, D,
        Finset.mem_Ico, Prod.exists, φ]
      exact ⟨fun ⟨r, hr, d, hd0, hdM, h⟩ ↦ ⟨r, d, ⟨hr, hd0, hdM⟩, h.symm⟩,
        fun ⟨r, d, ⟨hr, hd0, hdM⟩, h⟩ ↦ ⟨r, hr, d, hd0, hdM, h.symm⟩⟩
    have hinj : Set.InjOn φ (((R i ×ˢ D : Finset (ℤ × ℤ)) : Set (ℤ × ℤ))) := by
      rintro ⟨r₁, d₁⟩ h₁ ⟨r₂, d₂⟩ h₂ heq
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, D, Finset.mem_Ico] at h₁ h₂
      dsimp only [φ] at heq
      obtain ⟨hr₁0, hr₁Q⟩ := Finset.mem_Ico.mp (hR_sub i h₁.1)
      obtain ⟨hr₂0, hr₂Q⟩ := Finset.mem_Ico.mp (hR_sub i h₂.1)
      have hdvd : (Q : ℤ) ∣ r₁ - r₂ := ⟨(M : ℤ) ^ i.val * (d₂ - d₁), by linarith⟩
      have hr_eq : r₁ = r₂ :=
        sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd hdvd (abs_lt.mpr ⟨by omega, by omega⟩))
      subst hr_eq
      have hQM_pos : (0 : ℤ) < (Q : ℤ) * (M : ℤ) ^ i.val :=
        mul_pos hQ_pos (pow_pos (Nat.cast_pos.mpr hM1) i.val)
      have hd_eq : d₁ = d₂ := sub_eq_zero.mp
        ((mul_eq_zero.mp (by linarith : (Q : ℤ) * (M : ℤ) ^ i.val * (d₁ - d₂) = 0)).resolve_left
          hQM_pos.ne')
      subst hd_eq; rfl
    rw [hF_eq, Finset.card_image_of_injOn hinj, Finset.card_product]
    have hcardD : #D = M := by simp [D]
    rw [hcardD, mul_comm]

private lemma cover_chain_Icc : ∀ {N : ℕ} (hN : 1 ≤ N) (lo hi : Fin N → ℤ),
    (∀ k : ℕ, (hk : k + 1 < N) → lo ⟨k + 1, hk⟩ ≤ hi ⟨k, Nat.lt_of_succ_lt hk⟩) →
    ∀ {n : ℤ}, lo ⟨0, hN⟩ ≤ n → n ≤ hi ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ →
    ∃ ν : Fin N, n ∈ Finset.Icc (lo ν) (hi ν) := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base => intro lo hi _ n hlo hhi; exact ⟨⟨0, Nat.zero_lt_one⟩, Finset.mem_Icc.mpr ⟨hlo, hhi⟩⟩
  | succ k hk ih =>
    intro lo hi hstep n hlo hhi
    let ih_hi := hi ⟨k - 1, Nat.lt_succ_of_lt (Nat.sub_lt hk Nat.zero_lt_one)⟩
    by_cases hn_last : n ≤ ih_hi
    · obtain ⟨ν, hν⟩ := ih (fun i ↦ lo i.castSucc) (fun i ↦ hi i.castSucc)
        (fun j hj ↦ hstep j (Nat.lt_succ_of_lt hj)) hlo hn_last
      exact ⟨ν.castSucc, hν⟩
    · push Not at hn_last
      have hstep_k : lo ⟨k, Nat.lt_succ_self k⟩ ≤ ih_hi := by
        have h := hstep (k - 1) (by omega)
        have heq1 : (⟨k - 1 + 1, by omega⟩ : Fin (k + 1)) = ⟨k, Nat.lt_succ_self k⟩ :=
          Fin.ext (Nat.sub_add_cancel hk)
        rwa [heq1] at h
      exact ⟨⟨k, Nat.lt_succ_self k⟩, Finset.mem_Icc.mpr ⟨by omega, by simpa using hhi⟩⟩

private lemma lem25_scale_bounds {m Q : ℕ} (hm : 2 ≤ m) (hQ : 1 ≤ Q) {X ζ η : ℝ}
    (hX : 0 < X) (hζ_pos : 0 < ζ) (hη_pos : 0 < η)
    (hη_le1 : η ≤ ζ / ((2 : ℝ) ^ (m + 3) * ((m : ℝ) + 7))) (hQ_le : (Q : ℝ) ≤ η * X) :
    let M : ℕ := ⌊(ζ * X / (Q : ℝ)) ^ (1 / (m : ℝ))⌋₊; let S : ℕ := Q * M ^ m
    2 ≤ M ∧ ((1 / 2 : ℝ) * (ζ * X / (Q : ℝ)) ^ (1 / (m : ℝ)) ≤ (M : ℝ) ∧
      (M : ℝ) ≤ (ζ * X / (Q : ℝ)) ^ (1 / (m : ℝ))) ∧
    (S : ℝ) ≤ ζ * X ∧ ζ * X / (2 : ℝ) ^ m ≤ (S : ℝ) ∧ 8 * (m + 7) * Q ≤ S := by
  intro M S
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_two hm)
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  have hratio_ge : (2 : ℝ) ^ (m + 3) * ((m : ℝ) + 7) ≤ ζ * X / (Q : ℝ) := by
    have hden_pos : (0 : ℝ) < (2 : ℝ) ^ (m + 3) * ((m : ℝ) + 7) := by positivity
    have h1 := (le_div_iff₀' hη_pos).mpr ((le_div_iff₀ hden_pos).mp hη_le1)
    have h2 : ζ / η = (ζ * X) / (η * X) := (mul_div_mul_right ζ η hX.ne').symm
    linarith [div_le_div_of_nonneg_left (mul_nonneg hζ_pos.le hX.le) hQ_pos hQ_le]
  let α : ℝ := (ζ * X / (Q : ℝ)) ^ (1 / (m : ℝ))
  have hα_nn : 0 ≤ α := Real.rpow_nonneg (by positivity) _
  have h2_le_α : (2 : ℝ) ≤ α := by
    have hf : (1 : ℝ) ≤ (2 : ℝ) ^ 3 * ((m : ℝ) + 7) := by
      have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m; linarith
    have h2m_le : (2 : ℝ) ^ m ≤ ζ * X / (Q : ℝ) := by
      calc (2 : ℝ) ^ m = (2 : ℝ) ^ m * 1 := (mul_one _).symm
        _ ≤ (2 : ℝ) ^ m * ((2 : ℝ) ^ 3 * ((m : ℝ) + 7)) :=
          mul_le_mul_of_nonneg_left hf (by positivity)
        _ = (2 : ℝ) ^ (m + 3) * ((m : ℝ) + 7) := by rw [pow_add]; ring
        _ ≤ ζ * X / (Q : ℝ) := hratio_ge
    have hr := Real.rpow_le_rpow (by positivity) h2m_le (by positivity : (0 : ℝ) ≤ 1 / (m : ℝ))
    have hl : ((2 : ℝ) ^ m) ^ (1 / (m : ℝ)) = 2 := by
      rw [← Real.rpow_natCast 2 m, ← Real.rpow_mul (by norm_num),
        mul_one_div_cancel hm_pos.ne', Real.rpow_one]
    rwa [hl] at hr
  have hM2 : 2 ≤ M := (Nat.le_floor_iff hα_nn).mpr (by exact_mod_cast h2_le_α)
  have hM_le : (M : ℝ) ≤ α := Nat.floor_le hα_nn
  have hhalf_M : (1 / 2 : ℝ) * α ≤ (M : ℝ) := by
    have hM2_r : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM2
    linarith [Nat.lt_floor_add_one α]
  have hα_pow : α ^ m = ζ * X / (Q : ℝ) := by
    rw [← Real.rpow_natCast α m, ← Real.rpow_mul (by positivity),
      one_div_mul_cancel hm_pos.ne', Real.rpow_one]
  have hS_cast : (S : ℝ) = (Q : ℝ) * (M : ℝ) ^ m := by simp [S]
  have hS_ub : (S : ℝ) ≤ ζ * X := by
    have hmul := mul_le_mul_of_nonneg_left
      (hα_pow ▸ pow_le_pow_left₀ (Nat.cast_nonneg M) hM_le m) hQ_pos.le
    rwa [← hS_cast, mul_div_cancel₀ _ hQ_pos.ne'] at hmul
  have hS_lb : ζ * X / (2 : ℝ) ^ m ≤ (S : ℝ) := by
    have hpow := pow_le_pow_left₀ (mul_nonneg (by norm_num) hα_nn) hhalf_M m
    rw [mul_pow, one_div_pow, hα_pow] at hpow
    have hmul := mul_le_mul_of_nonneg_left hpow hQ_pos.le; rw [← hS_cast] at hmul
    exact (by field_simp : ζ * X / (2 : ℝ) ^ m =
      (Q : ℝ) * (1 / (2 : ℝ) ^ m * (ζ * X / (Q : ℝ)))).trans_le hmul
  have hS_8m7 : 8 * (m + 7) * Q ≤ S := by
    have hq := (le_div_iff₀ hQ_pos).mp hratio_ge
    have h1 : (8 : ℝ) * ((m : ℝ) + 7) * (Q : ℝ) ≤ ζ * X / (2 : ℝ) ^ m :=
      (le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)).mpr
        ((by rw [pow_add]; ring : (8 : ℝ) * ((m : ℝ) + 7) * (Q : ℝ) * (2 : ℝ) ^ m =
          (2 : ℝ) ^ (m + 3) * ((m : ℝ) + 7) * (Q : ℝ)).trans_le hq)
    have hreal : ((8 * (m + 7) * Q : ℕ) : ℝ) ≤ (S : ℝ) :=
      (by push_cast; ring : ((8 * (m + 7) * Q : ℕ) : ℝ) =
        (8 : ℝ) * ((m : ℝ) + 7) * (Q : ℝ)).trans_le (le_trans h1 hS_lb)
    exact_mod_cast hreal
  exact ⟨hM2, ⟨hhalf_M, hM_le⟩, hS_ub, hS_lb, hS_8m7⟩

private lemma lem25_window_cover {m Q S : ℕ} (hm : 2 ≤ m) (hQ : 1 ≤ Q)
    (hS_8m7 : 8 * (m + 7) * Q ≤ S) {C X ζ : ℝ} (hC : 0 < C) (hX : 0 < X) (hζ_pos : 0 < ζ)
    (hS_lb : ζ * X / (2 : ℝ) ^ m ≤ (S : ℝ))
    {A_tot B_tot u v : ℤ} (hAB_tot : A_tot ≤ B_tot) (huv : u ≤ v)
    (hU_card : (#(Finset.Icc u v) : ℝ) ≤ C * X)
    (hQA_le_u : (Q : ℤ) * A_tot + (m : ℤ) * (Q : ℤ) ≤ u)
    (hQB_ge_v : v ≤ (Q : ℤ) * B_tot + (S : ℤ) - (Q : ℤ)) :
    ∃ (N : ℕ) (z_seq : Fin N → ℤ), 1 ≤ N ∧ N ≤ 3 + ⌊3 * (2 : ℝ) ^ (m + 1) * C / ζ⌋₊ ∧
      (∀ ν : Fin N, z_seq ν ∈ Finset.Icc A_tot B_tot) ∧
      (∀ n ∈ Finset.Icc u v, ∃ ν : Fin N,
        n ∈ Finset.Icc ((Q : ℤ) * z_seq ν + (m : ℤ) * (Q : ℤ))
          ((Q : ℤ) * z_seq ν + (S : ℤ) - (Q : ℤ))) := by
  have hQ_pos_int : (0 : ℤ) < (Q : ℤ) := Nat.cast_pos.mpr hQ
  have hQ_pos_real : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  have hm_int : (2 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  have hS_int_ge : 8 * ((m : ℤ) + 7) * (Q : ℤ) ≤ (S : ℤ) := by exact_mod_cast hS_8m7
  let Λ : ℤ := (S : ℤ) - ((m : ℤ) + 1) * (Q : ℤ)
  have h2Λ_ge_S : (S : ℤ) ≤ 2 * Λ := by dsimp only [Λ]; nlinarith
  have hΛ_ge_6Q : 6 * (Q : ℤ) ≤ Λ := by dsimp only [Λ]; nlinarith
  let g_int : ℤ := Λ / (2 * (Q : ℤ))
  obtain ⟨h2Qg_le_Λ, h2Qg_lb⟩ := int_ediv_bounds (by positivity : 0 < 2 * (Q : ℤ)) (w := Λ)
  have hΛ_lt_3Qg : Λ < 3 * (Q : ℤ) * g_int := by dsimp only [g_int]; linarith
  have hg_ge3 : 3 ≤ g_int := by
    have hmul : 2 * (Q : ℤ) * 2 < 2 * (Q : ℤ) * g_int := by dsimp only [g_int]; nlinarith
    have := lt_of_mul_lt_mul_left hmul (by positivity); omega
  let S_u := (Finset.Icc A_tot B_tot).filter (fun z ↦ u ≤ (Q : ℤ) * z + (S : ℤ) - (Q : ℤ))
  let S_v := (Finset.Icc A_tot B_tot).filter (fun z ↦ v ≤ (Q : ℤ) * z + (S : ℤ) - (Q : ℤ))
  have hB_in_Sv : B_tot ∈ S_v :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hAB_tot, le_rfl⟩, hQB_ge_v⟩
  have hSv_sub_Su : S_v ⊆ S_u := fun z hz ↦
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1, le_trans huv (Finset.mem_filter.mp hz).2⟩
  have hSu_ne : S_u.Nonempty := ⟨B_tot, hSv_sub_Su hB_in_Sv⟩
  have hSv_ne : S_v.Nonempty := ⟨B_tot, hB_in_Sv⟩
  let z_minus : ℤ := S_u.min' hSu_ne; let z_plus : ℤ := S_v.min' hSv_ne
  have hz_le : z_minus ≤ z_plus :=
    Finset.min'_le S_u z_plus (hSv_sub_Su (Finset.min'_mem S_v hSv_ne))
  obtain ⟨hz_m_Icc, _⟩ := Finset.mem_filter.mp (Finset.min'_mem S_u hSu_ne)
  obtain ⟨hz_p_Icc, hv_le_zplus⟩ := Finset.mem_filter.mp (Finset.min'_mem S_v hSv_ne)
  have hzminus_lo_u : (Q : ℤ) * z_minus + (m : ℤ) * (Q : ℤ) ≤ u := by
    by_cases hAeq : z_minus = A_tot
    · rwa [hAeq]
    · have hprev : z_minus - 1 ∈ Finset.Icc A_tot B_tot :=
        Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hz_m_Icc).1; omega,
          by have := (Finset.mem_Icc.mp hz_m_Icc).2; omega⟩
      have hlt_u : (Q : ℤ) * (z_minus - 1) + (S : ℤ) - (Q : ℤ) < u := by
        by_contra hge; push Not at hge
        have := Finset.min'_le S_u (z_minus - 1) (Finset.mem_filter.mpr ⟨hprev, hge⟩); omega
      dsimp only [Λ] at hΛ_ge_6Q; linarith
  have hQdiff_z : (Q : ℤ) * (z_plus - z_minus) ≤ (v - u) + (Q : ℤ) := by
    by_cases hzeq : z_plus = z_minus
    · rw [hzeq, sub_self, mul_zero]; omega
    · have hprev : z_plus - 1 ∈ Finset.Icc A_tot B_tot :=
        Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hz_m_Icc).1; omega,
          by have := (Finset.mem_Icc.mp hz_p_Icc).2; omega⟩
      have hlt_v : (Q : ℤ) * (z_plus - 1) + (S : ℤ) - (Q : ℤ) < v := by
        by_contra hge; push Not at hge
        have := Finset.min'_le S_v (z_plus - 1) (Finset.mem_filter.mpr ⟨hprev, hge⟩); omega
      linarith [(Finset.mem_filter.mp (Finset.min'_mem S_u hSu_ne)).2]
  let dz : ℕ := (z_plus - z_minus).toNat; let g : ℕ := g_int.toNat
  have hdz_cast : (dz : ℤ) = z_plus - z_minus := Int.toNat_of_nonneg (by omega)
  have hg_cast : (g : ℤ) = g_int := Int.toNat_of_nonneg (by omega)
  have hg_nat_ge3 : 3 ≤ g := by omega
  let N : ℕ := 1 + (dz + g - 1) / g
  have hN_ge1 : 1 ≤ N := Nat.le_add_right 1 _
  let z_seq : Fin N → ℤ := fun ν ↦ min (z_minus + (ν.val : ℤ) * (g : ℤ)) z_plus
  have hz_seq_Icc : ∀ ν : Fin N, z_seq ν ∈ Finset.Icc A_tot B_tot := fun ν ↦ by
    have hnn : 0 ≤ (ν.val : ℤ) * (g : ℤ) := by positivity
    exact Finset.mem_Icc.mpr
      ⟨le_trans (Finset.mem_Icc.mp hz_m_Icc).1 (le_min (by linarith) hz_le),
        le_trans (min_le_right _ _) (Finset.mem_Icc.mp hz_p_Icc).2⟩
  have hbound_nn : 0 ≤ 3 * (2 : ℝ) ^ (m + 1) * C / ζ :=
    div_nonneg (mul_nonneg (by positivity) hC.le) hζ_pos.le
  have hN_ub : N ≤ 3 + ⌊3 * (2 : ℝ) ^ (m + 1) * C / ζ⌋₊ := by
    by_cases hN3 : N ≤ 3
    · omega
    · push Not at hN3
      have hN_le_div : N ≤ 2 + dz / g := by
        have hstep := (Nat.div_le_div_right (by omega : dz + g - 1 ≤ dz + g)).trans_eq
          (Nat.add_div_right dz (by omega))
        dsimp only [N]; omega
      have hQdz_le : (Q : ℤ) * (dz : ℤ) ≤ (#(Finset.Icc u v) : ℤ) + (Q : ℤ) - 1 := by
        rw [hdz_cast, Int.card_Icc_of_le u v (by omega)]; linarith
      have hg_pos_r : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr (by omega)
      have hQg_pos : (0 : ℝ) < (Q : ℝ) * (g : ℝ) := mul_pos hQ_pos_real hg_pos_r
      have h3 : (Q : ℝ) * (dz : ℝ) ≤ (#(Finset.Icc u v) : ℝ) + (Q : ℝ) := by
        have hcast : (((Q : ℤ) * (dz : ℤ) : ℤ) : ℝ) ≤
            (((#(Finset.Icc u v) : ℤ) + (Q : ℤ) - 1 : ℤ) : ℝ) := by exact_mod_cast hQdz_le
        push_cast at hcast; linarith
      have h4 : (Q : ℝ) / ((Q : ℝ) * (g : ℝ)) < 1 := by
        rw [div_mul_eq_div_div, div_self hQ_pos_real.ne']
        have hg3 : (3 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg_nat_ge3
        exact (div_lt_one (by linarith)).mpr (by linarith)
      have hΛ_real : ζ * X / (2 : ℝ) ^ (m + 1) ≤ (Λ : ℝ) := by
        have h2Λ_r : (S : ℝ) ≤ 2 * (Λ : ℝ) := by exact_mod_cast h2Λ_ge_S
        linarith [(by rw [pow_succ]; ring : ζ * X / (2 : ℝ) ^ (m + 1) = (ζ * X / (2 : ℝ) ^ m) / 2)]
      have hQg_low : ζ * X / (3 * (2 : ℝ) ^ (m + 1)) < (Q : ℝ) * (g : ℝ) := by
        have hlt_int : Λ < 3 * (Q : ℤ) * (g : ℤ) := by rwa [hg_cast]
        have hlt : (Λ : ℝ) < 3 * (Q : ℝ) * (g : ℝ) := by exact_mod_cast hlt_int
        linarith [(by ring : ζ * X / (3 * (2 : ℝ) ^ (m + 1)) = (ζ * X / (2 : ℝ) ^ (m + 1)) / 3)]
      have hU_Qg : (#(Finset.Icc u v) : ℝ) / ((Q : ℝ) * (g : ℝ)) ≤
          3 * (2 : ℝ) ^ (m + 1) * C / ζ :=
        (le_trans (div_le_div_of_nonneg_right hU_card hQg_pos.le)
          (div_le_div_of_nonneg_left (by positivity) (by positivity) hQg_low.le)).trans_eq
          (by field_simp)
      have hdiv_real : ((dz / g : ℕ) : ℝ) < 1 + 3 * (2 : ℝ) ^ (m + 1) * C / ζ := by
        calc ((dz / g : ℕ) : ℝ) ≤ ((Q : ℝ) * (dz : ℝ)) / ((Q : ℝ) * (g : ℝ)) :=
              Nat.cast_div_le.trans_eq (by field_simp)
          _ ≤ ((#(Finset.Icc u v) : ℝ) + (Q : ℝ)) / ((Q : ℝ) * (g : ℝ)) :=
              div_le_div_of_nonneg_right h3 hQg_pos.le
          _ = (#(Finset.Icc u v) : ℝ) / ((Q : ℝ) * (g : ℝ)) +
                (Q : ℝ) / ((Q : ℝ) * (g : ℝ)) := add_div _ _ _
          _ < 1 + 3 * (2 : ℝ) ^ (m + 1) * C / ζ := by linarith
      have hN3_le : ((N - 3 : ℕ) : ℝ) ≤ 3 * (2 : ℝ) ^ (m + 1) * C / ζ := by
        rw [Nat.cast_sub hN3.le]
        have : (N : ℝ) ≤ 2 + ((dz / g : ℕ) : ℝ) := by exact_mod_cast hN_le_div
        linarith
      have := (Nat.le_floor_iff hbound_nn).mpr hN3_le; omega
  refine ⟨N, z_seq, hN_ge1, hN_ub, hz_seq_Icc, fun n hn ↦ ?_⟩
  obtain ⟨hn_u, hn_v⟩ := Finset.mem_Icc.mp hn
  let lo : Fin N → ℤ := fun ν ↦ (Q : ℤ) * z_seq ν + (m : ℤ) * (Q : ℤ)
  let hi : Fin N → ℤ := fun ν ↦ (Q : ℤ) * z_seq ν + (S : ℤ) - (Q : ℤ)
  have hz0 : z_seq ⟨0, hN_ge1⟩ = z_minus := by simp [z_seq, hz_le]
  have hz_last : z_seq ⟨N - 1, Nat.sub_lt hN_ge1 Nat.zero_lt_one⟩ = z_plus := by
    dsimp only [z_seq]; refine min_eq_right ?_
    have hmul_ge : dz ≤ ((dz + g - 1) / g) * g := by
      by_cases hdz0 : dz = 0
      · simp [hdz0]
      · have hmod := Nat.div_add_mod (dz + g - 1) g
        have hlt : (dz + g - 1) % g < g := Nat.mod_lt _ (by omega)
        have : dz + g - 1 < ((dz + g - 1) / g + 1) * g := by
          rw [add_mul, one_mul, mul_comm ((dz + g - 1) / g) g]; omega
        rw [add_mul, one_mul] at this; omega
    have hN1_eq : N - 1 = (dz + g - 1) / g := by dsimp only [N]; omega
    have hmul_int : (dz : ℤ) ≤ ((N - 1 : ℕ) : ℤ) * (g : ℤ) := by rw [hN1_eq]; exact_mod_cast hmul_ge
    rw [hdz_cast] at hmul_int; linarith
  have hstep : ∀ k : ℕ, (hk : k + 1 < N) → lo ⟨k + 1, hk⟩ ≤ hi ⟨k, Nat.lt_of_succ_lt hk⟩ := by
    intro k hk
    have hz_diff : z_seq ⟨k + 1, hk⟩ - z_seq ⟨k, Nat.lt_of_succ_lt hk⟩ ≤ (g : ℤ) := by
      dsimp only [z_seq]
      rw [(by push_cast; ring : z_minus + ((k + 1 : ℕ) : ℤ) * (g : ℤ) =
        (z_minus + (k : ℤ) * (g : ℤ)) + (g : ℤ))]
      by_cases hmin : z_minus + (k : ℤ) * (g : ℤ) ≤ z_plus
      · rw [min_eq_left hmin]; linarith [min_le_left (z_minus + (k : ℤ) * (g : ℤ) + (g : ℤ)) z_plus]
      · rw [min_eq_right (le_of_not_ge hmin), min_eq_right (by omega)]; omega
    have h1 : (Q : ℤ) * (z_seq ⟨k + 1, hk⟩ - z_seq ⟨k, Nat.lt_of_succ_lt hk⟩) ≤
        (Q : ℤ) * g_int := by rw [← hg_cast]; exact mul_le_mul_of_nonneg_left hz_diff hQ_pos_int.le
    have hQg_nn : 0 ≤ (Q : ℤ) * g_int := by nlinarith [hg_ge3]
    dsimp only [lo, hi]; dsimp only [g_int, Λ] at h2Qg_le_Λ h1 hQg_nn; linarith
  exact cover_chain_Icc hN_ge1 lo hi hstep
    (by dsimp only [lo]; rw [hz0]; exact le_trans hzminus_lo_u hn_u)
    (by dsimp only [hi]; rw [hz_last]; exact le_trans hn_v hv_le_zplus)

/-- Placement part of the base-`M` digit block lemma: under the interval length and sumset-margin
hypotheses on `V_i = [u_v i, v_v i]` and `U = [u, v]`, setting `M = ⌊(ζ * X / Q)^(1 / m)⌋₊` yields
`M ≥ 2`, `(1 / 2) (ζ * X / Q)^(1 / m) ≤ M ≤ (ζ * X / Q)^(1 / m)`, and at most
`3 + ⌊3 * 2^(m + 1) * C / ζ⌋₊` shift vectors `b ν` placing `F i + {b ν i * Q}` inside
`[u_v i + K Q, v_v i - K Q]` while covering `{n ∈ U : n mod Q ∈ Ω}`. -/
theorem lem25_placement {m Q K : ℕ} (hm : 2 ≤ m) (hQ : 1 ≤ Q)
    {R : Fin m → Finset ℤ} (hR_ne : ∀ i, (R i).Nonempty) (hR_sub : ∀ i, R i ⊆ Finset.Ico 0 (Q : ℤ))
    {c C X ζ η : ℝ} (hc : 0 < c) (hC : 0 < C) (hX : 0 < X) {u_v v_v : Fin m → ℤ} {u v : ℤ}
    (hV_card : ∀ i : Fin m, c * X ≤ (#(Finset.Icc (u_v i) (v_v i)) : ℝ))
    (hU_card : (#(Finset.Icc u v) : ℝ) ≤ C * X)
    (hUV_sum : Finset.Icc u v + Finset.Icc ⌈-c * X⌉ ⌊c * X⌋ ⊆
      ∑ i : Fin m, Finset.Icc (u_v i) (v_v i))
    (hζ_pos : 0 < ζ) (hζ_le : ζ ≤ c / 8) (hη_pos : 0 < η)
    (hη_le : η ≤ min (ζ / ((2 : ℝ) ^ (m + 3) * ((m : ℝ) + 7)))
      (c / (8 * ((m : ℝ) * (K : ℝ) + 4 * (m : ℝ) + 10)))) (hQ_le : (Q : ℝ) ≤ η * X) :
    let M : ℕ := ⌊(ζ * X / (Q : ℝ)) ^ (1 / (m : ℝ))⌋₊
    let Ω : Finset (ZMod Q) := (∑ i : Fin m, R i).image (Int.cast : ℤ → ZMod Q)
    let F : Fin m → Finset ℤ := fun i ↦ digitBlockSet Q M i.val (R i)
    2 ≤ M ∧ ((1 / 2 : ℝ) * (ζ * X / (Q : ℝ)) ^ (1 / (m : ℝ)) ≤ (M : ℝ) ∧
      (M : ℝ) ≤ (ζ * X / (Q : ℝ)) ^ (1 / (m : ℝ))) ∧
    ∃ (N : ℕ) (b : Fin N → Fin m → ℤ), 1 ≤ N ∧ N ≤ 3 + ⌊3 * (2 : ℝ) ^ (m + 1) * C / ζ⌋₊ ∧
      (∀ ν : Fin N, ∀ i : Fin m, F i + {b ν i * (Q : ℤ)} ⊆
        Finset.Icc (u_v i + (K : ℤ) * (Q : ℤ)) (v_v i - (K : ℤ) * (Q : ℤ))) ∧
      (∀ n ∈ Finset.Icc u v, (n : ZMod Q) ∈ Ω →
        ∃ ν : Fin N, n ∈ ∑ i : Fin m, (F i + {b ν i * (Q : ℤ)})) ∧
      (∀ i : Fin m,
        #((Finset.univ : Finset (Fin N)).biUnion (fun ν ↦ F i + {b ν i * (Q : ℤ)})) ≤
          N * M * #(R i)) := by
  intro M Ω F
  have hm1 : 1 ≤ m := Nat.le_trans (by decide : 1 ≤ 2) hm
  have hQ_pos_int : (0 : ℤ) < (Q : ℤ) := Nat.cast_pos.mpr hQ
  obtain ⟨hη_le1, hη_le2⟩ := le_min_iff.mp hη_le
  obtain ⟨hM_ge2, hM_bds, hS_ub, hS_lb, hS_8m7⟩ :=
    lem25_scale_bounds hm hQ hX hζ_pos hη_pos hη_le1 hQ_le
  obtain ⟨hbase_cov, hbase_sub, hbase_card⟩ := lem25_base hm hM_ge2 hQ hR_ne hR_sub
  let S : ℕ := Q * M ^ m; change (S : ℝ) ≤ ζ * X at hS_ub
  have hQ_cX_bound : (8 * ((m : ℝ) * (K : ℝ) + 4 * (m : ℝ) + 10)) * (Q : ℝ) ≤ c * X := by
    have hden2_pos : (0 : ℝ) < 8 * ((m : ℝ) * (K : ℝ) + 4 * (m : ℝ) + 10) := by positivity
    exact (mul_le_mul_of_nonneg_left
      (le_trans hQ_le (mul_le_mul_of_nonneg_right hη_le2 hX.le)) hden2_pos.le).trans_eq
      (by field_simp)
  have hM1 : 1 ≤ M := Nat.le_trans (by decide : 1 ≤ 2) hM_ge2
  have hF_ne : ∀ i : Fin m, (F i).Nonempty := fun i ↦ digitBlockSet_nonempty hM1 (hR_ne i)
  let f_min : Fin m → ℤ := fun i ↦ (F i).min' (hF_ne i)
  let f_max : Fin m → ℤ := fun i ↦ (F i).max' (hF_ne i)
  have hf_min_nn : ∀ i : Fin m, 0 ≤ f_min i := fun i ↦
    (Finset.mem_Ico.mp (digitBlockSet_subset_Ico (hR_sub i) (Finset.min'_mem (F i) (hF_ne i)))).1
  have hf_max_lt_S : ∀ i : Fin m, f_max i < (S : ℤ) := fun i ↦ by
    have hlt := (Finset.mem_Ico.mp
      (digitBlockSet_subset_Ico (hR_sub i) (Finset.max'_mem (F i) (hF_ne i)))).2
    have hpow : (M : ℤ) ^ (i.val + 1) ≤ (M : ℤ) ^ m :=
      pow_le_pow_right₀ (by exact_mod_cast hM1) i.is_lt
    have hS_cast : (S : ℤ) = (Q : ℤ) * (M : ℤ) ^ m := by simp [S]
    exact lt_of_lt_of_le hlt (hS_cast ▸ mul_le_mul_of_nonneg_left hpow hQ_pos_int.le)
  let A_i : Fin m → ℤ := fun i ↦ -((-(u_v i + (K : ℤ) * (Q : ℤ) - f_min i)) / (Q : ℤ))
  let B_plus : Fin m → ℤ := fun i ↦ (v_v i - (K : ℤ) * (Q : ℤ) - f_max i) / (Q : ℤ)
  have hA_i_bds : ∀ i : Fin m, u_v i + (K : ℤ) * (Q : ℤ) - f_min i ≤ (Q : ℤ) * A_i i ∧
      (Q : ℤ) * A_i i ≤ u_v i + (K : ℤ) * (Q : ℤ) - f_min i + ((Q : ℤ) - 1) :=
    fun i ↦ int_ceil_ediv_bounds hQ_pos_int
  have hB_p_bds : ∀ i : Fin m, (Q : ℤ) * B_plus i ≤ v_v i - (K : ℤ) * (Q : ℤ) - f_max i ∧
      v_v i - (K : ℤ) * (Q : ℤ) - f_max i - ((Q : ℤ) - 1) ≤ (Q : ℤ) * B_plus i :=
    fun i ↦ int_ediv_bounds hQ_pos_int
  have hu_le_v_v : ∀ i : Fin m, u_v i ≤ v_v i := fun i ↦
    Finset.nonempty_Icc.mp (Finset.card_pos.mp
      (Nat.cast_pos.mp (lt_of_lt_of_le (mul_pos hc hX) (hV_card i))))
  have hAB_i_le : ∀ i : Fin m, A_i i ≤ B_plus i := by
    intro i
    have hcard_r : (#(Finset.Icc (u_v i) (v_v i)) : ℝ) = (v_v i : ℝ) + 1 - (u_v i : ℝ) := by
      exact_mod_cast Int.card_Icc_of_le (u_v i) (v_v i) (Int.le_add_one (hu_le_v_v i))
    have hf_diff : f_max i - f_min i ≤ (S : ℤ) - 1 := by
      have := hf_min_nn i; have := hf_max_lt_S i; omega
    have hQdiff_int : (v_v i - u_v i) - (S : ℤ) - (2 * (K : ℤ) + 2) * (Q : ℤ) + 3 ≤
        (Q : ℤ) * (B_plus i - A_i i) := by linarith [(hA_i_bds i).2, (hB_p_bds i).2]
    have h2K2_Q : (2 * (K : ℝ) + 2) * (Q : ℝ) ≤ (c / 8) * X := by
      have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hK0 : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
      have hcoeff : 8 * (2 * (K : ℝ) + 2) ≤ 8 * ((m : ℝ) * (K : ℝ) + 4 * (m : ℝ) + 10) := by
        nlinarith
      linarith [mul_le_mul_of_nonneg_right hcoeff (Nat.cast_nonneg (α := ℝ) Q)]
    have hQdiff_r_pos : (0 : ℝ) < (((Q : ℤ) * (B_plus i - A_i i) : ℤ) : ℝ) := by
      have hcast : (((v_v i - u_v i) - (S : ℤ) - (2 * (K : ℤ) + 2) * (Q : ℤ) + 3 : ℤ) : ℝ) ≤
          (((Q : ℤ) * (B_plus i - A_i i) : ℤ) : ℝ) := by exact_mod_cast hQdiff_int
      push_cast at hcast ⊢
      linarith [hV_card i, mul_pos hc hX, (by nlinarith : (S : ℝ) ≤ (c / 8) * X)]
    have := pos_of_mul_pos_right (Int.cast_pos.mp hQdiff_r_pos) hQ_pos_int.le; omega
  have hshift_sub : ∀ (i : Fin m) (bi : ℤ), bi ∈ Finset.Icc (A_i i) (B_plus i) →
      F i + {bi * (Q : ℤ)} ⊆
        Finset.Icc (u_v i + (K : ℤ) * (Q : ℤ)) (v_v i - (K : ℤ) * (Q : ℤ)) := by
    intro i bi hbi y hy
    obtain ⟨hbi_lo, hbi_hi⟩ := Finset.mem_Icc.mp hbi
    obtain ⟨x, hx, _, hsing, rfl⟩ := Finset.mem_add.mp hy
    rw [Finset.mem_singleton.mp hsing]
    have hx_lo := Finset.min'_le (F i) x hx; have hx_hi := Finset.le_max' (F i) x hx
    exact Finset.mem_Icc.mpr ⟨by nlinarith [(hA_i_bds i).1], by nlinarith [(hB_p_bds i).1]⟩
  have hbiUnion_card : ∀ (N : ℕ) (b : Fin N → Fin m → ℤ) (i : Fin m),
      #((Finset.univ : Finset (Fin N)).biUnion (fun ν ↦ F i + {b ν i * (Q : ℤ)})) ≤
        N * M * #(R i) := fun N b i ↦ by
    calc #((Finset.univ : Finset (Fin N)).biUnion (fun ν ↦ F i + {b ν i * (Q : ℤ)}))
        ≤ ∑ ν : Fin N, #(F i + {b ν i * (Q : ℤ)}) := Finset.card_biUnion_le
      _ = ∑ _ν : Fin N, (M * #(R i)) := Finset.sum_congr rfl fun ν _ ↦ by
        have heq : F i + {b ν i * (Q : ℤ)} = (F i).image (· + b ν i * (Q : ℤ)) := by
          ext z; simp only [Finset.mem_add, Finset.mem_singleton, Finset.mem_image, exists_eq_left]
        rw [heq, Finset.card_image_of_injective _ (fun _ _ h ↦ by omega), hbase_card i]
      _ = N * M * #(R i) := by simp [Nat.mul_assoc]
  refine ⟨hM_ge2, hM_bds, ?_⟩
  by_cases huv : u ≤ v
  · let B : Fin m → Finset ℤ := fun i ↦ Finset.Icc (A_i i) (B_plus i)
    let A_tot : ℤ := ∑ i : Fin m, A_i i; let B_tot : ℤ := ∑ i : Fin m, B_plus i
    have hAB_tot : A_tot ≤ B_tot := Finset.sum_le_sum fun i _ ↦ hAB_i_le i
    have hB_sum := sum_Icc_fin_int hm1 A_i B_plus hAB_i_le
    have hV_sum := sum_Icc_fin_int hm1 u_v v_v hu_le_v_v
    have hceil_neg : ⌈-c * X⌉ = -⌊c * X⌋ := by rw [neg_mul, Int.ceil_neg]
    have hfl_nn : 0 ≤ ⌊c * X⌋ := Int.floor_nonneg.mpr (mul_pos hc hX).le
    have hsum_u_le : ∑ i : Fin m, u_v i ≤ u - ⌊c * X⌋ := by
      have hmem := hUV_sum (Finset.add_mem_add (Finset.mem_Icc.mpr ⟨le_rfl, huv⟩)
        (by rw [hceil_neg, Finset.mem_Icc]; omega : -⌊c * X⌋ ∈ Finset.Icc ⌈-c * X⌉ ⌊c * X⌋))
      rw [hV_sum, Finset.mem_Icc] at hmem; linarith
    have hsum_v_ge : v + ⌊c * X⌋ ≤ ∑ i : Fin m, v_v i := by
      have hmem := hUV_sum (Finset.add_mem_add (Finset.mem_Icc.mpr ⟨huv, le_rfl⟩)
        (by rw [hceil_neg, Finset.mem_Icc]; omega : ⌊c * X⌋ ∈ Finset.Icc ⌈-c * X⌉ ⌊c * X⌋))
      rw [hV_sum, Finset.mem_Icc] at hmem; linarith
    have hmK_le_floor : ((m : ℤ) * (K : ℤ) + 2 * (m : ℤ)) * (Q : ℤ) ≤ ⌊c * X⌋ := by
      refine Int.le_floor.mpr ?_; push_cast
      have hcoeff : (m : ℝ) * (K : ℝ) + 2 * (m : ℝ) ≤
          8 * ((m : ℝ) * (K : ℝ) + 4 * (m : ℝ) + 10) := by
        have : (0 : ℝ) ≤ (m : ℝ) * (K : ℝ) := by positivity
        have : (0 : ℝ) ≤ (m : ℝ) := by positivity
        linarith
      linarith [mul_le_mul_of_nonneg_right hcoeff (Nat.cast_nonneg (α := ℝ) Q)]
    have hQA_le_u : (Q : ℤ) * A_tot + (m : ℤ) * (Q : ℤ) ≤ u := by
      have hsumA : (Q : ℤ) * A_tot ≤
          (∑ i : Fin m, u_v i) + ((m : ℤ) * (K : ℤ) + (m : ℤ)) * (Q : ℤ) := by
        calc (Q : ℤ) * A_tot = ∑ i : Fin m, (Q : ℤ) * A_i i := by simp [A_tot, Finset.mul_sum]
          _ ≤ ∑ i : Fin m, (u_v i + ((K : ℤ) + 1) * (Q : ℤ)) :=
              Finset.sum_le_sum fun i _ ↦ by linarith [(hA_i_bds i).2, hf_min_nn i]
          _ = (∑ i : Fin m, u_v i) + ((m : ℤ) * (K : ℤ) + (m : ℤ)) * (Q : ℤ) := by
              rw [Finset.sum_add_distrib]
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      linarith
    have hf_max_sum_ub : ∑ i : Fin m, f_max i ≤ (S : ℤ) + ((m : ℤ) - 1) * (Q : ℤ) :=
      (Finset.mem_Icc.mp
        (hbase_sub (sum_mem_univ_sum F f_max fun i ↦ Finset.max'_mem (F i) (hF_ne i)))).2
    have hQB_ge_v : v ≤ (Q : ℤ) * B_tot + (S : ℤ) - (Q : ℤ) := by
      have hsumB : (∑ i : Fin m, v_v i) - ((m : ℤ) * (K : ℤ) + (m : ℤ)) * (Q : ℤ) -
          (∑ i : Fin m, f_max i) ≤ (Q : ℤ) * B_tot := by
        calc (∑ i : Fin m, v_v i) - ((m : ℤ) * (K : ℤ) + (m : ℤ)) * (Q : ℤ) -
              (∑ i : Fin m, f_max i)
            = ∑ i : Fin m, (v_v i - ((K : ℤ) + 1) * (Q : ℤ) - f_max i) := by
              simp only [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib,
                Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
          _ ≤ ∑ i : Fin m, (Q : ℤ) * B_plus i :=
              Finset.sum_le_sum fun i _ ↦ by linarith [(hB_p_bds i).2]
          _ = (Q : ℤ) * B_tot := by simp [B_tot, Finset.mul_sum]
      linarith
    obtain ⟨N, z_seq, hN_ge1, hN_ub, hz_seq_Icc, hz_cov⟩ :=
      lem25_window_cover hm hQ hS_8m7 hC hX hζ_pos hS_lb hAB_tot huv hU_card hQA_le_u hQB_ge_v
    have hb_ex : ∀ ν : Fin N, ∃ bν : Fin m → ℤ,
        (∀ i : Fin m, bν i ∈ B i) ∧ ∑ i : Fin m, bν i = z_seq ν := fun ν ↦
      (mem_univ_sum_iff B (z_seq ν)).mp (hB_sum.symm ▸ hz_seq_Icc ν)
    choose b hb_mem hb_sum using hb_ex
    refine ⟨N, b, hN_ge1, hN_ub, fun ν i ↦ hshift_sub i (b ν i) (hb_mem ν i), ?_,
      fun i ↦ hbiUnion_card N b i⟩
    intro n hn hΩ
    obtain ⟨ν, hν⟩ := hz_cov n hn; obtain ⟨hn_lo, hn_hi⟩ := Finset.mem_Icc.mp hν
    let n' : ℤ := n - (Q : ℤ) * z_seq ν
    have hn'_Icc : n' ∈ Finset.Icc ((m : ℤ) * (Q : ℤ)) ((S : ℤ) - (Q : ℤ)) :=
      Finset.mem_Icc.mpr ⟨by dsimp only [n']; linarith, by dsimp only [n']; linarith⟩
    have hn'_mod : (n' : ZMod Q) ∈ Ω := by
      have hcast_eq : (n' : ZMod Q) = (n : ZMod Q) := by dsimp only [n']; push_cast; simp
      rwa [hcast_eq]
    obtain ⟨x, hx_mem, hx_sum⟩ := (mem_univ_sum_iff F n').mp (hbase_cov n' hn'_Icc hn'_mod)
    let y : Fin m → ℤ := fun i ↦ x i + b ν i * (Q : ℤ)
    have hy_sum : ∑ i : Fin m, y i = n := by
      calc ∑ i : Fin m, y i = (∑ i : Fin m, x i) + (∑ i : Fin m, b ν i) * (Q : ℤ) := by
            simp only [y, Finset.sum_add_distrib, Finset.sum_mul]
        _ = n' + z_seq ν * (Q : ℤ) := by rw [hx_sum, hb_sum ν]
        _ = n := by dsimp only [n']; ring
    exact ⟨ν, hy_sum ▸ sum_mem_univ_sum _ y fun i ↦
      Finset.add_mem_add (hx_mem i) (Finset.mem_singleton_self _)⟩
  · refine ⟨1, fun _ ↦ A_i, le_rfl, by omega,
      fun _ i ↦ hshift_sub i (A_i i) (Finset.mem_Icc.mpr ⟨le_rfl, hAB_i_le i⟩), ?_,
      fun i ↦ hbiUnion_card 1 _ i⟩
    intro n hn; rw [Finset.Icc_eq_empty huv] at hn; exact False.elim (Finset.notMem_empty n hn)

/-- Combined base-`M` digit block representation and interval placement theorem:
with `M = ⌊(ζ * X / Q)^(1 / m)⌋₊` and `S = Q * M^m`, both the base representation formulas
on `[m Q, S - Q]` and the shifted placement covering of `U = [u, v]` inside
`[u_v i + K Q, v_v i - K Q]` hold simultaneously. -/
theorem lem25 {m Q K : ℕ} (hm : 2 ≤ m) (hQ : 1 ≤ Q)
    {R : Fin m → Finset ℤ} (hR_ne : ∀ i, (R i).Nonempty) (hR_sub : ∀ i, R i ⊆ Finset.Ico 0 (Q : ℤ))
    {c C X ζ η : ℝ} (hc : 0 < c) (hC : 0 < C) (hX : 0 < X) {u_v v_v : Fin m → ℤ} {u v : ℤ}
    (hV_card : ∀ i : Fin m, c * X ≤ (#(Finset.Icc (u_v i) (v_v i)) : ℝ))
    (hU_card : (#(Finset.Icc u v) : ℝ) ≤ C * X)
    (hUV_sum : Finset.Icc u v + Finset.Icc ⌈-c * X⌉ ⌊c * X⌋ ⊆
      ∑ i : Fin m, Finset.Icc (u_v i) (v_v i))
    (hζ_pos : 0 < ζ) (hζ_le : ζ ≤ c / 8) (hη_pos : 0 < η)
    (hη_le : η ≤ min (ζ / ((2 : ℝ) ^ (m + 3) * ((m : ℝ) + 7)))
      (c / (8 * ((m : ℝ) * (K : ℝ) + 4 * (m : ℝ) + 10)))) (hQ_le : (Q : ℝ) ≤ η * X) :
    let M : ℕ := ⌊(ζ * X / (Q : ℝ)) ^ (1 / (m : ℝ))⌋₊; let S : ℕ := Q * M ^ m
    let Ω : Finset (ZMod Q) := (∑ i : Fin m, R i).image (Int.cast : ℤ → ZMod Q)
    let F : Fin m → Finset ℤ := fun i ↦ digitBlockSet Q M i.val (R i)
    2 ≤ M ∧ ((1 / 2 : ℝ) * (ζ * X / (Q : ℝ)) ^ (1 / (m : ℝ)) ≤ (M : ℝ) ∧
      (M : ℝ) ≤ (ζ * X / (Q : ℝ)) ^ (1 / (m : ℝ))) ∧
    (∀ n ∈ Finset.Icc ((m : ℤ) * (Q : ℤ)) ((S : ℤ) - (Q : ℤ)), (n : ZMod Q) ∈ Ω →
      n ∈ ∑ i : Fin m, F i) ∧
    (∑ i : Fin m, F i ⊆ Finset.Icc 0 ((S : ℤ) + ((m : ℤ) - 1) * (Q : ℤ))) ∧
    (∀ i : Fin m, #(F i) = M * #(R i)) ∧
    ∃ (N : ℕ) (b : Fin N → Fin m → ℤ), 1 ≤ N ∧ N ≤ 3 + ⌊3 * (2 : ℝ) ^ (m + 1) * C / ζ⌋₊ ∧
      (∀ ν : Fin N, ∀ i : Fin m, F i + {b ν i * (Q : ℤ)} ⊆
        Finset.Icc (u_v i + (K : ℤ) * (Q : ℤ)) (v_v i - (K : ℤ) * (Q : ℤ))) ∧
      (∀ n ∈ Finset.Icc u v, (n : ZMod Q) ∈ Ω →
        ∃ ν : Fin N, n ∈ ∑ i : Fin m, (F i + {b ν i * (Q : ℤ)})) ∧
      (∀ i : Fin m,
        #((Finset.univ : Finset (Fin N)).biUnion (fun ν ↦ F i + {b ν i * (Q : ℤ)})) ≤
          N * M * #(R i)) := by
  intro M S Ω F
  obtain ⟨hM2, hM_bounds, hplace⟩ := lem25_placement hm hQ hR_ne hR_sub hc hC hX hV_card hU_card
    hUV_sum hζ_pos hζ_le hη_pos hη_le hQ_le
  obtain ⟨hb1, hb2, hb3⟩ := lem25_base hm hM2 hQ hR_ne hR_sub
  exact ⟨hM2, hM_bounds, hb1, hb2, hb3, hplace⟩

/-! ### Real-to-Integer Interval Decomposition with Sumset Margin -/

private lemma real_grid_cover {A B c : ℝ} (hAB : A ≤ B) (hc0 : 0 < c) :
    ∃ (N : ℕ) (t : Fin N → ℝ), 1 ≤ N ∧ (N : ℝ) ≤ 2 + (B - A) / c ∧
      (∀ j : Fin N, t j ∈ Set.Icc A B) ∧
      (∀ y ∈ Set.Icc A B, ∃ j : Fin N, y ∈ Set.Ioo (t j - c) (t j + c)) := by
  by_cases hAB_eq : A = B
  · refine ⟨1, fun _ ↦ A, le_rfl, by rw [hAB_eq, sub_self, zero_div]; norm_num,
      fun _ ↦ ⟨le_rfl, hAB⟩, fun y ⟨hyA, hyB⟩ ↦ ?_⟩
    have hy : y = A := le_antisymm (hyB.trans_eq hAB_eq.symm) hyA
    exact ⟨⟨0, Nat.zero_lt_one⟩, by linarith, by linarith⟩
  · have hBA_pos : 0 < B - A := sub_pos.mpr (lt_of_le_of_ne hAB hAB_eq)
    let K : ℕ := ⌈(B - A) / c⌉₊
    have hdiv_pos : 0 < (B - A) / c := div_pos hBA_pos hc0
    have hK_pos_r : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (Nat.ceil_pos.mpr hdiv_pos)
    have hle_K : (B - A) / c ≤ (K : ℝ) := Nat.le_ceil _
    have hK_lt : (K : ℝ) < (B - A) / c + 1 := Nat.ceil_lt_add_one hdiv_pos.le
    let N : ℕ := K + 1
    let t : Fin N → ℝ := fun j ↦ A + ((j.val : ℝ) / (K : ℝ)) * (B - A)
    have hN_ub : (N : ℝ) ≤ 2 + (B - A) / c := by
      have hN_cast : (N : ℝ) = (K : ℝ) + 1 := by push_cast [N]; ring
      linarith
    refine ⟨N, t, by omega, hN_ub, fun j ↦ ?_, fun y ⟨hyA, hyB⟩ ↦ ?_⟩
    · have hj_le : (j.val : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp j.is_lt
      have h0 : 0 ≤ ((j.val : ℝ) / (K : ℝ)) * (B - A) := by positivity
      have h1 : ((j.val : ℝ) / (K : ℝ)) * (B - A) ≤ B - A := by
        nlinarith [(div_le_one hK_pos_r).mpr hj_le]
      exact ⟨by dsimp only [t]; linarith, by dsimp only [t]; linarith⟩
    · let s : ℝ := ((y - A) / (B - A)) * (K : ℝ)
      have hs_nn : 0 ≤ s := by dsimp only [s]; have := sub_nonneg.mpr hyA; positivity
      have hs_le_K : s ≤ (K : ℝ) := by
        dsimp only [s]; nlinarith [(div_le_one hBA_pos).mpr (by linarith : y - A ≤ B - A)]
      let k : ℕ := ⌊s⌋₊
      have hk_le_K : k ≤ K := by exact_mod_cast le_trans (Nat.floor_le hs_nn) hs_le_K
      let j : Fin N := ⟨k, Nat.lt_succ_of_le hk_le_K⟩
      have hy_eq : y = A + (s / (K : ℝ)) * (B - A) := by dsimp only [s]; field_simp; ring
      have hsub1 : y - t j = ((s - (k : ℝ)) / (K : ℝ)) * (B - A) := by
        dsimp only [t, j]; rw [hy_eq]; ring
      have hdiff_nn : 0 ≤ y - t j := by
        rw [hsub1]
        exact mul_nonneg (div_nonneg (sub_nonneg.mpr (Nat.floor_le hs_nn)) hK_pos_r.le) hBA_pos.le
      have hstep_le : (B - A) / (K : ℝ) ≤ c :=
        (div_le_iff₀ hK_pos_r).mpr (by linarith [(div_le_iff₀ hc0).mp hle_K])
      have hdiff_lt : y - t j < c := by
        have hsub2 : y - t j = (s - (k : ℝ)) * ((B - A) / (K : ℝ)) := by rw [hsub1]; ring
        rw [hsub2]
        have hs_lt : s - (k : ℝ) < 1 := by linarith [Nat.lt_floor_add_one s]
        calc (s - (k : ℝ)) * ((B - A) / (K : ℝ))
            < 1 * ((B - A) / (K : ℝ)) := mul_lt_mul_of_pos_right hs_lt (div_pos hBA_pos hK_pos_r)
          _ ≤ c := by linarith
      exact ⟨j, by linarith, by linarith⟩

/-- Real-to-integer interval covering and sumset-margin decomposition:
for `2 ≤ m`, nonempty open-interior real intervals `[a i, b i]` (`a i < b i`),
`∑ i, a i < A ≤ B < ∑ i, b i`, and `0 < c ≤ d * w / (8 * D)`, there exist `N ≤ 2 + (B - A) / c`
closed intervals `U_j = [uL j, uR j]` and `V_{i,j} = [vL i j, vR i j]` such that the interiors of
`U_j` cover `[A, B]`, each `V_{i,j}` lies in `interior [a i, b i]`, each `U_j` lies in
`interior (∑ i, V_{i,j})`, and for every `X` with `1 ≤ X * c`, the scaled integer intervals
`U_X j` and `V_X i j` cover `[⌈X * A⌉, ⌊X * B⌋]` and satisfy `#(V_X i j) ≥ c * X`,
`#(U_X j) ≤ (3 * c) * X`, and `U_X j + [⌈-c * X⌉, ⌊c * X⌋] ⊆ ∑ i, V_X i j`. -/
theorem lem26 {m : ℕ} (hm2 : 2 ≤ m) {a b : Fin m → ℝ} (hab : ∀ i, a i < b i)
    {A B c : ℝ} (hA : ∑ i, a i < A) (hAB : A ≤ B) (hB : B < ∑ i, b i) (hc0 : 0 < c)
    (hcd : c ≤ min (A - ∑ i, a i) ((∑ i, b i) - B) *
      Finset.univ.inf' ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hm2⟩, Finset.mem_univ _⟩
        (fun i ↦ b i - a i) /
      (8 * ∑ i, (b i - a i))) :
    ∃ (N : ℕ) (uL uR : Fin N → ℝ) (vL vR : Fin m → Fin N → ℝ),
      1 ≤ N ∧ (N : ℝ) ≤ 2 + (B - A) / c ∧
      (∀ j, uL j ≤ uR j) ∧ (∀ i j, vL i j ≤ vR i j) ∧
      Set.Icc A B ⊆ ⋃ j : Fin N, interior (Set.Icc (uL j) (uR j)) ∧
      (∀ i j, Set.Icc (vL i j) (vR i j) ⊆ interior (Set.Icc (a i) (b i))) ∧
      (∀ j, Set.Icc (uL j) (uR j) ⊆ interior (∑ i : Fin m, Set.Icc (vL i j) (vR i j))) ∧
      ∀ X : ℝ, 1 ≤ X * c →
        let U_X : Fin N → Finset ℤ := fun j ↦ Finset.Icc ⌈X * uL j⌉ ⌊X * uR j⌋
        let V_X : Fin m → Fin N → Finset ℤ := fun i j ↦ Finset.Icc ⌈X * vL i j⌉ ⌊X * vR i j⌋
        Finset.Icc ⌈X * A⌉ ⌊X * B⌋ ⊆ Finset.univ.biUnion U_X ∧
        (∀ i j, c * X ≤ (#(V_X i j) : ℝ)) ∧
        (∀ j, (#(U_X j) : ℝ) ≤ (3 * c) * X) ∧
        (∀ j, U_X j + Finset.Icc ⌈-c * X⌉ ⌊c * X⌋ ⊆ ∑ i : Fin m, V_X i j) := by
  have hm1 : 1 ≤ m := Nat.le_trans (by decide : 1 ≤ 2) hm2
  let i0 : Fin m := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hm2⟩
  let h_univ_ne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨i0, Finset.mem_univ i0⟩
  let D : ℝ := ∑ i : Fin m, (b i - a i)
  let w : ℝ := Finset.univ.inf' h_univ_ne (fun i ↦ b i - a i)
  let d : ℝ := min (A - ∑ i, a i) ((∑ i, b i) - B)
  have hD_pos : 0 < D := Finset.sum_pos (fun i _ ↦ sub_pos.mpr (hab i)) h_univ_ne
  have hw_le : ∀ i : Fin m, w ≤ b i - a i :=
    fun i ↦ Finset.inf'_le (fun k ↦ b k - a k) (Finset.mem_univ i)
  have hd_pos : 0 < d := lt_min (sub_pos.mpr hA) (sub_pos.mpr hB)
  have h8c_le : 8 * c ≤ d * w / D :=
    (le_div_iff₀ hD_pos).mpr (by linarith [(le_div_iff₀ (by positivity : 0 < 8 * D)).mp hcd])
  obtain ⟨N, t, hN1, hN_ub, ht_mem, ht_cov⟩ := real_grid_cover hAB hc0
  let lam : ℝ → ℝ := fun y ↦ (y - ∑ i, a i) / D
  let x : Fin m → ℝ → ℝ := fun i y ↦ a i + lam y * (b i - a i)
  have hx_sum : ∀ y : ℝ, ∑ i : Fin m, x i y = y := fun y ↦ by
    simp only [x, Finset.sum_add_distrib, ← Finset.mul_sum, lam, D]
    rw [div_mul_cancel₀ _ hD_pos.ne']; ring
  have hx_margin : ∀ (j : Fin N) (i : Fin m),
      8 * c ≤ x i (t j) - a i ∧ 8 * c ≤ b i - x i (t j) := by
    intro j i; obtain ⟨htA, htB⟩ := ht_mem j
    have hd_lo : d ≤ A - ∑ k, a k := min_le_left _ _
    have hd_hi : d ≤ (∑ k, b k) - B := min_le_right _ _
    have hlam_lo : d / D ≤ lam (t j) := div_le_div_of_nonneg_right (by linarith) hD_pos.le
    have hlam_hi : d / D ≤ 1 - lam (t j) := by
      have h1mlam : 1 - lam (t j) = ((∑ k, b k) - t j) / D := by
        dsimp only [lam]; rw [one_sub_div hD_pos.ne']
        dsimp only [D]; rw [Finset.sum_sub_distrib]; ring
      rw [h1mlam]; exact div_le_div_of_nonneg_right (by linarith) hD_pos.le
    have hbi_nn : 0 ≤ b i - a i := (sub_pos.mpr (hab i)).le
    have hdw_lo : d * w / D ≤ (d / D) * (b i - a i) := by
      rw [mul_div_right_comm]; exact mul_le_mul_of_nonneg_left (hw_le i) (div_pos hd_pos hD_pos).le
    have hx_sub1 : x i (t j) - a i = lam (t j) * (b i - a i) := by dsimp only [x]; ring
    have hx_sub2 : b i - x i (t j) = (1 - lam (t j)) * (b i - a i) := by dsimp only [x]; ring
    exact ⟨hx_sub1 ▸ le_trans h8c_le (le_trans hdw_lo (mul_le_mul_of_nonneg_right hlam_lo hbi_nn)),
      hx_sub2 ▸ le_trans h8c_le (le_trans hdw_lo (mul_le_mul_of_nonneg_right hlam_hi hbi_nn))⟩
  let uL : Fin N → ℝ := fun j ↦ t j - c; let uR : Fin N → ℝ := fun j ↦ t j + c
  let vL : Fin m → Fin N → ℝ := fun i j ↦ x i (t j) - 4 * c
  let vR : Fin m → Fin N → ℝ := fun i j ↦ x i (t j) + 4 * c
  have huL_le_uR : ∀ j : Fin N, uL j ≤ uR j := fun j ↦ by dsimp only [uL, uR]; linarith
  have hvL_le_vR : ∀ (i : Fin m) (j : Fin N), vL i j ≤ vR i j :=
    fun i j ↦ by dsimp only [vL, vR]; linarith
  have hvL_sum : ∀ j : Fin N, ∑ i : Fin m, vL i j = t j - 4 * (m : ℝ) * c := fun j ↦ by
    simp only [vL, Finset.sum_sub_distrib, hx_sum (t j), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]; ring
  have hvR_sum : ∀ j : Fin N, ∑ i : Fin m, vR i j = t j + 4 * (m : ℝ) * c := fun j ↦ by
    simp only [vR, Finset.sum_add_distrib, hx_sum (t j), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]; ring
  refine ⟨N, uL, uR, vL, vR, hN1, hN_ub, huL_le_uR, hvL_le_vR, ?_, ?_, ?_, ?_⟩
  · intro y hy; obtain ⟨j, hj⟩ := ht_cov y hy
    exact Set.mem_iUnion.mpr ⟨j, by rw [interior_Icc]; exact hj⟩
  · intro i j z ⟨hz1, hz2⟩; rw [interior_Icc]
    obtain ⟨hm_lo, hm_hi⟩ := hx_margin j i; dsimp only [vL, vR] at hz1 hz2
    exact ⟨by linarith, by linarith⟩
  · intro j z ⟨hz1, hz2⟩
    rw [sum_Icc_fin_real hm1 (fun i ↦ vL i j) (fun i ↦ vR i j) (fun i ↦ hvL_le_vR i j),
      interior_Icc, hvL_sum j, hvR_sum j]
    have hm2_r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    dsimp only [uL, uR] at hz1 hz2; exact ⟨by nlinarith, by nlinarith⟩
  · intro X hXc U_X V_X
    have hX_pos : 0 < X := by
      by_contra hle; push Not at hle; linarith [mul_nonpos_of_nonpos_of_nonneg hle hc0.le]
    have hv_int_le : ∀ (i : Fin m) (j : Fin N), ⌈X * vL i j⌉ ≤ ⌊X * vR i j⌋ := fun i j ↦ by
      have hdiff : X * vR i j - X * vL i j = 8 * (X * c) := by dsimp only [vL, vR]; ring
      have hlt_r : (⌈X * vL i j⌉ : ℝ) < (⌊X * vR i j⌋ : ℝ) := by
        linarith [Int.ceil_lt_add_one (X * vL i j), Int.sub_one_lt_floor (X * vR i j)]
      exact le_of_lt (Int.cast_lt.mp hlt_r)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro n hn; obtain ⟨hn1, hn2⟩ := Finset.mem_Icc.mp hn
      obtain ⟨j, hj1, hj2⟩ := ht_cov ((n : ℝ) / X)
        ⟨(le_div_iff₀ hX_pos).mpr (by linarith [Int.ceil_le.mp hn1]),
          (div_le_iff₀ hX_pos).mpr (by linarith [Int.le_floor.mp hn2])⟩
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_Icc.mpr
        ⟨Int.ceil_le.mpr (by dsimp only [uL]; linarith [(lt_div_iff₀ hX_pos).mp hj1]),
          Int.le_floor.mpr (by dsimp only [uR]; linarith [(div_lt_iff₀ hX_pos).mp hj2])⟩⟩
    · intro i j
      have hcard_r : (#(V_X i j) : ℝ) = (⌊X * vR i j⌋ : ℝ) + 1 - (⌈X * vL i j⌉ : ℝ) := by
        dsimp only [V_X]; exact_mod_cast Int.card_Icc_of_le _ _ (Int.le_add_one (hv_int_le i j))
      have hdiff : X * vR i j - X * vL i j = 8 * (X * c) := by dsimp only [vL, vR]; ring
      linarith [Int.ceil_lt_add_one (X * vL i j), Int.sub_one_lt_floor (X * vR i j)]
    · intro j; dsimp only [U_X]
      by_cases hu_le : ⌈X * uL j⌉ ≤ ⌊X * uR j⌋
      · have hcard_r : (#(Finset.Icc ⌈X * uL j⌉ ⌊X * uR j⌋) : ℝ) =
            (⌊X * uR j⌋ : ℝ) + 1 - (⌈X * uL j⌉ : ℝ) := by
          exact_mod_cast Int.card_Icc_of_le _ _ (Int.le_add_one hu_le)
        have hdiff : X * uR j - X * uL j = 2 * (X * c) := by dsimp only [uL, uR]; ring
        linarith [Int.le_ceil (X * uL j), Int.floor_le (X * uR j)]
      · rw [Finset.Icc_eq_empty hu_le, Finset.card_empty, Nat.cast_zero]; positivity
    · intro j z hz; dsimp only [U_X, V_X] at hz ⊢
      rw [sum_Icc_fin_int hm1 (fun i ↦ ⌈X * vL i j⌉) (fun i ↦ ⌊X * vR i j⌋)
        (fun i ↦ hv_int_le i j)]
      obtain ⟨p, hp, q, hq, rfl⟩ := Finset.mem_add.mp hz
      obtain ⟨hp1, hp2⟩ := Finset.mem_Icc.mp hp; obtain ⟨hq1, hq2⟩ := Finset.mem_Icc.mp hq
      have hp_lo : X * t j - c * X ≤ (p : ℝ) := by
        have := le_trans (Int.le_ceil (X * uL j)) (Int.cast_le.mpr hp1)
        dsimp only [uL] at this; linarith
      have hp_hi : (p : ℝ) ≤ X * t j + c * X := by
        have := le_trans (Int.cast_le.mpr hp2) (Int.floor_le (X * uR j))
        dsimp only [uR] at this; linarith
      have hq_lo : -c * X ≤ (q : ℝ) := le_trans (Int.le_ceil (-c * X)) (Int.cast_le.mpr hq1)
      have hq_hi : (q : ℝ) ≤ c * X := le_trans (Int.cast_le.mpr hq2) (Int.floor_le (c * X))
      have hm2_r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      have hmargin_m : (m : ℝ) ≤ (4 * (m : ℝ) - 2) * (X * c) := by nlinarith
      have hsum_ceil_lt : ((∑ i : Fin m, ⌈X * vL i j⌉ : ℤ) : ℝ) < ((p + q : ℤ) : ℝ) := by
        have hlt_sum : ∑ i : Fin m, (⌈X * vL i j⌉ : ℝ) < ∑ i : Fin m, (X * vL i j + 1) :=
          Finset.sum_lt_sum_of_nonempty h_univ_ne fun i _ ↦ Int.ceil_lt_add_one _
        have hrhs : ∑ i : Fin m, (X * vL i j + 1) =
            X * t j - 4 * (m : ℝ) * (X * c) + (m : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, hvL_sum j]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        push_cast at hlt_sum ⊢; linarith
      have hsum_floor_gt : ((p + q : ℤ) : ℝ) < ((∑ i : Fin m, ⌊X * vR i j⌋ : ℤ) : ℝ) := by
        have hlt_sum : ∑ i : Fin m, (X * vR i j - 1) < ∑ i : Fin m, (⌊X * vR i j⌋ : ℝ) :=
          Finset.sum_lt_sum_of_nonempty h_univ_ne fun i _ ↦ Int.sub_one_lt_floor _
        have hlhs : ∑ i : Fin m, (X * vR i j - 1) =
            X * t j + 4 * (m : ℝ) * (X * c) - (m : ℝ) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hvR_sum j]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        push_cast at hlt_sum ⊢; linarith
      exact Finset.mem_Icc.mpr
        ⟨le_of_lt (Int.cast_lt.mp hsum_ceil_lt), le_of_lt (Int.cast_lt.mp hsum_floor_gt)⟩

/-! ### Block Covering and Interior Subinterval Isolation -/

/-- The finite interval `ℳ` of integer block indices `m : ℤ` for which
`[bstar + m G, bstar + (m + 1) G]` intersects `[uJ, vJ]`. -/
def lem29_activeIndices (G : ℕ) (bstar uJ vJ : ℤ) : Finset ℤ :=
  if uJ ≤ vJ then Finset.Icc (-((bstar + (G : ℤ) - uJ) / (G : ℤ))) ((vJ - bstar) / (G : ℤ)) else ∅

/-- Definitional unfolding of `lem29_activeIndices`. -/
theorem lem29_activeIndices_def (G : ℕ) (bstar uJ vJ : ℤ) :
    lem29_activeIndices G bstar uJ vJ =
      if uJ ≤ vJ then Finset.Icc (-((bstar + (G : ℤ) - uJ) / (G : ℤ))) ((vJ - bstar) / (G : ℤ))
      else ∅ := by rfl

/-- For `1 ≤ G`, an integer `m` belongs to `lem29_activeIndices G bstar uJ vJ` if and only if the
block `[bstar + m G, bstar + (m + 1) G]` has nonempty intersection with `[uJ, vJ]`. -/
@[simp, grind =]
theorem mem_lem29_activeIndices {G : ℕ} (hG : 1 ≤ G) {bstar uJ vJ m : ℤ} :
    m ∈ lem29_activeIndices G bstar uJ vJ ↔
      (Finset.Icc (bstar + m * (G : ℤ)) (bstar + (m + 1) * (G : ℤ)) ∩
        Finset.Icc uJ vJ).Nonempty := by
  have hG_pos : (0 : ℤ) < (G : ℤ) := Nat.cast_pos.mpr hG
  rw [lem29_activeIndices_def]; split_ifs with hJ
  · rw [Finset.mem_Icc]
    have hneg_iff : -((bstar + (G : ℤ) - uJ) / (G : ℤ)) ≤ m ↔
        -m ≤ (bstar + (G : ℤ) - uJ) / (G : ℤ) := by omega
    have hlo_iff : -((bstar + (G : ℤ) - uJ) / (G : ℤ)) ≤ m ↔ uJ ≤ bstar + (m + 1) * (G : ℤ) := by
      rw [hneg_iff, Int.le_ediv_iff_mul_le hG_pos]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    have hhi_iff : m ≤ (vJ - bstar) / (G : ℤ) ↔ bstar + m * (G : ℤ) ≤ vJ := by
      rw [Int.le_ediv_iff_mul_le hG_pos]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    rw [hlo_iff, hhi_iff]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨max (bstar + m * (G : ℤ)) uJ,
      Finset.mem_inter.mpr ⟨Finset.mem_Icc.mpr ⟨le_max_left _ _, max_le (by linarith) h1⟩,
        Finset.mem_Icc.mpr ⟨le_max_right _ _, max_le h2 hJ⟩⟩⟩, fun ⟨x, hx⟩ ↦ ?_⟩
    obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
    obtain ⟨ha1, ha2⟩ := Finset.mem_Icc.mp hx1; obtain ⟨hb1, hb2⟩ := Finset.mem_Icc.mp hx2
    exact ⟨by omega, by omega⟩
  · simp only [Finset.notMem_empty, false_iff]
    rw [Finset.Icc_eq_empty hJ, Finset.inter_empty]; exact Finset.not_nonempty_empty

/-- Arithmetic block covering and interior subinterval isolation:
for `1 ≤ Q`, `1 ≤ G`, `1 ≤ d`, nonempty integer intervals `K = [uK, vK] ⊆ J = [uJ, vJ]` with
`6 * G < #K`, and sets `ℱ_m` covering `I_m ∩ 𝒯` inside
`[bstar + m G - d Q, bstar + (m + 1) G + d Q]` for every active index `m ∈ ℳ`, the active set `ℳ`
has size at most `2 + #J / G`, and there exists `m₀ ∈ ℳ` whose block `J₀ = I_{m₀}` lies inside `K`
at distance at least `2 G` from `{uK, vK}` such that for every `Δ : ℕ` and `ℋ` with
`ℱ ⊆ ℋ ⊆ ℱ + [-Δ, Δ]`, the shrunk subinterval
`J₁ = [A + (d + 1) Q + Δ, A + G - (d + 1) Q - Δ]` satisfies `J₁ ⊆ J₀ ⊆ K`,
`((J \ J₀) ∩ 𝒯) ⊆ ℋ`, `Disjoint (J₁ : Set ℤ) ℋ`, and exact cardinalities when
`2 * (d + 1) * Q + 2 * Δ < G`. -/
theorem lem29 {Q G d : ℕ} (hQ : 1 ≤ Q) (hG : 1 ≤ G) (hd : 1 ≤ d) (bstar : ℤ)
    {uJ vJ uK vK : ℤ} (hK_ne : uK ≤ vK) (hKJ_l : uJ ≤ uK) (hKJ_r : vK ≤ vJ)
    (hK_len : 6 * G < #(Finset.Icc uK vK)) {𝒯 : Set ℤ} {ℱ_m : ℤ → Set ℤ}
    (hℱ : ∀ m ∈ lem29_activeIndices G bstar uJ vJ,
      ((Finset.Icc (bstar + m * (G : ℤ)) (bstar + (m + 1) * (G : ℤ)) : Set ℤ) ∩ 𝒯 ⊆ ℱ_m m) ∧
      (ℱ_m m ⊆ Set.Icc (bstar + m * (G : ℤ) - (d : ℤ) * (Q : ℤ))
        (bstar + (m + 1) * (G : ℤ) + (d : ℤ) * (Q : ℤ)))) :
    let I_block : ℤ → Finset ℤ :=
      fun m ↦ Finset.Icc (bstar + m * (G : ℤ)) (bstar + (m + 1) * (G : ℤ))
    let ℳ : Finset ℤ := lem29_activeIndices G bstar uJ vJ
    (#ℳ : ℝ) ≤ 2 + (#(Finset.Icc uJ vJ) : ℝ) / (G : ℝ) ∧
    ∃ m₀ ∈ ℳ,
      let A : ℤ := bstar + m₀ * (G : ℤ); let J₀ : Finset ℤ := I_block m₀
      let ℱ : Set ℤ := ⋃ m ∈ (ℳ.erase m₀ : Set ℤ), ℱ_m m
      J₀ ⊆ Finset.Icc uK vK ∧ (∀ x ∈ J₀, 2 * (G : ℤ) ≤ |x - uK| ∧ 2 * (G : ℤ) ≤ |x - vK|) ∧
      ∀ (Δ : ℕ) (ℋ : Set ℤ), ℱ ⊆ ℋ → ℋ ⊆ ℱ + Set.Icc (-(Δ : ℤ)) (Δ : ℤ) →
        let J₁ : Finset ℤ :=
          Finset.Icc (A + ((d : ℤ) + 1) * (Q : ℤ) + (Δ : ℤ))
            (A + (G : ℤ) - ((d : ℤ) + 1) * (Q : ℤ) - (Δ : ℤ))
        (J₁ ⊆ J₀ ∧ J₀ ⊆ Finset.Icc uK vK) ∧
        (((Finset.Icc uJ vJ \ J₀ : Finset ℤ) : Set ℤ) ∩ 𝒯 ⊆ ℋ) ∧
        Disjoint (J₁ : Set ℤ) ℋ ∧
        (2 * (d + 1) * Q + 2 * Δ < G → #J₀ = G + 1 ∧ #J₁ = G - 2 * (d + 1) * Q - 2 * Δ + 1) := by
  intro I_block ℳ
  have hQ_pos : (0 : ℤ) < (Q : ℤ) := Nat.cast_pos.mpr hQ
  have hG_pos : (0 : ℤ) < (G : ℤ) := Nat.cast_pos.mpr hG
  have hG_pos_r : (0 : ℝ) < (G : ℝ) := Nat.cast_pos.mpr hG
  have hd_pos : (0 : ℤ) < (d : ℤ) := Nat.cast_pos.mpr hd
  have hJ_ne : uJ ≤ vJ := le_trans hKJ_l (le_trans hK_ne hKJ_r)
  have hKJ_sub : Finset.Icc uK vK ⊆ Finset.Icc uJ vJ := Finset.Icc_subset_Icc hKJ_l hKJ_r
  have hcover_Z : ∀ n : ℤ, n ∈ I_block ((n - bstar) / (G : ℤ)) := fun n ↦ by
    obtain ⟨h1, h2⟩ := int_ediv_bounds hG_pos (w := n - bstar)
    refine Finset.mem_Icc.mpr ⟨by linarith, ?_⟩
    rw [add_mul, one_mul, mul_comm ((n - bstar) / (G : ℤ)) (G : ℤ)]; linarith
  refine ⟨?_, ?_⟩
  · let m_lo : ℤ := -((bstar + (G : ℤ) - uJ) / (G : ℤ)); let m_hi : ℤ := (vJ - bstar) / (G : ℤ)
    have hℳ_eq : ℳ = Finset.Icc m_lo m_hi := by
      simp [ℳ, lem29_activeIndices_def, hJ_ne, m_lo, m_hi]
    have huJ_in : (uJ - bstar) / (G : ℤ) ∈ Finset.Icc m_lo m_hi :=
      hℳ_eq ▸ (mem_lem29_activeIndices hG).mpr
        ⟨uJ, Finset.mem_inter.mpr ⟨hcover_Z uJ, Finset.mem_Icc.mpr ⟨le_rfl, hJ_ne⟩⟩⟩
    obtain ⟨hlo_u, hhi_u⟩ := Finset.mem_Icc.mp huJ_in
    have hcard_ℳ : (#ℳ : ℤ) = m_hi + 1 - m_lo := by
      rw [hℳ_eq]; exact Int.card_Icc_of_le m_lo m_hi (Int.le_add_one (le_trans hlo_u hhi_u))
    have hcard_J : (#(Finset.Icc uJ vJ) : ℤ) = vJ + 1 - uJ :=
      Int.card_Icc_of_le uJ vJ (Int.le_add_one hJ_ne)
    have hm_hi_bd : (G : ℤ) * m_hi ≤ vJ - bstar := (int_ediv_bounds hG_pos).1
    have hm_lo_bd : uJ - (G : ℤ) - bstar ≤ (G : ℤ) * m_lo := by
      have h := (int_ceil_ediv_bounds hG_pos (w := uJ - (G : ℤ) - bstar)).1
      rwa [(by ring : -(uJ - (G : ℤ) - bstar) = bstar + (G : ℤ) - uJ)] at h
    have hG_ℳ_int : (G : ℤ) * (#ℳ : ℤ) ≤ 2 * (G : ℤ) + (#(Finset.Icc uJ vJ) : ℤ) - 1 := by
      rw [hcard_ℳ, hcard_J]; linarith
    have hG_ℳ_r : (G : ℝ) * (#ℳ : ℝ) ≤ 2 * (G : ℝ) + (#(Finset.Icc uJ vJ) : ℝ) := by
      have hcast : (((G : ℤ) * (#ℳ : ℤ) : ℤ) : ℝ) ≤
          ((2 * (G : ℤ) + (#(Finset.Icc uJ vJ) : ℤ) - 1 : ℤ) : ℝ) := by exact_mod_cast hG_ℳ_int
      push_cast at hcast; linarith
    rw [← le_div_iff₀' hG_pos_r] at hG_ℳ_r
    rwa [add_div, mul_div_cancel_right₀ 2 hG_pos_r.ne'] at hG_ℳ_r
  · let m₀ : ℤ := -((-(uK + 2 * (G : ℤ) - bstar)) / (G : ℤ)); let A : ℤ := bstar + m₀ * (G : ℤ)
    obtain ⟨hA_lo_raw, hA_hi_raw⟩ := int_ceil_ediv_bounds hG_pos (w := uK + 2 * (G : ℤ) - bstar)
    have hA_lo : uK + 2 * (G : ℤ) ≤ A := by dsimp only [A, m₀]; linarith
    have hA_hi : A ≤ uK + 3 * (G : ℤ) - 1 := by dsimp only [A, m₀]; linarith
    have hcard_K : (#(Finset.Icc uK vK) : ℤ) = vK + 1 - uK :=
      Int.card_Icc_of_le uK vK (Int.le_add_one hK_ne)
    have hK_len_int : 6 * (G : ℤ) + 1 ≤ vK + 1 - uK :=
      hcard_K ▸ (by exact_mod_cast Nat.succ_le_of_lt hK_len)
    have hAG_hi : A + (G : ℤ) ≤ vK - 2 * (G : ℤ) - 1 := by linarith
    let J₀ : Finset ℤ := I_block m₀
    have hJ₀_eq : J₀ = Finset.Icc A (A + (G : ℤ)) := by dsimp only [J₀, I_block, A]; congr 1; ring
    have hJ₀_sub_K : J₀ ⊆ Finset.Icc uK vK := hJ₀_eq ▸ Finset.Icc_subset_Icc (by omega) (by omega)
    have hA_in_J₀ : A ∈ J₀ := hJ₀_eq ▸ Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    have hm₀_mem : m₀ ∈ ℳ := (mem_lem29_activeIndices hG).mpr
      ⟨A, Finset.mem_inter.mpr ⟨hA_in_J₀, hKJ_sub (hJ₀_sub_K hA_in_J₀)⟩⟩
    refine ⟨m₀, hm₀_mem, hJ₀_sub_K, ?_, ?_⟩
    · intro x hx; change x ∈ J₀ at hx; rw [hJ₀_eq] at hx
      obtain ⟨hx1, hx2⟩ := Finset.mem_Icc.mp hx
      rw [abs_of_nonneg (by omega : 0 ≤ x - uK), abs_sub_comm x vK,
        abs_of_nonneg (by omega : 0 ≤ vK - x)]
      exact ⟨by omega, by omega⟩
    · intro Δ ℋ hℱℋ hℋℱ J₁
      let ℱ : Set ℤ := ⋃ m ∈ (ℳ.erase m₀ : Set ℤ), ℱ_m m
      have hdQ_pos : 0 < ((d : ℤ) + 1) * (Q : ℤ) := mul_pos (add_pos hd_pos zero_lt_one) hQ_pos
      have hshift_nn : 0 ≤ ((d : ℤ) + 1) * (Q : ℤ) + (Δ : ℤ) :=
        le_of_lt (add_pos_of_pos_of_nonneg hdQ_pos (Nat.cast_nonneg Δ))
      have hJ₁_lo : A ≤ A + ((d : ℤ) + 1) * (Q : ℤ) + (Δ : ℤ) := by
        rw [add_assoc]; exact le_add_of_nonneg_right hshift_nn
      have hJ₁_hi : A + (G : ℤ) - ((d : ℤ) + 1) * (Q : ℤ) - (Δ : ℤ) ≤ A + (G : ℤ) := by
        rw [sub_sub]; exact sub_le_self (A + (G : ℤ)) hshift_nn
      have hJ₁_sub_J₀ : J₁ ⊆ J₀ := hJ₀_eq ▸ Finset.Icc_subset_Icc hJ₁_lo hJ₁_hi
      refine ⟨⟨hJ₁_sub_J₀, hJ₀_sub_K⟩, ?_, ?_, ?_⟩
      · intro n ⟨hn_diff, hn_𝒯⟩
        simp only [Finset.mem_coe, Finset.mem_sdiff] at hn_diff
        obtain ⟨hn_J, hn_not_J₀⟩ := hn_diff
        let m : ℤ := (n - bstar) / (G : ℤ)
        have hn_Im : n ∈ I_block m := hcover_Z n
        have hm_in_ℳ : m ∈ ℳ :=
          (mem_lem29_activeIndices hG).mpr ⟨n, Finset.mem_inter.mpr ⟨hn_Im, hn_J⟩⟩
        have hm_erase : m ∈ ℳ.erase m₀ :=
          Finset.mem_erase.mpr ⟨fun heq ↦ hn_not_J₀ (heq ▸ hn_Im), hm_in_ℳ⟩
        exact hℱℋ (Set.mem_biUnion hm_erase ((hℱ m hm_in_ℳ).1 ⟨hn_Im, hn_𝒯⟩))
      · rw [Set.disjoint_left]; intro y hyJ₁ hyℋ
        obtain ⟨hy_lo, hy_hi⟩ := Finset.mem_Icc.mp hyJ₁
        obtain ⟨y₀, hy₀_ℱ, δ, hδ, rfl⟩ := Set.mem_add.mp (hℋℱ hyℋ)
        obtain ⟨hδ_lo, hδ_hi⟩ := Set.mem_Icc.mp hδ
        obtain ⟨m, hm_erase, hy₀_ℱm⟩ := Set.mem_iUnion₂.mp hy₀_ℱ
        obtain ⟨hm_ne, hm_in_ℳ⟩ := Finset.mem_erase.mp hm_erase
        obtain ⟨hℱm_lo, hℱm_hi⟩ := Set.mem_Icc.mp ((hℱ m hm_in_ℳ).2 hy₀_ℱm)
        have hA_def : A = bstar + m₀ * (G : ℤ) := rfl
        rcases lt_or_gt_of_ne hm_ne with hlt | hgt
        · have := mul_le_mul_of_nonneg_right (by omega : m + 1 ≤ m₀) hG_pos.le; linarith
        · have := mul_le_mul_of_nonneg_right (by omega : m₀ + 1 ≤ m) hG_pos.le; linarith
      · intro hG_large
        have hcard_J₀ : #J₀ = G + 1 := by
          have hz : (#J₀ : ℤ) = (G : ℤ) + 1 := by
            rw [hJ₀_eq, Int.card_Icc_of_le A (A + (G : ℤ)) (by omega)]; ring
          exact_mod_cast hz
        have hcard_J₁ : #J₁ = G - 2 * (d + 1) * Q - 2 * Δ + 1 := by
          have hc : ((2 * (d + 1) * Q + 2 * Δ : ℕ) : ℤ) < (G : ℤ) := Int.ofNat_lt.mpr hG_large
          push_cast at hc
          have hz : (#J₁ : ℤ) = (G : ℤ) - 2 * ((d : ℤ) + 1) * (Q : ℤ) - 2 * (Δ : ℤ) + 1 := by
            dsimp only [J₁]; rw [Int.card_Icc_of_le _ _ (by linarith)]; ring
          have htarget : ((G - 2 * (d + 1) * Q - 2 * Δ + 1 : ℕ) : ℤ) =
              (G : ℤ) - 2 * ((d : ℤ) + 1) * (Q : ℤ) - 2 * (Δ : ℤ) + 1 := by
            rw [Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
          exact Int.ofNat_inj.mp (hz.trans htarget.symm)
        exact ⟨hcard_J₀, hcard_J₁⟩

end Papers.arxiv_2609_38865

end

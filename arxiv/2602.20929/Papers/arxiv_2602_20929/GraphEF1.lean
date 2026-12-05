module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hirotaka Yoneda, Masataka Yoneda, "Fair
   Division with Soft Conflicts", arXiv:2602.20929, https://arxiv.org/abs/2602.20929. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Papers.arxiv_2602_20929.BiswasBarman
public import Papers.arxiv_2602_20929.DegreeEF1
public import Papers.arxiv_2602_20929.Defs
public import Papers.arxiv_2602_20929.IdenticalValuations
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2602_20929.BasicFacts

/-!
# `GraphEF1`, General-Additive Guarantee, Linear-Time Analysis, and Witnesses

This module formalizes Algorithm 4 (`GraphEF1`, `alg:main`, `main.tex:427-441`),
Theorem (`thm:general`, `main.tex:443-462`), and the linear-time implementation Theorem
(`main.tex:480-488`) of Hirotaka Yoneda and Masataka Yoneda,
*Fair Division with Soft Conflicts* (`arXiv:2602.20929`), together with non-degenerate joint
non-vacuity witnesses on concrete instances.

## Main definitions

* `Papers.arxiv_2602_20929.layerCutoff`, `layerSet`, `layerDelta`: geometric degree-layer
  partition `L_0, ..., L_{⌈log₂ m⌉}` and hypercube widths `Δ_i` (`main.tex:418-435`).
* `Papers.arxiv_2602_20929.graphEF1LayersTimed`, `graphEF1Timed`, `graphEF1`: timed and pure
  implementations of Algorithm 4 (`GraphEF1`, `alg:main`, `main.tex:427-441`) handling all
  `m : ℕ` (including `m = 0`, `|E| = 0`, and `m % n ≠ 0`).
* `Papers.arxiv_2602_20929.graphEF1Const`: explicit constant
  `C(n) = 36 * n + 32 / (1 - 2^(-1/(n-1)))` in Theorem `thm:general`.

## Main results

* `Papers.arxiv_2602_20929.graphEF1_spec` & `general_additive_ef1_exists` (`thm:general`,
  `main.tex:443-446`): for any constant `n ≥ 3`, `GraphEF1` produces a complete balanced EF1
  allocation with at most `|E| / n + O(|E|^(1 - 1/(2n-2)))` violations.
* `Papers.arxiv_2602_20929.graphEF1_linear_time` (`main.tex:480-482`): `GraphEF1` runs in
  `O(m + |E|)` time for every constant `n ≥ 3`.
* `Papers.arxiv_2602_20929.witness_graphEF1_nonvacuous`, `witness_section4_nonvacuous`,
  `witness_prop2_nonvacuous`: unconditional non-degenerate joint non-vacuity witnesses.
-/

public section

namespace Papers.arxiv_2602_20929

open Cslib.GameTheory.FairDivision.Indivisible
open Cslib.Algorithms.Lean

/-! ### Degree-Layer Partition and Algorithm 4 (`alg:main`, `main.tex:418-441`) -/

/-- Prefix boundary of the degree layers `L_0, ..., L_i`: `layerCutoff n m' s 0 = 0` and
`layerCutoff n m' s (i + 1) = min m' (2 ^ i * n * s)`. -/
def layerCutoff (n m' s : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => min m' (2 ^ i * n * s)

private theorem layerCutoff_mono {n m' s : ℕ} : Monotone (layerCutoff n m' s) := by
  refine monotone_nat_of_le_succ fun i ↦ ?_
  cases i with
  | zero => exact Nat.zero_le _
  | succ i =>
    dsimp only [layerCutoff]
    refine min_le_min_left m' ?_
    have hPow : 2 ^ i ≤ 2 ^ (i + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ i)
    exact Nat.mul_le_mul_right s (Nat.mul_le_mul_right n hPow)

private theorem layerCutoff_le {n m' s : ℕ} (i : ℕ) : layerCutoff n m' s i ≤ m' := by
  cases i with
  | zero => exact Nat.zero_le _
  | succ i => exact min_le_left _ _

private theorem dvd_layerCutoff {n m' s : ℕ} (hm' : n ∣ m') (i : ℕ) :
    n ∣ layerCutoff n m' s i := by
  cases i with
  | zero => exact dvd_zero n
  | succ i =>
    dsimp only [layerCutoff]
    by_cases h : m' ≤ 2 ^ i * n * s
    · rw [min_eq_left h]; exact hm'
    · rw [min_eq_right (le_of_not_ge h)]
      exact ⟨2 ^ i * s, by ring⟩

/-- Prefix set of the first `k` vertices in descending degree order `ord`. -/
private def prefixSet {m : ℕ} (ord : Fin m ≃ Fin m) (k : ℕ) : Finset (Fin m) :=
  (Finset.univ.filter fun idx : Fin m ↦ idx.val < k).image ord

/-- `i`-th degree layer `L_i` (`main.tex:418,434`). -/
def layerSet {m : ℕ} (ord : Fin m ≃ Fin m) (n m' s i : ℕ) : Finset (Fin m) :=
  (Finset.univ.filter fun idx : Fin m ↦
    layerCutoff n m' s i ≤ idx.val ∧ idx.val < layerCutoff n m' s (i + 1)).image ord

/-- Hypercube half-width `Δ_i` for layer `L_i` (`main.tex:435`): `s = ⌈√|E|⌉` for `i = 0`, and
`2 * √|E| / (2^(i-1) * n) = √|E| / (2^(i-2) * n)` for `i ≥ 1`. -/
noncomputable def layerDelta (n E s i : ℕ) : ℝ :=
  if i = 0 then (s : ℝ) else 2 * Real.sqrt (E : ℝ) / ((2 : ℝ) ^ (i - 1) * (n : ℝ))

private theorem layerDelta_nonneg (n E s i : ℕ) : 0 ≤ layerDelta n E s i := by
  dsimp only [layerDelta]
  split_ifs <;> positivity

private theorem card_prefixSet {m : ℕ} (ord : Fin m ≃ Fin m) {k : ℕ} (hk : k ≤ m) :
    (prefixSet ord k).card = k := by
  rw [prefixSet, Finset.card_image_of_injective _ ord.injective]
  let emb : Fin k ↪ Fin m := Fin.castLEEmb hk
  have hEq : (Finset.univ.filter fun idx : Fin m ↦ idx.val < k) = Finset.univ.map emb := by
    ext idx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb,
      Fin.castLEEmb_apply]
    exact ⟨fun hlt ↦ ⟨⟨idx.val, hlt⟩, Fin.ext rfl⟩, fun ⟨x, hx⟩ ↦ hx ▸ x.isLt⟩
  rw [hEq, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private theorem disjoint_layerSet_prefixSet {m : ℕ} (ord : Fin m ≃ Fin m) (n m' s i : ℕ) :
    Disjoint (layerSet ord n m' s i) (prefixSet ord (layerCutoff n m' s i)) := by
  refine Finset.disjoint_left.mpr fun g hgL hgP ↦ ?_
  rcases Finset.mem_image.mp hgL with ⟨idx₁, h₁, rfl⟩
  rcases Finset.mem_image.mp hgP with ⟨idx₂, h₂, hEq⟩
  have hIdxEq : idx₂ = idx₁ := ord.injective hEq
  subst hIdxEq
  have ha := (Finset.mem_filter.mp h₁).2.1
  have hb := (Finset.mem_filter.mp h₂).2
  omega

private theorem prefixSet_union_layerSet {m : ℕ} (ord : Fin m ≃ Fin m) (n m' s i : ℕ) :
    prefixSet ord (layerCutoff n m' s i) ∪ layerSet ord n m' s i =
      prefixSet ord (layerCutoff n m' s (i + 1)) := by
  have hMono : layerCutoff n m' s i ≤ layerCutoff n m' s (i + 1) :=
    layerCutoff_mono (Nat.le_succ i)
  ext g
  simp only [Finset.mem_union, prefixSet, layerSet, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro (⟨idx, hlt, rfl⟩ | ⟨idx, ⟨_, hlt⟩, rfl⟩)
    · exact ⟨idx, lt_of_lt_of_le hlt hMono, rfl⟩
    · exact ⟨idx, hlt, rfl⟩
  · rintro ⟨idx, hlt, rfl⟩
    by_cases h : idx.val < layerCutoff n m' s i
    · exact Or.inl ⟨idx, h, rfl⟩
    · exact Or.inr ⟨idx, ⟨Nat.le_of_not_lt h, hlt⟩, rfl⟩

private theorem card_layerSet {m : ℕ} (ord : Fin m ≃ Fin m) {n m' s : ℕ} (hm' : m' ≤ m) (i : ℕ) :
    (layerSet ord n m' s i).card = layerCutoff n m' s (i + 1) - layerCutoff n m' s i := by
  have hUnion := prefixSet_union_layerSet ord n m' s i
  have hDisj := (disjoint_layerSet_prefixSet ord n m' s i).symm
  have hCard := congrArg Finset.card hUnion
  rw [Finset.card_union_of_disjoint hDisj, card_prefixSet ord ((layerCutoff_le i).trans hm'),
    card_prefixSet ord ((layerCutoff_le (i + 1)).trans hm')] at hCard
  omega

/-- Execute the first `j` layers `L_0, ..., L_{j-1}` of `GraphEF1` (`alg:main`, `main.tex:433-438`).
-/
noncomputable def graphEF1LayersTimed {n m : ℕ} {R : Type*}
    [AddCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R]
    (hn : 3 ≤ n) (W : AdditiveValuation n m R) (G : SimpleGraph (Fin m))
    (ord : Fin m ≃ Fin m) (m' s : ℕ) :
    ℕ → AllocState n m R → TimeM ℕ (AllocState n m R)
  | 0, st => ⟨st, 0⟩
  | j + 1, st =>
    let prev := graphEF1LayersTimed hn W G ord m' s j st
    let cur := degreeEF1Timed hn W G (layerDelta n (edgeCount G) s j) prev.ret
      (layerSet ord n m' s j)
    ⟨cur.ret, prev.time + 1 + cur.time⟩

/-- Bound on the degree of any vertex appearing after index `k` in a descending-degree ordering:
`k * deg G (ord idx) ≤ 2 * edgeCount G`. -/
private theorem mul_deg_le_two_mul_edgeCount {m : ℕ} (G : SimpleGraph (Fin m))
    (ord : Fin m ≃ Fin m) (hAnti : Antitone (fun i : Fin m ↦ deg G (ord i)))
    {k : ℕ} (hk : k ≤ m) {idx : Fin m} (hIdx : k ≤ idx.val) :
    k * deg G (ord idx) ≤ 2 * edgeCount G := by
  have hSumGe : k * deg G (ord idx) ≤ ∑ g ∈ prefixSet ord k, deg G g := by
    calc k * deg G (ord idx)
        = ∑ _g ∈ prefixSet ord k, deg G (ord idx) := by simp [card_prefixSet ord hk]
      _ ≤ ∑ g ∈ prefixSet ord k, deg G g := by
          refine Finset.sum_le_sum fun g hg ↦ ?_
          rcases Finset.mem_image.mp hg with ⟨u, hu, rfl⟩
          have huLt : u.val < k := (Finset.mem_filter.mp hu).2
          exact hAnti (Fin.le_iff_val_le_val.mpr (by omega))
  have hSumLe : ∑ g ∈ prefixSet ord k, deg G g ≤ 2 * edgeCount G := by
    rw [← sum_deg_eq_two_mul_edgeCount G]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  exact hSumGe.trans hSumLe

/-- `√E ≤ Nat.sqrt (E - 1) + 1 ≤ 2 * √E` for every `E ≥ 1`. -/
private theorem sqrt_ceil_bounds {E : ℕ} (hE : 1 ≤ E) :
    Real.sqrt (E : ℝ) ≤ ((Nat.sqrt (E - 1) + 1 : ℕ) : ℝ) ∧
      ((Nat.sqrt (E - 1) + 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (E : ℝ) := by
  let s : ℕ := Nat.sqrt (E - 1) + 1
  constructor
  · have hSqNat : E ≤ s * s := by
      have hLt := Nat.lt_succ_sqrt (E - 1)
      rw [Nat.succ_eq_add_one] at hLt
      change E - 1 < s * s at hLt
      omega
    have hSqR : (E : ℝ) ≤ (s : ℝ) ^ 2 := by
      exact_mod_cast (by simpa [sq] using hSqNat : E ≤ s ^ 2)
    calc Real.sqrt (E : ℝ)
        ≤ Real.sqrt ((s : ℝ) ^ 2) := Real.sqrt_le_sqrt hSqR
      _ = (s : ℝ) := Real.sqrt_sq (Nat.cast_nonneg s)
  · have hSqLe : (Nat.sqrt (E - 1) : ℝ) ≤ Real.sqrt (E : ℝ) := by
      have h1 : Nat.sqrt (E - 1) * Nat.sqrt (E - 1) ≤ E :=
        (Nat.sqrt_le (E - 1)).trans (Nat.sub_le _ _)
      have hR : ((Nat.sqrt (E - 1) : ℝ) ^ 2) ≤ (E : ℝ) := by
        exact_mod_cast (by simpa [sq] using h1)
      calc (Nat.sqrt (E - 1) : ℝ)
          = Real.sqrt ((Nat.sqrt (E - 1) : ℝ) ^ 2) := (Real.sqrt_sq (Nat.cast_nonneg _)).symm
        _ ≤ Real.sqrt (E : ℝ) := Real.sqrt_le_sqrt hR
    have hOneLeSqrt : (1 : ℝ) ≤ Real.sqrt (E : ℝ) := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (E : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hE)
    push_cast
    linarith

/-- Algebraic bound on the `L_0` additive violation term (`main.tex:457-459`). -/
private theorem layer0_additive_bound {n E s k₀ : ℕ} (hn : 3 ≤ n) (hE : 1 ≤ E)
    (hsUpper : (s : ℝ) ≤ 2 * Real.sqrt (E : ℝ)) (hk₀ : k₀ ≤ s) :
    8 * (n : ℝ) * (s : ℝ) * (k₀ : ℝ) ^ (1 - (1 : ℝ) / ((n - 1 : ℕ) : ℝ)) ≤
      32 * (n : ℝ) * (E : ℝ) ^ (1 - (1 : ℝ) / ((2 * n - 2 : ℕ) : ℝ)) := by
  let α : ℝ := 1 / ((n - 1 : ℕ) : ℝ)
  let β : ℝ := 1 / ((2 * n - 2 : ℕ) : ℝ)
  have hnm1 : (2 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n - 1)
  have hαPos : 0 < α := by dsimp [α]; positivity
  have hαLeHalf : α ≤ 1 / 2 := by
    dsimp [α]; rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have h1mαPos : 0 < 1 - α := by linarith
  have h2mαPos : 0 < 2 - α := by linarith
  have hβEq : β = α / 2 := by
    dsimp only [α, β]
    have hCast : ((2 * n - 2 : ℕ) : ℝ) = 2 * ((n - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 2 * n - 2 = 2 * (n - 1))
    rw [hCast]; ring
  have hEPos : (0 : ℝ) < E := Nat.cast_pos.mpr (by omega)
  by_cases hs0 : s = 0
  · subst hs0
    simp only [Nat.cast_zero, mul_zero, zero_mul]
    have : 0 ≤ (E : ℝ) ^ (1 - β) := Real.rpow_nonneg (le_of_lt hEPos) _
    positivity
  · have hsPos : (0 : ℝ) < s := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs0)
    have hProd : (s : ℝ) * (k₀ : ℝ) ^ (1 - α) ≤ (s : ℝ) ^ (2 - α) := by
      have hkLe : (k₀ : ℝ) ^ (1 - α) ≤ (s : ℝ) ^ (1 - α) :=
        Real.rpow_le_rpow (Nat.cast_nonneg k₀) (Nat.cast_le.mpr hk₀) (le_of_lt h1mαPos)
      calc (s : ℝ) * (k₀ : ℝ) ^ (1 - α)
          ≤ (s : ℝ) * (s : ℝ) ^ (1 - α) := mul_le_mul_of_nonneg_left hkLe (le_of_lt hsPos)
        _ = (s : ℝ) ^ (1 : ℝ) * (s : ℝ) ^ (1 - α) := by rw [Real.rpow_one]
        _ = (s : ℝ) ^ (1 + (1 - α)) := (Real.rpow_add hsPos _ _).symm
        _ = (s : ℝ) ^ (2 - α) := by ring_nf
    have hPowLe : (s : ℝ) ^ (2 - α) ≤ 4 * (E : ℝ) ^ (1 - β) := by
      have h1 : (s : ℝ) ^ (2 - α) ≤ (2 * Real.sqrt (E : ℝ)) ^ (2 - α) :=
        Real.rpow_le_rpow (le_of_lt hsPos) hsUpper (le_of_lt h2mαPos)
      rw [Real.mul_rpow (by norm_num) (Real.sqrt_nonneg _)] at h1
      have h2Pow : (2 : ℝ) ^ (2 - α) ≤ 4 := by
        calc (2 : ℝ) ^ (2 - α) ≤ (2 : ℝ) ^ (2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 4 := by norm_num
      have hSqrtPow : (Real.sqrt (E : ℝ)) ^ (2 - α) = (E : ℝ) ^ (1 - β) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (le_of_lt hEPos), hβEq]
        congr 1; ring
      rw [hSqrtPow] at h1
      have hEPowNonneg : 0 ≤ (E : ℝ) ^ (1 - β) := Real.rpow_nonneg (le_of_lt hEPos) _
      calc (s : ℝ) ^ (2 - α)
          ≤ (2 : ℝ) ^ (2 - α) * (E : ℝ) ^ (1 - β) := h1
        _ ≤ 4 * (E : ℝ) ^ (1 - β) := mul_le_mul_of_nonneg_right h2Pow hEPowNonneg
    have hCoef : (0 : ℝ) ≤ 8 * (n : ℝ) := by positivity
    calc 8 * (n : ℝ) * (s : ℝ) * (k₀ : ℝ) ^ (1 - α)
        = (8 * (n : ℝ)) * ((s : ℝ) * (k₀ : ℝ) ^ (1 - α)) := by ring
      _ ≤ (8 * (n : ℝ)) * (4 * (E : ℝ) ^ (1 - β)) :=
          mul_le_mul_of_nonneg_left (hProd.trans hPowLe) hCoef
      _ = 32 * (n : ℝ) * (E : ℝ) ^ (1 - β) := by ring

/-- Algebraic bound on the `L_i` (`i ≥ 1`) additive violation term (`main.tex:453-455`). -/
private theorem layerI_additive_bound {n E s i kᵢ : ℕ} (hn : 3 ≤ n) (hE : 1 ≤ E) (hi : 1 ≤ i)
    (hsUpper : (s : ℝ) ≤ 2 * Real.sqrt (E : ℝ)) (hkᵢ : kᵢ ≤ 2 ^ (i - 1) * s) :
    8 * (n : ℝ) * layerDelta n E s i * (kᵢ : ℝ) ^ (1 - (1 : ℝ) / ((n - 1 : ℕ) : ℝ)) ≤
      32 * ((2 : ℝ) ^ (-(1 : ℝ) / ((n - 1 : ℕ) : ℝ))) ^ i *
        (E : ℝ) ^ (1 - (1 : ℝ) / ((2 * n - 2 : ℕ) : ℝ)) := by
  let α : ℝ := 1 / ((n - 1 : ℕ) : ℝ)
  let β : ℝ := 1 / ((2 * n - 2 : ℕ) : ℝ)
  have hnm1 : (2 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n - 1)
  have hαPos : 0 < α := by dsimp [α]; positivity
  have hαLeHalf : α ≤ 1 / 2 := by
    dsimp [α]; rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have h1mαPos : 0 < 1 - α := by linarith
  have hβEq : β = α / 2 := by
    dsimp only [α, β]
    have hCast : ((2 * n - 2 : ℕ) : ℝ) = 2 * ((n - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 2 * n - 2 = 2 * (n - 1))
    rw [hCast]; ring
  have hnPos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hEPos : (0 : ℝ) < E := Nat.cast_pos.mpr (by omega)
  have h2PowEq : 2 * (2 : ℝ) ^ (i - 1) = (2 : ℝ) ^ i := by
    have hiEq : (i - 1) + 1 = i := Nat.sub_add_cancel hi
    calc 2 * (2 : ℝ) ^ (i - 1) = (2 : ℝ) ^ ((i - 1) + 1) := (pow_succ' 2 (i - 1)).symm
      _ = (2 : ℝ) ^ i := by rw [hiEq]
  have hDeltaMul : 8 * (n : ℝ) * layerDelta n E s i =
      32 * Real.sqrt (E : ℝ) / (2 : ℝ) ^ i := by
    have hiNe : i ≠ 0 := by omega
    rw [layerDelta, ite_eq_right hiNe]
    have h2Pos : (0 : ℝ) < (2 : ℝ) ^ (i - 1) := by positivity
    rw [← h2PowEq]
    field_simp [ne_of_gt hnPos, ne_of_gt h2Pos]
    ring
  have hkLe : (kᵢ : ℝ) ≤ (2 : ℝ) ^ i * Real.sqrt (E : ℝ) := by
    calc (kᵢ : ℝ) ≤ ((2 ^ (i - 1) * s : ℕ) : ℝ) := Nat.cast_le.mpr hkᵢ
      _ = (2 : ℝ) ^ (i - 1) * (s : ℝ) := by push_cast; rfl
      _ ≤ (2 : ℝ) ^ (i - 1) * (2 * Real.sqrt (E : ℝ)) :=
          mul_le_mul_of_nonneg_left hsUpper (by positivity)
      _ = (2 * (2 : ℝ) ^ (i - 1)) * Real.sqrt (E : ℝ) := by ring
      _ = (2 : ℝ) ^ i * Real.sqrt (E : ℝ) := by rw [h2PowEq]
  have hkPowLe : (kᵢ : ℝ) ^ (1 - α) ≤
      ((2 : ℝ) ^ i) ^ (1 - α) * (Real.sqrt (E : ℝ)) ^ (1 - α) := by
    calc (kᵢ : ℝ) ^ (1 - α)
        ≤ ((2 : ℝ) ^ i * Real.sqrt (E : ℝ)) ^ (1 - α) :=
          Real.rpow_le_rpow (Nat.cast_nonneg kᵢ) hkLe (le_of_lt h1mαPos)
      _ = ((2 : ℝ) ^ i) ^ (1 - α) * (Real.sqrt (E : ℝ)) ^ (1 - α) :=
          Real.mul_rpow (by positivity) (Real.sqrt_nonneg _)
  have h2Factor : ((2 : ℝ) ^ i) ^ (1 - α) / (2 : ℝ) ^ i = ((2 : ℝ) ^ (-α)) ^ i := by
    rw [← Real.rpow_natCast (2 : ℝ) i, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2), ← Real.rpow_natCast ((2 : ℝ) ^ (-α)) i,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1; ring
  have hEFactor : Real.sqrt (E : ℝ) * (Real.sqrt (E : ℝ)) ^ (1 - α) = (E : ℝ) ^ (1 - β) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (le_of_lt hEPos), ← Real.rpow_add hEPos, hβEq]
    congr 1; ring
  have hNegDiv : -(1 : ℝ) / ((n - 1 : ℕ) : ℝ) = -α := by dsimp [α]; ring
  rw [hDeltaMul, hNegDiv]
  calc 32 * Real.sqrt (E : ℝ) / (2 : ℝ) ^ i * (kᵢ : ℝ) ^ (1 - α)
      ≤ 32 * Real.sqrt (E : ℝ) / (2 : ℝ) ^ i *
          (((2 : ℝ) ^ i) ^ (1 - α) * (Real.sqrt (E : ℝ)) ^ (1 - α)) :=
        mul_le_mul_of_nonneg_left hkPowLe (by positivity)
    _ = 32 * (((2 : ℝ) ^ i) ^ (1 - α) / (2 : ℝ) ^ i) *
          (Real.sqrt (E : ℝ) * (Real.sqrt (E : ℝ)) ^ (1 - α)) := by ring
    _ = 32 * ((2 : ℝ) ^ (-α)) ^ i * (E : ℝ) ^ (1 - β) := by rw [h2Factor, hEFactor]

/-- Inductive specification of `graphEF1LayersTimed` over `j` layers (`L_0, ..., L_{j-1}`). -/
private theorem graphEF1LayersTimed_spec {n m : ℕ} {R : Type*}
    [AddCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R]
    (hn : 3 ≤ n) (W : AdditiveValuation n m R) (G : SimpleGraph (Fin m))
    (ord : Fin m ≃ Fin m) (hAnti : Antitone (fun i : Fin m ↦ deg G (ord i)))
    (hE : 1 ≤ edgeCount G) {m' s : ℕ} (hm'Le : m' ≤ m) (hm'Dvd : n ∣ m')
    (hsLower : Real.sqrt (edgeCount G : ℝ) ≤ (s : ℝ))
    (hsUpper : (s : ℝ) ≤ 2 * Real.sqrt (edgeCount G : ℝ)) :
    ∀ j : ℕ,
      let res := graphEF1LayersTimed hn W G ord m' s j (AllocState.empty n m R)
      let st := res.ret
      st.Inv W ∧
        W.toMonotoneValuation.IsEF1 st.toAllocation ∧
        st.toAllocation.allocatedGoods = prefixSet ord (layerCutoff n m' s j) ∧
        (∀ b : Fin n, (st.bundles b).card = layerCutoff n m' s j / n) ∧
        (violations G st.toAllocation : ℝ) ≤
          ((edgesIn G (prefixSet ord (layerCutoff n m' s j))).ncard : ℝ) / n +
            (32 * (n : ℝ) +
              32 * ∑ i ∈ Finset.Icc 1 (j - 1),
                ((2 : ℝ) ^ (-(1 : ℝ) / ((n - 1 : ℕ) : ℝ))) ^ i) *
              (edgeCount G : ℝ) ^ (1 - (1 : ℝ) / ((2 * n - 2 : ℕ) : ℝ)) ∧
        res.time ≤
          j + (n ^ 4 + 4 * n ^ 2 + 4 * n + 1) * (prefixSet ord (layerCutoff n m' s j)).card +
            2 * n * ∑ g ∈ prefixSet ord (layerCutoff n m' s j), deg G g := by
  have hnPos : 0 < n := by omega
  have hEPos : (0 : ℝ) < edgeCount G := Nat.cast_pos.mpr (by omega)
  intro j
  induction j with
  | zero =>
    have hPref0 : prefixSet ord 0 = ∅ := by ext g; simp [prefixSet]
    dsimp only [graphEF1LayersTimed, layerCutoff]
    rw [hPref0]
    refine ⟨AllocState.empty_inv W,
      by rw [AllocState.empty_toAllocation]; exact W.toMonotoneValuation.isEF1_empty,
      by rw [AllocState.empty_toAllocation]; exact BundleAllocation.allocatedGoods_empty,
      fun b ↦ by simp [AllocState.empty_bundles], ?_, Nat.zero_le _⟩
    rw [AllocState.empty_toAllocation, violations_empty, Nat.cast_zero, edgesIn_empty_ncard,
      Nat.cast_zero, zero_div, zero_add]
    have hPow : 0 ≤ (edgeCount G : ℝ) ^ (1 - (1 : ℝ) / ((2 * n - 2 : ℕ) : ℝ)) :=
      Real.rpow_nonneg (le_of_lt hEPos) _
    simp only [Nat.zero_sub, Finset.Icc_eq_empty (by decide : ¬ 1 ≤ 0), Finset.sum_empty,
      mul_zero, add_zero]
    positivity
  | succ j ih =>
    set prevRes := graphEF1LayersTimed hn W G ord m' s j (AllocState.empty n m R)
    set st1 := prevRes.ret
    obtain ⟨hInv1, hEF11, hAlloc1, hCard1, hViol1, hTime1⟩ := ih
    let L_j := layerSet ord n m' s j
    let Δ_j := layerDelta n (edgeCount G) s j
    have hDisjL : Disjoint L_j st1.toAllocation.allocatedGoods := by
      rw [hAlloc1]
      exact disjoint_layerSet_prefixSet ord n m' s j
    have hDvdDiff : n ∣ (layerCutoff n m' s (j + 1) - layerCutoff n m' s j) :=
      Nat.dvd_sub (dvd_layerCutoff hm'Dvd (j + 1)) (dvd_layerCutoff hm'Dvd j)
    let k_j : ℕ := (layerCutoff n m' s (j + 1) - layerCutoff n m' s j) / n
    have hCardL : L_j.card = k_j * n := by
      rw [card_layerSet ord hm'Le j]
      dsimp only [k_j]
      exact (Nat.div_mul_cancel hDvdDiff).symm
    have hProfBound : (∀ g ∈ L_j, (deg G g : ℝ) ≤ Δ_j) ∨
        ((layerCutoff n m' s j / n + k_j : ℕ) : ℝ) ≤ Δ_j := by
      by_cases hj0 : j = 0
      · subst hj0
        right
        dsimp only [Δ_j, layerDelta, k_j, layerCutoff]
        simp only [↓reduceIte, Nat.zero_div, zero_add, Nat.sub_zero, pow_zero, one_mul]
        have hk0Le : min m' (n * s) / n ≤ s := by
          calc min m' (n * s) / n ≤ (n * s) / n := Nat.div_le_div_right (min_le_right _ _)
            _ = s := Nat.mul_div_cancel_left s hnPos
        exact_mod_cast hk0Le
      · left
        intro g hg
        rcases Finset.mem_image.mp hg with ⟨idx, hidx, rfl⟩
        obtain ⟨hGeCut, hLtCut⟩ := (Finset.mem_filter.mp hidx).2
        have hCutEq : layerCutoff n m' s j = 2 ^ (j - 1) * n * s := by
          cases j with
          | zero => exact absurd rfl hj0
          | succ j' =>
            dsimp only [layerCutoff] at hGeCut hLtCut ⊢
            by_cases hMin : m' ≤ 2 ^ j' * n * s
            · rw [min_eq_left hMin] at hGeCut
              have hLeM' : min m' (2 ^ (j' + 1) * n * s) ≤ m' := min_le_left _ _
              omega
            · exact min_eq_right (le_of_not_ge hMin)
        have hCutLeM : layerCutoff n m' s j ≤ m := (layerCutoff_le j).trans hm'Le
        have hMulDeg := mul_deg_le_two_mul_edgeCount G ord hAnti hCutLeM hGeCut
        rw [hCutEq] at hMulDeg
        have hMulDegR : ((2 : ℝ) ^ (j - 1) * (n : ℝ) * (s : ℝ)) * (deg G (ord idx) : ℝ) ≤
            2 * (edgeCount G : ℝ) := by
          exact_mod_cast hMulDeg
        have hDen2Pos : (0 : ℝ) < (2 : ℝ) ^ (j - 1) * (n : ℝ) := by positivity
        dsimp only [Δ_j, layerDelta]
        rw [ite_eq_right hj0, le_div_iff₀ hDen2Pos]
        have hSqrtSq : Real.sqrt (edgeCount G : ℝ) * Real.sqrt (edgeCount G : ℝ) =
            (edgeCount G : ℝ) := Real.mul_self_sqrt (le_of_lt hEPos)
        have hStep1 : (deg G (ord idx) : ℝ) * ((2 : ℝ) ^ (j - 1) * (n : ℝ)) *
            Real.sqrt (edgeCount G : ℝ) ≤ 2 * (edgeCount G : ℝ) := by
          calc (deg G (ord idx) : ℝ) * ((2 : ℝ) ^ (j - 1) * (n : ℝ)) *
                Real.sqrt (edgeCount G : ℝ)
              ≤ (deg G (ord idx) : ℝ) * ((2 : ℝ) ^ (j - 1) * (n : ℝ)) * (s : ℝ) := by
                have : 0 ≤ (deg G (ord idx) : ℝ) * ((2 : ℝ) ^ (j - 1) * (n : ℝ)) := by positivity
                exact mul_le_mul_of_nonneg_left hsLower this
            _ = ((2 : ℝ) ^ (j - 1) * (n : ℝ) * (s : ℝ)) * (deg G (ord idx) : ℝ) := by ring
            _ ≤ 2 * (edgeCount G : ℝ) := hMulDegR
        have hSqrtPos : 0 < Real.sqrt (edgeCount G : ℝ) := Real.sqrt_pos.mpr hEPos
        have hStep2 : (deg G (ord idx) : ℝ) * ((2 : ℝ) ^ (j - 1) * (n : ℝ)) *
            Real.sqrt (edgeCount G : ℝ) ≤
            2 * Real.sqrt (edgeCount G : ℝ) * Real.sqrt (edgeCount G : ℝ) := by
          linarith
        exact le_of_mul_le_mul_right hStep2 hSqrtPos
    have hDegSpec := degreeEF1Timed_spec hn W G (layerDelta_nonneg n (edgeCount G) s j)
      hInv1 hEF11 hCard1 hDisjL hCardL hProfBound
    set degRes := degreeEF1Timed hn W G Δ_j st1 L_j
    obtain ⟨hInv2, hEF12, hAlloc2, hCard2, hViol2, hTime2⟩ := hDegSpec
    have hUnionPref : st1.toAllocation.allocatedGoods ∪ L_j =
        prefixSet ord (layerCutoff n m' s (j + 1)) := by
      rw [hAlloc1]
      exact prefixSet_union_layerSet ord n m' s j
    dsimp only [graphEF1LayersTimed]
    refine ⟨hInv2, hEF12, hAlloc2.trans hUnionPref, ?_, ?_, ?_⟩
    · intro b
      rw [hCard2 b]
      dsimp only [k_j]
      have hMonoCut : layerCutoff n m' s j ≤ layerCutoff n m' s (j + 1) :=
        layerCutoff_mono (Nat.le_succ j)
      have hMul : (layerCutoff n m' s j / n +
          (layerCutoff n m' s (j + 1) - layerCutoff n m' s j) / n) * n =
          layerCutoff n m' s (j + 1) / n * n := by
        rw [Nat.add_mul, Nat.div_mul_cancel (dvd_layerCutoff hm'Dvd j),
          Nat.div_mul_cancel hDvdDiff, Nat.div_mul_cancel (dvd_layerCutoff hm'Dvd (j + 1))]
        omega
      exact Nat.eq_of_mul_eq_mul_right hnPos hMul
    · rw [hAlloc1, prefixSet_union_layerSet] at hViol2
      have hTele :
          ((edgesIn G (prefixSet ord (layerCutoff n m' s j))).ncard : ℝ) / n +
            (((edgesIn G (prefixSet ord (layerCutoff n m' s (j + 1)))).ncard : ℝ) -
              ((edgesIn G (prefixSet ord (layerCutoff n m' s j))).ncard : ℝ)) / n =
          ((edgesIn G (prefixSet ord (layerCutoff n m' s (j + 1)))).ncard : ℝ) / n := by
        ring
      by_cases hj0 : j = 0
      · subst hj0
        have hk0Le : k_j ≤ s := by
          dsimp only [k_j, layerCutoff]
          calc (min m' (2 ^ 0 * n * s) - 0) / n ≤ (n * s) / n := by
                simp only [Nat.sub_zero, pow_zero, one_mul]
                exact Nat.div_le_div_right (min_le_right _ _)
            _ = s := Nat.mul_div_cancel_left s hnPos
        have hL0 := layer0_additive_bound hn hE hsUpper hk0Le
        have hDelta0 : layerDelta n (edgeCount G) s 0 = (s : ℝ) := by simp [layerDelta]
        rw [hDelta0] at hViol2
        have hPref0 : prefixSet ord (layerCutoff n m' s 0) = ∅ := by
          ext g; simp [layerCutoff, prefixSet]
        have hEmptyViol : violations G st1.toAllocation = 0 :=
          violations_eq_zero_of_allocatedGoods_empty G (hAlloc1.trans hPref0)
        have hEdges0 : (edgesIn G (prefixSet ord (layerCutoff n m' s 0))).ncard = 0 := by
          rw [hPref0]; exact edgesIn_empty_ncard G
        rw [hEmptyViol, hEdges0, Nat.cast_zero, zero_add, sub_zero] at hViol2
        simp only [Nat.add_sub_cancel, Finset.Icc_eq_empty (by decide : ¬ 1 ≤ 0), Finset.sum_empty,
          mul_zero, add_zero]
        linarith
      · have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
        have hkJLe : k_j ≤ 2 ^ (j - 1) * s := by
          cases j with
          | zero => exact absurd rfl hj0
          | succ j' =>
            dsimp only [k_j, layerCutoff]
            have hDiffLe : min m' (2 ^ (j' + 1) * n * s) - min m' (2 ^ j' * n * s) ≤
                2 ^ j' * n * s := by
              have hTwo : 2 ^ (j' + 1) * n * s = 2 ^ j' * n * s + 2 ^ j' * n * s := by
                rw [pow_succ]; ring
              by_cases h1 : m' ≤ 2 ^ j' * n * s
              · rw [min_eq_left h1, min_eq_left (by omega : m' ≤ 2 ^ (j' + 1) * n * s)]
                omega
              · rw [min_eq_right (le_of_not_ge h1)]
                have hLe : min m' (2 ^ (j' + 1) * n * s) ≤ 2 ^ (j' + 1) * n * s := min_le_right _ _
                omega
            calc (min m' (2 ^ (j' + 1) * n * s) - min m' (2 ^ j' * n * s)) / n
                ≤ (2 ^ j' * n * s) / n := Nat.div_le_div_right hDiffLe
              _ = (2 ^ j' * s) * n / n := by ring_nf
              _ = 2 ^ j' * s := Nat.mul_div_cancel _ hnPos
        have hLJ := layerI_additive_bound hn hE hj1 hsUpper hkJLe
        have hIccStep : Finset.Icc 1 j = insert j (Finset.Icc 1 (j - 1)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hNotMem : j ∉ Finset.Icc 1 (j - 1) := by simp only [Finset.mem_Icc]; omega
        simp only [Nat.add_sub_cancel]
        rw [hIccStep, Finset.sum_insert hNotMem]
        linarith
    · have hCardAdd : (prefixSet ord (layerCutoff n m' s j)).card + L_j.card =
          (prefixSet ord (layerCutoff n m' s (j + 1))).card := by
        rw [← Finset.card_union_of_disjoint (disjoint_layerSet_prefixSet ord n m' s j).symm,
          prefixSet_union_layerSet]
      have hDegAdd : ∑ g ∈ prefixSet ord (layerCutoff n m' s j), deg G g +
          ∑ g ∈ L_j, deg G g =
          ∑ g ∈ prefixSet ord (layerCutoff n m' s (j + 1)), deg G g := by
        rw [← Finset.sum_union (disjoint_layerSet_prefixSet ord n m' s j).symm,
          prefixSet_union_layerSet]
      have hMulCard : (n ^ 4 + 4 * n ^ 2 + 4 * n + 1) *
            (prefixSet ord (layerCutoff n m' s j)).card +
          (n ^ 4 + 4 * n ^ 2 + 4 * n + 1) * L_j.card =
          (n ^ 4 + 4 * n ^ 2 + 4 * n + 1) *
            (prefixSet ord (layerCutoff n m' s (j + 1))).card := by
        rw [← mul_add, hCardAdd]
      have hMulDeg : 2 * n * ∑ g ∈ prefixSet ord (layerCutoff n m' s j), deg G g +
          2 * n * ∑ g ∈ L_j, deg G g =
          2 * n * ∑ g ∈ prefixSet ord (layerCutoff n m' s (j + 1)), deg G g := by
        rw [← mul_add, hDegAdd]
      change prevRes.time + 1 + degRes.time ≤ _
      omega

/-- **Algorithm 4 (`GraphEF1`, `alg:main`, `main.tex:427-441,461,480-488`)** (timed): computes a
complete, balanced, EF1 allocation for general additive valuations in `O(m + |E|)` time for every
constant `n ≥ 3`. Handles `m = 0`, `|E| = 0`, and `m % n ≠ 0` uniformly. -/
noncomputable def graphEF1Timed {n m : ℕ} {R : Type*}
    [AddCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R]
    (hn : 3 ≤ n) (W : AdditiveValuation n m R) (G : SimpleGraph (Fin m)) :
    TimeM ℕ (BundleAllocation n m) :=
  if m = 0 then
    ⟨BundleAllocation.empty, 0⟩
  else
    let sortRes := countingSortByDegTimed G
    let ord := sortRes.ret
    let m' := (m / n) * n
    let mainRes :=
      if edgeCount G = 0 then
        degreeEF1Timed hn W G 0 (AllocState.empty n m R) (prefixSet ord m')
      else
        let s := Nat.sqrt (edgeCount G - 1) + 1
        let T := Nat.clog 2 m
        graphEF1LayersTimed hn W G ord m' s (T + 1) (AllocState.empty n m R)
    let finRes := finishRemainderTimed W mainRes.ret
    ⟨finRes.ret, sortRes.time + mainRes.time + finRes.time⟩

/-- Pure allocation returned by `GraphEF1` (`alg:main`). -/
noncomputable def graphEF1 {n m : ℕ} {R : Type*}
    [AddCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R]
    (hn : 3 ≤ n) (W : AdditiveValuation n m R) (G : SimpleGraph (Fin m)) :
    BundleAllocation n m :=
  (graphEF1Timed hn W G).ret

/-- `graphEF1` is the return value of `graphEF1Timed`. -/
theorem graphEF1_eq_ret {n m : ℕ} {R : Type*}
    [AddCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R]
    (hn : 3 ≤ n) (W : AdditiveValuation n m R) (G : SimpleGraph (Fin m)) :
    graphEF1 hn W G = (graphEF1Timed hn W G).ret := by rfl

/-- Explicit constant `C(n) = 36 * n + 32 / (1 - 2^(-1/(n-1)))` appearing in Theorem `thm:general`
(`main.tex:445`). -/
noncomputable def graphEF1Const (n : ℕ) : ℝ :=
  36 * (n : ℝ) + 32 / (1 - (2 : ℝ) ^ (-(1 : ℝ) / ((n - 1 : ℕ) : ℝ)))

theorem graphEF1Const_nonneg {n : ℕ} (hn : 3 ≤ n) : 0 ≤ graphEF1Const n := by
  dsimp only [graphEF1Const]
  have hnm1 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
  have hNeg : -(1 : ℝ) / ((n - 1 : ℕ) : ℝ) < 0 := div_neg_of_neg_of_pos (by norm_num) hnm1
  have hLt1 : (2 : ℝ) ^ (-(1 : ℝ) / ((n - 1 : ℕ) : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hNeg
  have hDenPos : 0 < 1 - (2 : ℝ) ^ (-(1 : ℝ) / ((n - 1 : ℕ) : ℝ)) := by linarith
  positivity

private theorem clog_two_le_self (m : ℕ) : Nat.clog 2 m ≤ m := by
  rcases m with _ | _ | m
  · simp
  · simp
  · exact (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (le_of_lt Nat.lt_two_pow_self)

/-- **Theorem (`thm:general`, `main.tex:443-446`)** (explicit form for `graphEF1`): for every
`n ≥ 3`, `m : ℕ`, additive valuation `W`, and conflict graph `G`, `graphEF1 hn W G` is complete,
balanced, EF1, and incurs at most
`|E| / n + graphEF1Const n * |E| ^ (1 - 1 / (2n - 2))` conflict violations. -/
theorem graphEF1_spec {n m : ℕ} {R : Type*}
    [AddCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R]
    (hn : 3 ≤ n) (W : AdditiveValuation n m R) (G : SimpleGraph (Fin m)) :
    let A := graphEF1 hn W G
    A.IsComplete ∧
      IsBalanced A ∧
      W.toMonotoneValuation.IsEF1 A ∧
      (violations G A : ℝ) ≤
        (edgeCount G : ℝ) / n +
          graphEF1Const n * (edgeCount G : ℝ) ^ (1 - (1 : ℝ) / ((2 * n - 2 : ℕ) : ℝ)) := by
  have hnPos : 0 < n := by omega
  have hnPosR : (0 : ℝ) < n := Nat.cast_pos.mpr hnPos
  by_cases hm0 : m = 0
  · subst hm0
    have hEq : graphEF1 hn W G = BundleAllocation.empty := by
      simp [graphEF1, graphEF1Timed]
    dsimp only
    rw [hEq]
    have hComp : (BundleAllocation.empty : BundleAllocation n 0).IsComplete := fun g ↦ Fin.elim0 g
    have hBal : IsBalanced (BundleAllocation.empty : BundleAllocation n 0) :=
      isBalanced_of_const_card 0 fun _ ↦ rfl
    refine ⟨hComp, hBal, W.toMonotoneValuation.isEF1_empty, ?_⟩
    rw [violations_empty G, Nat.cast_zero]
    have hC0 := graphEF1Const_nonneg hn
    have hPow0 : 0 ≤ (edgeCount G : ℝ) ^ (1 - (1 : ℝ) / ((2 * n - 2 : ℕ) : ℝ)) :=
      Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hDiv0 : 0 ≤ (edgeCount G : ℝ) / n := by positivity
    nlinarith
  · set sortRes := countingSortByDegTimed G
    set ord := sortRes.ret
    have hAnti : Antitone (fun i : Fin m ↦ deg G (ord i)) := (countingSortByDegTimed_spec G).1
    let m' : ℕ := (m / n) * n
    have hm'Le : m' ≤ m := by
      dsimp only [m']; rw [Nat.mul_comm]; exact Nat.mul_div_le m n
    have hm'Eq : m' = m - m % n := by
      have := Nat.div_add_mod m n
      dsimp only [m']; rw [Nat.mul_comm]; omega
    have hm'Dvd : n ∣ m' := ⟨m / n, by dsimp [m']; ring⟩
    by_cases hE0 : edgeCount G = 0
    · have hDeg0 : ∀ v : Fin m, deg G v = 0 := fun v ↦ by
        have hSum := sum_deg_eq_two_mul_edgeCount G
        rw [hE0, mul_zero] at hSum
        exact Finset.sum_eq_zero_iff.mp hSum v (Finset.mem_univ v)
      have hEmptyDisj : Disjoint (prefixSet ord m')
          (AllocState.empty n m R).toAllocation.allocatedGoods := by
        rw [AllocState.empty_toAllocation]; simp
      have hEmptyEF1 : W.toMonotoneValuation.IsEF1 (AllocState.empty n m R).toAllocation := by
        rw [AllocState.empty_toAllocation]; exact W.toMonotoneValuation.isEF1_empty
      have hDegRes := degreeEF1Timed_spec hn W G le_rfl (c := 0) (k := m / n)
        (AllocState.empty_inv W) hEmptyEF1 (fun b ↦ by simp [AllocState.empty_bundles])
        hEmptyDisj (card_prefixSet ord hm'Le) (Or.inl fun g _ ↦ by simp [hDeg0 g])
      set st1 := (degreeEF1Timed hn W G 0 (AllocState.empty n m R) (prefixSet ord m')).ret
      obtain ⟨hInv1, hEF11, hAlloc1, hCard1, _, _⟩ := hDegRes
      have hAlloc1Card : st1.toAllocation.allocatedGoods.card = m - m % n := by
        rw [hAlloc1, AllocState.empty_toAllocation, BundleAllocation.allocatedGoods_empty,
          Finset.empty_union, card_prefixSet ord hm'Le, hm'Eq]
      have hFin := finishRemainderTimed_spec hnPos W G hInv1 hEF11 hCard1 hAlloc1Card
      have hRetEq : graphEF1 hn W G = (finishRemainderTimed W st1).ret := by
        dsimp only [graphEF1, graphEF1Timed]
        rw [ite_eq_right hm0]
        simp only [hE0, ↓reduceIte, sortRes, ord, m', st1]
      dsimp only
      rw [hRetEq]
      refine ⟨hFin.1, hFin.2.1, hFin.2.2.1, ?_⟩
      have hViolZero : violations G (finishRemainderTimed W st1).ret = 0 := by
        have hLe := violations_le_edgeCount G (finishRemainderTimed W st1).ret
        omega
      rw [hViolZero, hE0, Nat.cast_zero, zero_div, zero_add]
      exact mul_nonneg (graphEF1Const_nonneg hn) (Real.rpow_nonneg le_rfl _)
    · have hE1 : 1 ≤ edgeCount G := Nat.pos_of_ne_zero hE0
      have hEPos : (0 : ℝ) < edgeCount G := Nat.cast_pos.mpr hE1
      let s : ℕ := Nat.sqrt (edgeCount G - 1) + 1
      let T : ℕ := Nat.clog 2 m
      obtain ⟨hsLower, hsUpper⟩ := sqrt_ceil_bounds hE1
      have hLaySpec := graphEF1LayersTimed_spec hn W G ord hAnti hE1 hm'Le hm'Dvd hsLower hsUpper
        (T + 1)
      set st1 := (graphEF1LayersTimed hn W G ord m' s (T + 1) (AllocState.empty n m R)).ret
      obtain ⟨hInv1, hEF11, hAlloc1, hCard1, hViol1, _⟩ := hLaySpec
      have hCutFull : layerCutoff n m' s (T + 1) = m' := by
        dsimp only [layerCutoff]
        refine min_eq_left ?_
        have h1 : m ≤ 2 ^ T := Nat.le_pow_clog (by decide : 1 < 2) m
        have h2 : 1 ≤ n * s := Nat.mul_pos hnPos (Nat.succ_pos _)
        calc m' ≤ m := hm'Le
          _ ≤ 2 ^ T := h1
          _ = 2 ^ T * 1 := (mul_one _).symm
          _ ≤ 2 ^ T * (n * s) := Nat.mul_le_mul_left _ h2
          _ = 2 ^ T * n * s := by ring
      rw [hCutFull] at hAlloc1 hCard1 hViol1
      have hAlloc1Card : st1.toAllocation.allocatedGoods.card = m - m % n := by
        rw [hAlloc1, card_prefixSet ord hm'Le, hm'Eq]
      have hFin := finishRemainderTimed_spec hnPos W G hInv1 hEF11 hCard1 hAlloc1Card
      have hRetEq : graphEF1 hn W G = (finishRemainderTimed W st1).ret := by
        dsimp only [graphEF1, graphEF1Timed]
        rw [ite_eq_right hm0]
        simp only [hE0, ↓reduceIte, sortRes, ord, m', s, T, st1]
      dsimp only
      rw [hRetEq]
      refine ⟨hFin.1, hFin.2.1, hFin.2.2.1, ?_⟩
      let q : ℝ := (2 : ℝ) ^ (-(1 : ℝ) / ((n - 1 : ℕ) : ℝ))
      have hqPos : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
      have hnm1Pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
      have hqLt1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
        (div_neg_of_neg_of_pos (by norm_num) hnm1Pos)
      have hGeomLe : ∑ i ∈ Finset.Icc 1 T, q ^ i ≤ 1 / (1 - q) := by
        have hSub : Finset.Icc 1 T ⊆ Finset.range (T + 1) := fun x hx ↦ by
          rw [Finset.mem_Icc] at hx; rw [Finset.mem_range]; omega
        calc ∑ i ∈ Finset.Icc 1 T, q ^ i
            ≤ ∑ i ∈ Finset.range (T + 1), q ^ i :=
              Finset.sum_le_sum_of_subset_of_nonneg hSub fun i _ _ ↦ pow_nonneg (le_of_lt hqPos) i
          _ = (q ^ (T + 1) - 1) / (q - 1) := geom_sum_eq (ne_of_lt hqLt1) (T + 1)
          _ = (1 - q ^ (T + 1)) / (1 - q) := by
              have hne : 1 - q ≠ 0 := by linarith
              have hne' : q - 1 ≠ 0 := by linarith
              field_simp [hne, hne']; ring
          _ ≤ 1 / (1 - q) := by
              refine div_le_div_of_nonneg_right ?_ (by linarith)
              have : 0 ≤ q ^ (T + 1) := pow_nonneg (le_of_lt hqPos) _
              linarith
      have hEPowNonneg : 0 ≤ (edgeCount G : ℝ) ^ (1 - (1 : ℝ) / ((2 * n - 2 : ℕ) : ℝ)) :=
        Real.rpow_nonneg (le_of_lt hEPos) _
      by_cases hmLtN : m < n
      · have hm'0 : m' = 0 := by dsimp only [m']; rw [Nat.div_eq_of_lt hmLtN, zero_mul]
        have hPref0 : prefixSet ord m' = ∅ := by rw [hm'0]; ext g; simp [prefixSet]
        have hV0 : violations G (finishRemainderTimed W st1).ret = 0 :=
          hFin.2.2.2.2.1 (hAlloc1.trans hPref0)
        rw [hV0, Nat.cast_zero]
        have hC0 := graphEF1Const_nonneg hn
        have hDiv0 : 0 ≤ (edgeCount G : ℝ) / n := by positivity
        nlinarith
      · have hmGeN : n ≤ m := Nat.le_of_not_lt hmLtN
        have hTwoM' : m ≤ 2 * m' := by
          have hDiv1 : 1 ≤ m / n := Nat.div_pos hmGeN hnPos
          have hModLt : m % n < n := Nat.mod_lt m hnPos
          have hM'GeN : n ≤ m' := by
            dsimp only [m']
            calc n = 1 * n := (one_mul n).symm
              _ ≤ (m / n) * n := Nat.mul_le_mul_right n hDiv1
          omega
        have hRemDegEach : ∀ g ∈ Finset.univ \ st1.toAllocation.allocatedGoods,
            (deg G g : ℝ) ≤ 4 * Real.sqrt (edgeCount G : ℝ) := by
          intro g hg
          rw [hAlloc1] at hg
          have hNotPref : g ∉ prefixSet ord m' := (Finset.mem_sdiff.mp hg).2
          let idx : Fin m := ord.symm g
          have hIdxGe : m' ≤ idx.val := by
            by_contra hlt
            apply hNotPref
            exact Finset.mem_image.mpr ⟨idx, Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, Nat.lt_of_not_ge hlt⟩, ord.apply_symm_apply g⟩
          have hMulDeg := mul_deg_le_two_mul_edgeCount G ord hAnti hm'Le hIdxGe
          rw [ord.apply_symm_apply g] at hMulDeg
          have hMulM : m * deg G g ≤ 4 * edgeCount G := by
            calc m * deg G g ≤ (2 * m') * deg G g := Nat.mul_le_mul_right _ hTwoM'
              _ = 2 * (m' * deg G g) := by ring
              _ ≤ 2 * (2 * edgeCount G) := Nat.mul_le_mul_left 2 hMulDeg
              _ = 4 * edgeCount G := by ring
          have hMulMR : (m : ℝ) * (deg G g : ℝ) ≤ 4 * (edgeCount G : ℝ) := by
            exact_mod_cast hMulM
          have hSqrtLeM : Real.sqrt (edgeCount G : ℝ) ≤ (m : ℝ) := by
            calc Real.sqrt (edgeCount G : ℝ)
                ≤ Real.sqrt ((m : ℝ) ^ 2) := Real.sqrt_le_sqrt (edgeCount_le_sq_real G)
              _ = (m : ℝ) := Real.sqrt_sq (Nat.cast_nonneg m)
          have hSqrtPos : 0 < Real.sqrt (edgeCount G : ℝ) := Real.sqrt_pos.mpr hEPos
          have hStep : Real.sqrt (edgeCount G : ℝ) * (deg G g : ℝ) ≤
              Real.sqrt (edgeCount G : ℝ) * (4 * Real.sqrt (edgeCount G : ℝ)) := by
            have hSq : Real.sqrt (edgeCount G : ℝ) * Real.sqrt (edgeCount G : ℝ) =
                (edgeCount G : ℝ) := Real.mul_self_sqrt (le_of_lt hEPos)
            calc Real.sqrt (edgeCount G : ℝ) * (deg G g : ℝ)
                ≤ (m : ℝ) * (deg G g : ℝ) := mul_le_mul_of_nonneg_right hSqrtLeM (Nat.cast_nonneg _)
              _ ≤ 4 * (edgeCount G : ℝ) := hMulMR
              _ = Real.sqrt (edgeCount G : ℝ) * (4 * Real.sqrt (edgeCount G : ℝ)) := by linarith
          exact le_of_mul_le_mul_left hStep hSqrtPos
        have hSqrtLePow : Real.sqrt (edgeCount G : ℝ) ≤
            (edgeCount G : ℝ) ^ (1 - (1 : ℝ) / ((2 * n - 2 : ℕ) : ℝ)) := by
          rw [Real.sqrt_eq_rpow]
          refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hE1) ?_
          have h4 : (4 : ℝ) ≤ ((2 * n - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ 2 * n - 2)
          have hQuarter : (1 : ℝ) / ((2 * n - 2 : ℕ) : ℝ) ≤ 1 / 4 := by
            rw [div_le_div_iff₀ (by linarith) (by norm_num)]
            linarith
          linarith
        have hRemCard : (Finset.univ \ st1.toAllocation.allocatedGoods).card = m % n := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
            Fintype.card_fin, hAlloc1Card]
          have := Nat.mod_le m n
          omega
        have hRemSum :
            (∑ g ∈ Finset.univ \ st1.toAllocation.allocatedGoods, (deg G g : ℝ)) ≤
              4 * (n : ℝ) * (edgeCount G : ℝ) ^ (1 - (1 : ℝ) / ((2 * n - 2 : ℕ) : ℝ)) := by
          calc ∑ g ∈ Finset.univ \ st1.toAllocation.allocatedGoods, (deg G g : ℝ)
              ≤ ∑ _g ∈ Finset.univ \ st1.toAllocation.allocatedGoods,
                  (4 * (edgeCount G : ℝ) ^ (1 - (1 : ℝ) / ((2 * n - 2 : ℕ) : ℝ))) :=
                Finset.sum_le_sum fun g hg ↦ (hRemDegEach g hg).trans (by linarith)
            _ = ((m % n : ℕ) : ℝ) *
                  (4 * (edgeCount G : ℝ) ^ (1 - (1 : ℝ) / ((2 * n - 2 : ℕ) : ℝ))) := by
                simp [hRemCard]
            _ ≤ (n : ℝ) * (4 * (edgeCount G : ℝ) ^ (1 - (1 : ℝ) / ((2 * n - 2 : ℕ) : ℝ))) :=
                mul_le_mul_of_nonneg_right
                  (Nat.cast_le.mpr (le_of_lt (Nat.mod_lt m hnPos))) (by positivity)
            _ = 4 * (n : ℝ) * (edgeCount G : ℝ) ^ (1 - (1 : ℝ) / ((2 * n - 2 : ℕ) : ℝ)) := by ring
        have hViolFinR : (violations G (finishRemainderTimed W st1).ret : ℝ) ≤
            (violations G st1.toAllocation : ℝ) +
              ∑ g ∈ Finset.univ \ st1.toAllocation.allocatedGoods, (deg G g : ℝ) := by
          exact_mod_cast hFin.2.2.2.1
        have hEdgesLe : ((edgesIn G (prefixSet ord m')).ncard : ℝ) / n ≤
            (edgeCount G : ℝ) / n :=
          div_le_div_of_nonneg_right (Nat.cast_le.mpr (edgesIn_ncard_le_edgeCount G _))
            (le_of_lt hnPosR)
        simp only [Nat.add_sub_cancel] at hViol1
        have hGeomMul :
            (32 * (n : ℝ) + 32 * ∑ i ∈ Finset.Icc 1 T, q ^ i) *
              (edgeCount G : ℝ) ^ (1 - (1 : ℝ) / ((2 * n - 2 : ℕ) : ℝ)) ≤
            (32 * (n : ℝ) + 32 / (1 - q)) *
              (edgeCount G : ℝ) ^ (1 - (1 : ℝ) / ((2 * n - 2 : ℕ) : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ hEPowNonneg
          have h32 := mul_le_mul_of_nonneg_left hGeomLe (by norm_num : (0 : ℝ) ≤ 32)
          have hEq : 32 * (1 / (1 - q)) = 32 / (1 - q) := by ring
          linarith
        dsimp only [graphEF1Const]
        change (violations G (finishRemainderTimed W st1).ret : ℝ) ≤
          (edgeCount G : ℝ) / n +
            (36 * (n : ℝ) + 32 / (1 - q)) *
              (edgeCount G : ℝ) ^ (1 - (1 : ℝ) / ((2 * n - 2 : ℕ) : ℝ))
        linarith

/-- **Theorem (`thm:general`, `main.tex:443-446`)** (existential asymptotic form): for any constant
`n ≥ 3`, there exists `C ≥ 0` such that for every `m : ℕ`, additive valuation profile `W`, and
conflict graph `G`, there exists a complete, balanced, EF1 allocation with at most
`|E| / n + C · |E| ^ (1 - 1 / (2n - 2))` conflict violations. -/
theorem general_additive_ef1_exists {n : ℕ} (hn : 3 ≤ n) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {R : Type*} [AddCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R]
        (m : ℕ) (W : AdditiveValuation n m R) (G : SimpleGraph (Fin m)),
        ∃ A : BundleAllocation n m,
          A.IsComplete ∧ IsBalanced A ∧ W.toMonotoneValuation.IsEF1 A ∧
            (violations G A : ℝ) ≤
              (edgeCount G : ℝ) / n +
                C * (edgeCount G : ℝ) ^ (1 - (1 : ℝ) / ((2 * n - 2 : ℕ) : ℝ)) :=
  ⟨graphEF1Const n, graphEF1Const_nonneg hn, fun _ W G ↦ ⟨graphEF1 hn W G, graphEF1_spec hn W G⟩⟩

/-- **Theorem (`main.tex:480-482`)**: for every constant `n ≥ 3`, `GraphEF1` runs in `O(m + |E|)`
time (specifically, at most `(2*n^4 + 7*n^2 + 5*n + 7) * (m + edgeCount G)` ticks). -/
theorem graphEF1_linear_time {n : ℕ} (hn : 3 ≤ n) :
    ∃ C : ℕ,
      ∀ {R : Type*} [AddCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R]
        (m : ℕ) (W : AdditiveValuation n m R) (G : SimpleGraph (Fin m)),
        (graphEF1Timed hn W G).time ≤ C * (m + edgeCount G) := by
  refine ⟨2 * n ^ 4 + 7 * n ^ 2 + 5 * n + 7, ?_⟩
  intro R _ _ _ m W G
  have hnPos : 0 < n := by omega
  by_cases hm0 : m = 0
  · subst hm0
    simp [graphEF1Timed]
  · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
    set sortRes := countingSortByDegTimed G
    set ord := sortRes.ret
    obtain ⟨hAnti, hSortTime⟩ := countingSortByDegTimed_spec G
    let m' : ℕ := (m / n) * n
    have hm'Le : m' ≤ m := by
      dsimp only [m']; rw [Nat.mul_comm]; exact Nat.mul_div_le m n
    have hm'Eq : m' = m - m % n := by
      have := Nat.div_add_mod m n
      dsimp only [m']; rw [Nat.mul_comm]; omega
    have hm'Dvd : n ∣ m' := ⟨m / n, by dsimp [m']; ring⟩
    have hDegSumLe : ∀ S : Finset (Fin m), ∑ g ∈ S, deg G g ≤ 2 * edgeCount G := fun S ↦ by
      rw [← sum_deg_eq_two_mul_edgeCount G]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ S)
    have hFinBound : ∀ (s : AllocState n m R) (c : ℕ),
        s.Inv W → W.toMonotoneValuation.IsEF1 s.toAllocation →
        (∀ b : Fin n, (s.bundles b).card = c) →
        s.toAllocation.allocatedGoods.card = m - m % n →
        (finishRemainderTimed W s).time ≤ (n ^ 4 + 3 * n ^ 2 + n) * m := by
      intro s c hI hE hCB hAC
      have hF := (finishRemainderTimed_spec hnPos W G hI hE hCB hAC).2.2.2.2.2
      have hIteLe : (if m % n = 0 then 0 else n ^ 4 + 3 * n ^ 2 + n) ≤
          n ^ 4 + 3 * n ^ 2 + n := by
        split_ifs
        · exact Nat.zero_le _
        · exact le_rfl
      calc (finishRemainderTimed W s).time
          ≤ n ^ 4 + 3 * n ^ 2 + n := hF.trans hIteLe
        _ = (n ^ 4 + 3 * n ^ 2 + n) * 1 := (mul_one _).symm
        _ ≤ (n ^ 4 + 3 * n ^ 2 + n) * m := Nat.mul_le_mul_left _ hm1
    by_cases hE0 : edgeCount G = 0
    · have hDeg0 : ∀ v : Fin m, deg G v = 0 := fun v ↦ by
        have hSum := sum_deg_eq_two_mul_edgeCount G
        rw [hE0, mul_zero] at hSum
        exact Finset.sum_eq_zero_iff.mp hSum v (Finset.mem_univ v)
      have hEmptyDisj : Disjoint (prefixSet ord m')
          (AllocState.empty n m R).toAllocation.allocatedGoods := by
        rw [AllocState.empty_toAllocation]; simp
      have hEmptyEF1 : W.toMonotoneValuation.IsEF1 (AllocState.empty n m R).toAllocation := by
        rw [AllocState.empty_toAllocation]; exact W.toMonotoneValuation.isEF1_empty
      have hDegRes := degreeEF1Timed_spec hn W G le_rfl (c := 0) (k := m / n)
        (AllocState.empty_inv W) hEmptyEF1 (fun b ↦ by simp [AllocState.empty_bundles])
        hEmptyDisj (card_prefixSet ord hm'Le) (Or.inl fun g _ ↦ by simp [hDeg0 g])
      set degRes := degreeEF1Timed hn W G 0 (AllocState.empty n m R) (prefixSet ord m')
      obtain ⟨hInv1, hEF11, hAlloc1, hCard1, _, hDegTime⟩ := hDegRes
      have hAlloc1Card : degRes.ret.toAllocation.allocatedGoods.card = m - m % n := by
        rw [hAlloc1, AllocState.empty_toAllocation, BundleAllocation.allocatedGoods_empty,
          Finset.empty_union, card_prefixSet ord hm'Le, hm'Eq]
      have hFinT := hFinBound degRes.ret (0 + m / n) hInv1 hEF11 hCard1 hAlloc1Card
      have hTimeEq : (graphEF1Timed hn W G).time =
          sortRes.time + degRes.time + (finishRemainderTimed W degRes.ret).time := by
        dsimp only [graphEF1Timed]
        rw [ite_eq_right hm0]
        simp only [hE0, ↓reduceIte, sortRes, ord, m', degRes]
      rw [hTimeEq, hSortTime]
      have hDegTimeLe : degRes.time ≤ (n ^ 4 + 4 * n ^ 2 + 4 * n + 1) * m := by
        have hSum0 : ∑ g ∈ prefixSet ord m', deg G g = 0 :=
          Finset.sum_eq_zero fun g _ ↦ hDeg0 g
        rw [card_prefixSet ord hm'Le, hSum0, mul_zero, add_zero] at hDegTime
        exact hDegTime.trans (Nat.mul_le_mul_left _ hm'Le)
      have hTotal : (4 * m + 2 * edgeCount G) + (n ^ 4 + 4 * n ^ 2 + 4 * n + 1) * m +
          (n ^ 4 + 3 * n ^ 2 + n) * m ≤
          (2 * n ^ 4 + 7 * n ^ 2 + 5 * n + 7) * (m + edgeCount G) := by
        rw [hE0]; nlinarith
      omega
    · have hE1 : 1 ≤ edgeCount G := Nat.pos_of_ne_zero hE0
      let s : ℕ := Nat.sqrt (edgeCount G - 1) + 1
      let T : ℕ := Nat.clog 2 m
      obtain ⟨hsLower, hsUpper⟩ := sqrt_ceil_bounds hE1
      have hLaySpec := graphEF1LayersTimed_spec hn W G ord hAnti hE1 hm'Le hm'Dvd hsLower hsUpper
        (T + 1)
      set layRes := graphEF1LayersTimed hn W G ord m' s (T + 1) (AllocState.empty n m R)
      obtain ⟨hInv1, hEF11, hAlloc1, hCard1, _, hLayTime⟩ := hLaySpec
      have hCutFull : layerCutoff n m' s (T + 1) = m' := by
        dsimp only [layerCutoff]
        refine min_eq_left ?_
        have h1 : m ≤ 2 ^ T := Nat.le_pow_clog (by decide : 1 < 2) m
        have h2 : 1 ≤ n * s := Nat.mul_pos hnPos (Nat.succ_pos _)
        calc m' ≤ m := hm'Le
          _ ≤ 2 ^ T := h1
          _ = 2 ^ T * 1 := (mul_one _).symm
          _ ≤ 2 ^ T * (n * s) := Nat.mul_le_mul_left _ h2
          _ = 2 ^ T * n * s := by ring
      rw [hCutFull] at hAlloc1 hCard1 hLayTime
      have hAlloc1Card : layRes.ret.toAllocation.allocatedGoods.card = m - m % n := by
        rw [hAlloc1, card_prefixSet ord hm'Le, hm'Eq]
      have hFinT := hFinBound layRes.ret (m' / n) hInv1 hEF11 hCard1 hAlloc1Card
      have hTimeEq : (graphEF1Timed hn W G).time =
          sortRes.time + layRes.time + (finishRemainderTimed W layRes.ret).time := by
        dsimp only [graphEF1Timed]
        rw [ite_eq_right hm0]
        simp only [hE0, ↓reduceIte, sortRes, ord, m', s, T, layRes]
      have hTLe : T + 1 ≤ 2 * m := by
        have := clog_two_le_self m
        omega
      have hCardLeM : (prefixSet ord m').card ≤ m := by
        rw [card_prefixSet ord hm'Le]; exact hm'Le
      have hLayLe : layRes.time ≤
          2 * m + (n ^ 4 + 4 * n ^ 2 + 4 * n + 1) * m + 4 * n * edgeCount G := by
        have h1 := Nat.mul_le_mul_left (n ^ 4 + 4 * n ^ 2 + 4 * n + 1) hCardLeM
        have h2 := Nat.mul_le_mul_left (2 * n) (hDegSumLe (prefixSet ord m'))
        have hMul4 : 2 * n * (2 * edgeCount G) = 4 * n * edgeCount G := by ring
        omega
      rw [hTimeEq, hSortTime]
      have hCoef : 4 * n + 2 ≤ 2 * n ^ 4 + 7 * n ^ 2 + 5 * n + 7 := by nlinarith
      have hFinal :
          (4 * m + 2 * edgeCount G) +
            (2 * m + (n ^ 4 + 4 * n ^ 2 + 4 * n + 1) * m + 4 * n * edgeCount G) +
            (n ^ 4 + 3 * n ^ 2 + n) * m ≤
          (2 * n ^ 4 + 7 * n ^ 2 + 5 * n + 7) * (m + edgeCount G) := by
        have hM : (4 + 2 + (n ^ 4 + 4 * n ^ 2 + 4 * n + 1) + (n ^ 4 + 3 * n ^ 2 + n)) * m =
            (2 * n ^ 4 + 7 * n ^ 2 + 5 * n + 7) * m := by ring
        have hEBound : (4 * n + 2) * edgeCount G ≤
            (2 * n ^ 4 + 7 * n ^ 2 + 5 * n + 7) * edgeCount G :=
          Nat.mul_le_mul_right _ hCoef
        nlinarith
      omega

/-! ### Non-Degenerate Joint Non-Vacuity Witnesses -/

/-- Concrete cycle graph `C_6` on `Fin 6` (`6` edges, `2`-regular). -/
private def cycleGraph6 : SimpleGraph (Fin 6) where
  Adj u v := (u.val + 1) % 6 = v.val ∨ (v.val + 1) % 6 = u.val
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by rcases h with h | h <;> omega⟩

/-- Concrete non-identical additive valuation for `n = 3` agents and `m = 6` goods over `ℝ`. -/
private def nonIdenticalVal36 : AdditiveValuation 3 6 ℝ where
  weight i g := (i.val + 1 : ℝ) * (g.val + 1 : ℝ) + (((i.val + g.val) % 3 : ℕ) : ℝ)
  weight_nonneg i g := by positivity

/-- Concrete non-identical additive valuation for `n = 2` agents and `m = 6` goods over `ℝ`. -/
private def nonIdenticalVal26 : AdditiveValuation 2 6 ℝ where
  weight i g := if i.val = 0 then (g.val + 1 : ℝ) else (6 - g.val : ℝ)
  weight_nonneg i g := by
    split_ifs
    · positivity
    · have : (g.val : ℝ) ≤ 6 := by exact_mod_cast le_of_lt g.isLt
      linarith

/-- Concrete identical additive valuation for `n = 3` agents and `m = 6` goods over `ℝ`. -/
private def identicalVal36 : AdditiveValuation 3 6 ℝ where
  weight _ g := (g.val + 1 : ℝ)
  weight_nonneg _ _ := by positivity

/-- Concrete disjoint union of two triangles `K_3 ⊔ K_3` on `Fin 6`. -/
private def twoTriangles6 : SimpleGraph (Fin 6) where
  Adj u v := u ≠ v ∧ (u.val < 3 ↔ v.val < 3)
  symm := ⟨fun _ _ ⟨hne, hiff⟩ ↦ ⟨hne.symm, hiff.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

private theorem edgeCount_cycleGraph6_pos : 0 < edgeCount cycleGraph6 := by
  rw [edgeCount_eq_ncard]
  refine (Set.ncard_pos (Set.toFinite _)).mpr ?_
  exact ⟨s(⟨0, by omega⟩, ⟨1, by omega⟩), Or.inl (by decide)⟩

/-- Joint non-vacuity witness for `graphEF1_spec` (`thm:general`) on a non-degenerate `n = 3,
m = 6` instance with strictly distinct additive valuations and nontrivial conflict graph `C_6`. -/
theorem witness_graphEF1_nonvacuous :
    ∃ (W : AdditiveValuation 3 6 ℝ) (G : SimpleGraph (Fin 6)),
      ¬ IsIdentical W ∧
      0 < edgeCount G ∧
      let A := graphEF1 (by omega : 3 ≤ 3) W G
      A.IsComplete ∧ IsBalanced A ∧ W.toMonotoneValuation.IsEF1 A ∧
        (violations G A : ℝ) ≤
          (edgeCount G : ℝ) / 3 +
            graphEF1Const 3 *
              (edgeCount G : ℝ) ^ (1 - (1 : ℝ) / ((2 * 3 - 2 : ℕ) : ℝ)) := by
  refine ⟨nonIdenticalVal36, cycleGraph6, ?_, edgeCount_cycleGraph6_pos,
    graphEF1_spec (by omega) nonIdenticalVal36 cycleGraph6⟩
  intro hId
  have h01 := congrFun (isIdentical_iff.mp hId ⟨0, by omega⟩ ⟨1, by omega⟩) ⟨0, by omega⟩
  dsimp only [nonIdenticalVal36] at h01
  norm_num at h01

/-- Joint non-vacuity witness for `cyclicShiftRR_spec` (Section 4) and `twoAgentsCutAndChoose_spec`
(`thm:two-agents`) on non-degenerate `m = 6` instances with conflict graph `C_6`. -/
theorem witness_section4_nonvacuous :
    ∃ (W₃ : AdditiveValuation 3 6 ℝ) (W₂ : AdditiveValuation 2 6 ℝ) (G : SimpleGraph (Fin 6)),
      IsIdentical W₃ ∧
      ¬ IsIdentical W₂ ∧
      0 < edgeCount G ∧
      ((cyclicShiftRR (by omega) W₃ G).IsComplete ∧ IsBalanced (cyclicShiftRR (by omega) W₃ G) ∧
        W₃.toMonotoneValuation.IsEF1 (cyclicShiftRR (by omega) W₃ G) ∧
        (violations G (cyclicShiftRR (by omega) W₃ G) : ℝ) ≤ (edgeCount G : ℝ) / 3) ∧
      ((twoAgentsCutAndChoose W₂ G).IsComplete ∧ IsBalanced (twoAgentsCutAndChoose W₂ G) ∧
        W₂.toMonotoneValuation.IsEF1 (twoAgentsCutAndChoose W₂ G) ∧
        (violations G (twoAgentsCutAndChoose W₂ G) : ℝ) ≤ (edgeCount G : ℝ) / 2) := by
  have hId : IsIdentical identicalVal36 := isIdentical_iff.mpr fun _ _ ↦ rfl
  have hNotId : ¬ IsIdentical nonIdenticalVal26 := by
    intro h
    have h01 := congrFun (isIdentical_iff.mp h ⟨0, by omega⟩ ⟨1, by omega⟩) ⟨0, by omega⟩
    dsimp only [nonIdenticalVal26] at h01
    norm_num at h01
  have hRR := cyclicShiftRR_spec (by omega : 0 < 3) identicalVal36 hId cycleGraph6
  have hTwo := twoAgentsCutAndChoose_spec nonIdenticalVal26 cycleGraph6
  refine ⟨identicalVal36, nonIdenticalVal26, cycleGraph6, hId, hNotId, edgeCount_cycleGraph6_pos,
    ?_, ?_⟩
  · rw [cyclicShiftRR_eq_ret]
    exact ⟨hRR.1, hRR.2.1, hRR.2.2.1, hRR.2.2.2.1⟩
  · rw [twoAgentsCutAndChoose_eq_ret]
    exact ⟨hTwo.1, hTwo.2.1, hTwo.2.2.1, hTwo.2.2.2.1⟩

/-- Joint non-vacuity witness for `complete_components_card_bound` (Proposition 2, `prop:balanced2`)
on `K_3 ⊔ K_3` (`t = 2` cliques of size `3`) with `n = 2` agents. -/
theorem witness_prop2_nonvacuous :
    ∃ (G : SimpleGraph (Fin 6)) (comp : Fin 2 → Finset (Fin 6)) (A : BundleAllocation 2 6),
      (Pairwise fun c₁ c₂ ↦ Disjoint (comp c₁) (comp c₂)) ∧
      Finset.univ.biUnion comp = Finset.univ ∧
      (∀ u v : Fin 6, G.Adj u v ↔ u ≠ v ∧ ∃ c : Fin 2, u ∈ comp c ∧ v ∈ comp c) ∧
      A.IsComplete ∧ IsBalanced A ∧
      0 < edgeCount G ∧
      (violations G A : ℝ) ≤ (edgeCount G : ℝ) / 2 ∧
      (∀ (i : Fin 2) (j : Fin 2),
        ((comp i).card : ℝ) / 2 - Real.sqrt 6 ≤ ((A.bundle j ∩ comp i).card : ℝ) ∧
          ((A.bundle j ∩ comp i).card : ℝ) ≤ ((comp i).card : ℝ) / 2 + Real.sqrt 6) := by
  let comp : Fin 2 → Finset (Fin 6) := fun c ↦
    Finset.univ.filter fun u : Fin 6 ↦ if c.val = 0 then u.val < 3 else 3 ≤ u.val
  have hDisj : Pairwise fun c₁ c₂ ↦ Disjoint (comp c₁) (comp c₂) := by
    intro c₁ c₂ hne
    refine Finset.disjoint_left.mpr fun u h₁ h₂ ↦ ?_
    have hc₁ := (Finset.mem_filter.mp h₁).2
    have hc₂ := (Finset.mem_filter.mp h₂).2
    fin_cases c₁ <;> fin_cases c₂ <;> simp_all <;> omega
  have hCover : Finset.univ.biUnion comp = Finset.univ := by
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true, comp, Finset.mem_filter]
    by_cases hu : u.val < 3
    · exact ⟨⟨0, by omega⟩, by simp [hu]⟩
    · exact ⟨⟨1, by omega⟩, by simp; omega⟩
  have hAdj : ∀ u v : Fin 6, twoTriangles6.Adj u v ↔
      u ≠ v ∧ ∃ c : Fin 2, u ∈ comp c ∧ v ∈ comp c := by
    intro u v
    simp only [twoTriangles6, comp, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hne, hiff⟩
      refine ⟨hne, ?_⟩
      by_cases hu : u.val < 3
      · exact ⟨⟨0, by omega⟩, by simp [hu], by simp [hiff.mp hu]⟩
      · have hv : ¬ v.val < 3 := fun hv ↦ hu (hiff.mpr hv)
        refine ⟨⟨1, by omega⟩, by simp; omega, by simp; omega⟩
    · rintro ⟨hne, c, hu, hv⟩
      refine ⟨hne, ?_⟩
      fin_cases c
      · have hu' : u.val < 3 := by simpa using hu
        have hv' : v.val < 3 := by simpa using hv
        exact ⟨fun _ ↦ hv', fun _ ↦ hu'⟩
      · have hu' : 3 ≤ u.val := by simpa using hu
        have hv' : 3 ≤ v.val := by simpa using hv
        exact ⟨fun h ↦ absurd h (by omega), fun h ↦ absurd h (by omega)⟩
  let A : BundleAllocation 2 6 :=
    { bundle i := if i.val = 0 then ({0, 1, 3} : Finset (Fin 6)) else ({2, 4, 5} : Finset (Fin 6))
      pairwiseDisjoint i j hij := by
        fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · decide
        · decide
        · exact absurd rfl hij }
  have hComp : A.IsComplete := by
    intro g
    fin_cases g
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨1, by decide⟩
  have hBal : IsBalanced A := isBalanced_of_const_card 3 fun i ↦ by fin_cases i <;> decide
  have hEPos : 0 < edgeCount twoTriangles6 := by
    rw [edgeCount_eq_ncard]
    refine (Set.ncard_pos (Set.toFinite _)).mpr ?_
    exact ⟨s(0, 1), ⟨by decide, by decide⟩⟩
  have hViolLe : (violations twoTriangles6 A : ℝ) ≤ (edgeCount twoTriangles6 : ℝ) / 2 := by
    have hId := clique_components_variance_identity (by omega : 0 < 2) twoTriangles6 comp hDisj
      hCover hAdj A hComp
    have hSum : ∑ i : Fin 2, ∑ j : Fin 2,
        (((A.bundle j ∩ comp i).card : ℝ) - ((comp i).card : ℝ) / (2 : ℕ)) ^ 2 = 1 := by
      have hc0 : (comp 0).card = 3 := by decide
      have hc1 : (comp 1).card = 3 := by decide
      have h00 : (A.bundle 0 ∩ comp 0).card = 2 := by decide
      have h01 : (A.bundle 1 ∩ comp 0).card = 1 := by decide
      have h10 : (A.bundle 0 ∩ comp 1).card = 1 := by decide
      have h11 : (A.bundle 1 ∩ comp 1).card = 2 := by decide
      simp only [Fin.sum_univ_two, hc0, hc1, h00, h01, h10, h11]
      norm_num
    rw [hSum] at hId
    linarith
  have hBound := complete_components_card_bound (by omega : 0 < 2) twoTriangles6 comp hDisj
    hCover hAdj A hComp (by simpa using hViolLe)
  refine ⟨twoTriangles6, comp, A, hDisj, hCover, hAdj, hComp, hBal, hEPos, hViolLe, ?_⟩
  intro i j
  simpa using hBound i j

end Papers.arxiv_2602_20929

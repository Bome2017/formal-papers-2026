module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stuart Hadfield, Filip B. Maciejewski,
   Davide Venturelli, "Noise-Directed Adaptive Remapping for Integer Optimization: from qubits
   to (encoded) qudits", arXiv:2606.28234, https://arxiv.org/abs/2606.28234. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.BitString.Weight
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Papers.arxiv_2606_28234.Defs
public import Papers.arxiv_2606_28234.OneHotEncoding

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# NDAR for Augmented `01`-Hot Qubit Encoding (Section 4.2.2)

Formalizes Section 4.2.2 (Augmented `01`-hot encoding) of `arXiv:2606.28234`, encoding `k = m + 1`
colors into `m = k - 1` qubits per vertex:

- Hamming-weight-`≤ 1` codeword bijection `zeroOneHotEncode m : Fin (m + 1) → (Fin m → Bool)` with
  `zeroOneHotEncode m 0 = 0` (`|0…0⟩` attractor valid; line 1081, Table 1), valid-state count
  `m + 1` (strictly `< 2^m` for `m ≥ 2`, i.e. `k ≥ 3`, requiring hard constraints).
- Zero-color projector `zeroOneHotZeroProj m = 2^{-m} ∏_i (I + Z_i)` (line 1074): equals
  `Matrix.diagonal (if x = 0 then 1 else 0)`, has exact Pauli support size `2^m = 2^{k-1}`
  (exponential growth, line 1075), and has exact locality `m = k - 1`.
- `01`-hot Max-$k$-colorable subgraph cost Hamiltonian `zeroOneHotMaxKColorHam m G`
  (lines 1076–1077): faithful on all valid `01`-hot states (`ketExpectation = maxKColorCost G y`)
  and satisfying `HasExactQubitLocality (2 * m)` (`2(k - 1)`-local; Table 1).
- Feasibility-preserving `01`-hot mixer `zeroOneHotMixer V m` (Table 1): Hermitian, preserves the
  valid `01`-hot subspace (both generator and unitary exponential `exp(-i β B_{01})`), and
  satisfies `HasExactQubitLocality m` (`(k - 1)`-local).

## Main definitions

- `Papers.arxiv_2606_28234.zeroOneHotEncode`, `IsZeroOneHotCodeword`, `zeroOneHotEncodeMulti`,
  `IsZeroOneHotValid`: `01`-hot codeword encoding and feasibility predicates.
- `Papers.arxiv_2606_28234.zeroOneHotZeroProj`, `zeroOneHotVertexZeroProj`,
  `zeroOneHotVertexOneProj`, `zeroOneHotEdgeEqOp`, `zeroOneHotMaxKColorHam`: zero-color projector
  and `2(k - 1)`-local cost Hamiltonian.
- `Papers.arxiv_2606_28234.zeroOneHotToggleOp`, `zeroOneHotMixer`: `(k - 1)`-local
  feasibility-preserving `01`-hot mixer.

## Main results

- `Papers.arxiv_2606_28234.isZeroOneHotCodeword_zero`,
  `Papers.arxiv_2606_28234.card_isZeroOneHotCodeword`,
  `Papers.arxiv_2606_28234.card_isZeroOneHotCodeword_lt_pow`,
  `Papers.arxiv_2606_28234.zeroOneHotZeroProj_eq_noncommProd`,
  `Papers.arxiv_2606_28234.zeroOneHotZeroProj_eq_diagonal`,
  `Papers.arxiv_2606_28234.pauliSupportCount_zeroOneHotZeroProj`,
  `Papers.arxiv_2606_28234.hasExactQubitLocality_zeroOneHotZeroProj`,
  `Papers.arxiv_2606_28234.ketExpectation_zeroOneHotMaxKColorHam_valid`,
  `Papers.arxiv_2606_28234.hasExactQubitLocality_zeroOneHotMaxKColorHam`,
  `Papers.arxiv_2606_28234.exp_zeroOneHotMixer_preserves_valid`,
  `Papers.arxiv_2606_28234.hasExactQubitLocality_zeroOneHotMixer`.
-/

public section

namespace Papers.arxiv_2606_28234

open Cslib.Quantum Cslib.BitString Matrix

private lemma boolVec_add_self'' {ι : Type*} (a : ι → Bool) : a + a = 0 := by
  ext i
  change xor (a i) (a i) = false
  cases a i <;> rfl

private lemma signVal_dotProduct_indicator_finset {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset ι) (x : ι → Bool) :
    (signVal ((fun i ↦ decide (i ∈ s)) ⬝ᵥ x) : ℂ) = ∏ i ∈ s, (signVal (x i) : ℂ) := by
  have hsadd : ∀ u v : Bool, signVal (u + v) = signVal u * signVal v := by
    intro u v
    cases u <;> cases v <;> simp [Cslib.BitString.signVal, Bool.zero_eq_false]
  have hsum : ∀ t : Finset ι,
      (signVal (∑ i ∈ t, decide (i ∈ s) * x i) : ℂ) =
        ∏ i ∈ t, if i ∈ s then (signVal (x i) : ℂ) else 1 := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp [Bool.zero_eq_false, signVal_false]
    | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, hsadd, Complex.ofReal_mul, ih]
      congr 1
      by_cases has : a ∈ s
      · cases x a <;> simp [has, Cslib.BitString.signVal,
          show (true * false : Bool) = false by decide,
          show (true * true : Bool) = true by decide]
      · cases x a <;> simp [has, Cslib.BitString.signVal,
          show (false * false : Bool) = false by decide,
          show (false * true : Bool) = false by decide]
  rw [dotProduct, hsum Finset.univ, ← Finset.prod_filter]
  have hf : Finset.univ.filter (fun i : ι ↦ i ∈ s) = s := by ext i; simp
  rw [hf]

section ZeroOneHotEncoding

/-- Single-vertex augmented `01`-hot encoding of `k = m + 1` colors into `m` qubits
(Sec. 4.2.2, line 1068): color `0` maps to `|0…0⟩` and color `j + 1` maps to `|0…0 1_j 0…0⟩`. -/
def zeroOneHotEncode (m : ℕ) (c : Fin (m + 1)) : Fin m → Bool :=
  fun j ↦ decide (j.val + 1 = c.val)

/-- Validity predicate for a single-vertex `01`-hot codeword: Hamming weight at most `1`
(Sec. 4.2.2, line 1068). -/
def IsZeroOneHotCodeword {m : ℕ} (x : Fin m → Bool) : Prop :=
  weight x ≤ 1

instance {m : ℕ} : DecidablePred (IsZeroOneHotCodeword (m := m)) :=
  fun x ↦ inferInstanceAs (Decidable (weight x ≤ 1))

/-- `zeroOneHotEncode m 0 = 0`, so `|0…0⟩` encodes color `0` (Sec. 4.2.2, line 1065). -/
@[simp]
theorem zeroOneHotEncode_zero (m : ℕ) : zeroOneHotEncode m 0 = 0 := by
  ext j
  simp [zeroOneHotEncode, Bool.zero_eq_false]

/-- The all-zeros attractor `|0…0⟩` IS a valid `01`-hot codeword for every `m`
(Sec. 4.2.2, line 1081; Table 1, `01`-Hot column: `|00…0⟩` attractor feasible? Yes). -/
theorem isZeroOneHotCodeword_zero (m : ℕ) : IsZeroOneHotCodeword (0 : Fin m → Bool) := by
  rw [IsZeroOneHotCodeword, Cslib.BitString.weight]
  have hf : (Finset.univ.filter fun j : Fin m ↦ (0 : Fin m → Bool) j = true) = ∅ := by
    ext j; simp [Bool.zero_eq_false]
  rw [hf, Finset.card_empty]
  exact Nat.zero_le 1

/-- Every encoded color `zeroOneHotEncode m c` is a valid `01`-hot codeword. -/
theorem isZeroOneHotCodeword_zeroOneHotEncode (m : ℕ) (c : Fin (m + 1)) :
    IsZeroOneHotCodeword (zeroOneHotEncode m c) := by
  by_cases hc : c.val = 0
  · have hc0 : c = 0 := Fin.ext hc
    rw [hc0, zeroOneHotEncode_zero]
    exact isZeroOneHotCodeword_zero m
  · let j₀ : Fin m := ⟨c.val - 1, by omega⟩
    have hf : (Finset.univ.filter fun j : Fin m ↦ zeroOneHotEncode m c j = true) = {j₀} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, zeroOneHotEncode,
        decide_eq_true_eq, Finset.mem_singleton, Fin.ext_iff, j₀]
      omega
    rw [IsZeroOneHotCodeword, Cslib.BitString.weight, hf, Finset.card_singleton]

/-- `zeroOneHotEncode m` is injective. -/
theorem zeroOneHotEncode_injective (m : ℕ) : Function.Injective (zeroOneHotEncode m) := by
  intro c₁ c₂ h
  by_cases h1 : c₁.val = 0
  · by_cases h2 : c₂.val = 0
    · exact Fin.ext (h1.trans h2.symm)
    · have hj := congrFun h ⟨c₂.val - 1, by omega⟩
      simp only [zeroOneHotEncode, h1] at hj
      have : (c₂.val - 1 + 1 = 0) ↔ (c₂.val - 1 + 1 = c₂.val) := by
        simpa [decide_eq_decide] using hj
      omega
  · have hj := congrFun h ⟨c₁.val - 1, by omega⟩
    simp only [zeroOneHotEncode] at hj
    have : (c₁.val - 1 + 1 = c₁.val) ↔ (c₁.val - 1 + 1 = c₂.val) := by
      simpa [decide_eq_decide] using hj
    exact Fin.ext (by omega)

/-- Exact characterization of valid `01`-hot codewords as the image of `zeroOneHotEncode m`. -/
theorem isZeroOneHotCodeword_iff_exists_zeroOneHotEncode {m : ℕ} (x : Fin m → Bool) :
    IsZeroOneHotCodeword x ↔ ∃ c : Fin (m + 1), x = zeroOneHotEncode m c := by
  constructor
  · intro hx
    rw [IsZeroOneHotCodeword] at hx
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hx with h0 | h1
    · refine ⟨0, ?_⟩
      rw [zeroOneHotEncode_zero]
      rw [Cslib.BitString.weight, Finset.card_eq_zero] at h0
      ext j
      by_contra hne
      have ht : x j = true := by cases hx : x j <;> simp_all [Bool.zero_eq_false]
      have hmem : j ∈ Finset.univ.filter fun i : Fin m ↦ x i = true := by simp [ht]
      rw [h0] at hmem
      exact Finset.notMem_empty j hmem
    · rw [Cslib.BitString.weight, Finset.card_eq_one] at h1
      rcases h1 with ⟨j₀, hj₀⟩
      refine ⟨⟨j₀.val + 1, by omega⟩, ?_⟩
      ext j
      have hmem : j ∈ Finset.univ.filter (fun i : Fin m ↦ x i = true) ↔ j = j₀ := by
        rw [hj₀, Finset.mem_singleton]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      by_cases hj : j = j₀
      · subst hj
        rw [hmem.mpr rfl]
        simp [zeroOneHotEncode]
      · have hfx : x j = false := by
          cases hxj : x j
          · rfl
          · exact absurd (hmem.mp hxj) hj
        have hval : j.val ≠ j₀.val := fun h ↦ hj (Fin.ext h)
        simp [zeroOneHotEncode, hfx, hval]
  · rintro ⟨c, rfl⟩
    exact isZeroOneHotCodeword_zeroOneHotEncode m c

/-- Exact valid codeword count for `01`-hot encoding on `m` qubits is `m + 1 = k` (reusing
`Cslib.BitString.card_filter_weight_le`). -/
theorem card_isZeroOneHotCodeword (m : ℕ) :
    (Finset.univ.filter fun x : Fin m → Bool ↦ IsZeroOneHotCodeword x).card = m + 1 := by
  have hfilt : (Finset.univ.filter fun x : Fin m → Bool ↦ IsZeroOneHotCodeword x) =
      Finset.univ.filter fun x : Fin m → Bool ↦ weight x ≤ 1 := by
    ext x
    rw [Finset.mem_filter, Finset.mem_filter]
    rfl
  rw [hfilt, Cslib.BitString.card_filter_weight_le]
  simp [Finset.sum_range_succ, add_comm]

/-- For `m ≥ 2` (`k = m + 1 ≥ 3`), valid `01`-hot codewords form a strict subset of `2^m`
computational basis states (`m + 1 < 2^m`), requiring hard constraints (`q ≤ 1`; Table 1,
`01`-Hot column). -/
theorem card_isZeroOneHotCodeword_lt_pow {m : ℕ} (hm : 2 ≤ m) :
    (Finset.univ.filter fun x : Fin m → Bool ↦ IsZeroOneHotCodeword x).card < 2 ^ m := by
  rw [card_isZeroOneHotCodeword]
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
    have h2 : 2 < 2 ^ n := lt_of_le_of_lt hn Nat.lt_two_pow_self
    omega

/-- Multi-vertex `01`-hot encoding `(V → Fin (m + 1)) → (V × Fin m → Bool)`. -/
def zeroOneHotEncodeMulti (V : Type*) (m : ℕ) (y : V → Fin (m + 1)) : V × Fin m → Bool :=
  fun p ↦ zeroOneHotEncode m (y p.1) p.2

/-- Multi-vertex `01`-hot feasibility predicate: every vertex register has Hamming weight `≤ 1`. -/
def IsZeroOneHotValid {V : Type*} (m : ℕ) (x : V × Fin m → Bool) : Prop :=
  ∀ v : V, IsZeroOneHotCodeword (fun j ↦ x (v, j))

/-- `zeroOneHotEncodeMulti` maps the constant-`0` coloring to `|0…0⟩`. -/
@[simp]
theorem zeroOneHotEncodeMulti_zero (V : Type*) (m : ℕ) :
    zeroOneHotEncodeMulti V m 0 = 0 := by
  ext ⟨v, j⟩
  simp [zeroOneHotEncodeMulti]

/-- The all-zeros multi-vertex state `|0…0⟩` is always valid for `01`-hot encoding (Sec. 4.2.2,
line 1081; Table 1). -/
theorem isZeroOneHotValid_zero {V : Type*} (m : ℕ) :
    IsZeroOneHotValid m (0 : V × Fin m → Bool) :=
  fun _ ↦ isZeroOneHotCodeword_zero m

/-- Every encoded coloring `zeroOneHotEncodeMulti V m y` is `01`-hot valid. -/
theorem isZeroOneHotValid_zeroOneHotEncodeMulti {V : Type*} (m : ℕ) (y : V → Fin (m + 1)) :
    IsZeroOneHotValid m (zeroOneHotEncodeMulti V m y) :=
  fun v ↦ isZeroOneHotCodeword_zeroOneHotEncode m (y v)

/-- `zeroOneHotEncodeMulti V m` is injective. -/
theorem zeroOneHotEncodeMulti_injective (V : Type*) (m : ℕ) :
    Function.Injective (zeroOneHotEncodeMulti V m) := by
  intro y₁ y₂ h
  ext v
  have hv : zeroOneHotEncode m (y₁ v) = zeroOneHotEncode m (y₂ v) :=
    funext fun j ↦ congrFun h (v, j)
  exact congrArg Fin.val (zeroOneHotEncode_injective m hv)

/-- Zero-color projector `2^{-m} ∑_{s ⊆ Fin m} ∏_{i ∈ s} Z_i = 2^{-m} ∏_i (I + Z_i)` on a single
`m`-qubit `01`-hot register (Sec. 4.2.2, line 1074). -/
noncomputable def zeroOneHotZeroProj (m : ℕ) : Matrix (Fin m → Bool) (Fin m → Bool) ℂ :=
  ((2 : ℂ) ^ m)⁻¹ • ∑ s : Finset (Fin m), pauliZPow (fun i ↦ decide (i ∈ s))

private lemma commute_one_add_singleQubitZ {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) :
    Commute ((1 : Matrix (ι → Bool) (ι → Bool) ℂ) + singleQubitZ i)
      ((1 : Matrix (ι → Bool) (ι → Bool) ℂ) + singleQubitZ j) := by
  change ((1 : Matrix (ι → Bool) (ι → Bool) ℂ) + singleQubitZ i) * (1 + singleQubitZ j) =
    (1 + singleQubitZ j) * (1 + singleQubitZ i)
  have hZ : singleQubitZ i * singleQubitZ j = singleQubitZ j * singleQubitZ i :=
    (singleQubitZ_commute i j).eq
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, hZ]
  abel

/-- Product formula `2^{-m} ∏_{i=0}^{m-1} (I + Z_i)` for `zeroOneHotZeroProj m`
(Sec. 4.2.2, line 1074). -/
theorem zeroOneHotZeroProj_eq_noncommProd (m : ℕ) :
    zeroOneHotZeroProj m =
      ((2 : ℂ) ^ m)⁻¹ •
        Finset.univ.noncommProd
          (fun i : Fin m ↦ (1 : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) + singleQubitZ i)
          (by intro i _ j _ _; exact commute_one_add_singleQubitZ i j) := by
  have hprod : ∀ t : Finset (Fin m),
      t.noncommProd
        (fun i : Fin m ↦ (1 : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) + singleQubitZ i)
        (by intro i _ j _ _; exact commute_one_add_singleQubitZ i j) =
      ∑ s ∈ t.powerset, pauliZPow (fun i ↦ decide (i ∈ s)) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      have h0 : (fun i : Fin m ↦ decide (i ∈ (∅ : Finset (Fin m)))) = 0 := by ext i; rfl
      rw [Finset.powerset_empty, Finset.sum_singleton, h0, pauliZPow_zero]
      exact Finset.noncommProd_empty _ _
    | insert a s ha ih =>
      rw [Finset.noncommProd_insert_of_notMem s a
          (fun i : Fin m ↦ (1 : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) + singleQubitZ i)
          (by intro i _ j _ _; exact commute_one_add_singleQubitZ i j) ha,
        ih, Finset.powerset_insert, Finset.sum_union]
      · rw [Matrix.add_mul, Matrix.one_mul, Finset.mul_sum, Finset.sum_image]
        · congr 1
          refine Finset.sum_congr rfl fun u hu ↦ ?_
          have hau : a ∉ u := fun h ↦ ha (Finset.mem_powerset.mp hu h)
          rw [singleQubitZ_eq_pauliZPow, pauliZPow_mul]
          congr 1
          ext i
          change xor (decide (i = a)) (decide (i ∈ u)) = decide (i ∈ insert a u)
          by_cases hia : i = a
          · subst hia; simp [hau]
          · simp [hia]
        · intro u₁ hu₁ u₂ hu₂ h
          have ha1 : a ∉ u₁ := fun hm ↦ ha (Finset.mem_powerset.mp hu₁ hm)
          have ha2 : a ∉ u₂ := fun hm ↦ ha (Finset.mem_powerset.mp hu₂ hm)
          ext i
          by_cases hia : i = a
          · subst hia; simp [ha1, ha2]
          · have hmem := Finset.ext_iff.mp h i
            simpa [Finset.mem_insert, hia] using hmem
      · rw [Finset.disjoint_left]
        intro u hu1 hu2
        rcases Finset.mem_image.mp hu2 with ⟨v, _, rfl⟩
        exact ha (Finset.mem_powerset.mp hu1 (Finset.mem_insert_self a v))
  rw [zeroOneHotZeroProj, hprod Finset.univ, Finset.powerset_univ]

/-- `zeroOneHotZeroProj m` equals the exact diagonal projector onto `|0…0⟩`. -/
theorem zeroOneHotZeroProj_eq_diagonal (m : ℕ) :
    zeroOneHotZeroProj m =
      Matrix.diagonal fun x : Fin m → Bool ↦ if x = 0 then (1 : ℂ) else 0 := by
  ext x y
  rw [zeroOneHotZeroProj, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Matrix.diagonal_apply]
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte]
    have hpt : ∀ s : Finset (Fin m),
        pauliZPow (fun i ↦ decide (i ∈ s)) x x = ∏ i ∈ s, (signVal (x i) : ℂ) := fun s ↦ by
      rw [pauliZPow_apply]
      simp only [↓reduceIte]
      exact signVal_dotProduct_indicator_finset s x
    rw [Finset.sum_congr rfl fun s _ ↦ hpt s]
    have hprod_sum :
        (∑ s : Finset (Fin m), ∏ i ∈ s, (signVal (x i) : ℂ)) =
          ∏ i : Fin m, (1 + (signVal (x i) : ℂ)) := by
      have h := Finset.prod_one_add (s := (Finset.univ : Finset (Fin m)))
        (f := fun i ↦ (signVal (x i) : ℂ))
      rw [h]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext s; simp
    rw [hprod_sum]
    have hfac : ∀ i : Fin m, (1 + (signVal (x i) : ℂ)) = if x i = false then (2 : ℂ) else 0 := by
      intro i
      cases x i
      · simp [Cslib.BitString.signVal]; norm_num
      · simp [Cslib.BitString.signVal]
    rw [Finset.prod_congr rfl fun i _ ↦ hfac i]
    by_cases hx0 : x = 0
    · subst hx0
      simp only [Pi.zero_apply, Bool.zero_eq_false, ↓reduceIte, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
      exact inv_mul_cancel₀ (pow_ne_zero m (by norm_num))
    · simp only [hx0, ↓reduceIte]
      have hex : ∃ i : Fin m, x i ≠ false := by
        by_contra hall
        push Not at hall
        exact hx0 (funext fun i ↦ by simpa [Bool.zero_eq_false] using hall i)
      rcases hex with ⟨i₀, hi₀⟩
      rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀]), mul_zero]
  · simp only [hxy, ↓reduceIte]
    have h0 : ∀ s : Finset (Fin m), pauliZPow (fun i ↦ decide (i ∈ s)) x y = 0 := fun s ↦ by
      rw [pauliZPow_apply]; simp [hxy]
    simp [h0]

/-- Exact Pauli support count of `zeroOneHotZeroProj m` is `2^m = 2^{k-1}`, growing exponentially
with `k` (Sec. 4.2.2, line 1075). -/
theorem pauliSupportCount_zeroOneHotZeroProj (m : ℕ) :
    pauliSupportCount (zeroOneHotZeroProj m) = 2 ^ m := by
  have hcoeff : ∀ a b : Fin m → Bool,
      pauliCoeff (zeroOneHotZeroProj m) a b =
        if a = 0 then ((2 : ℂ) ^ m)⁻¹ else 0 := by
    intro a b
    rw [zeroOneHotZeroProj, pauliCoeff_smul, pauliCoeff_sum]
    let sb : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ b i = true
    have hpt : ∀ s : Finset (Fin m),
        pauliCoeff (pauliZPow (fun i ↦ decide (i ∈ s))) a b =
          if a = 0 ∧ s = sb then (1 : ℂ) else 0 := by
      intro s
      rw [pauliCoeff_pauliZPow]
      have hiff : b = (fun i : Fin m ↦ decide (i ∈ s)) ↔ s = sb := by
        constructor
        · intro h
          ext i
          have := congrFun h i
          simp [sb, this]
        · rintro rfl
          ext i
          simp [sb]
      by_cases ha : a = 0
      · subst ha
        by_cases hs : s = sb
        · have h1 := hiff.mpr hs
          simp only [hs, h1, and_self, ↓reduceIte]
        · have h1 : b ≠ fun i : Fin m ↦ decide (i ∈ s) := fun h ↦ hs (hiff.mp h)
          simp only [hs, h1, and_false, ↓reduceIte]
      · simp [ha]
    rw [Finset.sum_congr rfl fun s _ ↦ hpt s]
    by_cases ha : a = 0 <;> simp [ha]
  have hne2 : ((2 : ℂ) ^ m)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero m (by norm_num))
  let P : (Fin m → Bool) × (Fin m → Bool) → Prop := fun p ↦ p.1 = 0
  have hP : ∀ p, pauliCoeff (zeroOneHotZeroProj m) p.1 p.2 ≠ 0 ↔ P p := by
    intro ⟨a, b⟩
    rw [hcoeff]
    dsimp only [P]
    split_ifs with ha
    · exact ⟨fun _ ↦ ha, fun _ ↦ hne2⟩
    · exact ⟨fun h ↦ absurd rfl h, fun h ↦ absurd h ha⟩
  rw [pauliSupportCount_eq_card_filter _ P hP]
  have hf : Finset.univ.filter P =
      Finset.univ.image (fun b : Fin m → Bool ↦ ((0 : Fin m → Bool), b)) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, Finset.mem_image, Prod.mk.injEq]
    constructor
    · intro ha; exact ⟨b, ha.symm, rfl⟩
    · rintro ⟨b', ha, rfl⟩; exact ha.symm
  rw [hf, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2)]
  simp

/-- Exact locality of `zeroOneHotZeroProj m` is `m = k - 1` (Sec. 4.2.2, line 1075). -/
theorem hasExactQubitLocality_zeroOneHotZeroProj (m : ℕ) :
    HasExactQubitLocality m (zeroOneHotZeroProj m) := by
  rw [hasExactQubitLocality_iff]
  refine ⟨?_, 0, fun _ ↦ true, ?_, ?_⟩
  · rw [isLocalQubitOp_iff]
    intro a b _
    exact (pauliWeight_le_card a b).trans (by simp)
  · rw [zeroOneHotZeroProj, pauliCoeff_smul, pauliCoeff_sum]
    have hpt : ∀ s : Finset (Fin m),
        pauliCoeff (pauliZPow (fun i ↦ decide (i ∈ s))) 0 (fun _ ↦ true) =
          if s = Finset.univ then (1 : ℂ) else 0 := by
      intro s
      rw [pauliCoeff_pauliZPow]
      simp only [true_and]
      have hiff : (fun _ : Fin m ↦ true) = (fun i ↦ decide (i ∈ s)) ↔ s = Finset.univ := by
        constructor
        · intro h
          ext i
          have := congrFun h i
          simpa using this.symm
        · rintro rfl; ext i; simp
      by_cases hs : s = Finset.univ
      · have h1 := hiff.mpr hs
        simp only [hs, h1, ↓reduceIte]
      · have h1 : (fun _ : Fin m ↦ true) ≠ fun i ↦ decide (i ∈ s) := fun h ↦ hs (hiff.mp h)
        simp only [hs, h1, ↓reduceIte]
    rw [Finset.sum_congr rfl fun s _ ↦ hpt s]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_one]
    exact inv_ne_zero (pow_ne_zero m (by norm_num : (2 : ℂ) ≠ 0))
  · rw [pauliWeight_zero_left, Cslib.BitString.weight]
    simp

/-- Embedded zero-color projector `2^{-m} ∏_{i=0}^{m-1} (I + Z_{v, i})` acting on vertex `v` in
the multi-vertex `01`-hot space `V × Fin m → Bool`. -/
noncomputable def zeroOneHotVertexZeroProj {V : Type*} [Fintype V] [DecidableEq V] (m : ℕ)
    (v : V) : Matrix (V × Fin m → Bool) (V × Fin m → Bool) ℂ :=
  ((2 : ℂ) ^ m)⁻¹ •
    ∑ s : Finset (Fin m), pauliZPow (fun p : V × Fin m ↦ decide (p.1 = v ∧ p.2 ∈ s))

/-- 1-local color-`(j + 1)` indicator `(I - Z_{v, j}) / 2` on vertex `v`, qubit `j`
(valid on `01`-hot states). -/
noncomputable def zeroOneHotVertexOneProj {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (v : V) (j : Fin m) : Matrix (V × Fin m → Bool) (V × Fin m → Bool) ℂ :=
  (1 / 2 : ℂ) •
    ((1 : Matrix (V × Fin m → Bool) (V × Fin m → Bool) ℂ) - singleQubitZ (v, j))

private lemma zeroOneHotVertexZeroProj_apply {V : Type*} [Fintype V] [DecidableEq V] (m : ℕ)
    (v : V) (x y : V × Fin m → Bool) :
    zeroOneHotVertexZeroProj m v x y =
      if x = y ∧ (fun j : Fin m ↦ x (v, j)) = 0 then (1 : ℂ) else 0 := by
  rw [zeroOneHotVertexZeroProj, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  by_cases hxy : x = y
  · subst hxy
    simp only [true_and]
    have hpt : ∀ s : Finset (Fin m),
        pauliZPow (fun p : V × Fin m ↦ decide (p.1 = v ∧ p.2 ∈ s)) x x =
          ∏ j ∈ s, (signVal (x (v, j)) : ℂ) := by
      intro s
      rw [pauliZPow_apply]
      simp only [↓reduceIte]
      have hmask : (fun p : V × Fin m ↦ decide (p.1 = v ∧ p.2 ∈ s)) =
          fun p ↦ decide (p ∈ s.image fun j ↦ (v, j)) := by
        ext ⟨w, j⟩
        simp only [Finset.mem_image, Prod.mk.injEq, decide_eq_decide]
        constructor
        · rintro ⟨rfl, hj⟩; exact ⟨j, hj, rfl, rfl⟩
        · rintro ⟨i, hi, rfl, rfl⟩; exact ⟨rfl, hi⟩
      rw [hmask, signVal_dotProduct_indicator_finset,
        Finset.prod_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).2)]
    rw [Finset.sum_congr rfl fun s _ ↦ hpt s]
    have hprod_sum :
        (∑ s : Finset (Fin m), ∏ j ∈ s, (signVal (x (v, j)) : ℂ)) =
          ∏ j : Fin m, (1 + (signVal (x (v, j)) : ℂ)) := by
      have h := Finset.prod_one_add (s := (Finset.univ : Finset (Fin m)))
        (f := fun j ↦ (signVal (x (v, j)) : ℂ))
      rw [h]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext s; simp
    rw [hprod_sum]
    have hfac : ∀ j : Fin m,
        (1 + (signVal (x (v, j)) : ℂ)) = if x (v, j) = false then (2 : ℂ) else 0 := by
      intro j
      cases x (v, j)
      · simp [Cslib.BitString.signVal]; norm_num
      · simp [Cslib.BitString.signVal]
    rw [Finset.prod_congr rfl fun j _ ↦ hfac j]
    by_cases hv0 : (fun j : Fin m ↦ x (v, j)) = 0
    · simp only [hv0, ↓reduceIte]
      have hpt0 : ∀ j : Fin m, x (v, j) = false := fun j ↦ by
        simpa [Bool.zero_eq_false] using congrFun hv0 j
      simp only [hpt0, ↓reduceIte, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact inv_mul_cancel₀ (pow_ne_zero m (by norm_num : (2 : ℂ) ≠ 0))
    · simp only [hv0, ↓reduceIte]
      have hex : ∃ j : Fin m, x (v, j) ≠ false := by
        by_contra hall
        push Not at hall
        exact hv0 (funext fun j ↦ by simpa [Bool.zero_eq_false] using hall j)
      rcases hex with ⟨j₀, hj₀⟩
      rw [Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀]), mul_zero]
  · simp only [hxy, false_and, ↓reduceIte]
    have h0 : ∀ s : Finset (Fin m),
        pauliZPow (fun p : V × Fin m ↦ decide (p.1 = v ∧ p.2 ∈ s)) x y = 0 := fun s ↦ by
      rw [pauliZPow_apply]; simp [hxy]
    rw [Finset.sum_congr rfl fun s _ ↦ h0 s]
    simp

private lemma zeroOneHotVertexOneProj_apply {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (v : V) (j : Fin m) (x y : V × Fin m → Bool) :
    zeroOneHotVertexOneProj v j x y = if x = y ∧ x (v, j) = true then (1 : ℂ) else 0 := by
  rw [zeroOneHotVertexOneProj, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
    singleQubitZ_apply, smul_eq_mul]
  by_cases hxy : x = y
  · subst hxy
    cases hx : x (v, j)
    · simp [Cslib.BitString.signVal]
    · simp [Cslib.BitString.signVal]; norm_num
  · simp [hxy]

/-- Edge equality operator for `01`-hot encoding lifted to `Sym2 V` (Sec. 4.2.2, lines 1076–1077):
`zeroProj_u * zeroProj_v + ∑_j oneProj_{u,j} * oneProj_{v,j}`. -/
noncomputable def zeroOneHotEdgeEqOp {V : Type*} [Fintype V] [DecidableEq V] (m : ℕ) :
    Sym2 V → Matrix (V × Fin m → Bool) (V × Fin m → Bool) ℂ :=
  Sym2.lift
    ⟨fun u v ↦
      zeroOneHotVertexZeroProj m u * zeroOneHotVertexZeroProj m v +
        ∑ j : Fin m, zeroOneHotVertexOneProj u j * zeroOneHotVertexOneProj v j,
     fun u v ↦ by
       have hcomm0 :
           zeroOneHotVertexZeroProj m u * zeroOneHotVertexZeroProj m v =
             zeroOneHotVertexZeroProj m v * zeroOneHotVertexZeroProj m u := by
         ext x y
         rw [Matrix.mul_apply, Matrix.mul_apply]
         simp_rw [zeroOneHotVertexZeroProj_apply]
         refine Finset.sum_congr rfl fun z _ ↦ ?_
         by_cases hxz : x = z
         · subst hxz
           by_cases hxy : x = y
           · subst hxy; split_ifs <;> simp_all
           · simp [hxy]
         · simp [hxz]
       have hcomm1 : ∀ j : Fin m,
           zeroOneHotVertexOneProj u j * zeroOneHotVertexOneProj v j =
             zeroOneHotVertexOneProj v j * zeroOneHotVertexOneProj u j := by
         intro j
         simp only [zeroOneHotVertexOneProj, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
         congr 1
         simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
           (singleQubitZ_commute (u, j) (v, j)).eq]
         abel
       dsimp only
       rw [hcomm0, Finset.sum_congr rfl fun j _ ↦ hcomm1 j]⟩

/-- Augmented `01`-hot Max-$k$-colorable subgraph cost Hamiltonian for `k = m + 1` colors on
`m` qubits per vertex (Sec. 4.2.2, lines 1076–1077; Table 1). -/
noncomputable def zeroOneHotMaxKColorHam {V : Type*} [Fintype V] [DecidableEq V] (m : ℕ)
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Matrix (V × Fin m → Bool) (V × Fin m → Bool) ℂ :=
  (G.edgeFinset.card : ℂ) • (1 : Matrix (V × Fin m → Bool) (V × Fin m → Bool) ℂ) -
    ∑ e ∈ G.edgeFinset, zeroOneHotEdgeEqOp m e

private lemma zeroOneHotEdgeEqOp_apply {V : Type*} [Fintype V] [DecidableEq V] (m : ℕ)
    (u v : V) (x y : V × Fin m → Bool) :
    zeroOneHotEdgeEqOp m s(u, v) x y =
      if x = y then
        (if (fun j : Fin m ↦ x (u, j)) = 0 ∧ (fun j : Fin m ↦ x (v, j)) = 0 then (1 : ℂ) else 0) +
          ∑ j : Fin m, if x (u, j) = true ∧ x (v, j) = true then (1 : ℂ) else 0
      else 0 := by
  simp only [zeroOneHotEdgeEqOp, Sym2.lift_mk, Matrix.add_apply, Matrix.sum_apply]
  have h0 : (zeroOneHotVertexZeroProj m u * zeroOneHotVertexZeroProj m v) x y =
      if x = y then
        if (fun j : Fin m ↦ x (u, j)) = 0 ∧ (fun j : Fin m ↦ x (v, j)) = 0 then (1 : ℂ) else 0
      else 0 := by
    rw [Matrix.mul_apply]
    simp_rw [zeroOneHotVertexZeroProj_apply]
    by_cases hxy : x = y
    · subst hxy
      have hpt : ∀ z : V × Fin m → Bool,
          (if x = z ∧ (fun j ↦ x (u, j)) = 0 then (1 : ℂ) else 0) *
            (if z = x ∧ (fun j ↦ z (v, j)) = 0 then (1 : ℂ) else 0) =
          if z = x then
            (if (fun j ↦ x (u, j)) = 0 ∧ (fun j ↦ x (v, j)) = 0 then (1 : ℂ) else 0)
          else 0 := by
        intro z
        by_cases hzx : z = x
        · subst hzx; split_ifs <;> simp_all
        · have hxz : x ≠ z := fun h ↦ hzx h.symm
          simp [hzx, hxz]
      rw [Finset.sum_congr rfl fun z _ ↦ hpt z]
      simp
    · simp only [hxy, ↓reduceIte]
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      by_cases hxz : x = z
      · subst hxz; simp [hxy]
      · simp [hxz]
  have h1 : ∀ j : Fin m,
      (zeroOneHotVertexOneProj u j * zeroOneHotVertexOneProj v j) x y =
        if x = y then
          (if x (u, j) = true ∧ x (v, j) = true then (1 : ℂ) else 0)
        else 0 := by
    intro j
    rw [Matrix.mul_apply]
    simp_rw [zeroOneHotVertexOneProj_apply]
    by_cases hxy : x = y
    · subst hxy
      have hpt : ∀ z : V × Fin m → Bool,
          (if x = z ∧ x (u, j) = true then (1 : ℂ) else 0) *
            (if z = x ∧ z (v, j) = true then (1 : ℂ) else 0) =
          if z = x then (if x (u, j) = true ∧ x (v, j) = true then (1 : ℂ) else 0) else 0 := by
        intro z
        by_cases hzx : z = x
        · subst hzx; split_ifs <;> simp_all
        · have hxz : x ≠ z := fun h ↦ hzx h.symm
          simp [hzx, hxz]
      rw [Finset.sum_congr rfl fun z _ ↦ hpt z]
      simp
    · simp only [hxy, ↓reduceIte]
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      by_cases hxz : x = z
      · subst hxz; simp [hxy]
      · simp [hxz]
  rw [h0, Finset.sum_congr rfl fun j _ ↦ h1 j]
  by_cases hxy : x = y <;> simp [hxy]

/-- `zeroOneHotMaxKColorHam m G` is Hermitian. -/
theorem zeroOneHotMaxKColorHam_isHermitian {V : Type*} [Fintype V] [DecidableEq V] (m : ℕ)
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (zeroOneHotMaxKColorHam m G).IsHermitian := by
  rw [Matrix.IsHermitian]
  ext x y
  rw [Matrix.conjTranspose_apply, zeroOneHotMaxKColorHam]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.sum_apply, smul_eq_mul]
  have hedge : ∀ e : Sym2 V,
      star (zeroOneHotEdgeEqOp m e y x) = zeroOneHotEdgeEqOp m e x y := by
    intro e
    induction e using Sym2.ind with
    | _ u v =>
      rw [zeroOneHotEdgeEqOp_apply, zeroOneHotEdgeEqOp_apply]
      by_cases hxy : x = y
      · subst hxy
        simp only [↓reduceIte, star_add, star_sum]
        congr 1
        · split_ifs <;> simp
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          split_ifs <;> simp
      · have hyx : y ≠ x := fun h ↦ hxy h.symm
        simp [hxy, hyx]
  rw [star_sub, star_mul', star_sum, Finset.sum_congr rfl fun e _ ↦ hedge e]
  have hcard : star (G.edgeFinset.card : ℂ) = (G.edgeFinset.card : ℂ) := by
    simp
  rw [hcard]
  by_cases hxy : x = y
  · subst hxy; simp
  · have hyx : y ≠ x := fun h ↦ hxy h.symm
    simp [hxy, hyx]

/-- Faithful expectation value of `zeroOneHotMaxKColorHam m G` on every valid `01`-hot state
`|zeroOneHotEncodeMulti V m y⟩` (Sec. 4.2.2, lines 1076–1077). -/
theorem ketExpectation_zeroOneHotMaxKColorHam_valid {V : Type*} [Fintype V] [DecidableEq V]
    (m : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] (y : V → Fin (m + 1)) :
    ketExpectation (zeroOneHotMaxKColorHam m G) (zeroOneHotEncodeMulti V m y) =
      (maxKColorCost G y : ℂ) := by
  let x := zeroOneHotEncodeMulti V m y
  have hedge : ∀ e : Sym2 V,
      zeroOneHotEdgeEqOp m e x x =
        if edgeColorNe y e = false then (1 : ℂ) else 0 := by
    intro e
    induction e using Sym2.ind with
    | _ u v =>
      rw [zeroOneHotEdgeEqOp_apply, edgeColorNe_mk]
      simp only [↓reduceIte, decide_eq_false_iff_not, not_not]
      have hzero_iff : ∀ w : V, (fun j : Fin m ↦ x (w, j)) = 0 ↔ y w = 0 := by
        intro w
        constructor
        · intro h
          have h' : zeroOneHotEncode m (y w) = zeroOneHotEncode m 0 := by
            simpa [x, zeroOneHotEncodeMulti, zeroOneHotEncode_zero] using h
          exact zeroOneHotEncode_injective m h'
        · intro h
          ext j
          simp [x, zeroOneHotEncodeMulti, h]
      by_cases huv : y u = y v
      · simp only [huv, ↓reduceIte]
        by_cases hy0 : y v = 0
        · have h0u : (fun j : Fin m ↦ x (u, j)) = 0 := (hzero_iff u).mpr (huv.trans hy0)
          have h0v : (fun j : Fin m ↦ x (v, j)) = 0 := (hzero_iff v).mpr hy0
          simp only [h0u, h0v, and_self, ↓reduceIte]
          have hsum0 : ∀ j : Fin m,
              (if x (u, j) = true ∧ x (v, j) = true then (1 : ℂ) else 0) = 0 := fun j ↦ by
            have := congrFun h0u j
            simp [this, Bool.zero_eq_false]
          simp [hsum0]
        · have hne0 : ¬ ((fun j : Fin m ↦ x (u, j)) = 0 ∧ (fun j : Fin m ↦ x (v, j)) = 0) := by
            intro h; exact hy0 ((hzero_iff v).mp h.2)
          simp only [hne0, ↓reduceIte, zero_add]
          let j₀ : Fin m := ⟨(y v).val - 1, by omega⟩
          have hpt : ∀ j : Fin m,
              (if x (u, j) = true ∧ x (v, j) = true then (1 : ℂ) else 0) =
                if j = j₀ then (1 : ℂ) else 0 := by
            intro j
            simp only [x, zeroOneHotEncodeMulti, zeroOneHotEncode, huv, decide_eq_true_eq,
              and_self, Fin.ext_iff, j₀]
            have hvpos : (y v).val ≠ 0 := fun h ↦ hy0 (Fin.ext h)
            have hiff : j.val + 1 = (y v).val ↔ j.val = (y v).val - 1 := by omega
            simp only [hiff]
          rw [Finset.sum_congr rfl fun j _ ↦ hpt j]
          simp
      · simp only [huv, ↓reduceIte]
        have hnot0 : ¬ ((fun j : Fin m ↦ x (u, j)) = 0 ∧ (fun j : Fin m ↦ x (v, j)) = 0) := by
          intro h
          exact huv (((hzero_iff u).mp h.1).trans ((hzero_iff v).mp h.2).symm)
        have hnot1 : ∀ j : Fin m,
            (if x (u, j) = true ∧ x (v, j) = true then (1 : ℂ) else 0) = 0 := by
          intro j
          have hfalse : ¬ (x (u, j) = true ∧ x (v, j) = true) := by
            rintro ⟨hu, hv⟩
            simp only [x, zeroOneHotEncodeMulti, zeroOneHotEncode, decide_eq_true_eq] at hu hv
            exact huv (Fin.ext (hu.symm.trans hv))
          simp [hfalse]
        simp [hnot0, hnot1]
  rw [ketExpectation_eq_diag, zeroOneHotMaxKColorHam, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, Matrix.sum_apply, smul_eq_mul, Finset.sum_congr rfl fun e _ ↦ hedge e]
  simp only [↓reduceIte, mul_one, maxKColorCost_eq_card_sub_eq]
  push_cast
  simp only [apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero]

private lemma zeroOneHotVertexZeroProj_mul_eq_pauliZ_sum {V : Type*} [Fintype V] [DecidableEq V]
    (m : ℕ) {u v : V} (huv : u ≠ v) :
    zeroOneHotVertexZeroProj m u * zeroOneHotVertexZeroProj m v =
      ((2 : ℂ) ^ (2 * m))⁻¹ •
        ∑ p : Finset (Fin m) × Finset (Fin m),
          pauliZPow (fun q : V × Fin m ↦
            decide ((q.1 = u ∧ q.2 ∈ p.1) ∨ (q.1 = v ∧ q.2 ∈ p.2))) := by
  rw [zeroOneHotVertexZeroProj, zeroOneHotVertexZeroProj, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, ← mul_inv, ← pow_add, ← two_mul]
  congr 1
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product']
  refine Finset.sum_congr (by ext ⟨s₁, s₂⟩; simp) fun ⟨s₁, s₂⟩ _ ↦ ?_
  rw [pauliZPow_mul]
  congr 1
  ext ⟨w, j⟩
  change xor (decide (w = u ∧ j ∈ s₁)) (decide (w = v ∧ j ∈ s₂)) =
    decide ((w = u ∧ j ∈ s₁) ∨ (w = v ∧ j ∈ s₂))
  by_cases hwu : w = u
  · subst hwu; simp [huv]
  · by_cases hwv : w = v
    · subst hwv; simp [hwu]
    · simp [hwu, hwv]

/-- Exact `2(k - 1) = 2m`-locality of `zeroOneHotMaxKColorHam m G` whenever `1 ≤ m` (`k ≥ 2`) and
`G` has at least one edge (Sec. 4.2.2, line 1077; Table 1, `01`-Hot column: Cost Hamiltonian
`2(d - 1)`-local). -/
theorem hasExactQubitLocality_zeroOneHotMaxKColorHam {V : Type*} [Fintype V] [DecidableEq V]
    {m : ℕ} (hm : 1 ≤ m) (G : SimpleGraph V) [DecidableRel G.Adj] (hE : G.edgeFinset.Nonempty) :
    HasExactQubitLocality (2 * m) (zeroOneHotMaxKColorHam m G) := by
  have h1proj_eq : ∀ (u v : V) (j : Fin m),
      zeroOneHotVertexOneProj u j * zeroOneHotVertexOneProj v j =
        (1 / 4 : ℂ) •
          ((1 : Matrix (V × Fin m → Bool) (V × Fin m → Bool) ℂ) -
            singleQubitZ (u, j) - singleQubitZ (v, j) +
            singleQubitZ (u, j) * singleQubitZ (v, j)) := by
    intro u v j
    simp only [zeroOneHotVertexOneProj, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have h14 : (1 / 2 : ℂ) * (1 / 2 : ℂ) = 1 / 4 := by norm_num
    rw [h14]
    congr 1
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
    abel
  have h1proj_loc : ∀ (u v : V) (j : Fin m),
      IsLocalQubitOp 2 (zeroOneHotVertexOneProj u j * zeroOneHotVertexOneProj v j) := by
    intro u v j
    rw [h1proj_eq u v j]
    refine isLocalQubitOp_smul _ (isLocalQubitOp_add
      (isLocalQubitOp_sub
        (isLocalQubitOp_sub (isLocalQubitOp_one 2)
          (isLocalQubitOp_mono (by omega) (isLocalQubitOp_singleQubitZ (u, j))))
        (isLocalQubitOp_mono (by omega) (isLocalQubitOp_singleQubitZ (v, j))))
      (isLocalQubitOp_singleQubitZ_mul (u, j) (v, j)))
  have hloc : IsLocalQubitOp (2 * m) (zeroOneHotMaxKColorHam m G) := by
    rw [zeroOneHotMaxKColorHam]
    refine isLocalQubitOp_sub (isLocalQubitOp_smul _ (isLocalQubitOp_one _))
      (isLocalQubitOp_sum _ _ fun e he ↦ ?_)
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := G.ne_of_adj (G.mem_edgeFinset.mp he)
      simp only [zeroOneHotEdgeEqOp, Sym2.lift_mk]
      refine isLocalQubitOp_add ?_
        (isLocalQubitOp_sum _ _ fun j _ ↦ isLocalQubitOp_mono (by omega) (h1proj_loc u v j))
      rw [zeroOneHotVertexZeroProj_mul_eq_pauliZ_sum m huv]
      refine isLocalQubitOp_smul _ (isLocalQubitOp_sum _ _ fun p _ ↦ ?_)
      have hp : pauliZPow (fun q : V × Fin m ↦
          decide ((q.1 = u ∧ q.2 ∈ p.1) ∨ (q.1 = v ∧ q.2 ∈ p.2))) =
        pauliString 0 (fun q : V × Fin m ↦
          decide ((q.1 = u ∧ q.2 ∈ p.1) ∨ (q.1 = v ∧ q.2 ∈ p.2))) := by
        simp [pauliString, pauliXPow_zero]
      rw [hp]
      refine isLocalQubitOp_pauliString _ _ ?_
      rw [pauliWeight_zero_left, Cslib.BitString.weight]
      have hsub : (Finset.univ.filter fun q : V × Fin m ↦
          decide ((q.1 = u ∧ q.2 ∈ p.1) ∨ (q.1 = v ∧ q.2 ∈ p.2)) = true) ⊆
          ({u, v} : Finset V) ×ˢ (Finset.univ : Finset (Fin m)) := by
        intro ⟨w, j⟩ hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
          Finset.mem_product, Finset.mem_insert, Finset.mem_singleton, and_true] at hw ⊢
        rcases hw with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
      calc
        (Finset.univ.filter _).card
            ≤ (({u, v} : Finset V) ×ˢ (Finset.univ : Finset (Fin m))).card :=
              Finset.card_le_card hsub
        _ = 2 * m := by simp [Finset.card_product, Finset.card_pair huv]
  rw [hasExactQubitLocality_iff]
  refine ⟨hloc, ?_⟩
  obtain ⟨e₀, he₀⟩ := hE
  induction e₀ using Sym2.ind with
  | _ u₀ v₀ =>
    have huv₀ : u₀ ≠ v₀ := G.ne_of_adj (G.mem_edgeFinset.mp he₀)
    let b₀ : V × Fin m → Bool := fun q ↦ decide (q.1 = u₀ ∨ q.1 = v₀)
    have hb0_wt : pauliWeight 0 b₀ = 2 * m := by
      rw [pauliWeight_zero_left, Cslib.BitString.weight]
      have hf : (Finset.univ.filter fun q : V × Fin m ↦ b₀ q = true) =
          ({u₀, v₀} : Finset V) ×ˢ (Finset.univ : Finset (Fin m)) := by
        ext ⟨w, j⟩; simp [b₀]
      rw [hf, Finset.card_product, Finset.card_pair huv₀, Finset.card_univ, Fintype.card_fin]
    have hb0_ne : b₀ ≠ 0 := by
      intro h
      have := congrFun h (u₀, ⟨0, by omega⟩)
      simp [b₀] at this
    refine ⟨0, b₀, ?_, hb0_wt⟩
    have hcoeff_z0 : ∀ (u v : V), u ≠ v →
        pauliCoeff (zeroOneHotVertexZeroProj m u * zeroOneHotVertexZeroProj m v) 0 b₀ =
          if s(u, v) = s(u₀, v₀) then ((2 : ℂ) ^ (2 * m))⁻¹ else 0 := by
      intro u v huv
      rw [zeroOneHotVertexZeroProj_mul_eq_pauliZ_sum m huv, pauliCoeff_smul, pauliCoeff_sum]
      by_cases hse : s(u, v) = s(u₀, v₀)
      · simp only [hse, ↓reduceIte]
        have hpt : ∀ p : Finset (Fin m) × Finset (Fin m),
            pauliCoeff (pauliZPow (fun q : V × Fin m ↦
              decide ((q.1 = u ∧ q.2 ∈ p.1) ∨ (q.1 = v ∧ q.2 ∈ p.2)))) 0 b₀ =
              if p = (Finset.univ, Finset.univ) then (1 : ℂ) else 0 := by
          intro p
          rw [pauliCoeff_pauliZPow]
          simp only [true_and]
          have huv_set : ∀ w : V, (w = u ∨ w = v) ↔ (w = u₀ ∨ w = v₀) := by
            rcases Sym2.eq_iff.mp hse with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · intro w; rfl
            · intro w; exact or_comm
          have hiff :
              b₀ = (fun q : V × Fin m ↦
                decide ((q.1 = u ∧ q.2 ∈ p.1) ∨ (q.1 = v ∧ q.2 ∈ p.2))) ↔
              p = (Finset.univ, Finset.univ) := by
            constructor
            · intro h
              refine Prod.ext ?_ ?_
              · ext j
                have hj := congrFun h (u, j)
                have hu_in : u = u₀ ∨ u = v₀ := (huv_set u).mp (Or.inl rfl)
                have htrue : b₀ (u, j) = true := by simp [b₀, hu_in]
                rw [htrue] at hj
                simpa [huv] using hj.symm
              · ext j
                have hj := congrFun h (v, j)
                have hv_in : v = u₀ ∨ v = v₀ := (huv_set v).mp (Or.inr rfl)
                have htrue : b₀ (v, j) = true := by simp [b₀, hv_in]
                rw [htrue] at hj
                simpa [huv.symm] using hj.symm
            · rintro rfl
              ext ⟨w, j⟩
              simp [b₀, huv_set w]
          by_cases hp : p = (Finset.univ, Finset.univ)
          · have h1 := hiff.mpr hp
            simp only [hp, h1, ↓reduceIte]
          · have h1 : b₀ ≠ fun q : V × Fin m ↦
                decide ((q.1 = u ∧ q.2 ∈ p.1) ∨ (q.1 = v ∧ q.2 ∈ p.2)) :=
              fun h ↦ hp (hiff.mp h)
            simp only [hp, h1, ↓reduceIte]
        rw [Finset.sum_congr rfl fun p _ ↦ hpt p]
        simp
      · simp only [hse, ↓reduceIte]
        have hzero : ∀ p : Finset (Fin m) × Finset (Fin m),
            pauliCoeff (pauliZPow (fun q : V × Fin m ↦
              decide ((q.1 = u ∧ q.2 ∈ p.1) ∨ (q.1 = v ∧ q.2 ∈ p.2)))) 0 b₀ = 0 := by
          intro p
          rw [pauliCoeff_pauliZPow]
          have hne : b₀ ≠ fun q : V × Fin m ↦
              decide ((q.1 = u ∧ q.2 ∈ p.1) ∨ (q.1 = v ∧ q.2 ∈ p.2)) := by
            intro h
            have hu0 : u₀ = u ∨ u₀ = v := by
              have := congrFun h (u₀, ⟨0, by omega⟩)
              simp only [b₀, true_or, decide_true, true_eq_decide_iff] at this
              exact this.imp And.left And.left
            have hv0 : v₀ = u ∨ v₀ = v := by
              have := congrFun h (v₀, ⟨0, by omega⟩)
              simp only [b₀, or_true, decide_true, true_eq_decide_iff] at this
              exact this.imp And.left And.left
            apply hse
            rcases hu0 with rfl | rfl <;> rcases hv0 with rfl | rfl
            · exact absurd rfl huv₀
            · rfl
            · exact Sym2.eq_swap
            · exact absurd rfl huv₀
          simp only [hne, and_false, ↓reduceIte]
        rw [Finset.sum_congr rfl fun p _ ↦ hzero p]
        simp
    have hcoeff_1 : ∀ (u v : V), u ≠ v →
        pauliCoeff (∑ j : Fin m, zeroOneHotVertexOneProj u j * zeroOneHotVertexOneProj v j) 0 b₀ =
          if m = 1 ∧ s(u, v) = s(u₀, v₀) then (1 / 4 : ℂ) else 0 := by
      intro u v huv
      by_cases hm1 : m = 1
      · subst hm1
        simp only [true_and, Fin.sum_univ_one]
        rw [h1proj_eq u v (0 : Fin 1), pauliCoeff_smul, pauliCoeff_add, pauliCoeff_sub,
          pauliCoeff_sub, pauliCoeff_one]
        have hzu : pauliCoeff (singleQubitZ (u, (0 : Fin 1))) 0 b₀ = 0 := by
          rw [singleQubitZ_eq_pauliZPow, pauliCoeff_pauliZPow]
          have hne : b₀ ≠ fun q : V × Fin 1 ↦ decide (q = (u, 0)) := by
            intro h
            have h1 := congrFun h (u₀, 0)
            have h2 := congrFun h (v₀, 0)
            simp only [b₀, true_or, or_true, decide_true, true_eq_decide_iff, Prod.mk.injEq,
              and_true] at h1 h2
            exact huv₀ (h1.trans h2.symm)
          simp only [hne, and_false, ↓reduceIte]
        have hzv : pauliCoeff (singleQubitZ (v, (0 : Fin 1))) 0 b₀ = 0 := by
          rw [singleQubitZ_eq_pauliZPow, pauliCoeff_pauliZPow]
          have hne : b₀ ≠ fun q : V × Fin 1 ↦ decide (q = (v, 0)) := by
            intro h
            have h1 := congrFun h (u₀, 0)
            have h2 := congrFun h (v₀, 0)
            simp only [b₀, true_or, or_true, decide_true, true_eq_decide_iff, Prod.mk.injEq,
              and_true] at h1 h2
            exact huv₀ (h1.trans h2.symm)
          simp only [hne, and_false, ↓reduceIte]
        have hzz :
            singleQubitZ (u, (0 : Fin 1)) * singleQubitZ (v, (0 : Fin 1)) =
              pauliZPow (fun q : V × Fin 1 ↦ decide (q.1 = u ∨ q.1 = v)) := by
          rw [singleQubitZ_eq_pauliZPow, singleQubitZ_eq_pauliZPow, pauliZPow_mul]
          congr 1
          ext ⟨w, j⟩
          have hj : j = 0 := Subsingleton.elim j 0
          subst hj
          change xor (decide ((w, (0 : Fin 1)) = (u, 0)))
              (decide ((w, (0 : Fin 1)) = (v, 0))) = decide (w = u ∨ w = v)
          by_cases hwu : w = u
          · subst hwu
            rw [decide_eq_true rfl, decide_eq_false (fun h ↦ huv (Prod.mk.inj h).1)]
            simp
          · by_cases hwv : w = v
            · subst hwv
              rw [decide_eq_false (fun h ↦ hwu (Prod.mk.inj h).1), decide_eq_true rfl]
              simp
            · rw [decide_eq_false (fun h ↦ hwu (Prod.mk.inj h).1),
                decide_eq_false (fun h ↦ hwv (Prod.mk.inj h).1)]
              simp [hwu, hwv]
        rw [hzu, hzv, hzz, pauliCoeff_pauliZPow]
        simp only [hb0_ne, and_false, ↓reduceIte, sub_zero, zero_add, true_and]
        have hiff : b₀ = (fun q : V × Fin 1 ↦ decide (q.1 = u ∨ q.1 = v)) ↔
            s(u, v) = s(u₀, v₀) := by
          constructor
          · intro h
            have hu0 : u₀ = u ∨ u₀ = v := by
              have := congrFun h (u₀, 0); simpa [b₀] using this
            have hv0 : v₀ = u ∨ v₀ = v := by
              have := congrFun h (v₀, 0); simpa [b₀] using this
            rcases hu0 with rfl | rfl <;> rcases hv0 with rfl | rfl
            · exact absurd rfl huv₀
            · rfl
            · exact Sym2.eq_swap
            · exact absurd rfl huv₀
          · intro hse
            ext ⟨w, j⟩
            rcases Sym2.eq_iff.mp hse with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rfl
            · simp [b₀, or_comm]
        by_cases hse : s(u, v) = s(u₀, v₀)
        · have h1 := hiff.mpr hse
          simp only [hse, h1, ↓reduceIte, mul_one]
        · have h1 : b₀ ≠ fun q : V × Fin 1 ↦ decide (q.1 = u ∨ q.1 = v) :=
            fun h ↦ hse (hiff.mp h)
          simp only [hse, h1, ↓reduceIte, mul_zero]
      · simp only [hm1, false_and, ↓reduceIte]
        have hm2 : 2 < 2 * m := by omega
        by_contra hne
        have hle := (isLocalQubitOp_iff.mp (isLocalQubitOp_sum _ _ fun j _ ↦ h1proj_loc u v j))
          0 b₀ hne
        omega
    have heval : ∀ e ∈ G.edgeFinset,
        pauliCoeff (zeroOneHotEdgeEqOp m e) 0 b₀ =
          if e = s(u₀, v₀) then
            ((2 : ℂ) ^ (2 * m))⁻¹ + (if m = 1 then (1 / 4 : ℂ) else 0)
          else 0 := by
      intro e he
      induction e using Sym2.ind with
      | _ u v =>
        have huv : u ≠ v := G.ne_of_adj (G.mem_edgeFinset.mp he)
        simp only [zeroOneHotEdgeEqOp, Sym2.lift_mk, pauliCoeff_add, hcoeff_z0 u v huv,
          hcoeff_1 u v huv]
        by_cases hse : s(u, v) = s(u₀, v₀) <;> by_cases hm1 : m = 1 <;> simp [hse, hm1]
    rw [zeroOneHotMaxKColorHam, pauliCoeff_sub, pauliCoeff_smul, pauliCoeff_one, pauliCoeff_sum,
      Finset.sum_congr rfl heval, Finset.sum_ite_eq']
    simp only [hb0_ne, he₀, and_false, ↓reduceIte, mul_zero, zero_sub, neg_ne_zero]
    by_cases hm1 : m = 1
    · subst hm1; norm_num
    · simp only [hm1, ↓reduceIte, add_zero]
      exact inv_ne_zero (pow_ne_zero (2 * m) (by norm_num : (2 : ℂ) ≠ 0))

/-- Single-qubit-toggle term `X_{v, j} ∏_{i ≠ j} (I + Z_{v, i}) / 2` coupling `|0…0⟩ ↔ |e_j⟩`
inside vertex `v`'s `01`-hot subspace while annihilating all weight `≥ 2` states (Table 1,
`01`-Hot column: `(d - 1)`-local mixing operator). -/
noncomputable def zeroOneHotToggleOp {V : Type*} [Fintype V] [DecidableEq V] (m : ℕ)
    (v : V) (j : Fin m) : Matrix (V × Fin m → Bool) (V × Fin m → Bool) ℂ :=
  ((2 : ℂ) ^ (m - 1))⁻¹ •
    ∑ s ∈ (Finset.univ.erase j).powerset,
      pauliString (fun q : V × Fin m ↦ decide (q = (v, j)))
        (fun q : V × Fin m ↦ decide (q.1 = v ∧ q.2 ∈ s))

/-- Feasibility-preserving multi-vertex `01`-hot mixing Hamiltonian
`∑_{v : V} ∑_{j : Fin m} X_{v, j} ∏_{i ≠ j} (I + Z_{v, i}) / 2` (Table 1, `01`-Hot column). -/
noncomputable def zeroOneHotMixer (V : Type*) [Fintype V] [DecidableEq V] (m : ℕ) :
    Matrix (V × Fin m → Bool) (V × Fin m → Bool) ℂ :=
  ∑ v : V, ∑ j : Fin m, zeroOneHotToggleOp m v j

private lemma zeroOneHotToggleOp_apply {V : Type*} [Fintype V] [DecidableEq V] (m : ℕ)
    (v : V) (j : Fin m) (x y : V × Fin m → Bool) :
    zeroOneHotToggleOp m v j x y =
      if y = x + (fun q : V × Fin m ↦ decide (q = (v, j))) ∧
          ∀ i : Fin m, i ≠ j → x (v, i) = false then
        (1 : ℂ)
      else 0 := by
  let evj : V × Fin m → Bool := fun q ↦ decide (q = (v, j))
  rw [zeroOneHotToggleOp, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  have hterm : ∀ s ∈ (Finset.univ.erase j).powerset,
      pauliString evj (fun q : V × Fin m ↦ decide (q.1 = v ∧ q.2 ∈ s)) x y =
        if y = x + evj then ∏ i ∈ s, (signVal (x (v, i)) : ℂ) else 0 := by
    intro s hs
    have hjs : j ∉ s := fun h ↦ (Finset.notMem_erase j Finset.univ) (Finset.mem_powerset.mp hs h)
    rw [pauliString, Matrix.mul_apply]
    have hinner : ∀ z : V × Fin m → Bool,
        pauliXPow evj x z *
          pauliZPow (fun q : V × Fin m ↦ decide (q.1 = v ∧ q.2 ∈ s)) z y =
        if z = y ∧ y = x + evj then ∏ i ∈ s, (signVal (x (v, i)) : ℂ) else 0 := by
      intro z
      rw [pauliXPow_apply, pauliZPow_apply]
      by_cases hzy : z = y
      · subst hzy
        by_cases hy : z = x + evj
        · subst hy
          simp only [↓reduceIte, one_mul, and_self]
          have hmask : (fun q : V × Fin m ↦ decide (q.1 = v ∧ q.2 ∈ s)) =
              fun q ↦ decide (q ∈ s.image fun i ↦ (v, i)) := by
            ext ⟨w, i⟩
            simp only [Finset.mem_image, Prod.mk.injEq, decide_eq_decide]
            constructor
            · rintro ⟨rfl, hi⟩; exact ⟨i, hi, rfl, rfl⟩
            · rintro ⟨i', hi', rfl, rfl⟩; exact ⟨rfl, hi'⟩
          rw [hmask, signVal_dotProduct_indicator_finset,
            Finset.prod_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).2)]
          refine Finset.prod_congr rfl fun i hi ↦ ?_
          have hij : i ≠ j := fun h ↦ hjs (h ▸ hi)
          have hval : (x + evj) (v, i) = x (v, i) := by
            change xor (x (v, i)) (decide ((v, i) = (v, j))) = x (v, i)
            simp [hij]
          rw [hval]
        · simp [hy]
      · simp [hzy]
    rw [Finset.sum_congr rfl fun z _ ↦ hinner z]
    by_cases hy : y = x + evj
    · simp [hy]
    · simp [hy]
  rw [Finset.sum_congr rfl hterm]
  change ((2 : ℂ) ^ (m - 1))⁻¹ *
      (∑ s ∈ (Finset.univ.erase j).powerset,
        if y = x + evj then ∏ i ∈ s, (signVal (x (v, i)) : ℂ) else 0) =
    if y = x + evj ∧ ∀ i : Fin m, i ≠ j → x (v, i) = false then (1 : ℂ) else 0
  by_cases hy : y = x + evj
  · simp only [hy, true_and, ↓reduceIte]
    rw [← Finset.prod_one_add]
    have hfac : ∀ i ∈ Finset.univ.erase j,
        (1 + (signVal (x (v, i)) : ℂ)) = if x (v, i) = false then (2 : ℂ) else 0 := by
      intro i _
      cases x (v, i)
      · simp [Cslib.BitString.signVal]; norm_num
      · simp [Cslib.BitString.signVal]
    rw [Finset.prod_congr rfl hfac]
    split_ifs with hall
    · have hconst : ∀ i ∈ Finset.univ.erase j,
          (if x (v, i) = false then (2 : ℂ) else 0) = 2 := by
        intro i hi
        simp [hall i (Finset.ne_of_mem_erase hi)]
      rw [Finset.prod_congr rfl hconst, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
      exact inv_mul_cancel₀ (pow_ne_zero (m - 1) (by norm_num : (2 : ℂ) ≠ 0))
    · push Not at hall
      rcases hall with ⟨i₀, hi₀ne, hi₀⟩
      have hmem : i₀ ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hi₀ne, Finset.mem_univ _⟩
      rw [Finset.prod_eq_zero hmem (by simp [hi₀]), mul_zero]
  · simp [hy]

/-- `zeroOneHotMixer V m` is Hermitian. -/
theorem zeroOneHotMixer_isHermitian (V : Type*) [Fintype V] [DecidableEq V] (m : ℕ) :
    (zeroOneHotMixer V m).IsHermitian := by
  rw [Matrix.IsHermitian]
  ext x y
  rw [Matrix.conjTranspose_apply, zeroOneHotMixer, Matrix.sum_apply, Matrix.sum_apply, star_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Matrix.sum_apply, Matrix.sum_apply, star_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [zeroOneHotToggleOp_apply, zeroOneHotToggleOp_apply]
  let evj : V × Fin m → Bool := fun q ↦ decide (q = (v, j))
  have hiff :
      (x = y + evj ∧ ∀ i : Fin m, i ≠ j → y (v, i) = false) ↔
        (y = x + evj ∧ ∀ i : Fin m, i ≠ j → x (v, i) = false) := by
    constructor
    · rintro ⟨rfl, hy⟩
      refine ⟨by rw [add_assoc, boolVec_add_self'', add_zero], fun i hi ↦ ?_⟩
      change xor (y (v, i)) (decide ((v, i) = (v, j))) = false
      simp [hi, hy i hi]
    · rintro ⟨rfl, hx⟩
      refine ⟨by rw [add_assoc, boolVec_add_self'', add_zero], fun i hi ↦ ?_⟩
      change xor (x (v, i)) (decide ((v, i) = (v, j))) = false
      simp [hi, hx i hi]
  change star (if x = y + evj ∧ ∀ i : Fin m, i ≠ j → y (v, i) = false then (1 : ℂ) else 0) =
    if y = x + evj ∧ ∀ i : Fin m, i ≠ j → x (v, i) = false then (1 : ℂ) else 0
  split_ifs with h1 h2 h3
  · exact star_one ℂ
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h3) h1
  · exact star_zero ℂ

/-- `zeroOneHotMixer V m` strictly preserves `IsZeroOneHotValid m` (never couples valid states to
invalid states, and annihilates every state of weight `≥ 2`). -/
theorem zeroOneHotMixer_preserves_valid {V : Type*} [Fintype V] [DecidableEq V] (m : ℕ)
    {x y : V × Fin m → Bool} (hne : zeroOneHotMixer V m x y ≠ 0) :
    IsZeroOneHotValid m x ↔ IsZeroOneHotValid m y := by
  rw [zeroOneHotMixer, Matrix.sum_apply] at hne
  obtain ⟨v₀, _, hv₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  rw [Matrix.sum_apply] at hv₀
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv₀
  rw [zeroOneHotToggleOp_apply] at hj₀
  have hcond :
      y = x + (fun q : V × Fin m ↦ decide (q = (v₀, j₀))) ∧
        ∀ i : Fin m, i ≠ j₀ → x (v₀, i) = false := by
    by_contra h
    exact hj₀ (by simp [h])
  rcases hcond with ⟨rfl, hall⟩
  have hother : ∀ v : V, v ≠ v₀ →
      (fun i : Fin m ↦ (x + (fun q : V × Fin m ↦ decide (q = (v₀, j₀)))) (v, i)) =
        (fun i : Fin m ↦ x (v, i)) := by
    intro v hv
    ext i
    change xor (x (v, i)) (decide ((v, i) = (v₀, j₀))) = x (v, i)
    simp [hv]
  have hv0_x : IsZeroOneHotCodeword (fun i : Fin m ↦ x (v₀, i)) := by
    rw [IsZeroOneHotCodeword, Cslib.BitString.weight]
    have hsub : (Finset.univ.filter fun i : Fin m ↦ x (v₀, i) = true) ⊆ {j₀} := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hi ⊢
      by_contra hne
      rw [hall i hne] at hi
      exact Bool.false_ne_true hi
    exact (Finset.card_le_card hsub).trans (by simp)
  have hv0_y : IsZeroOneHotCodeword
      (fun i : Fin m ↦ (x + (fun q : V × Fin m ↦ decide (q = (v₀, j₀)))) (v₀, i)) := by
    rw [IsZeroOneHotCodeword, Cslib.BitString.weight]
    have hsub :
        (Finset.univ.filter fun i : Fin m ↦
          (x + (fun q : V × Fin m ↦ decide (q = (v₀, j₀)))) (v₀, i) = true) ⊆ {j₀} := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hi ⊢
      by_contra hne
      have hval : (x + (fun q : V × Fin m ↦ decide (q = (v₀, j₀)))) (v₀, i) = false := by
        change xor (x (v₀, i)) (decide ((v₀, i) = (v₀, j₀))) = false
        simp [hne, hall i hne]
      rw [hval] at hi
      exact Bool.false_ne_true hi
    exact (Finset.card_le_card hsub).trans (by simp)
  constructor <;> intro hv v
  · by_cases heq : v = v₀
    · subst heq; exact hv0_y
    · rw [hother v heq]; exact hv v
  · by_cases heq : v = v₀
    · subst heq; exact hv0_x
    · rw [← hother v heq]; exact hv v

/-- The unitary exponential `exp(-i β B_{01})` of `zeroOneHotMixer V m` strictly preserves the
valid `01`-hot subspace. -/
theorem exp_zeroOneHotMixer_preserves_valid {V : Type*} [Fintype V] [DecidableEq V] (m : ℕ)
    (β : ℂ) {x y : V × Fin m → Bool}
    (hxy : ¬ (IsZeroOneHotValid m x ↔ IsZeroOneHotValid m y)) :
    NormedSpace.exp ((-Complex.I * β) • zeroOneHotMixer V m) x y = 0 :=
  exp_preserves_pred (IsZeroOneHotValid m) (zeroOneHotMixer V m)
    (fun _ _ h ↦ zeroOneHotMixer_preserves_valid m h) (-Complex.I * β) x y hxy

/-- Exact `m = (d - 1)`-locality of `zeroOneHotMixer V m` whenever `1 ≤ m` and `V` is nonempty
(Table 1, `01`-Hot column: Mixing Operator `(d - 1)`-local). -/
theorem hasExactQubitLocality_zeroOneHotMixer (V : Type*) [Fintype V] [DecidableEq V] [Nonempty V]
    {m : ℕ} (hm : 1 ≤ m) :
    HasExactQubitLocality m (zeroOneHotMixer V m) := by
  have hloc : IsLocalQubitOp m (zeroOneHotMixer V m) := by
    rw [zeroOneHotMixer]
    refine isLocalQubitOp_sum _ _ fun v _ ↦ isLocalQubitOp_sum _ _ fun j _ ↦ ?_
    rw [zeroOneHotToggleOp]
    refine isLocalQubitOp_smul _ (isLocalQubitOp_sum _ _ fun s _ ↦ ?_)
    refine isLocalQubitOp_pauliString _ _ ?_
    rw [pauliWeight_eq_card_filter]
    have hsub : (Finset.univ.filter fun q : V × Fin m ↦
        (decide (q = (v, j)) || decide (q.1 = v ∧ q.2 ∈ s)) = true) ⊆
        ({v} : Finset V) ×ˢ (Finset.univ : Finset (Fin m)) := by
      intro ⟨w, i⟩ hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.or_eq_true, decide_eq_true_eq,
        Prod.mk.injEq, Finset.mem_product, Finset.mem_singleton, and_true] at hw ⊢
      rcases hw with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl
    calc
      (Finset.univ.filter _).card
          ≤ (({v} : Finset V) ×ˢ (Finset.univ : Finset (Fin m))).card := Finset.card_le_card hsub
      _ = m := by simp
  rw [hasExactQubitLocality_iff]
  refine ⟨hloc, ?_⟩
  let v₀ : V := Classical.arbitrary V
  let j₀ : Fin m := ⟨0, by omega⟩
  let a₀ : V × Fin m → Bool := fun q ↦ decide (q = (v₀, j₀))
  let b₀ : V × Fin m → Bool := fun q ↦ decide (q.1 = v₀ ∧ q.2 ∈ Finset.univ.erase j₀)
  refine ⟨a₀, b₀, ?_, ?_⟩
  · have hterm : ∀ (v : V) (j : Fin m),
        pauliCoeff (zeroOneHotToggleOp m v j) a₀ b₀ =
          if v = v₀ ∧ j = j₀ then ((2 : ℂ) ^ (m - 1))⁻¹ else 0 := by
      intro v j
      rw [zeroOneHotToggleOp, pauliCoeff_smul, pauliCoeff_sum]
      by_cases hvj : v = v₀ ∧ j = j₀
      · rcases hvj with ⟨rfl, rfl⟩
        simp only [and_self, ↓reduceIte]
        have hpt : ∀ s ∈ (Finset.univ.erase j₀).powerset,
            pauliCoeff (pauliString a₀ (fun q : V × Fin m ↦ decide (q.1 = v₀ ∧ q.2 ∈ s))) a₀ b₀ =
              if s = Finset.univ.erase j₀ then (1 : ℂ) else 0 := by
          intro s _
          rw [pauliCoeff_pauliString]
          simp only [true_and]
          have hiff :
              b₀ = (fun q : V × Fin m ↦ decide (q.1 = v₀ ∧ q.2 ∈ s)) ↔
                s = Finset.univ.erase j₀ := by
            constructor
            · intro h
              ext i
              have hi := congrFun h (v₀, i)
              simp only [b₀, Finset.mem_erase, Finset.mem_univ, and_true, true_and,
                decide_eq_decide] at hi
              simpa [Finset.mem_erase] using hi.symm
            · rintro rfl; rfl
          by_cases hs : s = Finset.univ.erase j₀
          · have h1 := hiff.mpr hs
            simp only [hs, h1, ↓reduceIte]
          · have h1 : b₀ ≠ fun q : V × Fin m ↦ decide (q.1 = v₀ ∧ q.2 ∈ s) :=
              fun h ↦ hs (hiff.mp h)
            simp only [hs, h1, ↓reduceIte]
        rw [Finset.sum_congr rfl hpt]
        have hmem : Finset.univ.erase j₀ ∈ (Finset.univ.erase j₀).powerset :=
          Finset.mem_powerset.mpr (Finset.Subset.refl _)
        simp [hmem]
      · simp only [hvj, ↓reduceIte]
        have hzero : ∀ s ∈ (Finset.univ.erase j).powerset,
            pauliCoeff (pauliString (fun q : V × Fin m ↦ decide (q = (v, j)))
              (fun q : V × Fin m ↦ decide (q.1 = v ∧ q.2 ∈ s))) a₀ b₀ = 0 := by
          intro s _
          rw [pauliCoeff_pauliString]
          have hne : a₀ ≠ fun q : V × Fin m ↦ decide (q = (v, j)) := by
            intro h
            have := congrFun h (v₀, j₀)
            simp only [a₀, decide_true, true_eq_decide_iff, Prod.mk.injEq] at this
            exact hvj ⟨this.1.symm, this.2.symm⟩
          simp only [hne, false_and, ↓reduceIte]
        rw [Finset.sum_congr rfl hzero]
        simp
    rw [zeroOneHotMixer, pauliCoeff_sum]
    have hinner : ∀ v : V,
        pauliCoeff (∑ j : Fin m, zeroOneHotToggleOp m v j) a₀ b₀ =
          if v = v₀ then ((2 : ℂ) ^ (m - 1))⁻¹ else 0 := by
      intro v
      rw [pauliCoeff_sum, Finset.sum_congr rfl fun j _ ↦ hterm v j]
      by_cases hv : v = v₀ <;> simp [hv]
    rw [Finset.sum_congr rfl fun v _ ↦ hinner v]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact inv_ne_zero (pow_ne_zero (m - 1) (by norm_num : (2 : ℂ) ≠ 0))
  · rw [pauliWeight_eq_card_filter]
    have hf : (Finset.univ.filter fun q : V × Fin m ↦ (a₀ q || b₀ q) = true) =
        ({v₀} : Finset V) ×ˢ (Finset.univ : Finset (Fin m)) := by
      ext ⟨w, i⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.or_eq_true, a₀, b₀,
        decide_eq_true_eq, Prod.mk.injEq, Finset.mem_erase, and_true, Finset.mem_product,
        Finset.mem_singleton]
      by_cases hi : i = j₀ <;> simp [hi]
    rw [hf, Finset.card_product]
    simp

end ZeroOneHotEncoding

end Papers.arxiv_2606_28234

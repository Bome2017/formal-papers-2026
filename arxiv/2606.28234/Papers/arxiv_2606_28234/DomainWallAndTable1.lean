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
public import Papers.arxiv_2606_28234.BinaryEncoding
public import Papers.arxiv_2606_28234.Defs
public import Papers.arxiv_2606_28234.OneHotEncoding
public import Papers.arxiv_2606_28234.QuditNdar
public import Papers.arxiv_2606_28234.ZeroOneHotEncoding

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# NDAR for Domain-Wall Encoding and Table 1 Encoding Comparison (Sections 4.2.3 & 4.3)

Formalizes Section 4.2.3 (Domain-wall encoding) and Section 4.3 / Table 1 (`tab:summary`,
comparison of all five encodings for Max-$d$-colorable subgraph) of `arXiv:2606.28234`:

- **Section 4.2.3 (Domain-wall encoding, `m = k - 1` qubits per vertex)**:
  - Domain-wall codeword bijection `domainWallEncode m : Fin (m + 1) → (Fin m → Bool)` mapping
    `r ↦ |1^r 0^{m-r}⟩` (line 1096), with `domainWallEncode m 0 = 0` (`|0…0⟩` attractor valid;
    line 1121, Table 1) and valid-state count `m + 1` (strictly `< 2^m` for `m ≥ 2`, i.e. `k ≥ 3`).
  - 1-local value indicator operators `domainWallIndicator hm v r` of the form `(I + Z_0)/2`,
    `(Z_r - Z_{r-1})/2`, and `(I - Z_{m-1})/2` (line 1099), yielding the exact 2-local QUBO cost
    Hamiltonian `domainWallMaxKColorHam hm G` (`ketExpectation = maxKColorCost G y` on all valid
    domain-wall states, `HasExactQubitLocality 2`; line 1100, Table 1).
  - 2-local feasibility-preserving domain-wall mixer `domainWallMixer V m` built from terms
    `X_j Z_{j+1} - Z_j X_{j+1}` and `± X_j` (line 1103): Hermitian, strictly preserves the valid
    domain-wall subspace (both generator and unitary exponential `exp(-i β B_DW)`), acts as the
    connected path adjacency matrix on valid codewords, and satisfies `HasExactQubitLocality 2`
    for `m ≥ 2` (`k ≥ 3`; Table 1).
  - Prefix-flip gauge `domainWallPrefixGauge m y = ⊗_v ⊗_{j < y_v} X_{v, j}` (line 1108): aligns
    `|0…0⟩ ↦ |ℰ_DW(y)⟩`, flips Pauli signs only (preserving Pauli support count and exact
    2-locality), does NOT multiply individual value indicators by an overall sign (lines
    1114–1117), and does NOT form a closed subgroup for `m ≥ 2`.
- **Section 4.3 / Table 1 (`tab:summary`)**:
  - Unified comparison theorem `table1_encoding_comparison` simultaneously establishing every
    property in Table 1 across Qudit, Binary/Gray, One-Hot, `01`-Hot, and Domain-Wall encodings,
    plus the unconditional non-degenerate `K_3` witness `unary_and_table1_witness`.

## Main definitions

- `Papers.arxiv_2606_28234.domainWallEncode`, `IsDomainWallCodeword`,
  `domainWallEncodeMulti`, `IsDomainWallValid`.
- `Papers.arxiv_2606_28234.domainWallIndicator`, `domainWallEdgeEqOp`,
  `domainWallMaxKColorHam`.
- `Papers.arxiv_2606_28234.domainWallFlipOp`, `domainWallMixer`, `domainWallPrefixGauge`.

## Main results

- `Papers.arxiv_2606_28234.isDomainWallCodeword_zero`,
  `Papers.arxiv_2606_28234.card_isDomainWallCodeword`,
  `Papers.arxiv_2606_28234.card_isDomainWallCodeword_lt_pow`,
  `Papers.arxiv_2606_28234.ketExpectation_domainWallMaxKColorHam_valid`,
  `Papers.arxiv_2606_28234.hasExactQubitLocality_domainWallMaxKColorHam`,
  `Papers.arxiv_2606_28234.exp_domainWallMixer_preserves_valid`,
  `Papers.arxiv_2606_28234.hasExactQubitLocality_domainWallMixer`,
  `Papers.arxiv_2606_28234.domainWallPrefixGauge_mulVec_zero`,
  `Papers.arxiv_2606_28234.ketExpectation_gaugeTransform_domainWallPrefixGauge`,
  `Papers.arxiv_2606_28234.domainWallIndicator_gaugeTransform_not_smul`,
  `Papers.arxiv_2606_28234.domainWallPrefixGauge_not_closed`,
  `Papers.arxiv_2606_28234.table1_encoding_comparison`,
  `Papers.arxiv_2606_28234.unary_and_table1_witness`.
-/

public section

namespace Papers.arxiv_2606_28234

open Cslib.Quantum Cslib.BitString Matrix

private lemma boolVec_add_self_dw {ι : Type*} (a : ι → Bool) : a + a = 0 := by
  ext i
  change xor (a i) (a i) = false
  cases a i <;> rfl

private lemma dotProduct_indicator_left_dw {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i₀ : ι) (b : ι → Bool) :
    (fun i ↦ decide (i = i₀)) ⬝ᵥ b = b i₀ := by
  change (∑ i : ι, decide (i = i₀) * b i) = b i₀
  have hpt : ∀ i : ι, decide (i = i₀) * b i = if i = i₀ then b i₀ else 0 := by
    intro i
    by_cases hi : i = i₀
    · subst hi
      simp only [decide_true, ↓reduceIte]
      exact Bool.true_and (b i)
    · simp only [hi, decide_false, ↓reduceIte]
      exact Bool.false_and (b i)
  simp [hpt]

private lemma singleQubitX_mul_singleQubitZ_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i j : ι) (x y : ι → Bool) :
    (singleQubitX i * singleQubitZ j) x y =
      if y = x + (fun k ↦ decide (k = i)) then (signVal (y j) : ℂ) else 0 := by
  rw [Matrix.mul_apply]
  simp_rw [singleQubitX_apply, singleQubitZ_apply]
  have hterm : ∀ z : ι → Bool,
      (if z = x + (fun k ↦ decide (k = i)) then (1 : ℂ) else 0) *
        (if z = y then (signVal (y j) : ℂ) else 0) =
      if z = y then (if y = x + (fun k ↦ decide (k = i)) then (signVal (y j) : ℂ) else 0)
      else 0 := by
    intro z
    by_cases hzy : z = y
    · subst hzy; split_ifs <;> simp
    · simp [hzy]
  rw [Finset.sum_congr rfl fun z _ ↦ hterm z]
  simp

private lemma singleQubitZ_mul_singleQubitX_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i j : ι) (x y : ι → Bool) :
    (singleQubitZ i * singleQubitX j) x y =
      if y = x + (fun k ↦ decide (k = j)) then (signVal (x i) : ℂ) else 0 := by
  rw [Matrix.mul_apply]
  simp_rw [singleQubitZ_apply, singleQubitX_apply]
  have hterm : ∀ z : ι → Bool,
      (if x = z then (signVal (z i) : ℂ) else 0) *
        (if y = z + (fun k ↦ decide (k = j)) then (1 : ℂ) else 0) =
      if z = x then (if y = x + (fun k ↦ decide (k = j)) then (signVal (x i) : ℂ) else 0)
      else 0 := by
    intro z
    by_cases hzx : z = x
    · subst hzx; split_ifs <;> simp
    · have hxz : x ≠ z := fun h ↦ hzx h.symm
      simp [hzx, hxz]
  rw [Finset.sum_congr rfl fun z _ ↦ hterm z]
  simp

private lemma singleQubitX_singleQubitZ_comm_of_ne {ι : Type*} [Fintype ι] [DecidableEq ι]
    {i j : ι} (hij : i ≠ j) :
    singleQubitZ i * singleQubitX j = singleQubitX j * singleQubitZ i := by
  rw [singleQubitZ_eq_pauliZPow, singleQubitX_eq_pauliXPow, pauliZPow_mul_pauliXPow]
  have hdot : (fun k : ι ↦ decide (k = j)) ⬝ᵥ (fun k : ι ↦ decide (k = i)) = false := by
    simpa [hij.symm] using dotProduct_indicator_left_dw j (fun k : ι ↦ decide (k = i))
  rw [hdot, signVal_false]
  simp

/-! ### Section 4.2.3: Domain-Wall Encoding and Cost Hamiltonian -/

section DomainWallEncoding

/-- Single-vertex domain-wall encoding `ℰ(r) = |1^r 0^{m-r}⟩` of `k = m + 1` colors into `m`
qubits (Sec. 4.2.3, line 1096). -/
def domainWallEncode (m : ℕ) (r : Fin (m + 1)) : Fin m → Bool :=
  fun i ↦ decide (i.val < r.val)

/-- Validity predicate for a single-vertex domain-wall codeword: all `1`-bits form a contiguous
prefix (`i ≤ j → x j = true → x i = true`, Sec. 4.2.3, lines 1091–1096). -/
def IsDomainWallCodeword {m : ℕ} (x : Fin m → Bool) : Prop :=
  ∀ i j : Fin m, i ≤ j → x j = true → x i = true

instance {m : ℕ} : DecidablePred (IsDomainWallCodeword (m := m)) :=
  fun x ↦ inferInstanceAs (Decidable (∀ i j : Fin m, i ≤ j → x j = true → x i = true))

/-- `domainWallEncode m 0 = 0`, so `|0…0⟩` encodes color `0` (Sec. 4.2.3, line 1096). -/
@[simp]
theorem domainWallEncode_zero (m : ℕ) : domainWallEncode m 0 = 0 := by
  ext i
  simp [domainWallEncode, Bool.zero_eq_false]

/-- The all-zeros attractor `|0…0⟩` IS always a valid domain-wall codeword (Sec. 4.2.3, line 1121;
Table 1, Domain-Wall column: `|00…0⟩` attractor feasible? Yes). -/
theorem isDomainWallCodeword_zero (m : ℕ) : IsDomainWallCodeword (0 : Fin m → Bool) := by
  intro i j _ hj
  simp [Bool.zero_eq_false] at hj

/-- Every encoded color `domainWallEncode m r` is a valid domain-wall codeword. -/
theorem isDomainWallCodeword_domainWallEncode (m : ℕ) (r : Fin (m + 1)) :
    IsDomainWallCodeword (domainWallEncode m r) := by
  intro i j hij hj
  simp only [domainWallEncode, decide_eq_true_eq] at hj ⊢
  exact lt_of_le_of_lt hij hj

/-- `domainWallEncode m` is injective. -/
theorem domainWallEncode_injective (m : ℕ) : Function.Injective (domainWallEncode m) := by
  intro r₁ r₂ h
  by_contra hne
  have hval : r₁.val ≠ r₂.val := fun hv ↦ hne (Fin.ext hv)
  rcases lt_or_gt_of_ne hval with hlt | hgt
  · have hi := congrFun h ⟨r₁.val, by omega⟩
    simp only [domainWallEncode, lt_irrefl, decide_false, hlt, decide_true] at hi
    exact Bool.false_ne_true hi
  · have hi := congrFun h ⟨r₂.val, by omega⟩
    simp only [domainWallEncode, lt_irrefl, decide_false, hgt, decide_true] at hi
    exact Bool.false_ne_true hi.symm

/-- Exact characterization of valid domain-wall codewords as the image of `domainWallEncode m`. -/
theorem isDomainWallCodeword_iff_exists_domainWallEncode {m : ℕ} (x : Fin m → Bool) :
    IsDomainWallCodeword x ↔ ∃ r : Fin (m + 1), x = domainWallEncode m r := by
  constructor
  · intro hx
    let r : Fin (m + 1) := ⟨weight x, Nat.lt_succ_of_le (Cslib.BitString.weight_le_length x)⟩
    refine ⟨r, ?_⟩
    ext i
    simp only [domainWallEncode, r]
    cases hxi : x i
    · symm
      rw [decide_eq_false_iff_not, not_lt]
      have hsub : (Finset.univ.filter fun j : Fin m ↦ x j = true) ⊆
          Finset.univ.filter fun j : Fin m ↦ j.val < i.val := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        by_contra hge
        have hle : i ≤ j := Fin.le_def.mpr (Nat.le_of_not_lt hge)
        have ht : x i = true := hx i j hle hj
        rw [hxi] at ht
        exact Bool.false_ne_true ht
      have hcard : (Finset.univ.filter fun j : Fin m ↦ j.val < i.val).card = i.val := by
        have himg : (Finset.univ.filter fun j : Fin m ↦ j.val < i.val) =
            (Finset.range i.val).attach.image (fun n ↦ ⟨n.1, by
              have := Finset.mem_range.mp n.2; omega⟩) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
          constructor
          · intro hlt; exact ⟨j.val, hlt, Fin.ext rfl⟩
          · rintro ⟨n, hn, rfl⟩; exact hn
        rw [himg, Finset.card_image_of_injective]
        · simp
        · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
      exact (Finset.card_le_card hsub).trans_eq hcard
    · symm
      rw [decide_eq_true_eq]
      have hsub : (Finset.univ.filter fun j : Fin m ↦ j.val ≤ i.val) ⊆
          Finset.univ.filter fun j : Fin m ↦ x j = true := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact hx j i (Fin.le_def.mpr hj) hxi
      have hcard : (Finset.univ.filter fun j : Fin m ↦ j.val ≤ i.val).card = i.val + 1 := by
        have himg : (Finset.univ.filter fun j : Fin m ↦ j.val ≤ i.val) =
            (Finset.range (i.val + 1)).attach.image (fun n ↦ ⟨n.1, by
              have := Finset.mem_range.mp n.2; omega⟩) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
          constructor
          · intro hle; exact ⟨j.val, Nat.lt_succ_of_le hle, Fin.ext rfl⟩
          · rintro ⟨n, hn, rfl⟩; exact Nat.lt_succ_iff.mp hn
        rw [himg, Finset.card_image_of_injective]
        · simp
        · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
      have hle := Finset.card_le_card hsub
      rw [hcard] at hle
      exact Nat.lt_of_succ_le hle
  · rintro ⟨r, rfl⟩
    exact isDomainWallCodeword_domainWallEncode m r

/-- Exact number of valid domain-wall codewords on `m` qubits is `m + 1 = k`. -/
theorem card_isDomainWallCodeword (m : ℕ) :
    (Finset.univ.filter fun x : Fin m → Bool ↦ IsDomainWallCodeword x).card = m + 1 := by
  have himg : (Finset.univ.filter fun x : Fin m → Bool ↦ IsDomainWallCodeword x) =
      Finset.univ.image (domainWallEncode m) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      isDomainWallCodeword_iff_exists_domainWallEncode]
    constructor
    · rintro ⟨r, rfl⟩; exact ⟨r, rfl⟩
    · rintro ⟨r, rfl⟩; exact ⟨r, rfl⟩
  rw [himg, Finset.card_image_of_injective _ (domainWallEncode_injective m),
    Finset.card_univ, Fintype.card_fin]

/-- For `m ≥ 2` (`k = m + 1 ≥ 3`), valid domain-wall codewords form a strict subset of `2^m`
computational basis states (`m + 1 < 2^m`), requiring hard feasibility constraints (`q ≤ 1`;
Table 1, Domain-Wall column). -/
theorem card_isDomainWallCodeword_lt_pow {m : ℕ} (hm : 2 ≤ m) :
    (Finset.univ.filter fun x : Fin m → Bool ↦ IsDomainWallCodeword x).card < 2 ^ m := by
  rw [card_isDomainWallCodeword]
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
    have h2 : 2 < 2 ^ n := lt_of_le_of_lt hn Nat.lt_two_pow_self
    omega

/-- Multi-vertex domain-wall encoding `(V → Fin (m + 1)) → (V × Fin m → Bool)`. -/
def domainWallEncodeMulti (V : Type*) (m : ℕ) (y : V → Fin (m + 1)) : V × Fin m → Bool :=
  fun p ↦ domainWallEncode m (y p.1) p.2

/-- Multi-vertex domain-wall feasibility predicate: every vertex register is a valid domain-wall
codeword. -/
def IsDomainWallValid {V : Type*} (m : ℕ) (x : V × Fin m → Bool) : Prop :=
  ∀ v : V, IsDomainWallCodeword (fun i ↦ x (v, i))

/-- `domainWallEncodeMulti` maps the constant-`0` coloring to `|0…0⟩`. -/
@[simp]
theorem domainWallEncodeMulti_zero (V : Type*) (m : ℕ) :
    domainWallEncodeMulti V m 0 = 0 := by
  ext ⟨v, i⟩
  simp [domainWallEncodeMulti]

/-- The all-zeros multi-vertex state `|0…0⟩` is always valid for domain-wall encoding (Sec. 4.2.3,
line 1121; Table 1). -/
theorem isDomainWallValid_zero {V : Type*} (m : ℕ) :
    IsDomainWallValid m (0 : V × Fin m → Bool) :=
  fun _ ↦ isDomainWallCodeword_zero m

/-- Every encoded coloring `domainWallEncodeMulti V m y` is domain-wall valid. -/
theorem isDomainWallValid_domainWallEncodeMulti {V : Type*} (m : ℕ) (y : V → Fin (m + 1)) :
    IsDomainWallValid m (domainWallEncodeMulti V m y) :=
  fun v ↦ isDomainWallCodeword_domainWallEncode m (y v)

/-- `domainWallEncodeMulti V m` is injective. -/
theorem domainWallEncodeMulti_injective (V : Type*) (m : ℕ) :
    Function.Injective (domainWallEncodeMulti V m) := by
  intro y₁ y₂ h
  ext v
  have hv : domainWallEncode m (y₁ v) = domainWallEncode m (y₂ v) :=
    funext fun i ↦ congrFun h (v, i)
  exact congrArg Fin.val (domainWallEncode_injective m hv)

/-- 1-local domain-wall value indicator for color `r : Fin (m + 1)` on vertex `v` (`m ≥ 1`,
Sec. 4.2.3, line 1099):
- `r = 0`: `(I + Z_{v, 0}) / 2`,
- `0 < r < m`: `(Z_{v, r} - Z_{v, r - 1}) / 2`,
- `r = m`: `(I - Z_{v, m - 1}) / 2`. -/
noncomputable def domainWallIndicator {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (hm : 1 ≤ m) (v : V) (r : Fin (m + 1)) :
    Matrix (V × Fin m → Bool) (V × Fin m → Bool) ℂ :=
  if h0 : r.val = 0 then
    (1 / 2 : ℂ) • ((1 : Matrix (V × Fin m → Bool) (V × Fin m → Bool) ℂ) +
      singleQubitZ (v, ⟨0, by omega⟩))
  else if hlt : r.val < m then
    (1 / 2 : ℂ) • (singleQubitZ (v, ⟨r.val, hlt⟩) - singleQubitZ (v, ⟨r.val - 1, by omega⟩))
  else
    (1 / 2 : ℂ) • ((1 : Matrix (V × Fin m → Bool) (V × Fin m → Bool) ℂ) -
      singleQubitZ (v, ⟨m - 1, by omega⟩))

/-- Every domain-wall value indicator is 1-local (Sec. 4.2.3, line 1099). -/
theorem isLocalQubitOp_domainWallIndicator {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (hm : 1 ≤ m) (v : V) (r : Fin (m + 1)) :
    IsLocalQubitOp 1 (domainWallIndicator hm v r) := by
  rw [domainWallIndicator]
  split_ifs
  · exact isLocalQubitOp_smul _ (isLocalQubitOp_add (isLocalQubitOp_one 1)
      (isLocalQubitOp_singleQubitZ _))
  · exact isLocalQubitOp_smul _ (isLocalQubitOp_sub (isLocalQubitOp_singleQubitZ _)
      (isLocalQubitOp_singleQubitZ _))
  · exact isLocalQubitOp_smul _ (isLocalQubitOp_sub (isLocalQubitOp_one 1)
      (isLocalQubitOp_singleQubitZ _))

private lemma domainWallIndicator_apply {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (hm : 1 ≤ m) (v : V) (r : Fin (m + 1)) (x y : V × Fin m → Bool) :
    domainWallIndicator hm v r x y =
      if x = y then
        if h0 : r.val = 0 then
          (1 / 2 : ℂ) * (1 + (signVal (x (v, ⟨0, by omega⟩)) : ℂ))
        else if hlt : r.val < m then
          (1 / 2 : ℂ) * ((signVal (x (v, ⟨r.val, hlt⟩)) : ℂ) -
            (signVal (x (v, ⟨r.val - 1, by omega⟩)) : ℂ))
        else
          (1 / 2 : ℂ) * (1 - (signVal (x (v, ⟨m - 1, by omega⟩)) : ℂ))
      else 0 := by
  by_cases h0 : r.val = 0
  · simp only [domainWallIndicator, h0, ↓reduceDIte, Matrix.smul_apply, Matrix.add_apply,
      Matrix.one_apply, singleQubitZ_apply, smul_eq_mul]
    by_cases hxy : x = y
    · subst hxy; simp
    · simp [hxy]
  · by_cases hlt : r.val < m
    · simp only [domainWallIndicator, h0, hlt, ↓reduceDIte, Matrix.smul_apply, Matrix.sub_apply,
        singleQubitZ_apply, smul_eq_mul]
      by_cases hxy : x = y
      · subst hxy; simp
      · simp [hxy]
    · simp only [domainWallIndicator, h0, hlt, ↓reduceDIte, Matrix.smul_apply, Matrix.sub_apply,
        Matrix.one_apply, singleQubitZ_apply, smul_eq_mul]
      by_cases hxy : x = y
      · subst hxy; simp
      · simp [hxy]

private lemma domainWallIndicator_apply_of_ne {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (hm : 1 ≤ m) (v : V) (r : Fin (m + 1)) {x y : V × Fin m → Bool} (hxy : x ≠ y) :
    domainWallIndicator hm v r x y = 0 := by
  rw [domainWallIndicator_apply]
  simp only [hxy, ↓reduceIte]

private lemma domainWallIndicator_comm {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (hm : 1 ≤ m) (u v : V) (r : Fin (m + 1)) :
    domainWallIndicator hm u r * domainWallIndicator hm v r =
      domainWallIndicator hm v r * domainWallIndicator hm u r := by
  ext x y
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have h1 : ∀ z : V × Fin m → Bool,
      domainWallIndicator hm u r x z * domainWallIndicator hm v r z y =
        if z = x ∧ x = y then
          domainWallIndicator hm u r x x * domainWallIndicator hm v r x x
        else 0 := by
    intro z
    by_cases hzx : z = x
    · subst hzx
      by_cases hxy : z = y
      · subst hxy; simp
      · simp [hxy, domainWallIndicator_apply_of_ne hm v r hxy]
    · have hxz : x ≠ z := fun h ↦ hzx h.symm
      simp [hzx, domainWallIndicator_apply_of_ne hm u r hxz]
  have h2 : ∀ z : V × Fin m → Bool,
      domainWallIndicator hm v r x z * domainWallIndicator hm u r z y =
        if z = x ∧ x = y then
          domainWallIndicator hm v r x x * domainWallIndicator hm u r x x
        else 0 := by
    intro z
    by_cases hzx : z = x
    · subst hzx
      by_cases hxy : z = y
      · subst hxy; simp
      · simp [hxy, domainWallIndicator_apply_of_ne hm u r hxy]
    · have hxz : x ≠ z := fun h ↦ hzx h.symm
      simp [hzx, domainWallIndicator_apply_of_ne hm v r hxz]
  rw [Finset.sum_congr rfl fun z _ ↦ h1 z, Finset.sum_congr rfl fun z _ ↦ h2 z]
  by_cases hxy : x = y
  · subst hxy; simp [mul_comm]
  · simp [hxy]

/-- On any valid domain-wall basis state `|domainWallEncodeMulti V m y⟩`, `domainWallIndicator`
acts as the exact Kronecker delta `δ_{y v, r}` (Sec. 4.2.3, line 1099). -/
theorem domainWallIndicator_apply_valid {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (hm : 1 ≤ m) (v : V) (r : Fin (m + 1)) (y : V → Fin (m + 1)) :
    domainWallIndicator hm v r (domainWallEncodeMulti V m y) (domainWallEncodeMulti V m y) =
      if y v = r then (1 : ℂ) else 0 := by
  rw [domainWallIndicator_apply]
  simp only [↓reduceIte, domainWallEncodeMulti, domainWallEncode]
  by_cases h0 : r.val = 0
  · simp only [h0, ↓reduceDIte]
    by_cases hy : y v = r
    · rw [hy]
      have hy0 : ¬ (0 < r.val) := by omega
      simp only [hy0, decide_false, ↓reduceIte, signVal_false, Complex.ofReal_one]
      norm_num
    · have hypos : 0 < (y v).val := by
        by_contra hc; apply hy; exact Fin.ext (by omega)
      simp only [hy, hypos, decide_true, ↓reduceIte, signVal_true, Complex.ofReal_neg,
        Complex.ofReal_one]
      norm_num
  · by_cases hlt : r.val < m
    · simp only [h0, hlt, ↓reduceDIte]
      by_cases hy : y v = r
      · rw [hy]
        have h1 : ¬ (r.val < r.val) := Nat.lt_irrefl r.val
        have h2 : r.val - 1 < r.val := by omega
        simp only [h1, h2, decide_false, decide_true, ↓reduceIte, signVal_false, signVal_true,
          Complex.ofReal_neg, Complex.ofReal_one]
        norm_num
      · have hne : (y v).val ≠ r.val := fun h ↦ hy (Fin.ext h)
        rcases lt_or_gt_of_ne hne with hlt' | hgt'
        · have h1 : ¬ (r.val < (y v).val) := by omega
          have h2 : ¬ (r.val - 1 < (y v).val) := by omega
          simp only [hy, h1, h2, decide_false, ↓reduceIte, signVal_false, Complex.ofReal_one]
          norm_num
        · have h1 : r.val < (y v).val := hgt'
          have h2 : r.val - 1 < (y v).val := by omega
          simp only [hy, h1, h2, decide_true, ↓reduceIte, signVal_true, Complex.ofReal_neg,
            Complex.ofReal_one]
          norm_num
    · simp only [h0, hlt, ↓reduceDIte]
      have hrm : r.val = m := by omega
      by_cases hy : y v = r
      · rw [hy]
        have h1 : m - 1 < r.val := by omega
        simp only [h1, decide_true, ↓reduceIte, signVal_true, Complex.ofReal_neg,
          Complex.ofReal_one]
        norm_num
      · have h1 : ¬ (m - 1 < (y v).val) := by
          have hne : (y v).val ≠ m := fun h ↦ hy (Fin.ext (by omega))
          omega
        simp only [hy, h1, decide_false, ↓reduceIte, signVal_false, Complex.ofReal_one]
        norm_num

/-- Domain-wall edge equality operator `∑_{r=0}^m Π_{u, r} Π_{v, r}` lifted to `Sym2 V`
(Sec. 4.2.3, lines 1099–1101). -/
noncomputable def domainWallEdgeEqOp {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (hm : 1 ≤ m) :
    Sym2 V → Matrix (V × Fin m → Bool) (V × Fin m → Bool) ℂ :=
  Sym2.lift
    ⟨fun u v ↦ ∑ r : Fin (m + 1), domainWallIndicator hm u r * domainWallIndicator hm v r,
     fun u v ↦ Finset.sum_congr rfl fun r _ ↦ domainWallIndicator_comm hm u v r⟩

/-- Domain-wall Max-$k$-colorable subgraph cost Hamiltonian for `k = m + 1` colors on `m` qubits
per vertex (Sec. 4.2.3, lines 1099–1101; Table 1). -/
noncomputable def domainWallMaxKColorHam {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (hm : 1 ≤ m) (G : SimpleGraph V) [DecidableRel G.Adj] :
    Matrix (V × Fin m → Bool) (V × Fin m → Bool) ℂ :=
  (G.edgeFinset.card : ℂ) • (1 : Matrix (V × Fin m → Bool) (V × Fin m → Bool) ℂ) -
    ∑ e ∈ G.edgeFinset, domainWallEdgeEqOp hm e

/-- `domainWallMaxKColorHam hm G` is Hermitian. -/
theorem domainWallMaxKColorHam_isHermitian {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (hm : 1 ≤ m) (G : SimpleGraph V) [DecidableRel G.Adj] :
    (domainWallMaxKColorHam hm G).IsHermitian := by
  have hindH : ∀ (v : V) (r : Fin (m + 1)), (domainWallIndicator hm v r).IsHermitian := by
    intro v r
    rw [domainWallIndicator]
    split_ifs <;>
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul]
      have hhalf : star ((1 / 2 : ℂ)) = (1 / 2 : ℂ) := by simp
      rw [hhalf]
      congr 1
      simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
        (singleQubitZ_isHermitian _).eq]
  rw [domainWallMaxKColorHam, Matrix.IsHermitian, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.conjTranspose_sum]
  have hcard : star (G.edgeFinset.card : ℂ) = (G.edgeFinset.card : ℂ) := by simp
  rw [hcard]
  congr 1
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ u v =>
    simp only [domainWallEdgeEqOp, Sym2.lift_mk, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Matrix.conjTranspose_mul, (hindH u r).eq, (hindH v r).eq, domainWallIndicator_comm hm v u r]

/-- Faithful expectation value of `domainWallMaxKColorHam hm G` on every valid domain-wall state
`|domainWallEncodeMulti V m y⟩` (Sec. 4.2.3, lines 1099–1101). -/
theorem ketExpectation_domainWallMaxKColorHam_valid {V : Type*} [Fintype V] [DecidableEq V]
    {m : ℕ} (hm : 1 ≤ m) (G : SimpleGraph V) [DecidableRel G.Adj] (y : V → Fin (m + 1)) :
    ketExpectation (domainWallMaxKColorHam hm G) (domainWallEncodeMulti V m y) =
      (maxKColorCost G y : ℂ) := by
  let x := domainWallEncodeMulti V m y
  have hprod : ∀ (u v : V) (r : Fin (m + 1)),
      (domainWallIndicator hm u r * domainWallIndicator hm v r) x x =
        if y u = r ∧ y v = r then (1 : ℂ) else 0 := by
    intro u v r
    rw [Matrix.mul_apply]
    have hpt : ∀ z : V × Fin m → Bool,
        domainWallIndicator hm u r x z * domainWallIndicator hm v r z x =
          if z = x then domainWallIndicator hm u r x x * domainWallIndicator hm v r x x else 0 := by
      intro z
      by_cases hzx : z = x
      · subst hzx; simp
      · have hxz : x ≠ z := fun h ↦ hzx h.symm
        simp [hzx, domainWallIndicator_apply_of_ne hm u r hxz]
    rw [Finset.sum_congr rfl fun z _ ↦ hpt z]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    change domainWallIndicator hm u r (domainWallEncodeMulti V m y) (domainWallEncodeMulti V m y) *
      domainWallIndicator hm v r (domainWallEncodeMulti V m y) (domainWallEncodeMulti V m y) = _
    rw [domainWallIndicator_apply_valid, domainWallIndicator_apply_valid]
    split_ifs <;> simp_all
  have hedge : ∀ e : Sym2 V,
      domainWallEdgeEqOp hm e x x = if edgeColorNe y e = false then (1 : ℂ) else 0 := by
    intro e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [domainWallEdgeEqOp, Sym2.lift_mk, Matrix.sum_apply, hprod u v,
        edgeColorNe_mk, decide_eq_false_iff_not, not_not]
      by_cases huv : y u = y v
      · simp only [huv, and_self, ↓reduceIte, Finset.sum_ite_eq, Finset.mem_univ]
      · simp only [huv, ↓reduceIte]
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        have hfalse : ¬ (y u = r ∧ y v = r) := fun h ↦ huv (h.1.trans h.2.symm)
        simp [hfalse]
  rw [ketExpectation_eq_diag, domainWallMaxKColorHam, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, Matrix.sum_apply, smul_eq_mul, Finset.sum_congr rfl fun e _ ↦ hedge e]
  simp only [↓reduceIte, mul_one, maxKColorCost_eq_card_sub_eq]
  push_cast
  simp only [apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero]

private lemma isLocalQubitOp_mul_Z_linear {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H₁ H₂ : Matrix (ι → Bool) (ι → Bool) ℂ)
    (h₁ : ∃ c d : ℂ, ∃ A B : Matrix (ι → Bool) (ι → Bool) ℂ,
      H₁ = c • A + d • B ∧
      (A = 1 ∨ ∃ i : ι, A = singleQubitZ i) ∧
      (B = 1 ∨ ∃ j : ι, B = singleQubitZ j))
    (h₂ : ∃ c d : ℂ, ∃ A B : Matrix (ι → Bool) (ι → Bool) ℂ,
      H₂ = c • A + d • B ∧
      (A = 1 ∨ ∃ i : ι, A = singleQubitZ i) ∧
      (B = 1 ∨ ∃ j : ι, B = singleQubitZ j)) :
    IsLocalQubitOp 2 (H₁ * H₂) := by
  have hbase : ∀ A B : Matrix (ι → Bool) (ι → Bool) ℂ,
      (A = 1 ∨ ∃ i : ι, A = singleQubitZ i) →
      (B = 1 ∨ ∃ j : ι, B = singleQubitZ j) →
      IsLocalQubitOp 2 (A * B) := by
    rintro A B (rfl | ⟨i, rfl⟩) (rfl | ⟨j, rfl⟩)
    · rw [Matrix.one_mul]; exact isLocalQubitOp_one 2
    · rw [Matrix.one_mul]; exact isLocalQubitOp_mono (by omega) (isLocalQubitOp_singleQubitZ j)
    · rw [Matrix.mul_one]; exact isLocalQubitOp_mono (by omega) (isLocalQubitOp_singleQubitZ i)
    · exact isLocalQubitOp_singleQubitZ_mul i j
  rcases h₁ with ⟨c₁, d₁, A₁, B₁, rfl, hA₁, hB₁⟩
  rcases h₂ with ⟨c₂, d₂, A₂, B₂, rfl, hA₂, hB₂⟩
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add]
  exact isLocalQubitOp_add
    (isLocalQubitOp_add
      (isLocalQubitOp_smul _ (isLocalQubitOp_smul _ (hbase A₁ A₂ hA₁ hA₂)))
      (isLocalQubitOp_smul _ (isLocalQubitOp_smul _ (hbase B₁ A₂ hB₁ hA₂))))
    (isLocalQubitOp_add
      (isLocalQubitOp_smul _ (isLocalQubitOp_smul _ (hbase A₁ B₂ hA₁ hB₂)))
      (isLocalQubitOp_smul _ (isLocalQubitOp_smul _ (hbase B₁ B₂ hB₁ hB₂))))

private lemma domainWallIndicator_linear_form {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (hm : 1 ≤ m) (v : V) (r : Fin (m + 1)) :
    ∃ c d : ℂ, ∃ A B : Matrix (V × Fin m → Bool) (V × Fin m → Bool) ℂ,
      domainWallIndicator hm v r = c • A + d • B ∧
      (A = 1 ∨ ∃ i : V × Fin m, A = singleQubitZ i) ∧
      (B = 1 ∨ ∃ j : V × Fin m, B = singleQubitZ j) := by
  rw [domainWallIndicator]
  split_ifs with h0 hlt
  · refine ⟨1 / 2, 1 / 2, 1, singleQubitZ (v, ⟨0, by omega⟩), ?_, Or.inl rfl,
      Or.inr ⟨_, rfl⟩⟩
    rw [smul_add]
  · refine ⟨1 / 2, -(1 / 2), singleQubitZ (v, ⟨r.val, hlt⟩),
      singleQubitZ (v, ⟨r.val - 1, by omega⟩), ?_, Or.inr ⟨_, rfl⟩, Or.inr ⟨_, rfl⟩⟩
    rw [smul_sub, neg_smul, sub_eq_add_neg]
  · refine ⟨1 / 2, -(1 / 2), 1, singleQubitZ (v, ⟨m - 1, by omega⟩), ?_, Or.inl rfl,
      Or.inr ⟨_, rfl⟩⟩
    rw [smul_sub, neg_smul, sub_eq_add_neg]

/-- Exact 2-locality of `domainWallMaxKColorHam hm G` whenever `1 ≤ m` and `G` has at least one
edge (Sec. 4.2.3, line 1100; Table 1, Domain-Wall column: Cost Hamiltonian 2-local). -/
theorem hasExactQubitLocality_domainWallMaxKColorHam {V : Type*} [Fintype V] [DecidableEq V]
    {m : ℕ} (hm : 1 ≤ m) (G : SimpleGraph V) [DecidableRel G.Adj] (hE : G.edgeFinset.Nonempty) :
    HasExactQubitLocality 2 (domainWallMaxKColorHam hm G) := by
  have hloc : IsLocalQubitOp 2 (domainWallMaxKColorHam hm G) := by
    rw [domainWallMaxKColorHam]
    refine isLocalQubitOp_sub (isLocalQubitOp_smul _ (isLocalQubitOp_one 2))
      (isLocalQubitOp_sum _ _ fun e _ ↦ ?_)
    induction e using Sym2.ind with
    | _ u v =>
      simp only [domainWallEdgeEqOp, Sym2.lift_mk]
      exact isLocalQubitOp_sum _ _ fun r _ ↦
        isLocalQubitOp_mul_Z_linear _ _
          (domainWallIndicator_linear_form hm u r)
          (domainWallIndicator_linear_form hm v r)
  rw [hasExactQubitLocality_iff]
  refine ⟨hloc, ?_⟩
  obtain ⟨e₀, he₀⟩ := hE
  induction e₀ using Sym2.ind with
  | _ u₀ v₀ =>
    have huv₀ : u₀ ≠ v₀ := G.ne_of_adj (G.mem_edgeFinset.mp he₀)
    let i₀ : Fin m := ⟨0, by omega⟩
    let b₀ : V × Fin m → Bool := fun p ↦ decide (p = (u₀, i₀) ∨ p = (v₀, i₀))
    have hb0_wt : pauliWeight 0 b₀ = 2 := by
      rw [pauliWeight_zero_left, Cslib.BitString.weight]
      have hf : (Finset.univ.filter fun p : V × Fin m ↦ b₀ p = true) = {(u₀, i₀), (v₀, i₀)} := by
        ext p; simp [b₀]
      rw [hf, Finset.card_pair]
      intro h; exact huv₀ (Prod.mk.inj h).1
    have hb0_ne : b₀ ≠ 0 := by
      intro h; have := congrFun h (u₀, i₀); simp [b₀] at this
    refine ⟨0, b₀, ?_, hb0_wt⟩
    have hcoeff_singleZ : ∀ p : V × Fin m, pauliCoeff (singleQubitZ p) 0 b₀ = 0 := by
      intro p
      rw [singleQubitZ_eq_pauliZPow, pauliCoeff_pauliZPow]
      have hne : b₀ ≠ fun q : V × Fin m ↦ decide (q = p) := by
        intro h
        have h1 := congrFun h (u₀, i₀)
        have h2 := congrFun h (v₀, i₀)
        simp only [b₀, true_or, or_true, decide_true, true_eq_decide_iff] at h1 h2
        exact huv₀ (Prod.mk.inj (h1.trans h2.symm)).1
      simp only [hne, and_false, ↓reduceIte]
    have hcoeff_Zpair : ∀ (u v : V) (j₁ j₂ : Fin m), u ≠ v →
        pauliCoeff (singleQubitZ (u, j₁) * singleQubitZ (v, j₂)) 0 b₀ =
          if s(u, v) = s(u₀, v₀) ∧ j₁ = i₀ ∧ j₂ = i₀ then (1 : ℂ) else 0 := by
      intro u v j₁ j₂ huv
      have hpair : singleQubitZ (u, j₁) * singleQubitZ (v, j₂) =
          pauliZPow (fun p : V × Fin m ↦ decide (p = (u, j₁) ∨ p = (v, j₂))) := by
        rw [singleQubitZ_eq_pauliZPow, singleQubitZ_eq_pauliZPow, pauliZPow_mul]
        congr 1
        ext ⟨w, j⟩
        change xor (decide ((w, j) = (u, j₁))) (decide ((w, j) = (v, j₂))) =
          decide ((w, j) = (u, j₁) ∨ (w, j) = (v, j₂))
        by_cases h1 : (w, j) = (u, j₁)
        · have h2 : (w, j) ≠ (v, j₂) := fun h ↦ huv (Prod.mk.inj (h1.symm.trans h)).1
          rw [decide_eq_true h1, decide_eq_false h2]; simp [h1]
        · by_cases h2 : (w, j) = (v, j₂)
          · rw [decide_eq_false h1, decide_eq_true h2]; simp [h2]
          · rw [decide_eq_false h1, decide_eq_false h2]; simp [h1, h2]
      rw [hpair, pauliCoeff_pauliZPow]
      simp only [true_and]
      have hiff :
          b₀ = (fun p : V × Fin m ↦ decide (p = (u, j₁) ∨ p = (v, j₂))) ↔
            s(u, v) = s(u₀, v₀) ∧ j₁ = i₀ ∧ j₂ = i₀ := by
        constructor
        · intro h
          have h1 : (u₀, i₀) = (u, j₁) ∨ (u₀, i₀) = (v, j₂) := by
            have := congrFun h (u₀, i₀); simpa [b₀] using this
          have h2 : (v₀, i₀) = (u, j₁) ∨ (v₀, i₀) = (v, j₂) := by
            have := congrFun h (v₀, i₀); simpa [b₀] using this
          rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
          · exact absurd ((Prod.mk.inj h1).1.trans (Prod.mk.inj h2).1.symm) huv₀
          · refine ⟨?_, (Prod.mk.inj h1).2.symm, (Prod.mk.inj h2).2.symm⟩
            rw [← (Prod.mk.inj h1).1, ← (Prod.mk.inj h2).1]
          · refine ⟨?_, (Prod.mk.inj h2).2.symm, (Prod.mk.inj h1).2.symm⟩
            rw [← (Prod.mk.inj h1).1, ← (Prod.mk.inj h2).1, Sym2.eq_swap]
          · exact absurd ((Prod.mk.inj h1).1.trans (Prod.mk.inj h2).1.symm) huv₀
        · rintro ⟨hse, rfl, rfl⟩
          ext ⟨w, j⟩
          rcases Sym2.eq_iff.mp hse with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · simp [b₀, or_comm]
      by_cases hc : s(u, v) = s(u₀, v₀) ∧ j₁ = i₀ ∧ j₂ = i₀
      · have h1 := hiff.mpr hc
        simp only [hc, h1, and_self, ↓reduceIte]
      · have h1 : b₀ ≠ fun p : V × Fin m ↦ decide (p = (u, j₁) ∨ p = (v, j₂)) :=
          fun h ↦ hc (hiff.mp h)
        simp only [hc, h1, ↓reduceIte]
    have hcoeff_term : ∀ (u v : V) (r : Fin (m + 1)), u ≠ v →
        pauliCoeff (domainWallIndicator hm u r * domainWallIndicator hm v r) 0 b₀ =
          if s(u, v) = s(u₀, v₀) ∧ (r.val = 0 ∨ r.val = 1) then (1 / 4 : ℂ) else 0 := by
      intro u v r huv
      by_cases h0 : r.val = 0
      · simp only [domainWallIndicator, h0, ↓reduceDIte]
        have hexp :
            ((1 / 2 : ℂ) • ((1 : Matrix (V × Fin m → Bool) (V × Fin m → Bool) ℂ) +
              singleQubitZ (u, i₀))) *
            ((1 / 2 : ℂ) • ((1 : Matrix (V × Fin m → Bool) (V × Fin m → Bool) ℂ) +
              singleQubitZ (v, i₀))) =
            (1 / 4 : ℂ) • (1 + singleQubitZ (u, i₀) + singleQubitZ (v, i₀) +
              singleQubitZ (u, i₀) * singleQubitZ (v, i₀)) := by
          simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
          have h14 : (1 / 2 : ℂ) * (1 / 2 : ℂ) = 1 / 4 := by norm_num
          rw [h14]
          congr 1
          simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one]
          abel
        change pauliCoeff (((1 / 2 : ℂ) • (1 + singleQubitZ (u, i₀))) *
          ((1 / 2 : ℂ) • (1 + singleQubitZ (v, i₀)))) 0 b₀ = _
        rw [hexp, pauliCoeff_smul, pauliCoeff_add, pauliCoeff_add, pauliCoeff_add,
          pauliCoeff_one, hcoeff_singleZ, hcoeff_singleZ, hcoeff_Zpair u v i₀ i₀ huv]
        simp only [hb0_ne, and_false, ↓reduceIte, add_zero, zero_add, and_self, true_or,
          and_true, mul_ite, mul_one, mul_zero]
      · by_cases hlt : r.val < m
        · simp only [domainWallIndicator, h0, hlt, ↓reduceDIte]
          let jr : Fin m := ⟨r.val, hlt⟩
          let jrm1 : Fin m := ⟨r.val - 1, by omega⟩
          have hexp :
              ((1 / 2 : ℂ) • (singleQubitZ (u, jr) - singleQubitZ (u, jrm1))) *
              ((1 / 2 : ℂ) • (singleQubitZ (v, jr) - singleQubitZ (v, jrm1))) =
              (1 / 4 : ℂ) • (singleQubitZ (u, jr) * singleQubitZ (v, jr) -
                singleQubitZ (u, jr) * singleQubitZ (v, jrm1) -
                singleQubitZ (u, jrm1) * singleQubitZ (v, jr) +
                singleQubitZ (u, jrm1) * singleQubitZ (v, jrm1)) := by
            simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
            have h14 : (1 / 2 : ℂ) * (1 / 2 : ℂ) = 1 / 4 := by norm_num
            rw [h14]
            congr 1
            simp only [Matrix.sub_mul, Matrix.mul_sub]
            abel
          change pauliCoeff (((1 / 2 : ℂ) • (singleQubitZ (u, jr) - singleQubitZ (u, jrm1))) *
            ((1 / 2 : ℂ) • (singleQubitZ (v, jr) - singleQubitZ (v, jrm1)))) 0 b₀ = _
          rw [hexp, pauliCoeff_smul, pauliCoeff_add, pauliCoeff_sub, pauliCoeff_sub,
            hcoeff_Zpair u v jr jr huv, hcoeff_Zpair u v jr jrm1 huv,
            hcoeff_Zpair u v jrm1 jr huv, hcoeff_Zpair u v jrm1 jrm1 huv]
          have hr_ne0 : jr ≠ i₀ := fun h ↦ h0 (congrArg Fin.val h)
          have hrm1_iff : jrm1 = i₀ ↔ r.val = 1 := by
            simp only [Fin.ext_iff, i₀, jrm1]; omega
          simp only [hr_ne0, false_and, and_false, ↓reduceIte, sub_zero,
            zero_add, hrm1_iff, false_or, and_self, mul_ite, mul_one, mul_zero]
        · simp only [domainWallIndicator, h0, hlt, ↓reduceDIte]
          have hrm : r.val = m := by omega
          let jm1 : Fin m := ⟨m - 1, by omega⟩
          have hexp :
              ((1 / 2 : ℂ) • ((1 : Matrix (V × Fin m → Bool) (V × Fin m → Bool) ℂ) -
                singleQubitZ (u, jm1))) *
              ((1 / 2 : ℂ) • ((1 : Matrix (V × Fin m → Bool) (V × Fin m → Bool) ℂ) -
                singleQubitZ (v, jm1))) =
              (1 / 4 : ℂ) • (1 - singleQubitZ (u, jm1) - singleQubitZ (v, jm1) +
                singleQubitZ (u, jm1) * singleQubitZ (v, jm1)) := by
            simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
            have h14 : (1 / 2 : ℂ) * (1 / 2 : ℂ) = 1 / 4 := by norm_num
            rw [h14]
            congr 1
            simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
            abel
          change pauliCoeff (((1 / 2 : ℂ) • (1 - singleQubitZ (u, jm1))) *
            ((1 / 2 : ℂ) • (1 - singleQubitZ (v, jm1)))) 0 b₀ = _
          rw [hexp, pauliCoeff_smul, pauliCoeff_add, pauliCoeff_sub, pauliCoeff_sub,
            pauliCoeff_one, hcoeff_singleZ, hcoeff_singleZ, hcoeff_Zpair u v jm1 jm1 huv]
          have hm1_iff : jm1 = i₀ ↔ r.val = 1 := by
            simp only [Fin.ext_iff, i₀, jm1]; omega
          simp only [hb0_ne, and_false, ↓reduceIte, sub_zero, zero_add, hm1_iff, false_or,
            and_self, mul_ite, mul_one, mul_zero]
    have heval : ∀ e ∈ G.edgeFinset,
        pauliCoeff (domainWallEdgeEqOp hm e) 0 b₀ =
          if e = s(u₀, v₀) then (1 / 2 : ℂ) else 0 := by
      intro e he
      induction e using Sym2.ind with
      | _ u v =>
        have huv : u ≠ v := G.ne_of_adj (G.mem_edgeFinset.mp he)
        simp only [domainWallEdgeEqOp, Sym2.lift_mk, pauliCoeff_sum, hcoeff_term u v _ huv]
        by_cases hse : s(u, v) = s(u₀, v₀)
        · simp only [hse, true_and, ↓reduceIte]
          let r₀ : Fin (m + 1) := ⟨0, by omega⟩
          let r₁ : Fin (m + 1) := ⟨1, by omega⟩
          have hr01 : r₀ ≠ r₁ := fun h ↦ by
            have := congrArg Fin.val h; simp [r₀, r₁] at this
          have hpt : ∀ r : Fin (m + 1),
              (if r.val = 0 ∨ r.val = 1 then (1 / 4 : ℂ) else 0) =
                (if r = r₀ then (1 / 4 : ℂ) else 0) + (if r = r₁ then (1 / 4 : ℂ) else 0) := by
            intro r
            by_cases h0 : r = r₀
            · subst h0
              have hv0 : r₀.val = 0 := rfl
              simp only [hv0, true_or, hr01, ↓reduceIte, add_zero]
            · by_cases h1 : r = r₁
              · subst h1
                have hv1 : r₁.val = 1 := rfl
                simp only [hv1, or_true, hr01.symm, ↓reduceIte, zero_add]
              · have hne : ¬ (r.val = 0 ∨ r.val = 1) := by
                  rintro (hv | hv)
                  · exact h0 (Fin.ext hv)
                  · exact h1 (Fin.ext hv)
                simp only [h0, h1, hne, ↓reduceIte, add_zero]
          rw [Finset.sum_congr rfl fun r _ ↦ hpt r, Finset.sum_add_distrib]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          norm_num
        · simp [hse]
    rw [domainWallMaxKColorHam, pauliCoeff_sub, pauliCoeff_smul, pauliCoeff_one, pauliCoeff_sum,
      Finset.sum_congr rfl heval, Finset.sum_ite_eq']
    simp only [hb0_ne, he₀, and_false, ↓reduceIte, mul_zero, zero_sub, neg_ne_zero]
    norm_num

end DomainWallEncoding

/-! ### Section 4.2.3: Domain-Wall Mixer and Prefix-Flip Gauge -/

section DomainWallMixerAndGauge

/-- Local domain-wall bit-flip term on vertex `v`, site `j : Fin m` (Sec. 4.2.3, line 1103):
built strictly from 1-local `X_j` and 2-local `X_j Z_{j+1} - Z_{j-1} X_j` operators so that it
flips bit `j` iff the neighboring bits satisfy the domain-wall boundary condition. -/
noncomputable def domainWallFlipOp {V : Type*} [Fintype V] [DecidableEq V] (m : ℕ)
    (v : V) (j : Fin m) : Matrix (V × Fin m → Bool) (V × Fin m → Bool) ℂ :=
  if h0 : j.val = 0 then
    if h1 : 1 < m then
      (1 / 2 : ℂ) • (singleQubitX (v, j) +
        singleQubitX (v, j) * singleQubitZ (v, ⟨1, h1⟩))
    else
      singleQubitX (v, j)
  else if hlt : j.val + 1 < m then
    (1 / 2 : ℂ) • (singleQubitX (v, j) * singleQubitZ (v, ⟨j.val + 1, hlt⟩) -
      singleQubitZ (v, ⟨j.val - 1, by omega⟩) * singleQubitX (v, j))
  else
    (1 / 2 : ℂ) • (singleQubitX (v, j) -
      singleQubitZ (v, ⟨j.val - 1, by omega⟩) * singleQubitX (v, j))

/-- Multi-vertex feasibility-preserving 2-local domain-wall mixing Hamiltonian
(Sec. 4.2.3, line 1103; Table 1, Domain-Wall column: Mixing Operator 2-local). -/
noncomputable def domainWallMixer (V : Type*) [Fintype V] [DecidableEq V] (m : ℕ) :
    Matrix (V × Fin m → Bool) (V × Fin m → Bool) ℂ :=
  ∑ v : V, ∑ j : Fin m, domainWallFlipOp m v j

/-- `domainWallMixer V m` is Hermitian. -/
theorem domainWallMixer_isHermitian (V : Type*) [Fintype V] [DecidableEq V] (m : ℕ) :
    (domainWallMixer V m).IsHermitian := by
  have hflipH : ∀ (v : V) (j : Fin m), (domainWallFlipOp m v j).IsHermitian := by
    intro v j
    rw [domainWallFlipOp]
    split_ifs with h0 h1 hlt
    · have hne : (v, j) ≠ (v, (⟨1, h1⟩ : Fin m)) := fun h ↦ by
        have := congrArg Fin.val (Prod.mk.inj h).2; dsimp only at this; omega
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
        Matrix.conjTranspose_mul, (singleQubitX_isHermitian _).eq,
        (singleQubitZ_isHermitian _).eq, singleQubitX_singleQubitZ_comm_of_ne hne.symm]
      simp
    · exact singleQubitX_isHermitian _
    · have hne1 : (v, j) ≠ (v, (⟨j.val + 1, hlt⟩ : Fin m)) := fun h ↦ by
        have := congrArg Fin.val (Prod.mk.inj h).2; dsimp only at this; omega
      have hne2 : (v, (⟨j.val - 1, by omega⟩ : Fin m)) ≠ (v, j) := fun h ↦ by
        have := congrArg Fin.val (Prod.mk.inj h).2; dsimp only at this; omega
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, (singleQubitX_isHermitian _).eq,
        (singleQubitZ_isHermitian _).eq, (singleQubitZ_isHermitian _).eq,
        singleQubitX_singleQubitZ_comm_of_ne hne1.symm,
        ← singleQubitX_singleQubitZ_comm_of_ne hne2]
      simp
    · have hne2 : (v, (⟨j.val - 1, by omega⟩ : Fin m)) ≠ (v, j) := fun h ↦ by
        have := congrArg Fin.val (Prod.mk.inj h).2; dsimp only at this; omega
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
        Matrix.conjTranspose_mul, (singleQubitX_isHermitian _).eq,
        (singleQubitZ_isHermitian _).eq, ← singleQubitX_singleQubitZ_comm_of_ne hne2]
      simp
  rw [domainWallMixer, Matrix.IsHermitian, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun j _ ↦ (hflipH v j).eq

private lemma domainWallFlipOp_preserves_valid {V : Type*} [Fintype V] [DecidableEq V] (m : ℕ)
    (v : V) (j : Fin m) {x y : V × Fin m → Bool}
    (hne : domainWallFlipOp m v j x y ≠ 0) :
    IsDomainWallValid m x ↔ IsDomainWallValid m y := by
  let evj : V × Fin m → Bool := fun q ↦ decide (q = (v, j))
  have hother : ∀ w : V, w ≠ v →
      (fun i : Fin m ↦ (x + evj) (w, i)) = fun i : Fin m ↦ x (w, i) := by
    intro w hw
    ext i
    change xor (x (w, i)) (decide ((w, i) = (v, j))) = x (w, i)
    simp [hw]
  have hcoord : ∀ i : Fin m, i ≠ j → (x + evj) (v, i) = x (v, i) := by
    intro i hi
    change xor (x (v, i)) (decide ((v, i) = (v, j))) = x (v, i)
    simp [hi]
  have hflip_step : ∀ (x₀ y₀ : V × Fin m → Bool),
      y₀ = x₀ + evj →
      (∀ (h1 : j.val + 1 < m), x₀ (v, ⟨j.val + 1, h1⟩) = false) →
      (∀ (h0 : 0 < j.val), x₀ (v, ⟨j.val - 1, by omega⟩) = true) →
      IsDomainWallCodeword (fun i ↦ x₀ (v, i)) →
      IsDomainWallCodeword (fun i ↦ y₀ (v, i)) := by
    intro x₀ y₀ hy₀ hright hleft hx₀ a b hab hyb
    subst hy₀
    have hcoord₀ : ∀ i : Fin m, i ≠ j → (x₀ + evj) (v, i) = x₀ (v, i) := by
      intro i hi
      change xor (x₀ (v, i)) (decide ((v, i) = (v, j))) = x₀ (v, i)
      simp [hi]
    by_cases hbj : b = j
    · subst hbj
      by_cases haj : a = b
      · subst haj; exact hyb
      · have halt : a.val < b.val := lt_of_le_of_ne (Fin.le_def.mp hab) (fun h ↦ haj (Fin.ext h))
        have hpos : 0 < b.val := by omega
        have hle_prev : a ≤ ⟨b.val - 1, by omega⟩ := Fin.le_def.mpr (by dsimp only; omega)
        dsimp only
        rw [hcoord₀ a haj]
        exact hx₀ a ⟨b.val - 1, by omega⟩ hle_prev (hleft hpos)
    · dsimp only at hyb ⊢
      have hxb : x₀ (v, b) = true := by rwa [hcoord₀ b hbj] at hyb
      by_cases hlt : b.val < j.val
      · have haj : a ≠ j := fun h ↦ by have := Fin.le_def.mp hab; subst h; omega
        rw [hcoord₀ a haj]
        exact hx₀ a b hab hxb
      · have hgt : j.val + 1 < m := by
          have : b.val ≠ j.val := fun h ↦ hbj (Fin.ext h)
          omega
        have hle_next : (⟨j.val + 1, hgt⟩ : Fin m) ≤ b := Fin.le_def.mpr (by
          dsimp only; have : b.val ≠ j.val := fun h ↦ hbj (Fin.ext h); omega)
        have hnext_true : x₀ (v, ⟨j.val + 1, hgt⟩) = true := hx₀ _ b hle_next hxb
        rw [hright hgt] at hnext_true
        exact absurd hnext_true Bool.false_ne_true
  rw [domainWallFlipOp] at hne
  split_ifs at hne with h0 h1 hlt
  · simp only [Matrix.smul_apply, Matrix.add_apply, singleQubitX_apply,
      singleQubitX_mul_singleQubitZ_apply, smul_eq_mul] at hne
    have hy : y = x + evj := by
      by_contra h; exact hne (by simp [evj, h])
    subst hy
    have hne1 : (⟨1, h1⟩ : Fin m) ≠ j := fun h ↦ by
      have := congrArg Fin.val h; dsimp only at this; omega
    have hx1 : x (v, ⟨1, h1⟩) = false := by
      have hval : (x + evj) (v, ⟨1, h1⟩) = x (v, ⟨1, h1⟩) := hcoord ⟨1, h1⟩ hne1
      cases hx : x (v, ⟨1, h1⟩)
      · rfl
      · exfalso; apply hne
        simp only [evj, ↓reduceIte]
        rw [hval, hx]
        simp [Cslib.BitString.signVal]
    have hxy_sym : x = (x + evj) + evj := by rw [add_assoc, boolVec_add_self_dw, add_zero]
    have hy1 : (x + evj) (v, ⟨1, h1⟩) = false := by rw [hcoord ⟨1, h1⟩ hne1, hx1]
    constructor <;> intro hv w
    · by_cases hw : w = v
      · subst hw
        exact hflip_step x (x + evj) rfl
          (fun _ ↦ by
            convert hx1 using 1
            exact congrArg x (Prod.ext rfl (Fin.ext (by dsimp only; omega))))
          (fun h ↦ by omega) (hv w)
      · rw [hother w hw]; exact hv w
    · by_cases hw : w = v
      · subst hw
        exact hflip_step (x + evj) x hxy_sym
          (fun _ ↦ by
            convert hy1 using 1
            exact congrArg (x + evj) (Prod.ext rfl (Fin.ext (by dsimp only; omega))))
          (fun h ↦ by omega) (hv w)
      · rw [← hother w hw]; exact hv w
  · rw [singleQubitX_apply] at hne
    have hy : y = x + evj := by
      by_contra h; exact hne (by simp [evj, h])
    subst hy
    have hxy_sym : x = (x + evj) + evj := by rw [add_assoc, boolVec_add_self_dw, add_zero]
    constructor <;> intro hv w
    · by_cases hw : w = v
      · subst hw
        exact hflip_step x (x + evj) rfl (fun h ↦ by omega) (fun h ↦ by omega) (hv w)
      · rw [hother w hw]; exact hv w
    · by_cases hw : w = v
      · subst hw
        exact hflip_step (x + evj) x hxy_sym (fun h ↦ by omega) (fun h ↦ by omega) (hv w)
      · rw [← hother w hw]; exact hv w
  · simp only [Matrix.smul_apply, Matrix.sub_apply, singleQubitX_mul_singleQubitZ_apply,
      singleQubitZ_mul_singleQubitX_apply, smul_eq_mul] at hne
    have hy : y = x + evj := by
      by_contra h; exact hne (by simp [evj, h])
    subst hy
    have hne_r : (⟨j.val + 1, hlt⟩ : Fin m) ≠ j := fun h ↦ by
      have := congrArg Fin.val h; dsimp only at this; omega
    have hne_l : (⟨j.val - 1, by omega⟩ : Fin m) ≠ j := fun h ↦ by
      have := congrArg Fin.val h; dsimp only at this; omega
    have hdiff : x (v, ⟨j.val + 1, hlt⟩) ≠ x (v, ⟨j.val - 1, by omega⟩) := by
      intro heq
      apply hne
      simp only [evj, ↓reduceIte]
      rw [hcoord _ hne_r, heq]
      ring
    cases hxl : x (v, ⟨j.val - 1, by omega⟩)
    · have hxr : x (v, ⟨j.val + 1, hlt⟩) = true := by
        cases hx : x (v, ⟨j.val + 1, hlt⟩)
        · exact absurd (hx.trans hxl.symm) hdiff
        · rfl
      have hbad_x : ¬ IsDomainWallValid m x := by
        intro hv
        have hle : (⟨j.val - 1, by omega⟩ : Fin m) ≤ ⟨j.val + 1, hlt⟩ :=
          Fin.le_def.mpr (by dsimp only; omega)
        have ht : x (v, ⟨j.val - 1, by omega⟩) = true := hv v _ _ hle hxr
        rw [hxl] at ht
        exact Bool.false_ne_true ht
      have hbad_y : ¬ IsDomainWallValid m (x + evj) := by
        intro hv
        have hle : (⟨j.val - 1, by omega⟩ : Fin m) ≤ ⟨j.val + 1, hlt⟩ :=
          Fin.le_def.mpr (by dsimp only; omega)
        have hyr : (x + evj) (v, ⟨j.val + 1, hlt⟩) = true := by rw [hcoord _ hne_r, hxr]
        have ht : (x + evj) (v, ⟨j.val - 1, by omega⟩) = true := hv v _ _ hle hyr
        rw [hcoord _ hne_l, hxl] at ht
        exact Bool.false_ne_true ht
      exact ⟨fun h ↦ absurd h hbad_x, fun h ↦ absurd h hbad_y⟩
    · have hxr : x (v, ⟨j.val + 1, hlt⟩) = false := by
        cases hx : x (v, ⟨j.val + 1, hlt⟩)
        · rfl
        · exact absurd (hx.trans hxl.symm) hdiff
      have hxy_sym : x = (x + evj) + evj := by rw [add_assoc, boolVec_add_self_dw, add_zero]
      have hyr : (x + evj) (v, ⟨j.val + 1, hlt⟩) = false := by rw [hcoord _ hne_r, hxr]
      have hyl : (x + evj) (v, ⟨j.val - 1, by omega⟩) = true := by rw [hcoord _ hne_l, hxl]
      constructor <;> intro hv w
      · by_cases hw : w = v
        · subst hw
          exact hflip_step x (x + evj) rfl (fun _ ↦ hxr) (fun _ ↦ hxl) (hv w)
        · rw [hother w hw]; exact hv w
      · by_cases hw : w = v
        · subst hw
          exact hflip_step (x + evj) x hxy_sym (fun _ ↦ hyr) (fun _ ↦ hyl) (hv w)
        · rw [← hother w hw]; exact hv w
  · simp only [Matrix.smul_apply, Matrix.sub_apply, singleQubitX_apply,
      singleQubitZ_mul_singleQubitX_apply, smul_eq_mul] at hne
    have hy : y = x + evj := by
      by_contra h; exact hne (by simp [evj, h])
    subst hy
    have hne_l : (⟨j.val - 1, by omega⟩ : Fin m) ≠ j := fun h ↦ by
      have := congrArg Fin.val h; dsimp only at this; omega
    have hxl : x (v, ⟨j.val - 1, by omega⟩) = true := by
      cases hx : x (v, ⟨j.val - 1, by omega⟩)
      · exfalso; apply hne
        simp only [evj, ↓reduceIte]
        rw [hx]
        simp [Cslib.BitString.signVal]
      · rfl
    have hxy_sym : x = (x + evj) + evj := by rw [add_assoc, boolVec_add_self_dw, add_zero]
    have hyl : (x + evj) (v, ⟨j.val - 1, by omega⟩) = true := by rw [hcoord _ hne_l, hxl]
    constructor <;> intro hv w
    · by_cases hw : w = v
      · subst hw
        exact hflip_step x (x + evj) rfl (fun h ↦ by omega) (fun _ ↦ hxl) (hv w)
      · rw [hother w hw]; exact hv w
    · by_cases hw : w = v
      · subst hw
        exact hflip_step (x + evj) x hxy_sym (fun h ↦ by omega) (fun _ ↦ hyl) (hv w)
      · rw [← hother w hw]; exact hv w

/-- `domainWallMixer V m` strictly preserves the valid domain-wall subspace (Sec. 4.2.3,
line 1103). -/
theorem domainWallMixer_preserves_valid {V : Type*} [Fintype V] [DecidableEq V] (m : ℕ)
    {x y : V × Fin m → Bool} (hne : domainWallMixer V m x y ≠ 0) :
    IsDomainWallValid m x ↔ IsDomainWallValid m y := by
  rw [domainWallMixer, Matrix.sum_apply] at hne
  obtain ⟨v₀, _, hv₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  rw [Matrix.sum_apply] at hv₀
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv₀
  exact domainWallFlipOp_preserves_valid m v₀ j₀ hj₀

/-- The unitary exponential `exp(-i β B_DW)` of `domainWallMixer V m` strictly preserves the valid
domain-wall subspace (Sec. 4.2.3, line 1103; Sec. 4.3, line 1137). -/
theorem exp_domainWallMixer_preserves_valid {V : Type*} [Fintype V] [DecidableEq V] (m : ℕ)
    (β : ℂ) {x y : V × Fin m → Bool}
    (hxy : ¬ (IsDomainWallValid m x ↔ IsDomainWallValid m y)) :
    NormedSpace.exp ((-Complex.I * β) • domainWallMixer V m) x y = 0 :=
  exp_preserves_pred (IsDomainWallValid m) (domainWallMixer V m)
    (fun _ _ h ↦ domainWallMixer_preserves_valid m h) (-Complex.I * β) x y hxy

private lemma singleQubitX_mul_singleQubitZ_eq_pauliString {ι : Type*} [Fintype ι]
    [DecidableEq ι] (i j : ι) :
    singleQubitX i * singleQubitZ j =
      pauliString (fun k ↦ decide (k = i)) (fun k ↦ decide (k = j)) := by
  rw [singleQubitX_eq_pauliXPow, singleQubitZ_eq_pauliZPow, pauliString]

/-- Exact 2-locality of `domainWallMixer V m` for `2 ≤ m` (`d = m + 1 ≥ 3`) and nonempty `V`
(Sec. 4.2.3, line 1103; Table 1, Domain-Wall column: Mixing Operator 2-local). -/
theorem hasExactQubitLocality_domainWallMixer (V : Type*) [Fintype V] [DecidableEq V]
    [Nonempty V] {m : ℕ} (hm : 2 ≤ m) :
    HasExactQubitLocality 2 (domainWallMixer V m) := by
  have hXZ_loc : ∀ p q : V × Fin m, IsLocalQubitOp 2 (singleQubitX p * singleQubitZ q) := by
    intro p q
    rw [singleQubitX_mul_singleQubitZ_eq_pauliString]
    refine isLocalQubitOp_pauliString _ _ ?_
    rw [pauliWeight_eq_card_filter]
    have hsub : (Finset.univ.filter fun r : V × Fin m ↦
        (decide (r = p) || decide (r = q)) = true) ⊆ {p, q} := by
      intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.or_eq_true,
        decide_eq_true_eq, Finset.mem_insert, Finset.mem_singleton] at hr ⊢
      exact hr
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  have hZX_loc : ∀ p q : V × Fin m, p ≠ q →
      IsLocalQubitOp 2 (singleQubitZ p * singleQubitX q) := by
    intro p q hpq
    rw [singleQubitX_singleQubitZ_comm_of_ne hpq]
    exact hXZ_loc q p
  have hloc : IsLocalQubitOp 2 (domainWallMixer V m) := by
    rw [domainWallMixer]
    refine isLocalQubitOp_sum _ _ fun v _ ↦ isLocalQubitOp_sum _ _ fun j _ ↦ ?_
    rw [domainWallFlipOp]
    split_ifs with h0 h1 hlt
    · exact isLocalQubitOp_smul _ (isLocalQubitOp_add
        (isLocalQubitOp_mono (by omega) (isLocalQubitOp_singleQubitX _)) (hXZ_loc _ _))
    · exact isLocalQubitOp_mono (by omega) (isLocalQubitOp_singleQubitX _)
    · have hne : (v, (⟨j.val - 1, by omega⟩ : Fin m)) ≠ (v, j) := fun h ↦ by
        have := congrArg Fin.val (Prod.mk.inj h).2; dsimp only at this; omega
      exact isLocalQubitOp_smul _ (isLocalQubitOp_sub (hXZ_loc _ _) (hZX_loc _ _ hne))
    · have hne : (v, (⟨j.val - 1, by omega⟩ : Fin m)) ≠ (v, j) := fun h ↦ by
        have := congrArg Fin.val (Prod.mk.inj h).2; dsimp only at this; omega
      exact isLocalQubitOp_smul _ (isLocalQubitOp_sub
        (isLocalQubitOp_mono (by omega) (isLocalQubitOp_singleQubitX _))
        (hZX_loc _ _ hne))
  rw [hasExactQubitLocality_iff]
  refine ⟨hloc, ?_⟩
  let v₀ : V := Classical.arbitrary V
  let i₀ : Fin m := ⟨0, by omega⟩
  let i₁ : Fin m := ⟨1, by omega⟩
  have hi01 : i₀ ≠ i₁ := fun h ↦ by have := congrArg Fin.val h; simp [i₀, i₁] at this
  let a₀ : V × Fin m → Bool := fun q ↦ decide (q = (v₀, i₀))
  let b₀ : V × Fin m → Bool := fun q ↦ decide (q = (v₀, i₁))
  refine ⟨a₀, b₀, ?_, ?_⟩
  · have hcoeff_X : ∀ p : V × Fin m, pauliCoeff (singleQubitX p) a₀ b₀ = 0 := by
      intro p
      rw [singleQubitX_eq_pauliXPow, pauliCoeff_pauliXPow]
      have hne : b₀ ≠ 0 := by
        intro h; have := congrFun h (v₀, i₁); simp [b₀, Bool.zero_eq_false] at this
      simp [hne]
    have hcoeff_XZ : ∀ p q : V × Fin m,
        pauliCoeff (singleQubitX p * singleQubitZ q) a₀ b₀ =
          if p = (v₀, i₀) ∧ q = (v₀, i₁) then (1 : ℂ) else 0 := by
      intro p q
      rw [singleQubitX_mul_singleQubitZ_eq_pauliString, pauliCoeff_pauliString]
      have hiff : (a₀ = (fun r ↦ decide (r = p)) ∧ b₀ = (fun r ↦ decide (r = q))) ↔
          p = (v₀, i₀) ∧ q = (v₀, i₁) := by
        constructor
        · rintro ⟨ha, hb⟩
          have h1 : (v₀, i₀) = p := by have := congrFun ha (v₀, i₀); simpa [a₀] using this
          have h2 : (v₀, i₁) = q := by have := congrFun hb (v₀, i₁); simpa [b₀] using this
          exact ⟨h1.symm, h2.symm⟩
        · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
      by_cases hc : p = (v₀, i₀) ∧ q = (v₀, i₁)
      · have h1 := hiff.mpr hc
        simp only [hc, h1, and_self, ↓reduceIte]
      · have h1 : ¬ (a₀ = (fun r ↦ decide (r = p)) ∧ b₀ = (fun r ↦ decide (r = q))) :=
          fun h ↦ hc (hiff.mp h)
        simp only [hc, h1, ↓reduceIte]
    have hterm : ∀ (v : V) (j : Fin m),
        pauliCoeff (domainWallFlipOp m v j) a₀ b₀ =
          if v = v₀ ∧ j = i₀ then (1 / 2 : ℂ) else 0 := by
      intro v j
      by_cases h0 : j.val = 0
      · have h1 : 1 < m := by omega
        simp only [domainWallFlipOp, h0, h1, ↓reduceDIte]
        have hj0 : j = i₀ := Fin.ext h0
        rw [pauliCoeff_smul, pauliCoeff_add, hcoeff_X, hcoeff_XZ]
        simp only [hj0, zero_add, Prod.mk.injEq, and_true, i₁]
        by_cases hv : v = v₀ <;> simp [hv]
      · have hjne : j ≠ i₀ := fun h ↦ h0 (congrArg Fin.val h)
        have hne : (v, (⟨j.val - 1, by omega⟩ : Fin m)) ≠ (v, j) := fun h ↦ by
          have := congrArg Fin.val (Prod.mk.inj h).2; dsimp only at this; omega
        by_cases hlt : j.val + 1 < m
        · simp only [domainWallFlipOp, h0, hlt, ↓reduceDIte]
          rw [singleQubitX_singleQubitZ_comm_of_ne hne, pauliCoeff_smul, pauliCoeff_sub,
            hcoeff_XZ, hcoeff_XZ]
          simp [hjne]
        · simp only [domainWallFlipOp, h0, hlt, ↓reduceDIte]
          rw [singleQubitX_singleQubitZ_comm_of_ne hne, pauliCoeff_smul, pauliCoeff_sub,
            hcoeff_X, hcoeff_XZ]
          simp [hjne]
    rw [domainWallMixer, pauliCoeff_sum]
    have hinner : ∀ v : V,
        pauliCoeff (∑ j : Fin m, domainWallFlipOp m v j) a₀ b₀ =
          if v = v₀ then (1 / 2 : ℂ) else 0 := by
      intro v
      rw [pauliCoeff_sum, Finset.sum_congr rfl fun j _ ↦ hterm v j]
      by_cases hv : v = v₀ <;> simp [hv]
    rw [Finset.sum_congr rfl fun v _ ↦ hinner v]
    simp
  · rw [pauliWeight_eq_card_filter]
    have hf : (Finset.univ.filter fun q : V × Fin m ↦ (a₀ q || b₀ q) = true) =
        {(v₀, i₀), (v₀, i₁)} := by
      ext q; simp [a₀, b₀]
    rw [hf, Finset.card_pair]
    intro h
    exact hi01 (Prod.mk.inj h).2

/-- Prefix-flip gauge operator `P_y = ⊗_{v ∈ V} ⊗_{j < y_v} X_{v, j}` for domain-wall encoding
(Sec. 4.2.3, line 1108). -/
noncomputable def domainWallPrefixGauge {V : Type*} [Fintype V] (m : ℕ)
    (y : V → Fin (m + 1)) : Matrix (V × Fin m → Bool) (V × Fin m → Bool) ℂ :=
  pauliXPow (domainWallEncodeMulti V m y)

/-- `domainWallPrefixGauge m y` aligns the all-zeros attractor `|0…0⟩` to `|ℰ_DW(y)⟩`
(Sec. 4.2.3, line 1110): `P_y |0…0⟩ = |ℰ_DW(y)⟩`. -/
theorem domainWallPrefixGauge_mulVec_zero {V : Type*} [Fintype V] [DecidableEq V] (m : ℕ)
    (y : V → Fin (m + 1)) :
    domainWallPrefixGauge m y *ᵥ (ket (0 : V × Fin m → Bool)).ofLp =
      (ket (domainWallEncodeMulti V m y)).ofLp := by
  ext x
  simp only [domainWallPrefixGauge, Matrix.mulVec, dotProduct, pauliXPow_apply, ket_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hiff : (0 : V × Fin m → Bool) = x + domainWallEncodeMulti V m y ↔
      x = domainWallEncodeMulti V m y := by
    constructor
    · intro h
      have h1 := congrArg (fun v ↦ v + domainWallEncodeMulti V m y) h
      simpa [add_assoc, boolVec_add_self_dw] using h1.symm
    · rintro rfl
      exact (boolVec_add_self_dw _).symm
  by_cases hx : x = domainWallEncodeMulti V m y
  · have h1 := hiff.mpr hx
    simp only [hx, h1, ↓reduceIte]
  · have h1 : (0 : V × Fin m → Bool) ≠ x + domainWallEncodeMulti V m y :=
      fun h ↦ hx (hiff.mp h)
    simp only [hx, h1, ↓reduceIte]

/-- After remapping `domainWallMaxKColorHam hm G` by `domainWallPrefixGauge m y`, the attractor
expectation value `⟨0…0 | P_y† H P_y | 0…0⟩` equals `maxKColorCost G y` (Sec. 4.2.3, line 1110). -/
theorem ketExpectation_gaugeTransform_domainWallPrefixGauge {V : Type*} [Fintype V]
    [DecidableEq V] {m : ℕ} (hm : 1 ≤ m) (G : SimpleGraph V) [DecidableRel G.Adj]
    (y : V → Fin (m + 1)) :
    ketExpectation
        (gaugeTransform (domainWallPrefixGauge m y) (domainWallMaxKColorHam hm G)) 0 =
      (maxKColorCost G y : ℂ) := by
  rw [domainWallPrefixGauge, ← permMatrix_bitflipPerm, ketExpectation_eq_diag,
    gaugeTransform_permMatrix_apply]
  have h0 : bitflipPerm (domainWallEncodeMulti V m y) 0 = domainWallEncodeMulti V m y := by
    ext p; simp [bitflipPerm_apply]
  rw [h0]
  simpa [ketExpectation_eq_diag] using ketExpectation_domainWallMaxKColorHam_valid hm G y

/-- Prefix-flip gauges preserve the Pauli support count and exact 2-locality of
`domainWallMaxKColorHam hm G` (Sec. 4.2.3, lines 1111–1114). -/
theorem domainWallPrefixGauge_preserves_support_and_locality {V : Type*} [Fintype V]
    [DecidableEq V] {m : ℕ} (hm : 1 ≤ m) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hE : G.edgeFinset.Nonempty) (y : V → Fin (m + 1)) :
    pauliSupportCount (gaugeTransform (domainWallPrefixGauge m y) (domainWallMaxKColorHam hm G)) =
      pauliSupportCount (domainWallMaxKColorHam hm G) ∧
    HasExactQubitLocality 2
      (gaugeTransform (domainWallPrefixGauge m y) (domainWallMaxKColorHam hm G)) := by
  rw [domainWallPrefixGauge, pauliSupportCount_gaugeTransform_pauliXPow,
    hasExactQubitLocality_gaugeTransform_pauliXPow_iff]
  exact ⟨rfl, hasExactQubitLocality_domainWallMaxKColorHam hm G hE⟩

/-- Individual domain-wall value indicators are NOT generally multiplied by an overall scalar under
prefix-flip gauges (Sec. 4.2.3, lines 1114–1117): for `m ≥ 2` and `y = fun _ ↦ 1`, conjugating
the color-`1` indicator `(Z_1 - Z_0)/2` by `P_y` yields `(Z_1 + Z_0)/2`, which is not a scalar
multiple of `(Z_1 - Z_0)/2`. -/
theorem domainWallIndicator_gaugeTransform_not_smul {V : Type*} [Fintype V] [DecidableEq V]
    {m : ℕ} (hm : 2 ≤ m) (v : V) (c : ℂ) :
    let hm1 : 1 ≤ m := by omega
    let y : V → Fin (m + 1) := fun _ ↦ ⟨1, by omega⟩
    let r : Fin (m + 1) := ⟨1, by omega⟩
    gaugeTransform (domainWallPrefixGauge m y) (domainWallIndicator hm1 v r) ≠
      c • domainWallIndicator hm1 v r := by
  dsimp only
  intro h
  let hm1 : 1 ≤ m := by omega
  let y : V → Fin (m + 1) := fun _ ↦ ⟨1, by omega⟩
  let r : Fin (m + 1) := ⟨1, by omega⟩
  have h1 := congrArg (fun M ↦ M (0 : V × Fin m → Bool) (0 : V × Fin m → Bool)) h
  have hgauge_diag : ∀ x : V × Fin m → Bool,
      gaugeTransform (domainWallPrefixGauge m y) (domainWallIndicator hm1 v r) x x =
        domainWallIndicator hm1 v r (bitflipPerm (domainWallEncodeMulti V m y) x)
          (bitflipPerm (domainWallEncodeMulti V m y) x) := by
    intro x
    rw [domainWallPrefixGauge, ← permMatrix_bitflipPerm, gaugeTransform_permMatrix_apply]
  rw [hgauge_diag 0, Matrix.smul_apply, smul_eq_mul] at h1
  have h0_shift : bitflipPerm (domainWallEncodeMulti V m y) 0 = domainWallEncodeMulti V m y := by
    ext p; simp [bitflipPerm_apply]
  rw [h0_shift, domainWallIndicator_apply_valid] at h1
  have h0_eval : domainWallIndicator hm1 v r (0 : V × Fin m → Bool) 0 = 0 := by
    have h0eq : (0 : V × Fin m → Bool) = domainWallEncodeMulti V m 0 :=
      (domainWallEncodeMulti_zero V m).symm
    rw [h0eq, domainWallIndicator_apply_valid]
    have hne : (0 : Fin (m + 1)) ≠ r := fun heq ↦ by
      have := congrArg Fin.val heq; simp [r] at this
    simp [hne]
  rw [h0_eval, mul_zero] at h1
  have hyr : y v = r := rfl
  simp only [hyr, ↓reduceIte] at h1
  norm_num at h1

/-- Non-closure of domain-wall prefix-flip gauges (Sec. 3.2 Remark 1 & Sec. 4.2.3): for `m ≥ 2`
and nonempty `V`, the composition of two prefix-flip gauges `P_2 * P_1` flips only bit `1`
(`|010…0⟩`, not a domain-wall codeword) and therefore does NOT belong to the prefix-flip gauge
family `{P_y | y : V → Fin (m + 1)}`. -/
theorem domainWallPrefixGauge_not_closed {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {m : ℕ} (hm : 2 ≤ m) :
    ∀ y : V → Fin (m + 1),
      domainWallPrefixGauge m (fun _ ↦ ⟨2, by omega⟩) *
          domainWallPrefixGauge m (fun _ ↦ ⟨1, by omega⟩) ≠
        domainWallPrefixGauge m y := by
  intro y h
  rw [domainWallPrefixGauge, domainWallPrefixGauge, domainWallPrefixGauge, pauliXPow_mul] at h
  have h0 := congrArg (fun M : Matrix (V × Fin m → Bool) (V × Fin m → Bool) ℂ ↦
    M 0 (domainWallEncodeMulti V m y)) h
  simp only [pauliXPow_apply, zero_add] at h0
  have heq : domainWallEncodeMulti V m y =
      domainWallEncodeMulti V m (fun _ ↦ ⟨2, by omega⟩) +
        domainWallEncodeMulti V m (fun _ ↦ ⟨1, by omega⟩) := by
    by_contra hne
    simp only [hne, ↓reduceIte] at h0
    norm_num at h0
  let v₀ : V := Classical.arbitrary V
  have hdw : IsDomainWallCodeword (fun i : Fin m ↦ domainWallEncodeMulti V m y (v₀, i)) :=
    isDomainWallValid_domainWallEncodeMulti m y v₀
  have h0_false : domainWallEncodeMulti V m y (v₀, ⟨0, by omega⟩) = false := by
    rw [heq]
    change xor (decide (0 < 2)) (decide (0 < 1)) = false
    rfl
  have h1_true : domainWallEncodeMulti V m y (v₀, ⟨1, by omega⟩) = true := by
    rw [heq]
    change xor (decide (1 < 2)) (decide (1 < 1)) = true
    rfl
  have hle : (⟨0, by omega⟩ : Fin m) ≤ ⟨1, by omega⟩ := Fin.le_def.mpr (by dsimp only; omega)
  have ht : domainWallEncodeMulti V m y (v₀, ⟨0, by omega⟩) = true :=
    hdw ⟨0, by omega⟩ ⟨1, by omega⟩ hle h1_true
  rw [h0_false] at ht
  exact Bool.false_ne_true ht

end DomainWallMixerAndGauge

/-! ### Section 4.3 / Table 1 (`tab:summary`): Unified Five-Encoding Comparison -/

section Table1Comparison

/-- **Table 1 (`tab:summary`, lines 344–378) Unified Encoding Comparison**:
For any power-of-two dimension `d = 2^ℓ` with `ℓ ≥ 2` (`d ≥ 4`), any finite nonempty vertex set `V`,
and any graph `G` with at least one edge, all five encodings (native Qudit, Binary / Gray,
One-Hot, `01`-Hot, and Domain-Wall) simultaneously satisfy every resource, feasibility, attractor,
cost-Hamiltonian locality, and mixing-operator locality entry of Table 1. -/
theorem table1_encoding_comparison {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hE : G.edgeFinset.Nonempty)
    {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    let d : ℕ := 2 ^ ℓ
    let hd1 : 1 ≤ d - 1 := by
      have : 4 ≤ d := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by omega) hℓ
      omega
    -- 1. Qudit (1 qudit/var, all d valid, |0⟩ feasible, 2-local cost, 1-local mixer)
    (Fintype.card (ZMod d) = d ∧
      HasExactQuditLocality d 2 (quditMaxKColorHam d G) ∧
      HasExactQuditLocality d 1 (quditMixer V d)) ∧
    -- 2. Binary & Gray (ℓ qubits/var, all 2^ℓ valid, |0⟩ feasible, 2ℓ-local cost, 1-local mixer)
    (Function.Bijective (binaryEncodeMulti V ℓ) ∧
      binaryEncodeMulti V ℓ 0 = 0 ∧
      Function.Bijective (grayEncodeMulti V ℓ) ∧
      grayEncodeMulti V ℓ 0 = 0 ∧
      HasExactQubitLocality (2 * ℓ) (binaryMaxKColorHam ℓ G) ∧
      HasExactQubitLocality 1 (qubitTransverseMixer (V × Fin ℓ))) ∧
    -- 3. One-Hot (d qubits/var, d < 2^d valid, |0⟩ invalid, 2-local cost, 2-local mixer)
    ((Finset.univ.filter fun x : Fin d → Bool ↦ IsOneHotCodeword x).card = d ∧
      (Finset.univ.filter fun x : Fin d → Bool ↦ IsOneHotCodeword x).card < 2 ^ d ∧
      ¬ IsOneHotValid d (0 : V × Fin d → Bool) ∧
      HasExactQubitLocality 2 (oneHotMaxKColorHam d G) ∧
      HasExactQubitLocality 2 (oneHotCompleteMixer V d)) ∧
    -- 4. 01-Hot (d-1 qubits/var, d < 2^{d-1} valid, |0⟩ valid, 2(d-1) cost, (d-1) mixer)
    ((Finset.univ.filter fun x : Fin (d - 1) → Bool ↦ IsZeroOneHotCodeword x).card = d ∧
      (Finset.univ.filter fun x : Fin (d - 1) → Bool ↦ IsZeroOneHotCodeword x).card <
        2 ^ (d - 1) ∧
      IsZeroOneHotValid (d - 1) (0 : V × Fin (d - 1) → Bool) ∧
      HasExactQubitLocality (2 * (d - 1)) (zeroOneHotMaxKColorHam (d - 1) G) ∧
      HasExactQubitLocality (d - 1) (zeroOneHotMixer V (d - 1))) ∧
    -- 5. Domain-Wall (d-1 qubits/var, d < 2^{d-1} valid, |0⟩ valid, 2-local cost & mixer)
    ((Finset.univ.filter fun x : Fin (d - 1) → Bool ↦ IsDomainWallCodeword x).card = d ∧
      (Finset.univ.filter fun x : Fin (d - 1) → Bool ↦ IsDomainWallCodeword x).card <
        2 ^ (d - 1) ∧
      IsDomainWallValid (d - 1) (0 : V × Fin (d - 1) → Bool) ∧
      HasExactQubitLocality 2 (domainWallMaxKColorHam hd1 G) ∧
      HasExactQubitLocality 2 (domainWallMixer V (d - 1))) := by
  dsimp only
  have hd4 : 4 ≤ 2 ^ ℓ := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by omega) hℓ
  have hd2 : 2 ≤ 2 ^ ℓ := by omega
  have hd1 : 1 ≤ 2 ^ ℓ - 1 := by omega
  have hdm2 : 2 ≤ 2 ^ ℓ - 1 := by omega
  have hdm_succ : 2 ^ ℓ - 1 + 1 = 2 ^ ℓ := by omega
  refine ⟨⟨ZMod.card (2 ^ ℓ),
      hasExactQuditLocality_quditMaxKColorHam hd2 G hE,
      hasExactQuditLocality_quditMixer V hd2⟩,
    ⟨binaryEncodeMulti_bijective V ℓ,
      binaryEncodeMulti_zero V ℓ,
      (grayEncodeMulti V ℓ).bijective,
      (gray_ndar_compatibility ℓ G 0).1,
      hasExactQubitLocality_binaryMaxKColorHam (by omega) G hE,
      hasExactQubitLocality_binaryMixer V (by omega)⟩,
    ⟨card_isOneHotCodeword (2 ^ ℓ),
      card_isOneHotCodeword_lt_pow (2 ^ ℓ),
      not_isOneHotValid_zero (2 ^ ℓ),
      hasExactQubitLocality_oneHotMaxKColorHam (by omega) G hE,
      hasExactQubitLocality_oneHotCompleteMixer V hd2⟩,
    ⟨by rw [card_isZeroOneHotCodeword, hdm_succ],
      card_isZeroOneHotCodeword_lt_pow hdm2,
      isZeroOneHotValid_zero (2 ^ ℓ - 1),
      hasExactQubitLocality_zeroOneHotMaxKColorHam hd1 G hE,
      hasExactQubitLocality_zeroOneHotMixer V hd1⟩,
    ⟨by rw [card_isDomainWallCodeword, hdm_succ],
      card_isDomainWallCodeword_lt_pow hdm2,
      isDomainWallValid_zero (2 ^ ℓ - 1),
      hasExactQubitLocality_domainWallMaxKColorHam hd1 G hE,
      hasExactQubitLocality_domainWallMixer V hdm2⟩⟩

/-- Unconditional non-degenerate intended-domain witness for Sections 4.2.1–4.2.3 and Table 1:
4-coloring (`d = 4`, `ℓ = 2`, `m = 3`) of the triangle graph `K_3`, verifying faithful cost `= 3`
across One-Hot, `01`-Hot, and Domain-Wall encodings, prefix-flip attractor alignment, indicator
non-sign-flipping, and non-closure of prefix-flip gauges. -/
theorem unary_and_table1_witness :
    let G : SimpleGraph (Fin 3) := ⊤
    let y : Fin 3 → Fin 4 := fun v ↦ ⟨v.val, by omega⟩
    let hm1 : 1 ≤ 3 := by omega
    ketExpectation (oneHotMaxKColorHam 4 G) (oneHotEncodeMulti (Fin 3) 4 y) = 3 ∧
    ketExpectation (zeroOneHotMaxKColorHam 3 G) (zeroOneHotEncodeMulti (Fin 3) 3 y) = 3 ∧
    ketExpectation (domainWallMaxKColorHam hm1 G) (domainWallEncodeMulti (Fin 3) 3 y) = 3 ∧
    ketExpectation
      (gaugeTransform (domainWallPrefixGauge 3 y) (domainWallMaxKColorHam hm1 G)) 0 = 3 ∧
    ¬ IsOneHotValid 4 (0 : Fin 3 × Fin 4 → Bool) ∧
    IsZeroOneHotValid 3 (0 : Fin 3 × Fin 3 → Bool) ∧
    IsDomainWallValid 3 (0 : Fin 3 × Fin 3 → Bool) ∧
    pauliSupportCount (zeroOneHotZeroProj 3) = 8 ∧
    HasExactQubitLocality 2 (oneHotMaxKColorHam 4 G) ∧
    HasExactQubitLocality 6 (zeroOneHotMaxKColorHam 3 G) ∧
    HasExactQubitLocality 2 (domainWallMaxKColorHam hm1 G) ∧
    HasExactQubitLocality 2 (oneHotCompleteMixer (Fin 3) 4) ∧
    HasExactQubitLocality 3 (zeroOneHotMixer (Fin 3) 3) ∧
    HasExactQubitLocality 2 (domainWallMixer (Fin 3) 3) := by
  dsimp only
  have hE : (⊤ : SimpleGraph (Fin 3)).edgeFinset.Nonempty := ⟨s(0, 1), by decide⟩
  have hcost :
      maxKColorCost (⊤ : SimpleGraph (Fin 3)) (fun v : Fin 3 ↦ (⟨v.val, by omega⟩ : Fin 4)) =
        (3 : ℝ) := by
    have hproper :
        maxKColorCost (⊤ : SimpleGraph (Fin 3)) (fun v : Fin 3 ↦ (⟨v.val, by omega⟩ : Fin 4)) =
          ((⊤ : SimpleGraph (Fin 3)).edgeFinset.card : ℝ) := by
      rw [maxKColorCost_eq_edgeCount_iff]
      intro u v huv heq
      exact huv (Fin.ext (by simpa using congrArg Fin.val heq))
    rw [hproper]
    have hcard : (⊤ : SimpleGraph (Fin 3)).edgeFinset.card = 3 := by decide
    rw [hcard]
    norm_num
  refine ⟨?_, ?_, ?_, ?_,
    not_isOneHotValid_zero 4,
    isZeroOneHotValid_zero 3,
    isDomainWallValid_zero 3,
    by rw [pauliSupportCount_zeroOneHotZeroProj]; norm_num,
    hasExactQubitLocality_oneHotMaxKColorHam (by omega) ⊤ hE,
    hasExactQubitLocality_zeroOneHotMaxKColorHam (m := 3) (by omega) ⊤ hE,
    hasExactQubitLocality_domainWallMaxKColorHam (m := 3) (by omega) ⊤ hE,
    hasExactQubitLocality_oneHotCompleteMixer (Fin 3) (by omega),
    hasExactQubitLocality_zeroOneHotMixer (Fin 3) (by omega),
    hasExactQubitLocality_domainWallMixer (Fin 3) (by omega)⟩
  · rw [ketExpectation_oneHotMaxKColorHam_valid, hcost]; norm_num
  · rw [ketExpectation_zeroOneHotMaxKColorHam_valid, hcost]; norm_num
  · rw [ketExpectation_domainWallMaxKColorHam_valid, hcost]; norm_num
  · rw [ketExpectation_gaugeTransform_domainWallPrefixGauge, hcost]; norm_num

end Table1Comparison

end Papers.arxiv_2606_28234

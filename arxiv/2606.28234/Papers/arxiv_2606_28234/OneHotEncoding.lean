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

import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# NDAR for One-Hot Qubit Encoding (Section 4.2.1)

Formalizes Section 4.2.1 (One-hot encoding) of `arXiv:2606.28234`:

- Hamming-weight-1 codeword bijection `oneHotEncode k : Fin k → (Fin k → Bool)` on `k` qubits per
  vertex, with valid-state count `k < 2^k` (requiring additional hard constraints, probability
  `q ≤ 1`) and infeasible all-zeros attractor `¬ IsOneHotCodeword 0` (line 1059; Table 1).
- Exact 2-local cost Hamiltonian `oneHotMaxKColorHam k G` (line 1046):
  `C = (k |E| / 4) I - (1 / 4) ∑_{(u,v) ∈ E} ∑_{j=0}^{k-1} Z_{u,j} Z_{v,j}`, faithful on all
  valid one-hot states (`ketExpectation = maxKColorCost G y`) and satisfying
  `HasExactQubitLocality 2`.
- Pairwise XY mixer `xyPairOp i j = X_i X_j + Y_i Y_j` and multi-vertex topology/complete mixers
  (lines 1050–1052): `Commute (X_i X_j) (Y_i Y_j)`, exact exponential factorization
  `exp(-i β (X_i X_j + Y_i Y_j)) = exp(-i β X_i X_j) exp(-i β Y_i Y_j)`, exact 2-locality, and
  strict Hamming-weight / valid-subspace preservation for both the generator and its unitary
  exponential `exp(-i β B_XY)`.

## Main definitions

- `Papers.arxiv_2606_28234.oneHotEncode`, `IsOneHotCodeword`, `oneHotEncodeMulti`,
  `IsOneHotValid`: one-hot codeword encoding and feasibility predicates.
- `Papers.arxiv_2606_28234.oneHotEdgeTerm`, `oneHotMaxKColorHam`: 2-local one-hot
  Max-$k$-colorable subgraph cost Hamiltonian.
- `Papers.arxiv_2606_28234.xyPairOp`, `oneHotTopologyMixer`, `oneHotCompleteMixer`: XY mixing
  operators preserving per-vertex Hamming weight.

## Main results

- `Papers.arxiv_2606_28234.pow_preserves_pred`, `Papers.arxiv_2606_28234.exp_preserves_pred`:
  block-diagonal subspace invariance for matrix exponentials.
- `Papers.arxiv_2606_28234.card_isOneHotCodeword`,
  `Papers.arxiv_2606_28234.card_isOneHotCodeword_lt_pow`,
  `Papers.arxiv_2606_28234.not_isOneHotCodeword_zero`,
  `Papers.arxiv_2606_28234.not_isOneHotValid_zero`.
- `Papers.arxiv_2606_28234.ketExpectation_oneHotMaxKColorHam_valid`,
  `Papers.arxiv_2606_28234.hasExactQubitLocality_oneHotMaxKColorHam`.
- `Papers.arxiv_2606_28234.commute_XX_YY`,
  `Papers.arxiv_2606_28234.exp_xyPairOp_eq_mul`,
  `Papers.arxiv_2606_28234.xyPairOp_preserves_weight`,
  `Papers.arxiv_2606_28234.exp_oneHotTopologyMixer_preserves_valid`,
  `Papers.arxiv_2606_28234.hasExactQubitLocality_oneHotCompleteMixer`.
-/

public section

namespace Papers.arxiv_2606_28234

open Cslib.Quantum Cslib.BitString Matrix

private lemma dotProduct_indicator_left' {ι : Type*} [Fintype ι] [DecidableEq ι]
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

/-! ### General Subspace-Preservation Helper for Matrix Exponentials -/

section SubspacePreservation

/-- If a matrix `H` has no off-block entries between `{x | P x}` and `{x | ¬ P x}`, then every
power `H ^ n` has the same block-diagonal structure. -/
theorem pow_preserves_pred {α : Type*} [Fintype α] [DecidableEq α]
    (P : α → Prop) (H : Matrix α α ℂ)
    (hH : ∀ x y : α, H x y ≠ 0 → (P x ↔ P y)) :
    ∀ (n : ℕ) (x y : α), (H ^ n) x y ≠ 0 → (P x ↔ P y) := by
  intro n
  induction n with
  | zero =>
    intro x y hne
    rw [pow_zero, Matrix.one_apply] at hne
    have hxy : x = y := by
      by_contra h
      exact hne (by simp [h])
    subst hxy
    rfl
  | succ n ih =>
    intro x y hne
    rw [pow_succ, Matrix.mul_apply] at hne
    obtain ⟨z, _, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    exact (ih x z (left_ne_zero_of_mul hz)).trans (hH z y (right_ne_zero_of_mul hz))

/-- If a generator `H` preserves a feasibility predicate `P` (never couples `P`-states to
`¬ P`-states), then its matrix exponential `exp (c • H)` also strictly preserves `P`: every
transition amplitude between a feasible and an infeasible basis state vanishes identically. -/
theorem exp_preserves_pred {α : Type*} [Fintype α] [DecidableEq α]
    (P : α → Prop) (H : Matrix α α ℂ)
    (hH : ∀ x y : α, H x y ≠ 0 → (P x ↔ P y))
    (c : ℂ) (x y : α) (hne : ¬ (P x ↔ P y)) :
    NormedSpace.exp (c • H) x y = 0 := by
  rw [NormedSpace.exp_eq_tsum_rat]
  by_cases hS : Summable fun n : ℕ ↦ ((n.factorial : ℚ)⁻¹ : ℚ) • (c • H) ^ n
  · have hxy : HasSum (fun n : ℕ ↦ (((n.factorial : ℚ)⁻¹ : ℚ) • (c • H) ^ n) x y)
        ((∑' n : ℕ, ((n.factorial : ℚ)⁻¹ : ℚ) • (c • H) ^ n) x y) :=
      Pi.hasSum.mp (Pi.hasSum.mp hS.hasSum x) y
    have h0 : ∀ n : ℕ, (((n.factorial : ℚ)⁻¹ : ℚ) • (c • H) ^ n) x y = 0 := by
      intro n
      change ((n.factorial : ℚ)⁻¹ : ℚ) • ((c • H) ^ n) x y = 0
      rw [smul_pow, Matrix.smul_apply, smul_eq_mul]
      have hH0 : (H ^ n) x y = 0 := by
        by_contra h
        exact hne (pow_preserves_pred P H hH n x y h)
      rw [hH0, mul_zero, smul_zero]
    exact hxy.unique (by simpa only [h0] using hasSum_zero)
  · dsimp only
    rw [tsum_eq_zero_of_not_summable hS]
    rfl

end SubspacePreservation

/-! ### Section 4.2.1: One-Hot Encoding -/

section OneHotEncoding

/-- Single-vertex one-hot encoding mapping color `c : Fin k` to the Hamming-weight-1 bitstring
`|0…0 1_c 0…0⟩` on `k` qubits (Sec. 4.2.1, Eq. `eq:basis_states_onehot`, line 1038). -/
def oneHotEncode (k : ℕ) (c : Fin k) : Fin k → Bool :=
  fun j ↦ decide (j = c)

/-- Validity predicate for a single-vertex one-hot codeword: exact Hamming weight `1`
(Sec. 4.2.1, line 1036). -/
def IsOneHotCodeword {k : ℕ} (x : Fin k → Bool) : Prop :=
  weight x = 1

instance {k : ℕ} : DecidablePred (IsOneHotCodeword (k := k)) :=
  fun x ↦ inferInstanceAs (Decidable (weight x = 1))

/-- Every encoded color `oneHotEncode k c` is a valid one-hot codeword. -/
theorem isOneHotCodeword_oneHotEncode (k : ℕ) (c : Fin k) :
    IsOneHotCodeword (oneHotEncode k c) := by
  have hf : (Finset.univ.filter fun j : Fin k ↦ oneHotEncode k c j = true) = {c} := by
    ext j
    simp [oneHotEncode]
  rw [IsOneHotCodeword, Cslib.BitString.weight, hf, Finset.card_singleton]

/-- `oneHotEncode k` is injective. -/
theorem oneHotEncode_injective (k : ℕ) : Function.Injective (oneHotEncode k) := by
  intro c₁ c₂ h
  have hc := congrFun h c₁
  simpa [oneHotEncode] using hc.symm

/-- Exact characterization of valid one-hot codewords as the image of `oneHotEncode k`. -/
theorem isOneHotCodeword_iff_exists_oneHotEncode {k : ℕ} (x : Fin k → Bool) :
    IsOneHotCodeword x ↔ ∃ c : Fin k, x = oneHotEncode k c := by
  constructor
  · intro hx
    rw [IsOneHotCodeword, Cslib.BitString.weight, Finset.card_eq_one] at hx
    rcases hx with ⟨c, hc⟩
    refine ⟨c, ?_⟩
    ext j
    have hmem : j ∈ Finset.univ.filter (fun i : Fin k ↦ x i = true) ↔ j = c := by
      rw [hc, Finset.mem_singleton]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    by_cases hj : j = c
    · rw [hmem.mpr hj]
      simp [oneHotEncode, hj]
    · have hfx : x j = false := by
        cases hxj : x j
        · rfl
        · exact absurd (hmem.mp hxj) hj
      simp [oneHotEncode, hj, hfx]
  · rintro ⟨c, rfl⟩
    exact isOneHotCodeword_oneHotEncode k c

/-- The number of valid one-hot codewords on `k` qubits is `k` (reusing
`Cslib.BitString.card_filter_weight_eq`). -/
theorem card_isOneHotCodeword (k : ℕ) :
    (Finset.univ.filter fun x : Fin k → Bool ↦ IsOneHotCodeword x).card = k := by
  have hfilt : (Finset.univ.filter fun x : Fin k → Bool ↦ IsOneHotCodeword x) =
      Finset.univ.filter fun x : Fin k → Bool ↦ weight x = 1 := by
    ext x
    rw [Finset.mem_filter, Finset.mem_filter]
    rfl
  rw [hfilt, Cslib.BitString.card_filter_weight_eq]
  simp

/-- For every `k : ℕ`, the valid one-hot codewords form a strict subset of the `2^k` computational
basis states (`k < 2^k`), requiring hard feasibility constraints and leaving probability `q ≤ 1`
under noise (Sec. 4.2.1, line 1056; Table 1, One-Hot column). -/
theorem card_isOneHotCodeword_lt_pow (k : ℕ) :
    (Finset.univ.filter fun x : Fin k → Bool ↦ IsOneHotCodeword x).card < 2 ^ k := by
  rw [card_isOneHotCodeword]
  exact Nat.lt_two_pow_self

/-- The all-zeros attractor `|0…0⟩` is NEVER a valid one-hot codeword (Sec. 4.2.1, line 1059;
Table 1, One-Hot column: `|00…0⟩` attractor feasible? No). -/
theorem not_isOneHotCodeword_zero (k : ℕ) : ¬ IsOneHotCodeword (0 : Fin k → Bool) := by
  rw [IsOneHotCodeword, Cslib.BitString.weight]
  have hf : (Finset.univ.filter fun j : Fin k ↦ (0 : Fin k → Bool) j = true) = ∅ := by
    ext j
    simp [Bool.zero_eq_false]
  rw [hf, Finset.card_empty]
  decide

/-- Multi-vertex one-hot encoding `(V → Fin k) → (V × Fin k → Bool)`. -/
def oneHotEncodeMulti (V : Type*) (k : ℕ) (y : V → Fin k) : V × Fin k → Bool :=
  fun p ↦ oneHotEncode k (y p.1) p.2

/-- Multi-vertex one-hot feasibility predicate: every vertex register has Hamming weight `1`. -/
def IsOneHotValid {V : Type*} (k : ℕ) (x : V × Fin k → Bool) : Prop :=
  ∀ v : V, IsOneHotCodeword (fun j ↦ x (v, j))

/-- Every encoded coloring `oneHotEncodeMulti V k y` is one-hot valid. -/
theorem isOneHotValid_oneHotEncodeMulti {V : Type*} (k : ℕ) (y : V → Fin k) :
    IsOneHotValid k (oneHotEncodeMulti V k y) :=
  fun v ↦ isOneHotCodeword_oneHotEncode k (y v)

/-- `oneHotEncodeMulti V k` is injective. -/
theorem oneHotEncodeMulti_injective (V : Type*) (k : ℕ) :
    Function.Injective (oneHotEncodeMulti V k) := by
  intro y₁ y₂ h
  ext v
  have hv : oneHotEncode k (y₁ v) = oneHotEncode k (y₂ v) :=
    funext fun j ↦ congrFun h (v, j)
  exact congrArg Fin.val (oneHotEncode_injective k hv)

/-- Characterization of valid multi-vertex one-hot bitstrings. -/
theorem isOneHotValid_iff_exists_oneHotEncodeMulti {V : Type*} (k : ℕ)
    (x : V × Fin k → Bool) :
    IsOneHotValid k x ↔ ∃ y : V → Fin k, x = oneHotEncodeMulti V k y := by
  constructor
  · intro hx
    have hex : ∀ v : V, ∃ c : Fin k, (fun j ↦ x (v, j)) = oneHotEncode k c :=
      fun v ↦ (isOneHotCodeword_iff_exists_oneHotEncode _).mp (hx v)
    choose y hy using hex
    refine ⟨y, ?_⟩
    ext ⟨v, j⟩
    exact congrFun (hy v) j
  · rintro ⟨y, rfl⟩
    exact isOneHotValid_oneHotEncodeMulti k y

/-- The all-zeros multi-vertex state `|0…0⟩` is invalid for one-hot encoding whenever `V` is
nonempty (Sec. 4.2.1, line 1059; Table 1). -/
theorem not_isOneHotValid_zero {V : Type*} [Nonempty V] (k : ℕ) :
    ¬ IsOneHotValid k (0 : V × Fin k → Bool) := by
  intro h
  exact not_isOneHotCodeword_zero k (h (Classical.arbitrary V))

/-- Per-edge one-hot Pauli-`Z` sum `∑_{j=0}^{k-1} Z_{u, j} Z_{v, j}` lifted to `Sym2 V`
(Sec. 4.2.1, line 1046). -/
noncomputable def oneHotEdgeTerm {V : Type*} [Fintype V] [DecidableEq V] (k : ℕ) :
    Sym2 V → Matrix (V × Fin k → Bool) (V × Fin k → Bool) ℂ :=
  Sym2.lift
    ⟨fun u v ↦ ∑ j : Fin k, singleQubitZ (u, j) * singleQubitZ (v, j),
     fun u v ↦ by
       refine Finset.sum_congr rfl fun j _ ↦ ?_
       exact (singleQubitZ_commute (u, j) (v, j)).eq⟩

/-- One-hot Max-$k$-colorable subgraph cost Hamiltonian (Sec. 4.2.1, line 1046):
`C = (k |E| / 4) I - (1 / 4) ∑_{(u,v) ∈ E} ∑_{j=0}^{k-1} Z_{u,j} Z_{v,j}`. -/
noncomputable def oneHotMaxKColorHam {V : Type*} [Fintype V] [DecidableEq V] (k : ℕ)
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Matrix (V × Fin k → Bool) (V × Fin k → Bool) ℂ :=
  (((k * G.edgeFinset.card : ℕ) : ℂ) / 4) •
      (1 : Matrix (V × Fin k → Bool) (V × Fin k → Bool) ℂ) -
    (1 / 4 : ℂ) • ∑ e ∈ G.edgeFinset, oneHotEdgeTerm k e

private lemma mul_singleQubitZ_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i j : ι) (x y : ι → Bool) :
    (singleQubitZ i * singleQubitZ j) x y =
      if x = y then (signVal (x i) : ℂ) * (signVal (x j) : ℂ) else 0 := by
  rw [Matrix.mul_apply]
  simp_rw [singleQubitZ_apply]
  by_cases hxy : x = y
  · subst hxy
    simp [mul_ite, ite_mul]
  · simp only [hxy, ↓reduceIte]
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    by_cases hxz : x = z
    · subst hxz; simp [hxy]
    · simp [hxz]

/-- `oneHotMaxKColorHam k G` is Hermitian. -/
theorem oneHotMaxKColorHam_isHermitian {V : Type*} [Fintype V] [DecidableEq V] (k : ℕ)
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (oneHotMaxKColorHam k G).IsHermitian := by
  rw [Matrix.IsHermitian]
  ext x y
  rw [Matrix.conjTranspose_apply, oneHotMaxKColorHam]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.sum_apply, smul_eq_mul]
  have hedge : ∀ e : Sym2 V,
      star (oneHotEdgeTerm k e y x) = oneHotEdgeTerm k e x y := by
    intro e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [oneHotEdgeTerm, Sym2.lift_mk, Matrix.sum_apply, mul_singleQubitZ_apply]
      rw [star_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hxy : x = y
      · subst hxy
        simp only [↓reduceIte, star_mul', Complex.star_def, Complex.conj_ofReal]
      · have hyx : y ≠ x := fun h ↦ hxy h.symm
        simp [hxy, hyx]
  rw [star_sub, star_mul', star_mul', star_sum, Finset.sum_congr rfl fun e _ ↦ hedge e]
  have hdiv : star ((((k * G.edgeFinset.card : ℕ) : ℂ) / 4)) =
      (((k * G.edgeFinset.card : ℕ) : ℂ) / 4) := by
    simp
  have hq : star ((1 / 4 : ℂ)) = (1 / 4 : ℂ) := by
    simp
  rw [hdiv, hq]
  by_cases hxy : x = y
  · subst hxy; simp [mul_comm]
  · have hyx : y ≠ x := fun h ↦ hxy h.symm
    simp [hxy, hyx, mul_comm]

/-- Diagonal evaluation of `oneHotMaxKColorHam k G` on any valid one-hot basis state recovers the
exact `maxKColorCost G y` objective (Sec. 4.2.1, line 1046). -/
theorem oneHotMaxKColorHam_apply_oneHotEncodeMulti {V : Type*} [Fintype V] [DecidableEq V]
    (k : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] (y : V → Fin k) :
    oneHotMaxKColorHam k G (oneHotEncodeMulti V k y) (oneHotEncodeMulti V k y) =
      (maxKColorCost G y : ℂ) := by
  let x := oneHotEncodeMulti V k y
  have hedge : ∀ e : Sym2 V,
      oneHotEdgeTerm k e x x =
        (k : ℂ) - 4 * (if edgeColorNe y e = true then (1 : ℂ) else 0) := by
    intro e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [oneHotEdgeTerm, Sym2.lift_mk, Matrix.sum_apply, mul_singleQubitZ_apply,
        ↓reduceIte, edgeColorNe_mk, decide_eq_true_eq]
      by_cases huv : y u = y v
      · have hnot : ¬ (y u ≠ y v) := not_not.mpr huv
        simp only [hnot, ↓reduceIte, mul_zero, sub_zero]
        have hpt : ∀ j : Fin k,
            (signVal (x (u, j)) : ℂ) * (signVal (x (v, j)) : ℂ) = 1 := by
          intro j
          have hx : x (u, j) = x (v, j) := by simp [x, oneHotEncodeMulti, oneHotEncode, huv]
          rw [hx]
          exact_mod_cast signVal_mul_self (x (v, j))
        simp [hpt]
      · simp only [ne_eq, huv, not_false_eq_true, ↓reduceIte, mul_one]
        have hpt : ∀ j : Fin k,
            (signVal (x (u, j)) : ℂ) * (signVal (x (v, j)) : ℂ) =
              1 - 2 * (if j = y u then (1 : ℂ) else 0) -
                2 * (if j = y v then (1 : ℂ) else 0) := by
          intro j
          by_cases hju : j = y u
          · simp [x, oneHotEncodeMulti, oneHotEncode, hju, huv, Cslib.BitString.signVal]
            norm_num
          · by_cases hjv : j = y v
            · simp [x, oneHotEncodeMulti, oneHotEncode, hjv, Ne.symm huv, Cslib.BitString.signVal]
              norm_num
            · simp [x, oneHotEncodeMulti, oneHotEncode, hju, hjv, Cslib.BitString.signVal]
        rw [Finset.sum_congr rfl fun j _ ↦ hpt j]
        simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one]
        ring
  rw [oneHotMaxKColorHam, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply,
    Matrix.one_apply, Matrix.sum_apply, smul_eq_mul, smul_eq_mul,
    Finset.sum_congr rfl fun e _ ↦ hedge e]
  simp only [↓reduceIte, mul_one, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Finset.mul_sum]
  rw [maxKColorCost_eq_sum]
  push_cast
  simp only [apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero]
  ring

/-- Faithful expectation value of `oneHotMaxKColorHam k G` on every valid one-hot computational
basis state `|oneHotEncodeMulti V k y⟩` (Sec. 4.2.1, line 1046). -/
theorem ketExpectation_oneHotMaxKColorHam_valid {V : Type*} [Fintype V] [DecidableEq V]
    (k : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] (y : V → Fin k) :
    ketExpectation (oneHotMaxKColorHam k G) (oneHotEncodeMulti V k y) =
      (maxKColorCost G y : ℂ) := by
  rw [ketExpectation_eq_diag, oneHotMaxKColorHam_apply_oneHotEncodeMulti]

/-- Exact 2-locality of `oneHotMaxKColorHam k G` whenever `1 ≤ k` and `G` has at least one edge
(Sec. 4.2.1, line 1043; Table 1, One-Hot column: Cost Hamiltonian 2-local). -/
theorem hasExactQubitLocality_oneHotMaxKColorHam {V : Type*} [Fintype V] [DecidableEq V]
    {k : ℕ} (hk : 1 ≤ k) (G : SimpleGraph V) [DecidableRel G.Adj] (hE : G.edgeFinset.Nonempty) :
    HasExactQubitLocality 2 (oneHotMaxKColorHam k G) := by
  have hloc : IsLocalQubitOp 2 (oneHotMaxKColorHam k G) := by
    rw [oneHotMaxKColorHam]
    refine isLocalQubitOp_sub (isLocalQubitOp_smul _ (isLocalQubitOp_one 2))
      (isLocalQubitOp_smul _ (isLocalQubitOp_sum _ _ fun e _ ↦ ?_))
    induction e using Sym2.ind with
    | _ u v =>
      simp only [oneHotEdgeTerm, Sym2.lift_mk]
      exact isLocalQubitOp_sum _ _ fun j _ ↦ isLocalQubitOp_singleQubitZ_mul (u, j) (v, j)
  rw [hasExactQubitLocality_iff]
  refine ⟨hloc, ?_⟩
  obtain ⟨e₀, he₀⟩ := hE
  induction e₀ using Sym2.ind with
  | _ u₀ v₀ =>
    have huv₀ : u₀ ≠ v₀ := G.ne_of_adj (G.mem_edgeFinset.mp he₀)
    let j₀ : Fin k := ⟨0, by omega⟩
    let b₀ : V × Fin k → Bool := fun p ↦ decide (p = (u₀, j₀) ∨ p = (v₀, j₀))
    have hb0_ne : b₀ ≠ 0 := by
      intro h
      have := congrFun h (u₀, j₀)
      simp [b₀] at this
    refine ⟨0, b₀, ?_, ?_⟩
    · have hpair_mask : ∀ (u v : V) (j : Fin k), u ≠ v →
          singleQubitZ (u, j) * singleQubitZ (v, j) =
            pauliZPow (fun p : V × Fin k ↦ decide (p = (u, j) ∨ p = (v, j))) := by
        intro u v j huv
        rw [singleQubitZ_eq_pauliZPow, singleQubitZ_eq_pauliZPow, pauliZPow_mul]
        congr 1
        ext ⟨w, i⟩
        change xor (decide ((w, i) = (u, j))) (decide ((w, i) = (v, j))) =
          decide ((w, i) = (u, j) ∨ (w, i) = (v, j))
        by_cases h1 : (w, i) = (u, j)
        · have h2 : (w, i) ≠ (v, j) := fun h ↦ huv (Prod.mk.inj (h1.symm.trans h)).1
          rw [decide_eq_true h1, decide_eq_false h2]
          simp [h1]
        · by_cases h2 : (w, i) = (v, j)
          · rw [decide_eq_false h1, decide_eq_true h2]
            simp [h2]
          · rw [decide_eq_false h1, decide_eq_false h2]
            simp [h1, h2]
      have heval : ∀ e ∈ G.edgeFinset,
          pauliCoeff (oneHotEdgeTerm k e) 0 b₀ = if e = s(u₀, v₀) then (1 : ℂ) else 0 := by
        intro e he
        induction e using Sym2.ind with
        | _ u v =>
          have huv : u ≠ v := G.ne_of_adj (G.mem_edgeFinset.mp he)
          simp only [oneHotEdgeTerm, Sym2.lift_mk, pauliCoeff_sum]
          have hpt : ∀ j : Fin k,
              pauliCoeff (singleQubitZ (u, j) * singleQubitZ (v, j)) 0 b₀ =
                if s(u, v) = s(u₀, v₀) ∧ j = j₀ then (1 : ℂ) else 0 := by
            intro j
            rw [hpair_mask u v j huv, pauliCoeff_pauliZPow]
            simp only [true_and]
            have hiff :
                b₀ = (fun p : V × Fin k ↦ decide (p = (u, j) ∨ p = (v, j))) ↔
                  s(u, v) = s(u₀, v₀) ∧ j = j₀ := by
              constructor
              · intro h
                have hu0 : (u₀, j₀) = (u, j) ∨ (u₀, j₀) = (v, j) := by
                  have := congrFun h (u₀, j₀)
                  simpa [b₀] using this
                have hv0 : (v₀, j₀) = (u, j) ∨ (v₀, j₀) = (v, j) := by
                  have := congrFun h (v₀, j₀)
                  simpa [b₀] using this
                rcases hu0 with h1 | h1 <;> rcases hv0 with h2 | h2
                · exact absurd ((Prod.mk.inj h1).1.trans (Prod.mk.inj h2).1.symm) huv₀
                · refine ⟨?_, (Prod.mk.inj h1).2.symm⟩
                  rw [← (Prod.mk.inj h1).1, ← (Prod.mk.inj h2).1]
                · refine ⟨?_, (Prod.mk.inj h1).2.symm⟩
                  rw [← (Prod.mk.inj h1).1, ← (Prod.mk.inj h2).1, Sym2.eq_swap]
                · exact absurd ((Prod.mk.inj h1).1.trans (Prod.mk.inj h2).1.symm) huv₀
              · rintro ⟨hse, rfl⟩
                ext ⟨w, i⟩
                rcases Sym2.eq_iff.mp hse with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · rfl
                · simp [b₀, or_comm]
            by_cases hc : s(u, v) = s(u₀, v₀) ∧ j = j₀
            · have h1 := hiff.mpr hc
              simp only [hc, h1, and_self, ↓reduceIte]
            · have h1 : b₀ ≠ fun p : V × Fin k ↦ decide (p = (u, j) ∨ p = (v, j)) :=
                fun h ↦ hc (hiff.mp h)
              simp only [hc, h1, ↓reduceIte]
          rw [Finset.sum_congr rfl fun j _ ↦ hpt j]
          by_cases hse : s(u, v) = s(u₀, v₀)
          · simp [hse]
          · simp [hse]
      rw [oneHotMaxKColorHam, pauliCoeff_sub, pauliCoeff_smul, pauliCoeff_smul, pauliCoeff_one,
        pauliCoeff_sum, Finset.sum_congr rfl heval, Finset.sum_ite_eq']
      simp only [hb0_ne, he₀, and_false, ↓reduceIte, mul_zero, zero_sub, neg_ne_zero]
      norm_num
    · rw [pauliWeight_zero_left, Cslib.BitString.weight]
      have hf : (Finset.univ.filter fun p : V × Fin k ↦ b₀ p = true) = {(u₀, j₀), (v₀, j₀)} := by
        ext p
        simp [b₀]
      rw [hf, Finset.card_pair]
      intro h
      exact huv₀ (Prod.mk.inj h).1

/-- Pairwise XY mixer term `X_i X_j + Y_i Y_j` acting on qubits `i, j` (Sec. 4.2.1, line 1051). -/
noncomputable def xyPairOp {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) :
    Matrix (ι → Bool) (ι → Bool) ℂ :=
  singleQubitX i * singleQubitX j + singleQubitY i * singleQubitY j

private lemma singleQubitY_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) (x y : ι → Bool) :
    singleQubitY i x y =
      if y = x + (fun k ↦ decide (k = i)) then Complex.I * (signVal (y i) : ℂ) else 0 := by
  rw [singleQubitY_eq_smul_pauliString, Matrix.smul_apply, smul_eq_mul, pauliString,
    Matrix.mul_apply]
  have hterm : ∀ z : ι → Bool,
      pauliXPow (fun k ↦ decide (k = i)) x z * pauliZPow (fun k ↦ decide (k = i)) z y =
        if z = y ∧ y = x + (fun k ↦ decide (k = i)) then (signVal (y i) : ℂ) else 0 := by
    intro z
    rw [pauliXPow_apply, pauliZPow_apply, dotProduct_indicator_left']
    by_cases hzy : z = y
    · subst hzy
      by_cases hy : z = x + (fun k ↦ decide (k = i)) <;> simp [hy]
    · simp [hzy]
  rw [Finset.sum_congr rfl fun z _ ↦ hterm z]
  by_cases hy : y = x + (fun k ↦ decide (k = i))
  · simp [hy]
  · simp [hy]

private lemma singleQubitX_singleQubitY_anticomm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) :
    singleQubitX i * singleQubitY i = -(singleQubitY i * singleQubitX i) := by
  let e : ι → Bool := fun k ↦ decide (k = i)
  have hdot : e ⬝ᵥ e = true := by
    simpa [e] using dotProduct_indicator_left' i e
  have hzx : pauliZPow e * pauliXPow e = -(pauliXPow e * pauliZPow e) := by
    rw [pauliZPow_mul_pauliXPow, hdot, signVal_true]
    simp
  rw [singleQubitX_eq_pauliXPow, singleQubitY_eq_smul_pauliString, pauliString]
  change pauliXPow e * (Complex.I • (pauliXPow e * pauliZPow e)) =
    -((Complex.I • (pauliXPow e * pauliZPow e)) * pauliXPow e)
  rw [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, pauliXPow_mul_self, Matrix.one_mul,
    Matrix.mul_assoc, hzx, Matrix.mul_neg, ← Matrix.mul_assoc, pauliXPow_mul_self, Matrix.one_mul,
    smul_neg, neg_neg]

private lemma singleQubitX_singleQubitY_comm_of_ne {ι : Type*} [Fintype ι] [DecidableEq ι]
    {i j : ι} (hij : i ≠ j) :
    Commute (singleQubitX i) (singleQubitY j) := by
  let ei : ι → Bool := fun k ↦ decide (k = i)
  let ej : ι → Bool := fun k ↦ decide (k = j)
  have hdot : ei ⬝ᵥ ej = false := by
    simpa [ei, ej, hij] using dotProduct_indicator_left' i ej
  have hzx : pauliZPow ej * pauliXPow ei = pauliXPow ei * pauliZPow ej := by
    rw [pauliZPow_mul_pauliXPow, hdot, signVal_false]
    simp
  rw [Commute, SemiconjBy, singleQubitX_eq_pauliXPow, singleQubitY_eq_smul_pauliString,
    pauliString]
  change pauliXPow ei * (Complex.I • (pauliXPow ej * pauliZPow ej)) =
    (Complex.I • (pauliXPow ej * pauliZPow ej)) * pauliXPow ei
  rw [Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  calc
    pauliXPow ei * (pauliXPow ej * pauliZPow ej)
        = (pauliXPow ei * pauliXPow ej) * pauliZPow ej := by simp [Matrix.mul_assoc]
    _ = (pauliXPow ej * pauliXPow ei) * pauliZPow ej := by
          rw [pauliXPow_mul, pauliXPow_mul, add_comm]
    _ = pauliXPow ej * (pauliXPow ei * pauliZPow ej) := by simp [Matrix.mul_assoc]
    _ = pauliXPow ej * (pauliZPow ej * pauliXPow ei) := by rw [hzx]
    _ = pauliXPow ej * pauliZPow ej * pauliXPow ei := by simp [Matrix.mul_assoc]

private lemma singleQubitY_commute {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) :
    Commute (singleQubitY i) (singleQubitY j) := by
  by_cases hij : i = j
  · subst hij; exact Commute.refl _
  · let ei : ι → Bool := fun k ↦ decide (k = i)
    let ej : ι → Bool := fun k ↦ decide (k = j)
    have hdot1 : ej ⬝ᵥ ei = false := by
      simpa [ei, ej, Ne.symm hij] using dotProduct_indicator_left' j ei
    have hdot2 : ei ⬝ᵥ ej = false := by
      simpa [ei, ej, hij] using dotProduct_indicator_left' i ej
    have hzx1 : pauliZPow ei * pauliXPow ej = pauliXPow ej * pauliZPow ei := by
      rw [pauliZPow_mul_pauliXPow, hdot1, signVal_false]; simp
    have hzx2 : pauliZPow ej * pauliXPow ei = pauliXPow ei * pauliZPow ej := by
      rw [pauliZPow_mul_pauliXPow, hdot2, signVal_false]; simp
    rw [Commute, SemiconjBy, singleQubitY_eq_smul_pauliString, singleQubitY_eq_smul_pauliString,
      pauliString, pauliString]
    change (Complex.I • (pauliXPow ei * pauliZPow ei)) *
        (Complex.I • (pauliXPow ej * pauliZPow ej)) =
      (Complex.I • (pauliXPow ej * pauliZPow ej)) *
        (Complex.I • (pauliXPow ei * pauliZPow ei))
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul]
    congr 2
    calc
      pauliXPow ei * pauliZPow ei * (pauliXPow ej * pauliZPow ej)
          = pauliXPow ei * (pauliZPow ei * pauliXPow ej) * pauliZPow ej := by
              simp [Matrix.mul_assoc]
      _ = (pauliXPow ei * pauliXPow ej) * (pauliZPow ei * pauliZPow ej) := by
            rw [hzx1]; simp [Matrix.mul_assoc]
      _ = (pauliXPow ej * pauliXPow ei) * (pauliZPow ej * pauliZPow ei) := by
            rw [pauliXPow_mul, pauliXPow_mul, add_comm ei ej,
              pauliZPow_mul, pauliZPow_mul, add_comm ei ej]
      _ = pauliXPow ej * (pauliXPow ei * pauliZPow ej) * pauliZPow ei := by
            simp [Matrix.mul_assoc]
      _ = pauliXPow ej * (pauliZPow ej * pauliXPow ei) * pauliZPow ei := by rw [hzx2]
      _ = pauliXPow ej * pauliZPow ej * (pauliXPow ei * pauliZPow ei) := by
            simp [Matrix.mul_assoc]

/-- Commutativity of `X_i X_j` and `Y_i Y_j` for distinct sites `i ≠ j` (Sec. 4.2.1, line 1051). -/
theorem commute_XX_YY {ι : Type*} [Fintype ι] [DecidableEq ι] {i j : ι} (hij : i ≠ j) :
    Commute (singleQubitX i * singleQubitX j) (singleQubitY i * singleQubitY j) := by
  rw [Commute, SemiconjBy]
  have hc1 : singleQubitX j * singleQubitY i = singleQubitY i * singleQubitX j :=
    (singleQubitX_singleQubitY_comm_of_ne hij.symm).eq
  have hc2 : singleQubitX i * singleQubitY j = singleQubitY j * singleQubitX i :=
    (singleQubitX_singleQubitY_comm_of_ne hij).eq
  calc
    singleQubitX i * singleQubitX j * (singleQubitY i * singleQubitY j)
        = singleQubitX i * (singleQubitX j * singleQubitY i) * singleQubitY j := by
            simp [Matrix.mul_assoc]
    _ = (singleQubitX i * singleQubitY i) * (singleQubitX j * singleQubitY j) := by
          rw [hc1]; simp [Matrix.mul_assoc]
    _ = (-(singleQubitY i * singleQubitX i)) * (-(singleQubitY j * singleQubitX j)) := by
          rw [singleQubitX_singleQubitY_anticomm i, singleQubitX_singleQubitY_anticomm j]
    _ = singleQubitY i * (singleQubitX i * singleQubitY j) * singleQubitX j := by
          simp [Matrix.mul_assoc]
    _ = singleQubitY i * (singleQubitY j * singleQubitX i) * singleQubitX j := by rw [hc2]
    _ = singleQubitY i * singleQubitY j * (singleQubitX i * singleQubitX j) := by
          simp [Matrix.mul_assoc]

/-- Exact exponential factorization of the XY pair mixer unitary (Sec. 4.2.1, line 1051):
`exp(-i β (X_i X_j + Y_i Y_j)) = exp(-i β X_i X_j) exp(-i β Y_i Y_j)` for `i ≠ j`. -/
theorem exp_xyPairOp_eq_mul {ι : Type*} [Fintype ι] [DecidableEq ι] {i j : ι} (hij : i ≠ j)
    (β : ℂ) :
    NormedSpace.exp ((-Complex.I * β) • xyPairOp i j) =
      NormedSpace.exp ((-Complex.I * β) • (singleQubitX i * singleQubitX j)) *
        NormedSpace.exp ((-Complex.I * β) • (singleQubitY i * singleQubitY j)) := by
  rw [xyPairOp, smul_add]
  exact Matrix.exp_add_of_commute _ _
    (((commute_XX_YY hij).smul_left (-Complex.I * β)).smul_right (-Complex.I * β))

/-- `xyPairOp i j` is Hermitian. -/
theorem xyPairOp_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) :
    (xyPairOp i j).IsHermitian := by
  rw [xyPairOp, Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, (singleQubitX_isHermitian i).eq, (singleQubitX_isHermitian j).eq,
    (singleQubitY_isHermitian i).eq, (singleQubitY_isHermitian j).eq,
    (singleQubitX_commute j i).eq, (singleQubitY_commute j i).eq]

/-- Exact entrywise evaluation of `xyPairOp i j` for `i ≠ j`: swaps bits `i` and `j` with
amplitude `2` whenever `x i ≠ x j`, and vanishes otherwise. -/
theorem xyPairOp_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {i j : ι} (hij : i ≠ j)
    (x y : ι → Bool) :
    xyPairOp i j x y =
      if y = x + (fun k ↦ decide (k = i)) + (fun k ↦ decide (k = j)) ∧ x i ≠ x j then
        (2 : ℂ)
      else 0 := by
  let ei : ι → Bool := fun k ↦ decide (k = i)
  let ej : ι → Bool := fun k ↦ decide (k = j)
  have hXX : (singleQubitX i * singleQubitX j) x y = if y = x + ei + ej then (1 : ℂ) else 0 := by
    rw [singleQubitX_eq_pauliXPow, singleQubitX_eq_pauliXPow, pauliXPow_mul, pauliXPow_apply,
      add_assoc]
  have hYY : (singleQubitY i * singleQubitY j) x y =
      if y = x + ei + ej then -((signVal (x i) : ℂ) * (signVal (x j) : ℂ)) else 0 := by
    rw [Matrix.mul_apply]
    have hterm : ∀ z : ι → Bool,
        singleQubitY i x z * singleQubitY j z y =
          if z = x + ei ∧ y = x + ei + ej then
            -((signVal (x i) : ℂ) * (signVal (x j) : ℂ))
          else 0 := by
      intro z
      rw [singleQubitY_apply, singleQubitY_apply]
      change (if z = x + ei then Complex.I * (signVal (z i) : ℂ) else 0) *
          (if y = z + ej then Complex.I * (signVal (y j) : ℂ) else 0) = _
      by_cases h1 : z = x + ei
      · subst h1
        by_cases h2 : y = x + ei + ej
        · subst h2
          simp only [↓reduceIte, and_self]
          have hzi : (x + ei) i = !x i := by
            change xor (x i) (decide (i = i)) = !x i
            simp only [decide_true]
            cases x i <;> decide
          have hyj : (x + ei + ej) j = !x j := by
            change xor (xor (x j) (decide (j = i))) (decide (j = j)) = !x j
            simp only [hij.symm, decide_false, decide_true]
            cases x j <;> decide
          rw [hzi, hyj]
          have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
          have hs : ∀ b : Bool, (signVal (!b) : ℂ) = -(signVal b : ℂ) := by
            intro b; cases b <;> simp [Cslib.BitString.signVal]
          rw [hs (x i), hs (x j)]
          calc
            Complex.I * -(signVal (x i) : ℂ) * (Complex.I * -(signVal (x j) : ℂ))
                = (Complex.I * Complex.I) * ((signVal (x i) : ℂ) * (signVal (x j) : ℂ)) := by ring
            _ = -((signVal (x i) : ℂ) * (signVal (x j) : ℂ)) := by rw [hI]; ring
        · simp [h2]
      · simp [h1]
    rw [Finset.sum_congr rfl fun z _ ↦ hterm z]
    by_cases hy : y = x + ei + ej
    · simp [hy]
    · simp [hy]
  rw [xyPairOp, Matrix.add_apply, hXX, hYY]
  change (if y = x + ei + ej then (1 : ℂ) else 0) +
      (if y = x + ei + ej then -((signVal (x i) : ℂ) * (signVal (x j) : ℂ)) else 0) =
    if y = x + ei + ej ∧ x i ≠ x j then (2 : ℂ) else 0
  by_cases hy : y = x + ei + ej
  · simp only [hy, true_and, ↓reduceIte]
    cases hxi : x i <;> cases hxj : x j <;> simp [Cslib.BitString.signVal] <;> norm_num
  · simp [hy]

/-- `xyPairOp i j` strictly preserves Hamming weight for `i ≠ j` (Sec. 4.2.1, line 1052). -/
theorem xyPairOp_preserves_weight {ι : Type*} [Fintype ι] [DecidableEq ι] {i j : ι}
    (hij : i ≠ j) {x y : ι → Bool} (hne : xyPairOp i j x y ≠ 0) :
    weight x = weight y := by
  rw [xyPairOp_apply hij] at hne
  have hcond : y = x + (fun k ↦ decide (k = i)) + (fun k ↦ decide (k = j)) ∧ x i ≠ x j := by
    by_contra h
    exact hne (by simp [h])
  rcases hcond with ⟨rfl, hdiff⟩
  have hsw : x + (fun k ↦ decide (k = i)) + (fun k ↦ decide (k = j)) = x ∘ Equiv.swap i j := by
    ext k
    change xor (xor (x k) (decide (k = i))) (decide (k = j)) = x (Equiv.swap i j k)
    by_cases hki : k = i
    · subst hki
      simp only [decide_true, hij, decide_false, Equiv.swap_apply_left]
      cases h1 : x k <;> cases h2 : x j <;> simp_all
    · by_cases hkj : k = j
      · subst hkj
        simp only [hki, decide_false, decide_true, Equiv.swap_apply_right]
        cases h1 : x i <;> cases h2 : x k <;> simp_all
      · simp [hki, hkj, Equiv.swap_apply_of_ne_of_ne hki hkj]
  rw [hsw, Cslib.BitString.weight_comp_equiv]

/-- Exact Pauli-basis expansion of `xyPairOp i j` for `i ≠ j`. -/
theorem xyPairOp_eq_pauliString_sub {ι : Type*} [Fintype ι] [DecidableEq ι] {i j : ι}
    (hij : i ≠ j) :
    xyPairOp i j =
      pauliString (fun k ↦ decide (k = i ∨ k = j)) 0 -
        pauliString (fun k ↦ decide (k = i ∨ k = j)) (fun k ↦ decide (k = i ∨ k = j)) := by
  let ei : ι → Bool := fun k ↦ decide (k = i)
  let ej : ι → Bool := fun k ↦ decide (k = j)
  let eij : ι → Bool := fun k ↦ decide (k = i ∨ k = j)
  have headd : ei + ej = eij := by
    ext k
    change xor (decide (k = i)) (decide (k = j)) = decide (k = i ∨ k = j)
    by_cases h1 : k = i
    · subst h1
      rw [decide_eq_true rfl, decide_eq_false hij]
      simp
    · by_cases h2 : k = j
      · subst h2
        rw [decide_eq_false h1, decide_eq_true rfl]
        simp
      · rw [decide_eq_false h1, decide_eq_false h2]
        simp [h1, h2]
  have hdot : ej ⬝ᵥ ei = false := by
    simpa [ei, ej, hij.symm] using dotProduct_indicator_left' j ei
  have hzx : pauliZPow ei * pauliXPow ej = pauliXPow ej * pauliZPow ei := by
    rw [pauliZPow_mul_pauliXPow, hdot, signVal_false]; simp
  have hXX : singleQubitX i * singleQubitX j = pauliString eij 0 := by
    rw [singleQubitX_eq_pauliXPow, singleQubitX_eq_pauliXPow, pauliXPow_mul, headd, pauliString,
      pauliZPow_zero, Matrix.mul_one]
  have hYY : singleQubitY i * singleQubitY j = -pauliString eij eij := by
    rw [singleQubitY_eq_smul_pauliString, singleQubitY_eq_smul_pauliString, pauliString,
      pauliString, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I]
    change (-1 : ℂ) • (pauliXPow ei * pauliZPow ei * (pauliXPow ej * pauliZPow ej)) =
      -(pauliXPow eij * pauliZPow eij)
    rw [neg_one_smul]
    congr 1
    calc
      pauliXPow ei * pauliZPow ei * (pauliXPow ej * pauliZPow ej)
          = pauliXPow ei * (pauliZPow ei * pauliXPow ej) * pauliZPow ej := by
              simp [Matrix.mul_assoc]
      _ = (pauliXPow ei * pauliXPow ej) * (pauliZPow ei * pauliZPow ej) := by
            rw [hzx]; simp [Matrix.mul_assoc]
      _ = pauliXPow eij * pauliZPow eij := by
            rw [pauliXPow_mul, pauliZPow_mul, headd]
  rw [xyPairOp, hXX, hYY, sub_eq_add_neg]

/-- Exact 2-locality of `xyPairOp i j` for `i ≠ j` (Sec. 4.2.1; Table 1, One-Hot mixer). -/
theorem hasExactQubitLocality_xyPairOp {ι : Type*} [Fintype ι] [DecidableEq ι] {i j : ι}
    (hij : i ≠ j) :
    HasExactQubitLocality 2 (xyPairOp i j) := by
  let eij : ι → Bool := fun k ↦ decide (k = i ∨ k = j)
  have hw_eij0 : pauliWeight eij 0 = 2 := by
    rw [pauliWeight_zero_right, Cslib.BitString.weight]
    have hf : (Finset.univ.filter fun k : ι ↦ eij k = true) = {i, j} := by
      ext k; simp [eij]
    rw [hf, Finset.card_pair hij]
  have hw_eij : pauliWeight eij eij = 2 := by
    have hf : (Finset.univ.filter fun k : ι ↦ (eij k || eij k) = true) = {i, j} := by
      ext k; simp [eij]
    rw [pauliWeight_eq_card_filter, hf, Finset.card_pair hij]
  rw [hasExactQubitLocality_iff]
  refine ⟨?_, eij, 0, ?_, hw_eij0⟩
  · rw [xyPairOp_eq_pauliString_sub hij]
    exact isLocalQubitOp_sub (isLocalQubitOp_pauliString _ _ hw_eij0.le)
      (isLocalQubitOp_pauliString _ _ hw_eij.le)
  · rw [xyPairOp_eq_pauliString_sub hij, pauliCoeff_sub, pauliCoeff_pauliString,
      pauliCoeff_pauliString]
    have hne : (0 : ι → Bool) ≠ eij := by
      intro h
      have := congrFun h i
      simp [eij, Bool.zero_eq_false] at this
    change (if eij = eij ∧ (0 : ι → Bool) = 0 then (1 : ℂ) else 0) -
        (if eij = eij ∧ (0 : ι → Bool) = eij then (1 : ℂ) else 0) ≠ 0
    simp only [hne, and_false, and_self, ↓reduceIte, sub_zero]
    norm_num

/-- Multi-vertex one-hot XY mixer over an arbitrary intra-vertex pair topology
`S : Finset (Fin k × Fin k)` (covering ring, complete, and general topologies `S(a)` in
Sec. 4.2.1, line 1052). -/
noncomputable def oneHotTopologyMixer (V : Type*) [Fintype V] [DecidableEq V] (k : ℕ)
    (S : Finset (Fin k × Fin k)) :
    Matrix (V × Fin k → Bool) (V × Fin k → Bool) ℂ :=
  ∑ v : V, ∑ p ∈ S, xyPairOp (v, p.1) (v, p.2)

/-- Complete-graph intra-vertex one-hot XY mixer `∑_v ∑_{a < b} (X_{v,a} X_{v,b} + Y_{v,a} Y_{v,b})`
(Sec. 4.2.1, line 1052). -/
noncomputable def oneHotCompleteMixer (V : Type*) [Fintype V] [DecidableEq V] (k : ℕ) :
    Matrix (V × Fin k → Bool) (V × Fin k → Bool) ℂ :=
  oneHotTopologyMixer V k (Finset.univ.filter fun p : Fin k × Fin k ↦ p.1 < p.2)

/-- `oneHotTopologyMixer V k S` is Hermitian. -/
theorem oneHotTopologyMixer_isHermitian {V : Type*} [Fintype V] [DecidableEq V] (k : ℕ)
    (S : Finset (Fin k × Fin k)) :
    (oneHotTopologyMixer V k S).IsHermitian := by
  rw [oneHotTopologyMixer, Matrix.IsHermitian, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  exact (xyPairOp_isHermitian (v, p.1) (v, p.2)).eq

/-- `oneHotTopologyMixer V k S` preserves the per-vertex Hamming weight of every vertex, hence
strictly preserves `IsOneHotValid k` (Sec. 4.2.1, line 1052). -/
theorem oneHotTopologyMixer_preserves_valid {V : Type*} [Fintype V] [DecidableEq V] (k : ℕ)
    {S : Finset (Fin k × Fin k)} (hS : ∀ p ∈ S, p.1 ≠ p.2)
    {x y : V × Fin k → Bool} (hne : oneHotTopologyMixer V k S x y ≠ 0) :
    IsOneHotValid k x ↔ IsOneHotValid k y := by
  rw [oneHotTopologyMixer, Matrix.sum_apply] at hne
  obtain ⟨v₀, _, hv₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  rw [Matrix.sum_apply] at hv₀
  obtain ⟨p, hp, hxy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv₀
  have hpne : (v₀, p.1) ≠ (v₀, p.2) := fun h ↦ hS p hp (Prod.mk.inj h).2
  rw [xyPairOp_apply hpne] at hxy
  have hcond :
      y = x + (fun q : V × Fin k ↦ decide (q = (v₀, p.1))) +
        (fun q : V × Fin k ↦ decide (q = (v₀, p.2))) ∧ x (v₀, p.1) ≠ x (v₀, p.2) := by
    by_contra h
    exact hxy (by simp [h])
  rcases hcond with ⟨rfl, hdiff⟩
  have hwt : ∀ v : V,
      weight (fun j : Fin k ↦ x (v, j)) =
        weight (fun j : Fin k ↦
          (x + (fun q : V × Fin k ↦ decide (q = (v₀, p.1))) +
            (fun q : V × Fin k ↦ decide (q = (v₀, p.2)))) (v, j)) := by
    intro v
    by_cases hv : v = v₀
    · subst hv
      have hsw :
          (fun j : Fin k ↦
            (x + (fun q : V × Fin k ↦ decide (q = (v, p.1))) +
              (fun q : V × Fin k ↦ decide (q = (v, p.2)))) (v, j)) =
          (fun j : Fin k ↦ x (v, j)) ∘ Equiv.swap p.1 p.2 := by
        ext j
        change xor (xor (x (v, j)) (decide ((v, j) = (v, p.1)))) (decide ((v, j) = (v, p.2))) =
          x (v, Equiv.swap p.1 p.2 j)
        by_cases h1 : j = p.1
        · subst h1
          have h12 : p.1 ≠ p.2 := hS p hp
          simp only [decide_true, Prod.mk.injEq, true_and, h12, decide_false, Equiv.swap_apply_left]
          cases hx1 : x (v, p.1) <;> cases hx2 : x (v, p.2) <;> simp_all
        · by_cases h2 : j = p.2
          · subst h2
            simp only [Prod.mk.injEq, true_and, h1, decide_false, decide_true,
              Equiv.swap_apply_right]
            cases hx1 : x (v, p.1) <;> cases hx2 : x (v, p.2) <;> simp_all
          · simp [h1, h2, Equiv.swap_apply_of_ne_of_ne h1 h2]
      rw [hsw, Cslib.BitString.weight_comp_equiv]
    · congr 1
      ext j
      change x (v, j) =
        xor (xor (x (v, j)) (decide ((v, j) = (v₀, p.1)))) (decide ((v, j) = (v₀, p.2)))
      simp [hv]
  simp only [IsOneHotValid, IsOneHotCodeword, hwt]

/-- The unitary exponential `exp(-i β B_XY)` of any intra-vertex XY mixer strictly preserves the
valid one-hot subspace: transition amplitudes between valid and invalid strings vanish identically
(Sec. 4.2.1, line 1052). -/
theorem exp_oneHotTopologyMixer_preserves_valid {V : Type*} [Fintype V] [DecidableEq V] (k : ℕ)
    {S : Finset (Fin k × Fin k)} (hS : ∀ p ∈ S, p.1 ≠ p.2) (β : ℂ)
    {x y : V × Fin k → Bool} (hxy : ¬ (IsOneHotValid k x ↔ IsOneHotValid k y)) :
    NormedSpace.exp ((-Complex.I * β) • oneHotTopologyMixer V k S) x y = 0 :=
  exp_preserves_pred (IsOneHotValid k) (oneHotTopologyMixer V k S)
    (fun _ _ h ↦ oneHotTopologyMixer_preserves_valid k hS h) (-Complex.I * β) x y hxy

/-- Exact 2-locality of `oneHotCompleteMixer V k` for `2 ≤ k` and nonempty `V`
(Table 1, One-Hot column: Mixing Operator 2-local). -/
theorem hasExactQubitLocality_oneHotCompleteMixer (V : Type*) [Fintype V] [DecidableEq V]
    [Nonempty V] {k : ℕ} (hk : 2 ≤ k) :
    HasExactQubitLocality 2 (oneHotCompleteMixer V k) := by
  let S : Finset (Fin k × Fin k) := Finset.univ.filter fun p : Fin k × Fin k ↦ p.1 < p.2
  have hloc : IsLocalQubitOp 2 (oneHotCompleteMixer V k) := by
    rw [oneHotCompleteMixer, oneHotTopologyMixer]
    refine isLocalQubitOp_sum _ _ fun v _ ↦ isLocalQubitOp_sum _ _ fun p hp ↦ ?_
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    have hne : (v, p.1) ≠ (v, p.2) := fun h ↦ (ne_of_lt hlt) (Prod.mk.inj h).2
    exact (hasExactQubitLocality_iff.mp (hasExactQubitLocality_xyPairOp hne)).1
  rw [hasExactQubitLocality_iff]
  refine ⟨hloc, ?_⟩
  let v₀ : V := Classical.arbitrary V
  let j₀ : Fin k := ⟨0, by omega⟩
  let j₁ : Fin k := ⟨1, by omega⟩
  have hj01 : j₀ < j₁ := Fin.mk_lt_mk.mpr Nat.zero_lt_one
  let a₀ : V × Fin k → Bool := fun q ↦ decide (q = (v₀, j₀) ∨ q = (v₀, j₁))
  refine ⟨a₀, 0, ?_, ?_⟩
  · have hpair : ∀ (v : V) (p : Fin k × Fin k), p ∈ S →
        pauliCoeff (xyPairOp (v, p.1) (v, p.2)) a₀ 0 =
          if v = v₀ ∧ p = (j₀, j₁) then (1 : ℂ) else 0 := by
      intro v p hp
      have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      have hne : (v, p.1) ≠ (v, p.2) := fun h ↦ (ne_of_lt hlt) (Prod.mk.inj h).2
      rw [xyPairOp_eq_pauliString_sub hne, pauliCoeff_sub, pauliCoeff_pauliString,
        pauliCoeff_pauliString]
      have hne0 : (0 : V × Fin k → Bool) ≠ fun q ↦ decide (q = (v, p.1) ∨ q = (v, p.2)) := by
        intro h
        have := congrFun h (v, p.1)
        simp [Bool.zero_eq_false] at this
      simp only [hne0, and_false, ↓reduceIte, sub_zero, and_true]
      have hiff :
          a₀ = (fun q : V × Fin k ↦ decide (q = (v, p.1) ∨ q = (v, p.2))) ↔
            v = v₀ ∧ p = (j₀, j₁) := by
        constructor
        · intro h
          have h1 : (v₀, j₀) = (v, p.1) ∨ (v₀, j₀) = (v, p.2) := by
            have := congrFun h (v₀, j₀); simpa [a₀] using this
          have h2 : (v₀, j₁) = (v, p.1) ∨ (v₀, j₁) = (v, p.2) := by
            have := congrFun h (v₀, j₁); simpa [a₀] using this
          rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
          · exact absurd ((Prod.mk.inj h1).2.trans (Prod.mk.inj h2).2.symm) (ne_of_lt hj01)
          · refine ⟨(Prod.mk.inj h1).1.symm,
              Prod.ext (Prod.mk.inj h1).2.symm (Prod.mk.inj h2).2.symm⟩
          · have hgt : p.2 < p.1 := by
              rw [← (Prod.mk.inj h1).2, ← (Prod.mk.inj h2).2]; exact hj01
            exact absurd hlt (not_lt_of_gt hgt)
          · exact absurd ((Prod.mk.inj h1).2.trans (Prod.mk.inj h2).2.symm) (ne_of_lt hj01)
        · rintro ⟨rfl, rfl⟩; rfl
      by_cases hc : v = v₀ ∧ p = (j₀, j₁)
      · have h1 := hiff.mpr hc
        simp only [hc, h1, and_self, ↓reduceIte]
      · have h1 : a₀ ≠ fun q : V × Fin k ↦ decide (q = (v, p.1) ∨ q = (v, p.2)) :=
          fun h ↦ hc (hiff.mp h)
        simp only [hc, h1, ↓reduceIte]
    rw [oneHotCompleteMixer, oneHotTopologyMixer, pauliCoeff_sum]
    have hinner : ∀ v : V,
        pauliCoeff (∑ p ∈ S, xyPairOp (v, p.1) (v, p.2)) a₀ 0 =
          if v = v₀ then (1 : ℂ) else 0 := by
      intro v
      rw [pauliCoeff_sum, Finset.sum_congr rfl fun p hp ↦ hpair v p hp]
      by_cases hv : v = v₀
      · subst hv
        have hmem : (j₀, j₁) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj01⟩
        simp [hmem]
      · simp [hv]
    rw [Finset.sum_congr rfl fun v _ ↦ hinner v]
    simp
  · rw [pauliWeight_zero_right, Cslib.BitString.weight]
    have hf : (Finset.univ.filter fun q : V × Fin k ↦ a₀ q = true) = {(v₀, j₀), (v₀, j₁)} := by
      ext q; simp [a₀]
    rw [hf, Finset.card_pair]
    intro h
    exact (ne_of_lt hj01) (Prod.mk.inj h).2

end OneHotEncoding

end Papers.arxiv_2606_28234

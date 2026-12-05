module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aniruddha Biswas, Jihun Hwang, Hemanta K.
   Maji, Ilya D. Shkredov, Xiuyu Ye, "Energy Estimation of the Hamming Slice and its
   Applications", arXiv:2609.08056 (v1), https://arxiv.org/abs/2609.08056. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2609_08056.Defs

/-!
# Carry Automata, Cyclic Carry Runs, and Trace Upper Bound on Slice Energy

Section 5 (`gen.tex`, `fig-one-addition.tex`, `fig-two-addition.tex`,
`trace-upper-bound-any-n.tex`) and Section 6 (`energy.tex:27-32`) for `arXiv:2609.08056v1`,
proved under standard Lean axioms.

## Main declarations

* `adderGenMatrix_zero`, `adderGenMatrix_one`, `collisionGenMatrix_eq_kronecker_add`,
  `collisionMatrixFin4_eq_explicit`, `collisionGenMatrix_pow_apply`,
  `coeff_collisionGenMatrix_pow_apply`, `coeff_trace_pow_eq_sum_admissibleCarryPairs`.
* `bitVecVal`, `bitVecWeight`, `bitVecValEquiv`, `weightBitVecs`, `weightVecEquivHammingSlice`,
  `bitComplement`, `bitVecWeight_add_of_bitVecVal_add_eq_modulus`.
* `IsCarryRun`, `isCarryRun_unique`, `existsUnique_isCarryRun`, `bitVecVal_add_carry_eq`,
  `exists_closed_isCarryRun_iff`, `bitVecVal_out_of_closed_isCarryRun`, `IsCollisionTransition`,
  `admissibleCarryPairs`, `multiMonomial`, `diagMonomial`.
* `addEnergy_le_coeff_trace_pow`, `addEnergy_eq_coeff_trace_pow_iff`,
  `addEnergy_eq_coeff_trace_pow_of_two_mul_ne`, `addEnergy_eq_coeff_trace_pow_of_odd`,
  `coeff_baselinePoly_pow`, `energy_sub_two_pow_baseline_bounds`,
  `energy_sub_modulus_baseline_bounds`.

## Source correspondence

* `gen.tex` (`\label{fig:adder-automaton}`,
  `\label{fig:collision-automaton}`, `\label{prop:matrix-B-def}`,
  `\label{prop:trace-upper-bound-any-n}`, `\label{eq:baseline}`), `fig-one-addition.tex`,
  `fig-two-addition.tex` — `adderGenMatrix_zero`, `adderGenMatrix_one`,
  `collisionGenMatrix_eq_kronecker_add`, `collisionMatrixFin4_eq_explicit`,
  `collisionGenMatrix_pow_apply`, `coeff_collisionGenMatrix_pow_apply`,
  `addEnergy_le_coeff_trace_pow`, `addEnergy_eq_coeff_trace_pow_of_two_mul_ne`,
  `addEnergy_eq_coeff_trace_pow_of_odd`, `coeff_baselinePoly_pow`,
  `energy_sub_modulus_baseline_bounds`.
* `trace-upper-bound-any-n.tex` (`\label{eq:local}`,
  `\label{eq:trace-as-sum}`, `\label{eq:aggregate}`, `\label{eq:closure}`) — `IsCarryRun`,
  `isCarryRun_unique`, `existsUnique_isCarryRun`, `bitVecVal_add_carry_eq`,
  `exists_closed_isCarryRun_iff`, `bitVecVal_out_of_closed_isCarryRun`, `admissibleCarryPairs`,
  `coeff_trace_pow_eq_sum_admissibleCarryPairs`,
  `card_admissibleCarryPairs_eq_zero_of_not_modEq`,
  `card_admissibleCarryPairs_eq_one_of_modEq_of_ne_modulus`,
  `eq_modulus_iff_of_modEq_of_bitVecWeight_eq`, `card_admissibleCarryPairs_eq_two_of_eq_modulus`,
  `bitVecWeight_add_of_bitVecVal_add_eq_modulus`, `addEnergy_eq_coeff_trace_pow_iff`.
* `energy.tex` (lines 27--32, 236--249; `\label{eq:B-def}`) —
  `energy_sub_two_pow_baseline_bounds`, `collisionMatrixFin4_eq_explicit`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_08056

/-! ### 1. Explicit `2 × 2` and `4 × 4` generating matrices (Proposition 5.1) -/

/-- Explicit `2 × 2` form of the output-`0` carry-addition matrix `M^{(0)}(u₁, u₂)`. -/
theorem adderGenMatrix_zero {R : Type*} [CommSemiring R] (u₁ u₂ : R) :
    adderGenMatrix 0 u₁ u₂ = Matrix.of ![![1, u₁ * u₂], ![0, u₁ + u₂]] := by
  ext c c'; fin_cases c <;> fin_cases c' <;> simp [Fintype.sum_prod_type, Fin.sum_univ_two]; ring
/-- Explicit `2 × 2` form of the output-`1` carry-addition matrix `M^{(1)}(u₁, u₂)`. -/
theorem adderGenMatrix_one {R : Type*} [CommSemiring R] (u₁ u₂ : R) :
    adderGenMatrix 1 u₁ u₂ = Matrix.of ![![u₁ + u₂, 0], ![1, u₁ * u₂]] := by
  ext c c'; fin_cases c <;> fin_cases c' <;> simp [Fintype.sum_prod_type, Fin.sum_univ_two]; ring
/-- Kronecker-sum decomposition of the collision-in-addition generating matrix `B(u)`. -/
theorem collisionGenMatrix_eq_kronecker_add {R : Type*} [CommSemiring R] (u : Fin 4 → R) :
    collisionGenMatrix u =
      Matrix.kroneckerMap (· * ·)
        (adderGenMatrix 0 (u 0) (u 1)) (adderGenMatrix 0 (u 2) (u 3)) +
      Matrix.kroneckerMap (· * ·)
        (adderGenMatrix 1 (u 0) (u 1)) (adderGenMatrix 1 (u 2) (u 3)) := by
  simp_rw [adderGenMatrix_zero, adderGenMatrix_one]; ext ⟨c, d⟩ ⟨c', d'⟩
  fin_cases c <;> fin_cases d <;> fin_cases c' <;> fin_cases d' <;>
    simp [collisionGenMatrix_apply, Fintype.sum_prod_type, Fin.sum_univ_two] <;> ring
/-- Explicit `4 × 4` matrix form of `collisionMatrixFin4 u` in elementary symmetric variables. -/
theorem collisionMatrixFin4_eq_explicit {R : Type*} [CommSemiring R] (u : Fin 4 → R) :
    let p := u 0 + u 1; let q := u 0 * u 1; let r := u 2 + u 3; let s := u 2 * u 3
    collisionMatrixFin4 u = Matrix.of ![![p * r + 1, s, q, q * s], ![p, p * s + r, 0, q * r],
      ![r, 0, q * r + p, p * s], ![1, s, q, q * s + p * r]] := by
  intro p q r s; ext i j; rw [collisionMatrixFin4_apply, collisionGenMatrix_eq_kronecker_add]
  simp_rw [adderGenMatrix_zero, adderGenMatrix_one, fin2ProdEquivFin4_symm_apply]
  fin_cases i <;> fin_cases j <;> simp [p, q, r, s] <;> ring

/-! ### 2. Binary string valuation, weight, complement, and slice bijection -/

/-- Integer valuation `∑ i : Fin n, a_i * 2^i` of an `n`-bit binary string `a : Fin n → Fin 2`. -/
def bitVecVal {n : ℕ} (a : Fin n → Fin 2) : ℕ := ∑ i : Fin n, (a i).val * 2 ^ i.val
theorem bitVecVal_def {n : ℕ} (a : Fin n → Fin 2) :
    bitVecVal a = ∑ i : Fin n, (a i).val * 2 ^ i.val := by rfl
/-- Binary Hamming weight `∑ i : Fin n, a_i` of an `n`-bit string `a : Fin n → Fin 2`. -/
def bitVecWeight {n : ℕ} (a : Fin n → Fin 2) : ℕ := ∑ i : Fin n, (a i).val
theorem bitVecWeight_def {n : ℕ} (a : Fin n → Fin 2) : bitVecWeight a = ∑ i, (a i).val := by rfl
private def bitSupport {n : ℕ} (a : Fin n → Fin 2) : Finset ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ a i = 1).map ⟨Fin.val, Fin.val_injective⟩
private lemma equivBitIndices_bitVecVal {n : ℕ} (a : Fin n → Fin 2) :
    Finset.equivBitIndices (bitVecVal a) = bitSupport a := by
  apply Finset.equivBitIndices.symm.injective; rw [Finset.equivBitIndices.symm_apply_apply]
  change ∑ i : Fin n, (a i).val * 2 ^ i.val = ∑ j ∈ bitSupport a, 2 ^ j
  rw [bitSupport, Finset.sum_map, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; generalize a i = b; fin_cases b <;> simp
/-- The integer `popcount` of `bitVecVal a` equals the coordinate sum `bitVecWeight a`. -/
theorem popcount_bitVecVal {n : ℕ} (a : Fin n → Fin 2) :
    (bitVecVal a).popcount = bitVecWeight a := by
  rw [Nat.popcount_def, equivBitIndices_bitVecVal, bitSupport, Finset.card_map,
    Finset.card_filter, bitVecWeight_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; generalize a i = b; fin_cases b <;> simp
/-- Distinct `n`-bit binary strings have distinct integer valuations. -/
theorem bitVecVal_injective {n : ℕ} : Function.Injective (bitVecVal (n := n)) := fun a₁ a₂ h ↦ by
  have hs := Finset.map_injective ⟨Fin.val, Fin.val_injective⟩
    (by simp_rw [← equivBitIndices_bitVecVal, h] : bitSupport a₁ = bitSupport a₂)
  funext i; have hi := Finset.ext_iff.mp hs i; simp only [Finset.mem_filter, Finset.mem_univ,
    true_and] at hi; generalize a₁ i = b₁ at hi ⊢; generalize a₂ i = b₂ at hi ⊢
  fin_cases b₁ <;> fin_cases b₂ <;> simp at hi ⊢
private lemma bitVecVal_ones (n : ℕ) : bitVecVal (fun _ : Fin n ↦ (1 : Fin 2)) = modulus n := by
  have h := Finset.equivBitIndices.symm_apply_apply (2 ^ n - 1)
  rw [Finset.equivBitIndices_two_pow_sub_one] at h
  simpa [bitVecVal_def, modulus_def, Fin.sum_univ_eq_sum_range (2 ^ ·) n] using h
/-- Every `n`-bit binary string has integer valuation at most `modulus n = 2 ^ n - 1`. -/
theorem bitVecVal_le_modulus {n : ℕ} (a : Fin n → Fin 2) : bitVecVal a ≤ modulus n := by
  rw [← bitVecVal_ones n, bitVecVal_def, bitVecVal_def]
  exact Finset.sum_le_sum fun _ _ ↦ Nat.mul_le_mul_right _ (by omega)
/-- Every `n`-bit binary string has integer valuation strictly below `2 ^ n`. -/
theorem bitVecVal_lt_two_pow {n : ℕ} (a : Fin n → Fin 2) : bitVecVal a < 2 ^ n :=
  lt_of_le_of_lt (bitVecVal_le_modulus a) (modulus_lt_two_pow n)
/-- Any `n`-bit string of weight strictly less than `n` has valuation `< modulus n`. -/
theorem bitVecVal_lt_modulus_of_bitVecWeight_lt {n : ℕ} {a : Fin n → Fin 2}
    (hw : bitVecWeight a < n) : bitVecVal a < modulus n :=
  lt_of_le_of_ne (bitVecVal_le_modulus a) fun h ↦ by
    cases bitVecVal_injective (h.trans (bitVecVal_ones n).symm); simp [bitVecWeight_def] at hw
private lemma bitVecVal_add_lt_two_mul_modulus {n w : ℕ} (hwn : w < n) {a b : Fin n → Fin 2}
    (ha : bitVecWeight a = w) (hb : bitVecWeight b = w) :
    bitVecVal a + bitVecVal b < 2 * modulus n := by
  have := bitVecVal_lt_modulus_of_bitVecWeight_lt (ha.trans_lt hwn)
  have := bitVecVal_lt_modulus_of_bitVecWeight_lt (hb.trans_lt hwn); omega
/-- Canonical bijection `(Fin n → Fin 2) ≃ Fin (2 ^ n)` given by binary valuation `bitVecVal`. -/
noncomputable def bitVecValEquiv (n : ℕ) : (Fin n → Fin 2) ≃ Fin (2 ^ n) :=
  Equiv.ofBijective (fun a ↦ ⟨bitVecVal a, bitVecVal_lt_two_pow a⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h ↦ bitVecVal_injective (congrArg Fin.val h), by simp⟩)
@[simp] theorem bitVecValEquiv_val {n : ℕ} (a : Fin n → Fin 2) :
    (bitVecValEquiv n a).val = bitVecVal a := by simp [bitVecValEquiv]
@[simp] theorem bitVecVal_bitVecValEquiv_symm {n : ℕ} (k : Fin (2 ^ n)) :
    bitVecVal ((bitVecValEquiv n).symm k) = k.val := by
  have h := congrArg Fin.val ((bitVecValEquiv n).apply_symm_apply k)
  rwa [bitVecValEquiv_val] at h
/-- Finite set of `n`-bit binary strings of Hamming weight `w`. -/
def weightBitVecs (n w : ℕ) : Finset (Fin n → Fin 2) := Finset.univ.filter (bitVecWeight · = w)
theorem weightBitVecs_def (n w : ℕ) :
    weightBitVecs n w = Finset.univ.filter (bitVecWeight · = w) := by rfl
@[simp] theorem mem_weightBitVecs_iff {n w : ℕ} {a : Fin n → Fin 2} :
    a ∈ weightBitVecs n w ↔ bitVecWeight a = w := by simp [weightBitVecs]
/-- Bijection between weight-`w` `n`-bit strings and `hammingSlice n w`. -/
noncomputable def weightVecEquivHammingSlice {n w : ℕ} (hw : w ∈ weightRange n) :
    {a : Fin n → Fin 2 // bitVecWeight a = w} ≃ {x : ResidueRing n // x ∈ hammingSlice n w} :=
  Equiv.ofBijective (fun a ↦ ⟨(bitVecVal a.1 : ResidueRing n), by
      have hwn := mem_weightRange.mp hw; have hn := Nat.one_le_of_lt hwn
      have : NeZero (modulus n) := ⟨modulus_ne_zero hn⟩
      rw [mem_hammingSlice_iff hn, hammingWeight_def,
        ZMod.val_natCast_of_lt (bitVecVal_lt_modulus_of_bitVecWeight_lt (a.2.trans_lt hwn)),
        popcount_bitVecVal, a.2]⟩)
    ⟨fun a₁ a₂ h ↦ by
      have hwn := mem_weightRange.mp hw
      have : NeZero (modulus n) := ⟨modulus_ne_zero (Nat.one_le_of_lt hwn)⟩
      have hv := congrArg (fun x : {x // x ∈ hammingSlice n w} ↦ x.1.val) h
      rw [ZMod.val_natCast_of_lt (bitVecVal_lt_modulus_of_bitVecWeight_lt (a₁.2.trans_lt hwn)),
        ZMod.val_natCast_of_lt (bitVecVal_lt_modulus_of_bitVecWeight_lt (a₂.2.trans_lt hwn))]
        at hv
      exact Subtype.ext (bitVecVal_injective hv), fun x ↦ by
      have hn := Nat.one_le_of_lt (mem_weightRange.mp hw)
      have : NeZero (modulus n) := ⟨modulus_ne_zero hn⟩
      let a := (bitVecValEquiv n).symm
        ⟨x.1.val, lt_trans (ZMod.val_lt x.1) (modulus_lt_two_pow n)⟩
      refine ⟨⟨a, by rw [← popcount_bitVecVal, bitVecVal_bitVecValEquiv_symm, ← hammingWeight_def]
                     exact (mem_hammingSlice_iff hn).mp x.2⟩,
        Subtype.ext (by dsimp [a]; rw [bitVecVal_bitVecValEquiv_symm, ZMod.natCast_zmod_val])⟩⟩
@[simp] theorem coe_weightVecEquivHammingSlice_apply {n w : ℕ} (hw : w ∈ weightRange n)
    (a : {a : Fin n → Fin 2 // bitVecWeight a = w}) :
    ((weightVecEquivHammingSlice hw a : {x // x ∈ hammingSlice n w}) : ResidueRing n) =
      (bitVecVal a.1 : ResidueRing n) := by rfl
/-- Bitwise ones'-complement `(1 - a_i)_{i < n}` of an `n`-bit string `a`. -/
def bitComplement {n : ℕ} (a : Fin n → Fin 2) : Fin n → Fin 2 := fun i ↦ ⟨1 - (a i).val, by omega⟩
theorem bitComplement_def {n : ℕ} (a : Fin n → Fin 2) :
    bitComplement a = fun i ↦ ⟨1 - (a i).val, by omega⟩ := by rfl
private lemma val_add_bitComplement {n : ℕ} (a : Fin n → Fin 2) (i : Fin n) :
    (a i).val + (bitComplement a i).val = 1 := by change (a i).val + (1 - (a i).val) = 1; omega
/-- The valuations of `a` and `bitComplement a` sum to `modulus n = 2 ^ n - 1`. -/
theorem bitVecVal_add_bitComplement {n : ℕ} (a : Fin n → Fin 2) :
    bitVecVal a + bitVecVal (bitComplement a) = modulus n := by
  rw [← bitVecVal_ones n, bitVecVal_def, bitVecVal_def, bitVecVal_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [← Nat.add_mul, val_add_bitComplement]; rfl
/-- If `bitVecVal a + bitVecVal b = modulus n`, then `bitVecWeight a + bitVecWeight b = n`. -/
theorem bitVecWeight_add_of_bitVecVal_add_eq_modulus {n : ℕ} {a b : Fin n → Fin 2}
    (h : bitVecVal a + bitVecVal b = modulus n) : bitVecWeight a + bitVecWeight b = n := by
  cases bitVecVal_injective (Nat.add_left_cancel (h.trans (bitVecVal_add_bitComplement a).symm))
  rw [bitVecWeight_def, bitVecWeight_def, ← Finset.sum_add_distrib]; simp [val_add_bitComplement]

/-! ### 3. Multi-step carry runs, telescoping identity, and cyclic closure -/

/-- Multi-step carry-addition run on `n`-bit strings `a, b, o` with carries `c`. -/
def IsCarryRun {n : ℕ} (a b o : Fin n → Fin 2) (c : Fin (n + 1) → Fin 2) : Prop :=
  ∀ i : Fin n, IsCarryStep (a i) (b i) (c i.castSucc) (o i) (c i.succ)
theorem isCarryRun_def {n : ℕ} (a b o : Fin n → Fin 2) (c : Fin (n + 1) → Fin 2) :
    IsCarryRun a b o c =
      ∀ i : Fin n, IsCarryStep (a i) (b i) (c i.castSucc) (o i) (c i.succ) := by rfl
@[simp] theorem isCarryRun_iff {n : ℕ} (a b o : Fin n → Fin 2) (c : Fin (n + 1) → Fin 2) :
    IsCarryRun a b o c ↔
      ∀ i : Fin n, IsCarryStep (a i) (b i) (c i.castSucc) (o i) (c i.succ) := by rfl
/-- Decidability of `IsCarryRun`. -/
instance instDecidableIsCarryRun {n : ℕ} (a b o : Fin n → Fin 2) (c : Fin (n + 1) → Fin 2) :
    Decidable (IsCarryRun a b o c) :=
  inferInstanceAs
    (Decidable (∀ i : Fin n, IsCarryStep (a i) (b i) (c i.castSucc) (o i) (c i.succ)))
private lemma isCarryStep_unique {a b c o₁ c'₁ o₂ c'₂ : Fin 2}
    (h₁ : IsCarryStep a b c o₁ c'₁) (h₂ : IsCarryStep a b c o₂ c'₂) : o₁ = o₂ ∧ c'₁ = c'₂ := by
  rw [isCarryStep_iff] at h₁ h₂; exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
/-- Input strings `(a, b)` and initial carry `c 0` uniquely determine `(o, c)`. -/
theorem isCarryRun_unique {n : ℕ} {a b o₁ o₂ : Fin n → Fin 2} {c₁ c₂ : Fin (n + 1) → Fin 2}
    (h₁ : IsCarryRun a b o₁ c₁) (h₂ : IsCarryRun a b o₂ c₂) (hc₀ : c₁ 0 = c₂ 0) :
    o₁ = o₂ ∧ c₁ = c₂ := by
  have hc : c₁ = c₂ :=
    funext (Fin.induction hc₀ fun i ih ↦ (isCarryStep_unique (h₁ i) (ih ▸ h₂ i)).2)
  subst hc; exact ⟨funext fun i ↦ (isCarryStep_unique (h₁ i) (h₂ i)).1, rfl⟩
/-- Every `(a, b)` and initial carry `c₀` admits a unique carry run `(o, c)` with `c 0 = c₀`. -/
theorem existsUnique_isCarryRun {n : ℕ} (a b : Fin n → Fin 2) (c₀ : Fin 2) :
    ∃! oc : (Fin n → Fin 2) × (Fin (n + 1) → Fin 2), IsCarryRun a b oc.1 oc.2 ∧ oc.2 0 = c₀ := by
  let c : Fin (n + 1) → Fin 2 :=
    Fin.induction c₀ fun i ci ↦ ⟨((a i).val + (b i).val + ci.val) / 2, by omega⟩
  let o : Fin n → Fin 2 := fun i ↦ ⟨((a i).val + (b i).val + (c i.castSucc).val) % 2, by omega⟩
  have hrun : IsCarryRun a b o c := fun i ↦ by
    have hs : c i.succ = ⟨((a i).val + (b i).val + (c i.castSucc).val) / 2, by omega⟩ :=
      Fin.induction_succ _ _ i
    rw [isCarryStep_iff, hs]; dsimp [o]; omega
  have hc0 : c 0 = c₀ := Fin.induction_zero _ _
  exact ⟨(o, c), ⟨hrun, hc0⟩, fun ⟨_, _⟩ ⟨hrun', hc'0⟩ ↦
    Prod.ext_iff.mpr (isCarryRun_unique hrun' hrun (hc'0.trans hc0.symm))⟩
/-- Aggregate telescoping valuation identity `bitVecVal a + bitVecVal b + c₀ = 2^n * c_n + o`. -/
theorem bitVecVal_add_carry_eq {n : ℕ} {a b o : Fin n → Fin 2} {c : Fin (n + 1) → Fin 2}
    (hrun : IsCarryRun a b o c) :
    bitVecVal a + bitVecVal b + (c 0).val = 2 ^ n * (c (Fin.last n)).val + bitVecVal o := by
  have hsum : (∑ i : Fin n,
        ((a i).val * 2 ^ i.val + (b i).val * 2 ^ i.val + 2 ^ i.val * (c i.castSucc).val)) =
      ∑ i : Fin n, ((o i).val * 2 ^ i.val + 2 ^ (i.val + 1) * (c i.succ).val) :=
    Finset.sum_congr rfl fun i _ ↦ by
      have hi := (isCarryStep_iff _ _ _ _ _).mp (hrun i); linear_combination hi * 2 ^ i.val
  simp only [Finset.sum_add_distrib, ← bitVecVal_def] at hsum
  let f : Fin (n + 1) → ℕ := fun k ↦ 2 ^ k.val * (c k).val
  have htel := (Fin.sum_univ_castSucc f).symm.trans (Fin.sum_univ_succ f)
  simp only [f, Fin.val_zero, pow_zero, one_mul, Fin.val_last, Fin.val_succ,
    Fin.val_castSucc] at htel; omega
private lemma two_pow_eq_modulus_add_one (n : ℕ) : 2 ^ n = modulus n + 1 := by
  have := Nat.one_le_pow n 2 (by omega); rw [modulus_def]; omega
/-- Output valuation `bitVecVal o = a + b - c₀ * modulus n` of a cyclically closed carry run. -/
theorem bitVecVal_out_of_closed_isCarryRun {n : ℕ} {a b o : Fin n → Fin 2}
    {c : Fin (n + 1) → Fin 2} (hrun : IsCarryRun a b o c) (hclosed : c (Fin.last n) = c 0) :
    bitVecVal o = bitVecVal a + bitVecVal b - (c 0).val * modulus n := by
  have hagg := bitVecVal_add_carry_eq hrun
  rw [hclosed, two_pow_eq_modulus_add_one, Nat.add_mul, one_mul] at hagg
  rcases (show (c 0).val = 0 ∨ (c 0).val = 1 by have := (c 0).isLt; omega) with h0 | h0 <;>
    rw [h0] at hagg ⊢ <;> omega
/-- Cyclic carry closure characterization for an `n`-step binary addition run. -/
theorem exists_closed_isCarryRun_iff {n : ℕ} (a b : Fin n → Fin 2) (c₀ : Fin 2) :
    (∃ (o : Fin n → Fin 2) (c : Fin (n + 1) → Fin 2),
      IsCarryRun a b o c ∧ c 0 = c₀ ∧ c (Fin.last n) = c₀) ↔
      (c₀ = 0 ∧ bitVecVal a + bitVecVal b ≤ modulus n) ∨
        (c₀ = 1 ∧ modulus n ≤ bitVecVal a + bitVecVal b) := by
  constructor
  · rintro ⟨o, c, hrun, hc0, hclosed⟩
    have hagg := bitVecVal_add_carry_eq hrun; have ho := bitVecVal_le_modulus o
    rw [hc0, hclosed, two_pow_eq_modulus_add_one] at hagg
    rcases (show c₀.val = 0 ∨ c₀.val = 1 by have := c₀.isLt; omega) with h0 | h1
    · exact Or.inl ⟨Fin.ext h0, by rw [h0] at hagg; omega⟩
    · exact Or.inr ⟨Fin.ext h1, by rw [h1] at hagg; omega⟩
  · intro hcond; obtain ⟨⟨o, c⟩, ⟨hrun, hc₀⟩, -⟩ := existsUnique_isCarryRun a b c₀
    dsimp only at hrun hc₀; refine ⟨o, c, hrun, hc₀, ?_⟩
    have hagg := bitVecVal_add_carry_eq hrun; have ho := bitVecVal_le_modulus o
    rw [hc₀, two_pow_eq_modulus_add_one] at hagg
    rcases hcond with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
      rcases (show (c (Fin.last n)).val = 0 ∨ (c (Fin.last n)).val = 1 by
        have := (c (Fin.last n)).isLt; omega) with h0 | h1 <;>
      first | exact Fin.ext h0 | exact Fin.ext h1 | (rw [h0] at hagg; simp at hagg; omega) |
        (rw [h1] at hagg; simp at hagg; omega)

/-! ### 4. Transfer-matrix powers, monomial multi-indices, and `eq:trace-as-sum` -/

/-- Predicate that `n`-bit inputs `(a, b, g, h)` transition carry state `cd` to `c'd'` with a
shared output bit-string `o`. -/
def IsCollisionTransition {n : ℕ} (a b g h : Fin n → Fin 2) (cd c'd' : Fin 2 × Fin 2) : Prop :=
  ∃ (o : Fin n → Fin 2) (c d : Fin (n + 1) → Fin 2),
    IsCarryRun a b o c ∧ IsCarryRun g h o d ∧
      (c 0, d 0) = cd ∧ (c (Fin.last n), d (Fin.last n)) = c'd'
theorem isCollisionTransition_def {n : ℕ} (a b g h : Fin n → Fin 2) (cd c'd' : Fin 2 × Fin 2) :
    IsCollisionTransition a b g h cd c'd' =
      ∃ (o : Fin n → Fin 2) (c d : Fin (n + 1) → Fin 2),
        IsCarryRun a b o c ∧ IsCarryRun g h o d ∧
          (c 0, d 0) = cd ∧ (c (Fin.last n), d (Fin.last n)) = c'd' := by rfl
/-- Decidability of `IsCollisionTransition`. -/
instance instDecidableIsCollisionTransition {n : ℕ} (a b g h : Fin n → Fin 2)
    (cd c'd' : Fin 2 × Fin 2) : Decidable (IsCollisionTransition a b g h cd c'd') :=
  inferInstanceAs (Decidable (∃ (o : Fin n → Fin 2) (c d : Fin (n + 1) → Fin 2),
    IsCarryRun a b o c ∧ IsCarryRun g h o d ∧
      (c 0, d 0) = cd ∧ (c (Fin.last n), d (Fin.last n)) = c'd'))
/-- Finite set of admissible initial carry pairs `(c₀, d₀) ∈ Fin 2 × Fin 2` for `(a, b, g, h)`. -/
def admissibleCarryPairs {n : ℕ} (a b g h : Fin n → Fin 2) : Finset (Fin 2 × Fin 2) :=
  Finset.univ.filter fun cd ↦ IsCollisionTransition a b g h cd cd
theorem admissibleCarryPairs_def {n : ℕ} (a b g h : Fin n → Fin 2) :
    admissibleCarryPairs a b g h =
      Finset.univ.filter fun cd ↦ IsCollisionTransition a b g h cd cd := by rfl
@[simp] theorem mem_admissibleCarryPairs_iff {n : ℕ} {a b g h : Fin n → Fin 2}
    {cd : Fin 2 × Fin 2} :
    cd ∈ admissibleCarryPairs a b g h ↔ IsCollisionTransition a b g h cd cd := by
  simp [admissibleCarryPairs]
/-- Four-variable multi-index `(w₀, w₁, w₂, w₃)` in `Fin 4 →₀ ℕ`. -/
noncomputable def multiMonomial (w : Fin 4 → ℕ) : Fin 4 →₀ ℕ := Finsupp.equivFunOnFinite.symm w
theorem multiMonomial_def (w : Fin 4 → ℕ) :
    multiMonomial w = Finsupp.equivFunOnFinite.symm w := by rfl
@[simp] theorem multiMonomial_apply (w : Fin 4 → ℕ) (i : Fin 4) :
    multiMonomial w i = w i := by simp [multiMonomial]
/-- Diagonal four-variable multi-index `(w, w, w, w)` in `Fin 4 →₀ ℕ`. -/
noncomputable def diagMonomial (w : ℕ) : Fin 4 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun _ : Fin 4 ↦ w)
theorem diagMonomial_def (w : ℕ) :
    diagMonomial w = Finsupp.equivFunOnFinite.symm (fun _ : Fin 4 ↦ w) := by rfl
@[simp] theorem diagMonomial_apply (w : ℕ) (i : Fin 4) :
    diagMonomial w i = w := by simp [diagMonomial]

private lemma isCollisionTransition_cons_iff {n : ℕ} (a₀ b₀ g₀ h₀ : Fin 2)
    (a b g h : Fin n → Fin 2) (cd c'd' : Fin 2 × Fin 2) :
    IsCollisionTransition (Fin.cons a₀ a) (Fin.cons b₀ b)
        (Fin.cons g₀ g) (Fin.cons h₀ h) cd c'd' ↔
      ∃ p : (Fin 2 × Fin 2) × Fin 2,
        (IsCarryStep a₀ b₀ cd.1 p.2 p.1.1 ∧ IsCarryStep g₀ h₀ cd.2 p.2 p.1.2) ∧
          IsCollisionTransition a b g h p.1 c'd' :=
  ⟨fun ⟨o, c, d, hcab, hcgh, h0, hlast⟩ ↦ by
    rcases Prod.mk.inj h0 with ⟨hc0, hd0⟩
    exact ⟨((c (0 : Fin (n + 1)).succ, d (0 : Fin (n + 1)).succ), o 0),
      ⟨by simpa only [Fin.cons_zero, Fin.castSucc_zero, hc0] using hcab 0,
        by simpa only [Fin.cons_zero, Fin.castSucc_zero, hd0] using hcgh 0⟩,
      Fin.tail o, Fin.tail c, Fin.tail d,
      fun j ↦ by simpa only [Fin.tail, Fin.cons_succ, Fin.succ_castSucc] using hcab j.succ,
      fun j ↦ by simpa only [Fin.tail, Fin.cons_succ, Fin.succ_castSucc] using hcgh j.succ,
      rfl, by dsimp only [Fin.tail]; rwa [Fin.succ_last]⟩,
  fun ⟨⟨_, o₀⟩, ⟨hsab, hsgh⟩, o, c, d, hcab, hcgh, hmid, hlast⟩ ↦ by
    rcases Prod.mk.inj hmid with ⟨hc0, hd0⟩
    exact ⟨Fin.cons o₀ o, Fin.cons cd.1 c, Fin.cons cd.2 d,
      Fin.forall_fin_succ.mpr
        ⟨by simpa only [Fin.cons_zero, Fin.castSucc_zero, Fin.cons_succ, hc0] using hsab,
          fun j ↦ by simpa only [Fin.cons_succ, ← Fin.succ_castSucc] using hcab j⟩,
      Fin.forall_fin_succ.mpr
        ⟨by simpa only [Fin.cons_zero, Fin.castSucc_zero, Fin.cons_succ, hd0] using hsgh,
          fun j ↦ by simpa only [Fin.cons_succ, ← Fin.succ_castSucc] using hcgh j⟩,
      rfl, by rw [← Fin.succ_last]; simpa only [Fin.cons_succ] using hlast⟩⟩
private def quadConsEquiv (n : ℕ) :
    (Fin 2 × Fin 2 × Fin 2 × Fin 2) ×
      ((Fin n → Fin 2) × (Fin n → Fin 2) × (Fin n → Fin 2) × (Fin n → Fin 2)) ≃
      ((Fin (n + 1) → Fin 2) × (Fin (n + 1) → Fin 2) ×
        (Fin (n + 1) → Fin 2) × (Fin (n + 1) → Fin 2)) :=
  ⟨fun p ↦ (Fin.cons p.1.1 p.2.1, Fin.cons p.1.2.1 p.2.2.1,
      Fin.cons p.1.2.2.1 p.2.2.2.1, Fin.cons p.1.2.2.2 p.2.2.2.2),
    fun q ↦ ((q.1 0, q.2.1 0, q.2.2.1 0, q.2.2.2 0),
      (Fin.tail q.1, Fin.tail q.2.1, Fin.tail q.2.2.1, Fin.tail q.2.2.2)),
    fun _ ↦ by simp, fun _ ↦ by ext <;> simp only [Fin.cons_self_tail]⟩
/-- Combinatorial expansion of `(collisionGenMatrix u ^ n) cd c'd'` over `n`-bit input quadruples
`(a, b, g, h)`. -/
theorem collisionGenMatrix_pow_apply {R : Type*} [CommSemiring R] (u : Fin 4 → R) (n : ℕ)
    (cd c'd' : Fin 2 × Fin 2) :
    (collisionGenMatrix u ^ n) cd c'd' =
      ∑ t : (Fin n → Fin 2) × (Fin n → Fin 2) × (Fin n → Fin 2) × (Fin n → Fin 2),
        if IsCollisionTransition t.1 t.2.1 t.2.2.1 t.2.2.2 cd c'd' then
          u 0 ^ bitVecWeight t.1 * u 1 ^ bitVecWeight t.2.1 *
            u 2 ^ bitVecWeight t.2.2.1 * u 3 ^ bitVecWeight t.2.2.2 else 0 := by
  induction n generalizing cd with
  | zero =>
    have htr : ∀ t : (Fin 0 → Fin 2) × (Fin 0 → Fin 2) × (Fin 0 → Fin 2) × (Fin 0 → Fin 2),
        IsCollisionTransition t.1 t.2.1 t.2.2.1 t.2.2.2 cd c'd' ↔ cd = c'd' := fun _ ↦
      ⟨fun ⟨_, _, _, _, _, h0, hlast⟩ ↦ h0.symm.trans hlast,
        fun h ↦ ⟨Fin.elim0, fun _ ↦ cd.1, fun _ ↦ cd.2, fun i ↦ i.elim0, fun i ↦ i.elim0, rfl, h⟩⟩
    simp [Matrix.one_apply, htr, bitVecWeight_def]
  | succ n ih =>
    let w0 (t₀ : Fin 2 × Fin 2 × Fin 2 × Fin 2) : R :=
      u 0 ^ t₀.1.val * u 1 ^ t₀.2.1.val * u 2 ^ t₀.2.2.1.val * u 3 ^ t₀.2.2.2.val
    let wn {m : ℕ} (t : (Fin m → Fin 2) × (Fin m → Fin 2) × (Fin m → Fin 2) × (Fin m → Fin 2)) :
        R := u 0 ^ bitVecWeight t.1 * u 1 ^ bitVecWeight t.2.1 *
          u 2 ^ bitVecWeight t.2.2.1 * u 3 ^ bitVecWeight t.2.2.2
    let e5 : (Fin 2 × Fin 2 × Fin 2 × Fin 2) × Fin 2 ≃ Fin 2 × Fin 2 × Fin 2 × Fin 2 × Fin 2 :=
      ⟨fun p ↦ (p.1.1, p.1.2.1, p.1.2.2.1, p.1.2.2.2, p.2),
        fun q ↦ ((q.1, q.2.1, q.2.2.1, q.2.2.2.1), q.2.2.2.2), fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [pow_succ', Matrix.mul_apply]
    conv_rhs => rw [← Equiv.sum_comp (quadConsEquiv n), Fintype.sum_prod_type]
    dsimp only [quadConsEquiv, Equiv.coe_fn_mk]
    have hprod : ∀ mid : Fin 2 × Fin 2,
        collisionGenMatrix u cd mid * (collisionGenMatrix u ^ n) mid c'd' =
          ∑ t₀, ∑ t, (∑ o₀ : Fin 2, if IsCarryStep t₀.1 t₀.2.1 cd.1 o₀ mid.1 ∧
              IsCarryStep t₀.2.2.1 t₀.2.2.2 cd.2 o₀ mid.2 then w0 t₀ else 0) *
            (if IsCollisionTransition t.1 t.2.1 t.2.2.1 t.2.2.2 mid c'd' then wn t else 0) :=
      fun _ ↦ by
        rw [collisionGenMatrix_apply, ← Equiv.sum_comp e5, Fintype.sum_prod_type, ih,
          Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
    simp_rw [hprod]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t₀ _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hv : w0 t₀ * wn t = wn (quadConsEquiv n (t₀, t)) := by
      simp only [w0, wn, quadConsEquiv, Equiv.coe_fn_mk, bitVecWeight_def, Fin.sum_univ_succ,
        Fin.cons_zero, Fin.cons_succ, pow_add]; ring
    let P : (Fin 2 × Fin 2) × Fin 2 → Prop := fun p ↦
      (IsCarryStep t₀.1 t₀.2.1 cd.1 p.2 p.1.1 ∧ IsCarryStep t₀.2.2.1 t₀.2.2.2 cd.2 p.2 p.1.2) ∧
        IsCollisionTransition t.1 t.2.1 t.2.2.1 t.2.2.2 p.1 c'd'
    trans (∑ p : (Fin 2 × Fin 2) × Fin 2, if P p then wn (quadConsEquiv n (t₀, t)) else 0)
    · conv_rhs => rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun mid _ ↦ (Finset.sum_mul _ _ _).trans
        (Finset.sum_congr rfl fun o₀ _ ↦ ?_)
      by_cases h1 : IsCarryStep t₀.1 t₀.2.1 cd.1 o₀ mid.1 ∧
          IsCarryStep t₀.2.2.1 t₀.2.2.2 cd.2 o₀ mid.2
      · by_cases h2 : IsCollisionTransition t.1 t.2.1 t.2.2.1 t.2.2.2 mid c'd'
        · simp only [P, h1, h2, ↓reduceIte, and_self, hv]
        · simp only [P, h1, h2, ↓reduceIte, and_false, mul_zero]
      · simp only [P, h1, ↓reduceIte, false_and, zero_mul]
    · refine (?_ : _ = if ∃ p, P p then wn (quadConsEquiv n (t₀, t)) else 0).trans
        (if_congr (isCollisionTransition_cons_iff _ _ _ _ _ _ _ _ cd c'd').symm rfl rfl)
      split_ifs with hex
      · obtain ⟨p₀, hp₀⟩ := hex; refine (Finset.sum_eq_single p₀ ?_ ?_).trans (by simp [hp₀])
        · intro ⟨⟨_, _⟩, _⟩ _ hne; simp only [ite_eq_right_iff]; intro hp
          obtain ⟨ho, hc⟩ := isCarryStep_unique hp.1.1 hp₀.1.1
          obtain ⟨-, hd⟩ := isCarryStep_unique hp.1.2 hp₀.1.2
          subst ho hc hd; exact absurd rfl hne
        · intro hmem; exact absurd (Finset.mem_univ p₀) hmem
      · exact Finset.sum_eq_zero fun p _ ↦ ite_eq_right_iff.mpr fun hp ↦ absurd ⟨p, hp⟩ hex

private lemma coeff_prod_X_pow_fin4 (d : Fin 4 →₀ ℕ) (f : Fin 4 → ℕ) :
    (∏ j : Fin 4, (MvPolynomial.X j : MvPolynomial (Fin 4) ℝ) ^ f j).coeff d =
      if ∀ j : Fin 4, d j = f j then 1 else 0 := by
  rw [MvPolynomial.coeff_prod_X_pow]
  exact if_congr (by rw [DFunLike.ext_iff]; simp [Finsupp.indicator]) rfl rfl
/-- Extracting `[u^w] (B(u)^n)_{cd, c'd'}` counts `n`-bit collision transitions of weight `w`. -/
theorem coeff_collisionGenMatrix_pow_apply (w : Fin 4 → ℕ) (n : ℕ) (cd c'd' : Fin 2 × Fin 2) :
    (((collisionGenMatrix (fun j : Fin 4 ↦ (MvPolynomial.X j : MvPolynomial (Fin 4) ℝ))) ^ n)
        cd c'd').coeff (multiMonomial w) =
      ((Finset.univ.filter fun t :
          (Fin n → Fin 2) × (Fin n → Fin 2) × (Fin n → Fin 2) × (Fin n → Fin 2) ↦
        bitVecWeight t.1 = w 0 ∧ bitVecWeight t.2.1 = w 1 ∧
          bitVecWeight t.2.2.1 = w 2 ∧ bitVecWeight t.2.2.2 = w 3 ∧
          IsCollisionTransition t.1 t.2.1 t.2.2.1 t.2.2.2 cd c'd').card : ℝ) := by
  have h4 : ∀ w₀ w₁ w₂ w₃ : ℕ,
      ((MvPolynomial.X 0 : MvPolynomial (Fin 4) ℝ) ^ w₀ * MvPolynomial.X 1 ^ w₁ *
          MvPolynomial.X 2 ^ w₂ * MvPolynomial.X 3 ^ w₃).coeff (multiMonomial w) =
        if w 0 = w₀ ∧ w 1 = w₁ ∧ w 2 = w₂ ∧ w 3 = w₃ then 1 else 0 := fun w₀ w₁ w₂ w₃ ↦ by
    have hp : (∏ j : Fin 4, (MvPolynomial.X j : MvPolynomial (Fin 4) ℝ) ^ ![w₀, w₁, w₂, w₃] j) =
        MvPolynomial.X 0 ^ w₀ * MvPolynomial.X 1 ^ w₁ *
          MvPolynomial.X 2 ^ w₂ * MvPolynomial.X 3 ^ w₃ := by
      rw [Fin.prod_univ_four]; simp [mul_assoc]
    rw [← hp, coeff_prod_X_pow_fin4]; exact if_congr (by simp [Fin.forall_fin_succ]) rfl rfl
  rw [collisionGenMatrix_pow_apply, MvPolynomial.coeff_sum, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  by_cases htr : IsCollisionTransition t.1 t.2.1 t.2.2.1 t.2.2.2 cd c'd' <;>
    simp [htr, h4, eq_comm]
/-- Diagonal monomial coefficient `[u^w] tr(B(u)^n)` as the sum of admissible carry counts over
weight-`w` quadruples. -/
theorem coeff_trace_pow_eq_sum_admissibleCarryPairs (n w : ℕ) :
    (((collisionGenMatrix (fun j : Fin 4 ↦ (MvPolynomial.X j : MvPolynomial (Fin 4) ℝ))) ^
        n).trace).coeff (diagMonomial w) =
      ∑ a ∈ weightBitVecs n w, ∑ b ∈ weightBitVecs n w,
        ∑ g ∈ weightBitVecs n w, ∑ h ∈ weightBitVecs n w,
          ((admissibleCarryPairs a b g h).card : ℝ) := by
  let BX := collisionGenMatrix (fun j : Fin 4 ↦ (MvPolynomial.X j : MvPolynomial (Fin 4) ℝ))
  have htr : ((BX ^ n).trace).coeff (diagMonomial w) =
      ∑ cd : Fin 2 × Fin 2, ∑ a : Fin n → Fin 2, ∑ b : Fin n → Fin 2,
        ∑ g : Fin n → Fin 2, ∑ h : Fin n → Fin 2,
          if bitVecWeight a = w ∧ bitVecWeight b = w ∧ bitVecWeight g = w ∧ bitVecWeight h = w ∧
              IsCollisionTransition a b g h cd cd then (1 : ℝ) else 0 := by
    rw [show diagMonomial w = multiMonomial (fun _ ↦ w) from rfl,
      show (BX ^ n).trace = ∑ cd : Fin 2 × Fin 2, (BX ^ n) cd cd from rfl, MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun cd _ ↦ ?_
    rw [coeff_collisionGenMatrix_pow_apply, Finset.card_filter, Nat.cast_sum]
    simp only [Fintype.sum_prod_type, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [htr]; simp only [weightBitVecs_def, Finset.sum_filter, admissibleCarryPairs_def,
    Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases ha : bitVecWeight a = w; swap; · simp [ha]
  simp only [ha, ↓reduceIte, true_and]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_; by_cases hb : bitVecWeight b = w; swap; · simp [hb]
  simp only [hb, ↓reduceIte, true_and]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ ↦ ?_; by_cases hg : bitVecWeight g = w; swap; · simp [hg]
  simp only [hg, ↓reduceIte, true_and]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ ↦ ?_; by_cases hh : bitVecWeight h = w <;> simp [hh]

/-! ### 5. Case analysis of admissible initial carry pairs -/

/-- Valuation criterion for membership in `admissibleCarryPairs a b g h`. -/
theorem mem_admissibleCarryPairs_iff_val {n : ℕ} (a b g h : Fin n → Fin 2) (cd : Fin 2 × Fin 2) :
    cd ∈ admissibleCarryPairs a b g h ↔
      ((cd.1 = 0 ∧ bitVecVal a + bitVecVal b ≤ modulus n) ∨
        (cd.1 = 1 ∧ modulus n ≤ bitVecVal a + bitVecVal b)) ∧
      ((cd.2 = 0 ∧ bitVecVal g + bitVecVal h ≤ modulus n) ∨
        (cd.2 = 1 ∧ modulus n ≤ bitVecVal g + bitVecVal h)) ∧
      bitVecVal a + bitVecVal b - cd.1.val * modulus n =
        bitVecVal g + bitVecVal h - cd.2.val * modulus n := by
  rw [mem_admissibleCarryPairs_iff, isCollisionTransition_def]; constructor
  · rintro ⟨o, c, d, hcab, hcgh, h0, hlast⟩
    rcases Prod.mk.inj h0 with ⟨hc0, hd0⟩; rcases Prod.mk.inj hlast with ⟨hcl, hdl⟩
    have ho₁ := bitVecVal_out_of_closed_isCarryRun hcab (hcl.trans hc0.symm)
    have ho₂ := bitVecVal_out_of_closed_isCarryRun hcgh (hdl.trans hd0.symm)
    refine ⟨(exists_closed_isCarryRun_iff a b cd.1).mp ⟨o, c, hcab, hc0, hcl⟩,
      (exists_closed_isCarryRun_iff g h cd.2).mp ⟨o, d, hcgh, hd0, hdl⟩, ?_⟩
    rw [hc0] at ho₁; rw [hd0] at ho₂; exact ho₁.symm.trans ho₂
  · rintro ⟨h1, h2, heq⟩
    obtain ⟨o₁, c, hcab, hc0, hcl⟩ := (exists_closed_isCarryRun_iff a b cd.1).mpr h1
    obtain ⟨o₂, d, hcgh, hd0, hdl⟩ := (exists_closed_isCarryRun_iff g h cd.2).mpr h2
    have ho₁ := bitVecVal_out_of_closed_isCarryRun hcab (hcl.trans hc0.symm)
    have ho₂ := bitVecVal_out_of_closed_isCarryRun hcgh (hdl.trans hd0.symm)
    rw [hc0] at ho₁; rw [hd0] at ho₂
    cases bitVecVal_injective (ho₁.trans (heq.trans ho₂.symm))
    exact ⟨o₁, c, d, hcab, hcgh, Prod.ext hc0 hd0, Prod.ext hcl hdl⟩
/-- Non-congruent sums modulo `modulus n` admit zero carry pairs. -/
theorem card_admissibleCarryPairs_eq_zero_of_not_modEq {n : ℕ} {a b g h : Fin n → Fin 2}
    (hmod : ¬ (bitVecVal a + bitVecVal b ≡ bitVecVal g + bitVecVal h [MOD modulus n])) :
    (admissibleCarryPairs a b g h).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro ⟨c₀, d₀⟩ hmem; rw [mem_admissibleCarryPairs_iff_val] at hmem
  rcases hmem with ⟨hc, hd, heq⟩; apply hmod
  change (bitVecVal a + bitVecVal b) % modulus n = (bitVecVal g + bitVecVal h) % modulus n
  have hs₁ : bitVecVal a + bitVecVal b =
      (bitVecVal a + bitVecVal b - c₀.val * modulus n) + c₀.val * modulus n := by
    rcases hc with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
  have hs₂ : bitVecVal g + bitVecVal h =
      (bitVecVal g + bitVecVal h - d₀.val * modulus n) + d₀.val * modulus n := by
    rcases hd with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
  rw [hs₁, hs₂, Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right, heq]
/-- If `s₁ ≡ s₂ [MOD N]`, `s₁, s₂ < 2 * N`, and neither sum equals `N`, then
`(admissibleCarryPairs a b g h).card = 1`. -/
theorem card_admissibleCarryPairs_eq_one_of_modEq_of_ne_modulus {n : ℕ} {a b g h : Fin n → Fin 2}
    (hs₁ : bitVecVal a + bitVecVal b < 2 * modulus n)
    (hs₂ : bitVecVal g + bitVecVal h < 2 * modulus n)
    (hmod : bitVecVal a + bitVecVal b ≡ bitVecVal g + bitVecVal h [MOD modulus n])
    (hne₁ : bitVecVal a + bitVecVal b ≠ modulus n)
    (hne₂ : bitVecVal g + bitVecVal h ≠ modulus n) :
    (admissibleCarryPairs a b g h).card = 1 := by
  set N := modulus n; set s₁ := bitVecVal a + bitVecVal b; set s₂ := bitVecVal g + bitVecVal h
  let c₀ : Fin 2 := if s₁ < N then 0 else 1; let d₀ : Fin 2 := if s₂ < N then 0 else 1
  have hrem : ∀ (s : ℕ), s < 2 * N → s ≠ N →
      s - (if s < N then (0 : Fin 2) else 1).val * N = s % N := fun s _ _ ↦ by
    by_cases hlt : s < N
    · simp [hlt, Nat.mod_eq_of_lt hlt]
    · conv_rhs =>
        rw [show s = (s - N) + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      simp [hlt]
  have heqm : s₁ % N = s₂ % N := hmod
  suffices admissibleCarryPairs a b g h = {(c₀, d₀)} by rw [this, Finset.card_singleton]
  ext ⟨c, d⟩; rw [mem_admissibleCarryPairs_iff_val, Finset.mem_singleton, Prod.mk.injEq]
  dsimp only; constructor
  · rintro ⟨hc, hd, _⟩; constructor
    · rcases hc with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> by_cases hlt : s₁ < N <;> simp [c₀, hlt] <;> omega
    · rcases hd with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> by_cases hlt : s₂ < N <;> simp [d₀, hlt] <;> omega
  · rintro ⟨rfl, rfl⟩
    refine ⟨?_, ?_, (hrem s₁ hs₁ hne₁).trans (heqm.trans (hrem s₂ hs₂ hne₂).symm)⟩
    · by_cases hlt : s₁ < N <;> simp [c₀, hlt] <;> omega
    · by_cases hlt : s₂ < N <;> simp [d₀, hlt] <;> omega
/-- For inputs of equal weight `w ∈ weightRange n`, congruence `s₁ ≡ s₂ [MOD N]` implies that
`s₁ = N` holds if and only if `s₂ = N`. -/
theorem eq_modulus_iff_of_modEq_of_bitVecWeight_eq {n w : ℕ} (hw : w ∈ weightRange n)
    {a b g h : Fin n → Fin 2} (ha : bitVecWeight a = w) (hb : bitVecWeight b = w)
    (hg : bitVecWeight g = w) (hh : bitVecWeight h = w)
    (hmod : bitVecVal a + bitVecVal b ≡ bitVecVal g + bitVecVal h [MOD modulus n]) :
    bitVecVal a + bitVecVal b = modulus n ↔ bitVecVal g + bitVecVal h = modulus n := by
  have hwn := mem_weightRange.mp hw; have hN := modulus_pos (Nat.one_le_of_lt hwn)
  have aux : ∀ {x y z t : Fin n → Fin 2},
      bitVecWeight x = w → bitVecWeight y = w → bitVecWeight z = w → bitVecWeight t = w →
      bitVecVal x + bitVecVal y ≡ bitVecVal z + bitVecVal t [MOD modulus n] →
      bitVecVal x + bitVecVal y = modulus n → bitVecVal z + bitVecVal t = modulus n := by
    intro x y z t hx hy hz ht hm hxy
    have hzt := bitVecVal_add_lt_two_mul_modulus hwn hz ht
    have hm0 : (bitVecVal z + bitVecVal t) % modulus n = 0 := by
      have hm' : (bitVecVal x + bitVecVal y) % modulus n = _ := hm
      rw [hxy, Nat.mod_self] at hm'; exact hm'.symm
    by_cases hlt : bitVecVal z + bitVecVal t < modulus n
    · rw [Nat.mod_eq_of_lt hlt] at hm0
      have hw0 : w = 0 := by
        rw [← hz, ← popcount_bitVecVal, show bitVecVal z = 0 by omega, Nat.popcount_zero]
      have hx0 := (Nat.popcount_eq_zero_iff (n := bitVecVal x)).mp
        (by rw [popcount_bitVecVal, hx, hw0])
      have hy0 := (Nat.popcount_eq_zero_iff (n := bitVecVal y)).mp
        (by rw [popcount_bitVecVal, hy, hw0])
      omega
    · by_contra hne
      rw [show bitVecVal z + bitVecVal t = (bitVecVal z + bitVecVal t - modulus n) + modulus n
        by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hm0; omega
  exact ⟨aux ha hb hg hh hmod, aux hg hh ha hb hmod.symm⟩
/-- When `1 ≤ n` and `s₁ = s₂ = modulus n`, the admissible initial carry pairs are `(0, 0)` and
`(1, 1)`. -/
theorem admissibleCarryPairs_eq_of_eq_modulus {n : ℕ} (hn : 1 ≤ n) {a b g h : Fin n → Fin 2}
    (hs₁ : bitVecVal a + bitVecVal b = modulus n) (hs₂ : bitVecVal g + bitVecVal h = modulus n) :
    admissibleCarryPairs a b g h = {(0, 0), (1, 1)} := by
  have hN : 0 < modulus n := modulus_pos hn
  ext ⟨c, d⟩; rw [mem_admissibleCarryPairs_iff_val]
  fin_cases c <;> fin_cases d <;> simp [hs₁, hs₂, hN.ne, hN.ne']
/-- When `1 ≤ n` and `s₁ = s₂ = modulus n`, there are exactly `2` admissible carry pairs. -/
theorem card_admissibleCarryPairs_eq_two_of_eq_modulus {n : ℕ} (hn : 1 ≤ n)
    {a b g h : Fin n → Fin 2} (hs₁ : bitVecVal a + bitVecVal b = modulus n)
    (hs₂ : bitVecVal g + bitVecVal h = modulus n) :
    (admissibleCarryPairs a b g h).card = 2 := by
  rw [admissibleCarryPairs_eq_of_eq_modulus hn hs₁ hs₂]; decide

/-! ### 6. Proposition 5.2, baseline coefficient (`eq:baseline`), and energy squeeze -/

private lemma addEnergy_hammingSlice_eq_sum_weightBitVecs {n w : ℕ} (hw : w ∈ weightRange n) :
    Finset.addEnergy (hammingSlice n w) (hammingSlice n w) =
      ∑ a ∈ weightBitVecs n w, ∑ b ∈ weightBitVecs n w,
        ∑ g ∈ weightBitVecs n w, ∑ h ∈ weightBitVecs n w,
          if bitVecVal a + bitVecVal b ≡ bitVecVal g + bitVecVal h [MOD modulus n]
            then 1 else 0 := by
  have hstep : ∀ f : ResidueRing n → ℕ,
      ∑ x ∈ hammingSlice n w, f x = ∑ a ∈ weightBitVecs n w, f (bitVecVal a : ResidueRing n) :=
    fun f ↦ by
      rw [← Finset.sum_attach (hammingSlice n w) f, Finset.attach_eq_univ,
        ← Equiv.sum_comp (weightVecEquivHammingSlice hw)]
      simp only [coe_weightVecEquivHammingSlice_apply]
      rw [← Finset.sum_attach (weightBitVecs n w) (fun a ↦ f (bitVecVal a : ResidueRing n)),
        Finset.attach_eq_univ]
      exact (Equiv.sum_comp (Equiv.subtypeEquivRight fun _ ↦ mem_weightBitVecs_iff) _).symm
  rw [Finset.addEnergy_eq_card_filter, Finset.card_filter]; simp only [Finset.sum_product, hstep]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun h _ ↦ ?_
  simp [← Nat.cast_add, ZMod.natCast_eq_natCast_iff]
private lemma ite_modEq_le_card_admissibleCarryPairs {n w : ℕ} (hw : w ∈ weightRange n)
    {a b g h : Fin n → Fin 2} (ha : a ∈ weightBitVecs n w) (hb : b ∈ weightBitVecs n w)
    (hg : g ∈ weightBitVecs n w) (hh : h ∈ weightBitVecs n w) :
    (if bitVecVal a + bitVecVal b ≡ bitVecVal g + bitVecVal h [MOD modulus n]
      then (1 : ℝ) else 0) ≤ ((admissibleCarryPairs a b g h).card : ℝ) := by
  have hwn := mem_weightRange.mp hw; have hn := Nat.one_le_of_lt hwn
  rw [mem_weightBitVecs_iff] at ha hb hg hh
  by_cases hmod : bitVecVal a + bitVecVal b ≡ bitVecVal g + bitVecVal h [MOD modulus n]
  · simp only [hmod, ↓reduceIte]
    by_cases hs₁ : bitVecVal a + bitVecVal b = modulus n
    · rw [card_admissibleCarryPairs_eq_two_of_eq_modulus hn hs₁
        ((eq_modulus_iff_of_modEq_of_bitVecWeight_eq hw ha hb hg hh hmod).mp hs₁)]; norm_num
    · rw [card_admissibleCarryPairs_eq_one_of_modEq_of_ne_modulus
        (bitVecVal_add_lt_two_mul_modulus hwn ha hb) (bitVecVal_add_lt_two_mul_modulus hwn hg hh)
        hmod hs₁ (mt (eq_modulus_iff_of_modEq_of_bitVecWeight_eq hw ha hb hg hh hmod).mpr hs₁)]
      norm_num
  · simp only [hmod, ↓reduceIte]; positivity
/-- For every `w ∈ weightRange n`, `E(S_w) ≤ [u^w] tr(B(u)^n)`. -/
theorem addEnergy_le_coeff_trace_pow {n w : ℕ} (hw : w ∈ weightRange n) :
    (Finset.addEnergy (hammingSlice n w) (hammingSlice n w) : ℝ) ≤
      (((collisionGenMatrix (fun j : Fin 4 ↦ (MvPolynomial.X j : MvPolynomial (Fin 4) ℝ))) ^
          n).trace).coeff (diagMonomial w) := by
  rw [addEnergy_hammingSlice_eq_sum_weightBitVecs hw, coeff_trace_pow_eq_sum_admissibleCarryPairs]
  push_cast
  exact Finset.sum_le_sum fun _ ha ↦ Finset.sum_le_sum fun _ hb ↦
    Finset.sum_le_sum fun _ hg ↦ Finset.sum_le_sum fun _ hh ↦
      ite_modEq_le_card_admissibleCarryPairs hw ha hb hg hh
/-- Equality `E(S_w) = [u^w] tr(B(u)^n)` holds when `2 * w ≠ n`. -/
theorem addEnergy_eq_coeff_trace_pow_of_two_mul_ne {n w : ℕ} (hw : w ∈ weightRange n)
    (h2w : 2 * w ≠ n) :
    (Finset.addEnergy (hammingSlice n w) (hammingSlice n w) : ℝ) =
      (((collisionGenMatrix (fun j : Fin 4 ↦ (MvPolynomial.X j : MvPolynomial (Fin 4) ℝ))) ^
          n).trace).coeff (diagMonomial w) := by
  have hwn : w < n := mem_weightRange.mp hw
  rw [addEnergy_hammingSlice_eq_sum_weightBitVecs hw, coeff_trace_pow_eq_sum_admissibleCarryPairs]
  push_cast
  refine Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦
    Finset.sum_congr rfl fun g hg ↦ Finset.sum_congr rfl fun h hh ↦ ?_
  rw [mem_weightBitVecs_iff] at ha hb hg hh
  by_cases hmod : bitVecVal a + bitVecVal b ≡ bitVecVal g + bitVecVal h [MOD modulus n]
  · have hne : ∀ {x y : Fin n → Fin 2}, bitVecWeight x = w → bitVecWeight y = w →
        bitVecVal x + bitVecVal y ≠ modulus n := fun hx hy hs ↦ by
      have := bitVecWeight_add_of_bitVecVal_add_eq_modulus hs; omega
    simp [hmod, card_admissibleCarryPairs_eq_one_of_modEq_of_ne_modulus
      (bitVecVal_add_lt_two_mul_modulus hwn ha hb) (bitVecVal_add_lt_two_mul_modulus hwn hg hh)
      hmod (hne ha hb) (hne hg hh)]
  · simp [hmod, card_admissibleCarryPairs_eq_zero_of_not_modEq hmod]
/-- Equality `E(S_w) = [u^w] tr(B(u)^n)` holds if and only if `2 * w ≠ n`. -/
theorem addEnergy_eq_coeff_trace_pow_iff {n w : ℕ} (hw : w ∈ weightRange n) :
    (Finset.addEnergy (hammingSlice n w) (hammingSlice n w) : ℝ) =
      (((collisionGenMatrix (fun j : Fin 4 ↦ (MvPolynomial.X j : MvPolynomial (Fin 4) ℝ))) ^
          n).trace).coeff (diagMonomial w) ↔ 2 * w ≠ n := by
  refine ⟨fun heq h2w ↦ ?_, addEnergy_eq_coeff_trace_pow_of_two_mul_ne hw⟩
  have hn : 1 ≤ n := Nat.one_le_of_lt (mem_weightRange.mp hw)
  obtain ⟨x₀, hx₀⟩ := hammingSlice_nonempty hw
  let a₀ : Fin n → Fin 2 := ((weightVecEquivHammingSlice hw).symm ⟨x₀, hx₀⟩).1
  have ha₀ : a₀ ∈ weightBitVecs n w :=
    mem_weightBitVecs_iff.mpr ((weightVecEquivHammingSlice hw).symm ⟨x₀, hx₀⟩).2
  let b₀ := bitComplement a₀
  have hs₀ : bitVecVal a₀ + bitVecVal b₀ = modulus n := bitVecVal_add_bitComplement a₀
  have hb₀ : b₀ ∈ weightBitVecs n w := by
    have := bitVecWeight_add_of_bitVecVal_add_eq_modulus hs₀
    have := mem_weightBitVecs_iff.mp ha₀; rw [mem_weightBitVecs_iff]; omega
  rw [addEnergy_hammingSlice_eq_sum_weightBitVecs hw,
    coeff_trace_pow_eq_sum_admissibleCarryPairs] at heq; push_cast at heq
  simp only [← Finset.sum_product'] at heq
  refine (Finset.sum_lt_sum (fun t ht ↦ ?_) ⟨(a₀, b₀, a₀, b₀), ?_, ?_⟩).ne heq
  · simp only [Finset.mem_product] at ht
    exact ite_modEq_le_card_admissibleCarryPairs hw ht.1 ht.2.1 ht.2.2.1 ht.2.2.2
  · simp [ha₀, hb₀]
  · rw [hs₀, card_admissibleCarryPairs_eq_two_of_eq_modulus hn hs₀ hs₀]; simp [Nat.ModEq.rfl]
/-- Equality `E(S_w) = [u^w] tr(B(u)^n)` holds for every odd `n` and `w ∈ weightRange n`. -/
theorem addEnergy_eq_coeff_trace_pow_of_odd {n w : ℕ} (hn : Odd n) (hw : w ∈ weightRange n) :
    (Finset.addEnergy (hammingSlice n w) (hammingSlice n w) : ℝ) =
      (((collisionGenMatrix (fun j : Fin 4 ↦ (MvPolynomial.X j : MvPolynomial (Fin 4) ℝ))) ^
          n).trace).coeff (diagMonomial w) := by
  refine addEnergy_eq_coeff_trace_pow_of_two_mul_ne hw ?_; rcases hn with ⟨_, rfl⟩; omega
/-- Diagonal monomial coefficient `[u^w] Λ₀(u)^n = (n.choose w)^4 / 2^n`. -/
theorem coeff_baselinePoly_pow (n w : ℕ) :
    (baselinePoly ^ n).coeff (diagMonomial w) = (n.choose w : ℝ) ^ 4 / (2 : ℝ) ^ n := by
  have hbinom : ∀ j : Fin 4, ((1 : MvPolynomial (Fin 4) ℝ) + MvPolynomial.X j) ^ n =
      ∑ k ∈ Finset.range (n + 1), MvPolynomial.C (n.choose k : ℝ) * (MvPolynomial.X j) ^ k :=
    fun j ↦ by
      rw [add_comm, add_pow]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [one_pow, mul_one, mul_comm, ← MvPolynomial.C_eq_natCast, MvPolynomial.C_mul']
  rw [baselinePoly_def, mul_pow, ← map_pow, MvPolynomial.coeff_C_mul, ← Finset.prod_pow]
  simp_rw [hbinom, Finset.prod_univ_sum, Finset.prod_mul_distrib, ← map_prod,
    MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, coeff_prod_X_pow_fin4, diagMonomial_apply]
  by_cases hwn : w ≤ n
  · rw [Finset.sum_eq_single (fun _ : Fin 4 ↦ w)
      (fun f _ hne ↦ by simp [show ¬ ∀ j : Fin 4, w = f j from fun hall ↦
        hne (funext fun j ↦ (hall j).symm)])
      (fun h ↦ absurd (Fintype.mem_piFinset.mpr fun _ ↦ Finset.mem_range.mpr (by omega)) h)]
    simp [div_eq_mul_inv, mul_comm, inv_pow]
  · rw [Finset.sum_eq_zero fun f hf ↦ by
      have := Finset.mem_range.mp (Fintype.mem_piFinset.mp hf 0)
      simp [show ¬ ∀ j : Fin 4, w = f j from fun hall ↦ by have := hall 0; omega],
      mul_zero, Nat.choose_eq_zero_of_lt (by omega)]; norm_num
private lemma baseline_two_pow_le_modulus {n : ℕ} (hn : 1 ≤ n) (w : ℕ) :
    (n.choose w : ℝ) ^ 4 * ((2 : ℝ) ^ n)⁻¹ ≤ (n.choose w : ℝ) ^ 4 * (modulus n : ℝ)⁻¹ :=
  mul_le_mul_of_nonneg_left
    (inv_anti₀ (modulus_cast_pos hn) (modulus_cast_lt_two_pow n).le) (by positivity)
/-- Squeeze bounds `0 ≤ E(S_w) - (n.choose w)^4 * (2^n)⁻¹ ≤ [u^w] G(u)`. -/
theorem energy_sub_two_pow_baseline_bounds {n w : ℕ} (hw : w ∈ weightRange n) :
    0 ≤ (Finset.addEnergy (hammingSlice n w) (hammingSlice n w) : ℝ) -
        (n.choose w : ℝ) ^ 4 * ((2 : ℝ) ^ n)⁻¹ ∧
      (Finset.addEnergy (hammingSlice n w) (hammingSlice n w) : ℝ) -
        (n.choose w : ℝ) ^ 4 * ((2 : ℝ) ^ n)⁻¹ ≤
        (energyDiffPoly n).coeff (diagMonomial w) := by
  have hn : 1 ≤ n := Nat.one_le_of_lt (mem_weightRange.mp hw)
  have hlb_mod := card_pow_four_div_modulus_le_addEnergy hn (hammingSlice n w)
  rw [card_hammingSlice hw, div_eq_mul_inv] at hlb_mod
  have hle_base := baseline_two_pow_le_modulus hn w; have hub := addEnergy_le_coeff_trace_pow hw
  rw [energyDiffPoly_def, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_baselinePoly_pow,
    div_eq_mul_inv]
  exact ⟨by linarith, by linarith⟩
/-- Squeeze bounds `0 ≤ E(S_w) - (n.choose w)^4 * (modulus n)⁻¹ ≤ [u^w] G(u)`. -/
theorem energy_sub_modulus_baseline_bounds {n w : ℕ} (hw : w ∈ weightRange n) :
    0 ≤ (Finset.addEnergy (hammingSlice n w) (hammingSlice n w) : ℝ) -
        (n.choose w : ℝ) ^ 4 * (modulus n : ℝ)⁻¹ ∧
      (Finset.addEnergy (hammingSlice n w) (hammingSlice n w) : ℝ) -
        (n.choose w : ℝ) ^ 4 * (modulus n : ℝ)⁻¹ ≤
        (energyDiffPoly n).coeff (diagMonomial w) := by
  have hn : 1 ≤ n := Nat.one_le_of_lt (mem_weightRange.mp hw)
  have hlb_mod := card_pow_four_div_modulus_le_addEnergy hn (hammingSlice n w)
  rw [card_hammingSlice hw, div_eq_mul_inv] at hlb_mod
  have hle_base := baseline_two_pow_le_modulus hn w
  have htwo := (energy_sub_two_pow_baseline_bounds hw).2
  exact ⟨by linarith, by linarith⟩

end Papers.arxiv_2609_08056

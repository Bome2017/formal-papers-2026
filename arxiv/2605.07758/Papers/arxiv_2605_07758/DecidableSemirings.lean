module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiago Ferreira, Kevin Batz, Alexandra
   Silva, "SMT-Based Active Learning of Weighted Automata", arXiv:2605.07758,
   https://arxiv.org/abs/2605.07758. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.BitVec
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2605_07758.TropicalDecidable

/-!
# Deciding Equation Systems via SMT Encodings (Section 5)

This module completes Section 5 (`sec:decidable_semirings`, lines 922–1000) of Ferreira, Batz,
and Silva, "SMT-Based Active Learning of Weighted Automata" (`arXiv:2605.07758`), building on
`TropicalDecidable` (Section 5.1):

* **Boolean semiring `𝔹`**: propositional SAT encoding (`boolSemiring_sat_iff_propSat`) and
  `instDecidableSemiringBool`.
* **Bounded Tropical semirings `𝕋_b` (Section 5.2)**: exact QF-LIA encoding into
  `{0, ..., b + 1}` (`boundedTropical_sat_iff_liaSat`), exact QF-BV encoding into
  `BitVec (Nat.clog 2 (2 * b + 3))` with overflow-freedom (`boundedTropical_bv_no_overflow`,
  `boundedTropical_sat_iff_bvSat`), and `instDecidableSemiringBoundedTropical`.
* **Bottleneck semiring `𝔹ot` (Section 5.3)**: exact QF-LIA encoding into
  `{-2, -1, 0, 1, 2, ...} ⊆ ℤ` (`bottleneck_sat_iff_liaSat`), clamping small-model bound via
  `BottleneckSemiring.clampHom`, and genuine computable
  `instDecidableSemiringBottleneck : DecidableSemiring BottleneckSemiring`.
* **End-to-end intended-domain witnesses**: concrete non-degenerate 2-state WFAs and teachers
  witnessing joint satisfiability of the main theorems across all four semirings.
-/

public section

namespace Papers.arxiv_2605_07758

universe v

/-! ### 0. Boolean Semiring `𝔹` (Section 5, line 926) -/

section BooleanEncoding

/-- Evaluate a `BoolSemiring` term as a propositional Boolean formula (`⊕ ↦ ||`, `⊙ ↦ &&`). -/
def evalBoolProp {V : Type v} (ρ : V → Bool) : SemiringTerm BoolSemiring V → Bool
  | .const s => s.val
  | .var x => ρ x
  | .add t₁ t₂ => evalBoolProp ρ t₁ || evalBoolProp ρ t₂
  | .mul t₁ t₂ => evalBoolProp ρ t₁ && evalBoolProp ρ t₂

/-- Satisfaction of an equation system over `𝔹` as a propositional formula. -/
def SatisfiesBoolProp {V : Type v} (ρ : V → Bool) : EquationSystem BoolSemiring V → Prop
  | .eq l r => evalBoolProp ρ l = evalBoolProp ρ r
  | .and φ₁ φ₂ => SatisfiesBoolProp ρ φ₁ ∧ SatisfiesBoolProp ρ φ₂

private theorem evalBoolProp_eq_val {V : Type v} (ρ : V → BoolSemiring)
    (t : SemiringTerm BoolSemiring V) :
    evalBoolProp (fun x ↦ (ρ x).val) t = (t.eval ρ).val := by
  induction t with
  | const s => simp [evalBoolProp]
  | var x => simp [evalBoolProp]
  | add t₁ t₂ ih₁ ih₂ => simp [evalBoolProp, ih₁, ih₂]
  | mul t₁ t₂ ih₁ ih₂ => simp [evalBoolProp, ih₁, ih₂]

/-- **Section 5 (line 926)**: an equation system over `BoolSemiring` is satisfiable iff its
propositional SAT encoding is satisfiable. -/
theorem boolSemiring_sat_iff_propSat {V : Type v} (φ : EquationSystem BoolSemiring V) :
    φ.IsSatisfiable ↔ ∃ ρ : V → Bool, SatisfiesBoolProp ρ φ := by
  rw [EquationSystem.isSatisfiable_iff]
  have hiff : ∀ ρ : V → BoolSemiring,
      φ.Satisfies ρ ↔ SatisfiesBoolProp (fun x ↦ (ρ x).val) φ := by
    intro ρ
    induction φ with
    | eq l r =>
      simp only [EquationSystem.satisfies_eq, SatisfiesBoolProp, evalBoolProp_eq_val]
      exact ⟨congrArg BoolSemiring.val, BoolSemiring.ext⟩
    | and φ₁ φ₂ ih₁ ih₂ =>
      simp [SatisfiesBoolProp, ih₁, ih₂]
  constructor
  · rintro ⟨ρ, hρ⟩
    exact ⟨fun x ↦ (ρ x).val, (hiff ρ).mp hρ⟩
  · rintro ⟨ρ, hρ⟩
    refine ⟨fun x ↦ ⟨ρ x⟩, (hiff (fun x ↦ ⟨ρ x⟩)).mpr hρ⟩

/-- The Boolean semiring `𝔹` is decidable (computable `SAT` via finite enumeration). -/
instance instDecidableSemiringBool : DecidableSemiring BoolSemiring := by
  let _ : Primcodable (EquationSystem BoolSemiring ℕ) := instPrimcodableEquationSystem
  refine decidableSemiringOfSmallModel inferInstance
    BoolSemiring.primrec₂_add BoolSemiring.primrec₂_mul
    (fun _ ↦ [0, 1]) (Primrec.const [0, 1]) fun φ hsat ↦ ?_
  obtain ⟨ρ, hρ⟩ := φ.isSatisfiable_iff.mp hsat
  refine ⟨ρ, hρ, fun x _ ↦ ?_⟩
  cases hv : (ρ x).val with
  | false =>
    have h0 : ρ x = 0 := by ext; exact hv
    rw [h0]; exact List.mem_cons_self
  | true =>
    have h1 : ρ x = 1 := by ext; exact hv
    rw [h1]; exact List.mem_cons_of_mem 0 List.mem_cons_self

end BooleanEncoding

/-! ### 2. Bounded Tropical Semirings `𝕋_b` (Section 5.2, lines 946–971) -/

section BoundedTropicalEncoding

/-- QF-LIA encoding of `BoundedTropical b` into `{0, ..., b, b + 1} ⊆ ℕ` (Section 5.2,
lines 953–960): `t ⊕ t' = min t t'` and `t ⊙ t' = min (t + t') (b + 1)`. -/
def evalBoundedTropicalLia (b : ℕ) {V : Type v} (ρ : V → ℕ) :
    SemiringTerm (BoundedTropical b) V → ℕ
  | .const s => s.val.val
  | .var x => ρ x
  | .add t₁ t₂ => min (evalBoundedTropicalLia b ρ t₁) (evalBoundedTropicalLia b ρ t₂)
  | .mul t₁ t₂ => min (evalBoundedTropicalLia b ρ t₁ + evalBoundedTropicalLia b ρ t₂) (b + 1)

/-- Satisfaction of the QF-LIA encoding of a `BoundedTropical b` equation system over
`{0, ..., b + 1}` (Section 5.2, lines 953–960). -/
def SatisfiesBoundedTropicalLia (b : ℕ) {V : Type v} (ρ : V → ℕ)
    (φ : EquationSystem (BoundedTropical b) V) : Prop :=
  (∀ x : V, ρ x ≤ b + 1) ∧
    (∀ p ∈ φ.toList, evalBoundedTropicalLia b ρ p.1 = evalBoundedTropicalLia b ρ p.2)

private theorem evalBoundedTropicalLia_val (b : ℕ) {V : Type v} (ρ : V → BoundedTropical b)
    (t : SemiringTerm (BoundedTropical b) V) :
    evalBoundedTropicalLia b (fun x ↦ (ρ x).val.val) t = (t.eval ρ).val.val := by
  induction t with
  | const s => simp [evalBoundedTropicalLia]
  | var x => simp [evalBoundedTropicalLia]
  | add t₁ t₂ ih₁ ih₂ => simp [evalBoundedTropicalLia, ih₁, ih₂]
  | mul t₁ t₂ ih₁ ih₂ => simp [evalBoundedTropicalLia, ih₁, ih₂]

/-- **Section 5.2 (QF-LIA encoding, lines 953–960)**: an equation system over `BoundedTropical b`
is satisfiable iff its QF-LIA encoding into `{0, ..., b + 1}` is satisfiable. -/
theorem boundedTropical_sat_iff_liaSat (b : ℕ) {V : Type v}
    (φ : EquationSystem (BoundedTropical b) V) :
    φ.IsSatisfiable ↔ ∃ ρ : V → ℕ, SatisfiesBoundedTropicalLia b ρ φ := by
  rw [EquationSystem.isSatisfiable_iff]
  constructor
  · rintro ⟨ρ, hρ⟩
    refine ⟨fun x ↦ (ρ x).val.val, fun x ↦ Nat.le_of_lt_succ (ρ x).val.isLt, fun p hp ↦ ?_⟩
    rw [evalBoundedTropicalLia_val, evalBoundedTropicalLia_val]
    exact congrArg (fun z : BoundedTropical b ↦ z.val.val)
      ((φ.satisfies_iff_forall_toList ρ).mp hρ p hp)
  · rintro ⟨ρ, hdom, heqs⟩
    let ρ' : V → BoundedTropical b := fun x ↦ ⟨⟨ρ x, Nat.lt_succ_of_le (hdom x)⟩⟩
    refine ⟨ρ', (φ.satisfies_iff_forall_toList ρ').mpr fun p hp ↦ ?_⟩
    apply BoundedTropical.ext; apply Fin.ext
    rw [← evalBoundedTropicalLia_val, ← evalBoundedTropicalLia_val]
    exact heqs p hp

/-- Required bit-vector width `l = ⌈log₂(2b + 3)⌉` for overflow-free `QF-BV` encoding of
`BoundedTropical b` (Section 5.2, line 970). -/
def bvWidth (b : ℕ) : ℕ := Nat.clog 2 (2 * b + 3)

/-- **Section 5.2 (Overflow-Freedom, line 970)**: `2(b + 1) < 2 ^ bvWidth b`, so intermediate
sums `x + y` for `x, y ∈ {0, ..., b + 1}` never overflow `BitVec (bvWidth b)`. -/
theorem boundedTropical_bv_no_overflow (b : ℕ) (x y : BoundedTropical b) :
    x.val.val + y.val.val < 2 ^ bvWidth b := by
  have hpow : 2 * b + 3 ≤ 2 ^ bvWidth b := Nat.le_pow_clog (by omega) (2 * b + 3)
  have hx : x.val.val ≤ b + 1 := Nat.le_of_lt_succ x.val.isLt
  have hy : y.val.val ≤ b + 1 := Nat.le_of_lt_succ y.val.isLt
  omega

/-- Unsigned bit-vector encoding of `BoundedTropical b` in `BitVec (bvWidth b)`. -/
def encodeBoundedTropicalBV (b : ℕ) (x : BoundedTropical b) : BitVec (bvWidth b) :=
  BitVec.ofNat (bvWidth b) x.val.val

/-- Unsigned bit-vector minimum (Section 5.2, line 966). -/
def boundedTropicalBVAdd {l : ℕ} (u v : BitVec l) : BitVec l :=
  if u ≤ v then u else v

/-- Unsigned bit-vector truncated addition `min (u + v) (b + 1)` (Section 5.2, line 967). -/
def boundedTropicalBVMul (b : ℕ) (u v : BitVec (bvWidth b)) : BitVec (bvWidth b) :=
  boundedTropicalBVAdd (u + v) (BitVec.ofNat (bvWidth b) (b + 1))

theorem encodeBoundedTropicalBV_toNat (b : ℕ) (x : BoundedTropical b) :
    (encodeBoundedTropicalBV b x).toNat = x.val.val := by
  have hlt : x.val.val < 2 ^ bvWidth b := by
    have hpow : 2 * b + 3 ≤ 2 ^ bvWidth b := Nat.le_pow_clog (by omega) (2 * b + 3)
    have hx : x.val.val ≤ b + 1 := Nat.le_of_lt_succ x.val.isLt
    omega
  simp [encodeBoundedTropicalBV, Nat.mod_eq_of_lt hlt]

theorem encodeBoundedTropicalBV_add (b : ℕ) (x y : BoundedTropical b) :
    encodeBoundedTropicalBV b (x + y) =
      boundedTropicalBVAdd (encodeBoundedTropicalBV b x) (encodeBoundedTropicalBV b y) := by
  apply BitVec.eq_of_toNat_eq
  rw [encodeBoundedTropicalBV_toNat, BoundedTropical.val_add]
  simp only [boundedTropicalBVAdd]
  split_ifs with h
  · have hnat : x.val.val ≤ y.val.val := by
      simpa [BitVec.le_def, encodeBoundedTropicalBV_toNat] using h
    rw [encodeBoundedTropicalBV_toNat, Nat.min_eq_left hnat]
  · have hnat : ¬ x.val.val ≤ y.val.val := by
      simpa [BitVec.le_def, encodeBoundedTropicalBV_toNat] using h
    rw [encodeBoundedTropicalBV_toNat, Nat.min_eq_right (by omega)]

theorem encodeBoundedTropicalBV_mul (b : ℕ) (x y : BoundedTropical b) :
    encodeBoundedTropicalBV b (x * y) =
      boundedTropicalBVMul b (encodeBoundedTropicalBV b x) (encodeBoundedTropicalBV b y) := by
  have hsum_lt : x.val.val + y.val.val < 2 ^ bvWidth b := boundedTropical_bv_no_overflow b x y
  have hb_lt : b + 1 < 2 ^ bvWidth b := by
    have hpow : 2 * b + 3 ≤ 2 ^ bvWidth b := Nat.le_pow_clog (by omega) (2 * b + 3)
    omega
  have hadd_toNat : (encodeBoundedTropicalBV b x + encodeBoundedTropicalBV b y).toNat =
      x.val.val + y.val.val := by
    rw [BitVec.toNat_add, encodeBoundedTropicalBV_toNat, encodeBoundedTropicalBV_toNat,
      Nat.mod_eq_of_lt hsum_lt]
  have hb_toNat : (BitVec.ofNat (bvWidth b) (b + 1)).toNat = b + 1 := by
    simp [Nat.mod_eq_of_lt hb_lt]
  apply BitVec.eq_of_toNat_eq
  rw [encodeBoundedTropicalBV_toNat, BoundedTropical.val_mul]
  simp only [boundedTropicalBVMul, boundedTropicalBVAdd]
  split_ifs with h
  · have hnat : x.val.val + y.val.val ≤ b + 1 := by
      simpa [BitVec.le_def, hadd_toNat, hb_toNat] using h
    rw [hadd_toNat, Nat.min_eq_left hnat]
  · have hnat : ¬ x.val.val + y.val.val ≤ b + 1 := by
      simpa [BitVec.le_def, hadd_toNat, hb_toNat] using h
    rw [hb_toNat, Nat.min_eq_right (by omega)]

/-- Evaluate a `BoundedTropical b` term via its `QF-BV` encoding in `BitVec (bvWidth b)`. -/
def evalBoundedTropicalBV (b : ℕ) {V : Type v} (ρ : V → BitVec (bvWidth b)) :
    SemiringTerm (BoundedTropical b) V → BitVec (bvWidth b)
  | .const s => encodeBoundedTropicalBV b s
  | .var x => ρ x
  | .add t₁ t₂ =>
    boundedTropicalBVAdd (evalBoundedTropicalBV b ρ t₁) (evalBoundedTropicalBV b ρ t₂)
  | .mul t₁ t₂ =>
    boundedTropicalBVMul b (evalBoundedTropicalBV b ρ t₁) (evalBoundedTropicalBV b ρ t₂)

/-- Satisfaction of the `QF-BV` encoding over `BitVec (bvWidth b)` with domain constraint
`u ≤ b + 1` (Section 5.2, lines 962–971). -/
def SatisfiesBoundedTropicalBV (b : ℕ) {V : Type v} (ρ : V → BitVec (bvWidth b))
    (φ : EquationSystem (BoundedTropical b) V) : Prop :=
  (∀ x : V, ρ x ≤ BitVec.ofNat (bvWidth b) (b + 1)) ∧
    (∀ p ∈ φ.toList, evalBoundedTropicalBV b ρ p.1 = evalBoundedTropicalBV b ρ p.2)

private theorem evalBoundedTropicalBV_encode (b : ℕ) {V : Type v} (ρ : V → BoundedTropical b)
    (t : SemiringTerm (BoundedTropical b) V) :
    evalBoundedTropicalBV b (fun x ↦ encodeBoundedTropicalBV b (ρ x)) t =
      encodeBoundedTropicalBV b (t.eval ρ) := by
  induction t with
  | const s => simp [evalBoundedTropicalBV]
  | var x => simp [evalBoundedTropicalBV]
  | add t₁ t₂ ih₁ ih₂ => simp [evalBoundedTropicalBV, ih₁, ih₂, encodeBoundedTropicalBV_add]
  | mul t₁ t₂ ih₁ ih₂ => simp [evalBoundedTropicalBV, ih₁, ih₂, encodeBoundedTropicalBV_mul]

/-- **Section 5.2 (QF-BV encoding, lines 962–971)**: an equation system over `BoundedTropical b`
is satisfiable iff its overflow-free bit-vector encoding in `BitVec ⌈log₂(2b + 3)⌉` is
satisfiable. -/
theorem boundedTropical_sat_iff_bvSat (b : ℕ) {V : Type v}
    (φ : EquationSystem (BoundedTropical b) V) :
    φ.IsSatisfiable ↔ ∃ ρ : V → BitVec (bvWidth b), SatisfiesBoundedTropicalBV b ρ φ := by
  rw [EquationSystem.isSatisfiable_iff]
  have hb_lt : b + 1 < 2 ^ bvWidth b := by
    have hpow : 2 * b + 3 ≤ 2 ^ bvWidth b := Nat.le_pow_clog (by omega) (2 * b + 3)
    omega
  have hb_toNat : (BitVec.ofNat (bvWidth b) (b + 1)).toNat = b + 1 := by
    simp [Nat.mod_eq_of_lt hb_lt]
  constructor
  · rintro ⟨ρ, hρ⟩
    refine ⟨fun x ↦ encodeBoundedTropicalBV b (ρ x), ?_, fun p hp ↦ ?_⟩
    · intro x
      rw [BitVec.le_def, encodeBoundedTropicalBV_toNat, hb_toNat]
      exact Nat.le_of_lt_succ (ρ x).val.isLt
    · rw [evalBoundedTropicalBV_encode, evalBoundedTropicalBV_encode]
      exact congrArg (encodeBoundedTropicalBV b) ((φ.satisfies_iff_forall_toList ρ).mp hρ p hp)
  · rintro ⟨ρ, hdom, heqs⟩
    have hdom_nat : ∀ x, (ρ x).toNat ≤ b + 1 := fun x ↦ by
      simpa [BitVec.le_def, hb_toNat] using hdom x
    let ρ' : V → BoundedTropical b := fun x ↦ ⟨⟨(ρ x).toNat, Nat.lt_succ_of_le (hdom_nat x)⟩⟩
    have hback : (fun x ↦ encodeBoundedTropicalBV b (ρ' x)) = ρ := by
      funext x
      apply BitVec.eq_of_toNat_eq
      rw [encodeBoundedTropicalBV_toNat]
    refine ⟨ρ', (φ.satisfies_iff_forall_toList ρ').mpr fun p hp ↦ ?_⟩
    have h1 := evalBoundedTropicalBV_encode b ρ' p.1
    have h2 := evalBoundedTropicalBV_encode b ρ' p.2
    rw [hback] at h1 h2
    have he := heqs p hp
    rw [h1, h2] at he
    have hnat := congrArg BitVec.toNat he
    rw [encodeBoundedTropicalBV_toNat, encodeBoundedTropicalBV_toNat] at hnat
    exact BoundedTropical.ext (Fin.ext hnat)

/-- Every bounded tropical semiring `𝕋_b` is decidable (computable `SAT` via finite
enumeration). -/
instance instDecidableSemiringBoundedTropical (b : ℕ) :
    DecidableSemiring (BoundedTropical b) := by
  let _ : Primcodable (EquationSystem (BoundedTropical b) ℕ) := instPrimcodableEquationSystem
  let dom : List (BoundedTropical b) := List.ofFn fun k : Fin (b + 2) ↦ ⟨k⟩
  refine decidableSemiringOfSmallModel inferInstance
    (BoundedTropical.primrec₂_add b) (BoundedTropical.primrec₂_mul b)
    (fun _ ↦ dom) (Primrec.const dom) fun φ hsat ↦ ?_
  obtain ⟨ρ, hρ⟩ := φ.isSatisfiable_iff.mp hsat
  exact ⟨ρ, hρ, fun x _ ↦ by
    rw [List.mem_ofFn]
    exact ⟨(ρ x).val, rfl⟩⟩

end BoundedTropicalEncoding

/-! ### 3. Bottleneck Semiring `𝔹ot` (Section 5.3, lines 972–989) -/

section BottleneckEncoding

/-- Encode `BottleneckSemiring = ℕ ∪ {-∞, ∞}` into `{-2, -1, 0, 1, 2, ...} ⊆ ℤ`, sending
`-∞ ↦ -2`, `+∞ ↦ -1`, and `n ↦ n` (Section 5.3, line 978). -/
def encodeBottleneck : BottleneckSemiring → ℤ
  | .negInfty => -2
  | .posInfty => -1
  | .nat n => (n : ℤ)

/-- Decode an integer `z ≥ -2` back into `BottleneckSemiring`. -/
def decodeBottleneck (z : ℤ) : BottleneckSemiring :=
  if z = -2 then .negInfty
  else if z = -1 then .posInfty
  else .nat z.toNat

/-- QF-LIA encoding of bottleneck addition `⊕ = max` (Section 5.3, lines 980–983). -/
def bottleneckLiaAdd (t t' : ℤ) : ℤ :=
  if t = -1 ∨ t' = -1 then -1
  else if t = -2 then t'
  else if t' = -2 then t
  else max t t'

/-- QF-LIA encoding of bottleneck multiplication `⊙ = min` (Section 5.3, lines 984–987). -/
def bottleneckLiaMul (t t' : ℤ) : ℤ :=
  if t = -2 ∨ t' = -2 then -2
  else if t = -1 then t'
  else if t' = -1 then t
  else min t t'

theorem encodeBottleneck_ge_neg_two (x : BottleneckSemiring) : -2 ≤ encodeBottleneck x := by
  cases x <;> simp [encodeBottleneck]

theorem decodeBottleneck_encodeBottleneck (x : BottleneckSemiring) :
    decodeBottleneck (encodeBottleneck x) = x := by
  cases x with
  | negInfty => rfl
  | posInfty => rfl
  | nat n =>
    simp only [encodeBottleneck, decodeBottleneck]
    have h1 : (n : ℤ) ≠ -2 := by omega
    have h2 : (n : ℤ) ≠ -1 := by omega
    simp [h1, h2]

theorem encodeBottleneck_decodeBottleneck {z : ℤ} (hz : -2 ≤ z) :
    encodeBottleneck (decodeBottleneck z) = z := by
  by_cases h2 : z = -2
  · subst h2; rfl
  · by_cases h1 : z = -1
    · subst h1; rfl
    · simp only [decodeBottleneck, h2, h1, ↓reduceIte, encodeBottleneck]
      omega

/-- Homomorphism property for QF-LIA bottleneck addition (Section 5.3, lines 980–983). -/
theorem encodeBottleneck_add (x y : BottleneckSemiring) :
    encodeBottleneck (x + y) = bottleneckLiaAdd (encodeBottleneck x) (encodeBottleneck y) := by
  rw [BottleneckSemiring.add_eq_max]
  cases x with
  | negInfty =>
    rw [max_eq_right (BottleneckSemiring.negInfty_le y)]
    cases y with
    | negInfty => rfl
    | posInfty => rfl
    | nat n =>
      have hn1 : (n : ℤ) ≠ -1 := by omega
      simp [encodeBottleneck, bottleneckLiaAdd, hn1]
  | posInfty =>
    rw [max_eq_left (BottleneckSemiring.le_posInfty y)]
    cases y <;> simp [encodeBottleneck, bottleneckLiaAdd]
  | nat m =>
    have hm1 : (m : ℤ) ≠ -1 := by omega
    have hm2 : (m : ℤ) ≠ -2 := by omega
    cases y with
    | negInfty =>
      rw [max_eq_left (BottleneckSemiring.negInfty_le _)]
      simp [encodeBottleneck, bottleneckLiaAdd, hm1, hm2]
    | posInfty =>
      rw [max_eq_right (BottleneckSemiring.le_posInfty _)]
      simp [encodeBottleneck, bottleneckLiaAdd]
    | nat n =>
      have hn1 : (n : ℤ) ≠ -1 := by omega
      have hn2 : (n : ℤ) ≠ -2 := by omega
      rw [max_def]
      simp only [BottleneckSemiring.nat_le_nat_iff]
      split_ifs <;> simp [encodeBottleneck, bottleneckLiaAdd, hm1, hm2, hn1, hn2] <;> omega

/-- Homomorphism property for QF-LIA bottleneck multiplication (Section 5.3, lines 984–987). -/
theorem encodeBottleneck_mul (x y : BottleneckSemiring) :
    encodeBottleneck (x * y) = bottleneckLiaMul (encodeBottleneck x) (encodeBottleneck y) := by
  rw [BottleneckSemiring.mul_eq_min]
  cases x with
  | negInfty =>
    rw [min_eq_left (BottleneckSemiring.negInfty_le y)]
    cases y <;> simp [encodeBottleneck, bottleneckLiaMul]
  | posInfty =>
    rw [min_eq_right (BottleneckSemiring.le_posInfty y)]
    cases y with
    | negInfty => rfl
    | posInfty => rfl
    | nat n =>
      have hn2 : (n : ℤ) ≠ -2 := by omega
      simp [encodeBottleneck, bottleneckLiaMul, hn2]
  | nat m =>
    have hm1 : (m : ℤ) ≠ -1 := by omega
    have hm2 : (m : ℤ) ≠ -2 := by omega
    cases y with
    | negInfty =>
      rw [min_eq_right (BottleneckSemiring.negInfty_le _)]
      simp [encodeBottleneck, bottleneckLiaMul]
    | posInfty =>
      rw [min_eq_left (BottleneckSemiring.le_posInfty _)]
      simp [encodeBottleneck, bottleneckLiaMul, hm1, hm2]
    | nat n =>
      have hn1 : (n : ℤ) ≠ -1 := by omega
      have hn2 : (n : ℤ) ≠ -2 := by omega
      rw [min_def]
      simp only [BottleneckSemiring.nat_le_nat_iff]
      split_ifs <;> simp [encodeBottleneck, bottleneckLiaMul, hm1, hm2, hn1, hn2] <;> omega

/-- Evaluate a `BottleneckSemiring` term via its QF-LIA encoding over `ℤ`. -/
def evalBottleneckLia {V : Type v} (ρ : V → ℤ) : SemiringTerm BottleneckSemiring V → ℤ
  | .const s => encodeBottleneck s
  | .var x => ρ x
  | .add t₁ t₂ => bottleneckLiaAdd (evalBottleneckLia ρ t₁) (evalBottleneckLia ρ t₂)
  | .mul t₁ t₂ => bottleneckLiaMul (evalBottleneckLia ρ t₁) (evalBottleneckLia ρ t₂)

/-- QF-LIA satisfaction of a bottleneck equation system under `ρ : V → ℤ` with domain
`∀ x, -2 ≤ ρ x` (Section 5.3, lines 978–988). -/
def SatisfiesBottleneckLia {V : Type v} (ρ : V → ℤ)
    (φ : EquationSystem BottleneckSemiring V) : Prop :=
  (∀ x : V, -2 ≤ ρ x) ∧
    (∀ p ∈ φ.toList, evalBottleneckLia ρ p.1 = evalBottleneckLia ρ p.2)

private theorem evalBottleneckLia_encode {V : Type v} (ρ : V → BottleneckSemiring)
    (t : SemiringTerm BottleneckSemiring V) :
    evalBottleneckLia (fun x ↦ encodeBottleneck (ρ x)) t = encodeBottleneck (t.eval ρ) := by
  induction t with
  | const s => simp [evalBottleneckLia]
  | var x => simp [evalBottleneckLia]
  | add t₁ t₂ ih₁ ih₂ =>
    rw [evalBottleneckLia, ih₁, ih₂, SemiringTerm.eval_add, encodeBottleneck_add]
  | mul t₁ t₂ ih₁ ih₂ =>
    rw [evalBottleneckLia, ih₁, ih₂, SemiringTerm.eval_mul, encodeBottleneck_mul]

/-- **Section 5.3 (lines 972–989)**: an equation system over the Bottleneck semiring `𝔹ot` is
satisfiable iff its QF-LIA encoding over `ℤ` (with domain `z ≥ -2`) is satisfiable. -/
theorem bottleneck_sat_iff_liaSat {V : Type v} (φ : EquationSystem BottleneckSemiring V) :
    φ.IsSatisfiable ↔ ∃ ρ : V → ℤ, SatisfiesBottleneckLia ρ φ := by
  rw [EquationSystem.isSatisfiable_iff]
  constructor
  · rintro ⟨ρ, hρ⟩
    refine ⟨fun x ↦ encodeBottleneck (ρ x), fun x ↦ encodeBottleneck_ge_neg_two (ρ x), ?_⟩
    intro p hp
    rw [evalBottleneckLia_encode, evalBottleneckLia_encode]
    exact congrArg encodeBottleneck ((φ.satisfies_iff_forall_toList ρ).mp hρ p hp)
  · rintro ⟨ρ, hdom, heqs⟩
    refine ⟨fun x ↦ decodeBottleneck (ρ x), (φ.satisfies_iff_forall_toList _).mpr fun p hp ↦ ?_⟩
    have heq_enc : (fun x ↦ encodeBottleneck (decodeBottleneck (ρ x))) = ρ := by
      funext x; exact encodeBottleneck_decodeBottleneck (hdom x)
    have h1 := evalBottleneckLia_encode (fun x ↦ decodeBottleneck (ρ x)) p.1
    have h2 := evalBottleneckLia_encode (fun x ↦ decodeBottleneck (ρ x)) p.2
    rw [heq_enc] at h1 h2
    have he := heqs p hp
    rw [h1, h2] at he
    have := congrArg decodeBottleneck he
    rwa [decodeBottleneck_encodeBottleneck, decodeBottleneck_encodeBottleneck] at this

/-- Maximum finite natural-number constant in a `BottleneckSemiring` term. -/
def bottleneckTermMaxConst : SemiringTerm BottleneckSemiring ℕ → ℕ
  | .const (.nat n) => n
  | .const _ => 0
  | .var _ => 0
  | .add t₁ t₂ => max (bottleneckTermMaxConst t₁) (bottleneckTermMaxConst t₂)
  | .mul t₁ t₂ => max (bottleneckTermMaxConst t₁) (bottleneckTermMaxConst t₂)

/-- Maximum finite natural-number constant in a `BottleneckSemiring` equation system. -/
def bottleneckSysMaxConst : EquationSystem BottleneckSemiring ℕ → ℕ
  | .eq l r => max (bottleneckTermMaxConst l) (bottleneckTermMaxConst r)
  | .and φ₁ φ₂ => max (bottleneckSysMaxConst φ₁) (bottleneckSysMaxConst φ₂)

private theorem eval_clampHom_of_maxConst_le {M : ℕ} (ρ : ℕ → BottleneckSemiring)
    (t : SemiringTerm BottleneckSemiring ℕ) (hM : bottleneckTermMaxConst t ≤ M) :
    t.eval (fun v ↦ BottleneckSemiring.clampHom M (ρ v)) =
      BottleneckSemiring.clampHom M (t.eval ρ) := by
  induction t with
  | const c =>
    cases c with
    | negInfty => simp
    | posInfty => simp
    | nat n =>
      simp only [SemiringTerm.eval_const]
      exact (BottleneckSemiring.clampHom_nat_of_le hM).symm
  | var v => simp
  | add t₁ t₂ ih₁ ih₂ =>
    simp only [bottleneckTermMaxConst] at hM
    simp only [SemiringTerm.eval_add, map_add,
      ih₁ ((le_max_left _ _).trans hM), ih₂ ((le_max_right _ _).trans hM)]
  | mul t₁ t₂ ih₁ ih₂ =>
    simp only [bottleneckTermMaxConst] at hM
    simp only [SemiringTerm.eval_mul, map_mul,
      ih₁ ((le_max_left _ _).trans hM), ih₂ ((le_max_right _ _).trans hM)]

/-- **Small-Model Property for `BottleneckSemiring`**: clamping any solution at
`M = bottleneckSysMaxConst φ` via `BottleneckSemiring.clampHom M` preserves satisfaction and maps
every variable into `{ -∞, +∞, 0, ..., M }`. -/
theorem bottleneck_small_model (φ : EquationSystem BottleneckSemiring ℕ) (hsat : φ.IsSatisfiable) :
    ∃ ρ : ℕ → BottleneckSemiring, φ.Satisfies ρ ∧
      ∀ v, ρ v = .negInfty ∨ ρ v = .posInfty ∨
        ∃ n ≤ bottleneckSysMaxConst φ, ρ v = .nat n := by
  obtain ⟨ρ₀, hρ₀⟩ := φ.isSatisfiable_iff.mp hsat
  let M := bottleneckSysMaxConst φ
  refine ⟨fun v ↦ BottleneckSemiring.clampHom M (ρ₀ v), ?_, ?_⟩
  · have haux : ∀ ψ : EquationSystem BottleneckSemiring ℕ,
        bottleneckSysMaxConst ψ ≤ M → ψ.Satisfies ρ₀ →
        ψ.Satisfies (fun v ↦ BottleneckSemiring.clampHom M (ρ₀ v)) := by
      intro ψ hψ hsatψ
      induction ψ with
      | eq l r =>
        simp only [bottleneckSysMaxConst] at hψ
        simp only [EquationSystem.satisfies_eq] at hsatψ ⊢
        rw [eval_clampHom_of_maxConst_le ρ₀ l ((le_max_left _ _).trans hψ),
            eval_clampHom_of_maxConst_le ρ₀ r ((le_max_right _ _).trans hψ), hsatψ]
      | and ψ₁ ψ₂ ih₁ ih₂ =>
        simp only [bottleneckSysMaxConst] at hψ
        rw [EquationSystem.satisfies_and] at hsatψ ⊢
        exact ⟨ih₁ ((le_max_left _ _).trans hψ) hsatψ.1,
               ih₂ ((le_max_right _ _).trans hψ) hsatψ.2⟩
    exact haux φ le_rfl hρ₀
  · intro v
    dsimp only
    cases hv : ρ₀ v with
    | negInfty => left; simp
    | posInfty => right; left; simp
    | nat n => right; right; exact ⟨min n M, Nat.min_le_right n M, by simp⟩

/-- `bottleneckSysMaxConst` is primitive recursive. -/
theorem primrec_bottleneckSysMaxConst :
    @Primrec (EquationSystem BottleneckSemiring ℕ) ℕ instPrimcodableEquationSystem _
      bottleneckSysMaxConst := by
  let _ : Primcodable (SemiringTerm BottleneckSemiring ℕ) := instPrimcodableSemiringTerm
  let _ : Primcodable (EquationSystem BottleneckSemiring ℕ) := instPrimcodableEquationSystem
  have hconstVal : Primrec fun c : BottleneckSemiring ↦
      match c with | .nat n => n | _ => 0 := by
    have h : Primrec fun c : BottleneckSemiring ↦
        ((BottleneckSemiring.toOptionEquiv c).bind id).getD 0 :=
      Primrec.option_getD.comp
        (Primrec.option_bind (Primrec.of_equiv (e := BottleneckSemiring.toOptionEquiv))
          (Primrec.to₂ Primrec.snd))
        (Primrec.const 0)
    refine h.of_eq fun c ↦ ?_
    cases c <;> rfl
  have htermMax : Primrec bottleneckTermMaxConst := by
    have h2 : Primrec₂ fun (_ : Unit) (t : SemiringTerm BottleneckSemiring ℕ) ↦
        bottleneckTermMaxConst t :=
      SemiringTerm.primrec₂_rec
        (Primrec.to₂ <| hconstVal.comp Primrec.snd)
        (Primrec.to₂ <| Primrec.const 0)
        (Primrec.to₂ <| Primrec.nat_max.comp
          (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
        (Primrec.to₂ <| Primrec.nat_max.comp
          (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
        (fun _ c ↦ by cases c <;> rfl) (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
    exact h2.comp (Primrec.const ()) Primrec.id
  have h2 : Primrec₂ fun (_ : Unit) (φ : EquationSystem BottleneckSemiring ℕ) ↦
      bottleneckSysMaxConst φ :=
    EquationSystem.primrec₂_rec
      (Primrec.to₂ <| Primrec.nat_max.comp
        (htermMax.comp (Primrec.fst.comp Primrec.snd))
        (htermMax.comp (Primrec.snd.comp Primrec.snd)))
      (Primrec.to₂ <| Primrec.nat_max.comp
        (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
      (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
  exact h2.comp (Primrec.const ()) Primrec.id

/-- **Section 5.3**: the infinite Bottleneck semiring `𝔹ot` is a `DecidableSemiring` with a
genuinely computable (primitive-recursive) equation solver proved under standard Lean axioms. -/
instance instDecidableSemiringBottleneck : DecidableSemiring BottleneckSemiring := by
  let _ : Primcodable (EquationSystem BottleneckSemiring ℕ) := instPrimcodableEquationSystem
  let cand : EquationSystem BottleneckSemiring ℕ → List BottleneckSemiring := fun φ ↦
    .negInfty :: .posInfty :: (List.range (bottleneckSysMaxConst φ + 1)).map .nat
  have hnat : Primrec BottleneckSemiring.nat :=
    (Primrec.of_equiv_symm (e := BottleneckSemiring.toOptionEquiv)).comp
      (Primrec.option_some.comp Primrec.option_some)
  have hcand : Primrec cand :=
    Primrec.list_cons.comp (Primrec.const BottleneckSemiring.negInfty)
      (Primrec.list_cons.comp (Primrec.const BottleneckSemiring.posInfty)
        (Primrec.list_map
          (Primrec.list_range.comp (Primrec.succ.comp primrec_bottleneckSysMaxConst))
          (hnat.comp Primrec.snd).to₂))
  refine decidableSemiringOfSmallModel inferInstance
    BottleneckSemiring.primrec₂_add BottleneckSemiring.primrec₂_mul cand hcand ?_
  intro φ hsat
  obtain ⟨ρ, hρsat, hρb⟩ := bottleneck_small_model φ hsat
  refine ⟨ρ, hρsat, fun v _ ↦ ?_⟩
  rcases hρb v with h0 | h1 | ⟨n, hn, hval⟩
  · rw [h0]; exact List.mem_cons_self
  · rw [h1]; exact List.mem_cons_of_mem _ List.mem_cons_self
  · refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_)
    exact List.mem_map.mpr ⟨n, List.mem_range.mpr (Nat.lt_succ_of_le hn), hval.symm⟩

end BottleneckEncoding

/-! ### 4. End-to-End Intended-Domain Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Canonical (classical) teacher for any weighted language `ℒ`. -/
noncomputable def canonicalTeacher {S : Type*} {α : Type*} [Semiring S]
    (L : List α → S) : Teacher S α L := by
  classical
  exact
    { out := L
      eq := fun H ↦
        if h : H.semantics = L then none
        else some (Classical.choose (Function.ne_iff.mp h))
      out_eq := fun _ ↦ rfl
      eq_none_iff := fun H ↦ by
        by_cases h : H.semantics = L
        · simp only [h, ↓reduceDIte]
        · simp only [h, ↓reduceDIte, reduceCtorEq]
      eq_some := fun H w hw ↦ by
        by_cases h : H.semantics = L
        · simp only [h, ↓reduceDIte, reduceCtorEq] at hw
        · simp only [h, ↓reduceDIte, Option.some.injEq] at hw
          subst hw
          exact Classical.choose_spec (Function.ne_iff.mp h) }

/-- A concrete non-degenerate 2-state Boolean WFA (NFA) over `{a, b}` recognizing the language
of words ending in `b` (dimension `2`, not recognizable by any 1-state WFA). -/
def exampleBoolAut : WFA BoolSemiring ExAlpha (Fin 2) where
  init := Matrix.of fun _ q ↦ if q.val = 0 then 1 else 0
  trans
    | .a => Matrix.of fun q₁ q₂ ↦ if q₁.val = 0 ∧ q₂.val = 0 then 1 else 0
    | .b => Matrix.of fun q₁ _ ↦ if q₁.val = 0 then 1 else 0
  final := Matrix.of fun q _ ↦ if q.val = 1 then 1 else 0

/-- Joint non-vacuity witness for `learn_correct_and_terminates_of_finite` and
`getAutomatonSWAL` on a non-degenerate 2-state `BoolSemiring`-WFA over `{a, b}`. -/
theorem witness_swal_learns_bool_wfa :
    ∃ H ∈ learn (canonicalTeacher exampleBoolAut.semantics)
        (getAutomatonSWAL BoolSemiring ExAlpha),
      H.semantics = exampleBoolAut.semantics ∧ H.IsMinimal :=
  learn_correct_and_terminates_of_finite
    (isRecognizable_of_wfa exampleBoolAut)
    (canonicalTeacher exampleBoolAut.semantics)
    (getAutomatonSWAL_sound exampleBoolAut.semantics)
    (getAutomatonSWAL_complete _)

/-- Joint non-vacuity witness for `learn_correct_and_terminates_of_finite` and
`getAutomatonSWAL` on a non-degenerate 2-state `BoundedTropical 100`-WFA over `{a, b}` obtained
by projecting `exampleAut1` via `BoundedTropical.ofTropical 100`. -/
theorem witness_swal_learns_boundedTropical_wfa :
    let A : WFA (BoundedTropical 100) ExAlpha (Fin 2) :=
      { init := exampleAut1.init.map (BoundedTropical.ofTropical 100)
        trans := fun c ↦ (exampleAut1.trans c).map (BoundedTropical.ofTropical 100)
        final := exampleAut1.final.map (BoundedTropical.ofTropical 100) }
    ∃ H ∈ learn (canonicalTeacher A.semantics)
        (getAutomatonSWAL (BoundedTropical 100) ExAlpha),
      H.semantics = A.semantics ∧ H.IsMinimal := by
  intro A
  exact learn_correct_and_terminates_of_finite
    (isRecognizable_of_wfa A)
    (canonicalTeacher A.semantics)
    (getAutomatonSWAL_sound A.semantics)
    (getAutomatonSWAL_complete _)

/-- Joint non-vacuity witness for `getAutomatonSWAL` on the infinite Tropical semiring `𝕋`
(`exampleAut1` from Example `ex:aut1`, `O = {ab}`, `n = 2`). -/
theorem witness_swal_tropical_getAutomaton :
    let getAut := getAutomatonSWAL TropicalSemiring ExAlpha
    getAut.IsSound exampleAut1.semantics ∧
    getAut.IsComplete exampleAut1.semantics ∧
    ∃ H : WFA TropicalSemiring ExAlpha (Fin 2),
      some H ∈ getAut exampleAut1.semantics {[.a, .b]} 2 ∧
      H.semantics [.a, .b] = TropicalSemiring.ofNat 21 := by
  intro getAut
  have hsound :=
    getAutomatonSWAL_sound (S := TropicalSemiring) (α := ExAlpha) exampleAut1.semantics
  have hcomp :=
    getAutomatonSWAL_complete (S := TropicalSemiring) (α := ExAlpha) exampleAut1.semantics
  refine ⟨hsound, hcomp, ?_⟩
  have hdom : (getAut exampleAut1.semantics {[.a, .b]} 2).Dom :=
    (GetAutomaton.isComplete_iff.mp hcomp) {[.a, .b]} (Finset.singleton_nonempty _) 2 (by omega)
  set r := (getAut exampleAut1.semantics {[.a, .b]} 2).get hdom
  have hr : r ∈ getAut exampleAut1.semantics {[.a, .b]} 2 := Part.get_mem hdom
  have hspec := (GetAutomaton.isSound_iff.mp hsound) exampleAut1.semantics (fun _ ↦ rfl)
    {[.a, .b]} (Finset.singleton_nonempty _) 2 (by omega) r hr
  cases hr_eq : r with
  | none =>
    exfalso
    exact (hspec.1.mp hr_eq) ⟨exampleAut1, isOCorrect_of_semantics_eq rfl _⟩
  | some H =>
    refine ⟨H, hr_eq ▸ hr, ?_⟩
    have hcorr : IsOCorrect exampleAut1.semantics ({[.a, .b]} : Finset (List ExAlpha)) H :=
      hspec.2 H hr_eq
    rw [hcorr.apply (Finset.mem_singleton_self [ExAlpha.a, ExAlpha.b]), exampleAut1_semantics_ab]

/-- Joint non-vacuity witness for `getAutomatonSWAL` on the infinite Bottleneck semiring `𝔹ot`. -/
theorem witness_swal_bottleneck_getAutomaton :
    let A : WFA BottleneckSemiring ExAlpha (Fin 2) :=
      { init := Matrix.of fun _ q ↦ if q.val = 0 then .nat 7 else .nat 4
        trans := fun
          | .a => Matrix.of fun q₁ q₂ ↦ if q₁ = q₂ then .nat 5 else .negInfty
          | .b => Matrix.of fun _ _ ↦ .nat 6
        final := Matrix.of fun q _ ↦ if q.val = 0 then .nat 3 else .posInfty }
    let getAut := getAutomatonSWAL BottleneckSemiring ExAlpha
    getAut.IsSound A.semantics ∧
    getAut.IsComplete A.semantics ∧
    ∃ H : WFA BottleneckSemiring ExAlpha (Fin 2),
      some H ∈ getAut A.semantics {[.a, .b]} 2 ∧
      H.semantics [.a, .b] = A.semantics [.a, .b] := by
  intro A getAut
  have hsound := getAutomatonSWAL_sound (S := BottleneckSemiring) (α := ExAlpha) A.semantics
  have hcomp := getAutomatonSWAL_complete (S := BottleneckSemiring) (α := ExAlpha) A.semantics
  refine ⟨hsound, hcomp, ?_⟩
  have hdom : (getAut A.semantics {[.a, .b]} 2).Dom :=
    (GetAutomaton.isComplete_iff.mp hcomp) {[.a, .b]} (Finset.singleton_nonempty _) 2 (by omega)
  set r := (getAut A.semantics {[.a, .b]} 2).get hdom
  have hr : r ∈ getAut A.semantics {[.a, .b]} 2 := Part.get_mem hdom
  have hspec := (GetAutomaton.isSound_iff.mp hsound) A.semantics (fun _ ↦ rfl)
    {[.a, .b]} (Finset.singleton_nonempty _) 2 (by omega) r hr
  cases hr_eq : r with
  | none =>
    exfalso
    exact (hspec.1.mp hr_eq) ⟨A, isOCorrect_of_semantics_eq rfl _⟩
  | some H =>
    refine ⟨H, hr_eq ▸ hr, ?_⟩
    have hcorr : IsOCorrect A.semantics ({[.a, .b]} : Finset (List ExAlpha)) H := hspec.2 H hr_eq
    exact hcorr.apply (Finset.mem_singleton_self [ExAlpha.a, ExAlpha.b])

end NonVacuityWitnesses

end Papers.arxiv_2605_07758

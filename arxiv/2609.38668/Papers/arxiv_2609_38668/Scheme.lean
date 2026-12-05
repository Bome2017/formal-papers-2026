module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Rondelli, "Z-Sigil: A Public-Key
   Cryptosystem with Chained Selection over a Fiber Bundle of Module-Lattice Keys",
   arXiv:2609.38668 (v1), https://arxiv.org/abs/2609.38668. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Real.Basic
public import Papers.arxiv_2609_38668.NegacyclicAndBundle
public import Papers.arxiv_2609_38668.CbdAndTail
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators

/-!
# Z-Sigil Cryptosystem: Key Generation, Block/Stream Encryption, Framing, and Serialization

Formalizes Secs. 4.1–4.2, 5, 6.1, 11, and App. A of Andrea Rondelli (*"Z-Sigil"*,
`arXiv:2609.38668v1`) in `namespace Papers.arxiv_2609_38668`: parameters/coding, block/stream
maps and margin inversion (Props. 5.1–5.2, Thm. 6.1, odd-modulus boundary), framing/round-trip,
`keyGenPMF` (Def. 4.1), App. A encodings, Sec. 11 sizes/non-injectivity, and
`default_scheme_nonvacuous`.
-/

public section
namespace Papers.arxiv_2609_38668
open scoped Matrix BigOperators

/-! ### Default parameters, bit encoding, centred representatives, and decoding -/
section ParametersAndCoding
/-- Default ring dimension `n = 256`. -/ abbrev defaultN : ℕ := 256
/-- Numeric value of `defaultN`. -/ theorem defaultN_eq : defaultN = 256 := rfl
/-- Default module rank `k = 3`. -/ abbrev defaultK : ℕ := 3
/-- Numeric value of `defaultK`. -/ theorem defaultK_eq : defaultK = 3 := rfl
/-- Default prime modulus `q = 3329`. -/ abbrev defaultQ : ℕ := 3329
/-- Numeric value of `defaultQ`. -/ theorem defaultQ_eq : defaultQ = 3329 := rfl
/-- Default CBD parameter `η = 2`. -/ abbrev defaultEta : ℕ := 2
/-- Numeric value of `defaultEta`. -/ theorem defaultEta_eq : defaultEta = 2 := rfl
/-- Default key-family size `T = 16`. -/ abbrev defaultT : ℕ := 16
/-- Numeric value of `defaultT`. -/ theorem defaultT_eq : defaultT = 16 := rfl
/-- Half-modulus `Δ = ⌊q/2⌋`. -/ @[expose] def bitDelta (q : ℕ) : ℕ := q / 2
/-- Definitional expansion of `bitDelta`. -/
theorem bitDelta_def (q : ℕ) : bitDelta q = q / 2 := rfl
/-- At `q = 3329`, `Δ = 1664`. -/ theorem bitDelta_default : bitDelta defaultQ = 1664 := rfl
section
variable (q n : ℕ) (hn : 1 ≤ n) (μ : Fin n → Bool)
/-- Encode `μ : Fin n → Bool` as `∑ j, (if μ j then Δ else 0) X^j ∈ R_q`. -/ @[expose]
noncomputable def encodeBitPoly : NegacyclicRing q n :=
  (coeffEquiv q n hn).symm fun j ↦ if μ j then (bitDelta q : ZMod q) else 0
/-- Coefficient extraction of `encodeBitPoly`. -/ @[simp] theorem coeffEquiv_encodeBitPoly
    (j : Fin n) : coeffEquiv q n hn (encodeBitPoly q n hn μ) j =
    if μ j then (bitDelta q : ZMod q) else 0 := by rw [encodeBitPoly, coeffEquiv_apply_symm]
/-- `encodeBitPoly` via `modMk` of `C Δ * ∑ j, X^j · μ_j`. -/ theorem encodeBitPoly_eq_modMk_mul :
    encodeBitPoly q n hn μ = modMk q n (Polynomial.C (bitDelta q : ZMod q) *
      ∑ j : Fin n, Polynomial.monomial j.val (if μ j then 1 else 0)) := by
  rw [encodeBitPoly, coeffEquiv_symm_apply, Finset.mul_sum]
  exact congrArg (modMk q n) (Finset.sum_congr rfl fun j _ ↦ by
    rw [Polynomial.C_mul_monomial]; split_ifs <;> simp)
/-- `encodeBitPoly` equals `Δ` times `{0, 1}`-coefficient poly. -/ theorem
    encodeBitPoly_eq_natCast_mul : encodeBitPoly q n hn μ = ((bitDelta q : ℕ) :
    NegacyclicRing q n) * (coeffEquiv q n hn).symm fun j ↦ if μ j then (1 : ZMod q) else 0 := by
  rw [encodeBitPoly_eq_modMk_mul, coeffEquiv_symm_apply, show ((bitDelta q : ℕ) :
    NegacyclicRing q n) = modMk q n (Polynomial.C (bitDelta q : ZMod q)) by
      rw [← map_natCast (modMk q n), Polynomial.C_eq_natCast], ← map_mul]
end
/-- Centred representative of `x : ZMod q` in `(-q/2, q/2]`. -/ @[expose] def centerRep (q : ℕ)
    (x : ZMod q) : ℤ := if 2 * x.val ≤ q then (x.val : ℤ) else (x.val : ℤ) - q
/-- Centred rep of `0` is `0`. -/ @[simp] theorem centerRep_zero (q : ℕ) : centerRep q 0 = 0 := by
  simp [centerRep]
/-- Bounds `-q < 2 * centerRep q x ≤ q`. -/ theorem centerRep_bounds (q : ℕ) [NeZero q]
    (x : ZMod q) : -(q : ℤ) < 2 * centerRep q x ∧ 2 * centerRep q x ≤ q := by
  have := ZMod.val_lt x; have := NeZero.pos q; rw [centerRep]; split_ifs <;> omega
/-- Casting `centerRep q x` back to `ZMod q` recovers `x`. -/ @[simp] theorem centerRep_intCast
    (q : ℕ) [NeZero q] (x : ZMod q) : (centerRep q x : ZMod q) = x := by
  rw [centerRep]; split_ifs <;> simp
/-- Uniqueness of centred representatives modulo `q`. -/ theorem intCast_inj_of_centerBounds
    {q : ℕ} [NeZero q] {z₁ z₂ : ℤ} (h₁ : -(q : ℤ) < 2 * z₁ ∧ 2 * z₁ ≤ q)
    (h₂ : -(q : ℤ) < 2 * z₂ ∧ 2 * z₂ ≤ q) (heq : (z₁ : ZMod q) = (z₂ : ZMod q)) : z₁ = z₂ := by
  rcases (ZMod.intCast_zmod_eq_zero_iff_dvd (z₁ - z₂) q).mp (by simp [heq]) with ⟨k, hk⟩
  have : (0 : ℤ) < q := Int.natCast_pos.mpr (NeZero.pos q)
  have hk0 : k = 0 := by nlinarith
  subst hk0; omega
/-- Any `z ∈ (-q/2, q/2]` is recovered by `centerRep q (z : ZMod q)`. -/ theorem
    centerRep_intCast_of_bounds {q : ℕ} [NeZero q] {z : ℤ}
    (hz : -(q : ℤ) < 2 * z ∧ 2 * z ≤ q) : centerRep q (z : ZMod q) = z :=
  intCast_inj_of_centerBounds (centerRep_bounds q _) hz (centerRep_intCast q _)
/-- Circular Lee distance on `ZMod q`. -/ @[expose] def circDist (q : ℕ) (x y : ZMod q) : ℕ :=
  (centerRep q (x - y)).natAbs
/-- Definitional expansion of `circDist`. -/ theorem circDist_def (q : ℕ) (x y : ZMod q) :
    circDist q x y = (centerRep q (x - y)).natAbs := rfl
/-- Zero self-distance. -/ @[simp] theorem circDist_self (q : ℕ) (x : ZMod q) :
    circDist q x x = 0 := by simp [circDist]
/-- Distance to `0`. -/ @[simp] theorem circDist_zero_right (q : ℕ) (x : ZMod q) :
    circDist q x 0 = (centerRep q x).natAbs := by simp [circDist]
/-- Symmetry of `circDist`. -/ theorem circDist_comm (q : ℕ) [NeZero q] (x y : ZMod q) :
    circDist q x y = circDist q y x := by
  rw [circDist, circDist, show y - x = -(x - y) by ring]; set d := x - y
  have hb := centerRep_bounds q d; by_cases htop : 2 * centerRep q d = q
  · have h2 : (2 : ZMod q) * d = 0 := by
      rw [← centerRep_intCast q d, ← Int.cast_ofNat 2, ← Int.cast_mul, htop]; simp
    rw [show -d = d from (eq_neg_of_add_eq_zero_left (by rw [← two_mul, h2])).symm]
  · rw [show centerRep q (-d) = -centerRep q d from intCast_inj_of_centerBounds
      (centerRep_bounds q (-d)) ⟨by omega, by omega⟩ (by simp), Int.natAbs_neg]
/-- `circDist q (z : ZMod q) 0 ≤ z.natAbs`. -/ theorem circDist_intCast_zero_le (q : ℕ)
    [NeZero q] (z : ℤ) : circDist q (z : ZMod q) 0 ≤ z.natAbs := by
  rw [circDist_zero_right]; set r := centerRep q (z : ZMod q)
  have hb := centerRep_bounds q (z : ZMod q)
  rcases (ZMod.intCast_zmod_eq_zero_iff_dvd (z - r) q).mp (by simp [r]) with ⟨k, hk⟩
  by_cases hk0 : k = 0
  · subst hk0; rw [show z = r by omega]
  · have : q ≤ (z - r).natAbs := by
      rw [hk, Int.natAbs_mul, Int.natAbs_natCast]; exact Nat.le_mul_of_pos_right q (by positivity)
    have := Int.natAbs_sub_le z r; omega
/-- Coefficient bit decoder: `true` iff `|centerRep q x| > q / 4`. -/ @[expose] def decodeCoeff
    (q : ℕ) (x : ZMod q) : Bool := decide (q < 4 * (centerRep q x).natAbs)
/-- Definitional expansion of `decodeCoeff`. -/ theorem decodeCoeff_def (q : ℕ) (x : ZMod q) :
    decodeCoeff q x = decide (q < 4 * (centerRep q x).natAbs) := rfl
/-- Characterization of `decodeCoeff = true`. -/ @[simp] theorem decodeCoeff_eq_true_iff
    (q : ℕ) (x : ZMod q) : decodeCoeff q x = true ↔ q < 4 * (centerRep q x).natAbs := by
  rw [decodeCoeff, decide_eq_true_eq]
/-- Decoding `0` yields `false`. -/ @[simp] theorem decodeCoeff_zero (q : ℕ) :
    decodeCoeff q 0 = false := by simp [decodeCoeff]
/-- Polynomial decoder `Decode(w) : Fin n → Bool`. -/ @[expose] noncomputable def decodePoly
    (q n : ℕ) (hn : 1 ≤ n) (w : NegacyclicRing q n) : Fin n → Bool :=
  fun j ↦ decodeCoeff q (coeffEquiv q n hn w j)
/-- Pointwise evaluation of `decodePoly`. -/ @[simp] theorem decodePoly_apply (q n : ℕ)
    (hn : 1 ≤ n) (w : NegacyclicRing q n) (j : Fin n) :
    decodePoly q n hn w j = decodeCoeff q (coeffEquiv q n hn w j) := rfl
end ParametersAndCoding

/-! ### Block maps, algebraic cancellation, margin sufficiency, and boundary check -/
section BlockMapsAndCancellation
section
variable {q n k : ℕ} (hn : 1 ≤ n)
section
variable (A : Matrix (Fin k) (Fin k) (NegacyclicRing q n)) (b r f : Fin k → NegacyclicRing q n)
  (g : NegacyclicRing q n) (κ m : Fin n → Bool)
/-- Block encryption `(u, v) = (Aᵀ r + f, ⟨b, r⟩ + g + Δ(m ⊕ κ))`. -/ @[expose] noncomputable
def encBlock : (Fin k → NegacyclicRing q n) × NegacyclicRing q n :=
  (Aᵀ *ᵥ r + f, vecInner b r + g + encodeBitPoly q n hn fun j ↦ xor (m j) (κ j))
/-- Definitional expansion of `encBlock`. -/ theorem encBlock_def :
    encBlock hn A b r f g κ m =
      (Aᵀ *ᵥ r + f, vecInner b r + g + encodeBitPoly q n hn fun j ↦ xor (m j) (κ j)) := rfl
/-- First component of `encBlock`. -/ @[simp] theorem encBlock_fst :
    (encBlock hn A b r f g κ m).1 = Aᵀ *ᵥ r + f := rfl
/-- Second component of `encBlock`. -/ @[simp] theorem encBlock_snd : (encBlock hn A b r f g κ m).2
    = vecInner b r + g + encodeBitPoly q n hn fun j ↦ xor (m j) (κ j) := rfl
end
/-- Block decryption `Decode(v - ⟨s, u⟩) ⊕ κ`. -/ @[expose] noncomputable def decBlock
    (s : Fin k → NegacyclicRing q n) (κ : Fin n → Bool)
    (c : (Fin k → NegacyclicRing q n) × NegacyclicRing q n) : Fin n → Bool :=
  fun j ↦ xor (decodePoly q n hn (c.2 - vecInner s c.1) j) (κ j)
/-- Definitional expansion of `decBlock`. -/ theorem decBlock_def
    (s : Fin k → NegacyclicRing q n) (κ : Fin n → Bool)
    (c : (Fin k → NegacyclicRing q n) × NegacyclicRing q n) :
    decBlock hn s κ c = fun j ↦ xor (decodePoly q n hn (c.2 - vecInner s c.1) j) (κ j) := rfl
/-- Pointwise `decBlock`. -/ @[simp] theorem decBlock_apply (s : Fin k → NegacyclicRing q n)
    (κ : Fin n → Bool) (c : (Fin k → NegacyclicRing q n) × NegacyclicRing q n) (j : Fin n) :
    decBlock hn s κ c j = xor (decodePoly q n hn (c.2 - vecInner s c.1) j) (κ j) := rfl
/-- State-indexed block encryption using `b_{H.fibre x}` and `H.mask x`. -/ @[expose]
noncomputable def encBlockAt {T : ℕ} {State : Type*} (H : DomainHash State n T) (x : State)
    (A : Matrix (Fin k) (Fin k) (NegacyclicRing q n)) (b : Fin T → Fin k → NegacyclicRing q n)
    (r f : Fin k → NegacyclicRing q n) (g : NegacyclicRing q n) (m : Fin n → Bool) :
    (Fin k → NegacyclicRing q n) × NegacyclicRing q n :=
  encBlock hn A (b (H.fibre x)) r f g (H.mask x) m
/-- Definitional expansion of `encBlockAt`. -/ theorem encBlockAt_def {T : ℕ} {State : Type*}
    (H : DomainHash State n T) (x : State) (A : Matrix (Fin k) (Fin k) (NegacyclicRing q n))
    (b : Fin T → Fin k → NegacyclicRing q n) (r f : Fin k → NegacyclicRing q n)
    (g : NegacyclicRing q n) (m : Fin n → Bool) :
    encBlockAt hn H x A b r f g m = encBlock hn A (b (H.fibre x)) r f g (H.mask x) m := rfl
/-- State-indexed block decryption using `s_{H.fibre x}` and `H.mask x`. -/ @[expose]
noncomputable def decBlockAt {T : ℕ} {State : Type*} (H : DomainHash State n T) (x : State)
    (s : Fin T → Fin k → NegacyclicRing q n)
    (c : (Fin k → NegacyclicRing q n) × NegacyclicRing q n) : Fin n → Bool :=
  decBlock hn (s (H.fibre x)) (H.mask x) c
/-- Definitional expansion of `decBlockAt`. -/ theorem decBlockAt_def {T : ℕ} {State : Type*}
    (H : DomainHash State n T) (x : State) (s : Fin T → Fin k → NegacyclicRing q n)
    (c : (Fin k → NegacyclicRing q n) × NegacyclicRing q n) :
    decBlockAt hn H x s c = decBlock hn (s (H.fibre x)) (H.mask x) c := rfl
end
/-- Unreduced integer negacyclic error `δ = ⟨e, r⟩ + g - ⟨s, f⟩ ∈ R`. -/ @[expose] noncomputable
def unreducedError {n k : ℕ} (s_int e_int r_int f_int : Fin k → NegacyclicIntRing n)
    (g_int : NegacyclicIntRing n) : NegacyclicIntRing n :=
  vecInner e_int r_int + g_int - vecInner s_int f_int
/-- Definitional expansion of `unreducedError`. -/ theorem unreducedError_def {n k : ℕ}
    (s_int e_int r_int f_int : Fin k → NegacyclicIntRing n) (g_int : NegacyclicIntRing n) :
    unreducedError s_int e_int r_int f_int g_int =
      vecInner e_int r_int + g_int - vecInner s_int f_int := rfl
/-- Modulo-`q` reduction of `unreducedError`. -/ @[simp] theorem redModq_unreducedError (q : ℕ)
    {n k : ℕ} (s_int e_int r_int f_int : Fin k → NegacyclicIntRing n)
    (g_int : NegacyclicIntRing n) : redModq q n (unreducedError s_int e_int r_int f_int g_int) =
    vecInner (redModqVec q n e_int) (redModqVec q n r_int) + redModq q n g_int -
      vecInner (redModqVec q n s_int) (redModqVec q n f_int) := by
  rw [unreducedError, map_sub, map_add, vecInner_redModqVec, vecInner_redModqVec]
/-- Cancellation: without invertibility of `A`, `b = A s + e` gives `v - ⟨s, u⟩ = Δ(m⊕κ) + δ`. -/
theorem decResidual_eq_encode_add_error {q n k : ℕ} (hn : 1 ≤ n)
    (A : Matrix (Fin k) (Fin k) (NegacyclicRing q n)) (b : Fin k → NegacyclicRing q n)
    (s_int e_int r_int f_int : Fin k → NegacyclicIntRing n) (g_int : NegacyclicIntRing n)
    (κ m : Fin n → Bool) (hb : b = A *ᵥ redModqVec q n s_int + redModqVec q n e_int) :
    let uv := encBlock hn A b (redModqVec q n r_int) (redModqVec q n f_int) (redModq q n g_int) κ m
    uv.2 - vecInner (redModqVec q n s_int) uv.1 = encodeBitPoly q n hn (fun j ↦ xor (m j) (κ j)) +
      redModq q n (unreducedError s_int e_int r_int f_int g_int) := by
  dsimp only; rw [encBlock_snd, encBlock_fst, vecInner_add_right, vecInner_transpose_left, hb,
    vecInner_add_left, redModq_unreducedError]; ring
/-- Integer margin `4 * δ.natAbs + 2 < q` suffices for `decodeCoeff`. -/ theorem
    decodeCoeff_encode_add_eq_of_natAbs {q : ℕ} [NeZero q] (bit : Bool) (δ : ℤ)
    (hδ : 4 * δ.natAbs + 2 < q) :
    decodeCoeff q ((if bit then (bitDelta q : ZMod q) else 0) + (δ : ZMod q)) = bit := by
  cases bit
  · have := centerRep_intCast_of_bounds (q := q) (z := δ) (by omega); simp [decodeCoeff, this]
    omega
  · simp only [↓reduceIte, show bitDelta q = q / 2 from rfl]
    rw [show (((q / 2 : ℕ) : ZMod q) + (δ : ZMod q)) = ((((q / 2 : ℕ) : ℤ) + δ : ℤ) : ZMod q)
      by rw [Int.cast_add, Int.cast_natCast], decodeCoeff_eq_true_iff]
    set z : ℤ := ((q / 2 : ℕ) : ℤ) + δ; by_cases hz : 2 * z ≤ q
    · rw [centerRep_intCast_of_bounds ⟨by omega, hz⟩]; omega
    · rw [show (z : ZMod q) = ((z - q : ℤ) : ZMod q) by simp,
        centerRep_intCast_of_bounds (by omega)]; omega
/-- Real margin `|δ| < q / 4 - 1 / 2` suffices for exact `decodeCoeff`. -/ theorem
    decodeCoeff_encode_add_eq {q : ℕ} [NeZero q] (bit : Bool) (δ : ℤ)
    (hδ : |(δ : ℝ)| < (q : ℝ) / 4 - 1 / 2) :
    decodeCoeff q ((if bit then (bitDelta q : ZMod q) else 0) + (δ : ZMod q)) = bit := by
  refine decodeCoeff_encode_add_eq_of_natAbs bit δ ?_
  have : ((δ.natAbs : ℕ) : ℝ) = |(δ : ℝ)| := by rw [← Int.cast_natCast, Int.natCast_natAbs,
    Int.cast_abs]
  exact_mod_cast (show ((4 * δ.natAbs + 2 : ℕ) : ℝ) < (q : ℝ) by push_cast; linarith)
/-- At `q = 3329`, `δ.natAbs ≤ 831` suffices for `decodeCoeff`. -/ theorem
    decodeCoeff_encode_add_eq_default (bit : Bool) (δ : ℤ) (hδ : δ.natAbs ≤ 831) :
    decodeCoeff defaultQ ((if bit then (bitDelta defaultQ : ZMod defaultQ) else 0) +
      (δ : ZMod defaultQ)) = bit := decodeCoeff_encode_add_eq_of_natAbs bit δ (by
    dsimp [defaultQ]; omega)
/-- Odd-modulus boundary at `q = 3329`: `|-832| < 3329 / 4`, yet `1664 - 832` decodes to `false`. -/
theorem decodeCoeff_boundary_counterexample : |((-832 : ℤ) : ℝ)| < (defaultQ : ℝ) / 4 ∧
    decodeCoeff defaultQ ((bitDelta defaultQ : ZMod defaultQ) +
      ((-832 : ℤ) : ZMod defaultQ)) = false := ⟨by norm_num, by
  rw [show ((bitDelta defaultQ : ZMod defaultQ) + ((-832 : ℤ) : ZMod defaultQ)) =
      ((832 : ℤ) : ZMod defaultQ) by norm_num [bitDelta], decodeCoeff,
    centerRep_intCast_of_bounds (by dsimp [defaultQ]; omega)]; norm_num⟩
/-- Block inversion: if `|δ_c| < q / 4 - 1 / 2` for all `c`, `decBlock` inverts `encBlock`. -/
theorem decBlock_encBlock_of_margin {q n k : ℕ} [NeZero q] (hn : 1 ≤ n)
    (A : Matrix (Fin k) (Fin k) (NegacyclicRing q n)) (b : Fin k → NegacyclicRing q n)
    (s_int e_int r_int f_int : Fin k → NegacyclicIntRing n) (g_int : NegacyclicIntRing n)
    (κ m : Fin n → Bool) (hb : b = A *ᵥ redModqVec q n s_int + redModqVec q n e_int)
    (hmargin : ∀ c : Fin n, |(intCoeffEquiv n hn (unreducedError s_int e_int r_int f_int g_int) c :
      ℝ)| < (q : ℝ) / 4 - 1 / 2) :
    decBlock hn (redModqVec q n s_int) κ (encBlock hn A b (redModqVec q n r_int)
      (redModqVec q n f_int) (redModq q n g_int) κ m) = m := by
  ext j; have hres := decResidual_eq_encode_add_error hn A b s_int e_int r_int f_int g_int κ m hb
  dsimp only at hres; rw [decBlock_apply, decodePoly_apply, hres, coeffEquiv_add, Pi.add_apply,
    coeffEquiv_encodeBitPoly, coeffEquiv_redModq, decodeCoeff_encode_add_eq _ _ (hmargin j)]; simp
/-- State-indexed block inversion under margin at `H.fibre x`. -/ theorem
    decBlockAt_encBlockAt_of_margin {q n k T : ℕ} [NeZero q] (hn : 1 ≤ n) {State : Type*}
    (H : DomainHash State n T) (x : State) (A : Matrix (Fin k) (Fin k) (NegacyclicRing q n))
    (b : Fin T → Fin k → NegacyclicRing q n) (s_int e_int : Fin T → Fin k → NegacyclicIntRing n)
    (r_int f_int : Fin k → NegacyclicIntRing n) (g_int : NegacyclicIntRing n) (m : Fin n → Bool)
    (hb : b (H.fibre x) = A *ᵥ redModqVec q n (s_int (H.fibre x)) +
      redModqVec q n (e_int (H.fibre x)))
    (hmargin : ∀ c : Fin n, |(intCoeffEquiv n hn (unreducedError (s_int (H.fibre x))
      (e_int (H.fibre x)) r_int f_int g_int) c : ℝ)| < (q : ℝ) / 4 - 1 / 2) :
    decBlockAt hn H x (fun t ↦ redModqVec q n (s_int t)) (encBlockAt hn H x A b
      (redModqVec q n r_int) (redModqVec q n f_int) (redModq q n g_int) m) = m :=
  decBlock_encBlock_of_margin hn A _ _ _ r_int f_int g_int (H.mask x) m hb hmargin
end BlockMapsAndCancellation

/-! ### Chained stream encryption/decryption and prefix preservation -/
section ChainedStream
variable {q n k T : ℕ} (hn : 1 ≤ n) {State : Type*} (H : DomainHash State n T)
/-- Stream encryption at `chainState H iv m i.val`. -/ @[expose] noncomputable def encStream
    {L : ℕ} (iv : Fin 32 → UInt8) (A : Matrix (Fin k) (Fin k) (NegacyclicRing q n))
    (b : Fin T → Fin k → NegacyclicRing q n) (r f : Fin L → Fin k → NegacyclicRing q n)
    (g : Fin L → NegacyclicRing q n) (m : Fin L → Fin n → Bool) (i : Fin L) :
    (Fin k → NegacyclicRing q n) × NegacyclicRing q n :=
  encBlockAt hn H (chainState H iv m i.val) A b (r i) (f i) (g i) (m i)
/-- Pointwise `encStream`. -/ @[simp] theorem encStream_apply {L : ℕ} (iv : Fin 32 → UInt8)
    (A : Matrix (Fin k) (Fin k) (NegacyclicRing q n)) (b : Fin T → Fin k → NegacyclicRing q n)
    (r f : Fin L → Fin k → NegacyclicRing q n) (g : Fin L → NegacyclicRing q n)
    (m : Fin L → Fin n → Bool) (i : Fin L) : encStream hn H iv A b r f g m i =
    encBlockAt hn H (chainState H iv m i.val) A b (r i) (f i) (g i) (m i) := rfl
/-- Single receiver step returning `(H.chain i x m̂, m̂)`. -/ @[expose] noncomputable def
    decStreamStep (s : Fin T → Fin k → NegacyclicRing q n) (i : ℕ) (x : State)
    (ci : (Fin k → NegacyclicRing q n) × NegacyclicRing q n) : State × (Fin n → Bool) :=
  let mhat := decBlockAt hn H x s ci; (H.chain i x mhat, mhat)
/-- First component of `decStreamStep`. -/ @[simp] theorem decStreamStep_fst
    (s : Fin T → Fin k → NegacyclicRing q n) (i : ℕ) (x : State)
    (ci : (Fin k → NegacyclicRing q n) × NegacyclicRing q n) :
    (decStreamStep hn H s i x ci).1 = H.chain i x (decBlockAt hn H x s ci) := rfl
/-- Second component of `decStreamStep`. -/ @[simp] theorem decStreamStep_snd
    (s : Fin T → Fin k → NegacyclicRing q n) (i : ℕ) (x : State)
    (ci : (Fin k → NegacyclicRing q n) × NegacyclicRing q n) :
    (decStreamStep hn H s i x ci).2 = decBlockAt hn H x s ci := rfl
section
variable {L : ℕ} (iv : Fin 32 → UInt8) (s : Fin T → Fin k → NegacyclicRing q n)
  (c : Fin L → (Fin k → NegacyclicRing q n) × NegacyclicRing q n)
/-- Receiver's recursively updated hash state (independent of sender's `m`). -/ noncomputable def
    decStreamState : ℕ → State
  | 0 => H.init iv
  | i + 1 => if hi : i < L then (decStreamStep hn H s i (decStreamState i) (c ⟨i, hi⟩)).1
    else decStreamState i
/-- Initial receiver hash state. -/ @[simp] theorem decStreamState_zero :
    decStreamState hn H iv s c 0 = H.init iv := by conv_lhs => unfold decStreamState
/-- Inductive receiver hash state step. -/ @[simp] theorem decStreamState_succ_of_lt {i : ℕ}
    (hi : i < L) : decStreamState hn H iv s c (i + 1) =
    (decStreamStep hn H s i (decStreamState hn H iv s c i) (c ⟨i, hi⟩)).1 := by
  conv_lhs => unfold decStreamState; simp only [hi, ↓reduceDIte]
/-- Stream decryption recovering block `i` using `decStreamState`. -/ @[expose] noncomputable def
    decStream (i : Fin L) : Fin n → Bool :=
  (decStreamStep hn H s i.val (decStreamState hn H iv s c i.val) (c i)).2
/-- Pointwise `decStream`. -/ @[simp] theorem decStream_apply (i : Fin L) :
    decStream hn H iv s c i = decBlockAt hn H (decStreamState hn H iv s c i.val) s (c i) := rfl
/-- Definitional expansion of `decStream`. -/ theorem decStream_def (i : Fin L) :
    decStream hn H iv s c i =
      (decStreamStep hn H s i.val (decStreamState hn H iv s c i.val) (c i)).2 := rfl
end
section
variable {L : ℕ} [NeZero q] (iv : Fin 32 → UInt8)
  (A : Matrix (Fin k) (Fin k) (NegacyclicRing q n)) (b : Fin T → Fin k → NegacyclicRing q n)
  (s_int e_int : Fin T → Fin k → NegacyclicIntRing n)
  (r_int f_int : Fin L → Fin k → NegacyclicIntRing n) (g_int : Fin L → NegacyclicIntRing n)
  (m : Fin L → Fin n → Bool)
/-- Prefix preservation before the first failing block `k₀`. -/ theorem decStream_eq_of_margin_lt
    (k₀ : ℕ) (hb : ∀ t, b t = A *ᵥ redModqVec q n (s_int t) + redModqVec q n (e_int t))
    (hmargin : ∀ i : Fin L, i.val < k₀ → ∀ c : Fin n, |(intCoeffEquiv n hn
      (unreducedError (s_int (blockSelector H iv m i)) (e_int (blockSelector H iv m i))
        (r_int i) (f_int i) (g_int i)) c : ℝ)| < (q : ℝ) / 4 - 1 / 2) :
    let c := encStream hn H iv A b (fun i ↦ redModqVec q n (r_int i))
      (fun i ↦ redModqVec q n (f_int i)) (fun i ↦ redModq q n (g_int i)) m
    let s := fun t ↦ redModqVec q n (s_int t)
    (∀ j ≤ k₀, decStreamState hn H iv s c j = chainState H iv m j) ∧ (∀ i : Fin L, i.val < k₀ →
      H.fibre (decStreamState hn H iv s c i.val) = blockSelector H iv m i ∧
      H.mask (decStreamState hn H iv s c i.val) = blockMask H iv m i ∧
      decStream hn H iv s c i = m i) := by
  intro c s; have hblk (i : Fin L) (hi : i.val < k₀) :
      decBlockAt hn H (chainState H iv m i.val) s (c i) = m i :=
    decBlockAt_encBlockAt_of_margin hn H _ A b s_int e_int _ _ _ _ (hb _) (hmargin i hi)
  have hstate : ∀ j ≤ k₀, decStreamState hn H iv s c j = chainState H iv m j := fun j hj ↦ by
    induction j with
    | zero => simp
    | succ j ih =>
      have hjprev := ih (by omega); by_cases hjL : j < L
      · rw [decStreamState_succ_of_lt hn H iv s c hjL, decStreamStep_fst,
          chainState_succ_of_lt H iv m hjL, hjprev, hblk ⟨j, hjL⟩ (by simpa using hj)]
      · have hdst : decStreamState hn H iv s c (j + 1) = decStreamState hn H iv s c j := by
          conv_lhs => unfold decStreamState; simp only [hjL, ↓reduceDIte]
        have hch : chainState H iv m (j + 1) = chainState H iv m j := by
          change (if hi : j < L then _ else _) = _; simp only [hjL, ↓reduceDIte]
        rw [hdst, hch, hjprev]
  refine ⟨hstate, fun i hi ↦ ?_⟩; have hst := hstate i.val (by omega)
  exact ⟨by rw [hst]; rfl, by rw [hst]; rfl, by rw [decStream_apply, hst, hblk i hi]⟩
/-- Chained inversion across all blocks `i : Fin L`. -/ theorem decStream_encStream_of_margin
    (hb : ∀ t, b t = A *ᵥ redModqVec q n (s_int t) + redModqVec q n (e_int t))
    (hmargin : ∀ i : Fin L, ∀ c : Fin n, |(intCoeffEquiv n hn
      (unreducedError (s_int (blockSelector H iv m i)) (e_int (blockSelector H iv m i))
        (r_int i) (f_int i) (g_int i)) c : ℝ)| < (q : ℝ) / 4 - 1 / 2) :
    let c := encStream hn H iv A b (fun i ↦ redModqVec q n (r_int i))
      (fun i ↦ redModqVec q n (f_int i)) (fun i ↦ redModq q n (g_int i)) m
    let s := fun t ↦ redModqVec q n (s_int t)
    (∀ j ≤ L, decStreamState hn H iv s c j = chainState H iv m j) ∧ (∀ i : Fin L,
      H.fibre (decStreamState hn H iv s c i.val) = blockSelector H iv m i ∧
      H.mask (decStreamState hn H iv s c i.val) = blockMask H iv m i ∧
      decStream hn H iv s c i = m i) :=
  let h := decStream_eq_of_margin_lt hn H iv A b s_int e_int r_int f_int g_int m L hb
    fun i _ c ↦ hmargin i c
  ⟨h.1, fun i ↦ h.2 i i.isLt⟩
end
end ChainedStream

/-! ### Framing, unframing, bit packing, and full message round-trip -/
section FramingAndMessages
private lemma digit_sum_div_mod (B : ℕ) (hB : 1 ≤ B) (N : ℕ) (d : Fin N → ℕ)
    (hd : ∀ i, d i < B) : (∑ i : Fin N, d i * B ^ i.val) < B ^ N ∧ ∀ j : Fin N,
    ((∑ i : Fin N, d i * B ^ i.val) / B ^ j.val) % B = d j := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hsp : (∑ i : Fin (N + 1), d i * B ^ i.val) = d 0 + B * ∑ i : Fin N, d i.succ *
        B ^ i.val := by rw [Fin.sum_univ_succ]; simp [pow_succ', Finset.mul_sum, mul_left_comm]
    have hih := ih (d ·.succ) (hd ·.succ); have hp : 1 ≤ B ^ N := Nat.one_le_pow N B hB
    rw [hsp]; refine ⟨?_, Fin.cases (by simp [Nat.mod_eq_of_lt (hd 0)]) fun j' ↦ ?_⟩
    · calc d 0 + B * ∑ i : Fin N, d i.succ * B ^ i.val < B + B * (B ^ N - 1) :=
          Nat.add_lt_add_of_lt_of_le (hd 0) (Nat.mul_le_mul_left B (Nat.le_sub_one_of_lt hih.1))
        _ = B ^ (N + 1) := by zify [hp]; ring
    · rw [Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hB,
        Nat.div_eq_of_lt (hd 0), zero_add]; exact hih.2 j'

private lemma sum_div_mod_eq (B N x : ℕ) (hx : x < B ^ N) :
    ∑ i : Fin N, ((x / B ^ i.val) % B) * B ^ i.val = x := by
  induction N generalizing x with
  | zero => simp at hx; simp [hx]
  | succ N ih =>
    rw [Fin.sum_univ_succ]; simp only [Fin.val_zero, pow_zero, Nat.div_one, mul_one,
      Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul]
    rw [show (∑ i : Fin N, (((x / B) / B ^ i.val) % B) * (B * B ^ i.val)) =
        B * ∑ i : Fin N, (((x / B) / B ^ i.val) % B) * B ^ i.val by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    rw [ih (x / B) (Nat.div_lt_of_lt_mul (by rwa [← pow_succ'])), Nat.mod_add_div]

/-- Unsigned big-endian `w`-byte encoding of a natural number. -/ @[expose] def beBytes :
    ℕ → ℕ → List UInt8
  | 0, _ => []
  | w + 1, len => beBytes w (len / 256) ++ [UInt8.ofNat (len % 256)]
/-- Length of `beBytes w len` is `w`. -/ @[simp] theorem length_beBytes (w len : ℕ) :
    (beBytes w len).length = w := by
  induction w generalizing len with | zero => rfl | succ w ih => simp [beBytes, ih]
/-- Big-endian decoding of a byte list. -/ @[expose] def ofU64Bytes (bs : List UInt8) : ℕ :=
  bs.foldl (fun acc b ↦ acc * 256 + b.toNat) 0
/-- Big-endian `beBytes` round-trip for `len < 256 ^ w`. -/ theorem ofU64Bytes_beBytes
    (w len : ℕ) (hlen : len < 256 ^ w) : ofU64Bytes (beBytes w len) = len := by
  induction w generalizing len with
  | zero => simp at hlen; simp [beBytes, ofU64Bytes, hlen]
  | succ w ih =>
    rw [beBytes, ofU64Bytes, List.foldl_append, ← ofU64Bytes,
      ih (len / 256) (Nat.div_lt_of_lt_mul (by rwa [← pow_succ'])), List.foldl_cons,
      List.foldl_nil, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide)),
      mul_comm, Nat.div_add_mod]
/-- Big-endian `U64(len)`. -/ @[expose] def u64Bytes (len : ℕ) : List UInt8 := beBytes 8 len
/-- Length of `u64Bytes len` is `8`. -/ @[simp] theorem length_u64Bytes (len : ℕ) :
    (u64Bytes len).length = 8 := length_beBytes 8 len
/-- Big-endian `U64` round-trip for `len < 2 ^ 64`. -/ theorem ofU64Bytes_u64Bytes {len : ℕ}
    (hlen : len < 2 ^ 64) : ofU64Bytes (u64Bytes len) = len :=
  ofU64Bytes_beBytes 8 len (by norm_num at hlen ⊢; exact hlen)
/-- Number of 32-byte framed blocks `⌈(8 + msgLen) / 32⌉`. -/ @[expose] def framedBlockCount
    (msgLen : ℕ) : ℕ := (8 + msgLen + 31) / 32
/-- Definitional expansion of `framedBlockCount`. -/ theorem framedBlockCount_def (msgLen : ℕ) :
    framedBlockCount msgLen = (8 + msgLen + 31) / 32 := rfl
/-- At 2048 bytes: 65 blocks (73 with `ν = 8`), and 64 at 2040 bytes. -/ theorem
    framedBlockCount_2048 : framedBlockCount 2048 = 65 ∧ 8 + framedBlockCount 2048 = 73 ∧
    framedBlockCount 2040 = 64 := by decide
/-- Convert a 32-byte block to 256 bits (LSB-first per byte). -/ @[expose] def bytes32ToBits
    (blk : Fin 32 → UInt8) : Fin defaultN → Bool := fun j ↦
  decide (((blk ⟨j.val / 8, by dsimp [defaultN]; omega⟩).toNat / 2 ^ (j.val % 8)) % 2 = 1)
/-- Convert 256 bits (LSB-first per byte) to 32 bytes. -/ @[expose] def bitsToBytes32
    (bits : Fin defaultN → Bool) : Fin 32 → UInt8 := fun i ↦ UInt8.ofNat
  (∑ b : Fin 8, if bits ⟨8 * i.val + b.val, by dsimp [defaultN]; omega⟩ then 2 ^ b.val else 0)
/-- Round-trip `bitsToBytes32 (bytes32ToBits blk) = blk`. -/ @[simp] theorem
    bitsToBytes32_bytes32ToBits (blk : Fin 32 → UInt8) :
    bitsToBytes32 (bytes32ToBits blk) = blk := by
  ext i; apply UInt8.toNat_inj.mp; unfold bitsToBytes32 bytes32ToBits
  rw [UInt8.toNat_ofNat', show (∑ b : Fin 8, (if decide (((blk ⟨(8 * i.val + b.val) / 8,
      by omega⟩).toNat / 2 ^ ((8 * i.val + b.val) % 8)) % 2 = 1) then 2 ^ b.val else 0)) =
      ∑ b : Fin 8, (((blk i).toNat / 2 ^ b.val) % 2) * 2 ^ b.val from Finset.sum_congr rfl
    fun b _ ↦ by
      rw [show (⟨(8 * i.val + b.val) / 8, by omega⟩ : Fin 32) = i from Fin.ext (by dsimp; omega),
        show (8 * i.val + b.val) % 8 = b.val by omega]
      rcases Nat.mod_two_eq_zero_or_one ((blk i).toNat / 2 ^ b.val) with h | h <;> simp [h],
    sum_div_mod_eq 2 8 (blk i).toNat (blk i).toNat_lt, Nat.mod_eq_of_lt (blk i).toNat_lt]
/-- Round-trip `bytes32ToBits (bitsToBytes32 bits) = bits`. -/ @[simp] theorem
    bytes32ToBits_bitsToBytes32 (bits : Fin defaultN → Bool) :
    bytes32ToBits (bitsToBytes32 bits) = bits := by
  ext j; unfold bytes32ToBits bitsToBytes32; rw [UInt8.toNat_ofNat']
  set d : Fin 8 → ℕ :=
    fun b ↦ if bits ⟨8 * (j.val / 8) + b.val, by dsimp [defaultN]; omega⟩ then 1 else 0
  have h2 := digit_sum_div_mod 2 (by decide) 8 d (fun b ↦ by dsimp [d]; split_ifs <;> omega)
  rw [show (∑ b : Fin 8, if bits ⟨8 * (j.val / 8) + b.val, by dsimp [defaultN]; omega⟩
      then 2 ^ b.val else 0) = ∑ b : Fin 8, d b * 2 ^ b.val from Finset.sum_congr rfl fun b _ ↦
      by dsimp [d]; split_ifs <;> simp, Nat.mod_eq_of_lt h2.1,
    h2.2 ⟨j.val % 8, Nat.mod_lt _ (by decide)⟩, show d ⟨j.val % 8, Nat.mod_lt _ (by decide)⟩ =
      if bits j then 1 else 0 by simp [d, show (⟨8 * (j.val / 8) + j.val % 8, by
        dsimp [defaultN]; omega⟩ : Fin defaultN) = j from Fin.ext (Nat.div_add_mod j.val 8)]]
  cases bits j <;> simp
/-- Raw padded byte vector `U64(|msg|) ‖ msg ‖ 0^padLen` of length `32 * ℓ`. -/ @[expose] def
    paddedFrameBytes (msg : List UInt8) : List UInt8 := u64Bytes msg.length ++ msg ++
  List.replicate (32 * framedBlockCount msg.length - (8 + msg.length)) 0
/-- Length of `paddedFrameBytes msg`. -/ theorem length_paddedFrameBytes (msg : List UInt8) :
    (paddedFrameBytes msg).length = 32 * framedBlockCount msg.length := by
  unfold paddedFrameBytes framedBlockCount; simp [length_u64Bytes]; omega
/-- Frame `msg` as `U64(|msg|) ‖ msg` with minimal zero padding to 32-byte blocks. -/ @[expose]
def frameBytes (msg : List UInt8) : List (Fin 32 → UInt8) :=
  List.ofFn fun i : Fin (framedBlockCount msg.length) ↦ fun j : Fin 32 ↦
    (paddedFrameBytes msg)[32 * i.val + j.val]'(by rw [length_paddedFrameBytes]; omega)
/-- Length of `frameBytes msg`. -/ @[simp] theorem length_frameBytes (msg : List UInt8) :
    (frameBytes msg).length = framedBlockCount msg.length := by rw [frameBytes, List.length_ofFn]
/-- Canonical unframing checking length, block count, and canonical zero pad. -/ @[expose] def
    unframeBytes (blocks : List (Fin 32 → UInt8)) : Option (List UInt8) :=
  let bytes := blocks.flatMap fun blk ↦ List.ofFn blk
  if bytes.length < 8 then none else let declLen := ofU64Bytes (bytes.take 8)
    if blocks.length ≠ framedBlockCount declLen then none
    else if (bytes.drop (8 + declLen)).all (· == 0) then some ((bytes.drop 8).take declLen)
    else none
private lemma flatMap_ofFn_blocks_eq {α : Type*} (ℓ : ℕ) (xs : List α)
    (hxs : xs.length = 32 * ℓ) : (List.ofFn fun i : Fin ℓ ↦ List.ofFn fun j : Fin 32 ↦
      xs[32 * i.val + j.val]'(by rw [hxs]; omega)).flatten = xs := by
  induction ℓ generalizing xs with
  | zero => simp at hxs; simp [hxs]
  | succ ℓ ih =>
    have hd : (xs.drop 32).length = 32 * ℓ := by rw [List.length_drop, hxs]; omega
    rw [List.ofFn_succ, List.flatten_cons, show (List.ofFn fun j : Fin 32 ↦ xs[32 *
        (0 : Fin (ℓ + 1)).val + j.val]'(by rw [hxs]; omega)) = xs.take 32 from List.ext_getElem
      (by rw [List.length_ofFn, List.length_take, hxs]; omega) fun j _ _ ↦ by
        rw [List.getElem_ofFn, List.getElem_take]; congr 1; simp, show (List.ofFn fun i : Fin ℓ ↦
        List.ofFn fun j : Fin 32 ↦ xs[32 * i.succ.val + j.val]'(by rw [hxs]; omega)) =
        (List.ofFn fun i : Fin ℓ ↦ List.ofFn fun j : Fin 32 ↦ (xs.drop 32)[32 * i.val + j.val]'
          (by rw [hd]; omega)) from congrArg List.ofFn (funext fun i ↦ congrArg List.ofFn
        (funext fun j ↦ by simp only [Fin.val_succ, List.getElem_drop]; congr 1; omega)),
      ih (xs.drop 32) hd, List.take_append_drop]
/-- Framing followed by canonical unframing recovers `msg` for `msg.length < 2 ^ 64`. -/ theorem
    unframeBytes_frameBytes (msg : List UInt8) (hmsg : msg.length < 2 ^ 64) :
    unframeBytes (frameBytes msg) = some msg := by
  have hflat : (frameBytes msg).flatMap (fun blk ↦ List.ofFn blk) = paddedFrameBytes msg := by
    rw [frameBytes, List.flatMap_def, List.map_ofFn]
    exact flatMap_ofFn_blocks_eq _ _ (length_paddedFrameBytes msg)
  unfold unframeBytes; dsimp only; rw [hflat, length_frameBytes]
  have hnotlt : ¬ (paddedFrameBytes msg).length < 8 := by
    rw [length_paddedFrameBytes]; dsimp [framedBlockCount]; omega
  have hdecl : ofU64Bytes ((paddedFrameBytes msg).take 8) = msg.length := by
    rw [paddedFrameBytes, List.append_assoc, List.take_left' (length_u64Bytes _),
      ofU64Bytes_u64Bytes hmsg]
  have hall : ((paddedFrameBytes msg).drop (8 + msg.length)).all (· == 0) = true := by
    rw [paddedFrameBytes, List.drop_left' (by simp [length_u64Bytes]), List.all_replicate]
    cases 32 * framedBlockCount msg.length - (8 + msg.length) <;> simp
  have hdrop : (paddedFrameBytes msg).drop 8 = msg ++ List.replicate
      (32 * framedBlockCount msg.length - (8 + msg.length)) 0 := by
    rw [paddedFrameBytes, List.append_assoc, List.drop_left' (length_u64Bytes _)]
  simp only [hnotlt, ↓reduceIte, hdecl, ne_eq, not_true_eq_false, hall, hdrop, List.take_left']
/-- Prepend `ν` leading blocks to `frameBytes msg` and convert to bit blocks. -/ @[expose] def
    prependAndEncode {ν : ℕ} (pad : Fin ν → (Fin 32 → UInt8)) (msg : List UInt8) :
    Fin (ν + framedBlockCount msg.length) → Fin defaultN → Bool := fun i ↦ bytes32ToBits <|
  if hi : i.val < ν then pad ⟨i.val, hi⟩
  else (frameBytes msg)[i.val - ν]'(by rw [length_frameBytes]; omega)
/-- Definitional expansion of `prependAndEncode`. -/ theorem prependAndEncode_def {ν : ℕ}
    (pad : Fin ν → (Fin 32 → UInt8)) (msg : List UInt8) :
    prependAndEncode pad msg = fun i ↦ bytes32ToBits
      (if hi : i.val < ν then pad ⟨i.val, hi⟩
      else (frameBytes msg)[i.val - ν]'(by rw [length_frameBytes]; omega)) := rfl
/-- Pointwise evaluation of `prependAndEncode`. -/ theorem prependAndEncode_apply {ν : ℕ}
    (pad : Fin ν → (Fin 32 → UInt8)) (msg : List UInt8)
    (i : Fin (ν + framedBlockCount msg.length)) :
    prependAndEncode pad msg i = bytes32ToBits
      (if hi : i.val < ν then pad ⟨i.val, hi⟩
      else (frameBytes msg)[i.val - ν]'(by rw [length_frameBytes]; omega)) := rfl
section
variable {q k T : ℕ} {State : Type*} (H : DomainHash State defaultN T) (iv : Fin 32 → UInt8)
/-- End-to-end message encryption: frames `msg`, prepends `pad`, runs `encStream`. -/ @[expose]
noncomputable def encMessage {ν : ℕ} (A : Matrix (Fin k) (Fin k) (NegacyclicRing q defaultN))
    (b : Fin T → Fin k → NegacyclicRing q defaultN) (pad : Fin ν → (Fin 32 → UInt8))
    (msg : List UInt8)
    (r f : Fin (ν + framedBlockCount msg.length) → Fin k → NegacyclicRing q defaultN)
    (g : Fin (ν + framedBlockCount msg.length) → NegacyclicRing q defaultN) :
    Fin (ν + framedBlockCount msg.length) →
      (Fin k → NegacyclicRing q defaultN) × NegacyclicRing q defaultN :=
  encStream (by decide) H iv A b r f g (prependAndEncode pad msg)
/-- Definitional expansion of `encMessage`. -/ theorem encMessage_def {ν : ℕ}
    (A : Matrix (Fin k) (Fin k) (NegacyclicRing q defaultN))
    (b : Fin T → Fin k → NegacyclicRing q defaultN) (pad : Fin ν → (Fin 32 → UInt8))
    (msg : List UInt8)
    (r f : Fin (ν + framedBlockCount msg.length) → Fin k → NegacyclicRing q defaultN)
    (g : Fin (ν + framedBlockCount msg.length) → NegacyclicRing q defaultN) :
    encMessage H iv A b pad msg r f g =
      encStream (by decide) H iv A b r f g (prependAndEncode pad msg) := rfl
/-- End-to-end message decryption: runs `decStream`, drops `ν` blocks, unframes. -/ @[expose]
noncomputable def decMessage {L : ℕ} (s : Fin T → Fin k → NegacyclicRing q defaultN) (ν : ℕ)
    (c : Fin L → (Fin k → NegacyclicRing q defaultN) × NegacyclicRing q defaultN) :
    Option (List UInt8) :=
  if hν : ν ≤ L then unframeBytes <| List.ofFn fun i : Fin (L - ν) ↦
    bitsToBytes32 (decStream (by decide) H iv s c ⟨ν + i.val, by omega⟩) else none
/-- Definitional expansion of `decMessage`. -/ theorem decMessage_def {L : ℕ}
    (s : Fin T → Fin k → NegacyclicRing q defaultN) (ν : ℕ)
    (c : Fin L → (Fin k → NegacyclicRing q defaultN) × NegacyclicRing q defaultN) :
    decMessage H iv s ν c = if hν : ν ≤ L then unframeBytes <| List.ofFn fun i : Fin (L - ν) ↦
      bitsToBytes32 (decStream (by decide) H iv s c ⟨ν + i.val, by omega⟩) else none := rfl
/-- End-to-end round-trip correctness for `msg.length < 2 ^ 64` under margin. -/ theorem
    decMessage_encMessage_of_margin [NeZero q] {ν : ℕ}
    (A : Matrix (Fin k) (Fin k) (NegacyclicRing q defaultN))
    (b : Fin T → Fin k → NegacyclicRing q defaultN)
    (s_int e_int : Fin T → Fin k → NegacyclicIntRing defaultN) (pad : Fin ν → (Fin 32 → UInt8))
    (msg : List UInt8)
    (r_int f_int : Fin (ν + framedBlockCount msg.length) → Fin k → NegacyclicIntRing defaultN)
    (g_int : Fin (ν + framedBlockCount msg.length) → NegacyclicIntRing defaultN)
    (hmsg : msg.length < 2 ^ 64)
    (hb : ∀ t, b t = A *ᵥ redModqVec q defaultN (s_int t) + redModqVec q defaultN (e_int t))
    (hmargin : ∀ i : Fin (ν + framedBlockCount msg.length), ∀ c : Fin defaultN,
      |(intCoeffEquiv defaultN (by decide) (unreducedError
        (s_int (blockSelector H iv (prependAndEncode pad msg) i))
        (e_int (blockSelector H iv (prependAndEncode pad msg) i))
        (r_int i) (f_int i) (g_int i)) c : ℝ)| < (q : ℝ) / 4 - 1 / 2) :
    decMessage H iv (fun t ↦ redModqVec q defaultN (s_int t)) ν
      (encMessage H iv A b pad msg (fun i ↦ redModqVec q defaultN (r_int i))
        (fun i ↦ redModqVec q defaultN (f_int i)) (fun i ↦ redModq q defaultN (g_int i))) =
      some msg := by
  unfold decMessage encMessage; simp only [Nat.le_add_right, ↓reduceDIte]
  have hchain := (decStream_encStream_of_margin (by decide) H iv A b s_int e_int r_int f_int
    g_int (prependAndEncode pad msg) hb hmargin).2
  rw [← unframeBytes_frameBytes msg hmsg]; refine congrArg unframeBytes ?_
  refine List.ext_getElem (by rw [List.length_ofFn, length_frameBytes]; omega) fun idx h1 _ ↦ ?_
  have hi_lt : ν + idx < ν + framedBlockCount msg.length := by rw [List.length_ofFn] at h1; omega
  rw [List.getElem_ofFn, (hchain ⟨ν + idx, hi_lt⟩).2.2]; unfold prependAndEncode
  simp only [show ¬ ν + idx < ν by omega, ↓reduceDIte, bitsToBytes32_bytes32ToBits]; congr 1; omega
end
end FramingAndMessages

/-! ### Key-generation PMF, Appendix A encodings, and Section 11 properties -/
section KeyGenAndAppendixA
open scoped ENNReal
/-- Independent finite-product PMF on `Fin k → α`. -/ noncomputable def finPiPMF {α : Type*} :
    {k : ℕ} → (Fin k → PMF α) → PMF (Fin k → α)
  | 0, _ => PMF.pure finZeroElim
  | _ + 1, p => (p 0).bind fun x ↦ (finPiPMF (fun i ↦ p i.succ)).map (Fin.cons x)
/-- Pointwise mass of `finPiPMF`. -/ theorem finPiPMF_apply {α : Type*} {k : ℕ}
    (p : Fin k → PMF α) (f : Fin k → α) : finPiPMF p f = ∏ i : Fin k, p i (f i) := by
  induction k with
  | zero => rw [finPiPMF, PMF.pure_apply, Fin.prod_univ_zero, ite_eq_left (Subsingleton.elim _ _)]
  | succ k ih =>
    classical
    rw [finPiPMF, PMF.bind_apply, Fin.prod_univ_succ]
    have hpt (x : α) : p 0 x * ((finPiPMF (fun i ↦ p i.succ)).map (Fin.cons x)) f =
        if x = f 0 then p 0 (f 0) * ∏ i : Fin k, p i.succ (f i.succ) else 0 := by
      rw [PMF.map_apply]; split_ifs with hx
      · subst hx; congr 1
        refine (tsum_eq_single (Fin.tail f) fun g hg ↦ ?_).trans (by simp [ih]; rfl)
        simp [show f ≠ Fin.cons (f 0) g from fun h ↦
          hg (by ext i; simpa [Fin.tail] using (congrFun h i.succ).symm)]
      · refine mul_eq_zero_of_right _ ((tsum_congr fun a ↦ ?_).trans tsum_zero)
        simp [show f ≠ Fin.cons x a from fun h ↦ hx (by simpa using (congrFun h 0).symm)]
    simp_rw [hpt]; exact tsum_ite_eq (f 0) _
/-- Support of `finPiPMF`. -/ theorem mem_support_finPiPMF {α : Type*} {k : ℕ} (p : Fin k → PMF α)
    (f : Fin k → α) : f ∈ (finPiPMF p).support ↔ ∀ i : Fin k, f i ∈ (p i).support := by
  simp [PMF.mem_support_iff, finPiPMF_apply, Finset.prod_eq_zero_iff]
/-- `CBD_η` polynomial PMF on `NegacyclicIntRing n`. -/ @[expose] noncomputable def cbdPolyPMF
    (n η : ℕ) (hn : 1 ≤ n) : PMF (NegacyclicIntRing n) :=
  (finPiPMF fun _ : Fin n ↦ cbdPMF η).map (intCoeffEquiv n hn).symm
/-- Definitional expansion of `cbdPolyPMF`. -/ theorem cbdPolyPMF_def (n η : ℕ) (hn : 1 ≤ n) :
    cbdPolyPMF n η hn = (finPiPMF fun _ : Fin n ↦ cbdPMF η).map (intCoeffEquiv n hn).symm := rfl
/-- Pointwise mass of `cbdPolyPMF`. -/ theorem cbdPolyPMF_apply (n η : ℕ) (hn : 1 ≤ n)
    (p : NegacyclicIntRing n) : cbdPolyPMF n η hn p =
    ∏ j : Fin n, cbdPMF η (intCoeffEquiv n hn p j) := by
  classical
  rw [cbdPolyPMF, PMF.map_apply, tsum_eq_single (intCoeffEquiv n hn p)]
  · simp [(intCoeffEquiv n hn).symm_apply_apply p, finPiPMF_apply]
  · intro v hv; simp [show p ≠ (intCoeffEquiv n hn).symm v from fun h ↦ hv (by rw [h]; simp)]
/-- Support of `cbdPolyPMF`. -/ theorem mem_support_cbdPolyPMF (n η : ℕ) (hn : 1 ≤ n)
    (p : NegacyclicIntRing n) : p ∈ (cbdPolyPMF n η hn).support ↔
    ∀ j : Fin n, -(η : ℤ) ≤ intCoeffEquiv n hn p j ∧ intCoeffEquiv n hn p j ≤ η := by
  rw [PMF.mem_support_iff, cbdPolyPMF_apply]; simp only [ne_eq, Finset.prod_eq_zero_iff,
    Finset.mem_univ, true_and, not_exists, ← PMF.mem_support_iff, cbdPMF_support]
/-- `CBD_η` vector PMF on `Fin k → NegacyclicIntRing n`. -/ @[expose] noncomputable def cbdVecPMF
    (n k η : ℕ) (hn : 1 ≤ n) : PMF (Fin k → NegacyclicIntRing n) :=
  finPiPMF fun _ : Fin k ↦ cbdPolyPMF n η hn
/-- Definitional expansion of `cbdVecPMF`. -/ theorem cbdVecPMF_def (n k η : ℕ)
    (hn : 1 ≤ n) : cbdVecPMF n k η hn = finPiPMF fun _ : Fin k ↦ cbdPolyPMF n η hn := rfl
/-- Pointwise mass of `cbdVecPMF`. -/ theorem cbdVecPMF_apply (n k η : ℕ) (hn : 1 ≤ n)
    (v : Fin k → NegacyclicIntRing n) : cbdVecPMF n k η hn v = ∏ i : Fin k,
    cbdPolyPMF n η hn (v i) := by rw [cbdVecPMF, finPiPMF_apply]
/-- Support of `cbdVecPMF`. -/ theorem mem_support_cbdVecPMF (n k η : ℕ) (hn : 1 ≤ n)
    (v : Fin k → NegacyclicIntRing n) : v ∈ (cbdVecPMF n k η hn).support ↔ ∀ i j,
      -(η : ℤ) ≤ intCoeffEquiv n hn (v i) j ∧ intCoeffEquiv n hn (v i) j ≤ η := by
  rw [cbdVecPMF, mem_support_finPiPMF]; simp only [mem_support_cbdPolyPMF]
/-- Key-generation PMF: uniform `A`, independent `s_t, e_t ~ CBD_η^k`, `b_t = A s_t + e_t`. -/
@[expose] noncomputable def keyGenPMF (q n k T η : ℕ) [NeZero q] [NeZero n] :
    PMF (Matrix (Fin k) (Fin k) (NegacyclicRing q n) × (Fin T → Fin k → NegacyclicRing q n) ×
      (Fin T → Fin k → NegacyclicIntRing n) × (Fin T → Fin k → NegacyclicIntRing n)) :=
  let hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  (uniformPMF (Matrix (Fin k) (Fin k) (NegacyclicRing q n))).bind fun A ↦
    (finPiPMF fun _ : Fin T ↦ cbdVecPMF n k η hn).bind fun s ↦
      (finPiPMF fun _ : Fin T ↦ cbdVecPMF n k η hn).map fun e ↦
        (A, fun t ↦ A *ᵥ redModqVec q n (s t) + redModqVec q n (e t), s, e)
/-- Definitional expansion of `keyGenPMF`. -/ theorem keyGenPMF_def (q n k T η : ℕ) [NeZero q]
    [NeZero n] : keyGenPMF q n k T η =
      let hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
      (uniformPMF (Matrix (Fin k) (Fin k) (NegacyclicRing q n))).bind fun A ↦
        (finPiPMF fun _ : Fin T ↦ cbdVecPMF n k η hn).bind fun s ↦
          (finPiPMF fun _ : Fin T ↦ cbdVecPMF n k η hn).map fun e ↦
            (A, fun t ↦ A *ᵥ redModqVec q n (s t) + redModqVec q n (e t), s, e) := rfl
/-- Support of `keyGenPMF`: `b_t = A s_t + e_t (mod q)` and `s_t, e_t ∈ [-η, η]`. -/ theorem
    mem_support_keyGenPMF (q n k T η : ℕ) [NeZero q] [NeZero n]
    (x : Matrix (Fin k) (Fin k) (NegacyclicRing q n) × (Fin T → Fin k → NegacyclicRing q n) ×
      (Fin T → Fin k → NegacyclicIntRing n) × (Fin T → Fin k → NegacyclicIntRing n)) :
    x ∈ (keyGenPMF q n k T η).support ↔ let hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
      (∀ t : Fin T, x.2.1 t = x.1 *ᵥ redModqVec q n (x.2.2.1 t) + redModqVec q n (x.2.2.2 t)) ∧
      (∀ t i j, -(η : ℤ) ≤ intCoeffEquiv n hn (x.2.2.1 t i) j ∧
        intCoeffEquiv n hn (x.2.2.1 t i) j ≤ η) ∧
      (∀ t i j, -(η : ℤ) ≤ intCoeffEquiv n hn (x.2.2.2 t i) j ∧
        intCoeffEquiv n hn (x.2.2.2 t i) j ≤ η) := by
  rcases x with ⟨A, b, s, e⟩; unfold keyGenPMF
  simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff, support_uniformPMF,
    Set.mem_univ, true_and, mem_support_finPiPMF, mem_support_cbdVecPMF]
  refine ⟨?_, fun ⟨hb, hs, he⟩ ↦ ⟨A, s, hs, e, he, Prod.ext rfl (Prod.ext (funext fun t ↦
    (hb t).symm) rfl)⟩⟩
  rintro ⟨A', s', hs', e', he', h⟩; simp only [Prod.mk.injEq] at h
  rcases h with ⟨rfl, h21, rfl, rfl⟩; exact ⟨fun t ↦ (congrFun h21 t).symm, hs', he'⟩
/-- Pack 256 natural numbers (`< 2^12`) into 384 little-endian bytes. -/ @[expose] def packNat12
    (a : Fin 256 → ℕ) : Fin 384 → UInt8 := fun i ↦
  UInt8.ofNat (((∑ j : Fin 256, a j * (2 ^ 12) ^ j.val) / 256 ^ i.val) % 256)
/-- Unpack 384 little-endian bytes into 256 12-bit integers. -/ @[expose] def unpackNat12
    (bs : Fin 384 → UInt8) : Fin 256 → ℕ := fun j ↦
  ((∑ i : Fin 384, (bs i).toNat * 256 ^ i.val) / (2 ^ 12) ^ j.val) % 2 ^ 12
/-- 12-bit packing/unpacking round-trip for coefficients `< 2 ^ 12`. -/ theorem
    unpackNat12_packNat12 (a : Fin 256 → ℕ) (ha : ∀ j, a j < 2 ^ 12) :
    unpackNat12 (packNat12 a) = a := by
  ext j; unfold unpackNat12 packNat12; set X := ∑ j' : Fin 256, a j' * (2 ^ 12) ^ j'.val
  have h12 := digit_sum_div_mod (2 ^ 12) (by decide) 256 a ha
  have hpow : (2 ^ 12 : ℕ) ^ 256 = 256 ^ 384 := by
    rw [← pow_mul, show 12 * 256 = 8 * 384 by norm_num, pow_mul, show 2 ^ 8 = 256 by norm_num]
  have hb : ∑ i : Fin 384, (UInt8.ofNat ((X / 256 ^ i.val) % 256)).toNat * 256 ^ i.val = X := by
    simp_rw [UInt8.toNat_ofNat', show ∀ i : Fin 384, ((X / 256 ^ i.val) % 256) % 2 ^ 8 =
      (X / 256 ^ i.val) % 256 from fun _ ↦ Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))]
    exact sum_div_mod_eq 256 384 X (hpow ▸ h12.1)
  rw [hb]; exact h12.2 j
/-- Serialize `p : NegacyclicRing 3329 256` into 384 little-endian bytes. -/ @[expose]
noncomputable def packPoly12 (p : NegacyclicRing defaultQ defaultN) : Fin 384 → UInt8 :=
  packNat12 fun j ↦ (coeffEquiv defaultQ defaultN (by decide) p j).val
/-- Canonical 12-bit deserialization rejecting coefficients `≥ 3329`. -/ noncomputable def
    unpackPoly12 (bs : Fin 384 → UInt8) : Option (NegacyclicRing defaultQ defaultN) :=
  let coeffs := unpackNat12 bs; if decide (∀ j : Fin defaultN, coeffs j < defaultQ) then
    some ((coeffEquiv defaultQ defaultN (by decide)).symm fun j ↦ (coeffs j : ZMod defaultQ))
  else none
/-- Round-trip `unpackPoly12 (packPoly12 p) = some p`. -/ theorem unpackPoly12_packPoly12
    (p : NegacyclicRing defaultQ defaultN) : unpackPoly12 (packPoly12 p) = some p := by
  unfold unpackPoly12; rw [packPoly12]; dsimp only
  rw [unpackNat12_packNat12 _ fun j ↦ lt_trans (ZMod.val_lt _) (by decide)]
  simp [decide_eq_true (fun j ↦ ZMod.val_lt _)]
/-- Big-endian `U32(len)`. -/ @[expose] def u32Bytes (len : ℕ) : List UInt8 := beBytes 4 len
/-- Length of `u32Bytes len` is `4`. -/ @[simp] theorem length_u32Bytes (len : ℕ) :
    (u32Bytes len).length = 4 := length_beBytes 4 len
/-- Big-endian `U32` round-trip for `len < 2 ^ 32`. -/ theorem ofU64Bytes_u32Bytes {len : ℕ}
    (hlen : len < 2 ^ 32) : ofU64Bytes (u32Bytes len) = len :=
  ofU64Bytes_beBytes 4 len (by norm_num at hlen ⊢; exact hlen)
/-- Prefix-free tuple encoding `F(a_0, ..., a_j) = ‖_h (U32(|a_h|) ‖ a_h)`. -/ @[expose] def
    tupleEncode (args : List (List UInt8)) : List UInt8 :=
  args.flatMap fun a ↦ u32Bytes a.length ++ a
/-- Injectivity of `tupleEncode` on lists of byte strings of lengths `< 2 ^ 32`. -/ theorem
    tupleEncode_injective {args₁ args₂ : List (List UInt8)}
    (h₁ : ∀ a ∈ args₁, a.length < 2 ^ 32) (h₂ : ∀ a ∈ args₂, a.length < 2 ^ 32)
    (heq : tupleEncode args₁ = tupleEncode args₂) : args₁ = args₂ := by
  induction args₁ generalizing args₂ with
  | nil => cases args₂ with
    | nil => rfl
    | cons _ _ => have hl := congrArg List.length heq; simp [tupleEncode] at hl; omega
  | cons a₁ r₁ ih => cases args₂ with
    | nil => have hl := congrArg List.length heq; simp [tupleEncode] at hl
    | cons a₂ r₂ =>
      simp only [tupleEncode, List.flatMap_cons, List.append_assoc] at heq
      have htake := congrArg (List.take 4) heq; have hdrop := congrArg (List.drop 4) heq
      rw [List.take_left' (length_u32Bytes _), List.take_left' (length_u32Bytes _)] at htake
      rw [List.drop_left' (length_u32Bytes _), List.drop_left' (length_u32Bytes _)] at hdrop
      have hlen : a₁.length = a₂.length := by
        rw [← ofU64Bytes_u32Bytes (h₁ _ List.mem_cons_self),
          ← ofU64Bytes_u32Bytes (h₂ _ List.mem_cons_self), htake]
      obtain ⟨ha, hr⟩ := List.append_inj hdrop hlen; subst ha; congr 1
      exact ih (fun _ h ↦ h₁ _ (List.mem_cons_of_mem _ h))
        (fun _ h ↦ h₂ _ (List.mem_cons_of_mem _ h)) hr
/-- Rejection-sampling upper bound `B = T * ⌊2^256 / T⌋`. -/ @[expose] def rejectionBound
    (T : ℕ) : ℕ := T * (2 ^ 256 / T)
/-- `rejectionBound T ≤ 2 ^ 256` for all `T`. -/ theorem rejectionBound_le (T : ℕ) :
    rejectionBound T ≤ 2 ^ 256 := Nat.mul_div_le (2 ^ 256) T
/-- When `T ∣ 2 ^ 256`, rejection sampling succeeds on trial 0 (`B = 2 ^ 256`). -/ theorem
    rejectionBound_eq_of_dvd {T : ℕ} (hT : T ∣ 2 ^ 256) : rejectionBound T = 2 ^ 256 :=
  Nat.mul_div_cancel' hT
/-- At `defaultT = 16`, `rejectionBound defaultT = 2 ^ 256`. -/ theorem rejectionBound_default :
    rejectionBound defaultT = 2 ^ 256 := rejectionBound_eq_of_dvd ⟨2 ^ 252, by norm_num [defaultT]⟩
/-- Public-key bit size. -/ @[expose] def pkBitSize (l n k T : ℕ) : ℕ := l * n * (k ^ 2 + k * T)
/-- Definitional expansion of `pkBitSize`. -/ theorem pkBitSize_def (l n k T : ℕ) :
    pkBitSize l n k T = l * n * (k ^ 2 + k * T) := rfl
/-- Private-key bit size. -/ @[expose] def skBitSize (l n k T : ℕ) : ℕ := l * n * k * T
/-- Definitional expansion of `skBitSize`. -/ theorem skBitSize_def (l n k T : ℕ) :
    skBitSize l n k T = l * n * k * T := rfl
/-- Ciphertext pair bit size. -/ @[expose] def ctPairBitSize (l n k : ℕ) : ℕ := l * n * (k + 1)
/-- Definitional expansion of `ctPairBitSize`. -/ theorem ctPairBitSize_def (l n k : ℕ) :
    ctPairBitSize l n k = l * n * (k + 1) := rfl
/-- Default residue-format byte sizes for keys, ciphertext pairs, and 2048/2040-byte messages. -/
theorem default_byte_sizes : pkBitSize 12 defaultN defaultK defaultT / 8 = 21888 ∧
    skBitSize 12 defaultN defaultK defaultT / 8 = 18432 ∧
    ctPairBitSize 12 defaultN defaultK / 8 = 1536 ∧
    72 + framedBlockCount 2048 * (ctPairBitSize 12 defaultN defaultK / 8) = 99912 ∧
    72 + framedBlockCount 2040 * (ctPairBitSize 12 defaultN defaultK / 8) = 98376 := by decide
/-- Non-injectivity of `s ↦ b`: with `A = 1`, `(0, a) ≠ (a, 0)` yield the same `b = a`. -/
theorem keyGen_not_injective_of_identity {q n k : ℕ} (a : Fin k → NegacyclicIntRing n)
    (ha : a ≠ 0) : ((0 : Fin k → NegacyclicIntRing n), a) ≠ (a, 0) ∧
      (1 : Matrix (Fin k) (Fin k) (NegacyclicRing q n)) *ᵥ redModqVec q n 0 + redModqVec q n a =
        (1 : Matrix (Fin k) (Fin k) (NegacyclicRing q n)) *ᵥ redModqVec q n a +
          redModqVec q n 0 := ⟨fun h ↦ ha ((Prod.ext_iff.mp h).1.symm), by simp [Matrix.one_mulVec]⟩
/-- Concrete small-key non-injectivity witness at default parameters in `CBD_2` support. -/
theorem keyGen_not_injective_default_witness :
    let a : Fin defaultK → NegacyclicIntRing defaultN := fun _ ↦ 1
    ((0 : Fin defaultK → NegacyclicIntRing defaultN), a) ≠ (a, 0) ∧
      (1 : Matrix (Fin defaultK) (Fin defaultK) (NegacyclicRing defaultQ defaultN)) *ᵥ
          redModqVec defaultQ defaultN 0 + redModqVec defaultQ defaultN a =
        (1 : Matrix (Fin defaultK) (Fin defaultK) (NegacyclicRing defaultQ defaultN)) *ᵥ
          redModqVec defaultQ defaultN a + redModqVec defaultQ defaultN 0 ∧
      a ∈ (cbdVecPMF defaultN defaultK defaultEta (by decide)).support := by
  refine ⟨(keyGen_not_injective_of_identity (q := defaultQ) (k := defaultK) (fun _ ↦ 1)
    (fun h ↦ by have h0 := congrArg (fun v ↦ intCoeffEquiv defaultN (by decide) (v 0) 0) h
                simp at h0)).1, by simp [Matrix.one_mulVec], ?_⟩
  rw [mem_support_cbdVecPMF]; intro i j; simp only [intCoeffEquiv_one]; dsimp [defaultEta]
  split_ifs <;> omega
/-- Concrete intended-domain non-vacuity check at `q = 3329, n = 256, k = 3, T = 16` with
`xorDomainHash`, nontrivial `A` (`≠ 0, ≠ 1`), and nonzero `s, e, r, f, g` and error `δ`. -/
theorem default_scheme_nonvacuous (L : ℕ) (iv : Fin 32 → UInt8)
    (m : Fin L → Fin defaultN → Bool) :
    let A : Matrix (Fin defaultK) (Fin defaultK) (NegacyclicRing defaultQ defaultN) :=
      Matrix.of fun i j ↦ if i = j then modMk _ _ (Polynomial.C 1 + Polynomial.X) else 1
    let s_int : Fin defaultT → Fin defaultK → NegacyclicIntRing defaultN :=
      fun _ _ ↦ 1 + intMk defaultN Polynomial.X
    let e_int : Fin defaultT → Fin defaultK → NegacyclicIntRing defaultN := fun _ _ ↦ 2
    let r_int : Fin L → Fin defaultK → NegacyclicIntRing defaultN := fun _ _ ↦ 1
    let g_int : Fin L → NegacyclicIntRing defaultN := fun _ ↦ 1
    let b t := A *ᵥ redModqVec defaultQ defaultN (s_int t) + redModqVec defaultQ defaultN (e_int t)
    let H := xorDomainHash defaultN defaultT
    let c := encStream (by decide) H iv A b (fun i ↦ redModqVec defaultQ defaultN (r_int i))
      (fun i ↦ redModqVec defaultQ defaultN (r_int i))
      (fun i ↦ redModq defaultQ defaultN (g_int i)) m
    ∀ i : Fin L, decStream (by decide) H iv
      (fun t ↦ redModqVec defaultQ defaultN (s_int t)) c i = m i := by
  intro A s_int e_int r_int g_int b H c i
  have hm (idx : Fin L) (coef : Fin defaultN) : |(intCoeffEquiv defaultN (by decide)
      (unreducedError (s_int (blockSelector H iv m idx)) (e_int (blockSelector H iv m idx))
        (r_int idx) (r_int idx) (g_int idx)) coef : ℝ)| < (defaultQ : ℝ) / 4 - 1 / 2 := by
    have herr : unreducedError (s_int (blockSelector H iv m idx))
        (e_int (blockSelector H iv m idx)) (r_int idx) (r_int idx) (g_int idx) =
        4 - 3 * intMk defaultN Polynomial.X := by
      dsimp only [s_int, e_int, r_int, g_int]; rw [unreducedError]
      simp only [vecInner_apply, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      change (3 : NegacyclicIntRing defaultN) * 2 + 1 - 3 * (1 + intMk defaultN Polynomial.X) = _
      ring
    rw [herr, intCoeffEquiv_sub, Pi.sub_apply,
      show (4 : NegacyclicIntRing defaultN) = (4 : ℕ) • 1 by simp, map_nsmul, Pi.smul_apply,
      intCoeffEquiv_one, show (3 : NegacyclicIntRing defaultN) * intMk defaultN Polynomial.X =
        (3 : ℕ) • intMk defaultN Polynomial.X by simp, map_nsmul, Pi.smul_apply,
      intCoeffEquiv_X defaultN (by decide)]; split_ifs <;> norm_num [defaultQ]
  exact ((decStream_encStream_of_margin (by decide) H iv A b s_int e_int r_int r_int g_int m
    (fun _ ↦ rfl) hm).2 i).2.2
end KeyGenAndAppendixA
end Papers.arxiv_2609_38668

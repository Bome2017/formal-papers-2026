module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gergely Flamich, Spencer Hill, "Singular
   Relative Entropy Coding with Bits-Back Rejection Sampling", arXiv:2604.06055 (v1),
   https://arxiv.org/abs/2604.06055. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.BinaryHamming
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.Prod
public import Papers.arxiv_2604_06055.Defs

/-!
# Invertible Sampling, Bits-Back Coding, and Bits-Back Rejection Sampling

Formalization of Sections II-D, II-E, and III (Algorithms 2 and 3) of Gergely Flamich and
Spencer Hill, *Singular Relative Entropy Coding with Bits-Back Rejection Sampling*
(`arXiv:2604.06055v1`), built on `Defs`, `InformationTheory.pmfEntropyBase 2`, and
`PMF.uniformFintype`, under standard Lean axioms:

- **Section II-D (Stream Codes, Invertible Sampling & Prefix-Free Codes on $\mathbb{N}$)**:
  `StreamCode` and `InvertibleStreamCode` APIs, concrete bitstream codes (`bitPushStreamCode`,
  `fixedWordStreamCode`, `infiniteBitStreamCode`), constructive prefix-free Golomb–Rice and
  dyadic-offset codes (`fixedWidthBits`, `golombRiceCode`, `isPrefixFreeCode_golombRiceCode`,
  `exists_golombRiceCode_expectedLength_le`, `dyadicGolombCode`,
  `isPrefixFreeCode_dyadicGolombCode`, `exists_dyadicGolombCode_expectedLength_le`,
  `prefixFreeStreamCode`, `golombRiceStreamCode`, `dyadicGolombStreamCode`), measure and `PMF`
  pushforward laws (`map_decode_eq_prod`, `map_snd_decode_eq`, `map_fst_decode_eq`,
  `pmf_map_decode`, `pmf_map_snd_decode`), and stream codelength calculus (`idealStreamBitCost`,
  `streamLengthDelta`, `streamRealLengthDelta`, `expected_streamRealLengthDelta_sub_le`).
- **Section II-E (Bits-Back Coding & $(7, 4, 3)$-Hamming Channel)**: `bitsBackStepEncode`,
  `bitsBackStepDecode`, `bitsBackStepDecode_bitsBackStepEncode`, `bitsBackStepEncode_injective`,
  residual/imperfect variants, Bayes' rule net bit cost (`bitsBack_bayes_net_bit_cost`,
  `bitsBack_deterministic_net_bit_cost`), the $(7, 4, 3)$-Hamming bits-back code with
  `hamming74ChannelEquiv`, `hamming74BitsBack_roundTrip`, `hamming74MarginalPMF_eq_uniform`, and
  the canonical equivalence to `TauCeti.binaryHammingCode 3` (`hamming74BitEquivNonzeroBitVec3`,
  `hamming74ToZMod2`, `hamming74Encode_mem_binaryHammingCode`,
  `hamming74CodeEquivBinaryHammingCode`).
- **Section III (BBRS Encoder & Decoder, Algorithms 2 & 3)**: LIFO ANS decision decoding and
  re-encoding (`ansDecodeDecisions`, `ansReencodeDecisions`,
  `ansReencodeDecisions_ansDecodeDecisions`), BBRS encoder/decoder (`bbrsEncode`, `bbrsDecode`,
  `bbrsDecode_bbrsEncode`), Stage-2 decoded bit cost
  (`bbrsDecodedBitCost_eq_neg_logb_stoppingProb`), and marginal law tower identities
  (`bbrsMarginalPMF_eq_target`, `bbrsMarginalPMF_fiberCond_eq`, `bbrsMarginalMeasure_apply`).

## Formalization notes

None.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2604_06055

/-! ### Section II-D: Invertible Sampling and Stream Codes -/

namespace StreamCode
variable {S α : Type*} (C : StreamCode S α)

@[simp, grind =]
theorem decode_encode_eq (s : S) (x : α) : C.decode (C.encode s x) = (s, x) := C.decode_encode s x

/-- Uncurried stream encoder `(s, x) ↦ C.encode s x`. -/
def encodeUncurry (p : S × α) : S := C.encode p.1 p.2

@[simp, grind =]
theorem encodeUncurry_apply (s : S) (x : α) : C.encodeUncurry (s, x) = C.encode s x := rfl
@[simp, grind =]
theorem decode_encodeUncurry (p : S × α) : C.decode (C.encodeUncurry p) = p :=
  C.decode_encode p.1 p.2
theorem decode_comp_encodeUncurry : C.decode ∘ C.encodeUncurry = id :=
  funext C.decode_encodeUncurry
end StreamCode

namespace InvertibleStreamCode
variable {S α : Type*} (C : InvertibleStreamCode S α)

@[simp, grind =]
theorem encode_decode_eq (s : S) : C.encode (C.decode s).1 (C.decode s).2 = s := C.encode_decode s
@[simp, grind =]
theorem encodeUncurry_decode (s : S) : C.encodeUncurry (C.decode s) = s := C.encode_decode s

/-- An `InvertibleStreamCode` induces a canonical equivalence `S × α ≃ S`. -/
def toEquiv : S × α ≃ S where
  toFun := C.encodeUncurry
  invFun := C.decode
  left_inv := C.decode_encodeUncurry
  right_inv := C.encodeUncurry_decode

@[simp, grind =] theorem toEquiv_apply (p : S × α) : C.toEquiv p = C.encode p.1 p.2 := rfl
@[simp, grind =] theorem toEquiv_symm_apply (s : S) : C.toEquiv.symm s = C.decode s := rfl

/-- Construct an `InvertibleStreamCode` from any equivalence `S × α ≃ S`. -/
def ofEquiv (e : S × α ≃ S) : InvertibleStreamCode S α where
  encode s x := e (s, x)
  decode s := e.symm s
  decode_encode s x := e.symm_apply_apply (s, x)
  encode_decode s := e.apply_symm_apply s

@[simp, grind =]
theorem ofEquiv_encode (e : S × α ≃ S) (s : S) (x : α) : (ofEquiv e).encode s x = e (s, x) := rfl
@[simp, grind =]
theorem ofEquiv_decode (e : S × α ≃ S) (s : S) : (ofEquiv e).decode s = e.symm s := rfl

/-- Single-bit LIFO bitstream code on `List Bool`. -/
def bitPushStreamCode : StreamCode (List Bool) Bool where
  encode s b := b :: s
  decode | [] => ([], false) | b :: s => (s, b)
  decode_encode _ _ := rfl

@[simp, grind =]
theorem bitPushStreamCode_encode_length (s : List Bool) (b : Bool) :
    (bitPushStreamCode.encode s b).length = s.length + 1 := rfl

/-- Fixed-width $w$-bit word stream code on `List Bool`. -/
def fixedWordStreamCode (w : ℕ) : StreamCode (List Bool) (Fin w → Bool) where
  encode s word := List.ofFn word ++ s
  decode s := (s.drop w, fun i : Fin w ↦ s.getD i.val false)
  decode_encode s word := by
    ext
    · simp
    · rename_i i
      have hi : i.val < (List.ofFn word).length := by simp
      simp [List.getD, List.getElem?_append_left hi]

@[simp, grind =]
theorem fixedWordStreamCode_encode_length (w : ℕ) (s : List Bool) (word : Fin w → Bool) :
    ((fixedWordStreamCode w).encode s word).length = s.length + w := by
  simp [fixedWordStreamCode, Nat.add_comm]

/-- Canonical invertible stream code on infinite binary seed streams `ℕ → Bool`. -/
def infiniteBitStreamCode : InvertibleStreamCode (ℕ → Bool) Bool where
  encode s b n := match n with | 0 => b | m + 1 => s m
  decode s := (fun n ↦ s (n + 1), s 0)
  decode_encode _ _ := by ext <;> rfl
  encode_decode _ := by funext n; cases n <;> rfl

/-- Joint measure law of invertible sampling: if `C.encodeUncurry` pushes `μS.prod P` forward to
`μS`, then `C.decode` pushes `μS` forward to `μS.prod P`. -/
theorem map_decode_eq_prod [MeasurableSpace S] [MeasurableSpace α]
    (μS : Measure S) (P : Measure α)
    (h_enc : Measurable C.encodeUncurry) (h_dec : Measurable C.decode)
    (h_pres : (μS.prod P).map C.encodeUncurry = μS) :
    μS.map C.decode = μS.prod P := by
  calc
    μS.map C.decode = ((μS.prod P).map C.encodeUncurry).map C.decode := by rw [h_pres]
    _ = (μS.prod P).map (C.decode ∘ C.encodeUncurry) := Measure.map_map h_dec h_enc
    _ = μS.prod P := by rw [C.decode_comp_encodeUncurry, Measure.map_id]

/-- Sample marginal law of invertible sampling: decoded symbols follow `P`. -/
theorem map_snd_decode_eq [MeasurableSpace S] [MeasurableSpace α]
    (μS : Measure S) (P : Measure α) [IsProbabilityMeasure μS] [SFinite P]
    (h_enc : Measurable C.encodeUncurry) (h_dec : Measurable C.decode)
    (h_pres : (μS.prod P).map C.encodeUncurry = μS) :
    μS.map (fun s ↦ (C.decode s).2) = P := by
  change μS.map (Prod.snd ∘ C.decode) = P
  rw [← Measure.map_map measurable_snd h_dec, C.map_decode_eq_prod μS P h_enc h_dec h_pres]
  exact Measure.snd_prod

/-- Updated stream marginal law of invertible sampling: updated streams follow `μS`. -/
theorem map_fst_decode_eq [MeasurableSpace S] [MeasurableSpace α]
    (μS : Measure S) (P : Measure α) [IsProbabilityMeasure P]
    (h_enc : Measurable C.encodeUncurry) (h_dec : Measurable C.decode)
    (h_pres : (μS.prod P).map C.encodeUncurry = μS) :
    μS.map (fun s ↦ (C.decode s).1) = μS := by
  change μS.map (Prod.fst ∘ C.decode) = μS
  rw [← Measure.map_map measurable_fst h_dec, C.map_decode_eq_prod μS P h_enc h_dec h_pres]
  exact Measure.fst_prod

/-- Discrete `PMF` joint law of invertible sampling. -/
theorem pmf_map_decode (q : PMF (S × α)) (pS : PMF S) (h_pres : q.map C.encodeUncurry = pS) :
    pS.map C.decode = q := by
  rw [← h_pres, PMF.map_comp, C.decode_comp_encodeUncurry, PMF.map_id]

/-- Discrete `PMF` sample marginal law of invertible sampling. -/
theorem pmf_map_snd_decode (q : PMF (S × α)) (pS : PMF S) (h_pres : q.map C.encodeUncurry = pS) :
    pS.map (fun s ↦ (C.decode s).2) = q.map Prod.snd := by
  change pS.map (Prod.snd ∘ C.decode) = q.map Prod.snd
  rw [← PMF.map_comp, C.pmf_map_decode q pS h_pres]

end InvertibleStreamCode

/-! #### Stream Codelength Calculus -/

/-- The ideal Shannon stream bit cost $-\log_2 P(x)$ for encoding $x$ under `p : PMF α`. -/
def idealStreamBitCost {α : Type*} (p : PMF α) (x : α) : ℝ := -binaryLog (p x).toReal

theorem idealStreamBitCost_def {α : Type*} (p : PMF α) (x : α) :
    idealStreamBitCost p x = -binaryLog (p x).toReal := rfl

/-- The signed integer bitstream length change $|C_P(s, x)| - |s|$ on `List Bool`. -/
def streamLengthDelta {α : Type*} (C : StreamCode (List Bool) α) (s : List Bool) (x : α) : ℤ :=
  ((C.encode s x).length : ℤ) - (s.length : ℤ)

/-- The real-valued bitstream length change $|C_P(s, x)| - |s|$ on `List Bool`. -/
def streamRealLengthDelta {α : Type*} (C : StreamCode (List Bool) α) (s : List Bool) (x : α) : ℝ :=
  ((C.encode s x).length : ℝ) - (s.length : ℝ)

@[simp, grind =]
theorem streamRealLengthDelta_bitPushStreamCode (s : List Bool) (b : Bool) :
    streamRealLengthDelta InvertibleStreamCode.bitPushStreamCode s b = 1 := by
  simp [streamRealLengthDelta]

@[simp, grind =]
theorem streamRealLengthDelta_fixedWordStreamCode (w : ℕ) (s : List Bool) (word : Fin w → Bool) :
    streamRealLengthDelta (InvertibleStreamCode.fixedWordStreamCode w) s word = (w : ℝ) := by
  simp [streamRealLengthDelta]

private theorem pmfEntropyBase_two_eq_sum_idealStreamBitCost {α : Type*} [Fintype α] (p : PMF α) :
    InformationTheory.pmfEntropyBase 2 p = ∑ x : α, (p x).toReal * idealStreamBitCost p x := by
  rw [InformationTheory.pmfEntropyBase_def, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Real.negMulLog, idealStreamBitCost_def, binaryLog_eq_log_div_log_two]
  simp only [Nat.cast_ofNat]; ring

/-- If a bitstream code `C` satisfies $||C(s, x)| - |s| - (-\log_2 P(x))| \le \varepsilon$ for
every symbol $x$, then its expected stream length increase is within $\varepsilon$ of the canonical
binary Shannon entropy `InformationTheory.pmfEntropyBase 2 p`. -/
theorem expected_streamRealLengthDelta_sub_le {α : Type*} [Fintype α]
    (C : StreamCode (List Bool) α) (p : PMF α) (s : List Bool) {ε : ℝ}
    (h_approx : ∀ x : α, |streamRealLengthDelta C s x - idealStreamBitCost p x| ≤ ε) :
    |(∑ x : α, (p x).toReal * streamRealLengthDelta C s x) -
      InformationTheory.pmfEntropyBase 2 p| ≤ ε := by
  have hsum1 : ∑ x : α, (p x).toReal = 1 := by
    have h1 : ∑ x : α, p x = 1 := by simpa [tsum_fintype] using p.tsum_coe
    rw [← ENNReal.toReal_sum (fun x _ ↦ PMF.apply_ne_top p x), h1, ENNReal.toReal_one]
  rw [pmfEntropyBase_two_eq_sum_idealStreamBitCost, ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  calc
    |∑ x : α, (p x).toReal * (streamRealLengthDelta C s x - idealStreamBitCost p x)|
      ≤ ∑ x : α, |(p x).toReal * (streamRealLengthDelta C s x - idealStreamBitCost p x)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ x : α, (p x).toReal * |streamRealLengthDelta C s x - idealStreamBitCost p x| :=
        Finset.sum_congr rfl fun _ _ ↦ by rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    _ ≤ ∑ x : α, (p x).toReal * ε :=
        Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (h_approx x) ENNReal.toReal_nonneg
    _ = ε := by rw [← Finset.sum_mul, hsum1, one_mul]

/-! #### Constructive Prefix-Free Golomb–Rice and Dyadic-Offset Codes on $\mathbb{N}$ -/

/-- Fixed-width `w`-bit little-endian binary encoding of `n : ℕ`. -/
def fixedWidthBits (w n : ℕ) : List Bool :=
  List.ofFn (fun i : Fin w ↦ n.testBit i.val)

@[simp, grind =]
theorem fixedWidthBits_length (w n : ℕ) : (fixedWidthBits w n).length = w := by
  simp [fixedWidthBits]

/-- `fixedWidthBits w` is injective on `{0, …, 2^w - 1}`. -/
theorem fixedWidthBits_inj {w n₁ n₂ : ℕ} (h₁ : n₁ < 2 ^ w) (h₂ : n₂ < 2 ^ w)
    (heq : fixedWidthBits w n₁ = fixedWidthBits w n₂) : n₁ = n₂ := by
  refine Nat.eq_of_testBit_eq fun i ↦ ?_
  by_cases hi : i < w
  · have hget := congrArg (fun l : List Bool ↦ l[i]?) heq
    simpa [fixedWidthBits, hi] using hget
  · have hwi : 2 ^ w ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (Nat.le_of_not_lt hi)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le h₁ hwi),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le h₂ hwi)]

/-- Golomb–Rice prefix-free code of parameter `b : ℕ`: unary quotient `n / 2^b` (`true`s terminated
by `false`) followed by the `b`-bit remainder `n % 2^b`. -/
def golombRiceCode (b n : ℕ) : List Bool :=
  List.replicate (n / 2 ^ b) true ++ false :: fixedWidthBits b (n % 2 ^ b)

@[simp, grind =]
theorem golombRiceCode_length (b n : ℕ) :
    (golombRiceCode b n).length = n / 2 ^ b + b + 1 := by
  simp [golombRiceCode, Nat.add_assoc]

private lemma unary_prefix_eq {q₁ q₂ : ℕ} {t₁ t₂ : List Bool}
    (h : List.replicate q₁ true ++ false :: t₁ <+: List.replicate q₂ true ++ false :: t₂) :
    q₁ = q₂ ∧ t₁ <+: t₂ := by
  induction q₁ generalizing q₂ with
  | zero =>
    cases q₂ with
    | zero => simpa using h
    | succ q₂' => simp [List.replicate_succ] at h
  | succ q₁' ih =>
    cases q₂ with
    | zero => simp [List.replicate_succ] at h
    | succ q₂' =>
      simp only [List.replicate_succ, List.cons_append, List.cons_prefix_cons, true_and] at h
      obtain ⟨hq, ht⟩ := ih h
      exact ⟨congrArg Nat.succ hq, ht⟩

private lemma eq_of_prefix_append_of_length_eq {α : Type*} {u v r : List α}
    (hpre : u <+: v ++ r) (hlen : u.length = v.length) : u = v := by
  rcases hpre with ⟨s, hs⟩
  have htake := congrArg (List.take u.length) hs
  rw [List.take_left, hlen, List.take_left] at htake
  exact htake

private lemma golombRiceCode_prefix_append {b n₁ n₂ : ℕ} {r : List Bool}
    (h : golombRiceCode b n₁ <+: golombRiceCode b n₂ ++ r) : n₁ = n₂ := by
  have h' : List.replicate (n₁ / 2 ^ b) true ++ false :: fixedWidthBits b (n₁ % 2 ^ b) <+:
      List.replicate (n₂ / 2 ^ b) true ++ false :: (fixedWidthBits b (n₂ % 2 ^ b) ++ r) := by
    simpa [golombRiceCode, List.append_assoc] using h
  obtain ⟨hq, hrem_pre⟩ := unary_prefix_eq h'
  have hrem_eq : fixedWidthBits b (n₁ % 2 ^ b) = fixedWidthBits b (n₂ % 2 ^ b) :=
    eq_of_prefix_append_of_length_eq hrem_pre (by simp)
  have hmod : n₁ % 2 ^ b = n₂ % 2 ^ b :=
    fixedWidthBits_inj (Nat.mod_lt _ (by positivity)) (Nat.mod_lt _ (by positivity)) hrem_eq
  rw [← Nat.div_add_mod n₁ (2 ^ b), ← Nat.div_add_mod n₂ (2 ^ b), hq, hmod]

/-- Every Golomb–Rice code `golombRiceCode b` is prefix-free on `ℕ`. -/
theorem isPrefixFreeCode_golombRiceCode (b : ℕ) :
    InformationTheory.IsPrefixFreeCode (golombRiceCode b) :=
  InformationTheory.isPrefixFreeCode_iff_forall_prefix.mpr fun _ _ h ↦
    golombRiceCode_prefix_append (b := b) (r := []) (by simpa using h)

private lemma exists_golombRiceParam_bound {μ : ℝ} (hμ : 0 ≤ μ) :
    ∃ b : ℕ, μ / (2 : ℝ) ^ b + (b : ℝ) + 1 ≤ Real.logb 2 (μ + 1) + 3 := by
  let m : ℕ := Nat.floor μ + 1
  let b : ℕ := Nat.log 2 m + 1
  refine ⟨b, ?_⟩
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
  have hμ_lt_m : μ < (m : ℝ) := by
    simpa [m, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one μ
  have hm_le : (m : ℝ) ≤ μ + 1 := by
    simpa [m, Nat.cast_add, Nat.cast_one] using add_le_add_right (Nat.floor_le hμ) 1
  have hm1_le : ((m + 1 : ℕ) : ℝ) ≤ ((2 ^ b : ℕ) : ℝ) :=
    Nat.cast_le.mpr (Nat.lt_pow_succ_log_self (by norm_num) m)
  push_cast at hm1_le
  have hdiv_le : μ / (2 : ℝ) ^ b ≤ 1 := (div_le_one hpow_pos).mpr (by linarith)
  have hpow_nat : ((2 ^ Nat.log 2 m : ℕ) : ℝ) ≤ (m : ℝ) :=
    Nat.cast_le.mpr (Nat.pow_log_le_self 2 (Nat.succ_ne_zero _))
  push_cast at hpow_nat
  have hpow_le : (2 : ℝ) ^ b ≤ 2 * (μ + 1) := by
    have hb_eq : (2 : ℝ) ^ b = 2 * (2 : ℝ) ^ (Nat.log 2 m) := by simp [b, pow_succ, mul_comm]
    linarith
  have hlog : Real.logb 2 ((2 : ℝ) ^ b) ≤ Real.logb 2 (2 * (μ + 1)) :=
    Real.logb_le_logb_of_le (by norm_num) hpow_pos hpow_le
  have h2b : Real.logb 2 ((2 : ℝ) ^ b) = (b : ℝ) := by
    rw [← Real.rpow_natCast, Real.logb_rpow (by norm_num) (by norm_num)]
  have hmul : Real.logb 2 (2 * (μ + 1)) = 1 + Real.logb 2 (μ + 1) := by
    rw [Real.logb_mul (by norm_num) (by linarith), Real.logb_self_eq_one (by norm_num)]
  linarith

private lemma nat_div_two_pow_cast_le (b n : ℕ) :
    ((n / 2 ^ b : ℕ) : ℝ) ≤ (n : ℝ) / (2 : ℝ) ^ b := by
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
  rw [le_div_iff₀ hpow_pos]
  have hnat : ((n / 2 ^ b * 2 ^ b : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.div_mul_le_self n _)
  simpa [Nat.cast_mul, Nat.cast_pow] using hnat

/-- Expected codelength upper bound for Golomb–Rice coding: any probability mass function `p` on
`ℕ` with finite mean bounded by `μ ≥ 0` admits a parameter `b : ℕ` with expected Golomb–Rice
codelength at most $\log_2(\mu + 1) + 3$. -/
theorem exists_golombRiceCode_expectedLength_le (p : ℕ → ℝ) (hp : ∀ j, 0 ≤ p j)
    (hsum : HasSum p 1) (hmean_sum : Summable (fun j : ℕ ↦ (j : ℝ) * p j))
    {μ : ℝ} (hμ : 0 ≤ μ) (hmean : (∑' j : ℕ, (j : ℝ) * p j) ≤ μ) :
    ∃ b : ℕ, Summable (fun j ↦ p j * ((golombRiceCode b j).length : ℝ)) ∧
      (∑' j, p j * ((golombRiceCode b j).length : ℝ)) ≤ Real.logb 2 (μ + 1) + 3 := by
  obtain ⟨b, hb⟩ := exists_golombRiceParam_bound hμ
  have hdom1 : Summable (fun j : ℕ ↦ ((2 : ℝ) ^ b)⁻¹ * ((j : ℝ) * p j)) := hmean_sum.mul_left _
  have hdom2 : Summable (fun j ↦ ((b : ℝ) + 1) * p j) := hsum.summable.mul_left _
  have hdom := hdom1.add hdom2
  have hpt : ∀ j : ℕ, p j * ((golombRiceCode b j).length : ℝ) ≤
      ((2 : ℝ) ^ b)⁻¹ * ((j : ℝ) * p j) + ((b : ℝ) + 1) * p j := fun j ↦ by
    have hlen : ((golombRiceCode b j).length : ℝ) ≤ (j : ℝ) / (2 : ℝ) ^ b + (b : ℝ) + 1 := by
      rw [golombRiceCode_length]; push_cast; linarith [nat_div_two_pow_cast_le b j]
    calc
      p j * ((golombRiceCode b j).length : ℝ)
        ≤ p j * ((j : ℝ) / (2 : ℝ) ^ b + (b : ℝ) + 1) := mul_le_mul_of_nonneg_left hlen (hp j)
      _ = ((2 : ℝ) ^ b)⁻¹ * ((j : ℝ) * p j) + ((b : ℝ) + 1) * p j := by ring
  have hsumm : Summable (fun j ↦ p j * ((golombRiceCode b j).length : ℝ)) :=
    Summable.of_nonneg_of_le (fun j ↦ mul_nonneg (hp j) (Nat.cast_nonneg _)) hpt hdom
  refine ⟨b, hsumm, ?_⟩
  have hle := hsumm.tsum_le_tsum hpt hdom
  rw [hdom1.tsum_add hdom2, tsum_mul_left, tsum_mul_left, hsum.tsum_eq, mul_one] at hle
  have hmean' : ((2 : ℝ) ^ b)⁻¹ * (∑' j : ℕ, (j : ℝ) * p j) ≤ μ / (2 : ℝ) ^ b := by
    rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_left hmean (by positivity)
  linarith

/-- Dyadic-offset prefix-free code on `ℕ`: encodes `j = ⌊log₂(k + 1)⌋` using `golombRiceCode b j`
followed by the `j`-bit offset `(k + 1) - 2^j`. -/
def dyadicGolombCode (b k : ℕ) : List Bool :=
  let j := Nat.log 2 (k + 1)
  golombRiceCode b j ++ fixedWidthBits j ((k + 1) - 2 ^ j)

@[simp, grind =]
theorem dyadicGolombCode_length (b k : ℕ) :
    (dyadicGolombCode b k).length = Nat.log 2 (k + 1) / 2 ^ b + b + 1 + Nat.log 2 (k + 1) := by
  simp [dyadicGolombCode]

/-- Real-valued codelength upper bound for `dyadicGolombCode`. -/
theorem dyadicGolombCode_length_le (b k : ℕ) :
    ((dyadicGolombCode b k).length : ℝ) ≤
      (Nat.log 2 (k + 1) : ℝ) + (Nat.log 2 (k + 1) : ℝ) / (2 : ℝ) ^ b + (b : ℝ) + 1 := by
  rw [dyadicGolombCode_length]; push_cast; linarith [nat_div_two_pow_cast_le b (Nat.log 2 (k + 1))]

/-- Every dyadic-offset Golomb–Rice code `dyadicGolombCode b` is prefix-free on `ℕ`. -/
theorem isPrefixFreeCode_dyadicGolombCode (b : ℕ) :
    InformationTheory.IsPrefixFreeCode (dyadicGolombCode b) := by
  refine InformationTheory.isPrefixFreeCode_iff_forall_prefix.mpr fun k₁ k₂ h ↦ ?_
  set j₁ := Nat.log 2 (k₁ + 1)
  set j₂ := Nat.log 2 (k₂ + 1)
  have hj : j₁ = j₂ := golombRiceCode_prefix_append ((List.prefix_append _ _).trans h)
  have hrem_pre : fixedWidthBits j₁ ((k₁ + 1) - 2 ^ j₁) <+:
      fixedWidthBits j₂ ((k₂ + 1) - 2 ^ j₂) := by
    have h' : golombRiceCode b j₁ ++ fixedWidthBits j₁ ((k₁ + 1) - 2 ^ j₁) <+:
        golombRiceCode b j₁ ++ fixedWidthBits j₂ ((k₂ + 1) - 2 ^ j₂) := by
      simpa [dyadicGolombCode, j₁, j₂, hj] using h
    rcases h' with ⟨s, hs⟩
    rw [List.append_assoc] at hs
    exact ⟨s, List.append_cancel_left hs⟩
  have hrem_eq : fixedWidthBits j₁ ((k₁ + 1) - 2 ^ j₁) = fixedWidthBits j₁ ((k₂ + 1) - 2 ^ j₁) := by
    rw [← hj] at hrem_pre
    simpa using eq_of_prefix_append_of_length_eq (r := []) (by simpa using hrem_pre) (by simp)
  have h1_le : 2 ^ j₁ ≤ k₁ + 1 := Nat.pow_log_le_self 2 (Nat.succ_ne_zero k₁)
  have h2_le : 2 ^ j₁ ≤ k₂ + 1 := hj ▸ Nat.pow_log_le_self 2 (Nat.succ_ne_zero k₂)
  have h1_lt : k₁ + 1 < 2 ^ (j₁ + 1) := Nat.lt_pow_succ_log_self (by norm_num) (k₁ + 1)
  have h2_lt : k₂ + 1 < 2 ^ (j₁ + 1) := hj ▸ Nat.lt_pow_succ_log_self (by norm_num) (k₂ + 1)
  have hoff : (k₁ + 1) - 2 ^ j₁ = (k₂ + 1) - 2 ^ j₁ :=
    fixedWidthBits_inj (by rw [pow_succ, mul_two] at h1_lt; omega)
      (by rw [pow_succ, mul_two] at h2_lt; omega) hrem_eq
  omega

/-- Prefix-append injectivity of `dyadicGolombCode b`: if `dyadicGolombCode b k₁ ++ r₁ =
dyadicGolombCode b k₂ ++ r₂`, then `k₁ = k₂` and `r₁ = r₂`. -/
theorem dyadicGolombCode_prefix_inj (b : ℕ) {k₁ k₂ : ℕ} {r₁ r₂ : List Bool}
    (h : dyadicGolombCode b k₁ ++ r₁ = dyadicGolombCode b k₂ ++ r₂) :
    k₁ = k₂ ∧ r₁ = r₂ := by
  have hpf := InformationTheory.isPrefixFreeCode_iff_forall_prefix.mp
    (isPrefixFreeCode_dyadicGolombCode b)
  rcases List.append_eq_append_iff.mp h with ⟨s, hs, _⟩ | ⟨s, hs, _⟩
  · have hk : k₁ = k₂ := hpf k₁ k₂ ⟨s, hs.symm⟩; subst hk; exact ⟨rfl, List.append_cancel_left h⟩
  · have hk : k₂ = k₁ := hpf k₂ k₁ ⟨s, hs.symm⟩; subst hk; exact ⟨rfl, List.append_cancel_left h⟩

/-- Expected codelength upper bound for dyadic-offset Golomb–Rice coding: if `p` on `ℕ` has
`∑' k, ⌊log₂(k + 1)⌋ * p k ≤ μ` with `0 ≤ μ`, then there exists `b : ℕ` with expected
`dyadicGolombCode b` codelength at most $\mu + \log_2(\mu + 1) + 3$. -/
theorem exists_dyadicGolombCode_expectedLength_le (p : ℕ → ℝ) (hp : ∀ k, 0 ≤ p k)
    (hsum : HasSum p 1) (hmean_sum : Summable (fun k ↦ (Nat.log 2 (k + 1) : ℝ) * p k))
    {μ : ℝ} (hμ : 0 ≤ μ) (hmean : (∑' k, (Nat.log 2 (k + 1) : ℝ) * p k) ≤ μ) :
    ∃ b : ℕ, Summable (fun k ↦ p k * ((dyadicGolombCode b k).length : ℝ)) ∧
      (∑' k, p k * ((dyadicGolombCode b k).length : ℝ)) ≤ μ + Real.logb 2 (μ + 1) + 3 := by
  obtain ⟨b, hb⟩ := exists_golombRiceParam_bound hμ
  have hdom1 : Summable (fun k ↦ (1 + ((2 : ℝ) ^ b)⁻¹) * ((Nat.log 2 (k + 1) : ℝ) * p k)) :=
    hmean_sum.mul_left _
  have hdom2 : Summable (fun k ↦ ((b : ℝ) + 1) * p k) := hsum.summable.mul_left _
  have hdom := hdom1.add hdom2
  have hpt : ∀ k : ℕ, p k * ((dyadicGolombCode b k).length : ℝ) ≤
      (1 + ((2 : ℝ) ^ b)⁻¹) * ((Nat.log 2 (k + 1) : ℝ) * p k) + ((b : ℝ) + 1) * p k := fun k ↦ by
    calc
      p k * ((dyadicGolombCode b k).length : ℝ)
        ≤ p k * ((Nat.log 2 (k + 1) : ℝ) + (Nat.log 2 (k + 1) : ℝ) / (2 : ℝ) ^ b + (b : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left (dyadicGolombCode_length_le b k) (hp k)
      _ = (1 + ((2 : ℝ) ^ b)⁻¹) * ((Nat.log 2 (k + 1) : ℝ) * p k) + ((b : ℝ) + 1) * p k := by
          ring
  have hsumm : Summable (fun k ↦ p k * ((dyadicGolombCode b k).length : ℝ)) :=
    Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (hp k) (Nat.cast_nonneg _)) hpt hdom
  refine ⟨b, hsumm, ?_⟩
  have hle := hsumm.tsum_le_tsum hpt hdom
  rw [hdom1.tsum_add hdom2, tsum_mul_left, tsum_mul_left, hsum.tsum_eq, mul_one] at hle
  have hmean' : (1 + ((2 : ℝ) ^ b)⁻¹) * (∑' k, (Nat.log 2 (k + 1) : ℝ) * p k) ≤
      μ + μ / (2 : ℝ) ^ b := by
    calc
      (1 + ((2 : ℝ) ^ b)⁻¹) * (∑' k, (Nat.log 2 (k + 1) : ℝ) * p k)
        ≤ (1 + ((2 : ℝ) ^ b)⁻¹) * μ := mul_le_mul_of_nonneg_left hmean (by positivity)
      _ = μ + μ / (2 : ℝ) ^ b := by ring
  linarith

/-- Any prefix-free binary code `c : α → List Bool` on a nonempty alphabet induces a LIFO
`StreamCode (List Bool) α` pushing `c x` onto the front of the bitstream. -/
def prefixFreeStreamCode {α : Type*} [Nonempty α] (c : α → List Bool)
    (hc : InformationTheory.IsPrefixFreeCode c) : StreamCode (List Bool) α where
  encode s x := c x ++ s
  decode := Function.invFun (fun p : List Bool × α ↦ c p.2 ++ p.1)
  decode_encode s x := by
    refine Function.leftInverse_invFun ?_ (s, x)
    intro p₁ p₂ h
    dsimp only at h
    have hpf := InformationTheory.isPrefixFreeCode_iff_forall_prefix.mp hc
    rcases List.append_eq_append_iff.mp h with ⟨t, ht, _⟩ | ⟨t, ht, _⟩
    · have hx : p₁.2 = p₂.2 := hpf _ _ ⟨t, ht.symm⟩
      rw [hx] at h; exact Prod.ext (List.append_cancel_left h) hx
    · have hx : p₂.2 = p₁.2 := hpf _ _ ⟨t, ht.symm⟩
      rw [← hx] at h; exact Prod.ext (List.append_cancel_left h) hx.symm

@[simp, grind =]
theorem prefixFreeStreamCode_encode {α : Type*} [Nonempty α] (c : α → List Bool)
    (hc : InformationTheory.IsPrefixFreeCode c) (s : List Bool) (x : α) :
    (prefixFreeStreamCode c hc).encode s x = c x ++ s := rfl

@[simp, grind =]
theorem streamRealLengthDelta_prefixFreeStreamCode {α : Type*} [Nonempty α] (c : α → List Bool)
    (hc : InformationTheory.IsPrefixFreeCode c) (s : List Bool) (x : α) :
    streamRealLengthDelta (prefixFreeStreamCode c hc) s x = ((c x).length : ℝ) := by
  simp [streamRealLengthDelta, prefixFreeStreamCode]

/-- LIFO bitstream `StreamCode (List Bool) ℕ` induced by `golombRiceCode b`. -/
def golombRiceStreamCode (b : ℕ) : StreamCode (List Bool) ℕ :=
  prefixFreeStreamCode (golombRiceCode b) (isPrefixFreeCode_golombRiceCode b)

/-- LIFO bitstream `StreamCode (List Bool) ℕ` induced by `dyadicGolombCode b`. -/
def dyadicGolombStreamCode (b : ℕ) : StreamCode (List Bool) ℕ :=
  prefixFreeStreamCode (dyadicGolombCode b) (isPrefixFreeCode_dyadicGolombCode b)

/-! ### Section II-E: Bits-Back Coding and the $(7, 4, 3)$-Hamming Code Example -/

section BitsBack

variable {S X Y : Type*} (C_cond : X → InvertibleStreamCode S Y) (C_marg : StreamCode S Y)

/-- The 3-step Bits-Back Encoder: decodes `(s', y) ← (C_cond x).decode s` using
$C_{P_{Y \mid X = x}}^{-1}$ and encodes `C_marg.encode s' y` using $C_{P_Y}$. -/
def bitsBackStepEncode (s : S) (x : X) : S :=
  let decoded := (C_cond x).decode s
  C_marg.encode decoded.1 decoded.2

/-- The 3-step Bits-Back Decoder: decodes `(s', y) ← C_marg.decode s''`, error-corrects
`x ← g y`, and recovers the original stream via `(C_cond x).encode s' y`. -/
def bitsBackStepDecode (g : Y → X) (s'' : S) : X × S :=
  let decoded := C_marg.decode s''
  let x := g decoded.2
  (x, (C_cond x).encode decoded.1 decoded.2)

/-- Exact bits-back round-trip theorem: whenever `g` recovers `x` from `((C_cond x).decode s).2`,
`bitsBackStepDecode` recovers `(x, s)`. -/
@[simp, grind =]
theorem bitsBackStepDecode_bitsBackStepEncode (g : Y → X) (s : S) (x : X)
    (h_corr : g ((C_cond x).decode s).2 = x) :
    bitsBackStepDecode C_cond C_marg g (bitsBackStepEncode C_cond C_marg s x) = (x, s) := by
  simp [bitsBackStepDecode, bitsBackStepEncode, h_corr]

/-- Joint injectivity of `bitsBackStepEncode` when `g` recovers `x` from every decoded output. -/
theorem bitsBackStepEncode_injective (g : Y → X)
    (h_corr : ∀ (s : S) (x : X), g ((C_cond x).decode s).2 = x)
    {s₁ s₂ : S} {x₁ x₂ : X}
    (h : bitsBackStepEncode C_cond C_marg s₁ x₁ = bitsBackStepEncode C_cond C_marg s₂ x₂) :
    s₁ = s₂ ∧ x₁ = x₂ := by
  have hdec := congrArg (bitsBackStepDecode C_cond C_marg g) h
  rw [bitsBackStepDecode_bitsBackStepEncode C_cond C_marg g s₁ x₁ (h_corr s₁ x₁),
    bitsBackStepDecode_bitsBackStepEncode C_cond C_marg g s₂ x₂ (h_corr s₂ x₂)] at hdec
  exact ⟨(Prod.mk.injEq x₁ s₁ x₂ s₂ ▸ hdec).2, (Prod.mk.injEq x₁ s₁ x₂ s₂ ▸ hdec).1⟩

/-- Residual bits-back encoder for imperfect recovery $\hat{X} = g(Y)$. -/
def bitsBackResidualEncode {XHat : Type*}
    (g : Y → XHat) (C_res : XHat → StreamCode S X) (s : S) (x : X) : S :=
  let decoded := (C_cond x).decode s
  (C_res (g decoded.2)).encode (C_marg.encode decoded.1 decoded.2) x

/-- Two-part bits-back encoder with residual stream code `C_res : StreamCode S X`. -/
def bitsBackImperfectEncode (C_res : StreamCode S X) (s : S) (x : X) : S :=
  C_res.encode (bitsBackStepEncode C_cond C_marg s x) x

/-- Decoder corresponding to `bitsBackImperfectEncode`. -/
def bitsBackImperfectDecode (C_res : StreamCode S X) (s_out : S) : X × S :=
  let p_res := C_res.decode s_out
  let p_marg := C_marg.decode p_res.1
  (p_res.2, (C_cond p_res.2).encode p_marg.1 p_marg.2)

@[simp, grind =]
theorem bitsBackImperfectDecode_bitsBackImperfectEncode (C_res : StreamCode S X) (s : S) (x : X) :
    bitsBackImperfectDecode C_cond C_marg C_res
      (bitsBackImperfectEncode C_cond C_marg C_res s x) = (x, s) := by
  simp [bitsBackImperfectDecode, bitsBackImperfectEncode, bitsBackStepEncode]

end BitsBack

/-- Exact net stream length change of `bitsBackStepEncode` on bitstreams `List Bool`. -/
theorem bitsBackStepEncode_realLengthDelta {X Y : Type*}
    (C_cond : X → InvertibleStreamCode (List Bool) Y)
    (C_marg : StreamCode (List Bool) Y) (s : List Bool) (x : X) :
    ((bitsBackStepEncode C_cond C_marg s x).length : ℝ) - (s.length : ℝ) =
      streamRealLengthDelta C_marg ((C_cond x).decode s).1 ((C_cond x).decode s).2 -
        streamRealLengthDelta (C_cond x).toStreamCode
          ((C_cond x).decode s).1 ((C_cond x).decode s).2 := by
  have hs := (C_cond x).encode_decode s
  simp [bitsBackStepEncode, streamRealLengthDelta, hs]

/-- Bayes' rule net stream length identity:
$-\log_2 P_Y(y) - (-\log_2 P_{Y \mid X}(y \mid x)) = -\log_2(P_Y(y)/P_{Y \mid X}(y \mid x))
= -\log_2(P_X(x)/P_{X \mid Y}(x \mid y))$. -/
theorem bitsBack_bayes_net_bit_cost {pX pY pY_given_X pX_given_Y : ℝ}
    (hpY : 0 < pY) (hpY_given_X : 0 < pY_given_X) (hpX_given_Y : 0 < pX_given_Y)
    (h_bayes : pX * pY_given_X = pY * pX_given_Y) :
    (-binaryLog pY) - (-binaryLog pY_given_X) = -binaryLog (pY / pY_given_X) ∧
      -binaryLog (pY / pY_given_X) = -binaryLog (pX / pX_given_Y) := by
  refine ⟨by rw [binaryLog_div hpY.ne' hpY_given_X.ne']; ring, ?_⟩
  have h_ratio : pY / pY_given_X = pX / pX_given_Y := by
    rw [div_eq_div_iff hpY_given_X.ne' hpX_given_Y.ne']; linarith
  rw [h_ratio]

/-- Deterministic recovery specialization of `bitsBack_bayes_net_bit_cost`:
when $P_{X \mid Y}(x \mid y) = 1$, the net bit cost equals $-\log_2 P_X(x)$. -/
theorem bitsBack_deterministic_net_bit_cost {pX pY pY_given_X pX_given_Y : ℝ}
    (hpY : 0 < pY) (hpY_given_X : 0 < pY_given_X)
    (h_bayes : pX * pY_given_X = pY * pX_given_Y) (h_det : pX_given_Y = 1) :
    (-binaryLog pY) - (-binaryLog pY_given_X) = -binaryLog pX := by
  obtain ⟨h₁, h₂⟩ := bitsBack_bayes_net_bit_cost hpY hpY_given_X (by linarith) h_bayes
  rw [h₁, h₂, h_det, div_one]

/-! #### Concrete $(7, 4, 3)$-Hamming Code Bits-Back Example -/

/-- The $(7, 4, 3)$-Hamming encoder mapping `m : Fin 4 → Bool` to `Fin 7 → Bool`. -/
def hamming74Encode (m : Fin 4 → Bool) : Fin 7 → Bool
  | ⟨0, _⟩ => xor (xor (m 0) (m 1)) (m 3)
  | ⟨1, _⟩ => xor (xor (m 0) (m 2)) (m 3)
  | ⟨2, _⟩ => m 0
  | ⟨3, _⟩ => xor (xor (m 1) (m 2)) (m 3)
  | ⟨4, _⟩ => m 1 | ⟨5, _⟩ => m 2 | ⟨6, _⟩ => m 3

/-- The $3$-bit parity-check syndrome of `y : Fin 7 → Bool` for the $(7, 4, 3)$-Hamming code. -/
def hamming74Syndrome (y : Fin 7 → Bool) : Fin 3 → Bool
  | ⟨0, _⟩ => xor (xor (xor (y 0) (y 2)) (y 4)) (y 6)
  | ⟨1, _⟩ => xor (xor (xor (y 1) (y 2)) (y 5)) (y 6)
  | ⟨2, _⟩ => xor (xor (xor (y 3) (y 4)) (y 5)) (y 6)

/-- Integer syndrome address in $\{0, \dots, 7\}$ computed from a $3$-bit syndrome `s`. -/
def hamming74AddressOfSyndrome (s : Fin 3 → Bool) : ℕ :=
  (if s 0 then 1 else 0) + 2 * (if s 1 then 1 else 0) + 4 * (if s 2 then 1 else 0)

/-- Integer syndrome address of a $7$-bit received word `y : Fin 7 → Bool`. -/
def hamming74SyndromeAddress (y : Fin 7 → Bool) : ℕ :=
  hamming74AddressOfSyndrome (hamming74Syndrome y)

/-- Error indicator vector in $\{0, 1\}^7$ associated with a syndrome address `a : ℕ`. -/
def hamming74ErrorOfAddress (a : ℕ) : Fin 7 → Bool := fun i ↦ decide (i.val + 1 = a)

/-- The $(7, 4, 3)$-Hamming codeword error-correction function $g : \{0, 1\}^7 \to \{0, 1\}^7$. -/
def hamming74CorrectCodeword (y : Fin 7 → Bool) : Fin 7 → Bool :=
  fun i ↦ if i.val + 1 = hamming74SyndromeAddress y then !y i else y i

/-- Extract the $4$ systematic message bits (at indices $2, 4, 5, 6$) from a $7$-bit word. -/
def hamming74ExtractMessage (c : Fin 7 → Bool) : Fin 4 → Bool
  | ⟨0, _⟩ => c 2 | ⟨1, _⟩ => c 4 | ⟨2, _⟩ => c 5 | ⟨3, _⟩ => c 6

/-- The $(7, 4, 3)$-Hamming message decoder mapping `y : Fin 7 → Bool` to `Fin 4 → Bool`. -/
def hamming74Decode (y : Fin 7 → Bool) : Fin 4 → Bool :=
  hamming74ExtractMessage (hamming74CorrectCodeword y)

/-- Bitwise XOR perturbation $Y = X \oplus \epsilon$ of a $7$-bit string `x` by an error `e`. -/
def hamming74Perturb (x e : Fin 7 → Bool) : Fin 7 → Bool := fun i ↦ xor (x i) (e i)

/-- Channel output $Y = \mathrm{hamming74Encode}(m) \oplus \epsilon$ for message `m` and
error `e`. -/
def hamming74ChannelOutput (m : Fin 4 → Bool) (e : Fin 7 → Bool) : Fin 7 → Bool :=
  hamming74Perturb (hamming74Encode m) e

/-- Hamming weight (number of `true` entries) of a $7$-bit vector `v : Fin 7 → Bool`. -/
def hammingWeight7 (v : Fin 7 → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin 7 ↦ v i = true)).card

/-- The Hamming ball of radius $1$ in $\{0, 1\}^7$ ($1 + 7 = 8$ error vectors of weight $\le 1$). -/
abbrev HammingBall7Radius1 : Type := {e : Fin 7 → Bool // hammingWeight7 e ≤ 1}

@[simp, grind =]
theorem hamming74Perturb_self_right (x e : Fin 7 → Bool) :
    hamming74Perturb (hamming74Perturb x e) e = x := by funext i; simp [hamming74Perturb]

@[simp, grind =]
theorem hamming74Perturb_self_left (x y : Fin 7 → Bool) :
    hamming74Perturb x (hamming74Perturb x y) = y := by funext i; simp [hamming74Perturb]

private theorem hamming74Syndrome_perturb (x e : Fin 7 → Bool) :
    hamming74Syndrome (hamming74Perturb x e) =
      fun k ↦ xor (hamming74Syndrome x k) (hamming74Syndrome e k) := by
  have h4 : ∀ a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ : Bool,
      xor (xor (xor (xor a₀ b₀) (xor a₁ b₁)) (xor a₂ b₂)) (xor a₃ b₃) =
        xor (xor (xor (xor a₀ a₁) a₂) a₃) (xor (xor (xor b₀ b₁) b₂) b₃) := by decide
  funext k; fin_cases k <;> exact h4 _ _ _ _ _ _ _ _

private theorem hamming74CorrectCodeword_eq_perturb (y : Fin 7 → Bool) :
    hamming74CorrectCodeword y =
      hamming74Perturb y (hamming74ErrorOfAddress (hamming74SyndromeAddress y)) := by
  funext i; dsimp [hamming74CorrectCodeword, hamming74Perturb, hamming74ErrorOfAddress]
  split_ifs with h
  · rw [decide_eq_true h]; cases y i <;> rfl
  · rw [decide_eq_false h]; cases y i <;> rfl

private theorem hammingWeight7_errorOfAddress_le_one (a : ℕ) :
    hammingWeight7 (hamming74ErrorOfAddress a) ≤ 1 := by
  refine Finset.card_le_one.mpr fun i hi j hj ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, hamming74ErrorOfAddress, decide_eq_true_eq,
    true_and] at hi hj
  exact Fin.ext (by omega)

/-- The radius-$1$ Hamming ball in $\{0, 1\}^7$ is nonempty (containing the zero error vector). -/
instance instNonemptyHammingBall7Radius1 : Nonempty HammingBall7Radius1 :=
  ⟨⟨hamming74ErrorOfAddress 0, hammingWeight7_errorOfAddress_le_one 0⟩⟩

private theorem hammingWeight7_residual_le_one (y : Fin 7 → Bool) :
    hammingWeight7 (hamming74Perturb (hamming74CorrectCodeword y) y) ≤ 1 := by
  have hcomm : ∀ a b : Fin 7 → Bool, hamming74Perturb a b = hamming74Perturb b a := fun a b ↦ by
    funext i; simp [hamming74Perturb, Bool.xor_comm]
  rw [hamming74CorrectCodeword_eq_perturb, hcomm y, hamming74Perturb_self_right]
  exact hammingWeight7_errorOfAddress_le_one (hamming74SyndromeAddress y)

private theorem hamming74Syndrome_errorOfAddress_addressOfSyndrome (s : Fin 3 → Bool) :
    hamming74Syndrome (hamming74ErrorOfAddress (hamming74AddressOfSyndrome s)) = s := by
  revert s; decide

private theorem hamming74Encode_hamming74Decode (y : Fin 7 → Bool) :
    hamming74Encode (hamming74Decode y) = hamming74CorrectCodeword y := by
  have hsyn : hamming74Syndrome (hamming74CorrectCodeword y) = fun _ ↦ false := by
    rw [hamming74CorrectCodeword_eq_perturb, hamming74Syndrome_perturb]
    unfold hamming74SyndromeAddress
    rw [hamming74Syndrome_errorOfAddress_addressOfSyndrome]; funext k; simp
  have hxor : ∀ a b d e : Bool, xor (xor (xor a b) d) e = false → xor (xor b d) e = a := by decide
  funext i; fin_cases i
  · exact hxor _ _ _ _ (congrFun hsyn 0)
  · exact hxor _ _ _ _ (congrFun hsyn 1)
  · rfl
  · exact hxor _ _ _ _ (congrFun hsyn 2)
  · rfl
  · rfl
  · rfl

private theorem errorOfAddress_syndromeAddress_eq_self (e : HammingBall7Radius1) :
    hamming74ErrorOfAddress (hamming74SyndromeAddress e.1) = e.1 := by
  have h0 : hamming74SyndromeAddress (hamming74ErrorOfAddress 0) = 0 := by decide
  have hfin : ∀ j : Fin 7,
      hamming74SyndromeAddress (hamming74ErrorOfAddress (j.val + 1)) = j.val + 1 := by decide
  by_cases h_all : ∀ i : Fin 7, e.1 i = false
  · have he : e.1 = hamming74ErrorOfAddress 0 := by
      funext i; rw [h_all i]; simp [hamming74ErrorOfAddress]
    rw [he, h0]
  · push Not at h_all; rcases h_all with ⟨j, hj⟩
    have hj_true : e.1 j = true := Bool.eq_true_of_not_eq_false hj
    have he : e.1 = hamming74ErrorOfAddress (j.val + 1) := by
      funext i; dsimp [hamming74ErrorOfAddress]
      by_cases hij : i = j
      · subst hij; simp [hj_true]
      · rw [decide_eq_false (fun h ↦ hij (Fin.ext (by omega)))]
        by_contra hi
        exact hij (Finset.card_le_one.mp e.2 i (by simp [Bool.eq_true_of_not_eq_false hi])
          j (by simp [hj_true]))
    rw [he, hfin j]

@[simp, grind =]
theorem hamming74CorrectCodeword_channelOutput (m : Fin 4 → Bool) (e : HammingBall7Radius1) :
    hamming74CorrectCodeword (hamming74ChannelOutput m e.1) = hamming74Encode m := by
  have hsyn_enc : hamming74Syndrome (hamming74Encode m) = fun _ ↦ false := by revert m; decide
  have haddr : hamming74SyndromeAddress (hamming74ChannelOutput m e.1) =
      hamming74SyndromeAddress e.1 := by
    simp only [hamming74SyndromeAddress, hamming74ChannelOutput, hamming74Syndrome_perturb,
      hsyn_enc, Bool.false_xor]
  rw [hamming74CorrectCodeword_eq_perturb, haddr, errorOfAddress_syndromeAddress_eq_self e,
    hamming74ChannelOutput, hamming74Perturb_self_right]

@[simp, grind =]
theorem hamming74Decode_channelOutput (m : Fin 4 → Bool) (e : HammingBall7Radius1) :
    hamming74Decode (hamming74ChannelOutput m e.1) = m := by
  rw [hamming74Decode, hamming74CorrectCodeword_channelOutput]
  funext i; fin_cases i <;> rfl

/-- The $(7, 4, 3)$-Hamming channel map `(m, e) ↦ hamming74Encode m ⊕ e` is a bijection from
`(Fin 4 → Bool) × HammingBall7Radius1` ($16 \times 8 = 128$) onto `Fin 7 → Bool` ($128$). -/
def hamming74ChannelEquiv : (Fin 4 → Bool) × HammingBall7Radius1 ≃ (Fin 7 → Bool) where
  toFun p := hamming74ChannelOutput p.1 p.2.1
  invFun y :=
    (hamming74Decode y,
      ⟨hamming74Perturb (hamming74CorrectCodeword y) y, by exact hammingWeight7_residual_le_one y⟩)
  left_inv := by
    rintro ⟨m, e⟩
    refine Prod.ext (hamming74Decode_channelOutput m e) (Subtype.ext ?_)
    change hamming74Perturb (hamming74CorrectCodeword (hamming74ChannelOutput m e.1))
      (hamming74ChannelOutput m e.1) = e.1
    rw [hamming74CorrectCodeword_channelOutput, hamming74ChannelOutput, hamming74Perturb_self_left]
  right_inv y := by
    change hamming74Perturb (hamming74Encode (hamming74Decode y))
      (hamming74Perturb (hamming74CorrectCodeword y) y) = y
    rw [hamming74Encode_hamming74Decode, hamming74Perturb_self_left]

@[simp, grind =]
theorem card_hammingBall7Radius1 : Fintype.card HammingBall7Radius1 = 8 := by
  let e : (Fin 3 → Bool) ≃ HammingBall7Radius1 :=
    { toFun s := ⟨hamming74ErrorOfAddress (hamming74AddressOfSyndrome s),
        hammingWeight7_errorOfAddress_le_one _⟩
      invFun x := hamming74Syndrome x.1
      left_inv := hamming74Syndrome_errorOfAddress_addressOfSyndrome
      right_inv x := Subtype.ext (errorOfAddress_syndromeAddress_eq_self x) }
  rw [← Fintype.card_congr e]; decide

/-- Under a uniform $4$-bit message and an independent uniform radius-$1$ error vector, the
marginal output distribution $P_Y$ of the $(7, 4, 3)$-Hamming channel is uniform over
`Fin 7 → Bool`. -/
theorem hamming74MarginalPMF_eq_uniform :
    ((PMF.uniformFintype (Fin 4 → Bool)).bind
      (fun m ↦ (PMF.uniformFintype HammingBall7Radius1).map
        (fun e ↦ hamming74ChannelOutput m e.1))) =
      PMF.uniformFintype (Fin 7 → Bool) := by
  ext y
  simp only [PMF.bind_apply, PMF.map_apply, PMF.uniformFintype_apply, tsum_fintype,
    Finset.mul_sum, mul_ite, mul_zero]
  rw [← Fintype.sum_prod_type']
  have heq : ∀ p : (Fin 4 → Bool) × HammingBall7Radius1,
      (y = hamming74ChannelOutput p.1 p.2.1) ↔ p = hamming74ChannelEquiv.symm y := fun p ↦ by
    change y = hamming74ChannelEquiv p ↔ p = hamming74ChannelEquiv.symm y
    exact ⟨fun h ↦ by rw [h, Equiv.symm_apply_apply], fun h ↦ by rw [h, Equiv.apply_symm_apply]⟩
  simp_rw [heq]
  rw [Finset.sum_ite_eq' Finset.univ (hamming74ChannelEquiv.symm y)]
  simp only [Finset.mem_univ, ↓reduceIte, card_hammingBall7Radius1, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin]
  rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
  norm_num

/-- Noise-driven $(7, 4, 3)$-Hamming bits-back encoder. -/
def hamming74BitsBackEncode {S : Type*}
    (C_err : InvertibleStreamCode S HammingBall7Radius1)
    (C_marg : StreamCode S (Fin 7 → Bool)) (s : S) (m : Fin 4 → Bool) : S :=
  C_marg.encode (C_err.decode s).1 (hamming74ChannelOutput m (C_err.decode s).2.1)

/-- Noise-driven $(7, 4, 3)$-Hamming bits-back decoder. -/
def hamming74BitsBackDecode {S : Type*}
    (C_err : InvertibleStreamCode S HammingBall7Radius1)
    (C_marg : StreamCode S (Fin 7 → Bool)) (s_out : S) : (Fin 4 → Bool) × S :=
  let decoded := C_marg.decode s_out
  let p := hamming74ChannelEquiv.symm decoded.2
  (p.1, C_err.encode decoded.1 p.2)

/-- Exact round-trip theorem for the $(7, 4, 3)$-Hamming bits-back code. -/
@[simp, grind =]
theorem hamming74BitsBack_roundTrip {S : Type*}
    (C_err : InvertibleStreamCode S HammingBall7Radius1)
    (C_marg : StreamCode S (Fin 7 → Bool)) (s : S) (m : Fin 4 → Bool) :
    hamming74BitsBackDecode C_err C_marg (hamming74BitsBackEncode C_err C_marg s m) = (m, s) := by
  dsimp [hamming74BitsBackDecode, hamming74BitsBackEncode]
  rw [C_marg.decode_encode]
  change (let p := hamming74ChannelEquiv.symm (hamming74ChannelEquiv (m, (C_err.decode s).2));
    (p.1, C_err.encode (C_err.decode s).1 p.2)) = (m, s)
  rw [Equiv.symm_apply_apply]
  exact Prod.ext rfl (C_err.encode_decode s)

/-- Equivalence identifying bit positions `i : Fin 7` with nonzero 3-bit column vectors
`TauCeti.NonzeroBitVec 3` via the binary expansion of `i.val + 1 ∈ {1, …, 7}`. -/
def hamming74BitEquivNonzeroBitVec3 : Fin 7 ≃ TauCeti.NonzeroBitVec 3 where
  toFun i :=
    ⟨fun k : Fin 3 ↦ if (i.val + 1).testBit k.val then 1 else 0, by fin_cases i <;> decide⟩
  invFun v :=
    ⟨(v.1 0).val + 2 * (v.1 1).val + 4 * (v.1 2).val - 1, by
      have h0 := ZMod.val_lt (v.1 0)
      have h1 := ZMod.val_lt (v.1 1)
      have h2 := ZMod.val_lt (v.1 2)
      omega⟩
  left_inv i := by fin_cases i <;> rfl
  right_inv v := by
    apply TauCeti.NonzeroBitVec.ext
    rcases v with ⟨f, hf⟩
    have hcase : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    rcases hcase (f 0) with h0 | h0 <;> rcases hcase (f 1) with h1 | h1 <;>
      rcases hcase (f 2) with h2 | h2
    · exfalso; apply hf; funext k; fin_cases k <;> assumption
    all_goals
      funext k; fin_cases k <;>
        (dsimp only; simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, h0, h1, h2];
          decide)

/-- Reindex a $7$-bit Boolean vector `v : Fin 7 → Bool` to `TauCeti.NonzeroBitVec 3 → ZMod 2`. -/
def hamming74ToZMod2 (v : Fin 7 → Bool) : TauCeti.NonzeroBitVec 3 → ZMod 2 :=
  fun u ↦ if v (hamming74BitEquivNonzeroBitVec3.symm u) then 1 else 0

private lemma hammingParityCheck_hamming74ToZMod2 (y : Fin 7 → Bool) (k : Fin 3) :
    TauCeti.hammingParityCheck 3 (hamming74ToZMod2 y) k =
      if hamming74Syndrome y k then 1 else 0 := by
  rw [TauCeti.hammingParityCheck_apply, Finset.sum_apply]
  have hsum :
      (∑ v : TauCeti.NonzeroBitVec 3, (hamming74ToZMod2 y v • v.1) k) =
        ∑ i : Fin 7,
          (if y i then (1 : ZMod 2) else 0) * (hamming74BitEquivNonzeroBitVec3 i).1 k := by
    refine Fintype.sum_equiv hamming74BitEquivNonzeroBitVec3.symm _ _ fun v ↦ ?_
    simp [hamming74ToZMod2, smul_eq_mul]
  rw [hsum, Fin.sum_univ_seven]
  have h4 : ∀ a b c d : Bool,
      (if a then (1 : ZMod 2) else 0) + (if b then 1 else 0) +
        (if c then 1 else 0) + (if d then 1 else 0) =
      if xor (xor (xor a b) c) d then 1 else 0 := by decide
  fin_cases k
  · change (if y 0 then (1 : ZMod 2) else 0) * 1 + (if y 1 then 1 else 0) * 0 +
      (if y 2 then 1 else 0) * 1 + (if y 3 then 1 else 0) * 0 + (if y 4 then 1 else 0) * 1 +
      (if y 5 then 1 else 0) * 0 + (if y 6 then 1 else 0) * 1 =
      if xor (xor (xor (y 0) (y 2)) (y 4)) (y 6) then 1 else 0
    simp only [mul_one, mul_zero, add_zero]; exact h4 _ _ _ _
  · change (if y 0 then (1 : ZMod 2) else 0) * 0 + (if y 1 then 1 else 0) * 1 +
      (if y 2 then 1 else 0) * 1 + (if y 3 then 1 else 0) * 0 + (if y 4 then 1 else 0) * 0 +
      (if y 5 then 1 else 0) * 1 + (if y 6 then 1 else 0) * 1 =
      if xor (xor (xor (y 1) (y 2)) (y 5)) (y 6) then 1 else 0
    simp only [mul_one, mul_zero, add_zero, zero_add]; exact h4 _ _ _ _
  · change (if y 0 then (1 : ZMod 2) else 0) * 0 + (if y 1 then 1 else 0) * 0 +
      (if y 2 then 1 else 0) * 0 + (if y 3 then 1 else 0) * 1 + (if y 4 then 1 else 0) * 1 +
      (if y 5 then 1 else 0) * 1 + (if y 6 then 1 else 0) * 1 =
      if xor (xor (xor (y 3) (y 4)) (y 5)) (y 6) then 1 else 0
    simp only [mul_one, mul_zero, add_zero, zero_add]; exact h4 _ _ _ _

/-- Every codeword `hamming74Encode m` maps into the canonical binary Hamming code
`TauCeti.binaryHammingCode 3`. -/
theorem hamming74Encode_mem_binaryHammingCode (m : Fin 4 → Bool) :
    hamming74ToZMod2 (hamming74Encode m) ∈ TauCeti.binaryHammingCode 3 := by
  rw [TauCeti.binaryHammingCode_def, LinearMap.mem_ker]
  have hsyn : hamming74Syndrome (hamming74Encode m) = fun _ ↦ false := by revert m; decide
  funext k
  rw [hammingParityCheck_hamming74ToZMod2, hsyn]
  rfl

/-- Canonical equivalence between `Fin 4 → Bool` and the canonical $(7, 4, 3)$-binary Hamming code
`↥(TauCeti.binaryHammingCode 3)`. -/
def hamming74CodeEquivBinaryHammingCode : (Fin 4 → Bool) ≃ ↥(TauCeti.binaryHammingCode 3) where
  toFun m := ⟨hamming74ToZMod2 (hamming74Encode m), hamming74Encode_mem_binaryHammingCode m⟩
  invFun c :=
    hamming74ExtractMessage (fun i : Fin 7 ↦ decide (c.1 (hamming74BitEquivNonzeroBitVec3 i) = 1))
  left_inv m := by
    funext k
    have hbit : ∀ i : Fin 7,
        decide (hamming74ToZMod2 (hamming74Encode m) (hamming74BitEquivNonzeroBitVec3 i) = 1) =
          hamming74Encode m i := fun i ↦ by
      simp only [hamming74ToZMod2, Equiv.symm_apply_apply]
      cases hamming74Encode m i <;> decide
    fin_cases k <;> simp [hamming74ExtractMessage, hbit, hamming74Encode]
  right_inv c := by
    apply Subtype.ext
    let y : Fin 7 → Bool := fun i ↦ decide (c.1 (hamming74BitEquivNonzeroBitVec3 i) = 1)
    have hy_zmod : hamming74ToZMod2 y = c.1 := by
      funext u
      simp only [hamming74ToZMod2, y, Equiv.apply_symm_apply]
      have hcase : ∀ x : ZMod 2, (if decide (x = 1) then (1 : ZMod 2) else 0) = x := by decide
      exact hcase (c.1 u)
    have hker : TauCeti.hammingParityCheck 3 (hamming74ToZMod2 y) = 0 := by
      rw [hy_zmod]
      exact (LinearMap.mem_ker.mp (TauCeti.binaryHammingCode_def 3 ▸ c.2))
    have hsyn : hamming74Syndrome y = fun _ ↦ false := by
      funext k
      have hk : (if hamming74Syndrome y k then (1 : ZMod 2) else 0) = 0 := by
        rw [← hammingParityCheck_hamming74ToZMod2 y k, hker]; rfl
      cases h : hamming74Syndrome y k <;> simp [h] at hk ⊢
    have hcorr : hamming74CorrectCodeword y = y := by
      rw [hamming74CorrectCodeword_eq_perturb]
      have haddr : hamming74SyndromeAddress y = 0 := by
        simp [hamming74SyndromeAddress, hsyn, hamming74AddressOfSyndrome]
      rw [haddr]
      funext i; simp [hamming74Perturb, hamming74ErrorOfAddress]
    have henc : hamming74Encode (hamming74ExtractMessage y) = y := by
      have hdec : hamming74Decode y = hamming74ExtractMessage y := by
        rw [hamming74Decode, hcorr]
      rw [← hdec, hamming74Encode_hamming74Decode, hcorr]
    change hamming74ToZMod2 (hamming74Encode (hamming74ExtractMessage y)) = c.1
    rw [henc, hy_zmod]

/-! ### Section III: Bits-Back Rejection Sampling (BBRS) Encoder and Decoder -/

/-- The GRS acceptance decision bit at trial $k$: `true` if $k = K$, and `false` if $k \ne K$. -/
def bbrsDecisionBit (K k : ℕ) : Bool := decide (k = K)

@[simp, grind =]
theorem bbrsDecisionBit_self (K : ℕ) : bbrsDecisionBit K K = true := by simp [bbrsDecisionBit]
@[simp, grind =]
theorem bbrsDecisionBit_of_ne {K k : ℕ} (h : k ≠ K) : bbrsDecisionBit K k = false := by
  simp [bbrsDecisionBit, h]

section ANSDecisions
variable {S : Type*} (C_bern : ℝ → InvertibleStreamCode S Bool) (A : ℕ → ℝ)

/-- Single-step ANS Bernoulli decoding at trial $k$, using `C_bern (A k)`. -/
def ansDecodeStep (k : ℕ) (s : S) : S × Bool := (C_bern (A k)).decode s

/-- Single-step ANS Bernoulli encoding at trial $k$, using `C_bern (A k)`. -/
def ansEncodeStep (k : ℕ) (s : S) (b : Bool) : S := (C_bern (A k)).encode s b

@[simp, grind =]
theorem ansEncodeStep_ansDecodeStep (k : ℕ) (s : S) :
    ansEncodeStep C_bern A k (ansDecodeStep C_bern A k s).1 (ansDecodeStep C_bern A k s).2 = s :=
  (C_bern (A k)).encode_decode s

@[simp, grind =]
theorem ansDecodeStep_ansEncodeStep (k : ℕ) (s : S) (b : Bool) :
    ansDecodeStep C_bern A k (ansEncodeStep C_bern A k s b) = (s, b) :=
  (C_bern (A k)).decode_encode s b

/-- Forward ANS decision decoding loop of the BBRS encoder over trials $k = 1, \dots, n$. -/
def ansDecodeDecisions : ℕ → S → S
  | 0, s => s
  | n + 1, s => (ansDecodeStep C_bern A (n + 1) (ansDecodeDecisions n s)).1

@[simp, grind =]
theorem ansDecodeDecisions_zero (s : S) : ansDecodeDecisions C_bern A 0 s = s := rfl
@[simp, grind =]
theorem ansDecodeDecisions_succ (n : ℕ) (s : S) :
    ansDecodeDecisions C_bern A (n + 1) s =
      (ansDecodeStep C_bern A (n + 1) (ansDecodeDecisions C_bern A n s)).1 := rfl

/-- The decision bit $B_k$ popped from the stream at 1-indexed trial $k$. -/
def ansDecodedBitAt (k : ℕ) (s₀ : S) : Bool :=
  (ansDecodeStep C_bern A k (ansDecodeDecisions C_bern A (k - 1) s₀)).2

@[simp, grind =]
theorem ansDecodedBitAt_succ (n : ℕ) (s₀ : S) :
    ansDecodedBitAt C_bern A (n + 1) s₀ =
      (ansDecodeStep C_bern A (n + 1) (ansDecodeDecisions C_bern A n s₀)).2 := rfl

/-- Predicate stating that popping $n$ decision bits from `s₀` produces `bbrsDecisionBit K k`. -/
def IsBBRSDecisionTrace (K n : ℕ) (s₀ : S) : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ n → ansDecodedBitAt C_bern A k s₀ = bbrsDecisionBit K k

theorem IsBBRSDecisionTrace.mono {C_bern : ℝ → InvertibleStreamCode S Bool} {A : ℕ → ℝ}
    {K m n : ℕ} {s₀ : S} (h : IsBBRSDecisionTrace C_bern A K n s₀) (hmn : m ≤ n) :
    IsBBRSDecisionTrace C_bern A K m s₀ :=
  fun k hk1 hkm ↦ h k hk1 (le_trans hkm hmn)

/-- Reverse-order LIFO ANS re-encoding loop of Stage 4 of the BBRS decoder from $k = n$ to $1$. -/
def ansReencodeDecisions (K : ℕ) : ℕ → S → S
  | 0, s => s
  | n + 1, s =>
    ansReencodeDecisions K n (ansEncodeStep C_bern A (n + 1) s (bbrsDecisionBit K (n + 1)))

@[simp, grind =]
theorem ansReencodeDecisions_zero (K : ℕ) (s : S) : ansReencodeDecisions C_bern A K 0 s = s := rfl
@[simp, grind =]
theorem ansReencodeDecisions_succ (K n : ℕ) (s : S) :
    ansReencodeDecisions C_bern A K (n + 1) s =
      ansReencodeDecisions C_bern A K n
        (ansEncodeStep C_bern A (n + 1) s (bbrsDecisionBit K (n + 1))) := rfl

/-- LIFO decision round-trip (decode then re-encode): re-encoding in reverse order recovers `s₀`. -/
@[simp, grind =]
theorem ansReencodeDecisions_ansDecodeDecisions (K n : ℕ) (s₀ : S)
    (h_trace : IsBBRSDecisionTrace C_bern A K n s₀) :
    ansReencodeDecisions C_bern A K n (ansDecodeDecisions C_bern A n s₀) = s₀ := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [ansDecodeDecisions_succ, ansReencodeDecisions_succ]
    have hbit : bbrsDecisionBit K (m + 1) =
        (ansDecodeStep C_bern A (m + 1) (ansDecodeDecisions C_bern A m s₀)).2 :=
      (h_trace (m + 1) (Nat.succ_le_succ (Nat.zero_le m)) le_rfl).symm
    rw [hbit, ansEncodeStep_ansDecodeStep]
    exact ih (h_trace.mono (Nat.le_succ m))

/-- LIFO decision round-trip (re-encode then decode): decoding $n$ steps recovers `s`. -/
@[simp, grind =]
theorem ansDecodeDecisions_ansReencodeDecisions (K n : ℕ) (s : S) :
    ansDecodeDecisions C_bern A n (ansReencodeDecisions C_bern A K n s) = s := by
  induction n generalizing s with
  | zero => rfl
  | succ m ih =>
    rw [ansReencodeDecisions_succ, ansDecodeDecisions_succ, ih, ansDecodeStep_ansEncodeStep]

theorem isBBRSDecisionTrace_ansReencodeDecisions (K n : ℕ) (s : S) :
    IsBBRSDecisionTrace C_bern A K n (ansReencodeDecisions C_bern A K n s) := by
  induction n generalizing s with
  | zero => intro _ _ _; omega
  | succ m ih =>
    intro k hk1 hkm
    rcases Nat.of_le_succ hkm with hle | rfl
    · rw [ansReencodeDecisions_succ]
      exact ih (ansEncodeStep C_bern A (m + 1) s (bbrsDecisionBit K (m + 1))) k hk1 hle
    · rw [ansDecodedBitAt_succ, ansReencodeDecisions_succ, ansDecodeDecisions_ansReencodeDecisions,
        ansDecodeStep_ansEncodeStep]
end ANSDecisions

/-! #### Complete Two-Part BBRS Encoder (Algorithm 2) and Decoder (Algorithm 3) -/

section BBRSEncDec
variable {S Y : Type*} (C_bern : ℝ → InvertibleStreamCode S Bool)
  (C_geom : ℝ → StreamCode S ℕ) (C_zeta : StreamCode S ℕ)

/-- Two-part BBRS Encoder (Algorithm 2): pops $K$ Bernoulli GRS decision bits from `s₀`, encodes
`N` via `C_geom (bbrsUpperBoundGamma Δ Γ)`, and encodes `K` via `C_zeta`. -/
def bbrsEncode (A_grs : ℝ → ℕ → ℝ) (Δ Γ : ℝ) (K N : ℕ) (s₀ : S) : S :=
  C_zeta.encode
    ((C_geom (bbrsUpperBoundGamma Δ Γ)).encode (ansDecodeDecisions C_bern (A_grs Γ) K s₀) N) K

/-- Four-stage BBRS Decoder (Algorithm 3): decodes `(s', K)` via `C_zeta`, recovers
$\Gamma = Q_\Delta(\log_2 g(Z_K))$, decodes `(s_K, N)` via `C_geom (bbrsUpperBoundGamma Δ Γ)`,
and re-encodes the $K$ GRS decision bits in reverse order to return `(Υ Γ N, s₀)`. -/
def bbrsDecode (Z : ℕ → Y) (Υ : ℝ → ℕ → Y) (g : Y → ℝ)
    (A_grs : ℝ → ℕ → ℝ) (Δ : ℝ) (s_out : S) : Y × S :=
  let stage1 := C_zeta.decode s_out
  let Γ := deltaQuantizer Δ (binaryLog (g (Z stage1.2)))
  let stage3 := (C_geom (bbrsUpperBoundGamma Δ Γ)).decode stage1.1
  (Υ Γ stage3.2, ansReencodeDecisions C_bern (A_grs Γ) stage1.2 stage1.2 stage3.1)

/-- Main BBRS exactness theorem: whenever $Q_\Delta(\log_2 g(Z_K)) = \Gamma$ and
`IsBBRSDecisionTrace C_bern (A_grs Γ) K K s₀`, `bbrsDecode` inverts `bbrsEncode`. -/
@[simp, grind =]
theorem bbrsDecode_bbrsEncode (Z : ℕ → Y) (Υ : ℝ → ℕ → Y) (g : Y → ℝ)
    (A_grs : ℝ → ℕ → ℝ) (Δ Γ : ℝ) (K N : ℕ) (s₀ : S)
    (h_fiber : deltaQuantizer Δ (binaryLog (g (Z K))) = Γ)
    (h_trace : IsBBRSDecisionTrace C_bern (A_grs Γ) K K s₀) :
    bbrsDecode C_bern C_geom C_zeta Z Υ g A_grs Δ
      (bbrsEncode C_bern C_geom C_zeta A_grs Δ Γ K N s₀) = (Υ Γ N, s₀) := by
  simp [bbrsDecode, bbrsEncode, h_fiber,
    ansReencodeDecisions_ansDecodeDecisions C_bern (A_grs Γ) K K s₀ h_trace]

@[grind =]
theorem fst_bbrsDecode_bbrsEncode (Z : ℕ → Y) (Υ : ℝ → ℕ → Y) (g : Y → ℝ)
    (A_grs : ℝ → ℕ → ℝ) (Δ Γ : ℝ) (K N : ℕ) (s₀ : S)
    (h_fiber : deltaQuantizer Δ (binaryLog (g (Z K))) = Γ)
    (h_trace : IsBBRSDecisionTrace C_bern (A_grs Γ) K K s₀) :
    (bbrsDecode C_bern C_geom C_zeta Z Υ g A_grs Δ
      (bbrsEncode C_bern C_geom C_zeta A_grs Δ Γ K N s₀)).1 = Υ Γ N := by
  rw [bbrsDecode_bbrsEncode C_bern C_geom C_zeta Z Υ g A_grs Δ Γ K N s₀ h_fiber h_trace]

@[grind =]
theorem snd_bbrsDecode_bbrsEncode (Z : ℕ → Y) (Υ : ℝ → ℕ → Y) (g : Y → ℝ)
    (A_grs : ℝ → ℕ → ℝ) (Δ Γ : ℝ) (K N : ℕ) (s₀ : S)
    (h_fiber : deltaQuantizer Δ (binaryLog (g (Z K))) = Γ)
    (h_trace : IsBBRSDecisionTrace C_bern (A_grs Γ) K K s₀) :
    (bbrsDecode C_bern C_geom C_zeta Z Υ g A_grs Δ
      (bbrsEncode C_bern C_geom C_zeta A_grs Δ Γ K N s₀)).2 = s₀ := by
  rw [bbrsDecode_bbrsEncode C_bern C_geom C_zeta Z Υ g A_grs Δ Γ K N s₀ h_fiber h_trace]
end BBRSEncDec

/-! #### Number of Bits Decoded in BBRS Stage 2 and Marginal Law Tower Identity -/

/-- Ideal number of bits $H = -\log_2 A_k - \sum_{i = 1}^{k - 1} \log_2 (1 - A_i)$ popped from the
message stream to simulate $k - 1$ GRS rejections followed by acceptance at trial $k$. -/
def bbrsDecodedBitCost (A : ℕ → ℝ) (k : ℕ) : ℝ :=
  -Real.logb 2 (A k) - ∑ i ∈ Finset.Ico 1 k, Real.logb 2 (1 - A i)

/-- Conditional stopping probability $A_k \prod_{i = 1}^{k - 1} (1 - A_i)$ of GRS at trial $k$. -/
def bbrsStoppingProb (A : ℕ → ℝ) (k : ℕ) : ℝ :=
  A k * ∏ i ∈ Finset.Ico 1 k, (1 - A i)

/-- Definitional unfolding of `bbrsStoppingProb`. -/
lemma bbrsStoppingProb_def (A : ℕ → ℝ) (k : ℕ) :
    bbrsStoppingProb A k = A k * ∏ i ∈ Finset.Ico 1 k, (1 - A i) := rfl

/-- BBRS decoded bits log-product identity:
$-\log_2 A_k - \sum_{i = 1}^{k - 1} \log_2 (1 - A_i) =
-\log_2(A_k \prod_{i = 1}^{k - 1} (1 - A_i))$. -/
theorem bbrsDecodedBitCost_eq_neg_logb_stoppingProb
    (A : ℕ → ℝ) (k : ℕ) (hAk : 0 < A k) (hAi : ∀ i ∈ Finset.Ico 1 k, A i < 1) :
    bbrsDecodedBitCost A k = -Real.logb 2 (bbrsStoppingProb A k) := by
  unfold bbrsDecodedBitCost bbrsStoppingProb
  have hprod_ne : (∏ i ∈ Finset.Ico 1 k, (1 - A i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i hi ↦ by linarith [hAi i hi]
  rw [Real.logb_mul hAk.ne' hprod_ne, Real.logb_prod]
  · ring
  · intro i hi; linarith [hAi i hi]

/-- Two-stage BBRS marginal `PMF`
$P_{\Gamma \mid X = x}.\mathrm{bind}\ P_{Y \mid X = x, \Gamma}$. -/
def bbrsMarginalPMF {ΓType Y : Type*}
    (pmfGamma : PMF ΓType) (pmfYGivenGamma : ΓType → PMF Y) : PMF Y :=
  pmfGamma.bind pmfYGivenGamma

/-- Discrete `PMF` BBRS marginal law tower identity. -/
@[simp, grind =]
theorem bbrsMarginalPMF_apply {ΓType Y : Type*}
    (pmfGamma : PMF ΓType) (pmfYGivenGamma : ΓType → PMF Y) (y : Y) :
    bbrsMarginalPMF pmfGamma pmfYGivenGamma y = ∑' γ : ΓType, pmfGamma γ * pmfYGivenGamma γ y :=
  PMF.bind_apply pmfGamma pmfYGivenGamma y

/-- Discrete `PMF` law of total probability for the two-stage BBRS marginal. -/
theorem bbrsMarginalPMF_eq_target {ΓType Y : Type*}
    (pmfGamma : PMF ΓType) (pmfYGivenGamma : ΓType → PMF Y) (pmfTarget : PMF Y)
    (h_tower : ∀ y : Y, (∑' γ : ΓType, pmfGamma γ * pmfYGivenGamma γ y) = pmfTarget y) :
    bbrsMarginalPMF pmfGamma pmfYGivenGamma = pmfTarget := by
  ext y; rw [bbrsMarginalPMF_apply, h_tower y]

/-- Fiber-conditioning tower instantiation of `bbrsMarginalPMF_eq_target`: disintegrating any
`p : PMF Y` along `f : Y → ΓType` via `PMF.fiberCond` recovers `p`. -/
theorem bbrsMarginalPMF_fiberCond_eq {ΓType Y : Type*} (p : PMF Y) (f : Y → ΓType) :
    (p.map f).bind (fun γ ↦ if h : p.map f γ ≠ 0 then p.fiberCond f γ h else p) = p := by
  refine bbrsMarginalPMF_eq_target (p.map f)
    (fun γ ↦ if h : p.map f γ ≠ 0 then p.fiberCond f γ h else p) p fun y ↦ ?_
  rw [tsum_eq_single (f y)]
  · split_ifs with h
    · rw [PMF.fiberCond_apply, Set.indicator_of_mem (Set.mem_preimage.mpr rfl), mul_left_comm,
        ENNReal.mul_inv_cancel h (PMF.apply_ne_top _ _), mul_one]
    · push Not at h
      rw [h, zero_mul]
      by_contra hy
      exact (((p.map f).mem_support_iff (f y)).1
        ((PMF.mem_support_map_iff f p (f y)).2 ⟨y, (p.mem_support_iff y).2 (Ne.symm hy), rfl⟩)) h
  · intro γ hγ
    split_ifs with h
    · rw [PMF.fiberCond_apply, Set.indicator_of_notMem (by simp [Ne.symm hγ]), zero_mul, mul_zero]
    · push Not at h; rw [h, zero_mul]

/-- Two-stage BBRS marginal measure $\mu_\Gamma.\mathrm{bind}\ \kappa_{Y \mid X = x, \Gamma}$. -/
def bbrsMarginalMeasure {ΓType Y : Type*} [MeasurableSpace ΓType] [MeasurableSpace Y]
    (μGamma : Measure ΓType) (κYGivenGamma : ΓType → Measure Y) : Measure Y :=
  μGamma.bind κYGivenGamma

/-- Measure-theoretic BBRS marginal law tower identity. -/
theorem bbrsMarginalMeasure_apply {ΓType Y : Type*} [MeasurableSpace ΓType] [MeasurableSpace Y]
    (μGamma : Measure ΓType) (κYGivenGamma : ΓType → Measure Y)
    (h_meas : Measurable κYGivenGamma) {E : Set Y} (hE : MeasurableSet E) :
    bbrsMarginalMeasure μGamma κYGivenGamma E = ∫⁻ γ, κYGivenGamma γ E ∂μGamma :=
  Measure.bind_apply hE h_meas.aemeasurable

end Papers.arxiv_2604_06055

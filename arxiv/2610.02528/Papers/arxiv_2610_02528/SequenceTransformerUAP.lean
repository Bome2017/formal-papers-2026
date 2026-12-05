module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ouns El Harzli, Yudong Cao, "Autoregressive
   Differentiable Method for Integer Programming", arXiv:2610.02528 (v1),
   https://arxiv.org/abs/2610.02528. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_02528.Complexity
public import PaperLib.Analysis.Approximation.BarronRidge

import all Papers.arxiv_2610_02528.Complexity
import TauCeti.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Constructive Sequence-to-Sequence Universal Approximation for `SequenceTransformer`

Constructively proves `HasUniversalSequenceApprox` for causal `SequenceTransformer` models with
`Real.relu` activation and fixed width `uapModelDim n = 4 * n + 4`, under standard Lean axioms
(`0` megatheorems, `0` custom axioms). Symmetric `±` coordinate packing makes every pre-LayerNorm
vector mean-zero; `outEmbed = ⟨0, 0⟩` makes `T.embedOut Y` independent of `Y`. A 1-encoder,
1-decoder network isolates `1_{k=j} * z j` into `ψ(z k)` via `E.ffn`, gathers `ψ(z)` via uniform
`1/n` `D.crossAttn`, approximates any continuous `f` on compact `K` via
`Real.exists_reluRidgeNet_euclidean_abs_sub_lt_of_isCompact` + `ReLU` residual cancellation, and
yields `hasUniversalSequenceApprox_seqTransformer`, `exists_seqTransformerUAP_rollout_approx`, and
`surjective_uap_sequenceTransformer_hardDecode`.

## Source correspondence

- `iclr2027_conference.tex`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_02528

open Matrix Optimization Real Set NeuralNetwork
open scoped BigOperators RealInnerProductSpace

/-! ### Model Dimension, Evaluation Wrapper, and Out-Embed Independence -/

section CoreAPI

/-- Model embedding dimension `4 * n + 4` for the symmetric-pair `SequenceTransformer`. -/
def uapModelDim (n : ℕ) : ℕ := 4 * n + 4

/-- Definitional unfolding of `uapModelDim`. -/
lemma uapModelDim_def (n : ℕ) : uapModelDim n = 4 * n + 4 := by rfl

/-- `uapModelDim n` is always strictly positive (`≥ 4`). -/
lemma uapModelDim_pos (n : ℕ) : 0 < uapModelDim n := by rw [uapModelDim_def]; omega

/-- Sequence-to-sequence evaluation map of a `SequenceTransformer` with `Real.relu` activation
and LayerNorm stabilizer `eps`, mapping `z : Fin n → ℝ` to the `i`-th logit at target `0`. -/
noncomputable def seqTransformerEvalVec {n : ℕ} (eps : ℝ)
    (T : Σ d_ff : ℕ, SequenceTransformer 1 1 (uapModelDim n) 1 1 (uapModelDim n) d_ff n n)
    (z : Fin n → ℝ) (i : Fin n) : ℝ :=
  T.2.eval Real.relu eps (fun pos _ ↦ z pos) (fun _ _ ↦ 0) i 0

/-- Definitional unfolding of `seqTransformerEvalVec`. -/
lemma seqTransformerEvalVec_def {n : ℕ} (eps : ℝ)
    (T : Σ d_ff : ℕ, SequenceTransformer 1 1 (uapModelDim n) 1 1 (uapModelDim n) d_ff n n)
    (z : Fin n → ℝ) (i : Fin n) :
    seqTransformerEvalVec eps T z i =
      T.2.eval Real.relu eps (fun pos _ ↦ z pos) (fun _ _ ↦ 0) i 0 := by rfl

/-- When `T.outEmbed = ⟨0, 0⟩`, `T.eval` is independent of the target sequence `Y`. -/
theorem seqTransformer_eval_eq_of_outEmbed_zero
    {d_in d_out d_model h d_k d_v d_ff n m : ℕ}
    {T : SequenceTransformer d_in d_out d_model h d_k d_v d_ff n m}
    (hout : T.outEmbed = ⟨0, 0⟩) (act : ℝ → ℝ) (eps : ℝ)
    (X : Fin n → Fin d_in → ℝ) (Y : Fin m → Fin d_out → ℝ) :
    T.eval act eps X Y = T.eval act eps X 0 := by
  have hemb : T.embedOut Y = T.embedOut 0 := by
    ext i a; rw [SequenceTransformer.embedOut_apply, SequenceTransformer.embedOut_apply]
    simp [hout, AffineLayer.eval_apply]
  ext i a; rw [SequenceTransformer.eval_apply, SequenceTransformer.eval_apply,
    SequenceTransformer.decode_def, SequenceTransformer.decode_def, hemb]

end CoreAPI

/-! ### Normalized Squashing Function and Its Inverse -/

section Squash

private noncomputable def squash (a b t : ℝ) : ℝ := t / Real.sqrt (a * t ^ 2 + b)
private noncomputable def unsquash (a b y : ℝ) : ℝ := y * Real.sqrt (b / (1 - a * y ^ 2))

private lemma one_sub_mul_squash_sq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
    1 - a * (squash a b t) ^ 2 = b / (a * t ^ 2 + b) := by
  have hd : 0 < a * t ^ 2 + b := by positivity
  rw [squash, div_pow, Real.sq_sqrt hd.le]; field_simp [hd.ne']; ring

private lemma unsquash_squash {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
    unsquash a b (squash a b t) = t := by
  have hsq : 0 < Real.sqrt (a * t ^ 2 + b) := Real.sqrt_pos.mpr (by positivity)
  rw [unsquash, one_sub_mul_squash_sq ha hb t, div_div_eq_mul_div,
    mul_div_cancel_left₀ _ hb.ne', squash, div_mul_cancel₀ _ hsq.ne']

private lemma squash_unsquash {a b y : ℝ} (hb : 0 < b) (hy : a * y ^ 2 < 1) :
    squash a b (unsquash a b y) = y := by
  have h1 : 0 < 1 - a * y ^ 2 := sub_pos.mpr hy
  have hq : 0 < b / (1 - a * y ^ 2) := div_pos hb h1
  set r : ℝ := Real.sqrt (b / (1 - a * y ^ 2))
  have hrpos : 0 < r := Real.sqrt_pos.mpr hq
  have hden : a * (y * r) ^ 2 + b = r ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hq.le]; field_simp [h1.ne']; ring
  change (y * r) / Real.sqrt (a * (y * r) ^ 2 + b) = y
  rw [hden, Real.sqrt_sq hrpos.le, mul_div_cancel_right₀ _ hrpos.ne']

private lemma continuous_squash {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Continuous (squash a b) := by
  change Continuous fun t ↦ t / Real.sqrt (a * t ^ 2 + b)
  exact continuous_id.div (((continuous_const.mul (continuous_id.pow 2)).add
    continuous_const).sqrt) fun t ↦ (Real.sqrt_pos.mpr (by positivity)).ne'

private lemma continuousAt_unsquash {a b y : ℝ} (h1 : 1 - a * y ^ 2 ≠ 0) :
    ContinuousAt (unsquash a b) y := by
  change ContinuousAt (fun t ↦ t * Real.sqrt (b / (1 - a * t ^ 2))) y
  exact continuousAt_id.mul (ContinuousAt.sqrt (continuousAt_const.div
    (continuousAt_const.sub (continuousAt_const.mul (continuousAt_id.pow 2))) h1))

private lemma abs_squash_sub_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (u v : ℝ) :
    |squash a b u - squash a b v| ≤ (2 / Real.sqrt b) * |u - v| := by
  set r₁ := Real.sqrt (a * u ^ 2 + b); set r₂ := Real.sqrt (a * v ^ 2 + b)
  have hbpos := Real.sqrt_pos.mpr hb; have hapos := Real.sqrt_pos.mpr ha
  have hr₁ : Real.sqrt b ≤ r₁ := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg u])
  have hr₂ : Real.sqrt b ≤ r₂ := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg v])
  have hr₁pos := lt_of_lt_of_le hbpos hr₁; have hr₂pos := lt_of_lt_of_le hbpos hr₂
  have hbd : ∀ t, Real.sqrt a * |t| ≤ Real.sqrt (a * t ^ 2 + b) := fun t ↦ by
    simpa [Real.sqrt_mul ha.le, Real.sqrt_sq_eq_abs] using
      Real.sqrt_le_sqrt (show a * t ^ 2 ≤ a * t ^ 2 + b by linarith)
  have hsum_pos : 0 < r₁ + r₂ := add_pos hr₁pos hr₂pos
  have hsum_bd : Real.sqrt a * |u + v| ≤ r₁ + r₂ :=
    (mul_le_mul_of_nonneg_left (abs_add_le u v) hapos.le).trans
      ((by ring : Real.sqrt a * (|u| + |v|) = Real.sqrt a * |u| + Real.sqrt a * |v|).trans_le
        (add_le_add (hbd u) (hbd v)))
  have hr_diff : |r₂ - r₁| ≤ Real.sqrt a * |u - v| := by
    have hs1 := Real.sq_sqrt (show 0 ≤ a * u ^ 2 + b by positivity)
    have hs2 := Real.sq_sqrt (show 0 ≤ a * v ^ 2 + b by positivity)
    have hmul : |r₂ - r₁| * (r₁ + r₂) = a * |v - u| * |u + v| := by
      rw [← abs_of_pos hsum_pos, ← abs_mul,
        show (r₂ - r₁) * (r₁ + r₂) = a * (v - u) * (u + v) by nlinarith,
        abs_mul, abs_mul, abs_of_pos ha]
    refine le_of_mul_le_mul_right ?_ hsum_pos
    calc |r₂ - r₁| * (r₁ + r₂) = |u - v| * (Real.sqrt a * (Real.sqrt a * |u + v|)) := by
          (conv_lhs => rw [hmul, abs_sub_comm v u, ← Real.sq_sqrt ha.le]); ring
      _ ≤ |u - v| * (Real.sqrt a * (r₁ + r₂)) := by gcongr
      _ = (Real.sqrt a * |u - v|) * (r₁ + r₂) := by ring
  have hv_le : |v| / r₂ ≤ 1 / Real.sqrt a := by
    rw [div_le_div_iff₀ hr₂pos hapos, one_mul, mul_comm]; exact hbd v
  have hsplit : squash a b u - squash a b v = (u - v) / r₁ + (v / r₂) * ((r₂ - r₁) / r₁) := by
    change u / r₁ - v / r₂ = _; field_simp [hr₁pos.ne', hr₂pos.ne']; ring
  have h1 : |(u - v) / r₁| ≤ |u - v| / Real.sqrt b := by
    rw [abs_div, abs_of_pos hr₁pos]; exact div_le_div_of_nonneg_left (abs_nonneg _) hbpos hr₁
  have h2 : |(v / r₂) * ((r₂ - r₁) / r₁)| ≤ |u - v| / Real.sqrt b := by
    rw [abs_mul, abs_div, abs_div, abs_of_pos hr₂pos, abs_of_pos hr₁pos]
    calc (|v| / r₂) * (|r₂ - r₁| / r₁)
        ≤ (1 / Real.sqrt a) * (Real.sqrt a * |u - v| / Real.sqrt b) := by gcongr
      _ = |u - v| / Real.sqrt b := by field_simp [hapos.ne', hbpos.ne']
  rw [hsplit]
  linarith [abs_add_le ((u - v) / r₁) ((v / r₂) * ((r₂ - r₁) / r₁)),
    show |u - v| / Real.sqrt b + |u - v| / Real.sqrt b = (2 / Real.sqrt b) * |u - v| by ring]

end Squash

/-! ### Symmetric Coordinate Packing and Exact Mean-Zero LayerNorm -/

section SymmetricPacking

private def uapRawEquiv (n : ℕ) :
    (Fin 2 × Fin n) ⊕ (Fin 2 × Fin n) ⊕ Fin 4 ≃ Fin (uapModelDim n) :=
  let e1 := (finProdFinEquiv (m := 2) (n := n).sumCongr (Equiv.refl (Fin 4))).trans finSumFinEquiv
  ((finProdFinEquiv (m := 2) (n := n).sumCongr e1).trans finSumFinEquiv).trans
    (finCongr (by rw [uapModelDim_def]; omega))

private def idxVal {n : ℕ} (s : Fin 2) (k : Fin n) : Fin (uapModelDim n) :=
  uapRawEquiv n (Sum.inl (s, k))
private def idxPos {n : ℕ} (s : Fin 2) (k : Fin n) : Fin (uapModelDim n) :=
  uapRawEquiv n (Sum.inr (Sum.inl (s, k)))
private def idxOne {n : ℕ} (s : Fin 2) : Fin (uapModelDim n) :=
  uapRawEquiv n (Sum.inr (Sum.inr ⟨s.1, by omega⟩))
private def idxCur {n : ℕ} (s : Fin 2) : Fin (uapModelDim n) :=
  uapRawEquiv n (Sum.inr (Sum.inr ⟨2 + s.1, by omega⟩))

private def uapRawVal {n : ℕ} (v p : Fin n → ℝ) (o c : ℝ) :
    (Fin 2 × Fin n) ⊕ (Fin 2 × Fin n) ⊕ Fin 4 → ℝ
  | Sum.inl (s, k) => if s = 0 then v k else -v k
  | Sum.inr (Sum.inl (s, k)) => if s = 0 then p k else -p k
  | Sum.inr (Sum.inr a) => if a = 0 then o else if a = 1 then -o else if a = 2 then c else -c

private def uapVec {n : ℕ} (v p : Fin n → ℝ) (o c : ℝ) : Fin (uapModelDim n) → ℝ :=
  fun i ↦ uapRawVal v p o c ((uapRawEquiv n).symm i)

@[simp] private lemma uapVec_idxVal {n : ℕ} (v p : Fin n → ℝ) (o c : ℝ) (s : Fin 2) (k : Fin n) :
    uapVec v p o c (idxVal s k) = if s = 0 then v k else -v k := by
  simp [uapVec, idxVal, uapRawVal]
@[simp] private lemma uapVec_idxPos {n : ℕ} (v p : Fin n → ℝ) (o c : ℝ) (s : Fin 2) (k : Fin n) :
    uapVec v p o c (idxPos s k) = if s = 0 then p k else -p k := by
  simp [uapVec, idxPos, uapRawVal]
@[simp] private lemma uapVec_idxOne_zero {n : ℕ} (v p : Fin n → ℝ) (o c : ℝ) :
    uapVec v p o c (idxOne 0) = o := by simp [uapVec, idxOne, uapRawVal]
@[simp] private lemma uapVec_idxCur_zero {n : ℕ} (v p : Fin n → ℝ) (o c : ℝ) :
    uapVec v p o c (idxCur 0) = c := by simp [uapVec, idxCur, uapRawVal, Fin.ext_iff]

private lemma uapVec_add {n : ℕ} (v₁ v₂ p₁ p₂ : Fin n → ℝ) (o₁ o₂ c₁ c₂ : ℝ) :
    uapVec v₁ p₁ o₁ c₁ + uapVec v₂ p₂ o₂ c₂ = uapVec (v₁ + v₂) (p₁ + p₂) (o₁ + o₂) (c₁ + c₂) := by
  ext i; rcases h : (uapRawEquiv n).symm i with ⟨s, k⟩ | ⟨s, k⟩ | a
  · fin_cases s <;> [simp [uapVec, uapRawVal, h]; (simp [uapVec, uapRawVal, h]; ring)]
  · fin_cases s <;> [simp [uapVec, uapRawVal, h]; (simp [uapVec, uapRawVal, h]; ring)]
  · fin_cases a <;> [simp [uapVec, uapRawVal, h]; (simp [uapVec, uapRawVal, h]; ring);
      simp [uapVec, uapRawVal, h]; (simp [uapVec, uapRawVal, h]; ring)]

private lemma uapVec_smul {n : ℕ} (r : ℝ) (v p : Fin n → ℝ) (o c : ℝ) :
    r • uapVec v p o c = uapVec (r • v) (r • p) (r * o) (r * c) := by
  ext i; rcases h : (uapRawEquiv n).symm i with ⟨s, k⟩ | ⟨s, k⟩ | a <;>
    [fin_cases s; fin_cases s; fin_cases a] <;> simp [uapVec, uapRawVal, h]

private lemma sum_uapVec_apply {n : ℕ} (g : ℝ → ℝ) (v p : Fin n → ℝ) (o c : ℝ) :
    ∑ i : Fin (uapModelDim n), g (uapVec v p o c i) =
      (∑ k : Fin n, (g (v k) + g (-v k))) +
        (∑ k : Fin n, (g (p k) + g (-p k))) + (g o + g (-o) + g c + g (-c)) := by
  rw [← Equiv.sum_comp (uapRawEquiv n)]
  simp only [uapVec, Equiv.symm_apply_apply, Fintype.sum_sum_type, uapRawVal,
    Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_four]
  simp [Fin.ext_iff, Finset.sum_add_distrib]; ring

private lemma coordMean_uapVec {n : ℕ} (v p : Fin n → ℝ) (o c : ℝ) :
    coordMean (uapVec v p o c) = 0 := by
  rw [coordMean_def, show (∑ i, uapVec v p o c i) = ∑ i, id (uapVec v p o c i) from rfl,
    sum_uapVec_apply id v p o c]; simp

private lemma coordVar_uapVec {n : ℕ} (v p : Fin n → ℝ) (o c : ℝ) :
    coordVar (uapVec v p o c) = 2 * (∑ k : Fin n, v k ^ 2 + ∑ k : Fin n, p k ^ 2 +
      o ^ 2 + c ^ 2) / (uapModelDim n : ℝ) := by
  rw [coordVar_def]; simp_rw [coordMean_uapVec, sub_zero]
  rw [sum_uapVec_apply (fun x ↦ x ^ 2) v p o c]
  congr 1; simp only [neg_sq, ← two_mul, ← Finset.mul_sum]; ring

private lemma layerNorm_uapVec {n : ℕ} (eps : ℝ) (v p : Fin n → ℝ) (o c : ℝ) :
    layerNorm eps 1 0 (uapVec v p o c) =
      let r := Real.sqrt (coordVar (uapVec v p o c) + eps)
      uapVec (fun k ↦ v k / r) (fun k ↦ p k / r) (o / r) (c / r) := by
  ext i
  rw [layerNorm_apply, Pi.one_apply, one_mul, Pi.zero_apply, add_zero, coordMean_uapVec, sub_zero]
  simp only [uapVec]; rcases (uapRawEquiv n).symm i with ⟨s, k⟩ | ⟨s, k⟩ | a <;>
    [fin_cases s; fin_cases s; fin_cases a] <;> simp [uapRawVal, neg_div]

private lemma sum_univ_uapVec {n m : ℕ} (v p : Fin m → Fin n → ℝ) (o c : Fin m → ℝ) :
    (∑ j : Fin m, uapVec (v j) (p j) (o j) (c j)) =
      uapVec (fun k ↦ ∑ j : Fin m, v j k) (fun k ↦ ∑ j : Fin m, p j k)
        (∑ j : Fin m, o j) (∑ j : Fin m, c j) := by
  induction m with
  | zero => ext i; rcases h : (uapRawEquiv n).symm i with ⟨s, k⟩ | ⟨s, k⟩ | a <;>
      simp [uapVec, uapRawVal, h]
  | succ m ih =>
    rw [Fin.sum_univ_succ, ih, uapVec_add]
    congr 1 <;> [ext k; ext k; skip; skip] <;> simp [Fin.sum_univ_succ]

private lemma sum_ite_sq {n : ℕ} (j : Fin n) (x : ℝ) :
    ∑ k : Fin n, (if k = j then x else 0) ^ 2 = x ^ 2 := by
  rw [Finset.sum_eq_single j (fun _ _ h ↦ by simp [h]) (by simp)]; simp

end SymmetricPacking

/-! ### Constructive 1-Encoder / 1-Decoder `SequenceTransformer` -/

section TransformerConstruction

private def zeroAffine (m k : ℕ) : AffineLayer m k := ⟨0, 0⟩
private lemma zeroAffine_eval {m k : ℕ} (x : Fin m → ℝ) : (zeroAffine m k).eval x = 0 := by
  ext i; simp [zeroAffine, AffineLayer.eval_apply]
private def zeroMHA (h d_model d_k d_v : ℕ) : MultiHeadAttention h d_model d_k d_v :=
  ⟨fun _ ↦ ⟨zeroAffine d_model d_k, zeroAffine d_model d_k, zeroAffine d_model d_v⟩,
    zeroAffine (h * d_v) d_model⟩
private lemma zeroMHA_eval {h d_model d_k d_v m n : ℕ} (allowed : Fin m → Finset (Fin n))
    (Xq : Fin m → Fin d_model → ℝ) (Xkv : Fin n → Fin d_model → ℝ) :
    (zeroMHA h d_model d_k d_v).eval allowed Xq Xkv = 0 := by
  ext i a; rw [MultiHeadAttention.eval_apply, zeroMHA, zeroAffine_eval]; rfl

private def encFFN (n : ℕ) (M : ℝ) (N : ℕ) :
    FeedForwardSublayer (uapModelDim n) (2 * n + (N + 2 * uapModelDim n)) where
  fc1 :=
    { weight := Matrix.of fun r a ↦ Fin.addCases (fun idx : Fin (2 * n) ↦
        let p := finProdFinEquiv.symm idx
        if p.1 = 0 then (if a = idxCur 0 then 1 else 0) +
          (if a = idxPos 0 p.2 then 2 * M else 0) + (if a = idxOne 0 then -M else 0)
        else if a = idxPos 0 p.2 then 1 else 0) (fun _ ↦ 0) r
      bias := 0 }
  fc2 :=
    { weight := Matrix.of fun a r ↦ Fin.addCases (fun idx : Fin (2 * n) ↦
        let p := finProdFinEquiv.symm idx
        if p.1 = 0 then uapVec (fun k ↦ if k = p.2 then 1 else 0) 0 0 0 a
        else uapVec (fun k ↦ if k = p.2 then -M else 0) 0 0 0 a) (fun _ ↦ 0) r
      bias := 0 }

private def encLayer (n : ℕ) (M : ℝ) (N : ℕ) : TransformerEncoderLayer 1 (uapModelDim n) 1
    (uapModelDim n) (2 * n + (N + 2 * uapModelDim n)) :=
  ⟨zeroMHA 1 (uapModelDim n) 1 (uapModelDim n), encFFN n M N, ⟨1, 0⟩, ⟨1, 0⟩⟩

private def crossAttnUniform (n : ℕ) :
    MultiHeadAttention 1 (uapModelDim n) 1 (uapModelDim n) where
  heads := fun _ ↦
    { wq := zeroAffine (uapModelDim n) 1, wk := zeroAffine (uapModelDim n) 1
      wv := { weight := Matrix.of fun a b ↦ match (uapRawEquiv n).symm a with
                | Sum.inl _ => if a = b then (n : ℝ) else 0 | _ => 0, bias := 0 } }
  wo :=
    { weight := Matrix.of fun a r ↦ if (finProdFinEquiv.symm r).2 = a then 1 else 0, bias := 0 }

private def decFFN (n : ℕ) {N : ℕ} (c : Fin N → ℝ)
    (w : Fin N → EuclideanSpace ℝ (Fin (uapModelDim n))) (b : Fin N → ℝ) (bias : ℝ) :
    FeedForwardSublayer (uapModelDim n) (2 * n + (N + 2 * uapModelDim n)) where
  fc1 :=
    { weight := Matrix.of fun r a ↦ Fin.addCases (fun _ ↦ 0) (Fin.addCases
        (fun m : Fin N ↦ (w m).ofLp a) (fun idx : Fin (2 * uapModelDim n) ↦
          let p := finProdFinEquiv.symm idx
          if a = p.2 then (if p.1 = 0 then 1 else -1) else 0)) r
      bias := Fin.addCases (fun _ ↦ 0) (Fin.addCases b (fun _ ↦ 0)) }
  fc2 :=
    { weight := Matrix.of fun a r ↦ Fin.addCases (fun _ ↦ 0) (Fin.addCases
        (fun m : Fin N ↦ c m * uapVec 0 0 1 0 a) (fun idx : Fin (2 * uapModelDim n) ↦
          let p := finProdFinEquiv.symm idx
          if a = p.2 then (if p.1 = 0 then -1 else 1) else 0)) r
      bias := uapVec 0 0 bias 1 }

private def decLayer (n : ℕ) {N : ℕ} (c : Fin N → ℝ)
    (w : Fin N → EuclideanSpace ℝ (Fin (uapModelDim n))) (b : Fin N → ℝ) (bias : ℝ) :
    TransformerDecoderLayer 1 (uapModelDim n) 1 (uapModelDim n)
      (2 * n + (N + 2 * uapModelDim n)) :=
  ⟨zeroMHA 1 (uapModelDim n) 1 (uapModelDim n), crossAttnUniform n, decFFN n c w b bias,
    ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩⟩

private noncomputable def uapNet (n : ℕ) (M : ℝ) {N : ℕ} (c : Fin N → ℝ)
    (w : Fin N → EuclideanSpace ℝ (Fin (uapModelDim n))) (b : Fin N → ℝ) (bias scaleOut : ℝ) :
    SequenceTransformer 1 1 (uapModelDim n) 1 1 (uapModelDim n)
      (2 * n + (N + 2 * uapModelDim n)) n n where
  inEmbed := { weight := Matrix.of fun a _ ↦ uapVec 0 0 0 1 a, bias := 0 }
  outEmbed := ⟨0, 0⟩
  posEncIn := fun j ↦ uapVec 0 (fun k ↦ if k = j then 1 else 0) 1 0
  posEncOut := fun i ↦ uapVec 0 (fun k ↦ if k = i then 1 else 0) 1 0
  encoder := [encLayer n M N]
  decoder := [decLayer n c w b bias]
  outProj := { weight := Matrix.of fun _ a ↦ if a = idxOne 0 then scaleOut else 0, bias := 0 }

/-- Constructive 1-encoder, 1-decoder `SequenceTransformer` realizing ReLU ridge approximation
with model dimension `uapModelDim n = 4 * n + 4` and zero target embedding `outEmbed = ⟨0, 0⟩`. -/
noncomputable def seqTransformerOfUAP (n : ℕ) (M : ℝ) {N : ℕ} (c : Fin N → ℝ)
    (w : Fin N → EuclideanSpace ℝ (Fin (uapModelDim n))) (b : Fin N → ℝ) (bias scaleOut : ℝ) :
    Σ d_ff : ℕ, SequenceTransformer 1 1 (uapModelDim n) 1 1 (uapModelDim n) d_ff n n :=
  ⟨2 * n + (N + 2 * uapModelDim n), uapNet n M c w b bias scaleOut⟩

/-- The constructive UAP transformer has `outEmbed = ⟨0, 0⟩`. -/
theorem seqTransformerOfUAP_outEmbed_zero (n : ℕ) (M : ℝ) {N : ℕ} (c : Fin N → ℝ)
    (w : Fin N → EuclideanSpace ℝ (Fin (uapModelDim n))) (b : Fin N → ℝ) (bias scaleOut : ℝ) :
    (seqTransformerOfUAP n M c w b bias scaleOut).2.outEmbed = ⟨0, 0⟩ := by rfl

/-- Because `outEmbed = ⟨0, 0⟩`, `seqTransformerOfUAP` evaluates identically for all `Y`. -/
theorem seqTransformerOfUAP_eval_eq_zero (n : ℕ) (M : ℝ) {N : ℕ} (c : Fin N → ℝ)
    (w : Fin N → EuclideanSpace ℝ (Fin (uapModelDim n))) (b : Fin N → ℝ) (bias scaleOut : ℝ)
    (act : ℝ → ℝ) (eps : ℝ) (X Y : Fin n → Fin 1 → ℝ) :
    (seqTransformerOfUAP n M c w b bias scaleOut).2.eval act eps X Y =
      (seqTransformerOfUAP n M c w b bias scaleOut).2.eval act eps X 0 :=
  seqTransformer_eval_eq_of_outEmbed_zero
    (seqTransformerOfUAP_outEmbed_zero n M c w b bias scaleOut) act eps X Y

end TransformerConstruction

/-! ### Forward-Pass Algebraic Evaluation -/

section ForwardPass

private noncomputable def encA (n : ℕ) (eps : ℝ) : ℝ := (4 + 2 * eps) / (uapModelDim n : ℝ)
private noncomputable def encB (n : ℕ) (eps : ℝ) : ℝ :=
  4 * (1 + eps) / (uapModelDim n : ℝ) + eps ^ 2
private noncomputable def decC1 (n : ℕ) (eps : ℝ) : ℝ := Real.sqrt (4 / (uapModelDim n : ℝ) + eps)
private noncomputable def decA3 (n : ℕ) : ℝ := 2 / (uapModelDim n : ℝ)
private noncomputable def decB3 (n : ℕ) (eps : ℝ) : ℝ := 2 / (uapModelDim n : ℝ) + eps
private noncomputable def encPsi (n : ℕ) (eps : ℝ) : ℝ → ℝ := squash (encA n eps) (encB n eps)
private noncomputable def encPsiInv (n : ℕ) (eps : ℝ) : ℝ → ℝ :=
  unsquash (encA n eps) (encB n eps)

private lemma encA_pos (n : ℕ) {eps : ℝ} (heps : 0 < eps) : 0 < encA n eps :=
  div_pos (by linarith) (Nat.cast_pos.mpr (uapModelDim_pos n))
private lemma encB_pos (n : ℕ) {eps : ℝ} (heps : 0 < eps) : 0 < encB n eps :=
  add_pos_of_pos_of_nonneg
    (div_pos (by linarith) (Nat.cast_pos.mpr (uapModelDim_pos n))) (sq_nonneg eps)
private lemma decC1_pos (n : ℕ) {eps : ℝ} (heps : 0 < eps) : 0 < decC1 n eps :=
  Real.sqrt_pos.mpr (add_pos (div_pos (by norm_num) (Nat.cast_pos.mpr (uapModelDim_pos n))) heps)
private lemma decA3_pos (n : ℕ) : 0 < decA3 n :=
  div_pos (by norm_num) (Nat.cast_pos.mpr (uapModelDim_pos n))
private lemma decB3_pos (n : ℕ) {eps : ℝ} (heps : 0 < eps) : 0 < decB3 n eps :=
  add_pos (div_pos (by norm_num) (Nat.cast_pos.mpr (uapModelDim_pos n))) heps

private noncomputable def decS3 (n : ℕ) (eps : ℝ) (z : Fin n → ℝ) : ℝ :=
  Real.sqrt ((2 / (uapModelDim n : ℝ)) *
    (∑ k : Fin n, encPsi n eps (z k) ^ 2 + 2 / (decC1 n eps) ^ 2) + eps)

private noncomputable def decZ2 (n : ℕ) (eps : ℝ) (z : Fin n → ℝ) (i : Fin n) :
    Fin (uapModelDim n) → ℝ :=
  uapVec (fun k ↦ encPsi n eps (z k) / decS3 n eps z)
    (fun k ↦ if k = i then 1 / (decC1 n eps * decS3 n eps z) else 0)
    (1 / (decC1 n eps * decS3 n eps z)) 0

private lemma decS3_pos (n : ℕ) {eps : ℝ} (heps : 0 < eps) (z : Fin n → ℝ) :
    0 < decS3 n eps z := by
  have hd : (0 : ℝ) < uapModelDim n := Nat.cast_pos.mpr (uapModelDim_pos n)
  have hs : 0 ≤ ∑ k : Fin n, encPsi n eps (z k) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  exact Real.sqrt_pos.mpr (by positivity)

private lemma encFFN_eval_uap {n : ℕ} (M : ℝ) (N : ℕ) (j₀ : Fin n) (v p : Fin n → ℝ) (o c : ℝ)
    (hs₁ : 0 < o) (hp : ∀ k, p k = if k = j₀ then o else 0) (hc : |c| ≤ M * o) :
    (encFFN n M N).eval Real.relu (uapVec v p o c) =
      uapVec (fun k ↦ if k = j₀ then c else 0) 0 0 0 := by
  ext a; rw [FeedForwardSublayer.eval_apply, AffineLayer.eval_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_add]
  have hzero : (∑ i : Fin (N + 2 * uapModelDim n),
      (encFFN n M N).fc2.weight a (Fin.natAdd (2 * n) i) *
        multidimAct Real.relu ((encFFN n M N).fc1.eval (uapVec v p o c))
          (Fin.natAdd (2 * n) i)) = 0 := by simp [encFFN, Fin.addCases_right]
  have hfirst : ∀ idx : Fin (2 * n),
      multidimAct Real.relu ((encFFN n M N).fc1.eval (uapVec v p o c))
        (Fin.castAdd (N + 2 * uapModelDim n) idx) =
      let q := finProdFinEquiv.symm idx
      if q.1 = 0 then Real.relu (c + 2 * M * p q.2 - M * o) else Real.relu (p q.2) := by
    intro idx; rw [multidimAct_apply, AffineLayer.eval_apply]
    simp only [encFFN, Pi.zero_apply, add_zero, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Fin.addCases_left]
    set q := finProdFinEquiv.symm idx; by_cases h0 : q.1 = 0
    · simp only [h0, ↓reduceIte, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
        Finset.sum_ite_eq', Finset.mem_univ, uapVec_idxCur_zero, uapVec_idxPos,
        uapVec_idxOne_zero, one_mul]; ring_nf
    · simp only [h0, ↓reduceIte, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
        uapVec_idxPos, one_mul]
  rw [hzero, add_zero]; simp_rw [hfirst]
  simp only [encFFN, Pi.zero_apply, add_zero, Matrix.of_apply, Fin.addCases_left]
  rw [← Equiv.sum_comp finProdFinEquiv]
  simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type, Fin.sum_univ_two, ↓reduceIte,
    Fin.one_eq_zero_iff, OfNat.ofNat_ne_one]
  have hterm : ∀ k : Fin n,
      uapVec (fun k' ↦ if k' = k then 1 else 0) 0 0 0 a * Real.relu (c + 2 * M * p k - M * o) +
        uapVec (fun k' ↦ if k' = k then -M else 0) 0 0 0 a * Real.relu (p k) =
      (if k = j₀ then uapVec (fun k' ↦ if k' = k then c else 0) 0 0 0 a else 0) := by
    intro k; rw [hp k]; by_cases hkj : k = j₀
    · subst hkj; simp only [↓reduceIte]
      rw [Real.relu_of_nonneg (by linarith [(abs_le.mp hc).1]), Real.relu_of_nonneg hs₁.le]
      rcases h : (uapRawEquiv n).symm a with ⟨s, k'⟩ | ⟨s, k'⟩ | b'
      · fin_cases s <;> by_cases hk' : k' = k <;> simp [uapVec, uapRawVal, h, hk'] <;> ring
      · fin_cases s <;> simp [uapVec, uapRawVal, h]
      · fin_cases b' <;> simp [uapVec, uapRawVal, h]
    · simp only [hkj, ↓reduceIte, mul_zero, add_zero, Real.relu_zero]
      rw [Real.relu_of_nonpos (by linarith [(abs_le.mp hc).2]), mul_zero]
  rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_ite_eq']; simp

private lemma encode_uap_eq {n : ℕ} {eps : ℝ} (heps : 0 < eps) {M : ℝ} {N : ℕ} (c : Fin N → ℝ)
    (w : Fin N → EuclideanSpace ℝ (Fin (uapModelDim n))) (b : Fin N → ℝ) (bias scaleOut : ℝ)
    {z : Fin n → ℝ} (hz : ∀ j, |z j| ≤ M) :
    (uapNet n M c w b bias scaleOut).encode Real.relu eps (fun pos _ ↦ z pos) =
      fun j ↦ let r₂ := Real.sqrt (encA n eps * z j ^ 2 + encB n eps)
        uapVec (fun k ↦ if k = j then encPsi n eps (z j) else 0)
          (fun k ↦ if k = j then 1 / r₂ else 0) (1 / r₂) (encPsi n eps (z j)) := by
  have hd : (0 : ℝ) < uapModelDim n := Nat.cast_pos.mpr (uapModelDim_pos n)
  rw [SequenceTransformer.encode_def,
    show (uapNet n M c w b bias scaleOut).encoder = [encLayer n M N] from rfl,
    TransformerEncoderLayer.evalStack_cons, TransformerEncoderLayer.evalStack_nil]
  ext j a
  have hemb : (uapNet n M c w b bias scaleOut).embedIn (fun pos _ ↦ z pos) =
      fun pos ↦ uapVec 0 (fun k ↦ if k = pos then 1 else 0) 1 (z pos) := by
    ext pos i; rw [SequenceTransformer.embedIn_apply, Pi.add_apply, AffineLayer.eval_apply]
    simp only [uapNet, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply,
      Pi.zero_apply, add_zero]
    have hsmul : uapVec 0 0 0 1 i * z pos = uapVec 0 0 0 (z pos) i := by
      simpa [mul_comm] using congrFun (uapVec_smul (z pos) (0 : Fin n → ℝ) 0 0 1) i
    rw [hsmul, ← Pi.add_apply, uapVec_add]; simp
  rw [hemb, TransformerEncoderLayer.eval_apply, TransformerEncoderLayer.attnSublayer_apply]
  simp only [encLayer, residualSublayer_def, residualSublayer_apply, zeroMHA_eval, Pi.zero_apply,
    add_zero, LayerNormAffine.eval_def, LayerNormAffine.eval_apply]
  set Xj := uapVec 0 (fun k ↦ if k = j then 1 else 0) 1 (z j)
  set s₁ := Real.sqrt ((2 * z j ^ 2 + 4) / (uapModelDim n : ℝ) + eps)
  have hs₁pos : 0 < s₁ := Real.sqrt_pos.mpr (by positivity)
  have hvar1 : coordVar Xj + eps = s₁ ^ 2 := by
    rw [coordVar_uapVec, sum_ite_sq j 1]; simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, Finset.sum_const_zero, zero_add, one_pow]
    rw [Real.sq_sqrt (by positivity)]; ring
  have hh1 : layerNorm eps 1 0 Xj =
      uapVec 0 (fun k ↦ if k = j then 1 / s₁ else 0) (1 / s₁) (z j / s₁) := by
    rw [layerNorm_uapVec, hvar1, Real.sqrt_sq hs₁pos.le]; dsimp only; congr 1
    · ext k; simp
    · ext k; split_ifs <;> simp
  have hhc : |z j / s₁| ≤ M * (1 / s₁) := by
    rw [abs_div, abs_of_pos hs₁pos]
    exact (div_le_div_of_nonneg_right (hz j) hs₁pos.le).trans_eq (by ring)
  rw [hh1, encFFN_eval_uap M N j 0 (fun k ↦ if k = j then 1 / s₁ else 0) (1 / s₁) (z j / s₁)
    (div_pos one_pos hs₁pos) (fun _ ↦ rfl) hhc, uapVec_add]
  simp only [zero_add, add_zero]
  set H₁₂ := uapVec (fun k ↦ if k = j then z j / s₁ else 0)
    (fun k ↦ if k = j then 1 / s₁ else 0) (1 / s₁) (z j / s₁)
  set r₂ := Real.sqrt (encA n eps * z j ^ 2 + encB n eps)
  have hmul_sq : s₁ ^ 2 * (coordVar H₁₂ + eps) = encA n eps * z j ^ 2 + encB n eps := by
    rw [coordVar_uapVec, sum_ite_sq j (z j / s₁), sum_ite_sq j (1 / s₁), encA, encB]
    have hcalc : s₁ ^ 2 * (2 * ((z j / s₁) ^ 2 + (1 / s₁) ^ 2 + (1 / s₁) ^ 2 + (z j / s₁) ^ 2) /
        (uapModelDim n : ℝ) + eps) = 4 * (z j ^ 2 + 1) / (uapModelDim n : ℝ) + eps * s₁ ^ 2 := by
      field_simp [hs₁pos.ne']; ring
    rw [hcalc, Real.sq_sqrt (by positivity)]; ring
  have hs₁_r : s₁ * Real.sqrt (coordVar H₁₂ + eps) = r₂ := by
    rw [← Real.sqrt_sq hs₁pos.le, ← Real.sqrt_mul (sq_nonneg s₁), hmul_sq]
  have h1 : (z j / s₁) / Real.sqrt (coordVar H₁₂ + eps) = encPsi n eps (z j) := by
    rw [div_div, hs₁_r]; rfl
  have h2 : (1 / s₁) / Real.sqrt (coordVar H₁₂ + eps) = 1 / r₂ := by rw [div_div, hs₁_r]
  rw [layerNorm_uapVec]; dsimp only; congr 1
  · ext k; split_ifs <;> [exact h1; exact zero_div _]
  · ext k; split_ifs <;> [exact h2; exact zero_div _]

private lemma crossAttnUniform_eval_uap {n : ℕ} (hn : 0 < n) {eps : ℝ}
    (z : Fin n → ℝ) (Z₁ X_enc : Fin n → Fin (uapModelDim n) → ℝ)
    (hXenc : ∀ j, ∃ p o c,
      X_enc j = uapVec (fun k ↦ if k = j then encPsi n eps (z j) else 0) p o c) :
    (crossAttnUniform n).eval (fullMask n n) Z₁ X_enc =
      fun _ ↦ uapVec (fun k ↦ encPsi n eps (z k)) 0 0 0 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  ext i a; rw [MultiHeadAttention.eval_apply, AffineLayer.eval_apply,
    show (crossAttnUniform n).wo =
      { weight := Matrix.of fun a r ↦ if (finProdFinEquiv.symm r).2 = a then 1 else 0, bias := 0 }
      from rfl]
  simp only [Pi.zero_apply, add_zero, Matrix.mulVec, dotProduct, Matrix.of_apply]
  rw [← Equiv.sum_comp finProdFinEquiv]
  simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type, Fin.sum_univ_one, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    MultiHeadAttention.concatHeads_finProdFinEquiv]
  rw [AttentionHead.eval_apply, scaledDotProductAttention_apply, fullMask_def]
  have hwts : ∀ j : Fin n, attentionWeights (fullMask n n)
      (fun r ↦ ((crossAttnUniform n).heads 0).wq.eval (Z₁ r))
      (fun r ↦ ((crossAttnUniform n).heads 0).wk.eval (X_enc r)) i j = (n : ℝ)⁻¹ := fun j ↦ by
    rw [attentionWeights_of_mem _ _ _ _ (mem_fullMask i j), Finset.softmax_apply]
    have hq : ∀ r, ((crossAttnUniform n).heads 0).wq.eval (Z₁ r) = 0 := fun r ↦ zeroAffine_eval _
    have hk : ∀ r, ((crossAttnUniform n).heads 0).wk.eval (X_enc r) = 0 :=
      fun r ↦ zeroAffine_eval _
    simp only [hq, hk, attentionScore_zero_left, Real.exp_zero, Finset.sum_const, fullMask_def,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, one_div]
  have hwv : ∀ j : Fin n, ((crossAttnUniform n).heads 0).wv.eval (X_enc j) a =
      uapVec (fun k ↦ if k = j then (n : ℝ) * encPsi n eps (z j) else 0) 0 0 0 a := fun j ↦ by
    obtain ⟨p, o, c, hXj⟩ := hXenc j
    simp only [crossAttnUniform, AffineLayer.eval_apply, Pi.zero_apply, add_zero, Matrix.mulVec,
      dotProduct, Matrix.of_apply]
    rcases h : (uapRawEquiv n).symm a with ⟨s, k⟩ | ⟨s, k⟩ | b'
    · have ha : a = idxVal s k := by rw [idxVal, ← h, Equiv.apply_symm_apply]
      fin_cases s <;> by_cases hkj : k = j <;> simp [hXj, ha, hkj, mul_neg]
    · simp [uapVec, uapRawVal, h]
    · fin_cases b' <;> simp [uapVec, uapRawVal, h]
  have hsm : ∀ j : Fin n, (n : ℝ)⁻¹ *
      uapVec (fun k ↦ if k = j then (n : ℝ) * encPsi n eps (z j) else 0) 0 0 0 a =
      uapVec (fun k ↦ if k = j then encPsi n eps (z j) else 0) 0 0 0 a := fun j ↦ by
    have h1 := congrFun (uapVec_smul (n : ℝ)⁻¹
      (fun k ↦ if k = j then (n : ℝ) * encPsi n eps (z j) else 0) 0 0 0) a
    simp only [Pi.smul_apply, smul_eq_mul, mul_zero, smul_zero] at h1
    rw [h1]; congr 2; ext k; simp only [Pi.smul_apply, smul_eq_mul]
    split_ifs <;> [rw [← mul_assoc, inv_mul_cancel₀ hn0, one_mul]; rw [mul_zero]]
  simp_rw [hwts, hwv, hsm]; rw [← Finset.sum_apply, sum_univ_uapVec]; congr 1
  · ext k; rw [Finset.sum_eq_single k (fun _ _ h ↦ by simp [Ne.symm h]) (by simp)]; simp
  · ext k; simp
  all_goals simp

private lemma decFFN_eval_eq {n N : ℕ} (c : Fin N → ℝ)
    (w : Fin N → EuclideanSpace ℝ (Fin (uapModelDim n))) (b : Fin N → ℝ) (bias : ℝ)
    (x : Fin (uapModelDim n) → ℝ) :
    (decFFN n c w b bias).eval Real.relu x =
      -x + uapVec 0 0 (reluRidgeNet c w b bias (WithLp.toLp 2 x)) 1 := by
  ext a; rw [FeedForwardSublayer.eval_apply, AffineLayer.eval_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_add, Fin.sum_univ_add]
  have hridge_act : ∀ m : Fin N, multidimAct Real.relu ((decFFN n c w b bias).fc1.eval x)
      (Fin.natAdd (2 * n) (Fin.castAdd (2 * uapModelDim n) m)) =
      Real.relu (⟪w m, WithLp.toLp 2 x⟫ + b m) := fun m ↦ by
    rw [multidimAct_apply, AffineLayer.eval_apply]; simp only [decFFN, Matrix.mulVec, dotProduct,
      Matrix.of_apply, Fin.addCases_right, Fin.addCases_left]
    congr 2; rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [mul_comm]
  have hcancel_act : ∀ idx : Fin (2 * uapModelDim n),
      multidimAct Real.relu ((decFFN n c w b bias).fc1.eval x)
        (Fin.natAdd (2 * n) (Fin.natAdd N idx)) =
      let p := finProdFinEquiv.symm idx
      if p.1 = 0 then Real.relu (x p.2) else Real.relu (-x p.2) := fun idx ↦ by
    rw [multidimAct_apply, AffineLayer.eval_apply]
    simp only [decFFN, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.addCases_right, add_zero]
    set p := finProdFinEquiv.symm idx
    by_cases h0 : p.1 = 0 <;> simp only [h0, ↓reduceIte, ite_mul, one_mul, zero_mul] <;>
      (rw [Finset.sum_eq_single p.2 (fun _ _ h ↦ by simp [h]) (by simp)]; simp)
  simp_rw [hridge_act, hcancel_act]
  simp only [decFFN, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right, zero_mul,
    Finset.sum_const_zero, zero_add, Pi.add_apply, Pi.neg_apply]
  have hcancel_sum :
      (∑ idx : Fin (2 * uapModelDim n),
        (let p := finProdFinEquiv.symm idx
          if a = p.2 then (if p.1 = 0 then -1 else 1) else 0) *
          (let p := finProdFinEquiv.symm idx
          if p.1 = 0 then Real.relu (x p.2) else Real.relu (-x p.2))) = -x a := by
    rw [← Equiv.sum_comp finProdFinEquiv]
    simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type, Fin.sum_univ_two, ↓reduceIte,
      Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ite_mul, zero_mul, one_mul, neg_one_mul,
      Finset.sum_ite_eq, Finset.mem_univ]
    linarith [Real.relu_sub_relu_neg (x a)]
  have hridge_sum : uapVec 0 0 bias 1 a + ∑ m : Fin N,
      (c m * uapVec 0 0 1 0 a) * Real.relu (⟪w m, WithLp.toLp 2 x⟫ + b m) =
      uapVec 0 0 (reluRidgeNet c w b bias (WithLp.toLp 2 x)) 1 a := by
    rw [reluRidgeNet_def]; rcases h : (uapRawEquiv n).symm a with ⟨s, k⟩ | ⟨s, k⟩ | b'
    · fin_cases s <;> simp [uapVec, uapRawVal, h]
    · fin_cases s <;> simp [uapVec, uapRawVal, h]
    · (fin_cases b' <;> simp [uapVec, uapRawVal, h, Finset.sum_neg_distrib]); ring
  rw [hcancel_sum]; linarith [hridge_sum]

private lemma seqTransformerOfUAP_evalVec_eq {n : ℕ} (hn : 0 < n) {eps : ℝ} (heps : 0 < eps)
    {M : ℝ} {N : ℕ} (c : Fin N → ℝ)
    (w : Fin N → EuclideanSpace ℝ (Fin (uapModelDim n))) (b : Fin N → ℝ)
    (bias scaleOut : ℝ) {z : Fin n → ℝ} (hz : ∀ j, |z j| ≤ M) (i : Fin n) :
    seqTransformerEvalVec eps (seqTransformerOfUAP n M c w b bias scaleOut) z i =
      scaleOut * squash (decA3 n) (decB3 n eps)
        (reluRidgeNet c w b bias (WithLp.toLp 2 (decZ2 n eps z i))) := by
  have henc := encode_uap_eq heps c w b bias scaleOut hz
  rw [seqTransformerEvalVec_def]; dsimp only [seqTransformerOfUAP]
  rw [SequenceTransformer.eval_apply, SequenceTransformer.decode_def,
    show (uapNet n M c w b bias scaleOut).decoder = [decLayer n c w b bias] from rfl,
    TransformerDecoderLayer.evalStack_cons, TransformerDecoderLayer.evalStack_nil,
    TransformerDecoderLayer.eval_apply]
  have hembOut : (uapNet n M c w b bias scaleOut).embedOut (fun _ _ ↦ 0) =
      fun r ↦ uapVec 0 (fun k ↦ if k = r then 1 else 0) 1 0 := by
    ext r a; rw [SequenceTransformer.embedOut_apply, Pi.add_apply, AffineLayer.eval_apply]
    simp [uapNet]
  have hself : (decLayer n c w b bias).selfAttnSublayer eps
      ((uapNet n M c w b bias scaleOut).embedOut (fun _ _ ↦ 0)) =
      fun r ↦ uapVec 0 (fun k ↦ if k = r then 1 / decC1 n eps else 0) (1 / decC1 n eps) 0 := by
    ext r a; rw [TransformerDecoderLayer.selfAttnSublayer_apply, hembOut]
    simp only [decLayer, residualSublayer_apply, zeroMHA_eval, Pi.zero_apply, add_zero,
      LayerNormAffine.eval_apply]
    set Yr := uapVec 0 (fun k ↦ if k = r then 1 else 0) 1 0
    have hvar : Real.sqrt (coordVar Yr + eps) = decC1 n eps := by
      rw [coordVar_uapVec, sum_ite_sq r 1, decC1]; simp only [Pi.zero_apply, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero, zero_add,
        one_pow, add_zero]; congr 1; ring
    rw [layerNorm_uapVec, hvar]; dsimp only; congr 1
    · ext k; simp
    · ext k; split_ifs <;> simp
    · simp
  have hcross_in : (decLayer n c w b bias).crossAttnSublayer eps
      ((uapNet n M c w b bias scaleOut).encode Real.relu eps (fun pos _ ↦ z pos))
      ((decLayer n c w b bias).selfAttnSublayer eps
        ((uapNet n M c w b bias scaleOut).embedOut (fun _ _ ↦ 0))) i =
      decZ2 n eps z i := by
    rw [TransformerDecoderLayer.crossAttnSublayer_def, residualSublayerSeq_apply,
      residualSublayer_def, LayerNormAffine.eval_def, hself,
      show (decLayer n c w b bias).norm2 = ⟨1, 0⟩ from rfl,
      show (decLayer n c w b bias).crossAttn = crossAttnUniform n from rfl,
      crossAttnUniform_eval_uap hn z _ _ (fun j ↦ ⟨_, _, _, congrFun henc j⟩),
      uapVec_add, zero_add, add_zero, add_zero, add_zero]
    set Z₁₂ := uapVec (fun k ↦ encPsi n eps (z k))
      (fun k ↦ if k = i then 1 / decC1 n eps else 0) (1 / decC1 n eps) 0
    have hs3_eq : Real.sqrt (coordVar Z₁₂ + eps) = decS3 n eps z := by
      rw [coordVar_uapVec, sum_ite_sq i (1 / decC1 n eps), decS3]; congr 1; ring
    rw [layerNorm_uapVec, hs3_eq, decZ2]; dsimp only; congr 1
    · ext k; split_ifs <;> simp [div_eq_inv_mul, mul_comm]
    · rw [div_div]
    · simp
  rw [hcross_in]; simp only [decLayer, residualSublayer_def, LayerNormAffine.eval_def]
  rw [decFFN_eval_eq, add_neg_cancel_left]
  set u := reluRidgeNet c w b bias (WithLp.toLp 2 (decZ2 n eps z i))
  have hvar3 : Real.sqrt (coordVar (uapVec (0 : Fin n → ℝ) 0 u 1) + eps) =
      Real.sqrt (decA3 n * u ^ 2 + decB3 n eps) := by
    rw [coordVar_uapVec, decA3, decB3]; simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, Finset.sum_const_zero, zero_add, one_pow]; congr 1; ring
  rw [layerNorm_uapVec]; dsimp only
  rw [hvar3, show (uapNet n M c w b bias scaleOut).outProj =
    { weight := Matrix.of fun _ a ↦ if a = idxOne 0 then scaleOut else 0, bias := 0 } from rfl,
    AffineLayer.eval_apply, Matrix.mulVec, dotProduct]
  simp only [Matrix.of_apply, Pi.zero_apply, add_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, uapVec_idxOne_zero]; rfl

end ForwardPass

/-! ### Continuous Feature Map, Pullback, and Universal Approximation Theorems -/

section UniversalApprox

private noncomputable def uapFeatureMap (n : ℕ) (eps : ℝ) (p : (Fin n → ℝ) × Fin n) :
    EuclideanSpace ℝ (Fin (uapModelDim n)) := WithLp.toLp 2 (decZ2 n eps p.1 p.2)
private noncomputable def uapDecVec (n : ℕ) (eps : ℝ)
    (x : EuclideanSpace ℝ (Fin (uapModelDim n))) (k : Fin n) : ℝ :=
  encPsiInv n eps (x.ofLp (idxVal 0 k) / (decC1 n eps * x.ofLp (idxOne 0)))
private noncomputable def uapPosWt (n : ℕ)
    (x : EuclideanSpace ℝ (Fin (uapModelDim n))) (k : Fin n) : ℝ :=
  x.ofLp (idxPos 0 k) / x.ofLp (idxOne 0)
private noncomputable def uapTargetFn (n : ℕ) (eps : ℝ) (f : (Fin n → ℝ) → (Fin n → ℝ))
    (x : EuclideanSpace ℝ (Fin (uapModelDim n))) : ℝ :=
  ∑ k : Fin n, uapPosWt n x k * f (uapDecVec n eps x) k

private lemma continuous_uapFeatureMap (n : ℕ) {eps : ℝ} (heps : 0 < eps) :
    Continuous (uapFeatureMap n eps) := by
  have hc1 := decC1_pos n heps
  have hpsi : Continuous (encPsi n eps) := continuous_squash (encA_pos n heps) (encB_pos n heps)
  have hs3cont : Continuous (fun z : Fin n → ℝ ↦ decS3 n eps z) :=
    ((continuous_const.mul ((continuous_finsetSum Finset.univ fun k _ ↦
      (hpsi.comp (continuous_apply k)).pow 2).add continuous_const)).add continuous_const).sqrt
  have hs3ne : ∀ z : Fin n → ℝ, decS3 n eps z ≠ 0 := fun z ↦ (decS3_pos n heps z).ne'
  refine (PiLp.continuous_toLp 2 (fun _ : Fin (uapModelDim n) ↦ ℝ)).comp
    (continuous_pi fun a ↦ ?_)
  change Continuous fun p : (Fin n → ℝ) × Fin n ↦
    uapRawVal (fun k ↦ encPsi n eps (p.1 k) / decS3 n eps p.1)
      (fun k ↦ if k = p.2 then 1 / (decC1 n eps * decS3 n eps p.1) else 0)
      (1 / (decC1 n eps * decS3 n eps p.1)) 0 ((uapRawEquiv n).symm a)
  have hone : Continuous fun z : Fin n → ℝ ↦ 1 / (decC1 n eps * decS3 n eps z) :=
    continuous_const.div (continuous_const.mul hs3cont) fun z ↦ mul_ne_zero hc1.ne' (hs3ne z)
  rcases h : (uapRawEquiv n).symm a with ⟨s, k⟩ | ⟨s, k⟩ | b'
  · have hc : Continuous fun p : (Fin n → ℝ) × Fin n ↦ encPsi n eps (p.1 k) / decS3 n eps p.1 :=
      ((hpsi.comp (continuous_apply k)).div hs3cont hs3ne).comp continuous_fst
    fin_cases s <;> [simpa [uapRawVal] using hc; simpa [uapRawVal] using hc.neg]
  · have hi : Continuous fun p : (Fin n → ℝ) × Fin n ↦
        if k = p.2 then 1 / (decC1 n eps * decS3 n eps p.1) else 0 :=
      continuous_prod_of_discrete_right.mpr fun i ↦ by
        dsimp only; split_ifs <;> [exact hone; exact continuous_const]
    fin_cases s <;> [simpa [uapRawVal] using hi; simpa [uapRawVal] using hi.neg]
  · have hcomp : Continuous fun p : (Fin n → ℝ) × Fin n ↦ 1 / (decC1 n eps * decS3 n eps p.1) :=
      hone.comp continuous_fst
    fin_cases b' <;> [simpa [uapRawVal] using hcomp; simpa [uapRawVal] using hcomp.neg;
      simp [uapRawVal, continuous_const]; simp [uapRawVal, continuous_const]]

private lemma uapDecVec_featureMap {n : ℕ} {eps : ℝ} (heps : 0 < eps)
    (z : Fin n → ℝ) (i : Fin n) : uapDecVec n eps (uapFeatureMap n eps (z, i)) = z := by
  have hc1 := (decC1_pos n heps).ne'; have hs3 := (decS3_pos n heps z).ne'
  ext k; rw [uapDecVec, uapFeatureMap]
  change encPsiInv n eps ((decZ2 n eps z i (idxVal 0 k)) /
    (decC1 n eps * (decZ2 n eps z i (idxOne 0)))) = z k
  rw [decZ2, uapVec_idxVal, ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl), uapVec_idxOne_zero]
  rw [show (encPsi n eps (z k) / decS3 n eps z) / (decC1 n eps * (1 / (decC1 n eps *
    decS3 n eps z))) = encPsi n eps (z k) by field_simp [hc1, hs3]]
  exact unsquash_squash (encA_pos n heps) (encB_pos n heps) (z k)

private lemma uapPosWt_featureMap {n : ℕ} {eps : ℝ} (heps : 0 < eps)
    (z : Fin n → ℝ) (i k : Fin n) :
    uapPosWt n (uapFeatureMap n eps (z, i)) k = if k = i then 1 else 0 := by
  have hc1 := (decC1_pos n heps).ne'; have hs3 := (decS3_pos n heps z).ne'
  rw [uapPosWt, uapFeatureMap]
  change decZ2 n eps z i (idxPos 0 k) / decZ2 n eps z i (idxOne 0) = if k = i then 1 else 0
  rw [decZ2, uapVec_idxPos, ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl), uapVec_idxOne_zero]
  split_ifs <;> [exact div_self (div_ne_zero one_ne_zero (mul_ne_zero hc1 hs3)); exact zero_div _]

private lemma uapTargetFn_featureMap {n : ℕ} {eps : ℝ} (heps : 0 < eps)
    (f : (Fin n → ℝ) → (Fin n → ℝ)) (z : Fin n → ℝ) (i : Fin n) :
    uapTargetFn n eps f (uapFeatureMap n eps (z, i)) = f z i := by
  rw [uapTargetFn, uapDecVec_featureMap heps]; simp_rw [uapPosWt_featureMap heps]
  rw [Finset.sum_eq_single i (fun _ _ h ↦ by simp [h]) (by simp)]; simp

private lemma continuousOn_uapTargetFn {n : ℕ} {eps : ℝ} (heps : 0 < eps)
    {K : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → (Fin n → ℝ)} (hf : ContinuousOn f K) :
    ContinuousOn (uapTargetFn n eps f) (uapFeatureMap n eps '' (K ×ˢ Set.univ)) := by
  set S := uapFeatureMap n eps '' (K ×ˢ Set.univ); have hc1 := (decC1_pos n heps).ne'
  have hof : ∀ a : Fin (uapModelDim n),
      Continuous (fun x : EuclideanSpace ℝ (Fin (uapModelDim n)) ↦ x.ofLp a) :=
    fun a ↦ (continuous_apply a).comp (PiLp.continuous_ofLp 2 (fun _ : Fin (uapModelDim n) ↦ ℝ))
  have hone_ne : ∀ x ∈ S, x.ofLp (idxOne 0) ≠ 0 := by
    rintro x ⟨⟨z, i⟩, _, rfl⟩
    change decZ2 n eps z i (idxOne 0) ≠ 0; rw [decZ2, uapVec_idxOne_zero]
    exact div_ne_zero one_ne_zero (mul_ne_zero hc1 (decS3_pos n heps z).ne')
  have hdec : ContinuousOn (uapDecVec n eps) S := by
    rw [continuousOn_pi]; intro k x hx; obtain ⟨⟨z, i⟩, hzi, rfl⟩ := hx
    let q : EuclideanSpace ℝ (Fin (uapModelDim n)) → ℝ :=
      fun u ↦ u.ofLp (idxVal 0 k) / (decC1 n eps * u.ofLp (idxOne 0))
    have hy_eq : q (uapFeatureMap n eps (z, i)) = encPsi n eps (z k) := by
      change decZ2 n eps z i (idxVal 0 k) / (decC1 n eps * decZ2 n eps z i (idxOne 0)) = _
      rw [decZ2, uapVec_idxVal, ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl),
        uapVec_idxOne_zero]
      field_simp [hc1, (decS3_pos n heps z).ne']
    have hy_ne : 1 - encA n eps * (q (uapFeatureMap n eps (z, i))) ^ 2 ≠ 0 := by
      rw [hy_eq, encPsi, one_sub_mul_squash_sq (encA_pos n heps) (encB_pos n heps) (z k)]
      exact (div_pos (encB_pos n heps) (add_pos_of_nonneg_of_pos
        (mul_nonneg (encA_pos n heps).le (sq_nonneg _)) (encB_pos n heps))).ne'
    exact (continuousAt_unsquash hy_ne).comp_continuousWithinAt
      ((hof (idxVal 0 k)).continuousWithinAt.div
        (continuousWithinAt_const.mul (hof (idxOne 0)).continuousWithinAt)
        (mul_ne_zero hc1 (hone_ne _ ⟨⟨z, i⟩, hzi, rfl⟩)))
  have hf_comp : ContinuousOn (fun x ↦ f (uapDecVec n eps x)) S :=
    hf.comp hdec fun _ ⟨⟨z, i⟩, ⟨hzK, _⟩, hx⟩ ↦ by subst hx; rwa [uapDecVec_featureMap heps]
  refine continuousOn_finsetSum Finset.univ fun k _ ↦
    ((hof (idxPos 0 k)).continuousOn.div (hof (idxOne 0)).continuousOn hone_ne).mul
      ((continuous_apply k).comp_continuousOn hf_comp)

private lemma exists_seqTransformerUAP_approx {n : ℕ} {eps : ℝ} (heps : 0 < eps)
    {K : Set (Fin n → ℝ)} (hK : IsCompact K) {f : (Fin n → ℝ) → (Fin n → ℝ)}
    (hf : ContinuousOn f K) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : (Σ d_ff : ℕ, SequenceTransformer 1 1 (uapModelDim n) 1 1 (uapModelDim n) d_ff n n),
      T.2.outEmbed = ⟨0, 0⟩ ∧
      ∀ z ∈ K, ∀ i : Fin n, |seqTransformerEvalVec eps T z i - f z i| < ε := by
  by_cases hn : n = 0
  · subst hn; exact ⟨seqTransformerOfUAP 0 0 Fin.elim0 Fin.elim0 Fin.elim0 0 0,
      seqTransformerOfUAP_outEmbed_zero 0 0 Fin.elim0 Fin.elim0 Fin.elim0 0 0,
      fun _ _ i ↦ Fin.elim0 i⟩
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
  by_cases hKne : K.Nonempty
  · obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn continuousOn_id; let M : ℝ := max M₀ 0
    have hzM : ∀ z ∈ K, ∀ j : Fin n, |z j| ≤ M := fun z hz j ↦
      ((by simpa [Real.norm_eq_abs] using norm_le_pi_norm z j : |z j| ≤ ‖z‖).trans
        (by simpa using hM₀ z hz : ‖z‖ ≤ M₀)).trans (le_max_left M₀ 0)
    let S := uapFeatureMap n eps '' (K ×ˢ (Set.univ : Set (Fin n)))
    have hS : IsCompact S := (hK.prod isCompact_univ).image (continuous_uapFeatureMap n heps)
    have htgt : ContinuousOn (uapTargetFn n eps f) S := continuousOn_uapTargetFn heps hf
    obtain ⟨Mf, hMf⟩ := hS.exists_bound_of_continuousOn htgt
    have ha3 := decA3_pos n; have hb3 := decB3_pos n heps
    let B : ℝ := 2 * Real.sqrt (decA3 n) * (max Mf 0 + 1); have hBpos : 0 < B := by positivity
    have hratio_sq : ∀ x ∈ S, decA3 n * (uapTargetFn n eps f x / B) ^ 2 < 1 := fun x hx ↦ by
      have hbd : |uapTargetFn n eps f x| < max Mf 0 + 1 :=
        ((by simpa [Real.norm_eq_abs] using hMf x hx : |uapTargetFn n eps f x| ≤ Mf).trans
          (le_max_left Mf 0)).trans_lt (lt_add_one (max Mf 0))
      have hlt : |uapTargetFn n eps f x / B| < 1 / (2 * Real.sqrt (decA3 n)) := by
        rw [abs_div, abs_of_pos hBpos, div_lt_div_iff₀ hBpos (by positivity)]
        have hsqa : 0 < Real.sqrt (decA3 n) := Real.sqrt_pos.mpr ha3; dsimp only [B]; nlinarith
      have h1 : (uapTargetFn n eps f x / B) ^ 2 < (1 / (2 * Real.sqrt (decA3 n))) ^ 2 := by
        rw [← sq_abs]
        exact sq_lt_sq' (by linarith [abs_nonneg (uapTargetFn n eps f x / B)]) hlt
      have h2 : decA3 n * (1 / (2 * Real.sqrt (decA3 n))) ^ 2 = 1 / 4 := by
        rw [div_pow, one_pow, mul_pow, Real.sq_sqrt ha3.le]; field_simp [ha3.ne']; norm_num
      linarith [mul_lt_mul_of_pos_left h1 ha3]
    let g_tgt : EuclideanSpace ℝ (Fin (uapModelDim n)) → ℝ :=
      fun x ↦ unsquash (decA3 n) (decB3 n eps) (uapTargetFn n eps f x / B)
    have hg_cont : ContinuousOn g_tgt S := fun x hx ↦
      (continuousAt_unsquash (sub_pos.mpr (hratio_sq x hx)).ne').comp_continuousWithinAt
        (f := fun u ↦ uapTargetFn n eps f u / B)
        ((htgt x hx).div continuousWithinAt_const hBpos.ne')
    let δ : ℝ := ε * Real.sqrt (decB3 n eps) / (2 * B)
    obtain ⟨N, c, w, b, bias, hridge⟩ :=
      Real.exists_reluRidgeNet_euclidean_abs_sub_lt_of_isCompact hS hg_cont
        (by positivity : 0 < δ)
    refine ⟨seqTransformerOfUAP n M c w b bias B,
      seqTransformerOfUAP_outEmbed_zero n M c w b bias B, fun z hz i ↦ ?_⟩
    have hxS : uapFeatureMap n eps (z, i) ∈ S := ⟨(z, i), ⟨hz, Set.mem_univ i⟩, rfl⟩
    have heval := seqTransformerOfUAP_evalVec_eq hn_pos heps c w b bias B (hzM z hz) i
    have htarget : f z i =
        B * squash (decA3 n) (decB3 n eps) (g_tgt (uapFeatureMap n eps (z, i))) := by
      rw [← uapTargetFn_featureMap heps f z i]; dsimp only [g_tgt]
      rw [squash_unsquash hb3 (hratio_sq _ hxS)]; field_simp [hBpos.ne']
    rw [heval, htarget, ← mul_sub, abs_mul, abs_of_pos hBpos]
    have hlip := abs_squash_sub_le ha3 hb3
      (reluRidgeNet c w b bias (uapFeatureMap n eps (z, i))) (g_tgt (uapFeatureMap n eps (z, i)))
    have hnet := hridge (uapFeatureMap n eps (z, i)) hxS; rw [abs_sub_comm] at hnet
    have h1 := hlip.trans_lt (mul_lt_mul_of_pos_left hnet (by positivity))
    calc B * |squash (decA3 n) (decB3 n eps) (reluRidgeNet c w b bias
          (WithLp.toLp 2 (decZ2 n eps z i))) -
          squash (decA3 n) (decB3 n eps) (g_tgt (uapFeatureMap n eps (z, i)))|
        < B * ((2 / Real.sqrt (decB3 n eps)) * δ) := mul_lt_mul_of_pos_left h1 hBpos
      _ = ε := by dsimp only [δ]; field_simp [(Real.sqrt_pos.mpr hb3).ne', hBpos.ne']
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    exact ⟨seqTransformerOfUAP n 0 Fin.elim0 Fin.elim0 Fin.elim0 0 0,
      seqTransformerOfUAP_outEmbed_zero n 0 Fin.elim0 Fin.elim0 Fin.elim0 0 0,
      fun z hz ↦ by simp [hKne] at hz⟩

/-- **Constructive Universal Approximation Property**:
the causal `SequenceTransformer` family of fixed model width `uapModelDim n = 4 * n + 4` and
`Real.relu` activations satisfies `HasUniversalSequenceApprox` on every compact domain
`K ⊆ ℝ^n`. -/
theorem hasUniversalSequenceApprox_seqTransformer (n : ℕ) {eps : ℝ} (heps : 0 < eps)
    (K : Set (Fin n → ℝ)) :
    HasUniversalSequenceApprox (seqTransformerEvalVec (n := n) eps) K := by
  intro hK f hf ε hε; exact (exists_seqTransformerUAP_approx heps hK hf hε).imp fun _ h ↦ h.2

/-- **Constructive Proposition 1 (Part 1)**:
for every compact domain `K ⊆ ℝ^n`, every binary target `xStar ∈ {0, 1}^n`, and every
`ε ∈ (0, 1/2)`, there exists an explicit `ReLU`-activated `SequenceTransformer` of model dimension
`uapModelDim n = 4 * n + 4` whose causal `n`-step `autoregressiveRollout` approximates `xStar`
uniformly within `ε` across all `z ∈ K`. -/
theorem exists_seqTransformerUAP_rollout_approx {n : ℕ} {eps : ℝ} (heps : 0 < eps)
    {K : Set (Fin n → ℝ)} (hK : IsCompact K) {xStar : Fin n → ℝ}
    (hxStar : IsBinaryVec xStar) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    ∃ T : (Σ d_ff : ℕ,
      SequenceTransformer 1 1 (uapModelDim n) 1 1 (uapModelDim n) d_ff n n),
      ∀ z ∈ K, ∀ i : Fin n,
        |autoregressiveRollout T.2 Real.relu eps (fun pos _ ↦ z pos) 0 1 i - xStar i| < ε := by
  have hhalf_pos : 0 < ε / 2 := half_pos hε.1
  let p : ℝ := 1 - ε / 2; let c : ℝ := Real.log (p / (1 - p))
  have hsig_pos : Real.sigmoid c = p :=
    Real.sigmoid_log_div_one_sub (by dsimp [p]; linarith [hε.2]) (by dsimp [p]; linarith [hε.1])
  have hsig_neg : Real.sigmoid (-c) = ε / 2 := by
    rw [Real.sigmoid_neg, hsig_pos]; dsimp only [p]; ring
  obtain ⟨δ₁, hδ₁pos, hδ₁⟩ :=
    Metric.continuousAt_iff.mp (continuous_sigmoid.continuousAt (x := c)) (ε / 2) hhalf_pos
  obtain ⟨δ₂, hδ₂pos, hδ₂⟩ :=
    Metric.continuousAt_iff.mp (continuous_sigmoid.continuousAt (x := -c)) (ε / 2) hhalf_pos
  let f : (Fin n → ℝ) → (Fin n → ℝ) := fun _ i ↦ if xStar i = 1 then c else -c
  obtain ⟨T, hout, hT⟩ :=
    exists_seqTransformerUAP_approx heps hK (f := f) continuousOn_const (lt_min hδ₁pos hδ₂pos)
  refine ⟨T, fun z hz i ↦ ?_⟩
  have hroll : autoregressiveRollout T.2 Real.relu eps (fun pos _ ↦ z pos) 0 1 i =
      Real.sigmoid (seqTransformerEvalVec eps T z i) := by
    rw [autoregressiveRollout_zero_one_apply, SequenceTransformer.evalSigmoid_apply,
      seqTransformer_eval_eq_of_outEmbed_zero hout, seqTransformerEvalVec_def]; rfl
  rw [hroll]; rcases hxStar i with h0 | h1
  · have hs : |Real.sigmoid (seqTransformerEvalVec eps T z i) - ε / 2| < ε / 2 := by
      simpa [Real.dist_eq, hsig_neg] using hδ₂ <| show dist _ (-c) < δ₂ from by
        rw [Real.dist_eq, ← show f z i = -c by simp [f, h0]]
        exact (hT z hz i).trans_le (min_le_right δ₁ δ₂)
    have htri := abs_sub_le (Real.sigmoid (seqTransformerEvalVec eps T z i)) (ε / 2) 0
    rw [h0]; linarith [show |ε / 2 - 0| = ε / 2 by rw [sub_zero, abs_of_pos hhalf_pos]]
  · have hs : |Real.sigmoid (seqTransformerEvalVec eps T z i) - p| < ε / 2 := by
      simpa [Real.dist_eq, hsig_pos] using hδ₁ <| show dist _ c < δ₁ from by
        rw [Real.dist_eq, ← show f z i = c by simp [f, h1]]
        exact (hT z hz i).trans_le (min_le_left δ₁ δ₂)
    have htri := abs_sub_le (Real.sigmoid (seqTransformerEvalVec eps T z i)) p 1
    rw [h1]; linarith [show |p - 1| = ε / 2 by
      rw [show p - 1 = -(ε / 2) by dsimp only [p]; ring, abs_neg, abs_of_pos hhalf_pos]]

/-- **Constructive Proposition 1 (Part 2)**:
threshold decoding at `1 / 2` (`hardDecodeVec`) maps the `uapModelDim n = 4 * n + 4`
`ReLU`-activated `SequenceTransformer` family surjectively onto the entire binary hypercube
`{0, 1}^n` at any point `z₀ ∈ K` of a compact domain `K`. -/
theorem surjective_uap_sequenceTransformer_hardDecode (n : ℕ) {eps : ℝ} (heps : 0 < eps)
    {K : Set (Fin n → ℝ)} (hK : IsCompact K) {z₀ : Fin n → ℝ} (hz₀ : z₀ ∈ K) :
    Set.range (fun T : (Σ d_ff : ℕ,
      SequenceTransformer 1 1 (uapModelDim n) 1 1 (uapModelDim n) d_ff n n) ↦
      hardDecodeVec (autoregressiveRollout T.2 Real.relu eps (fun pos _ ↦ z₀ pos) 0 1)) =
      {x : Fin n → ℝ | IsBinaryVec x} := by
  ext xStar; simp only [Set.mem_range, Set.mem_ofPred_eq]; constructor
  · rintro ⟨T, rfl⟩; exact isBinaryVec_hardDecodeVec _
  · intro hxStar
    obtain ⟨T, hT⟩ := exists_seqTransformerUAP_rollout_approx heps hK hxStar
      (ε := (1 : ℝ) / 4) ⟨by norm_num, by norm_num⟩
    exact ⟨T, hardDecodeVec_eq_of_coord_lt_half hxStar fun i ↦ (hT z₀ hz₀ i).trans (by norm_num)⟩

end UniversalApprox

end Papers.arxiv_2610_02528

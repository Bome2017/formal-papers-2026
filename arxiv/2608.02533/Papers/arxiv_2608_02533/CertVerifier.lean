module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chirag Pabbaraju, "Optimal Unambiguous DNFs
   and Alon-Saks-Seymour", arXiv:2608.02533, https://arxiv.org/abs/2608.02533. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_02533.PuzzlesAndOptimality
public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree

import CslibFrontier.Computability.QueryComplexity.ApproximateDegree.Or
import CslibFrontier.Computability.QueryComplexity.Degree
import CslibFrontier.Foundations.BooleanAnalysis.LowDegree.Polynomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Chebyshev Conjunction and Local Certificate Verifier

Formalization of the Chebyshev error-reduced `AND` polynomial approximation and the local
`O(log n)`-depth decision-tree verifier for certificates of the partial function `H` from
Section 5 (`sec:approximate-degree`, `approx-degree.tex:50-82`) of Chirag Pabbaraju,
*Optimal Unambiguous DNFs and Alon-Saks-Seymour* (`arXiv:2608.02533`).

## Main definitions

* `dtBind`, `dtQuery`, `readNatTree`: monadic decision-tree combinators and `B`-bit binary readers.
* `CertIdx`, `CheckIdx`: bit-level input layout for certificate descriptions and the `24n + 5`
  local verification checks.
* `verifyCertTree`: explicit depth-`≤ 5B + 2` decision trees verifying certificates of
  `pabbarajuPartialFun`.

## Main results

* `exists_poly_approx_and_of_decisionTrees`: Chebyshev error-reduced polynomial approximation of
  the conjunction of `M` depth-`≤ D` decision trees to error `(1 / 3)^t` in degree
  `t * (⌊√(2M)⌋ + 1) * D`.
* `card_checkIdx`: `Fintype.card (CheckIdx n) = 24 * n + 5`.
* `verifyCertTree_depth_le`: every verifier decision tree has depth `≤ 5 * certBitWidth n + 2`.
* `verifyCert_sound`, `verifyCert_complete`: soundness and completeness of the certificate
  verifier for `pabbarajuPartialFun`.
-/

public section

open Finset Polynomial Cslib Cslib.QueryComplexity Cslib.BitString

namespace Papers.arxiv_2608_02533

/-! ### Decision-tree combinators and Chebyshev low-error AND -/

section ChebyshevAnd

/-- Monadic composition of decision trees: evaluate `t`, then run `k` on its output. -/
def dtBind {ι α β : Type*} : DecisionTree ι α → (α → DecisionTree ι β) → DecisionTree ι β
  | .leaf a, k => k a
  | .node q t₀ t₁, k => .node q (dtBind t₀ k) (dtBind t₁ k)

private theorem dtBind_eval {ι α β : Type*} (t : DecisionTree ι α) (k : α → DecisionTree ι β)
    (x : ι → Bool) : (dtBind t k).eval x = (k (t.eval x)).eval x := by
  induction t with
  | leaf a => rfl
  | node q t₀ t₁ ih₀ ih₁ =>
    cases h : x q <;> simp [dtBind, h, ih₀, ih₁]

private theorem dtBind_depth_le {ι α β : Type*} (t : DecisionTree ι α) (k : α → DecisionTree ι β)
    {d : ℕ} (hd : ∀ a, (k a).depth ≤ d) : (dtBind t k).depth ≤ t.depth + d := by
  induction t with
  | leaf a => simpa [dtBind] using hd a
  | node q t₀ t₁ ih₀ ih₁ =>
    simp only [dtBind, DecisionTree.depth_node]
    omega

/-- Query a single bit `q` and return its Boolean value (depth 1). -/
def dtQuery {ι : Type*} (q : ι) : DecisionTree ι Bool :=
  .node q (.leaf false) (.leaf true)

private theorem dtQuery_eval {ι : Type*} (q : ι) (x : ι → Bool) : (dtQuery q).eval x = x q := by
  cases h : x q <;> simp [dtQuery, h]

private theorem dtQuery_depth {ι : Type*} (q : ι) : (dtQuery q).depth = 1 :=
  rfl

/-- Decode a `B`-bit little-endian binary natural number from `bits : Fin B → Bool`. -/
@[expose] def bitsToNat : {B : ℕ} → (Fin B → Bool) → ℕ
  | 0, _ => 0
  | B + 1, f => (if f 0 then 1 else 0) + 2 * bitsToNat (fun j : Fin B => f j.succ)

/-- Encode a natural number `v` into `B` little-endian bits. -/
@[expose] def natToBits (B v : ℕ) : Fin B → Bool :=
  fun j => (v / 2 ^ j.val) % 2 == 1

private theorem bitsToNat_natToBits {B v : ℕ} (hv : v < 2 ^ B) :
    bitsToNat (natToBits B v) = v := by
  induction B generalizing v with
  | zero =>
    simp only [pow_zero] at hv
    have : v = 0 := by omega
    subst this; rfl
  | succ B ih =>
    simp only [bitsToNat, natToBits]
    have hshift : (fun j : Fin B => (v / 2 ^ j.succ.val) % 2 == 1) = natToBits B (v / 2) := by
      funext j
      simp only [natToBits, Fin.val_succ, pow_succ, mul_comm (2 ^ j.val) 2, Nat.div_div_eq_div_mul]
    rw [hshift, ih (by rw [pow_succ'] at hv; omega)]
    simp only [Fin.val_zero, pow_zero, Nat.div_one]
    have hmod : v % 2 = 0 ∨ v % 2 = 1 := Nat.mod_two_eq_zero_or_one v
    rcases hmod with h0 | h1
    · simp [h0]; omega
    · simp [h1]; omega

/-- Decision tree of depth `B` reading `B` bits `addr 0, ..., addr (B - 1)` and outputting
`bitsToNat (fun j => x (addr j))`. -/
def readNatTree {ι : Type*} : {B : ℕ} → (Fin B → ι) → DecisionTree ι ℕ
  | 0, _ => .leaf 0
  | _ + 1, addr =>
      dtBind (dtQuery (addr 0)) fun b =>
        (readNatTree (fun j => addr j.succ)).map fun rest => (if b then 1 else 0) + 2 * rest

private theorem readNatTree_eval {ι : Type*} {B : ℕ} (addr : Fin B → ι) (x : ι → Bool) :
    (readNatTree addr).eval x = bitsToNat (fun j => x (addr j)) := by
  induction B with
  | zero => rfl
  | succ B ih =>
    simp only [readNatTree, dtBind_eval, dtQuery_eval, DecisionTree.eval_map, ih, bitsToNat]

private theorem readNatTree_depth_le {ι : Type*} {B : ℕ} (addr : Fin B → ι) :
    (readNatTree addr).depth ≤ B := by
  induction B with
  | zero => simp [readNatTree]
  | succ B ih =>
    simp only [readNatTree]
    have h1 := dtBind_depth_le (dtQuery (addr 0))
      (fun b => (readNatTree (fun j => addr j.succ)).map fun rest =>
        (if b then 1 else 0) + 2 * rest)
      (d := B) (fun _ => by rw [DecisionTree.depth_map]; exact ih _)
    rw [dtQuery_depth] at h1
    omega

/-- **Chebyshev error-reduced `AND` of decision trees (`approx-degree.tex:73`)**:
For any `M` decision trees `T_0, ..., T_{M-1}` of depth at most `D` and any `t ≥ 1`, there exists
a real polynomial `p` of degree at most `t * (⌊√(2M)⌋ + 1) * D` on `{0,1}^ι` such that
`|p(x) - 1_{∀ j, T_j(x) = true}| ≤ (1 / 3)^t` for every `x`. -/
theorem exists_poly_approx_and_of_decisionTrees {ι : Type*}
    {M D t : ℕ} (ht : 1 ≤ t) (T : Fin M → DecisionTree ι Bool) (hD : ∀ j, (T j).depth ≤ D) :
    ∃ p ∈ lowDegree ℝ ι (t * (Nat.sqrt (2 * M) + 1) * D),
      ∀ x : ι → Bool,
        |p x - bitVal ℝ (decide (∀ j : Fin M, (T j).eval x = true))| ≤ (1 / 3 : ℝ) ^ t := by
  rcases Nat.lt_or_ge M 2 with hM | hM
  · rcases Nat.eq_zero_or_pos M with rfl | hM1
    · refine ⟨1, one_mem_lowDegree _, fun x => ?_⟩
      have hall : ∀ j : Fin 0, (T j).eval x = true := fun j => Fin.elim0 j
      simp [hall, bitVal_true]
    · have hMeq : M = 1 := by omega
      subst hMeq
      have hmem : (fun x => bitVal ℝ ((T 0).eval x)) ∈ lowDegree ℝ ι D :=
        lowDegree_mono (hD 0) (DecisionTree.comp_eval_mem_lowDegree (bitVal ℝ) (T 0))
      have hdeg : D ≤ t * (Nat.sqrt (2 * 1) + 1) * D := by
        have h1 : 1 ≤ t * (Nat.sqrt (2 * 1) + 1) := Nat.mul_pos (by omega) (Nat.succ_pos _)
        exact Nat.le_mul_of_pos_left D h1
      refine ⟨fun x => bitVal ℝ ((T 0).eval x), lowDegree_mono hdeg hmem, fun x => ?_⟩
      have hiff : (∀ j : Fin 1, (T j).eval x = true) ↔ (T 0).eval x = true :=
        ⟨fun h => h 0, fun h j => by rw [Fin.eq_zero j]; exact h⟩
      have hdec : decide (∀ j : Fin 1, (T j).eval x = true) = (T 0).eval x := by
        cases h0 : (T 0).eval x <;> simp [hiff, h0]
      rw [hdec, sub_self, abs_zero]
      positivity
  · set d : ℕ := Nat.sqrt (2 * M) + 1
    have hd_sq : 2 * M ≤ d ^ 2 := by
      rw [sq]
      exact (Nat.lt_succ_sqrt (2 * M)).le
    set N : ℝ := (M : ℝ) - 1
    have hN1 : (1 : ℝ) ≤ N := by
      have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      linarith
    have hNpos : 0 < N := by linarith
    let L : ℝ[X] := C ((M : ℝ) / N) - C (1 / N) * X
    have hL (u : ℝ) : L.eval u = ((M : ℝ) - u) / N := by
      simp only [L, eval_sub, eval_C, eval_mul, eval_X]; ring
    set τ : ℝ := (Chebyshev.T ℝ d).eval (L.eval 0)
    have hτ : 3 ≤ τ := by
      have h1 := Chebyshev.one_add_sq_mul_le_eval_T d (μ := 1 / N) (by positivity)
      have hL0 : L.eval 0 = 1 + 1 / N := by rw [hL]; field_simp; ring
      have h2 : 2 ≤ (d : ℝ) ^ 2 * (1 / N) := by
        rw [mul_one_div, le_div_iff₀ hNpos]
        have hsq : (2 * M : ℝ) ≤ (d : ℝ) ^ 2 := by exact_mod_cast hd_sq
        linarith
      simp only [τ, hL0]
      linarith
    have hτ_pos : 0 < τ := by linarith
    let Q₀ : ℝ[X] := C τ⁻¹ * (Chebyshev.T ℝ d).comp L
    let P : ℝ[X] := Q₀ ^ t
    have hQ₀_deg : Q₀.natDegree ≤ d := by
      have hLdeg : L.natDegree ≤ 1 :=
        natDegree_sub_le_of_le ((natDegree_C _).le.trans zero_le_one)
          ((natDegree_C_mul_le _ _).trans natDegree_X_le)
      have hTL : ((Chebyshev.T ℝ d).comp L).natDegree ≤ d := by
        refine natDegree_comp_le.trans ?_
        rw [Chebyshev.natDegree_T, Int.natAbs_natCast]
        nlinarith
      exact (natDegree_C_mul_le _ _).trans hTL
    have hP_deg : P.natDegree ≤ t * d :=
      (natDegree_pow_le (p := Q₀) (n := t)).trans (Nat.mul_le_mul_left t hQ₀_deg)
    let w : (ι → Bool) → ℝ := fun x => ∑ j : Fin M, (1 - bitVal ℝ ((T j).eval x))
    have hw_mem : w ∈ lowDegree ℝ ι D := by
      have heq : w = ∑ j : Fin M, (1 - fun x : ι → Bool => bitVal ℝ ((T j).eval x)) := by
        funext x; simp [w]
      rw [heq]
      refine sum_mem_lowDegree Finset.univ fun j _ => one_sub_mem_lowDegree ?_
      exact lowDegree_mono (hD j) (DecisionTree.comp_eval_mem_lowDegree (bitVal ℝ) (T j))
    refine ⟨fun x => P.eval (w x), ?_, fun x => ?_⟩
    · exact polynomial_eval_mem_lowDegree hw_mem hP_deg
    · have hQ₀ (u : ℝ) : Q₀.eval u = τ⁻¹ * (Chebyshev.T ℝ d).eval (L.eval u) := by
        simp only [Q₀, eval_mul, eval_C, eval_comp]
      have hP (u : ℝ) : P.eval u = (Q₀.eval u) ^ t := by simp [P]
      dsimp only
      rw [hP]
      by_cases hall : ∀ j : Fin M, (T j).eval x = true
      · have hw0 : w x = 0 := Finset.sum_eq_zero fun j _ => by simp [hall j, bitVal_true]
        rw [decide_eq_true hall, bitVal_true, hw0, hQ₀, inv_mul_cancel₀ hτ_pos.ne', one_pow,
          sub_self, abs_zero]
        positivity
      · rw [decide_eq_false hall, bitVal_false, sub_zero, abs_pow]
        push Not at hall
        obtain ⟨j₀, hj₀⟩ := hall
        have hj₀f : (T j₀).eval x = false := Bool.eq_false_iff.mpr hj₀
        have hw_ge1 : (1 : ℝ) ≤ w x := by
          have h1 : (1 - bitVal ℝ ((T j₀).eval x)) ≤ w x :=
            Finset.single_le_sum (f := fun j => 1 - bitVal ℝ ((T j).eval x))
              (fun j _ => by cases (T j).eval x <;> simp [bitVal]) (Finset.mem_univ j₀)
          simpa [hj₀f, bitVal_false] using h1
        have hw_leM : w x ≤ (M : ℝ) := by
          calc w x ≤ ∑ _j : Fin M, (1 : ℝ) := Finset.sum_le_sum fun j _ => by
                cases (T j).eval x <;> simp [bitVal]
            _ = (M : ℝ) := by simp
        have hLu : |L.eval (w x)| ≤ 1 := by
          rw [hL, abs_le, le_div_iff₀ hNpos, div_le_iff₀ hNpos]
          constructor <;> linarith
        have hT := Chebyshev.abs_eval_T_real_le_one d hLu
        have hQle : |Q₀.eval (w x)| ≤ 1 / 3 := by
          rw [hQ₀, abs_mul, abs_inv, abs_of_pos hτ_pos]
          refine (mul_le_of_le_one_right (inv_nonneg.mpr hτ_pos.le) hT).trans ?_
          rw [inv_le_comm₀ hτ_pos (by norm_num)]
          norm_num [hτ]
        exact pow_le_pow_left₀ (abs_nonneg _) hQle t

end ChebyshevAnd

/-! ### Bit-level certificate description and verifier for `H` (`approx-degree.tex:50-82`) -/

section CertVerifier

/-- Bit-width `B = ⌈log₂(n + 2)⌉` used to encode indices in `{0, …, n + 1}`. -/
@[expose] def certBitWidth (n : ℕ) : ℕ :=
  Nat.clog 2 (n + 2)

/-- Formula for `certBitWidth` in terms of `Nat.clog`. -/
theorem certBitWidth_eq_clog (n : ℕ) : certBitWidth n = Nat.clog 2 (n + 2) :=
  rfl

/-- Number of slots `N' = 10 * n + 1` in the `Γ` table of a certificate description. -/
abbrev gammaSlots (n : ℕ) : ℕ :=
  10 * n + 1

private theorem lt_two_pow_certBitWidth (n : ℕ) : n + 1 < 2 ^ certBitWidth n := by
  have := Nat.le_pow_clog (by norm_num : 1 < 2) (n + 2)
  unfold certBitWidth
  omega

/-- Index type for a single certificate description `K` of `pabbarajuPartialFun n hn`:
* `iBit`: `B` bits encoding block index `i < n`.
* `wBit`: `n` bits encoding indicator `1_S` inside block `B_i`.
* `rBit`: `n * B` bits encoding prefix sums of `wBit` (certifying `#S = ⌊n/2⌋`).
* `tBit`: `n * B` bits encoding witness elements `t_j ∈ S` for each block `j`.
* `lBit`: `n * B` bits encoding upper bounds `ℓ_j` (with `ℓ_i = 1`).
* `gJBit`, `gQBit`: `2 * (10n + 1) * B` bits encoding the `Γ` list `(j_s, q_s)`.
* `uStarBit`: `B` bits encoding `u⋆ ∈ S` for a 1-certificate. -/
inductive CertIdx (n : ℕ) where
  | iBit (b : Fin (certBitWidth n))
  | wBit (u : Fin n)
  | rBit (u : Fin n) (b : Fin (certBitWidth n))
  | tBit (j : Fin n) (b : Fin (certBitWidth n))
  | lBit (j : Fin n) (b : Fin (certBitWidth n))
  | gJBit (s : Fin (gammaSlots n)) (b : Fin (certBitWidth n))
  | gQBit (s : Fin (gammaSlots n)) (b : Fin (certBitWidth n))
  | uStarBit (b : Fin (certBitWidth n))
  deriving DecidableEq

/-- Equivalence between `CertIdx n` and a nested sum/product of finite types. -/
def certIdxEquivSum (n : ℕ) :
    CertIdx n ≃
      ((((Fin (certBitWidth n) ⊕ Fin n) ⊕ (Fin n × Fin (certBitWidth n))) ⊕
        ((Fin n × Fin (certBitWidth n)) ⊕ (Fin n × Fin (certBitWidth n)))) ⊕
       (((Fin (gammaSlots n) × Fin (certBitWidth n)) ⊕
         (Fin (gammaSlots n) × Fin (certBitWidth n))) ⊕
        Fin (certBitWidth n))) where
  toFun
    | .iBit b => Sum.inl (Sum.inl (Sum.inl (Sum.inl b)))
    | .wBit u => Sum.inl (Sum.inl (Sum.inl (Sum.inr u)))
    | .rBit u b => Sum.inl (Sum.inl (Sum.inr (u, b)))
    | .tBit j b => Sum.inl (Sum.inr (Sum.inl (j, b)))
    | .lBit j b => Sum.inl (Sum.inr (Sum.inr (j, b)))
    | .gJBit s b => Sum.inr (Sum.inl (Sum.inl (s, b)))
    | .gQBit s b => Sum.inr (Sum.inl (Sum.inr (s, b)))
    | .uStarBit b => Sum.inr (Sum.inr b)
  invFun
    | Sum.inl (Sum.inl (Sum.inl (Sum.inl b))) => .iBit b
    | Sum.inl (Sum.inl (Sum.inl (Sum.inr u))) => .wBit u
    | Sum.inl (Sum.inl (Sum.inr (u, b))) => .rBit u b
    | Sum.inl (Sum.inr (Sum.inl (j, b))) => .tBit j b
    | Sum.inl (Sum.inr (Sum.inr (j, b))) => .lBit j b
    | Sum.inr (Sum.inl (Sum.inl (s, b))) => .gJBit s b
    | Sum.inr (Sum.inl (Sum.inr (s, b))) => .gQBit s b
    | Sum.inr (Sum.inr b) => .uStarBit b
  left_inv := fun x => by cases x <;> rfl
  right_inv := fun x => by
    rcases x with (((b | u) | ⟨u, b⟩) | (⟨j, b⟩ | ⟨j, b⟩)) | ((⟨s, b⟩ | ⟨s, b⟩) | b) <;> rfl

instance instFintypeCertIdx (n : ℕ) : Fintype (CertIdx n) :=
  Fintype.ofEquiv _ (certIdxEquivSum n).symm

/-- Index type for the local decision-tree checks of a single certificate verifier:
`1 + n + n + 1 + n + 1 + (10n) + 1 + (10n + 1) + n = 24n + 5` checks. -/
inductive CheckIdx (n : ℕ) where
  | checkI
  | checkX (u : Fin n)
  | checkR (u : Fin n)
  | checkRTotal
  | checkTL (j : Fin n)
  | checkGamma0
  | checkGammaStep (s : Fin (10 * n))
  | checkGammaEnd
  | checkGammaNeg (s : Fin (gammaSlots n))
  | checkY (u : Fin n)
  deriving DecidableEq

/-- Equivalence between `CheckIdx n` and a nested sum of finite types. -/
def checkIdxEquivSum (n : ℕ) :
    CheckIdx n ≃
      ((((Unit ⊕ Fin n) ⊕ (Fin n ⊕ Unit)) ⊕ ((Fin n ⊕ Unit) ⊕ Fin (10 * n))) ⊕
       ((Unit ⊕ Fin (gammaSlots n)) ⊕ Fin n)) where
  toFun
    | .checkI => Sum.inl (Sum.inl (Sum.inl (Sum.inl ())))
    | .checkX u => Sum.inl (Sum.inl (Sum.inl (Sum.inr u)))
    | .checkR u => Sum.inl (Sum.inl (Sum.inr (Sum.inl u)))
    | .checkRTotal => Sum.inl (Sum.inl (Sum.inr (Sum.inr ())))
    | .checkTL j => Sum.inl (Sum.inr (Sum.inl (Sum.inl j)))
    | .checkGamma0 => Sum.inl (Sum.inr (Sum.inl (Sum.inr ())))
    | .checkGammaStep s => Sum.inl (Sum.inr (Sum.inr s))
    | .checkGammaEnd => Sum.inr (Sum.inl (Sum.inl ()))
    | .checkGammaNeg s => Sum.inr (Sum.inl (Sum.inr s))
    | .checkY u => Sum.inr (Sum.inr u)
  invFun
    | Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))) => .checkI
    | Sum.inl (Sum.inl (Sum.inl (Sum.inr u))) => .checkX u
    | Sum.inl (Sum.inl (Sum.inr (Sum.inl u))) => .checkR u
    | Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))) => .checkRTotal
    | Sum.inl (Sum.inr (Sum.inl (Sum.inl j))) => .checkTL j
    | Sum.inl (Sum.inr (Sum.inl (Sum.inr ()))) => .checkGamma0
    | Sum.inl (Sum.inr (Sum.inr s)) => .checkGammaStep s
    | Sum.inr (Sum.inl (Sum.inl ())) => .checkGammaEnd
    | Sum.inr (Sum.inl (Sum.inr s)) => .checkGammaNeg s
    | Sum.inr (Sum.inr u) => .checkY u
  left_inv := fun x => by cases x <;> rfl
  right_inv := fun x => by
    rcases x with (((⟨⟩ | u) | (u | ⟨⟩)) | ((j | ⟨⟩) | s)) | ((⟨⟩ | s) | u) <;> rfl

instance instFintypeCheckIdx (n : ℕ) : Fintype (CheckIdx n) :=
  Fintype.ofEquiv _ (checkIdxEquivSum n).symm

/-- The certificate verifier uses exactly `24 * n + 5` local decision-tree checks. -/
theorem card_checkIdx (n : ℕ) : Fintype.card (CheckIdx n) = 24 * n + 5 := by
  rw [Fintype.card_congr (checkIdxEquivSum n)]
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]
  simp only [gammaSlots]
  ring

/-- The local decision tree for check `ck : CheckIdx n` verifying a claimed `c`-certificate on
input `(z, K) : (Fin (2 * (n * n)) ⊕ CertIdx n) → Bool`. -/
noncomputable def verifyCertTree (n : ℕ) (hn : 2 ≤ n) (c : Bool) (ck : CheckIdx n) :
    DecisionTree (Fin (2 * (n * n)) ⊕ CertIdx n) Bool :=
  let π := goodPermFamily n hn
  let xQ (i u : Fin n) : Fin (2 * (n * n)) ⊕ CertIdx n :=
    Sum.inl (finProdFinEquiv ((0 : Fin 2), bucketEmb n i u))
  let yQ (i u : Fin n) : Fin (2 * (n * n)) ⊕ CertIdx n :=
    Sum.inl (finProdFinEquiv ((1 : Fin 2), bucketEmb n i u))
  let readI := readNatTree fun b => Sum.inr (CertIdx.iBit b)
  let readR (u : Fin n) := readNatTree fun b => Sum.inr (CertIdx.rBit u b)
  let readT (j : Fin n) := readNatTree fun b => Sum.inr (CertIdx.tBit j b)
  let readL (j : Fin n) := readNatTree fun b => Sum.inr (CertIdx.lBit j b)
  let readGJ (s : Fin (gammaSlots n)) := readNatTree fun b => Sum.inr (CertIdx.gJBit s b)
  let readGQ (s : Fin (gammaSlots n)) := readNatTree fun b => Sum.inr (CertIdx.gQBit s b)
  let readUStar := readNatTree fun b => Sum.inr (CertIdx.uStarBit b)
  match ck with
  | .checkI => readI.map fun iv => decide (iv < n)
  | .checkX u =>
      dtBind readI fun iv =>
        if hiv : iv < n then
          dtBind (dtQuery (Sum.inr (CertIdx.wBit u))) fun wu =>
            (dtQuery (xQ ⟨iv, hiv⟩ u)).map fun xu => decide (xu = wu)
        else .leaf false
  | .checkR u =>
      if hu : u.val = 0 then
        dtBind (readR u) fun ru =>
          (dtQuery (Sum.inr (CertIdx.wBit u))).map fun wu =>
            decide (ru = if wu then 1 else 0)
      else
        dtBind (readR ⟨u.val - 1, by omega⟩) fun rprev =>
          dtBind (readR u) fun ru =>
            (dtQuery (Sum.inr (CertIdx.wBit u))).map fun wu =>
              decide (ru = rprev + if wu then 1 else 0)
  | .checkRTotal =>
      (readR ⟨n - 1, by omega⟩).map fun rlast => decide (rlast = n / 2)
  | .checkTL j =>
      dtBind readI fun iv =>
        dtBind (readT j) fun tj =>
          dtBind (readL j) fun lj =>
            if hiv : iv < n then
              if hji : iv = j.val then .leaf (decide (lj = 1))
              else if htj : tj < n then
                (dtQuery (Sum.inr (CertIdx.wBit ⟨tj, htj⟩))).map fun wt =>
                  decide (wt = true ∧ (π ⟨iv, hiv⟩ j ⟨tj, htj⟩).val + 1 = lj)
              else .leaf false
            else .leaf false
  | .checkGamma0 =>
      dtBind (readGJ ⟨0, by simp [gammaSlots]⟩) fun j0 =>
        (readGQ ⟨0, by simp [gammaSlots]⟩).map fun q0 => decide (j0 = 0 ∧ q0 = 1)
  | .checkGammaStep s =>
      let s0 : Fin (gammaSlots n) := ⟨s.val, by simp only [gammaSlots]; omega⟩
      let s1 : Fin (gammaSlots n) := ⟨s.val + 1, by simp only [gammaSlots]; omega⟩
      dtBind (readGJ s0) fun js =>
        dtBind (readGQ s0) fun qs =>
          dtBind (readGJ s1) fun jnext =>
            dtBind (readGQ s1) fun qnext =>
              if hjs : js < n then
                (readL ⟨js, hjs⟩).map fun lj =>
                  if qs < lj then decide (jnext = js ∧ qnext = qs + 1)
                  else decide (qs = lj ∧ jnext = js + 1 ∧ (js + 1 < n → qnext = 1))
              else .leaf (decide (js = n ∧ jnext = n))
  | .checkGammaEnd =>
      let slast : Fin (gammaSlots n) := ⟨10 * n, by simp [gammaSlots]⟩
      dtBind (readGJ slast) fun jl =>
        dtBind (readGQ slast) fun ql =>
          if hjl : jl < n then
            (readL ⟨jl, hjl⟩).map fun lj => decide (jl = n - 1 ∧ ql = lj)
          else .leaf (decide (jl = n))
  | .checkGammaNeg s =>
      dtBind readI fun iv =>
        dtBind (readGJ s) fun js =>
          dtBind (readGQ s) fun qs =>
            if hcond : iv < n ∧ js < n ∧ js ≠ iv ∧ 1 ≤ qs ∧ qs ≤ n then
              let u := (π ⟨js, hcond.2.1⟩ ⟨iv, hcond.1⟩).symm ⟨qs - 1, by omega⟩
              (dtQuery (xQ ⟨js, hcond.2.1⟩ u)).map fun xv => decide (xv = false)
            else .leaf true
  | .checkY u =>
      if c = false then
        dtBind readI fun iv =>
          if hiv : iv < n then
            dtBind (dtQuery (Sum.inr (CertIdx.wBit u))) fun wu =>
              (dtQuery (yQ ⟨iv, hiv⟩ u)).map fun yu => decide (wu = true → yu = false)
          else .leaf false
      else
        dtBind readI fun iv =>
          dtBind readUStar fun us =>
            if hcond : iv < n ∧ us < n then
              dtBind (dtQuery (Sum.inr (CertIdx.wBit ⟨us, hcond.2⟩))) fun wu =>
                (dtQuery (yQ ⟨iv, hcond.1⟩ ⟨us, hcond.2⟩)).map fun yu =>
                  decide (wu = true ∧ yu = true)
            else .leaf false

/-- Every verifier decision tree has depth at most `5 * certBitWidth n + 2`. -/
theorem verifyCertTree_depth_le (n : ℕ) (hn : 2 ≤ n) (c : Bool) (ck : CheckIdx n) :
    (verifyCertTree n hn c ck).depth ≤ 5 * certBitWidth n + 2 := by
  set B := certBitWidth n
  cases ck with
  | checkI =>
    simp only [verifyCertTree, DecisionTree.depth_map]
    exact (readNatTree_depth_le _).trans (by omega)
  | checkX u =>
    simp only [verifyCertTree]
    refine (dtBind_depth_le _ _ (d := 2) fun iv => ?_).trans
      (Nat.add_le_add_right (readNatTree_depth_le _) 2) |>.trans (by omega)
    split_ifs
    · refine (dtBind_depth_le _ _ (d := 1) fun _ => by simp [dtQuery_depth]).trans ?_
      simp [dtQuery_depth]
    · simp
  | checkR u =>
    simp only [verifyCertTree]
    split_ifs
    · refine (dtBind_depth_le _ _ (d := 1) fun _ => by simp [dtQuery_depth]).trans ?_
      have := readNatTree_depth_le (ι := Fin (2 * (n * n)) ⊕ CertIdx n)
        (fun b => Sum.inr (CertIdx.rBit u b))
      omega
    · refine (dtBind_depth_le _ _ (d := B + 1) fun _ => ?_).trans ?_
      · refine (dtBind_depth_le _ _ (d := 1) fun _ => by simp [dtQuery_depth]).trans ?_
        have := readNatTree_depth_le (ι := Fin (2 * (n * n)) ⊕ CertIdx n)
          (fun b => Sum.inr (CertIdx.rBit u b))
        omega
      · have := readNatTree_depth_le (ι := Fin (2 * (n * n)) ⊕ CertIdx n)
          (fun b => Sum.inr (CertIdx.rBit ⟨u.val - 1, by omega⟩ b))
        omega
  | checkRTotal =>
    simp only [verifyCertTree, DecisionTree.depth_map]
    exact (readNatTree_depth_le _).trans (by omega)
  | checkTL j =>
    simp only [verifyCertTree]
    refine (dtBind_depth_le _ _ (d := 2 * B + 1) fun iv => ?_).trans ?_
    · refine (dtBind_depth_le _ _ (d := B + 1) fun tj => ?_).trans ?_
      · refine (dtBind_depth_le _ _ (d := 1) fun lj => ?_).trans ?_
        · split_ifs <;> simp [dtQuery_depth]
        · have := readNatTree_depth_le (ι := Fin (2 * (n * n)) ⊕ CertIdx n)
            (fun b => Sum.inr (CertIdx.lBit j b))
          omega
      · have := readNatTree_depth_le (ι := Fin (2 * (n * n)) ⊕ CertIdx n)
          (fun b => Sum.inr (CertIdx.tBit j b))
        omega
    · have := readNatTree_depth_le (ι := Fin (2 * (n * n)) ⊕ CertIdx n)
        (fun b => Sum.inr (CertIdx.iBit b))
      omega
  | checkGamma0 =>
    simp only [verifyCertTree]
    refine (dtBind_depth_le _ _ (d := B) fun _ => by
      rw [DecisionTree.depth_map]; exact readNatTree_depth_le _).trans ?_
    have := readNatTree_depth_le (ι := Fin (2 * (n * n)) ⊕ CertIdx n)
      (fun b => Sum.inr (CertIdx.gJBit ⟨0, by simp [gammaSlots]⟩ b))
    omega
  | checkGammaStep s =>
    simp only [verifyCertTree]
    refine (dtBind_depth_le _ _ (d := 4 * B) fun js => ?_).trans ?_
    · refine (dtBind_depth_le _ _ (d := 3 * B) fun qs => ?_).trans ?_
      · refine (dtBind_depth_le _ _ (d := 2 * B) fun jn => ?_).trans ?_
        · refine (dtBind_depth_le _ _ (d := B) fun qn => ?_).trans ?_
          · split_ifs
            · rw [DecisionTree.depth_map]; exact readNatTree_depth_le _
            · simp
          · have := readNatTree_depth_le (ι := Fin (2 * (n * n)) ⊕ CertIdx n)
              (fun b => Sum.inr (CertIdx.gQBit ⟨s.val + 1, by simp only [gammaSlots]; omega⟩ b))
            omega
        · have := readNatTree_depth_le (ι := Fin (2 * (n * n)) ⊕ CertIdx n)
            (fun b => Sum.inr (CertIdx.gJBit ⟨s.val + 1, by simp only [gammaSlots]; omega⟩ b))
          omega
      · have := readNatTree_depth_le (ι := Fin (2 * (n * n)) ⊕ CertIdx n)
          (fun b => Sum.inr (CertIdx.gQBit ⟨s.val, by simp only [gammaSlots]; omega⟩ b))
        omega
    · have := readNatTree_depth_le (ι := Fin (2 * (n * n)) ⊕ CertIdx n)
        (fun b => Sum.inr (CertIdx.gJBit ⟨s.val, by simp only [gammaSlots]; omega⟩ b))
      omega
  | checkGammaEnd =>
    simp only [verifyCertTree]
    refine (dtBind_depth_le _ _ (d := 2 * B) fun jl => ?_).trans ?_
    · refine (dtBind_depth_le _ _ (d := B) fun ql => ?_).trans ?_
      · split_ifs
        · rw [DecisionTree.depth_map]; exact readNatTree_depth_le _
        · simp
      · have := readNatTree_depth_le (ι := Fin (2 * (n * n)) ⊕ CertIdx n)
          (fun b => Sum.inr (CertIdx.gQBit ⟨10 * n, by simp [gammaSlots]⟩ b))
        omega
    · have := readNatTree_depth_le (ι := Fin (2 * (n * n)) ⊕ CertIdx n)
        (fun b => Sum.inr (CertIdx.gJBit ⟨10 * n, by simp [gammaSlots]⟩ b))
      omega
  | checkGammaNeg s =>
    simp only [verifyCertTree]
    refine (dtBind_depth_le _ _ (d := 2 * B + 1) fun iv => ?_).trans ?_
    · refine (dtBind_depth_le _ _ (d := B + 1) fun js => ?_).trans ?_
      · refine (dtBind_depth_le _ _ (d := 1) fun qs => ?_).trans ?_
        · split_ifs <;> simp [dtQuery_depth]
        · have := readNatTree_depth_le (ι := Fin (2 * (n * n)) ⊕ CertIdx n)
            (fun b => Sum.inr (CertIdx.gQBit s b))
          omega
      · have := readNatTree_depth_le (ι := Fin (2 * (n * n)) ⊕ CertIdx n)
          (fun b => Sum.inr (CertIdx.gJBit s b))
        omega
    · have := readNatTree_depth_le (ι := Fin (2 * (n * n)) ⊕ CertIdx n)
        (fun b => Sum.inr (CertIdx.iBit b))
      omega
  | checkY u =>
    simp only [verifyCertTree]
    split_ifs
    · refine (dtBind_depth_le _ _ (d := 2) fun iv => ?_).trans ?_
      · split_ifs
        · refine (dtBind_depth_le _ _ (d := 1) fun _ => by simp [dtQuery_depth]).trans ?_
          simp [dtQuery_depth]
        · simp
      · have := readNatTree_depth_le (ι := Fin (2 * (n * n)) ⊕ CertIdx n)
          (fun b => Sum.inr (CertIdx.iBit b))
        omega
    · refine (dtBind_depth_le _ _ (d := B + 2) fun iv => ?_).trans ?_
      · refine (dtBind_depth_le _ _ (d := 2) fun us => ?_).trans ?_
        · split_ifs
          · refine (dtBind_depth_le _ _ (d := 1) fun _ => by simp [dtQuery_depth]).trans ?_
            simp [dtQuery_depth]
          · simp
        · have := readNatTree_depth_le (ι := Fin (2 * (n * n)) ⊕ CertIdx n)
            (fun b => Sum.inr (CertIdx.uStarBit b))
          omega
      · have := readNatTree_depth_le (ι := Fin (2 * (n * n)) ⊕ CertIdx n)
          (fun b => Sum.inr (CertIdx.iBit b))
        omega

/-- Combine an input `z` to `H` and a certificate description `K` into the input of the verifier. -/
@[expose] def certPairInput {n : ℕ} (z : BitString (2 * (n * n))) (K : CertIdx n → Bool) :
    (Fin (2 * (n * n)) ⊕ CertIdx n) → Bool :=
  Sum.elim z K

/-- **Soundness of the certificate verifier (`approx-degree.tex:75-80`)**:
If every local check accepts `(z, K)` for target value `c`, then `pabbarajuPartialFun n hn z =
  some c`. -/
theorem verifyCert_sound {n : ℕ} (hn : 2 ≤ n) {c : Bool} {z : BitString (2 * (n * n))}
    {K : CertIdx n → Bool}
    (hpass : ∀ ck : CheckIdx n, (verifyCertTree n hn c ck).eval (certPairInput z K) = true) :
    pabbarajuPartialFun n hn z = some c := by
  classical
  let π := goodPermFamily n hn
  let iv : ℕ := bitsToNat fun b => K (CertIdx.iBit b)
  let rVal (u : Fin n) : ℕ := bitsToNat fun b => K (CertIdx.rBit u b)
  let tVal (j : Fin n) : ℕ := bitsToNat fun b => K (CertIdx.tBit j b)
  let lVal (j : Fin n) : ℕ := bitsToNat fun b => K (CertIdx.lBit j b)
  let jVal (s : Fin (gammaSlots n)) : ℕ := bitsToNat fun b => K (CertIdx.gJBit s b)
  let qVal (s : Fin (gammaSlots n)) : ℕ := bitsToNat fun b => K (CertIdx.gQBit s b)
  let usVal : ℕ := bitsToNat fun b => K (CertIdx.uStarBit b)
  -- Step 1: `iv < n` and `S = {u | wBit u = true}` has size `n / 2`.
  have hiv : iv < n := by
    have h := hpass .checkI
    simpa [verifyCertTree, readNatTree_eval, certPairInput, iv] using h
  let i : Fin n := ⟨iv, hiv⟩
  let S : Finset (Fin n) := Finset.univ.filter fun u : Fin n => K (CertIdx.wBit u) = true
  have hprefix : ∀ m : ℕ, (hm : m < n) →
      rVal ⟨m, hm⟩ = #(Finset.univ.filter fun u : Fin n => u.val ≤ m ∧
        K (CertIdx.wBit u) = true) := by
    intro m
    induction m with
    | zero =>
      intro hm
      have h := hpass (.checkR ⟨0, hm⟩)
      simp only [verifyCertTree, ↓reduceDIte, dtBind_eval, readNatTree_eval, DecisionTree.eval_map,
        dtQuery_eval, certPairInput, Sum.elim_inr, decide_eq_true_eq] at h
      have hfilt : (Finset.univ.filter fun u : Fin n => u.val ≤ 0 ∧ K (CertIdx.wBit u) = true) =
          if K (CertIdx.wBit ⟨0, hm⟩) = true then {⟨0, hm⟩} else ∅ := by
        ext u
        split_ifs with hw
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro ⟨hu0, _⟩; exact Fin.ext (Nat.eq_zero_of_le_zero hu0)
          · rintro rfl; exact ⟨le_rfl, hw⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
            not_and]
          intro hu0
          have heq : u = ⟨0, hm⟩ := Fin.ext (Nat.eq_zero_of_le_zero hu0)
          rwa [heq]
      rw [hfilt]
      split_ifs with hw <;> simp [rVal, h, hw]
    | succ m ih =>
      intro hm
      have h := hpass (.checkR ⟨m + 1, hm⟩)
      simp only [verifyCertTree, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
        Nat.add_sub_cancel, dtBind_eval, readNatTree_eval, DecisionTree.eval_map, dtQuery_eval,
        certPairInput, Sum.elim_inr, decide_eq_true_eq] at h
      have hprev := ih (by omega)
      let Fprev := Finset.univ.filter fun u : Fin n => u.val ≤ m ∧ K (CertIdx.wBit u) = true
      let Fcur := Finset.univ.filter fun u : Fin n => u.val ≤ m + 1 ∧ K (CertIdx.wBit u) = true
      have hcard : Fcur.card = Fprev.card + if K (CertIdx.wBit ⟨m + 1, hm⟩) =
        true then 1 else 0 := by
        by_cases hw : K (CertIdx.wBit ⟨m + 1, hm⟩) = true
        · have heq : Fcur = insert ⟨m + 1, hm⟩ Fprev := by
            ext u
            simp only [Fcur, Fprev, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            constructor
            · rintro ⟨hle, hwu⟩
              rcases Nat.eq_or_lt_of_le hle with he | hlt
              · left; exact Fin.ext he
              · right; exact ⟨by omega, hwu⟩
            · rintro (rfl | ⟨hle, hwu⟩)
              · exact ⟨le_rfl, hw⟩
              · exact ⟨by omega, hwu⟩
          have hnot : (⟨m + 1, hm⟩ : Fin n) ∉ Fprev := by simp [Fprev]
          rw [heq, Finset.card_insert_of_notMem hnot]
          simp only [hw, ↓reduceIte]
        · have heq : Fcur = Fprev := by
            ext u
            simp only [Fcur, Fprev, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨hle, hwu⟩
              have hne : u.val ≠ m + 1 := fun he => hw ((Fin.ext he : u = ⟨m + 1, hm⟩) ▸ hwu)
              exact ⟨by omega, hwu⟩
            · rintro ⟨hle, hwu⟩; exact ⟨by omega, hwu⟩
          rw [heq]
          simp [hw]
      change rVal ⟨m + 1, hm⟩ = Fcur.card
      rw [hcard, ← hprev]
      exact h
  have hScard : S.card = n / 2 := by
    have htot := hpass .checkRTotal
    simp only [verifyCertTree, DecisionTree.eval_map, readNatTree_eval, certPairInput,
      Sum.elim_inr, decide_eq_true_eq] at htot
    have hp := hprefix (n - 1) (by omega)
    have hSeq : S = Finset.univ.filter fun u : Fin n =>
        u.val ≤ n - 1 ∧ K (CertIdx.wBit u) = true := by
      ext u; simp [S]; omega
    rw [hSeq, ← hp]
    exact htot
  -- Step 2: `x` agrees with `wBit` on block `i`.
  have hxBlock : ∀ u : Fin n, partialSplitX z (bucketEmb n i u) = K (CertIdx.wBit u) := by
    intro u
    have h := hpass (.checkX u)
    simp only [verifyCertTree, dtBind_eval, readNatTree_eval, certPairInput, Sum.elim_inr] at h
    change DecisionTree.eval (if hiv' : iv < n then _ else _) _ = true at h
    simp only [hiv, ↓reduceDIte, dtBind_eval, dtQuery_eval, DecisionTree.eval_map,
      Sum.elim_inr, Sum.elim_inl, decide_eq_true_eq] at h
    exact h
  have hP : ∀ u ∈ pabbarajuPosSet n i S, partialSplitX z u = true := by
    intro u hu
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hu
    rw [hxBlock v]
    exact (Finset.mem_filter.mp hv).2
  -- Step 3: `lVal` bounds `minRank (π i j) S ≤ lVal j` and `1 ≤ lVal j ≤ n`.
  have hl_spec : ∀ j : Fin n,
      (1 ≤ lVal j ∧ lVal j ≤ n) ∧ (j ≠ i → minRank (π i j) S ≤ lVal j) := by
    intro j
    have h := hpass (.checkTL j)
    simp only [verifyCertTree, dtBind_eval, readNatTree_eval, certPairInput, Sum.elim_inr] at h
    change DecisionTree.eval (if hiv' : iv < n then _ else _) _ = true at h
    simp only [hiv, ↓reduceDIte] at h
    change DecisionTree.eval (if hji' : iv = j.val then _ else _) _ = true at h
    by_cases hji : iv = j.val
    · simp only [hji, ↓reduceDIte, DecisionTree.eval_leaf, decide_eq_true_eq] at h
      change lVal j = 1 at h
      refine ⟨⟨by omega, by omega⟩, fun hne => absurd (Fin.ext hji.symm) hne⟩
    · simp only [hji, ↓reduceDIte] at h
      change DecisionTree.eval (if htj' : tVal j < n then _ else _) _ = true at h
      by_cases htj : tVal j < n
      · simp only [htj, ↓reduceDIte, DecisionTree.eval_map, dtQuery_eval,
          Sum.elim_inr, decide_eq_true_eq] at h
        obtain ⟨hwt, hlj⟩ := h
        change (π i j ⟨tVal j, htj⟩).val + 1 = lVal j at hlj
        have htS : (⟨tVal j, htj⟩ : Fin n) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwt⟩
        have hlt := (π i j ⟨tVal j, htj⟩).isLt
        have hmr : minRank (π i j) S ≤ (π i j ⟨tVal j, htj⟩).val + 1 := minRank_le_val_succ _ htS
        refine ⟨⟨by omega, by omega⟩, fun _ => by omega⟩
      · simp only [htj, ↓reduceDIte, DecisionTree.eval_leaf] at h
        cases h
  -- Step 4: `Γ` enumerates every `(j, q)` with `j < n` and `1 ≤ q ≤ lVal j`.
  have hG0 : jVal ⟨0, by simp [gammaSlots]⟩ = 0 ∧ qVal ⟨0, by simp [gammaSlots]⟩ = 1 := by
    have h := hpass .checkGamma0
    simpa [verifyCertTree, dtBind_eval, readNatTree_eval, DecisionTree.eval_map,
      certPairInput, jVal, qVal] using h
  have hGstep : ∀ s : Fin (10 * n),
      let s0 : Fin (gammaSlots n) := ⟨s.val, by simp only [gammaSlots]; omega⟩
      let s1 : Fin (gammaSlots n) := ⟨s.val + 1, by simp only [gammaSlots]; omega⟩
      if hjs : jVal s0 < n then
        if qVal s0 < lVal ⟨jVal s0, hjs⟩ then jVal s1 = jVal s0 ∧ qVal s1 = qVal s0 + 1
        else qVal s0 = lVal ⟨jVal s0, hjs⟩ ∧ jVal s1 = jVal s0 + 1 ∧
          (jVal s0 + 1 < n → qVal s1 = 1)
      else jVal s0 = n ∧ jVal s1 = n := by
    intro s
    have h := hpass (.checkGammaStep s)
    simp only [verifyCertTree, dtBind_eval, readNatTree_eval, certPairInput, Sum.elim_inr] at h
    change DecisionTree.eval (if hjs : jVal ⟨s.val, _⟩ < n then _ else _) _ = true at h
    dsimp only
    split_ifs with hjs hql
    · simp only [hjs, ↓reduceDIte, DecisionTree.eval_map, readNatTree_eval, Sum.elim_inr] at h
      change (if qVal ⟨s.val, _⟩ < lVal ⟨jVal ⟨s.val, _⟩, hjs⟩ then _ else _) = true at h
      simp only [hql, ↓reduceIte, decide_eq_true_eq] at h
      exact h
    · simp only [hjs, ↓reduceDIte, DecisionTree.eval_map, readNatTree_eval, Sum.elim_inr] at h
      change (if qVal ⟨s.val, _⟩ < lVal ⟨jVal ⟨s.val, _⟩, hjs⟩ then _ else _) = true at h
      simp only [hql, ↓reduceIte, decide_eq_true_eq] at h
      exact h
    · simp only [hjs, ↓reduceDIte, DecisionTree.eval_leaf, decide_eq_true_eq] at h
      exact h
  have hGend : let sl : Fin (gammaSlots n) := ⟨10 * n, by simp [gammaSlots]⟩
      jVal sl = n ∨ (∃ h : jVal sl < n, jVal sl = n - 1 ∧ qVal sl = lVal ⟨jVal sl, h⟩) := by
    have h := hpass .checkGammaEnd
    simp only [verifyCertTree, dtBind_eval, readNatTree_eval, certPairInput, Sum.elim_inr] at h
    change DecisionTree.eval (if hjl : jVal ⟨10 * n, _⟩ < n then _ else _) _ = true at h
    by_cases hjl : jVal ⟨10 * n, by simp [gammaSlots]⟩ < n
    · right
      simp only [hjl, ↓reduceDIte, DecisionTree.eval_map, readNatTree_eval,
        Sum.elim_inr, decide_eq_true_eq] at h
      exact ⟨hjl, h⟩
    · left
      simp only [hjl, ↓reduceDIte, DecisionTree.eval_leaf, decide_eq_true_eq] at h
      exact h
  -- Define lexicographic order index `rank(j, q) = (∑_{j' < j} lVal j') + (q - 1)` when `j < n`,
  -- and `∑_{j'} lVal j'` when `j = n`. Every step increments `rank` by 1 until reaching `n`!
  let prefL (m : ℕ) : ℕ := ∑ j : Fin n, if j.val < m then lVal j else 0
  have hprefL_zero : prefL 0 = 0 := by simp [prefL]
  have hprefL_succ : ∀ m : ℕ, (hm : m < n) → prefL (m + 1) = prefL m + lVal ⟨m, hm⟩ := by
    intro m hm
    simp only [prefL]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨m, hm⟩ : Fin n)),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨m, hm⟩ : Fin n))]
    have hlt : (⟨m, hm⟩ : Fin n).val < m + 1 := Nat.lt_succ_self m
    have hnlt : ¬ (⟨m, hm⟩ : Fin n).val < m := Nat.lt_irrefl m
    simp only [hlt, hnlt, ↓reduceIte, zero_add]
    have hrest : ∑ x ∈ Finset.univ.erase (⟨m, hm⟩ : Fin n),
        (if x.val < m + 1 then lVal x else 0) =
        ∑ x ∈ Finset.univ.erase (⟨m, hm⟩ : Fin n), (if x.val < m then lVal x else 0) :=
      Finset.sum_congr rfl fun x hx => by
        have hne : x.val ≠ m := fun h => (Finset.mem_erase.mp hx).1 (Fin.ext h)
        by_cases h1 : x.val < m
        · simp [h1, show x.val < m + 1 by omega]
        · simp [h1, show ¬ x.val < m + 1 by omega]
    rw [hrest, add_comm]
  -- Prove by induction on `s` that `s` covers every `(j, q)` with `prefL j + (q - 1) = s`!
  have hslot_pos : ∀ s : Fin (gammaSlots n),
      (∃ h : jVal s < n, 1 ≤ qVal s ∧ qVal s ≤ lVal ⟨jVal s, h⟩ ∧
        prefL (jVal s) + (qVal s - 1) = s.val) ∨
      (jVal s = n ∧ prefL n ≤ s.val) := by
    intro ⟨s, hs⟩
    induction s with
    | zero =>
      left
      have hj0 : jVal ⟨0, hs⟩ = 0 := hG0.1
      have hq0 : qVal ⟨0, hs⟩ = 1 := hG0.2
      refine ⟨by rw [hj0]; omega, by rw [hq0], ?_, ?_⟩
      · have h1 := (hl_spec ⟨jVal ⟨0, hs⟩, by rw [hj0]; omega⟩).1.1
        rw [hq0]; exact h1
      · dsimp only
        rw [hj0, hq0, hprefL_zero]
    | succ s ih =>
      have hst := hGstep ⟨s, by simp only [gammaSlots] at hs; omega⟩
      dsimp only at hst
      rcases ih (by omega) with ⟨hjs, hq1, hqle, hrank⟩ | ⟨hjn, hpref⟩
      · simp only [hjs, ↓reduceDIte] at hst
        dsimp only at hrank
        by_cases hql : qVal ⟨s, by omega⟩ < lVal ⟨jVal ⟨s, by omega⟩, hjs⟩
        · simp only [hql, ↓reduceIte] at hst
          left
          refine ⟨by rw [hst.1]; exact hjs, by omega, ?_, ?_⟩
          · have heq : (⟨jVal ⟨s + 1, hs⟩, by rw [hst.1]; exact hjs⟩ : Fin n) =
                ⟨jVal ⟨s, by omega⟩, hjs⟩ := Fin.ext hst.1
            rw [heq]; omega
          · dsimp only
            rw [hst.1, hst.2]; omega
        · simp only [hql, ↓reduceIte] at hst
          by_cases hjnext : jVal ⟨s, by omega⟩ + 1 < n
          · left
            have hqnext : qVal ⟨s + 1, hs⟩ = 1 := hst.2.2 hjnext
            refine ⟨by rw [hst.2.1]; exact hjnext, by omega, ?_, ?_⟩
            · have h1 := (hl_spec ⟨jVal ⟨s + 1, hs⟩, by rw [hst.2.1]; exact hjnext⟩).1.1
              omega
            · dsimp only
              rw [hst.2.1, hqnext, hprefL_succ _ hjs]; omega
          · right
            have hjn : jVal ⟨s + 1, hs⟩ = n := by omega
            have hjeq : jVal ⟨s, by omega⟩ + 1 = n := by omega
            refine ⟨hjn, ?_⟩
            dsimp only
            rw [← hjeq, hprefL_succ _ hjs]; omega
      · have hnot : ¬ jVal ⟨s, by omega⟩ < n := by omega
        simp only [hnot, ↓reduceDIte] at hst
        dsimp only at hpref
        right
        exact ⟨hst.2, by dsimp only; omega⟩
  have htotal_le : prefL n ≤ gammaSlots n := by
    have hlast := hslot_pos ⟨10 * n, by simp [gammaSlots]⟩
    rcases hGend with hjn | ⟨hjl, hjeq, hqeq⟩
    · rcases hlast with ⟨hlt, _⟩ | ⟨_, hle⟩
      · omega
      · dsimp only at hle; simp only [gammaSlots]; omega
    · rcases hlast with ⟨_, hq1, _, hrank⟩ | ⟨hjn, _⟩
      · dsimp only at hrank
        have h1 : jVal ⟨10 * n, by simp [gammaSlots]⟩ + 1 = n := by omega
        have hp := hprefL_succ (jVal ⟨10 * n, by simp [gammaSlots]⟩) hjl
        rw [h1] at hp
        simp only [gammaSlots]
        omega
      · omega
  have hgamma_cov : ∀ (j : Fin n) (q : ℕ), 1 ≤ q → q ≤ lVal j →
      ∃ s : Fin (gammaSlots n), jVal s = j.val ∧ qVal s = q := by
    intro j q hq1 hqle
    have hidx_lt : prefL j.val + (q - 1) < gammaSlots n := by
      have h1 : prefL (j.val + 1) ≤ prefL n := by
        refine Finset.sum_le_sum fun x _ => ?_
        split_ifs <;> omega
      rw [hprefL_succ j.val j.isLt] at h1
      simp only [Fin.eta] at h1
      omega
    let s : Fin (gammaSlots n) := ⟨prefL j.val + (q - 1), hidx_lt⟩
    have hs_val : s.val = prefL j.val + (q - 1) := rfl
    refine ⟨s, ?_⟩
    rcases hslot_pos s with ⟨hjs, hqs1, hqsle, hrank⟩ | ⟨hjn, hpref⟩
    · -- Uniqueness of `(j, q)` from `prefL j + (q - 1)`.
      rw [hs_val] at hrank
      have hmono : ∀ a b : ℕ, a < b → b ≤ n →
        prefL a + (if h : a < n then lVal ⟨a, h⟩ else 0) ≤ prefL b := by
        intro a b hab hbn
        have ha : a < n := by omega
        simp only [ha, ↓reduceDIte]
        rw [← hprefL_succ a ha]
        refine Finset.sum_le_sum fun x _ => ?_
        split_ifs <;> omega
      have hj_eq : jVal s = j.val := by
        rcases lt_trichotomy (jVal s) j.val with hlt | heq | hgt
        · have hm := hmono (jVal s) j.val hlt j.isLt.le
          simp only [hjs, ↓reduceDIte] at hm
          omega
        · exact heq
        · have hm := hmono j.val (jVal s) hgt hjs.le
          simp only [j.isLt, ↓reduceDIte, Fin.eta] at hm
          omega
      have hq_eq : qVal s = q := by
        rw [hj_eq] at hrank
        omega
      exact ⟨hj_eq, hq_eq⟩
    · rw [hs_val] at hpref
      have h1 : prefL (j.val + 1) ≤ prefL n := by
        refine Finset.sum_le_sum fun x _ => ?_
        split_ifs <;> omega
      rw [hprefL_succ j.val j.isLt] at h1
      simp only [Fin.eta] at h1
      omega
  -- Step 5: Verify `x_v = false` for all `v ∈ pabbarajuNegSet n π i S`.
  have hN : ∀ v ∈ pabbarajuNegSet n π i S, partialSplitX z v = false := by
    intro v hv
    rw [mem_pabbarajuNegSet_iff] at hv
    rcases hv with hvIn | hvOut
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hvIn
      have huNot : u ∉ S := (Finset.mem_sdiff.mp hu).2
      rw [hxBlock u, ← Bool.not_eq_true]
      intro htrue
      exact huNot (Finset.mem_filter.mpr ⟨Finset.mem_univ u, htrue⟩)
    · obtain ⟨j, hjErase, hvj⟩ := Finset.mem_biUnion.mp hvOut
      have hji : j ≠ i := (Finset.mem_erase.mp hjErase).1
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hvj
      have hy_lt : (π j i y).val < minRank (π i j) S := (Finset.mem_filter.mp hy).2
      have hmr_le : minRank (π i j) S ≤ lVal j := (hl_spec j).2 hji
      set q : ℕ := (π j i y).val + 1
      have hq1 : 1 ≤ q := by omega
      have hqle : q ≤ lVal j := by omega
      obtain ⟨s, hjs, hqs⟩ := hgamma_cov j q hq1 hqle
      have hgn := hpass (.checkGammaNeg s)
      simp only [verifyCertTree, dtBind_eval, readNatTree_eval, certPairInput,
        Sum.elim_inr] at hgn
      change DecisionTree.eval
        (if hcond : iv < n ∧ jVal s < n ∧ jVal s ≠ iv ∧ 1 ≤ qVal s ∧ qVal s ≤ n then _
          else _) _ = true at hgn
      have hcond : iv < n ∧ jVal s < n ∧ jVal s ≠ iv ∧ 1 ≤ qVal s ∧ qVal s ≤ n :=
        ⟨hiv, by rw [hjs]; exact j.isLt, fun h => hji (Fin.ext (hjs.symm.trans h)),
          by omega, by have := (hl_spec j).1.2; omega⟩
      split_ifs at hgn
      simp only [DecisionTree.eval_map, dtQuery_eval, Sum.elim_inl, decide_eq_true_eq] at hgn
      have hj_fin : (⟨jVal s, hcond.2.1⟩ : Fin n) = j := Fin.ext hjs
      have hq_fin : (⟨qVal s - 1, by omega⟩ : Fin n) = π j i y :=
        Fin.ext (by dsimp only; rw [hqs]; omega)
      rw [hj_fin] at hgn
      change partialSplitX z (bucketEmb n j ((π j i).symm ⟨qVal s - 1, by omega⟩)) = false at hgn
      rw [hq_fin, Equiv.symm_apply_apply] at hgn
      exact hgn
  -- Step 6: Verify `y` condition (`c = false` or `c = true`).
  rw [pabbarajuPartialFun_of_term hn hScard hP hN]
  congr 1
  cases c
  · rw [decide_eq_false_iff_not]
    rintro ⟨u, huP, hyu⟩
    obtain ⟨v, hvS, rfl⟩ := Finset.mem_map.mp huP
    have hcy := hpass (.checkY v)
    simp only [verifyCertTree, ↓reduceIte, dtBind_eval, readNatTree_eval, certPairInput,
      Sum.elim_inr] at hcy
    change DecisionTree.eval (if hiv' : iv < n then _ else _) _ = true at hcy
    simp only [hiv, ↓reduceDIte, dtBind_eval, dtQuery_eval, DecisionTree.eval_map,
      Sum.elim_inr, Sum.elim_inl, decide_eq_true_eq] at hcy
    have hwf : partialSplitY z (bucketEmb n i v) = false := hcy (Finset.mem_filter.mp hvS).2
    rw [hyu] at hwf
    cases hwf
  · rw [decide_eq_true_eq]
    have hcy := hpass (.checkY ⟨0, by omega⟩)
    simp only [verifyCertTree, Bool.true_eq_false, ↓reduceIte, dtBind_eval, readNatTree_eval,
      certPairInput, Sum.elim_inr] at hcy
    change DecisionTree.eval (if hcond : iv < n ∧ usVal < n then _ else _) _ = true at hcy
    split_ifs at hcy with hcond
    · simp only [dtBind_eval, dtQuery_eval, DecisionTree.eval_map,
        Sum.elim_inr, Sum.elim_inl, decide_eq_true_eq] at hcy
      exact ⟨bucketEmb n i ⟨usVal, hcond.2⟩,
        Finset.mem_map.mpr ⟨⟨usVal, hcond.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcy.1⟩,
          rfl⟩,
        hcy.2⟩
    · simp only [DecisionTree.eval_leaf] at hcy
      cases hcy

/-- **Completeness of the certificate verifier (`approx-degree.tex:81`)**:
Whenever `pabbarajuPartialFun n hn z = some c`, there exists a certificate description
`K : CertIdx n → Bool` accepted by every local check `verifyCertTree n hn c ck`. -/
theorem verifyCert_complete {n : ℕ} (hn : 2 ≤ n) {c : Bool} {z : BitString (2 * (n * n))}
    (hz : pabbarajuPartialFun n hn z = some c) :
    ∃ K : CertIdx n → Bool,
      ∀ ck : CheckIdx n, (verifyCertTree n hn c ck).eval (certPairInput z K) = true := by
  classical
  obtain ⟨i, S, hScard, hP, hN, hyc⟩ := (pabbarajuPartialFun_eq_some_iff hn).mp hz
  let π := goodPermFamily n hn
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hB_lt : n + 1 < 2 ^ certBitWidth n := lt_two_pow_certBitWidth n
  -- Pick witness `t j ∈ S` achieving `minRank (π i j) S` for `j ≠ i`.
  let tWitness (j : Fin n) : Fin n := (exists_mem_minRank (π i j) hSne).choose
  have htWitness_spec (j : Fin n) :
      tWitness j ∈ S ∧ (π i j (tWitness j)).val + 1 = minRank (π i j) S :=
    (exists_mem_minRank (π i j) hSne).choose_spec
  let lVal (j : Fin n) : ℕ := if j = i then 1 else minRank (π i j) S
  have hl_pos (j : Fin n) : 1 ≤ lVal j := by
    simp only [lVal]; split_ifs
    · exact le_rfl
    · exact minRank_pos _ hSne
  have hl_le (j : Fin n) : lVal j ≤ n := by
    simp only [lVal]; split_ifs
    · omega
    · exact minRank_le _ _
  -- Build the concrete list `Γ` of pairs `(j, q)` (`j < n`, `1 ≤ q ≤ lVal j`).
  let gammaList : List (ℕ × ℕ) :=
    (List.finRange n).flatMap fun j => (List.range (lVal j)).map fun r => (j.val, r + 1)
  have hgamma_len : gammaList.length = ∑ j : Fin n, lVal j := by
    simp only [gammaList, List.length_flatMap, List.length_map, List.length_range]
    rw [Fin.sum_univ_def]
  have hsum_l : ∑ j : Fin n, lVal j ≤ 10 * n + 1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hi1 : lVal i = 1 := by simp [lVal]
    have hrest : ∑ j ∈ Finset.univ.erase i, lVal j =
        ∑ j ∈ Finset.univ.erase i, minRank (π i j) S :=
      Finset.sum_congr rfl fun j hj => by simp [lVal, (Finset.mem_erase.mp hj).1]
    have hbound := goodPermFamily_sum_le hn i hScard
    dsimp only [π] at hrest
    rw [hi1, hrest]
    omega
  have hgamma_le_slots : gammaList.length ≤ gammaSlots n := by
    rw [hgamma_len]; exact hsum_l
  let gPair (s : Fin (gammaSlots n)) : ℕ × ℕ :=
    if h : s.val < gammaList.length then gammaList[s.val]'h else (n, 0)
  -- Pick `uStar ∈ S` with `y_{(i, uStar)} = true` when `c = true`, else `0`.
  let uStar : ℕ :=
    if hc : c = true then
      let hu := of_decide_eq_true (hyc.trans hc)
      (Finset.mem_map.mp hu.choose_spec.1).choose.val
    else 0
  let rPrefix (u : Fin n) : ℕ :=
    #(Finset.univ.filter fun v : Fin n => v.val ≤ u.val ∧ v ∈ S)
  let K : CertIdx n → Bool := fun
    | .iBit b => natToBits (certBitWidth n) i.val b
    | .wBit u => decide (u ∈ S)
    | .rBit u b => natToBits (certBitWidth n) (rPrefix u) b
    | .tBit j b => natToBits (certBitWidth n) (tWitness j).val b
    | .lBit j b => natToBits (certBitWidth n) (lVal j) b
    | .gJBit s b => natToBits (certBitWidth n) (gPair s).1 b
    | .gQBit s b => natToBits (certBitWidth n) (gPair s).2 b
    | .uStarBit b => natToBits (certBitWidth n) uStar b
  -- Basic decoding identities for `K`.
  have hdec_i : bitsToNat (fun b => K (CertIdx.iBit b)) = i.val :=
    bitsToNat_natToBits (by omega)
  have hdec_r (u : Fin n) : bitsToNat (fun b => K (CertIdx.rBit u b)) = rPrefix u := by
    have hle : rPrefix u ≤ n :=
      (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
    exact bitsToNat_natToBits (by omega)
  have hdec_t (j : Fin n) : bitsToNat (fun b => K (CertIdx.tBit j b)) = (tWitness j).val :=
    bitsToNat_natToBits (by have := (tWitness j).isLt; omega)
  have hdec_l (j : Fin n) : bitsToNat (fun b => K (CertIdx.lBit j b)) = lVal j :=
    bitsToNat_natToBits (by have := hl_le j; omega)
  have hgPair_bounds (s : Fin (gammaSlots n)) :
      (gPair s).1 ≤ n ∧ (gPair s).2 ≤ n := by
    simp only [gPair]
    split_ifs with hs
    · have hmem : gammaList[s.val]'hs ∈ gammaList := List.getElem_mem hs
      simp only [gammaList, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
        List.mem_range] at hmem
      obtain ⟨j, r, hr, heq⟩ := hmem
      rw [← heq]
      have := hl_le j
      exact ⟨j.isLt.le, by omega⟩
    · exact ⟨le_rfl, Nat.zero_le n⟩
  have hdec_gJ (s : Fin (gammaSlots n)) : bitsToNat (fun b => K (CertIdx.gJBit s b)) =
    (gPair s).1 :=
    bitsToNat_natToBits (by have := (hgPair_bounds s).1; omega)
  have hdec_gQ (s : Fin (gammaSlots n)) : bitsToNat (fun b => K (CertIdx.gQBit s b)) =
    (gPair s).2 :=
    bitsToNat_natToBits (by have := (hgPair_bounds s).2; omega)
  have huStar_lt : uStar < n := by
    simp only [uStar]
    split_ifs with hc
    · exact (Finset.mem_map.mp (of_decide_eq_true (hyc.trans hc)).choose_spec.1).choose.isLt
    · omega
  have hdec_uStar : bitsToNat (fun b => K (CertIdx.uStarBit b)) = uStar :=
    bitsToNat_natToBits (by omega)
  -- Explicit characterization of `gammaList[s]` and adjacent slots.
  have hgamma_ne : 0 < gammaList.length := by
    rw [hgamma_len]
    have h0 : 1 ≤ lVal ⟨0, by omega⟩ := hl_pos ⟨0, by omega⟩
    have hle : lVal ⟨0, by omega⟩ ≤ ∑ j : Fin n, lVal j :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
    omega
  have hgamma_head : gammaList[0]'hgamma_ne = (0, 1) := by
    have h0 : 0 < lVal ⟨0, by omega⟩ := hl_pos ⟨0, by omega⟩
    have hfin : List.finRange n = ⟨0, by omega⟩ :: (List.finRange n).tail := by
      cases h : List.finRange n with
      | nil =>
        have := congrArg List.length h
        simp at this; omega
      | cons a tl =>
        have ha : a = ⟨0, by omega⟩ := by
          have hget : (List.finRange n)[0]'(by simp; omega) = ⟨0, by omega⟩ := by simp
          simp only [h, List.getElem_cons_zero] at hget
          exact hget
        rw [ha]; rfl
    have hrng : List.range (lVal ⟨0, by omega⟩) = 0 :: (List.range (lVal ⟨0, by omega⟩)).tail := by
      cases h : lVal ⟨0, by omega⟩ with
      | zero => omega
      | succ m => rw [List.range_succ_eq_map]; rfl
    have hcons : ∃ tl, gammaList = (0, 1) :: tl := by
      simp only [gammaList]
      rw [hfin, List.flatMap_cons, hrng, List.map_cons, List.cons_append]
      exact ⟨_, rfl⟩
    obtain ⟨tl, htl⟩ := hcons
    simp [htl]
  -- Helper: adjacent entries of `gammaList` follow lexicographic order, and the last entry is
  -- `(n - 1, lVal (n - 1))`.
  have hgamma_adj :
      (∀ (idx : ℕ) (h1 : idx + 1 < gammaList.length),
        let p := gammaList[idx]'(by omega)
        let q := gammaList[idx + 1]'h1
        ∃ hjp : p.1 < n,
          if p.2 < lVal ⟨p.1, hjp⟩ then q = (p.1, p.2 + 1)
          else p.2 = lVal ⟨p.1, hjp⟩ ∧ q = (p.1 + 1, 1)) ∧
      gammaList[gammaList.length - 1]'(by omega) = (n - 1, lVal ⟨n - 1, by omega⟩) := by
    -- Prove generally for any list `L : List (Fin n)` of consecutive blocks `0, 1, ..., m - 1`!
    have hgen : ∀ (m : ℕ) (hm : m ≤ n),
        let gl : List (ℕ × ℕ) :=
          ((List.finRange n).take m).flatMap fun j =>
            (List.range (lVal j)).map fun r => (j.val, r + 1)
        (∀ (idx : ℕ) (h1 : idx + 1 < gl.length),
          let p := gl[idx]'(by omega)
          let q := gl[idx + 1]'h1
          ∃ hjp : p.1 < n,
            if p.2 < lVal ⟨p.1, hjp⟩ then q = (p.1, p.2 + 1)
            else p.2 = lVal ⟨p.1, hjp⟩ ∧ q = (p.1 + 1, 1)) ∧
        (1 ≤ m → ∃ hne : 0 < gl.length,
          gl[gl.length - 1]'(by omega) = (m - 1, lVal ⟨m - 1, by omega⟩)) := by
      intro m
      induction m with
      | zero =>
        intro _
        refine ⟨fun idx h1 => by simp at h1, fun h => by omega⟩
      | succ m ih =>
        intro hm
        obtain ⟨ih_adj, ih_last⟩ := ih (by omega)
        let jm : Fin n := ⟨m, by omega⟩
        let block : List (ℕ × ℕ) := (List.range (lVal jm)).map fun r => (m, r + 1)
        let glPrev : List (ℕ × ℕ) :=
          ((List.finRange n).take m).flatMap fun j =>
            (List.range (lVal j)).map fun r => (j.val, r + 1)
        have htake : (List.finRange n).take (m + 1) = (List.finRange n).take m ++ [jm] := by
          rw [List.take_succ_eq_append_getElem (by simp; omega)]
          simp [jm]
        have hgl_eq :
            (((List.finRange n).take (m + 1)).flatMap fun j =>
              (List.range (lVal j)).map fun r => (j.val, r + 1)) = glPrev ++ block := by
          rw [htake, List.flatMap_append, List.flatMap_singleton]
        have hblock_len : block.length = lVal jm := by simp [block]
        have hblock_ne : 0 < block.length := by rw [hblock_len]; exact hl_pos jm
        have hblock_get : ∀ (t : ℕ) (ht : t < block.length), block[t]'ht = (m, t + 1) := by
          intro t ht; simp [block]
        have hcomb :
            (∀ (idx : ℕ) (h1 : idx + 1 < (glPrev ++ block).length),
              let p := (glPrev ++ block)[idx]'(by omega)
              let q := (glPrev ++ block)[idx + 1]'h1
              ∃ hjp : p.1 < n,
                if p.2 < lVal ⟨p.1, hjp⟩ then q = (p.1, p.2 + 1)
                else p.2 = lVal ⟨p.1, hjp⟩ ∧ q = (p.1 + 1, 1)) ∧
            (1 ≤ m + 1 → ∃ hne : 0 < (glPrev ++ block).length,
              (glPrev ++ block)[(glPrev ++ block).length - 1]'(by omega) =
                (m + 1 - 1, lVal ⟨m + 1 - 1, by omega⟩)) := by
          refine ⟨?_, fun _ => ?_⟩
          · intro idx h1
            rw [List.length_append] at h1
            by_cases hlt : idx + 1 < glPrev.length
            · have h_p : (glPrev ++ block)[idx]'(by rw [List.length_append]; omega) =
                  glPrev[idx]'(by omega) := List.getElem_append_left (by omega)
              have h_q : (glPrev ++ block)[idx + 1]'(by rw [List.length_append]; omega) =
                  glPrev[idx + 1]'hlt := List.getElem_append_left hlt
              dsimp only
              rw [h_p, h_q]
              exact ih_adj idx hlt
            · by_cases heq : idx + 1 = glPrev.length
              · have hm1 : 1 ≤ m := by
                  by_contra h0
                  have hm0 : m = 0 := by omega
                  subst hm0
                  simp [glPrev] at heq
                obtain ⟨hprev_ne, hprev_last⟩ := ih_last hm1
                have h_p : (glPrev ++ block)[idx]'(by rw [List.length_append]; omega) =
                    glPrev[glPrev.length - 1]'(by omega) := by
                  rw [List.getElem_append_left (by omega)]
                  congr 1; omega
                have h_q : (glPrev ++ block)[idx + 1]'(by rw [List.length_append]; omega) =
                    block[0]'hblock_ne := by
                  rw [List.getElem_append_right (by omega)]
                  congr 1; omega
                dsimp only
                rw [h_p, h_q, hprev_last, hblock_get 0 hblock_ne]
                refine ⟨by omega, ?_⟩
                dsimp only
                simp only [lt_self_iff_false, ↓reduceIte]
                exact ⟨trivial, Prod.ext (by omega) rfl⟩
              · have hge : glPrev.length ≤ idx := by omega
                have h_p : (glPrev ++ block)[idx]'(by rw [List.length_append]; omega) =
                    block[idx - glPrev.length]'(by omega) := List.getElem_append_right hge
                have h_q : (glPrev ++ block)[idx + 1]'(by rw [List.length_append]; omega) =
                    block[idx + 1 - glPrev.length]'(by omega) :=
                      List.getElem_append_right (by omega)
                dsimp only
                rw [h_p, h_q, hblock_get _ (by omega), hblock_get _ (by omega)]
                refine ⟨by omega, ?_⟩
                dsimp only
                have hlt_l : idx - glPrev.length + 1 < lVal ⟨m, by omega⟩ := by
                  change idx - glPrev.length + 1 < lVal jm
                  omega
                simp only [hlt_l, ↓reduceIte]
                exact Prod.ext rfl (by omega)
          · refine ⟨by rw [List.length_append]; omega, ?_⟩
            have hlast_eq : (glPrev ++ block)[(glPrev ++ block).length -
              1]'(by rw [List.length_append]; omega) =
                block[block.length - 1]'(by omega) := by
              rw [List.getElem_append_right (by rw [List.length_append]; omega)]
              congr 1; rw [List.length_append]; omega
            rw [hlast_eq, hblock_get _ (by omega), hblock_len]
            have hfin : (⟨m + 1 - 1, by omega⟩ : Fin n) = jm := Fin.ext (Nat.add_sub_cancel m 1)
            rw [hfin]
            have hpos : 1 ≤ lVal jm := hl_pos jm
            exact Prod.ext (by omega) (by omega)
        dsimp only
        simpa only [hgl_eq] using hcomb
    obtain ⟨hadj, hlast⟩ := hgen n le_rfl
    have htake_all : (List.finRange n).take n = List.finRange n := by simp
    simp only [htake_all] at hadj hlast
    obtain ⟨_, hlast_eq⟩ := hlast (by omega)
    exact ⟨hadj, hlast_eq⟩
  -- Now verify every single check `ck : CheckIdx n`!
  refine ⟨K, fun ck => ?_⟩
  cases ck with
  | checkI =>
    simp [verifyCertTree, readNatTree_eval, certPairInput, hdec_i, i.isLt]
  | checkX u =>
    simp only [verifyCertTree, dtBind_eval, readNatTree_eval, certPairInput, Sum.elim_inr,
      hdec_i, i.isLt, ↓reduceDIte, dtQuery_eval, DecisionTree.eval_map, Sum.elim_inl,
      decide_eq_true_eq]
    change partialSplitX z (bucketEmb n i u) = decide (u ∈ S)
    by_cases hu : u ∈ S
    · simp [hu, hP _ (Finset.mem_map.mpr ⟨u, hu, rfl⟩)]
    · have hmem : bucketEmb n i u ∈ pabbarajuNegSet n π i S :=
        Finset.mem_union_left _ (Finset.mem_map.mpr ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
          hu⟩, rfl⟩)
      simp [hu, hN _ hmem]
  | checkR u =>
    simp only [verifyCertTree]
    by_cases hu0 : u.val = 0
    · simp only [hu0, ↓reduceDIte, dtBind_eval, readNatTree_eval, certPairInput, Sum.elim_inr,
        hdec_r, DecisionTree.eval_map, dtQuery_eval, decide_eq_true_eq]
      have hfilt : (Finset.univ.filter fun v : Fin n => v.val ≤ u.val ∧ v ∈ S) =
          if u ∈ S then {u} else ∅ := by
        ext v
        split_ifs with hus
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun ⟨hv, _⟩ => Fin.ext (by omega), fun h => h.symm ▸ ⟨le_rfl, hus⟩⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
            not_and]
          intro hv
          have heq : v = u := Fin.ext (by omega)
          rwa [heq]
      dsimp only [rPrefix, K]
      rw [hfilt]
      by_cases hus : u ∈ S <;> simp [hus]
    · simp only [hu0, ↓reduceDIte, dtBind_eval, readNatTree_eval, certPairInput, Sum.elim_inr,
        hdec_r, DecisionTree.eval_map, dtQuery_eval, decide_eq_true_eq]
      dsimp only [rPrefix]
      by_cases hus : u ∈ S
      · have heq : (Finset.univ.filter fun v : Fin n => v.val ≤ u.val ∧ v ∈ S) =
            insert u (Finset.univ.filter fun v : Fin n => v.val ≤ u.val - 1 ∧ v ∈ S) := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · rintro ⟨hle, hvS⟩
            rcases Nat.eq_or_lt_of_le hle with he | hlt
            · left; exact Fin.ext he
            · right; exact ⟨by omega, hvS⟩
          · rintro (rfl | ⟨hle, hvS⟩)
            · exact ⟨le_rfl, hus⟩
            · exact ⟨by omega, hvS⟩
        have hnot : u ∉ Finset.univ.filter (fun v : Fin n => v.val ≤ u.val - 1 ∧ v ∈ S) := by
          simp; omega
        have hkw : K (CertIdx.wBit u) = true := decide_eq_true hus
        rw [heq, Finset.card_insert_of_notMem hnot, hkw]
        simp
      · have heq : (Finset.univ.filter fun v : Fin n => v.val ≤ u.val ∧ v ∈ S) =
            Finset.univ.filter fun v : Fin n => v.val ≤ u.val - 1 ∧ v ∈ S := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hle, hvS⟩
            have hne : v.val ≠ u.val := fun he => hus ((Fin.ext he : v = u) ▸ hvS)
            exact ⟨by omega, hvS⟩
          · rintro ⟨hle, hvS⟩; exact ⟨by omega, hvS⟩
        have hkw : K (CertIdx.wBit u) = false := decide_eq_false hus
        rw [heq, hkw]
        simp
  | checkRTotal =>
    simp only [verifyCertTree, DecisionTree.eval_map, readNatTree_eval, certPairInput, Sum.elim_inr,
      hdec_r, decide_eq_true_eq]
    have hSeq : (Finset.univ.filter fun v : Fin n => v.val ≤ n - 1 ∧ v ∈ S) = S := by
      ext v; simp; omega
    dsimp only [rPrefix]
    rw [hSeq, hScard]
  | checkTL j =>
    simp only [verifyCertTree, dtBind_eval, readNatTree_eval, certPairInput, Sum.elim_inr,
      hdec_i, hdec_t, hdec_l, i.isLt, ↓reduceDIte]
    by_cases hji : i.val = j.val
    · have hjeq : j = i := Fin.ext hji.symm
      simp [hji, lVal, hjeq]
    · have hne : j ≠ i := fun h => hji (congrArg Fin.val h).symm
      simp only [hji, ↓reduceDIte, (tWitness j).isLt, DecisionTree.eval_map, dtQuery_eval,
        Sum.elim_inr, decide_eq_true_eq, Fin.eta]
      refine ⟨?_, ?_⟩
      · change decide (tWitness j ∈ S) = true
        exact decide_eq_true (htWitness_spec j).1
      · simp [lVal, hne, π, (htWitness_spec j).2]
  | checkGamma0 =>
    simp only [verifyCertTree, dtBind_eval, readNatTree_eval, certPairInput, Sum.elim_inr,
      hdec_gJ, hdec_gQ, DecisionTree.eval_map, decide_eq_true_eq]
    simp [gPair, hgamma_ne, hgamma_head]
  | checkGammaStep s =>
    simp only [verifyCertTree, dtBind_eval, readNatTree_eval, certPairInput, Sum.elim_inr,
      hdec_gJ, hdec_gQ]
    let s0 : Fin (gammaSlots n) := ⟨s.val, by simp only [gammaSlots]; omega⟩
    let s1 : Fin (gammaSlots n) := ⟨s.val + 1, by simp only [gammaSlots]; omega⟩
    by_cases hs1 : s.val + 1 < gammaList.length
    · have hs0 : s.val < gammaList.length := by omega
      have hp : gPair s0 = gammaList[s.val]'hs0 := by simp [gPair, s0, hs0]
      have hq : gPair s1 = gammaList[s.val + 1]'hs1 := by simp [gPair, s1, hs1]
      obtain ⟨hjp, hrel⟩ := hgamma_adj.1 s.val hs1
      have hp1 : (gPair s0).1 = (gammaList[s.val]'hs0).1 := congrArg Prod.fst hp
      have hp2 : (gPair s0).2 = (gammaList[s.val]'hs0).2 := congrArg Prod.snd hp
      have hq1 : (gPair s1).1 = (gammaList[s.val + 1]'hs1).1 := congrArg Prod.fst hq
      have hq2 : (gPair s1).2 = (gammaList[s.val + 1]'hs1).2 := congrArg Prod.snd hq
      have hlt_n : (gPair s0).1 < n := by rw [hp1]; exact hjp
      change DecisionTree.eval (if hjs : (gPair s0).1 < n then _ else _) _ = true
      simp only [hlt_n, ↓reduceDIte, DecisionTree.eval_map, readNatTree_eval, Sum.elim_inr, hdec_l]
      have hfin_eq : (⟨(gPair s0).1, hlt_n⟩ : Fin n) = ⟨(gammaList[s.val]'hs0).1, hjp⟩ :=
        Fin.ext hp1
      rw [hfin_eq, hp1, hp2, hq1, hq2]
      split_ifs at hrel with hlt
      · simp [hlt, hrel]
      · simp [hrel.1, hrel.2]
    · by_cases hs0 : s.val < gammaList.length
      · have hlast_idx : s.val = gammaList.length - 1 := by omega
        have hp : gPair s0 = (n - 1, lVal ⟨n - 1, by omega⟩) := by
          simp only [gPair, s0, hs0, ↓reduceDIte]
          have : gammaList[s.val]'hs0 = gammaList[gammaList.length - 1]'(by omega) := by congr 1
          rw [this, hgamma_adj.2]
        have hq : gPair s1 = (n, 0) := by simp [gPair, s1, hs1]
        have hp1 : (gPair s0).1 = n - 1 := congrArg Prod.fst hp
        have hp2 : (gPair s0).2 = lVal ⟨n - 1, by omega⟩ := congrArg Prod.snd hp
        have hq1 : (gPair s1).1 = n := congrArg Prod.fst hq
        have hq2 : (gPair s1).2 = 0 := congrArg Prod.snd hq
        have hlt_n : (gPair s0).1 < n := by rw [hp1]; omega
        change DecisionTree.eval (if hjs : (gPair s0).1 < n then _ else _) _ = true
        simp only [hlt_n, ↓reduceDIte, DecisionTree.eval_map, readNatTree_eval, Sum.elim_inr,
          hdec_l]
        have hfin_eq : (⟨(gPair s0).1, hlt_n⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext hp1
        rw [hfin_eq, hp1, hp2, hq1, hq2]
        simp only [lt_self_iff_false, ↓reduceIte, decide_eq_true_eq]
        exact ⟨trivial, by omega, fun h => by omega⟩
      · have hp1 : (gPair s0).1 = n := by simp [gPair, s0, hs0]
        have hq1 : (gPair s1).1 = n := by simp [gPair, s1, hs1]
        have hnlt : ¬ (gPair s0).1 < n := by rw [hp1]; omega
        change DecisionTree.eval (if hjs : (gPair s0).1 < n then _ else _) _ = true
        simp only [hnlt, ↓reduceDIte, DecisionTree.eval_leaf, decide_eq_true_eq]
        exact ⟨hp1, hq1⟩
  | checkGammaEnd =>
    simp only [verifyCertTree, dtBind_eval, readNatTree_eval, certPairInput, Sum.elim_inr,
      hdec_gJ, hdec_gQ]
    let slast : Fin (gammaSlots n) := ⟨10 * n, by simp [gammaSlots]⟩
    by_cases hfull : 10 * n < gammaList.length
    · have heq_len : 10 * n = gammaList.length - 1 := by
        have := hgamma_le_slots
        simp only [gammaSlots] at this
        omega
      have hp : gPair slast = (n - 1, lVal ⟨n - 1, by omega⟩) := by
        simp only [gPair, slast, hfull, ↓reduceDIte]
        have : gammaList[10 * n]'hfull = gammaList[gammaList.length - 1]'(by omega) := by congr 1
        rw [this, hgamma_adj.2]
      have hp1 : (gPair slast).1 = n - 1 := congrArg Prod.fst hp
      have hp2 : (gPair slast).2 = lVal ⟨n - 1, by omega⟩ := congrArg Prod.snd hp
      have hlt_n : (gPair slast).1 < n := by rw [hp1]; omega
      change DecisionTree.eval (if hjl : (gPair slast).1 < n then _ else _) _ = true
      simp only [hlt_n, ↓reduceDIte, DecisionTree.eval_map, readNatTree_eval, Sum.elim_inr, hdec_l]
      have hfin_eq : (⟨(gPair slast).1, hlt_n⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext hp1
      rw [hfin_eq, hp1, hp2]
      simp
    · have hp1 : (gPair slast).1 = n := by simp [gPair, slast, hfull]
      have hnlt : ¬ (gPair slast).1 < n := by rw [hp1]; omega
      change DecisionTree.eval (if hjl : (gPair slast).1 < n then _ else _) _ = true
      simp only [hnlt, ↓reduceDIte, DecisionTree.eval_leaf, decide_eq_true_eq]
      exact hp1
  | checkGammaNeg s =>
    simp only [verifyCertTree, dtBind_eval, readNatTree_eval, certPairInput, Sum.elim_inr,
      hdec_i, hdec_gJ, hdec_gQ]
    split_ifs with hcond
    · simp only [DecisionTree.eval_map, dtQuery_eval, Sum.elim_inl, decide_eq_true_eq]
      have hs : s.val < gammaList.length := by
        by_contra hge
        have : (gPair s).1 = n := by simp [gPair, hge]
        omega
      have hmem : gPair s ∈ gammaList := by
        simp only [gPair, hs, ↓reduceDIte]
        exact List.getElem_mem hs
      simp only [gammaList, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
        List.mem_range] at hmem
      obtain ⟨j, r, hr, heq⟩ := hmem
      have hj_eq : (⟨(gPair s).1, hcond.2.1⟩ : Fin n) = j := Fin.ext (congrArg Prod.fst heq).symm
      have hq_eq : (gPair s).2 = r + 1 := (congrArg Prod.snd heq).symm
      have hji : j ≠ i := fun h =>
        hcond.2.2.1 (by have h1 := congrArg Prod.fst heq; dsimp only at h1; rw [← h1, h])
      have hrl : r < minRank (π i j) S := by simpa [lVal, hji] using hr
      let y : Fin n := (π j i).symm ⟨(gPair s).2 - 1, by omega⟩
      have hy_val : (π j i y).val = r := by
        simp only [y, Equiv.apply_symm_apply, hq_eq, Nat.add_sub_cancel]
      have hv_mem : bucketEmb n j y ∈ pabbarajuNegSet n π i S := by
        refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩,
            Finset.mem_map.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, by omega⟩, rfl⟩⟩)
      have hnv := hN _ hv_mem
      have hrew : bucketEmb n ⟨(gPair s).1, hcond.2.1⟩
          ((π ⟨(gPair s).1, hcond.2.1⟩ ⟨i.val, hcond.1⟩).symm ⟨(gPair s).2 - 1, by omega⟩) =
          bucketEmb n j y := by
        simp only [hj_eq, y]
      change partialSplitX z _ = false
      rw [hrew]
      exact hnv
    · rfl
  | checkY u =>
    simp only [verifyCertTree]
    cases c
    · simp only [↓reduceIte, dtBind_eval, readNatTree_eval, certPairInput, Sum.elim_inr,
        hdec_i, i.isLt, ↓reduceDIte, dtQuery_eval, DecisionTree.eval_map, Sum.elim_inl,
        decide_eq_true_eq]
      intro huS
      have hno : ¬ ∃ v ∈ pabbarajuPosSet n i S, partialSplitY z v = true :=
        of_decide_eq_false hyc
      rw [← Bool.not_eq_true]
      intro hyt
      have huS' : u ∈ S := of_decide_eq_true huS
      exact hno ⟨bucketEmb n i u, Finset.mem_map.mpr ⟨u, huS', rfl⟩, hyt⟩
    · simp only [Bool.true_eq_false, ↓reduceIte, dtBind_eval, readNatTree_eval, certPairInput,
        Sum.elim_inr, hdec_i, hdec_uStar, i.isLt, huStar_lt, and_self, ↓reduceDIte, dtQuery_eval,
        DecisionTree.eval_map, Sum.elim_inl, decide_eq_true_eq]
      have hu := of_decide_eq_true hyc
      have hmap := Finset.mem_map.mp hu.choose_spec.1
      have hus_eq : (⟨uStar, huStar_lt⟩ : Fin n) = hmap.choose := by
        apply Fin.ext; simp [uStar]
      rw [hus_eq]
      refine ⟨decide_eq_true hmap.choose_spec.1, ?_⟩
      change partialSplitY z (bucketEmb n i hmap.choose) = true
      rw [hmap.choose_spec.2]
      exact hu.choose_spec.2

end CertVerifier

end Papers.arxiv_2608_02533

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Longcheng Li, Qian Li, Xingjian Li, Qipeng
   Liu, "Impossibility of Perfectly Complete Many-Round Key Agreement in the QROM",
   arXiv:2608.03824, https://arxiv.org/abs/2608.03824. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Computability.DecisionTree.Basic
public import Papers.arxiv_2608_03824.QuantumModel
import CslibFrontier.Computability.DecisionTree.Composition
import Mathlib.Data.Finset.Dedup
import Papers.arxiv_2608_03824.BooleanAnalysis
import Papers.arxiv_2608_03824.Separator

/-!
# Impossibility of Perfectly Complete Many-Round QCCC Key Agreement in the QROM

Formalizes Section 3.2 (`lem:disjoint-keys`), Section 3.3 (`cor:few-keys`), Section 3.5, and
Theorem 3.1 / Theorem 1.1 (`thm:main`, `thm:informal`) of "Impossibility of Perfectly Complete
Many-Round Key Agreement in the QROM" (`arXiv:2608.03824`), together with a concrete
non-degenerate QCCC key-agreement protocol witness.

## Main definitions

* `Papers.arxiv_2608_03824.QCCCProtocol.keyPoly`: the key polynomial
  `C_{t, k} = A_{t, k} B_{t, k}`.
* `Papers.arxiv_2608_03824.QCCCProtocol.degreeBound`: `d = min(2(q_A + q_B), N)`.
* `Papers.arxiv_2608_03824.QCCCProtocol.candidateKeys`: `K_t = {k | C_{t, k} ≠ 0}`.
* `Papers.arxiv_2608_03824.Eavesdropper`: passive deterministic classical-query eavesdropper
  `T → Cslib.DecisionTree ι K`.

## Main results

* `Papers.arxiv_2608_03824.QCCCProtocol.disjoint_key_supports` and
  `Papers.arxiv_2608_03824.QCCCProtocol.existsUnique_keyPoly_ne_zero`: Lemma 3.3
  (`lem:disjoint-keys`).
* `Papers.arxiv_2608_03824.QCCCProtocol.card_candidateKeys_le_two_pow`: Lemma 3.4
  (`cor:few-keys`).
* `Papers.arxiv_2608_03824.impossibility_perfect_qccc_key_agreement` and
  `Papers.arxiv_2608_03824.impossibility_perfect_qccc_key_agreement_qrom`: Theorem 3.1
  (`thm:main`) and Theorem 1.1 (`thm:informal`), establishing a universal-constant
  `16 d^5 ≤ 512 (q_A + q_B)^5` classical-query eavesdropper recovering the shared key with
  certainty.
* `Papers.arxiv_2608_03824.exists_perfectlyComplete_qccc_protocol`: non-degenerate intended-domain
  witness showing the hypotheses of Theorem 3.1 / 1.1 are jointly satisfiable (`N = 4`, `q_A = q_B =
  1`, oracle-dependent shared key).
-/

public section

namespace Papers.arxiv_2608_03824

open Finset Matrix Cslib Cslib.BitString Cslib.DecisionTree Cslib.Quantum
open scoped Kronecker ComplexOrder

/-! ### Passive classical-query eavesdroppers -/

/-- A passive classical-query eavesdropper observes the complete public transcript `t : T` and
then runs an adaptive deterministic decision tree (`Cslib.DecisionTree ι K`) querying bits of the
Boolean oracle `H_z : ι → Bool` and outputting a guessed key in `K`. -/
abbrev Eavesdropper (ι T K : Type*) := T → DecisionTree ι K

namespace QCCCProtocol

variable {ι : Type} [Fintype ι] [DecidableEq ι] (P : QCCCProtocol ι)

/-- The degree bound `d = min {2(q_A + q_B), N}` from Theorem 3.1 (`thm:main`). -/
def degreeBound : ℕ := min (2 * (P.qA + P.qB)) (Fintype.card ι)

/-- The key polynomial `C_{t, k}(z) = A_{t, k}(z) * B_{t, k}(z)`. -/
noncomputable def keyPoly (t : P.Transcript) (k : P.Key) (z : ι → Bool) : ℝ :=
  P.aliceFactor t k z * P.bobFactor t k z

/-- The conditional probability `Pr[K_A = K_B = k | T = t, z]`. -/
noncomputable def condAgreeProb (z : ι → Bool) (t : P.Transcript) (k : P.Key) : ℝ :=
  P.jointProb z t k k / P.transcriptProb z t

/-- The set `K_t = {k : C_{t, k} ≢ 0}` of candidate keys compatible with transcript `t`. -/
noncomputable def candidateKeys (t : P.Transcript) : Finset P.Key := by
  classical
  exact Finset.univ.filter fun k ↦ P.keyPoly t k ≠ 0

/-- The unconditioned recovery probability `Pr[K_A = K_B = K_E]` of a passive eavesdropper `E`. -/
noncomputable def eavesdropperSuccessProb (E : Eavesdropper ι P.Transcript P.Key) : ℝ :=
  (1 / (2 ^ Fintype.card ι : ℝ)) *
    ∑ z : ι → Bool, ∑ t : P.Transcript, P.jointProb z t ((E t).eval z) ((E t).eval z)

/-- Membership characterization of `candidateKeys`. -/
@[simp]
theorem mem_candidateKeys {t : P.Transcript} {k : P.Key} :
    k ∈ P.candidateKeys t ↔ P.keyPoly t k ≠ 0 := by
  classical
  simp [candidateKeys]

/-- `C_{t, k}(z) ≥ 0` on the Boolean cube. -/
theorem keyPoly_nonneg (t : P.Transcript) (k : P.Key) (z : ι → Bool) :
    0 ≤ P.keyPoly t k z :=
  mul_nonneg (P.aliceFactor_nonneg t k z) (P.bobFactor_nonneg t k z)

/-- `C_{t, k}(z) = Pr[T = t, K_A = k, K_B = k | z]`. -/
theorem keyPoly_eq_jointProb_diag (t : P.Transcript) (k : P.Key) (z : ι → Bool) :
    P.keyPoly t k z = P.jointProb z t k k :=
  (P.jointProb_eq_mul z t k k).symm

/-- `deg(C_{t, k}) ≤ d = min(2(q_A + q_B), N)`. -/
theorem totalDegree_keyPoly_le (t : P.Transcript) (k : P.Key) :
    totalDegree (P.keyPoly t k) ≤ P.degreeBound := by
  refine le_min ?_ (totalDegree_le_card _)
  have hA : P.aliceFactor t k ∈ lowDegree ℝ ι (2 * P.qA) :=
    totalDegree_le_iff_mem_lowDegree.mp (P.totalDegree_aliceFactor_le t k)
  have hB : P.bobFactor t k ∈ lowDegree ℝ ι (2 * P.qB) :=
    totalDegree_le_iff_mem_lowDegree.mp (P.totalDegree_bobFactor_le t k)
  have hmul : P.keyPoly t k ∈ lowDegree ℝ ι (2 * P.qA + 2 * P.qB) :=
    mul_mem_lowDegree hA hB
  have hdeg : 2 * P.qA + 2 * P.qB = 2 * (P.qA + P.qB) := by ring
  rw [hdeg] at hmul
  exact totalDegree_le_of_mem_lowDegree hmul

/-- Every valid protocol has a nonempty key alphabet (since branch probabilities sum to `1`). -/
theorem nonempty_key : Nonempty P.Key := by
  by_contra h
  have hEmpty : IsEmpty P.Key := not_nonempty_iff.mp h
  have hsum := P.sum_jointProb_eq_one (fun _ ↦ false)
  simp at hsum

/-! ### Perfect completeness and disjoint key supports (`lem:disjoint-keys`) -/

/-- Under perfect completeness, all cross-key products `A_{t, a}(z) B_{t, b}(z)` for `a ≠ b`
vanish pointwise on the Boolean cube (`eq:cross-zero`). -/
theorem cross_factor_eq_zero (hperf : P.IsPerfectlyComplete)
    (z : ι → Bool) (t : P.Transcript) {a b : P.Key} (hab : a ≠ b) :
    P.aliceFactor t a z * P.bobFactor t b z = 0 := by
  rw [← P.jointProb_eq_mul]
  exact P.jointProb_eq_zero_of_isPerfectlyComplete_ne hperf z t hab

/-- **Lemma 3.3 (`lem:disjoint-keys`, part 1)**: for every transcript `t`, distinct keys `k ≠ l`,
and oracle `z`, `C_{t, k}(z) * C_{t, l}(z) = 0`. -/
theorem disjoint_key_supports (hperf : P.IsPerfectlyComplete)
    (t : P.Transcript) {k l : P.Key} (hkl : k ≠ l) (z : ι → Bool) :
    P.keyPoly t k z * P.keyPoly t l z = 0 := by
  calc
    P.keyPoly t k z * P.keyPoly t l z
        = (P.aliceFactor t k z * P.bobFactor t l z) *
            (P.aliceFactor t l z * P.bobFactor t k z) := by
          simp only [keyPoly]; ring
    _ = 0 * 0 := by
          rw [P.cross_factor_eq_zero hperf z t hkl, P.cross_factor_eq_zero hperf z t hkl.symm]
    _ = 0 := mul_zero 0

/-- Under perfect completeness, `Pr[T = t | z] = ∑_k C_{t, k}(z)` (`eq:transcript-sum`). -/
theorem transcriptProb_eq_sum_keyPoly (hperf : P.IsPerfectlyComplete)
    (z : ι → Bool) (t : P.Transcript) :
    P.transcriptProb z t = ∑ k : P.Key, P.keyPoly t k z := by
  rw [P.transcriptProb_eq_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_eq_single a]
  · exact (P.keyPoly_eq_jointProb_diag t a z).symm
  · intro b _ hba
    rw [P.jointProb_eq_mul]
    exact P.cross_factor_eq_zero hperf z t hba.symm
  · intro h
    exact absurd (Finset.mem_univ a) h

/-- **Lemma 3.3 (`lem:disjoint-keys`, part 2)**: whenever `Pr[T = t | z] > 0`, there is a unique
key `k` with `C_{t, k}(z) ≠ 0`, and both honest parties output that key with conditional
probability `1`. -/
theorem existsUnique_keyPoly_ne_zero (hperf : P.IsPerfectlyComplete)
    {z : ι → Bool} {t : P.Transcript} (ht : 0 < P.transcriptProb z t) :
    ∃! k : P.Key, P.keyPoly t k z ≠ 0 ∧ P.condAgreeProb z t k = 1 := by
  have hsum : ∑ k : P.Key, P.keyPoly t k z = P.transcriptProb z t :=
    (P.transcriptProb_eq_sum_keyPoly hperf z t).symm
  have hex : ∃ k : P.Key, P.keyPoly t k z ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : ∑ k : P.Key, P.keyPoly t k z = 0 := Finset.sum_eq_zero fun k _ ↦ hall k
    linarith
  obtain ⟨k, hk⟩ := hex
  have hother (l : P.Key) (hlk : l ≠ k) : P.keyPoly t l z = 0 :=
    (mul_eq_zero.mp (P.disjoint_key_supports hperf t hlk z)).resolve_right hk
  have hkeq : P.keyPoly t k z = P.transcriptProb z t := by
    rw [← hsum]
    exact (Finset.sum_eq_single k (fun l _ hlk ↦ hother l hlk)
      (fun h ↦ absurd (Finset.mem_univ k) h)).symm
  have hcond : P.condAgreeProb z t k = 1 := by
    rw [condAgreeProb, ← P.keyPoly_eq_jointProb_diag, hkeq, div_self ht.ne']
  refine ⟨k, ⟨hk, hcond⟩, ?_⟩
  intro l ⟨hl, _⟩
  by_contra hlk
  exact hl (hother l hlk)

/-- Under perfect completeness and `Pr[T = t | z] > 0`, `Pr[K_A = K_B = k | T = t, z] = 1` if and
only if `C_{t, k}(z) ≠ 0`. -/
theorem condAgreeProb_eq_one_iff (hperf : P.IsPerfectlyComplete)
    {z : ι → Bool} {t : P.Transcript} (ht : 0 < P.transcriptProb z t) (k : P.Key) :
    P.condAgreeProb z t k = 1 ↔ P.keyPoly t k z ≠ 0 := by
  obtain ⟨k₀, ⟨hk₀ne, hk₀1⟩, huniq⟩ := P.existsUnique_keyPoly_ne_zero hperf ht
  constructor
  · intro h1
    by_contra h0
    rw [condAgreeProb, ← P.keyPoly_eq_jointProb_diag, h0, zero_div] at h1
    norm_num at h1
  · intro hne
    have hother : k = k₀ := by
      by_contra hne0
      exact mul_ne_zero hne hk₀ne (P.disjoint_key_supports hperf t hne0 z)
    rw [hother]
    exact hk₀1

/-! ### Few candidate keys (`cor:few-keys`) -/

/-- **Lemma 3.4 (`cor:few-keys`, Few candidate keys)**: for every transcript `t`, the candidate
key set `K_t = {k | C_{t, k} ≢ 0}` has cardinality at most `2 ^ d`. -/
theorem card_candidateKeys_le_two_pow (hperf : P.IsPerfectlyComplete) (t : P.Transcript) :
    (P.candidateKeys t).card ≤ 2 ^ P.degreeBound := by
  classical
  let d := P.degreeBound
  let N := Fintype.card ι
  have hdN : d ≤ N := min_le_right _ _
  have hdisj : (P.candidateKeys t : Set P.Key).PairwiseDisjoint
      (fun k ↦ boolSupport (P.keyPoly t k)) := by
    intro k _ l _ hkl
    exact disjoint_boolSupport_of_mul_eq_zero (P.disjoint_key_supports hperf t hkl)
  have hlower : (P.candidateKeys t).card * 2 ^ (N - d) ≤
      ((P.candidateKeys t).biUnion fun k ↦ boolSupport (P.keyPoly t k)).card := by
    rw [Finset.card_biUnion hdisj]
    calc
      (P.candidateKeys t).card * 2 ^ (N - d)
          = ∑ _k ∈ P.candidateKeys t, 2 ^ (N - d) := by simp
      _ ≤ ∑ k ∈ P.candidateKeys t, (boolSupport (P.keyPoly t k)).card := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            rw [mem_candidateKeys] at hk
            exact card_boolSupport_ge_two_pow_sub_degree hk (P.totalDegree_keyPoly_le t k)
  have hupper : ((P.candidateKeys t).biUnion fun k ↦ boolSupport (P.keyPoly t k)).card ≤
      2 ^ d * 2 ^ (N - d) := by
    calc
      ((P.candidateKeys t).biUnion fun k ↦ boolSupport (P.keyPoly t k)).card
          ≤ (Finset.univ : Finset (ι → Bool)).card := Finset.card_le_univ _
      _ = 2 ^ N := by rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool]
      _ = 2 ^ (d + (N - d)) := by rw [Nat.add_sub_of_le hdN]
      _ = 2 ^ d * 2 ^ (N - d) := Nat.pow_add 2 d (N - d)
  exact Nat.le_of_mul_le_mul_right (hlower.trans hupper) (Nat.two_pow_pos (N - d))

end QCCCProtocol

/-! ### Balanced binary search via the disjoint-support separator -/

/-- Balanced binary search over a duplicate-free candidate list `L` of length at most `2 ^ m`,
using the disjoint-support separator (`exists_disjoint_support_separator`) at each level. -/
private theorem exists_binary_search_tree {ι K : Type*} [Finite ι]
    (d : ℕ) (k₀ : K) {f : K → (ι → Bool) → ℝ}
    (hdeg : ∀ k, totalDegree (f k) ≤ d)
    (hnonneg : ∀ k z, 0 ≤ f k z)
    (hdisj : ∀ k l, k ≠ l → ∀ z, f k z * f l z = 0) :
    ∀ m : ℕ, ∀ L : List K, L.Nodup → L.length ≤ 2 ^ m →
      ∃ T : DecisionTree ι K,
        T.depth ≤ m * (16 * d ^ 4) ∧
        ∀ z : ι → Bool, ∀ k ∈ L, f k z ≠ 0 → T.eval z = k := by
  classical
  intro m
  induction m with
  | zero =>
    intro L _ hlen
    cases L with
    | nil =>
      exact ⟨.leaf k₀, Nat.zero_le _, fun _ _ hk _ ↦ nomatch hk⟩
    | cons k₁ rest =>
      cases rest with
      | nil =>
        refine ⟨.leaf k₁, Nat.zero_le _, fun _ k hk _ ↦ ?_⟩
        simp only [List.mem_singleton] at hk
        exact hk.symm
      | cons _ _ =>
        simp at hlen
  | succ m ih =>
    intro L hnodup hlen
    let mid : ℕ := L.length / 2
    let L₁ : List K := L.take mid
    let L₂ : List K := L.drop mid
    have hsplit : L₁ ++ L₂ = L := List.take_append_drop mid L
    have hnodup_app : (L₁ ++ L₂).Nodup := hsplit.symm ▸ hnodup
    have hnodup₁ : L₁.Nodup := (List.nodup_append.mp hnodup_app).1
    have hnodup₂ : L₂.Nodup := (List.nodup_append.mp hnodup_app).2.1
    have hdisjL : ∀ k₁ ∈ L₁, ∀ k₂ ∈ L₂, k₁ ≠ k₂ := (List.nodup_append.mp hnodup_app).2.2
    have hlen₁ : L₁.length ≤ 2 ^ m := by
      rw [List.length_take]
      have : L.length ≤ 2 ^ m + 2 ^ m := by simpa [Nat.pow_succ, Nat.mul_two] using hlen
      omega
    have hlen₂ : L₂.length ≤ 2 ^ m := by
      rw [List.length_drop]
      have : L.length ≤ 2 ^ m + 2 ^ m := by simpa [Nat.pow_succ, Nat.mul_two] using hlen
      omega
    let P : (ι → Bool) → ℝ := ∑ k ∈ L₁.toFinset, f k
    let Q : (ι → Bool) → ℝ := ∑ k ∈ L₂.toFinset, f k
    have hP_eval (z : ι → Bool) : P z = ∑ k ∈ L₁.toFinset, f k z := by
      simp [P]
    have hQ_eval (z : ι → Bool) : Q z = ∑ k ∈ L₂.toFinset, f k z := by
      simp [Q]
    have hPdeg : totalDegree P ≤ d :=
      totalDegree_le_of_mem_lowDegree
        (sum_mem_lowDegree _ fun k _ ↦ totalDegree_le_iff_mem_lowDegree.mp (hdeg k))
    have hQdeg : totalDegree Q ≤ d :=
      totalDegree_le_of_mem_lowDegree
        (sum_mem_lowDegree _ fun k _ ↦ totalDegree_le_iff_mem_lowDegree.mp (hdeg k))
    have hPQ : ∀ z, P z * Q z = 0 := by
      intro z
      rw [hP_eval, hQ_eval, Finset.sum_mul]
      refine Finset.sum_eq_zero fun k₁ hk₁ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_eq_zero fun k₂ hk₂ ↦ ?_
      exact hdisj k₁ k₂ (hdisjL k₁ (List.mem_toFinset.mp hk₁) k₂ (List.mem_toFinset.mp hk₂)) z
    obtain ⟨Tsep, hsep_depth, hsep_eval⟩ := exists_disjoint_support_separator hPdeg hQdeg hPQ
    obtain ⟨T₁, hT₁_depth, hT₁_eval⟩ := ih L₁ hnodup₁ hlen₁
    obtain ⟨T₂, hT₂_depth, hT₂_eval⟩ := ih L₂ hnodup₂ hlen₂
    let T : DecisionTree ι K := Tsep.bind fun b ↦ if b then T₁ else T₂
    refine ⟨T, ?_, ?_⟩
    · have hbd := depth_bind_le Tsep (fun b ↦ if b then T₁ else T₂)
        (d := m * (16 * d ^ 4)) (fun b ↦ by cases b <;> simpa using ‹_›)
      calc
        T.depth ≤ Tsep.depth + m * (16 * d ^ 4) := hbd
        _ ≤ 16 * d ^ 4 + m * (16 * d ^ 4) := Nat.add_le_add_right hsep_depth _
        _ = (m + 1) * (16 * d ^ 4) := by ring
    · intro z k hk hfk
      have hpos : 0 < f k z := lt_of_le_of_ne (hnonneg k z) (Ne.symm hfk)
      have hkapp : k ∈ L₁ ++ L₂ := hsplit.symm ▸ hk
      rcases List.mem_append.mp hkapp with hk₁ | hk₂
      · have hPpos : 0 < P z := by
          rw [hP_eval]
          exact lt_of_lt_of_le hpos (Finset.single_le_sum (fun j _ ↦ hnonneg j z)
            (List.mem_toFinset.mpr hk₁))
        have hQzero : Q z = 0 := (mul_eq_zero.mp (hPQ z)).resolve_left hPpos.ne'
        have hsum : P z + Q z ≠ 0 := by linarith
        have hsepT : Tsep.eval z = true := (hsep_eval z hsum).1.mpr hPpos.ne'
        simp only [T, eval_bind, hsepT, ↓reduceIte]
        exact hT₁_eval z k hk₁ hfk
      · have hQpos : 0 < Q z := by
          rw [hQ_eval]
          exact lt_of_lt_of_le hpos (Finset.single_le_sum (fun j _ ↦ hnonneg j z)
            (List.mem_toFinset.mpr hk₂))
        have hPzero : P z = 0 := (mul_eq_zero.mp (hPQ z)).resolve_right hQpos.ne'
        have hsum : P z + Q z ≠ 0 := by linarith
        have hsepF : Tsep.eval z = false := (hsep_eval z hsum).2.mpr hQpos.ne'
        simp only [T, eval_bind, hsepF, Bool.false_eq_true, ↓reduceIte]
        exact hT₂_eval z k hk₂ hfk

/-! ### Main Theorem (`thm:main` and `thm:informal`) -/

/-- **Theorem 3.1 (`thm:main`, Main theorem — general finite oracle domain)**:
for every perfectly complete finite-round QCCC key-agreement protocol `Π` with independent initial
private states and at most `q_A, q_B` quantum queries, setting `d = min(2(q_A + q_B), |ι|)`,
there exists a passive classical-query eavesdropper `E` such that:
1. on every transcript `t`, `E` makes at most `16 * d ^ 5` (hence at most `512 * (q_A + q_B) ^ 5`)
   classical queries to `H_z`;
2. for every oracle `z` and every transcript `t` with `Pr[T = t | z] > 0`, `E` outputs the unique
   key `k` for which `Pr[K_A = K_B = k | T = t, z] = 1`;
3. `Pr[K_A = K_B = K_E] = 1`. -/
theorem impossibility_perfect_qccc_key_agreement {ι : Type} [Fintype ι] [DecidableEq ι]
    (P : QCCCProtocol ι) (hperf : P.IsPerfectlyComplete) :
    ∃ E : Eavesdropper ι P.Transcript P.Key,
      (∀ t, (E t).depth ≤ 16 * P.degreeBound ^ 5) ∧
      (∀ t, (E t).depth ≤ 512 * (P.qA + P.qB) ^ 5) ∧
      (∀ z t, 0 < P.transcriptProb z t →
        ∀ k, P.condAgreeProb z t k = 1 ↔ k = (E t).eval z) ∧
      P.eavesdropperSuccessProb E = 1 := by
  let k₀ : P.Key := P.nonempty_key.some
  have htree : ∀ t : P.Transcript,
      ∃ T : DecisionTree ι P.Key,
        T.depth ≤ 16 * P.degreeBound ^ 5 ∧
        ∀ z : ι → Bool, ∀ k ∈ P.candidateKeys t, P.keyPoly t k z ≠ 0 → T.eval z = k := by
    intro t
    let L : List P.Key := (P.candidateKeys t).toList
    have hnodup : L.Nodup := Finset.nodup_toList _
    have hlen : L.length ≤ 2 ^ P.degreeBound := by
      rw [Finset.length_toList]
      exact P.card_candidateKeys_le_two_pow hperf t
    obtain ⟨T, hdepth, heval⟩ := exists_binary_search_tree P.degreeBound k₀
      (f := P.keyPoly t) (P.totalDegree_keyPoly_le t) (P.keyPoly_nonneg t)
      (fun k l hkl z ↦ P.disjoint_key_supports hperf t hkl z)
      P.degreeBound L hnodup hlen
    refine ⟨T, ?_, fun z k hk hkz ↦ heval z k (Finset.mem_toList.mpr hk) hkz⟩
    calc
      T.depth ≤ P.degreeBound * (16 * P.degreeBound ^ 4) := hdepth
      _ = 16 * P.degreeBound ^ 5 := by ring
  let E : Eavesdropper ι P.Transcript P.Key := fun t ↦ (htree t).choose
  have hE_depth (t : P.Transcript) : (E t).depth ≤ 16 * P.degreeBound ^ 5 :=
    (htree t).choose_spec.1
  have hE_query_bound (t : P.Transcript) : (E t).depth ≤ 512 * (P.qA + P.qB) ^ 5 := by
    have hd : P.degreeBound ≤ 2 * (P.qA + P.qB) := min_le_left _ _
    calc
      (E t).depth ≤ 16 * P.degreeBound ^ 5 := hE_depth t
      _ ≤ 16 * (2 * (P.qA + P.qB)) ^ 5 :=
        Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hd 5)
      _ = 512 * (P.qA + P.qB) ^ 5 := by ring
  have hE_pointwise (z : ι → Bool) (t : P.Transcript) (ht : 0 < P.transcriptProb z t) :
      ∀ k, P.condAgreeProb z t k = 1 ↔ k = (E t).eval z := by
    obtain ⟨kStar, ⟨hkStar_ne, hkStar_1⟩, huniq⟩ := P.existsUnique_keyPoly_ne_zero hperf ht
    have hkStar_mem : kStar ∈ P.candidateKeys t := by
      rw [QCCCProtocol.mem_candidateKeys]
      intro h0
      exact hkStar_ne (by simp [h0])
    have hEeq : (E t).eval z = kStar := (htree t).choose_spec.2 z kStar hkStar_mem hkStar_ne
    intro k
    rw [P.condAgreeProb_eq_one_iff hperf ht k, hEeq]
    constructor
    · intro hne
      by_contra hneStar
      exact mul_ne_zero hne hkStar_ne (P.disjoint_key_supports hperf t hneStar z)
    · rintro rfl
      exact hkStar_ne
  have hE_prob : P.eavesdropperSuccessProb E = 1 := by
    have hterm : ∀ z : ι → Bool, ∀ t : P.Transcript,
        P.jointProb z t ((E t).eval z) ((E t).eval z) = P.transcriptProb z t := by
      intro z t
      have ht_nonneg : 0 ≤ P.transcriptProb z t := by
        rw [P.transcriptProb_eq_sum]
        exact Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ P.jointProb_nonneg z t a b
      rcases eq_or_lt_of_le ht_nonneg with ht0 | htpos
      · have hle : P.jointProb z t ((E t).eval z) ((E t).eval z) ≤ P.transcriptProb z t := by
          rw [P.transcriptProb_eq_sum]
          refine le_trans ?_
            (Finset.single_le_sum (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ P.jointProb_nonneg z t a b)
              (Finset.mem_univ ((E t).eval z)))
          exact Finset.single_le_sum (fun b _ ↦ P.jointProb_nonneg z t ((E t).eval z) b)
            (Finset.mem_univ ((E t).eval z))
        linarith [P.jointProb_nonneg z t ((E t).eval z) ((E t).eval z)]
      · have h1 : P.condAgreeProb z t ((E t).eval z) = 1 :=
          (hE_pointwise z t htpos ((E t).eval z)).mpr rfl
        rw [QCCCProtocol.condAgreeProb, div_eq_one_iff_eq htpos.ne'] at h1
        exact h1
    simp only [QCCCProtocol.eavesdropperSuccessProb]
    have hsum :
        (∑ z : ι → Bool, ∑ t : P.Transcript, P.jointProb z t ((E t).eval z) ((E t).eval z)) =
          (2 ^ Fintype.card ι : ℝ) := by
      calc
        _ = ∑ z : ι → Bool, ∑ t : P.Transcript, P.transcriptProb z t :=
              Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun t _ ↦ hterm z t
        _ = ∑ _z : ι → Bool, (1 : ℝ) :=
              Finset.sum_congr rfl fun z _ ↦ by
                simp_rw [P.transcriptProb_eq_sum]
                exact P.sum_jointProb_eq_one z
        _ = (2 ^ Fintype.card ι : ℝ) := by
              simp [Fintype.card_bool]
    rw [hsum]
    have hpos : (2 ^ Fintype.card ι : ℝ) ≠ 0 := by positivity
    field_simp [hpos]
  exact ⟨E, hE_depth, hE_query_bound, hE_pointwise, hE_prob⟩

/-- **Theorem 3.1 / Theorem 1.1 (`thm:main`, `thm:informal`) specialized to the QROM
`H : {0, 1}^λ → {0, 1}`** (`ι = BitString lam`, `N = 2 ^ lam`). -/
theorem impossibility_perfect_qccc_key_agreement_qrom (lam : ℕ)
    (P : QCCCProtocol (Cslib.BitString lam)) (hperf : P.IsPerfectlyComplete) :
    ∃ E : Eavesdropper (Cslib.BitString lam) P.Transcript P.Key,
      (∀ t, (E t).depth ≤ 16 * (min (2 * (P.qA + P.qB)) (2 ^ lam)) ^ 5) ∧
      (∀ t, (E t).depth ≤ 512 * (P.qA + P.qB) ^ 5) ∧
      (∀ z t, 0 < P.transcriptProb z t →
        ∀ k, P.condAgreeProb z t k = 1 ↔ k = (E t).eval z) ∧
      P.eavesdropperSuccessProb E = 1 := by
  have hcard : Fintype.card (Cslib.BitString lam) = 2 ^ lam := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  simpa only [QCCCProtocol.degreeBound, hcard] using
    impossibility_perfect_qccc_key_agreement P hperf

/-! ### Non-degenerate intended-domain non-vacuity witness -/

private noncomputable def exampleInitVecA :
    EuclideanSpace ℂ (PartyReg (Cslib.BitString 2) Unit) :=
  WithLp.toLp 2 fun p ↦ if p.2.1 = false then (1 / 2 : ℂ) else 0

private theorem norm_exampleInitVecA : ‖exampleInitVecA‖ = 1 := by
  have hsq : ‖exampleInitVecA‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hcard : Fintype.card (Cslib.BitString 2) = 4 := by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      norm_num
    have hsum : ∑ p : PartyReg (Cslib.BitString 2) Unit, ‖exampleInitVecA.ofLp p‖ ^ 2 =
        ∑ _x : Cslib.BitString 2, (1 / 4 : ℝ) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_unique, Fintype.sum_unique]
      simp only [exampleInitVecA, PiLp.toLp_apply, Bool.true_eq_false, ↓reduceIte, norm_zero,
        zero_pow two_ne_zero, zero_add]
      norm_num
    rw [hsum, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
    norm_num
  have hnonneg : 0 ≤ ‖exampleInitVecA‖ := norm_nonneg _
  nlinarith

private noncomputable def exampleInitVecB :
    EuclideanSpace ℂ (PartyReg (Cslib.BitString 2) Unit) :=
  ket (fun _ : Fin 2 ↦ false, false, ())

private noncomputable def addrProj (x : Cslib.BitString 2) :
    Matrix (PartyReg (Cslib.BitString 2) Unit) (PartyReg (Cslib.BitString 2) Unit) ℂ :=
  Matrix.of fun p q ↦ if p = q ∧ p.1 = x then 1 else 0

private theorem sum_addrProj_sq :
    ∑ x : Cslib.BitString 2, ∑ _e : Unit, (addrProj x)ᴴ * addrProj x = 1 := by
  simp only [Fintype.sum_unique]
  ext p q
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, addrProj,
    Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single p.1]
  · rw [Finset.sum_eq_single p]
    · by_cases hpq : p = q
      · subst hpq; simp
      · simp [hpq]
    · intro r _ hrp
      have hne : r ≠ p := hrp
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ p) h
  · intro x _ hxp
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    by_cases hrp : r = p
    · subst hrp; simp [Ne.symm hxp]
    · simp [hrp]
  · intro h; exact absurd (Finset.mem_univ p.1) h

private noncomputable def swapAddrMatrix (x : Cslib.BitString 2) :
    Matrix (PartyReg (Cslib.BitString 2) Unit) (PartyReg (Cslib.BitString 2) Unit) ℂ :=
  Matrix.of fun p q ↦
    if p = (Equiv.swap (fun _ : Fin 2 ↦ false) x q.1, q.2) then 1 else 0

private theorem swapAddrMatrix_isometry (x : Cslib.BitString 2) :
    ∑ _e : Unit, (swapAddrMatrix x)ᴴ * swapAddrMatrix x = 1 := by
  simp only [Fintype.sum_unique]
  ext p q
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, swapAddrMatrix, Matrix.of_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single (Equiv.swap (fun _ : Fin 2 ↦ false) x p.1, p.2)]
  · simp only [↓reduceIte, star_one, one_mul]
    refine if_congr ?_ rfl rfl
    constructor
    · intro h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      exact Prod.ext ((Equiv.swap _ _).injective h1) h2
    · rintro rfl
      rfl
  · intro r _ hr
    simp [hr]
  · intro h; exact absurd (Finset.mem_univ _) h

private noncomputable def respPOVM : POVM Bool (PartyReg (Cslib.BitString 2) Unit) where
  effect b := Matrix.diagonal fun p ↦ if p.2.1 = b then 1 else 0
  posSemidef b := by
    refine Matrix.posSemidef_diagonal_iff.mpr fun p ↦ ?_
    split_ifs <;> simp
  sum_effect := by
    ext p q
    simp only [Matrix.sum_apply, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hpq : p = q
    · subst hpq
      rw [Fintype.sum_bool]
      cases p.2.1 <;> simp
    · simp [hpq]

/-- A concrete, non-degenerate `1`-query-each QCCC key-agreement protocol over `BitString 2`
(`N = 4`, `Key = Bool`, `4` transcripts): Alice samples a uniformly random oracle input
`x ∈ {0, 1}^2` by measuring a uniform superposition, sends `x` classically to Bob, both query
`O_{H_z}` on `x` (`q_A = q_B = 1`), and both output `H_z(x)` as their shared key. -/
private noncomputable abbrev exampleProtocol : QCCCProtocol (Cslib.BitString 2) where
  WorkA := Unit
  WorkB := Unit
  Transcript := Unit × Cslib.BitString 2
  Key := Bool
  initA := pureState exampleInitVecA
  initA_density := isDensityMatrix_pureState norm_exampleInitVecA
  initB := pureState exampleInitVecB
  initB_density := isDensityMatrix_pureState (by simp [exampleInitVecB])
  interaction :=
    QCCCInteraction.bobQuery
      (QCCCInteraction.aliceQuery
        (QCCCInteraction.bobChannel
          (QCCCInteraction.aliceSend QCCCInteraction.start
            (fun _ (x : Cslib.BitString 2) (_ : Unit) ↦ addrProj x) (fun _ ↦ sum_addrProj_sq))
          (fun t (_ : Unit) ↦ swapAddrMatrix t.2) (fun t ↦ swapAddrMatrix_isometry t.2))
        (fun _ ↦ true))
      (fun _ ↦ true)
  qA := 1
  qA_bound := fun _ ↦ le_rfl
  qB := 1
  qB_bound := fun _ ↦ le_rfl
  keyPOVM_A := fun _ ↦ respPOVM
  keyPOVM_B := fun _ ↦ respPOVM

/-- Exact Alice factor of `exampleProtocol`: `A_{((), x), a}(z) = 1/4` if `a = z x` else `0`. -/
private theorem exampleProtocol_aliceFactor (x : Cslib.BitString 2) (a : Bool)
    (z : Cslib.BitString 2 → Bool) :
    exampleProtocol.aliceFactor ((), x) a z = if a = z x then 1 / 4 else 0 := by
  let vA : EuclideanSpace ℂ (PartyReg (Cslib.BitString 2) Unit) :=
    ((1 / 2 : ℝ) : ℂ) • ket (x, z x, ())
  have hstate : exampleProtocol.interaction.aliceState exampleProtocol.initA z ((), x) =
      pureState vA := by
    have hstep1 : addrProj x * pureState exampleInitVecA * (addrProj x)ᴴ =
        pureState (((1 / 2 : ℝ) : ℂ) • ket (x, false, ())) := by
      ext p q
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, addrProj, Matrix.of_apply,
        pureState_apply, exampleInitVecA, PiLp.smul_apply, smul_eq_mul, ket_apply]
      rw [Finset.sum_eq_single q]
      · rw [Finset.sum_eq_single p]
        · rcases p with ⟨px, pu, ⟨⟩⟩
          rcases q with ⟨qx, qu, ⟨⟩⟩
          by_cases hpx : px = x <;> by_cases hqx : qx = x <;> cases pu <;> cases qu <;>
            simp [hpx, hqx]
        · intro r _ hrp
          simp [Ne.symm hrp]
        · intro h; exact absurd (Finset.mem_univ p) h
      · intro r _ hrq
        simp [Ne.symm hrq]
      · intro h; exact absurd (Finset.mem_univ q) h
    have hstep2 : bitOracleMatrix z * pureState (((1 / 2 : ℝ) : ℂ) • ket (x, false, ())) *
        (bitOracleMatrix z)ᴴ = pureState vA := by
      rw [← densityConj_apply, densityConj_pureState]
      congr 1
      ext p
      have hmv := congrFun (bitOracleMatrix_mulVec z (((1 / 2 : ℝ) : ℂ) • ket (x, false, ()))) p
      change (bitOracleMatrix z *ᵥ (((1 / 2 : ℝ) : ℂ) • ket (x, false, ())).ofLp) p = _
      rw [hmv, map_smul, bitOracle_ket]
      simp [vA]
    simpa only [exampleProtocol, QCCCInteraction.aliceState_bobQuery,
      QCCCInteraction.aliceState_aliceQuery, QCCCInteraction.aliceState_bobChannel,
      QCCCInteraction.aliceState_aliceSend, QCCCInteraction.aliceState_start,
      ↓reduceIte, Fintype.sum_unique] using
      (by rw [hstep1, hstep2] :
        bitOracleMatrix z * (addrProj x * pureState exampleInitVecA * (addrProj x)ᴴ) *
          (bitOracleMatrix z)ᴴ = pureState vA)
  rw [QCCCProtocol.aliceFactor_eq_densityProb, hstate, POVM.densityProb_pureState]
  have hvA : respPOVM.prob vA a = if a = z x then 1 / 4 else 0 := by
    have hre := respPOVM.ofReal_prob vA a
    have hcomp : star vA.ofLp ⬝ᵥ (respPOVM.effect a *ᵥ vA.ofLp) =
        if a = z x then (1 / 4 : ℂ) else 0 := by
      simp only [respPOVM, Matrix.mulVec_diagonal, dotProduct, Pi.star_apply, vA,
        WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply]
      rw [Finset.sum_eq_single (x, z x, ())]
      · by_cases ha : a = z x
        · subst ha; norm_num
        · have hne : z x ≠ a := Ne.symm ha
          simp [ha, hne]
      · intro p _ hp
        simp [hp]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hcomp] at hre
    have hre2 := congrArg Complex.re hre
    simpa [apply_ite] using hre2
  exact hvA

/-- Exact Bob factor of `exampleProtocol`: `B_{((), x), b}(z) = 1` if `b = z x` else `0`. -/
private theorem exampleProtocol_bobFactor (x : Cslib.BitString 2) (b : Bool)
    (z : Cslib.BitString 2 → Bool) :
    exampleProtocol.bobFactor ((), x) b z = if b = z x then 1 else 0 := by
  let vB : EuclideanSpace ℂ (PartyReg (Cslib.BitString 2) Unit) := ket (x, z x, ())
  have hstate : exampleProtocol.interaction.bobState exampleProtocol.initB z ((), x) =
      pureState vB := by
    have hstep1 : swapAddrMatrix x * pureState exampleInitVecB * (swapAddrMatrix x)ᴴ =
        pureState (ket (x, false, ())) := by
      rw [← densityConj_apply, densityConj_pureState]
      congr 1
      ext p
      change (swapAddrMatrix x *ᵥ exampleInitVecB.ofLp) p = (ket (x, false, ())).ofLp p
      simp only [mulVec, dotProduct, swapAddrMatrix, Matrix.of_apply, exampleInitVecB, ket_apply]
      rw [Finset.sum_eq_single (fun _ : Fin 2 ↦ false, false, ())]
      · simp
      · intro q _ hq
        simp [hq]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hstep2 : bitOracleMatrix z * pureState (ket (x, false, ())) *
        (bitOracleMatrix z)ᴴ = pureState vB := by
      rw [← densityConj_apply, densityConj_pureState]
      congr 1
      ext p
      have hmv := congrFun (bitOracleMatrix_mulVec z (ket (x, false, ()))) p
      change (bitOracleMatrix z *ᵥ (ket (x, false, ())).ofLp) p = _
      rw [hmv, bitOracle_ket]
      simp [vB]
    simpa only [exampleProtocol, QCCCInteraction.bobState_bobQuery,
      QCCCInteraction.bobState_aliceQuery, QCCCInteraction.bobState_bobChannel,
      QCCCInteraction.bobState_aliceSend, QCCCInteraction.bobState_start,
      ↓reduceIte, Fintype.sum_unique] using
      (by rw [hstep1, hstep2] :
        bitOracleMatrix z * (swapAddrMatrix x * pureState exampleInitVecB * (swapAddrMatrix x)ᴴ) *
          (bitOracleMatrix z)ᴴ = pureState vB)
  rw [QCCCProtocol.bobFactor_eq_densityProb, hstate, POVM.densityProb_pureState]
  have hre := respPOVM.ofReal_prob vB b
  have hcomp : star vB.ofLp ⬝ᵥ (respPOVM.effect b *ᵥ vB.ofLp) =
      if b = z x then (1 : ℂ) else 0 := by
    simp only [respPOVM, Matrix.mulVec_diagonal, dotProduct, Pi.star_apply, vB, ket_apply]
    rw [Finset.sum_eq_single (x, z x, ())]
    · by_cases hb : b = z x
      · subst hb; simp
      · have hne : z x ≠ b := Ne.symm hb
        simp [hb, hne]
    · intro p _ hp
      simp [hp]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hcomp] at hre
  have hre2 := congrArg Complex.re hre
  simpa [apply_ite] using hre2

/-- Non-vacuity witness: there exists a perfectly complete `1`-query-each QCCC key-agreement
protocol over `BitString 2` (`N = 4`, `Key = Bool`, `4` transcripts) whose shared key genuinely
depends on the oracle `H_z`. -/
theorem exists_perfectlyComplete_qccc_protocol :
    ∃ (P : QCCCProtocol (Cslib.BitString 2)) (t : P.Transcript) (k₀ k₁ : P.Key),
      P.IsPerfectlyComplete ∧
        P.qA = 1 ∧ P.qB = 1 ∧ k₀ ≠ k₁ ∧
        P.condAgreeProb (fun _ ↦ false) t k₀ = 1 ∧
        P.condAgreeProb (fun _ ↦ true) t k₁ = 1 := by
  have hjp (z : Cslib.BitString 2 → Bool) (x : Cslib.BitString 2) (a b : Bool) :
      exampleProtocol.jointProb z ((), x) a b =
        if a = z x ∧ b = z x then 1 / 4 else 0 := by
    rw [QCCCProtocol.jointProb_eq_mul, exampleProtocol_aliceFactor, exampleProtocol_bobFactor]
    by_cases ha : a = z x <;> by_cases hb : b = z x <;> simp [ha, hb]
  have htp (z : Cslib.BitString 2 → Bool) (x : Cslib.BitString 2) :
      exampleProtocol.transcriptProb z ((), x) = 1 / 4 := by
    rw [QCCCProtocol.transcriptProb_eq_sum]
    change ∑ a : Bool, ∑ b : Bool, exampleProtocol.jointProb z ((), x) a b = 1 / 4
    rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
    cases hzx : z x <;> simp [hjp, hzx]
  have hperf : exampleProtocol.IsPerfectlyComplete := by
    refine exampleProtocol.isPerfectlyComplete_of_forall_sum_diag_eq_one fun z ↦ ?_
    change ∑ t : Unit × Cslib.BitString 2, ∑ k : Bool, exampleProtocol.jointProb z t k k = 1
    rw [Fintype.sum_prod_type, Fintype.sum_unique]
    have hterm (x : Cslib.BitString 2) :
        ∑ k : Bool, exampleProtocol.jointProb z ((), x) k k = 1 / 4 := by
      rw [Fintype.sum_bool]
      cases hzx : z x <;> simp [hjp, hzx]
    have hcard : Fintype.card (Cslib.BitString 2) = 4 := by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      norm_num
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
    norm_num
  refine ⟨exampleProtocol, ((), fun _ ↦ false), false, true, hperf, rfl, rfl, Bool.false_ne_true,
    ?_, ?_⟩
  · simp [QCCCProtocol.condAgreeProb, hjp, htp]
  · simp [QCCCProtocol.condAgreeProb, hjp, htp]

end Papers.arxiv_2608_03824

end

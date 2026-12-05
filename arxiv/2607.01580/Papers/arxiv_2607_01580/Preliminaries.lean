module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taiki Kaneda, Hiroki Arimura, Shunsuke
   Inenaga, "Fully Persistent Dynamic LCE via AVL Trees and AVL Grammars", arXiv:2607.01580,
   https://arxiv.org/abs/2607.01580. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.List.CommonPrefix
public import CslibFrontier.Probability.HashFamily.Polynomial
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Foundations.Data.List.FoldlIdx
import Mathlib.Data.Nat.Sqrt
import Mathlib.Algebra.Field.ZMod

/-!
# Preliminaries for Fully Persistent Dynamic LCE

This module formalizes Section 2 of Kaneda, Arimura, and Inenaga (*Fully Persistent Dynamic LCE
via AVL Trees and AVL Grammars*, `arXiv:2607.01580`):

* Logarithmic scale convention `log1 n = max 1 (Nat.log 2 n)` (`main.tex:188`), ensuring
  logarithmic terms inside asymptotic bounds are at least one.
* Longest common extension `lce s i t j` (`main.tex:169`), defined directly via
  `List.lcpLen` from `CslibFrontier.Foundations.Data.List.CommonPrefix`.
* Karp--Rabin polynomial fingerprints `krFingerprint` (`main.tex:192-201`) over `ZMod p` with
  uniform nonzero base `b ∈ {1, ..., p - 1}`, proving the concatenation recurrence and deriving
  the collision bound directly from `Cslib.Probability.isUniversalHash_coeffPolyHash_of_embedding`.
* Definition 1 (`def:logpath`, `main.tex:210-212`): the logarithmic update-path property for
  implicit-key sequence tree families.

## Main definitions

* `Papers.arxiv_2607_01580.log1`
* `Papers.arxiv_2607_01580.substr`, `Papers.arxiv_2607_01580.lce`
* `Papers.arxiv_2607_01580.KRBase`, `Papers.arxiv_2607_01580.krFingerprint`
* `Papers.arxiv_2607_01580.SequenceTreeFamily`, `Papers.arxiv_2607_01580.HasLogUpdatePath`

## Main results

* `Papers.arxiv_2607_01580.le_lce_iff`
* `Papers.arxiv_2607_01580.krFingerprint_append`, `Papers.arxiv_2607_01580.krFingerprint_node`
* `Papers.arxiv_2607_01580.krFingerprint_collision_prob_le`
-/

public section

namespace Papers.arxiv_2607_01580

open scoped ENNReal

/-! ### Logarithmic Bound Convention -/

/-- Logarithmic term floored at `1`, matching the paper's convention
`log x = max {1, log₂ x}` inside `O(·)`-bounds (`main.tex:188`). -/
@[expose] def log1 (n : ℕ) : ℕ :=
  max 1 (Nat.log 2 n)

@[simp]
theorem one_le_log1 (n : ℕ) : 1 ≤ log1 n :=
  le_max_left _ _

theorem log1_pos (n : ℕ) : 0 < log1 n :=
  Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_log1 n)

theorem natLog_le_log1 (n : ℕ) : Nat.log 2 n ≤ log1 n :=
  le_max_right _ _

@[gcongr]
theorem log1_mono {m n : ℕ} (h : m ≤ n) : log1 m ≤ log1 n :=
  max_le_max_left 1 (Nat.log_mono_right h)

theorem log1_eq_one_of_le_three {n : ℕ} (h : n ≤ 3) : log1 n = 1 := by
  have hlog : Nat.log 2 n ≤ 1 := by
    interval_cases n <;> decide
  exact max_eq_left hlog

theorem log1_add_one_le (n : ℕ) : log1 (n + 1) ≤ log1 n + 1 := by
  by_cases hn : n ≤ 1
  · have h1 : log1 (n + 1) = 1 := log1_eq_one_of_le_three (by omega)
    have h2 := one_le_log1 n
    omega
  · have h2n : n + 1 ≤ n * 2 := by omega
    have hlog : Nat.log 2 (n + 1) ≤ Nat.log 2 (n * 2) := Nat.log_mono_right h2n
    have hmul : Nat.log 2 (n * 2) = Nat.log 2 n + 1 :=
      Nat.log_mul_base (by decide) (by omega)
    have hle : Nat.log 2 n ≤ log1 n := natLog_le_log1 n
    unfold log1
    omega

theorem log1_le_natLog_add_one (n : ℕ) : log1 n ≤ Nat.log 2 n + 1 := by
  unfold log1
  omega

theorem two_mul_natLog_sqrt_le (m : ℕ) : 2 * Nat.log 2 (Nat.sqrt m) ≤ Nat.log 2 m := by
  by_cases hm : m < 4
  · have hlt : Nat.sqrt m < 2 := Nat.sqrt_lt'.mpr (by omega)
    have hlog : Nat.log 2 (Nat.sqrt m) = 0 := Nat.log_eq_zero_iff.mpr (Or.inl hlt)
    omega
  · have hsq_pos : 2 ≤ Nat.sqrt m := by
      rw [Nat.le_sqrt]
      omega
    have hpow : 2 ^ Nat.log 2 (Nat.sqrt m) ≤ Nat.sqrt m :=
      Nat.pow_log_le_self 2 (by omega)
    have hsq2 : 2 ^ (2 * Nat.log 2 (Nat.sqrt m)) ≤ m := by
      calc 2 ^ (2 * Nat.log 2 (Nat.sqrt m))
          = (2 ^ Nat.log 2 (Nat.sqrt m)) * (2 ^ Nat.log 2 (Nat.sqrt m)) := by
            rw [Nat.two_mul, Nat.pow_add]
        _ ≤ Nat.sqrt m * Nat.sqrt m := Nat.mul_le_mul hpow hpow
        _ ≤ m := Nat.sqrt_le m
    exact Nat.le_log_of_pow_le (by decide) hsq2

theorem natLog_le_four_mul_log1_of_lt_sq {m l : ℕ} (hl : 1 ≤ l) (hm : m < (l + 1) ^ 2) :
    log1 m ≤ 4 * log1 l := by
  by_cases hl1 : l = 1
  · subst hl1
    have hm3 : m ≤ 3 := by omega
    rw [log1_eq_one_of_le_three hm3]
    have := one_le_log1 1
    omega
  · have hl2 : 2 ≤ l := by omega
    have hml : m < (2 * l) ^ 2 := by
      have : l + 1 ≤ 2 * l := by omega
      exact lt_of_lt_of_le hm (Nat.pow_le_pow_left this 2)
    have h4 : m ≤ 2 ^ (2 * Nat.log 2 l + 4) := by
      have hlt : l < 2 ^ (Nat.log 2 l + 1) := Nat.lt_pow_succ_log_self (by decide) l
      have h2l : 2 * l ≤ 2 ^ (Nat.log 2 l + 2) := by
        calc 2 * l ≤ 2 * 2 ^ (Nat.log 2 l + 1) := Nat.mul_le_mul_left 2 (Nat.le_of_lt hlt)
          _ = 2 ^ (Nat.log 2 l + 2) := by ring
      calc m ≤ (2 * l) ^ 2 := Nat.le_of_lt hml
        _ ≤ (2 ^ (Nat.log 2 l + 2)) ^ 2 := Nat.pow_le_pow_left h2l 2
        _ = 2 ^ (2 * Nat.log 2 l + 4) := by rw [← pow_mul]; ring_nf
    have hlog : Nat.log 2 m ≤ 2 * Nat.log 2 l + 4 := by
      calc Nat.log 2 m ≤ Nat.log 2 (2 ^ (2 * Nat.log 2 l + 4)) := Nat.log_mono_right h4
        _ = 2 * Nat.log 2 l + 4 := Nat.log_pow (by decide) _
    have hlogl : 1 ≤ Nat.log 2 l :=
      Nat.le_log_of_pow_le (by decide) (by simpa using hl2)
    have hlog1l : log1 l = Nat.log 2 l := max_eq_right hlogl
    by_cases hm3 : m ≤ 3
    · rw [log1_eq_one_of_le_three hm3]; omega
    · have hlogm : 1 ≤ Nat.log 2 m := Nat.le_log_of_pow_le (by decide) (by omega)
      have hlog1m : log1 m = Nat.log 2 m := max_eq_right hlogm
      by_cases hl3 : l ≤ 3
      · have h15 : m ≤ 15 := by nlinarith
        have : Nat.log 2 m ≤ 3 := by
          calc Nat.log 2 m ≤ Nat.log 2 15 := Nat.log_mono_right h15
            _ = 3 := by decide
        omega
      · have hlogl2 : 2 ≤ Nat.log 2 l := Nat.le_log_of_pow_le (by decide) (by omega)
        omega

/-! ### Strings, Substrings, and LCE -/

section Strings

variable {α : Type*}

/-- Zero-indexed substring of length `len` starting at position `i`: `s[i .. i + len - 1]`. -/
@[expose] def substr (s : List α) (i len : ℕ) : List α :=
  (s.drop i).take len

theorem take_drop_eq_substr (s : List α) (i len : ℕ) :
    (s.drop i).take len = substr s i len := rfl

theorem length_substr_of_le {s : List α} {i len : ℕ} (h : i + len ≤ s.length) :
    (substr s i len).length = len := by
  simp only [substr, List.length_take, List.length_drop]
  omega

/-- Longest common extension `lce(s, i, t, j)` of suffixes `s[i..]` and `t[j..]`
(`main.tex:169`), defined via `List.lcpLen` from `CslibFrontier`. -/
@[expose] def lce [DecidableEq α] (s : List α) (i : ℕ) (t : List α) (j : ℕ) : ℕ :=
  List.lcpLen (s.drop i) (t.drop j)

theorem lce_eq_lcpLen_drop [DecidableEq α] (s : List α) (i : ℕ) (t : List α) (j : ℕ) :
    lce s i t j = List.lcpLen (s.drop i) (t.drop j) := rfl

/-- Characterization matching `main.tex:169`: for valid positions `i ≤ |s|` and `j ≤ |t|`,
`k ≤ lce s i t j` iff both substrings of length `k` are in bounds and equal. -/
theorem le_lce_iff [DecidableEq α] {s t : List α} {i j k : ℕ}
    (hi : i ≤ s.length) (hj : j ≤ t.length) :
    k ≤ lce s i t j ↔
      i + k ≤ s.length ∧ j + k ≤ t.length ∧ substr s i k = substr t j k := by
  rw [lce, List.le_lcpLen_iff, List.length_drop, List.length_drop, substr, substr]
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨by omega, by omega, h3⟩,
    fun ⟨h1, h2, h3⟩ => ⟨by omega, by omega, h3⟩⟩

theorem lce_le_left [DecidableEq α] (s : List α) (i : ℕ) (t : List α) (j : ℕ) :
    lce s i t j ≤ s.length - i := by
  simpa only [lce, List.length_drop] using List.lcpLen_le_length_left (s.drop i) (t.drop j)

theorem lce_le_right [DecidableEq α] (s : List α) (i : ℕ) (t : List α) (j : ℕ) :
    lce s i t j ≤ t.length - j := by
  simpa only [lce, List.length_drop] using List.lcpLen_le_length_right (s.drop i) (t.drop j)

theorem lce_comm [DecidableEq α] (s : List α) (i : ℕ) (t : List α) (j : ℕ) :
    lce s i t j = lce t j s i :=
  List.lcpLen_comm (s.drop i) (t.drop j)

end Strings

/-! ### Karp--Rabin Fingerprints -/

section KarpRabin

/-- The set `{1, ..., p - 1}` of nonzero Karp--Rabin bases modulo `p` (`main.tex:193`). -/
@[ext]
structure KRBase (p : ℕ) where
  /-- The base residue in `ZMod p`. -/
  val : ZMod p
  /-- The base is nonzero (`b ∈ {1, ..., p - 1}`). -/
  ne_zero : val ≠ 0
  deriving DecidableEq

/-- Canonical injection of nonzero Karp--Rabin bases into `ZMod p`. -/
def krBaseEmb (p : ℕ) : KRBase p ↪ ZMod p where
  toFun b := b.val
  inj' _ _ h := KRBase.ext h

instance instFintypeKRBase (p : ℕ) [NeZero p] : Fintype (KRBase p) :=
  Fintype.ofEquiv { b : ZMod p // b ≠ 0 }
    { toFun := fun b => ⟨b.1, b.2⟩
      invFun := fun b => ⟨b.val, b.ne_zero⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

instance instNonemptyKRBase (p : ℕ) [Fact p.Prime] : Nonempty (KRBase p) :=
  ⟨⟨1, one_ne_zero⟩⟩

theorem card_krBase (p : ℕ) [Fact p.Prime] : Fintype.card (KRBase p) = p - 1 := by
  classical
  have h1 : Fintype.card (KRBase p) = Fintype.card { b : ZMod p // ¬ (b = 0) } :=
    Fintype.card_congr
      { toFun := fun b => ⟨b.val, b.ne_zero⟩
        invFun := fun b => ⟨b.1, b.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have h0 : Fintype.card { b : ZMod p // b = 0 } = 1 := by
    have : Unique { b : ZMod p // b = 0 } :=
      { default := ⟨0, rfl⟩, uniq := fun ⟨_, h⟩ => Subtype.ext h }
    exact Fintype.card_unique
  rw [h1, Fintype.card_subtype_compl, h0, ZMod.card p]

/-- Karp--Rabin polynomial fingerprint `κ(x) = ∑_{r=0}^{m-1} x[m - r] b^r mod p`
(`main.tex:196`), computed via Horner's rule. -/
@[expose] def krFingerprint {p : ℕ} (b : ZMod p) (x : List (ZMod p)) : ZMod p :=
  x.foldl (fun acc c => acc * b + c) 0

@[simp]
theorem krFingerprint_nil {p : ℕ} (b : ZMod p) : krFingerprint b [] = 0 := rfl

@[simp]
theorem krFingerprint_singleton {p : ℕ} (b c : ZMod p) : krFingerprint b [c] = c := by
  simp [krFingerprint]

private theorem foldl_kr_shift {p : ℕ} (b : ZMod p) (init : ZMod p) (y : List (ZMod p)) :
    y.foldl (fun acc c => acc * b + c) init = init * b ^ y.length + krFingerprint b y := by
  induction y generalizing init with
  | nil => simp [krFingerprint]
  | cons a y ih =>
    simp only [List.foldl_cons, krFingerprint, List.length_cons]
    rw [ih (init * b + a), ih (0 * b + a)]
    ring

/-- Concatenation formula `κ(xy) = κ(x) b^{|y|} + κ(y) mod p` (`main.tex:198`). -/
theorem krFingerprint_append {p : ℕ} (b : ZMod p) (x y : List (ZMod p)) :
    krFingerprint b (x ++ y) = krFingerprint b x * b ^ y.length + krFingerprint b y := by
  rw [krFingerprint, List.foldl_append]
  exact foldl_kr_shift b (krFingerprint b x) y

/-- Enhanced AVL-node fingerprint recurrence (`main.tex:262`). -/
theorem krFingerprint_node {p : ℕ} (b c : ZMod p) (l r : List (ZMod p)) :
    krFingerprint b (l ++ c :: r) =
      (krFingerprint b l * b + c) * b ^ r.length + krFingerprint b r := by
  rw [show l ++ c :: r = (l ++ [c]) ++ r by simp, krFingerprint_append, krFingerprint_append,
    krFingerprint_singleton, List.length_singleton, pow_one]

/-- Agreement with `Cslib.Probability.coeffPolyHash` on fixed-length vectors. -/
theorem krFingerprint_eq_coeffPolyHash {p : ℕ} [Fact p.Prime] (b : ZMod p) (x : List (ZMod p)) :
    krFingerprint b x = Cslib.Probability.coeffPolyHash b (fun i : Fin x.length => x[i]) := by
  rw [Cslib.Probability.coeffPolyHash, krFingerprint, ← List.foldl_ofFn]
  congr 1
  exact (List.ofFn_getElem (xs := x)).symm

/-- Explicit sum formula `κ(x) = ∑_{r=0}^{m-1} x[m - 1 - r] b^r` (`main.tex:196`). -/
theorem krFingerprint_eq_sum {p : ℕ} [Fact p.Prime] (b : ZMod p) (x : List (ZMod p)) :
    krFingerprint b x =
      ∑ r : Fin x.length, x[x.length - 1 - r.val]'(by omega) * b ^ (r : ℕ) := by
  rw [krFingerprint_eq_coeffPolyHash, Cslib.Probability.coeffPolyHash_eq_polynomialHash_rev,
    Cslib.Probability.polynomialHash]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [Function.comp_apply, Fin.rev]
  congr 1
  simp only [Fin.getElem_fin]
  congr 1
  omega

/-- Karp--Rabin collision bound over uniform nonzero base `b ∈ {1, ..., p - 1}`
(`main.tex:193-200`), derived directly from
`Cslib.Probability.isUniversalHash_coeffPolyHash_of_embedding`. -/
theorem krFingerprint_collision_prob_le {p : ℕ} [Fact p.Prime] {x y : List (ZMod p)}
    (hlen : x.length = y.length) (hne : x ≠ y) :
    (Cslib.Probability.PMF.uniformOfFintype (KRBase p)).toOuterMeasure
      { b | krFingerprint b.val x = krFingerprint b.val y } ≤
      ((x.length - 1 : ℕ) : ℝ≥0∞) / (p - 1 : ℕ) := by
  let vx : Fin x.length → ZMod p := fun i => x[i]
  let vy : Fin x.length → ZMod p := fun i => y[i.val]'(hlen ▸ i.isLt)
  have hvne : vx ≠ vy := by
    intro h
    apply hne
    refine List.ext_getElem hlen fun i hi1 hi2 => ?_
    exact congrFun h ⟨i, hi1⟩
  have hU := Cslib.Probability.isUniversalHash_coeffPolyHash_of_embedding (F := ZMod p)
    (krBaseEmb p) x.length vx vy hvne
  rw [card_krBase p] at hU
  refine le_trans (MeasureTheory.measure_mono ?_) hU
  intro b hb
  change krFingerprint b.val x = krFingerprint b.val y at hb
  change Cslib.Probability.coeffPolyHash b.val vx = Cslib.Probability.coeffPolyHash b.val vy
  rw [← krFingerprint_eq_coeffPolyHash b.val x]
  have hy : Cslib.Probability.coeffPolyHash b.val vy = krFingerprint b.val y := by
    rw [Cslib.Probability.coeffPolyHash, krFingerprint, ← List.foldl_ofFn]
    congr 1
    refine List.ext_getElem (by simp [hlen]) fun i hi1 hi2 => ?_
    simp [vy]
  rw [hy]
  exact hb

/-- Convenience bound on collision probability in terms of an upper bound `L` on string length. -/
theorem krFingerprint_collision_prob_le_of_le {p : ℕ} [Fact p.Prime] {x y : List (ZMod p)}
    {L : ℕ} (hlen : x.length = y.length) (hL : x.length ≤ L) (hne : x ≠ y) :
    (Cslib.Probability.PMF.uniformOfFintype (KRBase p)).toOuterMeasure
      { b | krFingerprint b.val x = krFingerprint b.val y } ≤
      (L : ℝ≥0∞) / (p - 1 : ℕ) := by
  refine (krFingerprint_collision_prob_le hlen hne).trans ?_
  gcongr
  exact_mod_cast (Nat.sub_le x.length 1).trans hL

end KarpRabin

/-! ### Definition 1: Logarithmic Update-Path Property (`def:logpath`, `main.tex:210-212`) -/

/-- An implicit-key sequence tree family over alphabet `α`, bundling tree representations,
in-order string semantics, node counts, heights, and rank-based search/split/concatenate
operations with worst-case time and modified-node counts. -/
structure SequenceTreeFamily (α : Type*) where
  /-- Tree representation type. -/
  Tree : Type*
  /-- Validity invariant of the sequence tree family (e.g., AVL balance and cached fields). -/
  Valid : Tree → Prop
  /-- Represented string (in-order traversal). -/
  str : Tree → List α
  /-- Number of nodes in the tree. -/
  numNodes : Tree → ℕ
  /-- Height of the tree. -/
  height : Tree → ℕ
  /-- Rank-based access at 0-based position `i`, returning `(char?, time)`. -/
  access : Tree → ℕ → Option α × ℕ
  /-- Rank-based split at `i`, returning `(left, right, time, modifiedNodes)`. -/
  split : Tree → ℕ → Tree × Tree × ℕ × ℕ
  /-- Sequence concatenation, returning `(merged, time, modifiedNodes)`. -/
  concat : Tree → Tree → Tree × ℕ × ℕ
  /-- Node count matches represented string length for valid trees. -/
  numNodes_eq_length : ∀ t, Valid t → numNodes t = (str t).length
  /-- Access returns the `i`-th character. -/
  access_spec : ∀ t i, Valid t → (access t i).1 = (str t)[i]?
  /-- Split preserves validity and partitions `str t` into `take i` and `drop i`. -/
  split_spec : ∀ t i, Valid t →
    let res := split t i
    Valid res.1 ∧ Valid res.2.1 ∧
      str res.1 = (str t).take i ∧ str res.2.1 = (str t).drop i
  /-- Concatenation preserves validity and appends the represented strings. -/
  concat_spec : ∀ t1 t2, Valid t1 → Valid t2 →
    let res := concat t1 t2
    Valid res.1 ∧ str res.1 = str t1 ++ str t2

/-- **Definition 1 (Logarithmic update-path property, `def:logpath`, `main.tex:210-212`)**:
a sequence tree family has the logarithmic update-path property if every valid tree with `m`
nodes has height `O(log m)`, and rank-based search, split, and concatenate (including
rebalancing) run in `O(log m)` worst-case time and modify only `O(log m)` nodes. -/
def HasLogUpdatePath {α : Type*} (F : SequenceTreeFamily α) : Prop :=
  ∃ C : ℕ, 0 < C ∧
    (∀ t, F.Valid t → F.height t ≤ C * log1 (F.numNodes t)) ∧
    (∀ t i, F.Valid t → (F.access t i).2 ≤ C * log1 (F.numNodes t)) ∧
    (∀ t i, F.Valid t →
      (F.split t i).2.2.1 ≤ C * log1 (F.numNodes t) ∧
      (F.split t i).2.2.2 ≤ C * log1 (F.numNodes t)) ∧
    (∀ t1 t2, F.Valid t1 → F.Valid t2 →
      (F.concat t1 t2).2.1 ≤ C * log1 (F.numNodes t1 + F.numNodes t2) ∧
      (F.concat t1 t2).2.2 ≤ C * log1 (F.numNodes t1 + F.numNodes t2))

/-- Characterization of `HasLogUpdatePath` exposing the constant and worst-case bounds. -/
theorem hasLogUpdatePath_iff {α : Type*} {F : SequenceTreeFamily α} :
    HasLogUpdatePath F ↔
      ∃ C : ℕ, 0 < C ∧
        (∀ t, F.Valid t → F.height t ≤ C * log1 (F.numNodes t)) ∧
        (∀ t i, F.Valid t → (F.access t i).2 ≤ C * log1 (F.numNodes t)) ∧
        (∀ t i, F.Valid t →
          (F.split t i).2.2.1 ≤ C * log1 (F.numNodes t) ∧
          (F.split t i).2.2.2 ≤ C * log1 (F.numNodes t)) ∧
        (∀ t1 t2, F.Valid t1 → F.Valid t2 →
          (F.concat t1 t2).2.1 ≤ C * log1 (F.numNodes t1 + F.numNodes t2) ∧
          (F.concat t1 t2).2.2 ≤ C * log1 (F.numNodes t1 + F.numNodes t2)) :=
  Iff.rfl

end Papers.arxiv_2607_01580

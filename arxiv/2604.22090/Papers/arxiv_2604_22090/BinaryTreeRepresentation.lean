module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaping Mao, "Diameter-Ramsey triangles
   below the $135^\circ$ threshold", arXiv:2604.22090, https://arxiv.org/abs/2604.22090. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Prod.Lex.Basic
public import Papers.arxiv_2604_22090.WeightedSubsetModel
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Topology.Order.IntermediateValue

/-!
# Finite Binary-Tree Representation of Ordered Overlaps in the Quarter Disk

This module formalizes the second half of Section 2 of Yaping Mao, *Diameter-Ramsey triangles
below the $135^\circ$ threshold* (`arXiv:2604.22090`), proving the finite binary-tree realization
lemma under standard Lean axioms. Every point `(p, q)` with `p, q ≥ 0` and `p ^ 2 + q ^ 2 < L ^ 2`
(`L > 0`) is realized as the ordered overlaps `(μ_α(A, C), μ_α(B, C))` of three `k`-element
subsets `A, B, C` of a finite linearly ordered symbol set `Ω`, with `A` and `B` disjoint so that
`μ_α(A, B) = 0` and `∑ j, α j ^ 2 = L`.

## Main declarations

- `Papers.arxiv_2604_22090.treeRatioFun` and
  `Papers.arxiv_2604_22090.exists_eta_treeRatioFun`: the continuous extension of
  `f_M(η) = √η * (1 - η ^ M) / (1 - η ^ (M + 1))` to `[0, 1]` and intermediate-value selection
  of `M ≥ 1` and `η ∈ (0, 1)` solving `f_M(η) = ρ`.
- `Papers.arxiv_2604_22090.BinaryWordLe` and `Papers.arxiv_2604_22090.wordBinaryRank`:
  binary words `\mathcal{T}_M` of length at most `M` equipped with the level-lexicographic
  linear order (`lt_iff_length_lt_or_lex`) and cardinality `2 ^ (M + 1) - 1`
  (`card_binaryWordLe`).
- `Papers.arxiv_2604_22090.treeWordWeight`: recursive binary-tree weights `\alpha_w` satisfying
  `\alpha_\varnothing = \lambda`, `\alpha_{w0} = s \alpha_w`, `\alpha_{w1} = t \alpha_w`, along
  with level and total squared-sum identities (`sum_sq_treeWordWeight_level`,
  `sum_sq_treeWordWeight`).
- `Papers.arxiv_2604_22090.TreeSymbol`, `Papers.arxiv_2604_22090.embA`,
  `Papers.arxiv_2604_22090.embB`, and `Papers.arxiv_2604_22090.embC`: the finite linearly
  ordered symbol universe `\Omega = \{z\} \cup \{a_w, b_w : w \in \mathcal{T}_M\}` and the three
  order embeddings indexing `A`, `B`, and `C` in the level-lexicographic order of `\mathcal{T}_M`.
- `Papers.arxiv_2604_22090.lem_tree` and
  `Papers.arxiv_2604_22090.lem_tree_with_card_bound`: the finite binary-tree representation
  theorem realizing any point strictly inside the positive quarter disk of radius `L`.

## Source correspondence

- Lemma 2.2 (`diameter_ramsey_triangles_below_135_revised.tex`, lines 137–248) and Equation (3)
  (lines 169–175): `treeRatioFun`, `exists_eta_treeRatioFun`, `BinaryWordLe`, `treeWordWeight`,
  `TreeSymbol`, `embA`, `embB`, `embC`, `lem_tree_with_card_bound`, and `lem_tree`.
-/

public section

namespace Papers.arxiv_2604_22090

/-! ### Intermediate-value choice of tree depth `M` and ratio parameter `\eta` -/

/-- Continuous extension to `[0, 1]` of the binary-tree overlap ratio function
`f_M(\eta) = \sqrt{\eta} \frac{\sum_{j=0}^{M-1} \eta^j}{\sum_{j=0}^M \eta^j}`. -/
noncomputable def treeRatioFun (M : ℕ) (η : ℝ) : ℝ :=
  √η * (∑ j ∈ Finset.range M, η ^ j) / (∑ j ∈ Finset.range (M + 1), η ^ j)

theorem treeRatioFun_def (M : ℕ) :
    treeRatioFun M = fun η ↦
      √η * (∑ j ∈ Finset.range M, η ^ j) / (∑ j ∈ Finset.range (M + 1), η ^ j) := by rfl

@[simp, grind =]
theorem treeRatioFun_apply (M : ℕ) (η : ℝ) :
    treeRatioFun M η =
      √η * (∑ j ∈ Finset.range M, η ^ j) / (∑ j ∈ Finset.range (M + 1), η ^ j) := by rfl

private theorem one_le_geom_sum_succ {η : ℝ} (hη0 : 0 ≤ η) (M : ℕ) :
    1 ≤ ∑ j ∈ Finset.range (M + 1), η ^ j := by
  have hmem : 0 ∈ Finset.range (M + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ M)
  have hle := Finset.single_le_sum (f := fun j ↦ η ^ j)
    (fun j _ ↦ pow_nonneg hη0 j) hmem
  simpa using hle

/-- On `[0, 1)`, `treeRatioFun M \eta` agrees with
`\sqrt{\eta} \frac{1 - \eta^M}{1 - \eta^{M+1}}`. -/
theorem treeRatioFun_eq_div_one_sub {M : ℕ} {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1) :
    treeRatioFun M η = √η * ((1 - η ^ M) / (1 - η ^ (M + 1))) := by
  rw [treeRatioFun_apply, mul_div_assoc]
  congr 1
  have hden1_pos : 0 < ∑ j ∈ Finset.range (M + 1), η ^ j :=
    lt_of_lt_of_le zero_lt_one (one_le_geom_sum_succ hη0 M)
  have hpow_lt : η ^ (M + 1) < 1 := pow_lt_one₀ hη0 hη1 (Nat.succ_ne_zero M)
  have hden2_pos : 0 < 1 - η ^ (M + 1) := sub_pos.mpr hpow_lt
  rw [div_eq_div_iff hden1_pos.ne' hden2_pos.ne', ← geom_sum_mul_neg η M,
    ← geom_sum_mul_neg η (M + 1)]
  ring

/-- Value of `treeRatioFun M` at `0`. -/
theorem treeRatioFun_zero (M : ℕ) : treeRatioFun M 0 = 0 := by
  rw [treeRatioFun_apply, Real.sqrt_zero, zero_mul, zero_div]

/-- Value of `treeRatioFun M` at `1`, realizing the continuous limit `M / (M + 1)`. -/
theorem treeRatioFun_one (M : ℕ) : treeRatioFun M 1 = (M : ℝ) / ((M : ℝ) + 1) := by
  rw [treeRatioFun_apply, Real.sqrt_one, one_mul]
  simp

/-- `treeRatioFun M` is continuous on the closed unit interval `[0, 1]`. -/
theorem continuousOn_treeRatioFun (M : ℕ) : ContinuousOn (treeRatioFun M) (Set.Icc 0 1) := by
  rw [treeRatioFun_def]
  refine ContinuousOn.div ?_ ?_ ?_
  · fun_prop
  · fun_prop
  · intro η hη
    exact (lt_of_lt_of_le zero_lt_one (one_le_geom_sum_succ hη.1 M)).ne'

/-- For every `\rho \in (0, 1)`, there exist an integer `M \ge 1` and `\eta \in (0, 1)` solving
`\sqrt{\eta} \frac{1 - \eta^M}{1 - \eta^{M+1}} = \rho`. -/
theorem exists_eta_treeRatioFun {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ M : ℕ, 1 ≤ M ∧ ∃ η : ℝ, 0 < η ∧ η < 1 ∧
      √η * ((1 - η ^ M) / (1 - η ^ (M + 1))) = ρ := by
  obtain ⟨N, hN⟩ := exists_nat_gt (ρ / (1 - ρ))
  let M : ℕ := max N 1
  have hM1 : 1 ≤ M := le_max_right N 1
  have hNM : (N : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (le_max_left N 1)
  have hsub_pos : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hρ_div_lt : ρ / (1 - ρ) < (M : ℝ) := lt_of_lt_of_le hN hNM
  have hρ_lt_mul : ρ < (M : ℝ) * (1 - ρ) := (div_lt_iff₀ hsub_pos).mp hρ_div_lt
  have hM1_pos : 0 < (M : ℝ) + 1 := by positivity
  have hρ_lt_f1 : ρ < (M : ℝ) / ((M : ℝ) + 1) := by
    rw [lt_div_iff₀ hM1_pos]
    linarith
  have hmem : ρ ∈ Set.Ioo (treeRatioFun M 0) (treeRatioFun M 1) := by
    rw [treeRatioFun_zero, treeRatioFun_one]
    exact ⟨hρ0, hρ_lt_f1⟩
  obtain ⟨η, hη, hη_eq⟩ :=
    intermediate_value_Ioo (zero_le_one' ℝ) (continuousOn_treeRatioFun M) hmem
  refine ⟨M, hM1, η, hη.1, hη.2, ?_⟩
  rw [← treeRatioFun_eq_div_one_sub hη.1.le hη.2, hη_eq]

/-! ### Binary words `\mathcal{T}_M` and the level-lexicographic linear order -/

/-- The type `\mathcal{T}_M` of binary words over `Bool` of length at most `M`. -/
@[ext]
structure BinaryWordLe (M : ℕ) : Type where
  /-- Underlying binary word over `Bool`. -/
  val : List Bool
  /-- Length bound `|w| \le M`. -/
  property : val.length ≤ M
  deriving DecidableEq

/-- Standard binary rank mapping a binary word `w` to the positive integer obtained by prepending
a leading `1` bit (`[] \mapsto 1`, `w0 \mapsto 2 r`, `w1 \mapsto 2 r + 1`). -/
def wordBinaryRank (w : List Bool) : ℕ :=
  w.foldl (fun acc b ↦ 2 * acc + if b then 1 else 0) 1

theorem wordBinaryRank_def :
    wordBinaryRank = fun w : List Bool ↦
      w.foldl (fun acc b ↦ 2 * acc + if b then 1 else 0) 1 := by rfl

@[simp, grind =]
theorem wordBinaryRank_nil : wordBinaryRank [] = 1 := by rfl

@[simp, grind =]
theorem wordBinaryRank_concat_false (w : List Bool) :
    wordBinaryRank (w ++ [false]) = 2 * wordBinaryRank w := by
  simp [wordBinaryRank_def]

@[simp, grind =]
theorem wordBinaryRank_concat_true (w : List Bool) :
    wordBinaryRank (w ++ [true]) = 2 * wordBinaryRank w + 1 := by
  simp [wordBinaryRank_def]

private def wordNatVal : List Bool → ℕ
  | [] => 0
  | b :: w => (if b then 1 else 0) * 2 ^ w.length + wordNatVal w

private theorem wordNatVal_lt_two_pow : ∀ w : List Bool, wordNatVal w < 2 ^ w.length
  | [] => by simp [wordNatVal]
  | b :: w => by
    have ih := wordNatVal_lt_two_pow w
    cases b <;> simp [wordNatVal, Nat.pow_succ] <;> omega

private theorem foldl_binary_eq_mul_pow_add : ∀ (w : List Bool) (init : ℕ),
    w.foldl (fun acc b ↦ 2 * acc + if b then 1 else 0) init =
      init * 2 ^ w.length + wordNatVal w
  | [], init => by simp [wordNatVal]
  | b :: w, init => by
    rw [List.foldl_cons, foldl_binary_eq_mul_pow_add w]
    simp only [wordNatVal, List.length_cons, Nat.pow_succ]
    ring

private theorem wordBinaryRank_eq_two_pow_add (w : List Bool) :
    wordBinaryRank w = 2 ^ w.length + wordNatVal w := by
  rw [wordBinaryRank_def]
  simpa using foldl_binary_eq_mul_pow_add w 1

/-- For every binary word `w`, `2 ^ w.length \le wordBinaryRank w < 2 ^ (w.length + 1)`. -/
theorem wordBinaryRank_bounds (w : List Bool) :
    2 ^ w.length ≤ wordBinaryRank w ∧ wordBinaryRank w < 2 ^ (w.length + 1) := by
  rw [wordBinaryRank_eq_two_pow_add, Nat.pow_succ]
  have hlt := wordNatVal_lt_two_pow w
  omega

private def natToBinaryWord (n : ℕ) : List Bool :=
  if n < 2 then
    []
  else
    natToBinaryWord (n / 2) ++ [decide (n % 2 = 1)]
termination_by n

private theorem natToBinaryWord_wordBinaryRank (w : List Bool) :
    natToBinaryWord (wordBinaryRank w) = w := by
  induction w using List.reverseRecOn with
  | nil =>
    rw [wordBinaryRank_nil, natToBinaryWord]
    simp
  | append_singleton u b ih =>
    have hu_pos : 1 ≤ wordBinaryRank u :=
      le_trans Nat.one_le_two_pow (wordBinaryRank_bounds u).1
    cases b
    · rw [wordBinaryRank_concat_false, natToBinaryWord]
      have hdiv : 2 * wordBinaryRank u / 2 = wordBinaryRank u := by omega
      have hmod : decide (2 * wordBinaryRank u % 2 = 1) = false :=
        decide_eq_false (by omega)
      split_ifs with hlt
      · omega
      · rw [hdiv, hmod, ih]
    · rw [wordBinaryRank_concat_true, natToBinaryWord]
      have hdiv : (2 * wordBinaryRank u + 1) / 2 = wordBinaryRank u := by omega
      have hmod : decide ((2 * wordBinaryRank u + 1) % 2 = 1) = true :=
        decide_eq_true (by omega)
      split_ifs with hlt
      · omega
      · rw [hdiv, hmod, ih]

private theorem wordBinaryRank_natToBinaryWord {n : ℕ} (hn : 1 ≤ n) :
    wordBinaryRank (natToBinaryWord n) = n := by
  induction n using Nat.strongRecOn with
  | ind m ihm =>
    rw [natToBinaryWord]
    split_ifs with hlt
    · have hm : m = 1 := by omega
      simp [hm]
    · have hm_div_lt : m / 2 < m := Nat.div_lt_self (by omega) (by omega)
      have hm_div_pos : 1 ≤ m / 2 := by omega
      have ih := ihm (m / 2) hm_div_lt hm_div_pos
      by_cases hmod : m % 2 = 1
      · have hdec : decide (m % 2 = 1) = true := decide_eq_true hmod
        rw [hdec, wordBinaryRank_concat_true, ih]
        omega
      · have hdec : decide (m % 2 = 1) = false := decide_eq_false hmod
        rw [hdec, wordBinaryRank_concat_false, ih]
        omega

/-- `wordBinaryRank` is injective on `List Bool`. -/
theorem wordBinaryRank_injective : Function.Injective wordBinaryRank :=
  Function.LeftInverse.injective natToBinaryWord_wordBinaryRank

instance instLinearOrderBinaryWordLe (M : ℕ) : LinearOrder (BinaryWordLe M) :=
  LinearOrder.lift' (fun w : BinaryWordLe M ↦ wordBinaryRank w.1)
    (fun _ _ h ↦ BinaryWordLe.ext (wordBinaryRank_injective h))

private theorem binaryWordLe_lt_iff_rank {M : ℕ} {u v : BinaryWordLe M} :
    u < v ↔ wordBinaryRank u.1 < wordBinaryRank v.1 := Iff.rfl

private theorem wordNatVal_lt_iff_lex : ∀ {u v : List Bool}, u.length = v.length →
    (wordNatVal u < wordNatVal v ↔ List.Lex (· < ·) u v)
  | [], [], _ => by
    simp only [wordNatVal, lt_self_iff_false, false_iff]
    intro h
    nomatch h
  | a :: u, b :: v, hlen => by
    have hlen' : u.length = v.length := Nat.succ.inj hlen
    have hu := wordNatVal_lt_two_pow u
    have hv := wordNatVal_lt_two_pow v
    cases a <;> cases b
    · simp only [wordNatVal, Bool.false_eq_true, ↓reduceIte, zero_mul, zero_add]
      rw [wordNatVal_lt_iff_lex hlen']
      constructor
      · exact List.Lex.cons
      · intro h
        cases h with
        | rel hr => nomatch hr
        | cons hc => exact hc
    · simp only [wordNatVal, Bool.false_eq_true, ↓reduceIte, zero_mul, zero_add, one_mul]
      constructor
      · intro _
        exact List.Lex.rel (by decide)
      · intro _
        rw [← hlen']
        omega
    · simp only [wordNatVal, Bool.false_eq_true, ↓reduceIte, one_mul, zero_mul, zero_add]
      constructor
      · intro hlt
        rw [hlen'] at hlt
        omega
      · intro h
        cases h with
        | rel hr => nomatch hr
    · simp only [wordNatVal, ↓reduceIte, one_mul]
      have hiff : 2 ^ u.length + wordNatVal u < 2 ^ v.length + wordNatVal v ↔
          wordNatVal u < wordNatVal v := by
        rw [hlen']
        omega
      rw [hiff, wordNatVal_lt_iff_lex hlen']
      constructor
      · exact List.Lex.cons
      · intro h
        cases h with
        | rel hr => nomatch hr
        | cons hc => exact hc

/-- Explicit level-lexicographic characterization of the linear order on `BinaryWordLe M`:
`u < v` holds if and only if `u` is strictly shorter than `v`, or `u` and `v` have equal length
and `u` precedes `v` lexicographically with `false < true`. -/
theorem lt_iff_length_lt_or_lex {M : ℕ} {u v : BinaryWordLe M} :
    u < v ↔ u.1.length < v.1.length ∨ (u.1.length = v.1.length ∧ List.Lex (· < ·) u.1 v.1) := by
  rw [binaryWordLe_lt_iff_rank]
  rcases lt_trichotomy u.1.length v.1.length with hlt | heq | hgt
  · have hpow : 2 ^ (u.1.length + 1) ≤ 2 ^ v.1.length :=
      Nat.pow_le_pow_right (by omega) hlt
    have hu := (wordBinaryRank_bounds u.1).2
    have hv := (wordBinaryRank_bounds v.1).1
    exact iff_of_true (by omega) (Or.inl hlt)
  · rw [wordBinaryRank_eq_two_pow_add u.1, wordBinaryRank_eq_two_pow_add v.1]
    have hiff : 2 ^ u.1.length + wordNatVal u.1 < 2 ^ v.1.length + wordNatVal v.1 ↔
        wordNatVal u.1 < wordNatVal v.1 := by
      rw [heq]
      omega
    rw [hiff, wordNatVal_lt_iff_lex heq]
    simp [heq]
  · have hpow : 2 ^ (v.1.length + 1) ≤ 2 ^ u.1.length :=
      Nat.pow_le_pow_right (by omega) hgt
    have hv := (wordBinaryRank_bounds v.1).2
    have hu := (wordBinaryRank_bounds u.1).1
    refine iff_of_false (by omega) ?_
    rintro (h1 | ⟨h2, _⟩) <;> omega

/-- Length monotonicity of the level-lexicographic order on `BinaryWordLe M`. -/
theorem length_le_of_le {M : ℕ} {u v : BinaryWordLe M} (h : u ≤ v) :
    u.1.length ≤ v.1.length := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · exact le_rfl
  · rcases lt_iff_length_lt_or_lex.mp hlt with h1 | ⟨h2, _⟩ <;> omega

/-- Equivalence between `BinaryWordLe M` and `{n : \mathbb{N} // 1 \le n \land n < 2 ^ (M + 1)}`
given by `wordBinaryRank`. -/
def binaryWordLeEquivIco (M : ℕ) :
    BinaryWordLe M ≃ {n : ℕ // 1 ≤ n ∧ n < 2 ^ (M + 1)} where
  toFun w := ⟨wordBinaryRank w.1,
    le_trans Nat.one_le_two_pow (wordBinaryRank_bounds w.1).1,
    lt_of_lt_of_le (wordBinaryRank_bounds w.1).2
      (Nat.pow_le_pow_right (by omega) (Nat.succ_le_succ w.2))⟩
  invFun n := ⟨natToBinaryWord n.1, by
    have hrank := wordBinaryRank_natToBinaryWord n.2.1
    have hle := (wordBinaryRank_bounds (natToBinaryWord n.1)).1
    have hpow_lt : 2 ^ (natToBinaryWord n.1).length < 2 ^ (M + 1) := by
      linarith [n.2.2]
    have hlt : (natToBinaryWord n.1).length < M + 1 :=
      (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hpow_lt
    omega⟩
  left_inv w := BinaryWordLe.ext (natToBinaryWord_wordBinaryRank w.1)
  right_inv n := Subtype.ext (wordBinaryRank_natToBinaryWord n.2.1)

instance instFintypeBinaryWordLe (M : ℕ) : Fintype (BinaryWordLe M) :=
  Fintype.ofEquiv (Finset.Ico 1 (2 ^ (M + 1)))
    ((Equiv.subtypeEquivRight fun _ ↦ Finset.mem_Ico).trans (binaryWordLeEquivIco M).symm)

/-- The number of binary words of length at most `M` equals `2 ^ (M + 1) - 1`. -/
theorem card_binaryWordLe (M : ℕ) :
    Fintype.card (BinaryWordLe M) = 2 ^ (M + 1) - 1 := by
  have heq : Fintype.card (BinaryWordLe M) = Fintype.card (Finset.Ico 1 (2 ^ (M + 1))) :=
    Fintype.card_congr
      ((binaryWordLeEquivIco M).trans (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_Ico.symm))
  rw [heq, Fintype.card_coe, Nat.card_Ico]

/-! ### Recursive binary-tree weights `\alpha_w` and level squared-sums -/

/-- Recursive tree coefficient `\alpha_w = \lambda \prod_{b \in w} (b ? t : s)` indexed by a
binary word `w : List Bool`. -/
def treeWordWeight (lam s t : ℝ) (w : List Bool) : ℝ :=
  lam * w.foldl (fun acc b ↦ acc * if b then t else s) 1

theorem treeWordWeight_def (lam s t : ℝ) :
    treeWordWeight lam s t = fun w ↦
      lam * w.foldl (fun acc b ↦ acc * if b then t else s) 1 := by rfl

@[simp, grind =]
theorem treeWordWeight_nil (lam s t : ℝ) : treeWordWeight lam s t [] = lam := by
  simp [treeWordWeight_def]

@[simp, grind =]
theorem treeWordWeight_concat_false (lam s t : ℝ) (w : List Bool) :
    treeWordWeight lam s t (w ++ [false]) = s * treeWordWeight lam s t w := by
  simp only [treeWordWeight_def, List.foldl_append, List.foldl_cons, List.foldl_nil,
    Bool.false_eq_true, ↓reduceIte]
  ring

@[simp, grind =]
theorem treeWordWeight_concat_true (lam s t : ℝ) (w : List Bool) :
    treeWordWeight lam s t (w ++ [true]) = t * treeWordWeight lam s t w := by
  simp only [treeWordWeight_def, List.foldl_append, List.foldl_cons, List.foldl_nil, ↓reduceIte]
  ring

/-- Non-negativity of `treeWordWeight lam s t w` when `\lambda, s, t \ge 0`. -/
theorem treeWordWeight_nonneg {lam s t : ℝ} (hlam : 0 ≤ lam) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (w : List Bool) : 0 ≤ treeWordWeight lam s t w := by
  induction w using List.reverseRecOn with
  | nil => simpa using hlam
  | append_singleton u b ih =>
    cases b
    · rw [treeWordWeight_concat_false]
      exact mul_nonneg hs ih
    · rw [treeWordWeight_concat_true]
      exact mul_nonneg ht ih

/-- Sum of `\alpha_w^2` over all words `w \in \mathcal{T}_M` of fixed length `j \le M`. -/
theorem sum_sq_treeWordWeight_level {M j : ℕ} (hj : j ≤ M) (lam s t : ℝ) :
    (∑ w : BinaryWordLe M with w.1.length = j, (treeWordWeight lam s t w.1) ^ 2) =
      lam ^ 2 * (s ^ 2 + t ^ 2) ^ j := by
  induction j with
  | zero =>
    have hfilter :
        ({w : BinaryWordLe M | w.1.length = 0} : Finset (BinaryWordLe M)) =
          {⟨[], Nat.zero_le M⟩} := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        List.length_eq_zero_iff]
      exact ⟨fun h ↦ BinaryWordLe.ext h, fun h ↦ congrArg BinaryWordLe.val h⟩
    rw [hfilter, Finset.sum_singleton]
    simp
  | succ j ih =>
    have hj_le : j ≤ M := Nat.le_of_succ_le hj
    let Sj : Finset (BinaryWordLe M) := {w : BinaryWordLe M | w.1.length = j}
    let Ssucc : Finset (BinaryWordLe M) := {w : BinaryWordLe M | w.1.length = j + 1}
    change (∑ w ∈ Ssucc, (treeWordWeight lam s t w.1) ^ 2) = _
    have hbij :
        (∑ w ∈ Ssucc, (treeWordWeight lam s t w.1) ^ 2) =
          ∑ p ∈ Sj ×ˢ (Finset.univ : Finset Bool),
            (if p.2 then t ^ 2 else s ^ 2) * (treeWordWeight lam s t p.1.1) ^ 2 := by
      symm
      refine Finset.sum_bij
        (fun p hp ↦ ⟨p.1.1 ++ [p.2], by
          have hp1 : p.1.1.length = j := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
          simp [hp1, hj]⟩)
        (fun p hp ↦ by
          have hp1 : p.1.1.length = j := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
          simp [Ssucc, hp1])
        (fun p₁ _ p₂ _ heq ↦ by
          have hval : p₁.1.1 ++ [p₁.2] = p₂.1.1 ++ [p₂.2] := congrArg BinaryWordLe.val heq
          have hinj := List.append_inj' hval rfl
          ext1
          · exact BinaryWordLe.ext hinj.1
          · exact List.singleton_inj.mp hinj.2)
        (fun w hw ↦ by
          have hwlen : w.1.length = j + 1 := (Finset.mem_filter.mp hw).2
          rcases List.eq_nil_or_concat w.1 with hnil | ⟨u, b, hub⟩
          · simp [hnil] at hwlen
          · rw [List.concat_eq_append] at hub
            have hulen : u.length = j := by
              have hlen := congrArg List.length hub
              simp at hlen
              omega
            refine ⟨(⟨u, by omega⟩, b), ?_, BinaryWordLe.ext hub.symm⟩
            simp [Sj, hulen])
        (fun p _ ↦ by
          rcases p with ⟨u, b⟩
          cases b
          · simp [treeWordWeight_concat_false]
            ring
          · simp [treeWordWeight_concat_true]
            ring)
    rw [hbij, Finset.sum_product]
    have hbool : ∀ u ∈ Sj,
        (∑ b : Bool, (if b then t ^ 2 else s ^ 2) * (treeWordWeight lam s t u.1) ^ 2) =
          (treeWordWeight lam s t u.1) ^ 2 * (s ^ 2 + t ^ 2) := by
      intro u _
      rw [Fintype.sum_bool]
      simp
      ring
    rw [Finset.sum_congr rfl hbool, ← Finset.sum_mul]
    have ih' : (∑ w ∈ Sj, (treeWordWeight lam s t w.1) ^ 2) = lam ^ 2 * (s ^ 2 + t ^ 2) ^ j :=
      ih hj_le
    rw [ih', pow_succ]
    ring

/-- Sum of `\alpha_w^2` over all words `w \in \mathcal{T}_M` of length strictly less than `M`. -/
theorem sum_sq_treeWordWeight_lt (M : ℕ) (lam s t : ℝ) :
    (∑ w : BinaryWordLe M with w.1.length < M, (treeWordWeight lam s t w.1) ^ 2) =
      lam ^ 2 * ∑ j ∈ Finset.range M, (s ^ 2 + t ^ 2) ^ j := by
  let Slt : Finset (BinaryWordLe M) := {w : BinaryWordLe M | w.1.length < M}
  change (∑ w ∈ Slt, (treeWordWeight lam s t w.1) ^ 2) = _
  have hfib := (Finset.sum_fiberwise_of_maps_to
    (s := Slt) (t := Finset.range M) (g := fun w : BinaryWordLe M ↦ w.1.length)
    (fun w hw ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hw).2)
    (fun w ↦ (treeWordWeight lam s t w.1) ^ 2)).symm
  rw [hfib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_lt : j < M := Finset.mem_range.mp hj
  have hfeq :
      Finset.filter (fun w : BinaryWordLe M ↦ w.1.length = j) Slt =
        Finset.univ.filter (fun w : BinaryWordLe M ↦ w.1.length = j) := by
    ext w
    simp only [Slt, Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    omega
  rw [hfeq]
  exact sum_sq_treeWordWeight_level hj_lt.le lam s t

/-- Total sum of `\alpha_w^2` over all words `w \in \mathcal{T}_M`. -/
theorem sum_sq_treeWordWeight (M : ℕ) (lam s t : ℝ) :
    (∑ w : BinaryWordLe M, (treeWordWeight lam s t w.1) ^ 2) =
      lam ^ 2 * ∑ j ∈ Finset.range (M + 1), (s ^ 2 + t ^ 2) ^ j := by
  have hfib := (Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (BinaryWordLe M))) (t := Finset.range (M + 1))
    (g := fun w : BinaryWordLe M ↦ w.1.length)
    (fun w _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le w.2))
    (fun w ↦ (treeWordWeight lam s t w.1) ^ 2)).symm
  rw [hfib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  exact sum_sq_treeWordWeight_level hj_le lam s t

/-! ### Ordered symbol universe `\Omega` and order embeddings `A, B, C` -/

/-- The finite symbol universe `\Omega = \{z\} \cup \{a_w, b_w : w \in \mathcal{T}_M\}` for the
binary-tree representation of depth `M`. -/
inductive TreeSymbol (M : ℕ) : Type
  | z : TreeSymbol M
  | a (w : BinaryWordLe M) : TreeSymbol M
  | b (w : BinaryWordLe M) : TreeSymbol M
  deriving DecidableEq

/-- Order-defining rank of `TreeSymbol M` into `Fin 4 ×ₗ BinaryWordLe M`:
`z` comes first, followed by `a_w` (`w0`) and `b_w` (`w1`) ordered by their non-empty child word
`u \in \mathcal{T}_M` for `|w| < M`, then remaining `a_w` (`|w| = M`), then remaining `b_w`
(`|w| = M`). -/
def treeSymbolRank {M : ℕ} : TreeSymbol M → Fin 4 ×ₗ BinaryWordLe M
  | .z => toLex (0, ⟨[], Nat.zero_le M⟩)
  | .a w =>
    if hw : w.1.length < M then
      toLex (1, ⟨w.1 ++ [false], by simp; omega⟩)
    else
      toLex (2, w)
  | .b w =>
    if hw : w.1.length < M then
      toLex (1, ⟨w.1 ++ [true], by simp; omega⟩)
    else
      toLex (3, w)

@[simp, grind =]
theorem treeSymbolRank_z {M : ℕ} :
    treeSymbolRank (TreeSymbol.z : TreeSymbol M) = toLex (0, ⟨[], Nat.zero_le M⟩) := by rfl

@[simp, grind =]
theorem treeSymbolRank_a {M : ℕ} (w : BinaryWordLe M) :
    treeSymbolRank (TreeSymbol.a w) =
      if hw : w.1.length < M then
        toLex (1, ⟨w.1 ++ [false], by simp; omega⟩)
      else
        toLex (2, w) := by rfl

@[simp, grind =]
theorem treeSymbolRank_b {M : ℕ} (w : BinaryWordLe M) :
    treeSymbolRank (TreeSymbol.b w) =
      if hw : w.1.length < M then
        toLex (1, ⟨w.1 ++ [true], by simp; omega⟩)
      else
        toLex (3, w) := by rfl

/-- `treeSymbolRank` is injective on `TreeSymbol M`. -/
theorem treeSymbolRank_injective {M : ℕ} : Function.Injective (treeSymbolRank (M := M)) := by
  intro x y h
  have hfst : (ofLex (treeSymbolRank x)).1 = (ofLex (treeSymbolRank y)).1 :=
    congrArg (fun z ↦ (ofLex z).1) h
  have hsnd : (ofLex (treeSymbolRank x)).2 = (ofLex (treeSymbolRank y)).2 :=
    congrArg (fun z ↦ (ofLex z).2) h
  cases x with
  | z =>
    cases y with
    | z => rfl
    | a u =>
      simp only [treeSymbolRank] at hfst
      split_ifs at hfst <;> nomatch hfst
    | b u =>
      simp only [treeSymbolRank] at hfst
      split_ifs at hfst <;> nomatch hfst
  | a w =>
    cases y with
    | z =>
      simp only [treeSymbolRank] at hfst
      split_ifs at hfst <;> nomatch hfst
    | a u =>
      simp only [treeSymbolRank] at hfst hsnd
      split_ifs at hfst hsnd with hw hu hu
      · have hval : w.1 ++ [false] = u.1 ++ [false] := congrArg BinaryWordLe.val hsnd
        exact congrArg TreeSymbol.a (BinaryWordLe.ext (List.append_inj_left' hval rfl))
      · nomatch hfst
      · nomatch hfst
      · exact congrArg TreeSymbol.a hsnd
    | b u =>
      simp only [treeSymbolRank] at hfst hsnd
      split_ifs at hfst hsnd with hw hu hu
      · have hval : w.1 ++ [false] = u.1 ++ [true] := congrArg BinaryWordLe.val hsnd
        have hfalse := List.append_inj_right' hval rfl
        nomatch hfalse
      · nomatch hfst
      · nomatch hfst
      · nomatch hfst
  | b w =>
    cases y with
    | z =>
      simp only [treeSymbolRank] at hfst
      split_ifs at hfst <;> nomatch hfst
    | a u =>
      simp only [treeSymbolRank] at hfst hsnd
      split_ifs at hfst hsnd with hw hu hu
      · have hval : w.1 ++ [true] = u.1 ++ [false] := congrArg BinaryWordLe.val hsnd
        have hfalse := List.append_inj_right' hval rfl
        nomatch hfalse
      · nomatch hfst
      · nomatch hfst
      · nomatch hfst
    | b u =>
      simp only [treeSymbolRank] at hfst hsnd
      split_ifs at hfst hsnd with hw hu hu
      · have hval : w.1 ++ [true] = u.1 ++ [true] := congrArg BinaryWordLe.val hsnd
        exact congrArg TreeSymbol.b (BinaryWordLe.ext (List.append_inj_left' hval rfl))
      · nomatch hfst
      · nomatch hfst
      · exact congrArg TreeSymbol.b hsnd

instance instLinearOrderTreeSymbol (M : ℕ) : LinearOrder (TreeSymbol M) :=
  LinearOrder.lift' treeSymbolRank treeSymbolRank_injective

/-- Decomposition equivalence between `TreeSymbol M` and
`Unit \oplus (BinaryWordLe M \oplus BinaryWordLe M)`. -/
def treeSymbolEquiv (M : ℕ) :
    TreeSymbol M ≃ Unit ⊕ (BinaryWordLe M ⊕ BinaryWordLe M) where
  toFun
    | .z => .inl ()
    | .a w => .inr (.inl w)
    | .b w => .inr (.inr w)
  invFun
    | .inl () => .z
    | .inr (.inl w) => .a w
    | .inr (.inr w) => .b w
  left_inv x := by cases x <;> rfl
  right_inv y := by rcases y with ⟨⟩ | (w | w) <;> rfl

instance instFintypeTreeSymbol (M : ℕ) : Fintype (TreeSymbol M) :=
  Fintype.ofEquiv (Unit ⊕ (BinaryWordLe M ⊕ BinaryWordLe M)) (treeSymbolEquiv M).symm

/-- The cardinality of `TreeSymbol M` is `2 * |\mathcal{T}_M| + 1`. -/
theorem card_treeSymbol (M : ℕ) :
    Fintype.card (TreeSymbol M) = 2 * Fintype.card (BinaryWordLe M) + 1 := by
  rw [Fintype.card_congr (treeSymbolEquiv M)]
  simp [two_mul, add_comm]

/-- Order embedding `w \mapsto a_w` indexing the subset `A \subseteq \Omega`. -/
def embA {M : ℕ} : BinaryWordLe M ↪o TreeSymbol M :=
  OrderEmbedding.ofStrictMono TreeSymbol.a fun u v huv ↦ by
    change treeSymbolRank (.a u) < treeSymbolRank (.a v)
    have hlen_le : u.1.length ≤ v.1.length := length_le_of_le huv.le
    have hrank_lt : wordBinaryRank u.1 < wordBinaryRank v.1 := huv
    simp only [treeSymbolRank]
    split_ifs with hu hv hv
    · rw [Prod.Lex.toLex_lt_toLex]
      right
      refine ⟨rfl, ?_⟩
      change wordBinaryRank (u.1 ++ [false]) < wordBinaryRank (v.1 ++ [false])
      rw [wordBinaryRank_concat_false, wordBinaryRank_concat_false]
      omega
    · rw [Prod.Lex.toLex_lt_toLex]
      left
      change (1 : Fin 4) < 2
      decide
    · omega
    · rw [Prod.Lex.toLex_lt_toLex]
      exact Or.inr ⟨rfl, huv⟩

@[simp, grind =]
theorem embA_apply {M : ℕ} (w : BinaryWordLe M) : embA w = TreeSymbol.a w := by rfl

/-- Order embedding `w \mapsto b_w` indexing the subset `B \subseteq \Omega`. -/
def embB {M : ℕ} : BinaryWordLe M ↪o TreeSymbol M :=
  OrderEmbedding.ofStrictMono TreeSymbol.b fun u v huv ↦ by
    change treeSymbolRank (.b u) < treeSymbolRank (.b v)
    have hlen_le : u.1.length ≤ v.1.length := length_le_of_le huv.le
    have hrank_lt : wordBinaryRank u.1 < wordBinaryRank v.1 := huv
    simp only [treeSymbolRank]
    split_ifs with hu hv hv
    · rw [Prod.Lex.toLex_lt_toLex]
      right
      refine ⟨rfl, ?_⟩
      change wordBinaryRank (u.1 ++ [true]) < wordBinaryRank (v.1 ++ [true])
      rw [wordBinaryRank_concat_true, wordBinaryRank_concat_true]
      omega
    · rw [Prod.Lex.toLex_lt_toLex]
      left
      change (1 : Fin 4) < 3
      decide
    · omega
    · rw [Prod.Lex.toLex_lt_toLex]
      exact Or.inr ⟨rfl, huv⟩

@[simp, grind =]
theorem embB_apply {M : ℕ} (w : BinaryWordLe M) : embB w = TreeSymbol.b w := by rfl

private def embCList (M : ℕ) (l : List Bool) : TreeSymbol M :=
  match l.reverse with
  | [] => .z
  | false :: r =>
    if hr : r.reverse.length ≤ M then .a ⟨r.reverse, hr⟩ else .z
  | true :: r =>
    if hr : r.reverse.length ≤ M then .b ⟨r.reverse, hr⟩ else .z

private theorem embCList_nil (M : ℕ) : embCList M [] = .z := rfl

private theorem embCList_concat_false {M : ℕ} (w : List Bool) (hw : w.length ≤ M) :
    embCList M (w ++ [false]) = .a ⟨w, hw⟩ := by
  unfold embCList
  simp [hw]

private theorem embCList_concat_true {M : ℕ} (w : List Bool) (hw : w.length ≤ M) :
    embCList M (w ++ [true]) = .b ⟨w, hw⟩ := by
  unfold embCList
  simp [hw]

private theorem treeSymbolRank_embCList {M : ℕ} (u : BinaryWordLe M) :
    treeSymbolRank (embCList M u.1) = if u.1 = [] then toLex (0, u) else toLex (1, u) := by
  rcases List.eq_nil_or_concat u.1 with hnil | ⟨w, b, hwb⟩
  · have hu : u = ⟨[], Nat.zero_le M⟩ := BinaryWordLe.ext hnil
    subst hu
    simp [embCList_nil, treeSymbolRank]
  · rw [List.concat_eq_append] at hwb
    have hw_lt : w.length < M := by
      have hu2 := u.2
      have hlen := congrArg List.length hwb
      simp at hlen
      omega
    cases b
    · have hsub : (⟨w ++ [false], by simp; omega⟩ : BinaryWordLe M) = u :=
        BinaryWordLe.ext hwb.symm
      rw [hwb, embCList_concat_false w hw_lt.le]
      simp [treeSymbolRank, hw_lt, hsub]
    · have hsub : (⟨w ++ [true], by simp; omega⟩ : BinaryWordLe M) = u :=
        BinaryWordLe.ext hwb.symm
      rw [hwb, embCList_concat_true w hw_lt.le]
      simp [treeSymbolRank, hw_lt, hsub]

/-- Order embedding indexing `C = \{z\} \cup \{a_w : |w| < M\} \cup \{b_w : |w| < M\}` by
`[] \mapsto z`, `w0 \mapsto a_w`, and `w1 \mapsto b_w`. -/
def embC {M : ℕ} : BinaryWordLe M ↪o TreeSymbol M :=
  OrderEmbedding.ofStrictMono (fun u ↦ embCList M u.1) fun u v huv ↦ by
    change treeSymbolRank (embCList M u.1) < treeSymbolRank (embCList M v.1)
    rw [treeSymbolRank_embCList, treeSymbolRank_embCList]
    have hv_ne_nil : v.1 ≠ [] := by
      intro hv_nil
      have hv_rank : wordBinaryRank v.1 = 1 := by simp [hv_nil]
      have hu_pos : 1 ≤ wordBinaryRank u.1 :=
        le_trans Nat.one_le_two_pow (wordBinaryRank_bounds u.1).1
      have huv_rank : wordBinaryRank u.1 < wordBinaryRank v.1 := huv
      omega
    have hv_if : (if v.1 = [] then toLex ((0 : Fin 4), v) else toLex (1, v)) = toLex (1, v) :=
      ite_eq_right_iff.mpr fun h ↦ absurd h hv_ne_nil
    rw [hv_if]
    split_ifs with hu_nil
    · rw [Prod.Lex.toLex_lt_toLex]
      left
      change (0 : Fin 4) < 1
      decide
    · rw [Prod.Lex.toLex_lt_toLex]
      exact Or.inr ⟨rfl, huv⟩

@[simp, grind =]
theorem embC_nil {M : ℕ} : embC (⟨[], Nat.zero_le M⟩ : BinaryWordLe M) = TreeSymbol.z := by rfl

@[simp, grind =]
theorem embC_concat_false {M : ℕ} (w : List Bool) (hw : (w ++ [false]).length ≤ M) :
    embC (⟨w ++ [false], hw⟩ : BinaryWordLe M) =
      TreeSymbol.a ⟨w, by simp at hw; omega⟩ := by
  exact embCList_concat_false w (by simp at hw; omega)

@[simp, grind =]
theorem embC_concat_true {M : ℕ} (w : List Bool) (hw : (w ++ [true]).length ≤ M) :
    embC (⟨w ++ [true], hw⟩ : BinaryWordLe M) =
      TreeSymbol.b ⟨w, by simp at hw; omega⟩ := by
  exact embCList_concat_true w (by simp at hw; omega)

private theorem embA_eq_embC_iff {M : ℕ} (w u : BinaryWordLe M) :
    embA w = embC u ↔ u.1 = w.1 ++ [false] := by
  rcases List.eq_nil_or_concat u.1 with hnil | ⟨v, b, hvb⟩
  · have hu : u = ⟨[], Nat.zero_le M⟩ := BinaryWordLe.ext hnil
    rw [hu, embC_nil, embA_apply]
    simp
  · rw [List.concat_eq_append] at hvb
    cases b
    · have hu : u = ⟨v ++ [false], hvb ▸ u.2⟩ := BinaryWordLe.ext hvb
      rw [hu, embC_concat_false, embA_apply]
      dsimp
      constructor
      · intro h
        have hwv : w = ⟨v, _⟩ := TreeSymbol.a.inj h
        rw [congrArg BinaryWordLe.val hwv]
      · intro h
        exact congrArg TreeSymbol.a (BinaryWordLe.ext (List.append_inj_left' h.symm rfl))
    · have hu : u = ⟨v ++ [true], hvb ▸ u.2⟩ := BinaryWordLe.ext hvb
      rw [hu, embC_concat_true, embA_apply]
      dsimp
      constructor
      · intro h
        nomatch h
      · intro h
        have hfalse := List.append_inj_right' h rfl
        nomatch hfalse

private theorem embB_eq_embC_iff {M : ℕ} (w u : BinaryWordLe M) :
    embB w = embC u ↔ u.1 = w.1 ++ [true] := by
  rcases List.eq_nil_or_concat u.1 with hnil | ⟨v, b, hvb⟩
  · have hu : u = ⟨[], Nat.zero_le M⟩ := BinaryWordLe.ext hnil
    rw [hu, embC_nil, embB_apply]
    simp
  · rw [List.concat_eq_append] at hvb
    cases b
    · have hu : u = ⟨v ++ [false], hvb ▸ u.2⟩ := BinaryWordLe.ext hvb
      rw [hu, embC_concat_false, embB_apply]
      dsimp
      constructor
      · intro h
        nomatch h
      · intro h
        have hfalse := List.append_inj_right' h rfl
        nomatch hfalse
    · have hu : u = ⟨v ++ [true], hvb ▸ u.2⟩ := BinaryWordLe.ext hvb
      rw [hu, embC_concat_true, embB_apply]
      dsimp
      constructor
      · intro h
        have hwv : w = ⟨v, _⟩ := TreeSymbol.b.inj h
        rw [congrArg BinaryWordLe.val hwv]
      · intro h
        exact congrArg TreeSymbol.b (BinaryWordLe.ext (List.append_inj_left' h.symm rfl))

/-- The `k`-element subset `A = \{a_w : w \in \mathcal{T}_M\}` of `TreeSymbol M`. -/
def treeSubsetA (M : ℕ) :
    {S : Finset (TreeSymbol M) // S.card = Fintype.card (BinaryWordLe M)} :=
  ⟨Finset.univ.map embA.toEmbedding, (Finset.card_map _).trans Finset.card_univ⟩

theorem treeSubsetA_def (M : ℕ) :
    treeSubsetA M =
      ⟨Finset.univ.map embA.toEmbedding, (Finset.card_map _).trans Finset.card_univ⟩ := by rfl

@[simp, grind =]
theorem coe_treeSubsetA (M : ℕ) : (treeSubsetA M).1 = Finset.univ.map embA.toEmbedding := by rfl

/-- The `k`-element subset `B = \{b_w : w \in \mathcal{T}_M\}` of `TreeSymbol M`. -/
def treeSubsetB (M : ℕ) :
    {S : Finset (TreeSymbol M) // S.card = Fintype.card (BinaryWordLe M)} :=
  ⟨Finset.univ.map embB.toEmbedding, (Finset.card_map _).trans Finset.card_univ⟩

theorem treeSubsetB_def (M : ℕ) :
    treeSubsetB M =
      ⟨Finset.univ.map embB.toEmbedding, (Finset.card_map _).trans Finset.card_univ⟩ := by rfl

@[simp, grind =]
theorem coe_treeSubsetB (M : ℕ) : (treeSubsetB M).1 = Finset.univ.map embB.toEmbedding := by rfl

/-- The `k`-element subset `C = \{z\} \cup \{a_w : |w| < M\} \cup \{b_w : |w| < M\}` of
`TreeSymbol M`. -/
def treeSubsetC (M : ℕ) :
    {S : Finset (TreeSymbol M) // S.card = Fintype.card (BinaryWordLe M)} :=
  ⟨Finset.univ.map embC.toEmbedding, (Finset.card_map _).trans Finset.card_univ⟩

theorem treeSubsetC_def (M : ℕ) :
    treeSubsetC M =
      ⟨Finset.univ.map embC.toEmbedding, (Finset.card_map _).trans Finset.card_univ⟩ := by rfl

@[simp, grind =]
theorem coe_treeSubsetC (M : ℕ) : (treeSubsetC M).1 = Finset.univ.map embC.toEmbedding := by rfl

/-- `A` and `B` are disjoint subsets of `TreeSymbol M`. -/
theorem disjoint_treeSubsetA_treeSubsetB (M : ℕ) :
    Disjoint (treeSubsetA M).1 (treeSubsetB M).1 := by
  rw [Finset.disjoint_left]
  intro x hxA hxB
  rw [treeSubsetA, Finset.mem_map] at hxA
  rw [treeSubsetB, Finset.mem_map] at hxB
  rcases hxA with ⟨w, _, rfl⟩
  rcases hxB with ⟨u, _, h⟩
  change embB u = embA w at h
  rw [embB_apply, embA_apply] at h
  nomatch h

/-- Coefficient vector on `Fin |\mathcal{T}_M|` listing `\alpha_w = treeWordWeight lam s t w.1`
in the level-lexicographic order of `BinaryWordLe M`. -/
noncomputable def treeCoeffVec (M : ℕ) (lam s t : ℝ) :
    Fin (Fintype.card (BinaryWordLe M)) → ℝ :=
  fun j ↦ treeWordWeight lam s t (Fintype.orderIsoFinOfCardEq (BinaryWordLe M) rfl j).1

theorem treeCoeffVec_def (M : ℕ) (lam s t : ℝ) :
    treeCoeffVec M lam s t =
      fun j ↦ treeWordWeight lam s t (Fintype.orderIsoFinOfCardEq (BinaryWordLe M) rfl j).1 := by
  rfl

@[simp, grind =]
theorem treeCoeffVec_apply (M : ℕ) (lam s t : ℝ)
    (j : Fin (Fintype.card (BinaryWordLe M))) :
    treeCoeffVec M lam s t j =
      treeWordWeight lam s t (Fintype.orderIsoFinOfCardEq (BinaryWordLe M) rfl j).1 := by
  rfl

/-- Total squared-sum of `treeCoeffVec M lam s t`. -/
theorem sum_sq_treeCoeffVec (M : ℕ) (lam s t : ℝ) :
    (∑ j : Fin (Fintype.card (BinaryWordLe M)), (treeCoeffVec M lam s t j) ^ 2) =
      lam ^ 2 * ∑ j ∈ Finset.range (M + 1), (s ^ 2 + t ^ 2) ^ j := by
  let e := Fintype.orderIsoFinOfCardEq (BinaryWordLe M) rfl
  have hcomp :
      (∑ j : Fin (Fintype.card (BinaryWordLe M)), (treeCoeffVec M lam s t j) ^ 2) =
        ∑ w : BinaryWordLe M, (treeWordWeight lam s t w.1) ^ 2 :=
    e.toEquiv.sum_comp (fun w : BinaryWordLe M ↦ (treeWordWeight lam s t w.1) ^ 2)
  rw [hcomp, sum_sq_treeWordWeight]

/-- Vanishing of the ordered overlap `\mu_\alpha(A, B) = 0`. -/
theorem orderedOverlapForm_treeSubsetA_treeSubsetB (M : ℕ) (lam s t : ℝ) :
    orderedOverlapForm (treeCoeffVec M lam s t) (treeSubsetA M) (treeSubsetB M) = 0 :=
  orderedOverlapForm_eq_zero_of_disjoint _ (disjoint_treeSubsetA_treeSubsetB M)

/-- Evaluation of the ordered overlap
`\mu_\alpha(A, C) = s \lambda^2 \sum_{j=0}^{M-1} (s^2 + t^2)^j`. -/
theorem orderedOverlapForm_treeSubsetA_treeSubsetC (M : ℕ) (lam s t : ℝ) :
    orderedOverlapForm (treeCoeffVec M lam s t) (treeSubsetA M) (treeSubsetC M) =
      s * (lam ^ 2 * ∑ j ∈ Finset.range M, (s ^ 2 + t ^ 2) ^ j) := by
  have hov := orderedOverlapForm_of_orderEmbedding_comp
    (ι := BinaryWordLe M) (Ω := TreeSymbol M)
    (rfl : Fintype.card (BinaryWordLe M) = Fintype.card (BinaryWordLe M))
    (fun w : BinaryWordLe M ↦ treeWordWeight lam s t w.1) embA embC
  rw [treeSubsetA, treeSubsetC, treeCoeffVec_def, hov]
  refine (Finset.sum_congr rfl fun w _ ↦
    show _ = if w.1.length < M then s * (treeWordWeight lam s t w.1) ^ 2 else 0 from ?_).trans ?_
  · split_ifs with hw
    · let u₀ : BinaryWordLe M := ⟨w.1 ++ [false], by simp; omega⟩
      rw [Finset.sum_eq_single u₀]
      · have heq : embA w = embC u₀ := (embA_eq_embC_iff w u₀).mpr rfl
        simp only [heq, ↓reduceIte]
        change treeWordWeight lam s t w.1 * treeWordWeight lam s t (w.1 ++ [false]) = _
        rw [treeWordWeight_concat_false]
        ring
      · intro u _ hu_ne
        split_ifs with h
        · exact absurd (BinaryWordLe.ext ((embA_eq_embC_iff w u).mp h)) hu_ne
        · rfl
      · intro hmem
        exact absurd (Finset.mem_univ u₀) hmem
    · refine Finset.sum_eq_zero fun u _ ↦ ?_
      split_ifs with h
      · exfalso
        have hu := (embA_eq_embC_iff w u).mp h
        have hlen := congrArg List.length hu
        have hu2 := u.2
        simp at hlen
        omega
      · rfl
  · rw [← Finset.sum_filter, ← Finset.mul_sum]
    congr 1
    exact sum_sq_treeWordWeight_lt M lam s t

/-- Evaluation of the ordered overlap
`\mu_\alpha(B, C) = t \lambda^2 \sum_{j=0}^{M-1} (s^2 + t^2)^j`. -/
theorem orderedOverlapForm_treeSubsetB_treeSubsetC (M : ℕ) (lam s t : ℝ) :
    orderedOverlapForm (treeCoeffVec M lam s t) (treeSubsetB M) (treeSubsetC M) =
      t * (lam ^ 2 * ∑ j ∈ Finset.range M, (s ^ 2 + t ^ 2) ^ j) := by
  have hov := orderedOverlapForm_of_orderEmbedding_comp
    (ι := BinaryWordLe M) (Ω := TreeSymbol M)
    (rfl : Fintype.card (BinaryWordLe M) = Fintype.card (BinaryWordLe M))
    (fun w : BinaryWordLe M ↦ treeWordWeight lam s t w.1) embB embC
  rw [treeSubsetB, treeSubsetC, treeCoeffVec_def, hov]
  refine (Finset.sum_congr rfl fun w _ ↦
    show _ = if w.1.length < M then t * (treeWordWeight lam s t w.1) ^ 2 else 0 from ?_).trans ?_
  · split_ifs with hw
    · let u₀ : BinaryWordLe M := ⟨w.1 ++ [true], by simp; omega⟩
      rw [Finset.sum_eq_single u₀]
      · have heq : embB w = embC u₀ := (embB_eq_embC_iff w u₀).mpr rfl
        simp only [heq, ↓reduceIte]
        change treeWordWeight lam s t w.1 * treeWordWeight lam s t (w.1 ++ [true]) = _
        rw [treeWordWeight_concat_true]
        ring
      · intro u _ hu_ne
        split_ifs with h
        · exact absurd (BinaryWordLe.ext ((embB_eq_embC_iff w u).mp h)) hu_ne
        · rfl
      · intro hmem
        exact absurd (Finset.mem_univ u₀) hmem
    · refine Finset.sum_eq_zero fun u _ ↦ ?_
      split_ifs with h
      · exfalso
        have hu := (embB_eq_embC_iff w u).mp h
        have hlen := congrArg List.length hu
        have hu2 := u.2
        simp at hlen
        omega
      · rfl
  · rw [← Finset.sum_filter, ← Finset.mul_sum]
    congr 1
    exact sum_sq_treeWordWeight_lt M lam s t

/-! ### Main realization theorem in the quarter disk -/

/-- Finite binary-tree representation of ordered overlaps in the quarter disk, additionally
recording the cardinality bound `2 * k \le |\Omega|` implied by disjointness of `A` and `B`. -/
theorem lem_tree_with_card_bound {L p q : ℝ} (hL : 0 < L) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hdisk : p ^ 2 + q ^ 2 < L ^ 2) :
    ∃ (k : ℕ) (_ : 1 ≤ k) (α : Fin k → ℝ) (Ω : Type) (_ : Fintype Ω) (_ : LinearOrder Ω)
      (A B C : {S : Finset Ω // S.card = k}),
      2 * k ≤ Fintype.card Ω ∧
      (∀ j, 0 ≤ α j) ∧
      (∑ j : Fin k, α j ^ 2 = L) ∧
      orderedOverlapForm α A B = 0 ∧
      orderedOverlapForm α A C = p ∧
      orderedOverlapForm α B C = q := by
  by_cases hpq : p ^ 2 + q ^ 2 = 0
  · have hp0 : p = 0 := by nlinarith [sq_nonneg p, sq_nonneg q]
    have hq0 : q = 0 := by nlinarith [sq_nonneg p, sq_nonneg q]
    let A : {S : Finset (Fin 3) // S.card = 1} := ⟨{0}, Finset.card_singleton 0⟩
    let B : {S : Finset (Fin 3) // S.card = 1} := ⟨{1}, Finset.card_singleton 1⟩
    let C : {S : Finset (Fin 3) // S.card = 1} := ⟨{2}, Finset.card_singleton 2⟩
    refine ⟨1, le_rfl, fun _ ↦ √L, Fin 3, inferInstance, inferInstance, A, B, C,
      by decide, fun _ ↦ Real.sqrt_nonneg L, ?_, ?_, ?_, ?_⟩
    · simp [Real.sq_sqrt hL.le]
    · exact orderedOverlapForm_eq_zero_of_disjoint _ (by decide)
    · rw [hp0]
      exact orderedOverlapForm_eq_zero_of_disjoint _ (by decide)
    · rw [hq0]
      exact orderedOverlapForm_eq_zero_of_disjoint _ (by decide)
  · have hpq_pos : 0 < p ^ 2 + q ^ 2 :=
      lt_of_le_of_ne (add_nonneg (sq_nonneg p) (sq_nonneg q)) (Ne.symm hpq)
    let r : ℝ := √(p ^ 2 + q ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hpq_pos
    have hr_sq : r ^ 2 = p ^ 2 + q ^ 2 := Real.sq_sqrt hpq_pos.le
    have hr_lt_L : r < L := by
      have h := Real.sqrt_lt_sqrt hpq_pos.le hdisk
      rwa [Real.sqrt_sq hL.le] at h
    let ρ : ℝ := r / L
    have hρ0 : 0 < ρ := div_pos hr_pos hL
    have hρ1 : ρ < 1 := (div_lt_one hL).mpr hr_lt_L
    obtain ⟨M, _, η, hη0, hη1, hη_eq⟩ := exists_eta_treeRatioFun hρ0 hρ1
    let s : ℝ := p / r * √η
    let t : ℝ := q / r * √η
    have hs0 : 0 ≤ s := mul_nonneg (div_nonneg hp hr_pos.le) (Real.sqrt_nonneg η)
    have ht0 : 0 ≤ t := mul_nonneg (div_nonneg hq hr_pos.le) (Real.sqrt_nonneg η)
    have hst_sq : s ^ 2 + t ^ 2 = η := by
      have hsq : s ^ 2 + t ^ 2 = (p ^ 2 + q ^ 2) / r ^ 2 * (√η) ^ 2 := by
        dsimp [s, t]
        ring
      rw [hsq, ← hr_sq, Real.sq_sqrt hη0.le, div_self (pow_ne_zero 2 hr_pos.ne'), one_mul]
    have hpow_lt : η ^ (M + 1) < 1 := pow_lt_one₀ hη0.le hη1 (Nat.succ_ne_zero M)
    have hden_pos : 0 < 1 - η ^ (M + 1) := sub_pos.mpr hpow_lt
    have hnum_pos : 0 < 1 - η := sub_pos.mpr hη1
    have hlam_rad_pos : 0 < L * ((1 - η) / (1 - η ^ (M + 1))) :=
      mul_pos hL (div_pos hnum_pos hden_pos)
    let lam : ℝ := √(L * ((1 - η) / (1 - η ^ (M + 1))))
    have hlam0 : 0 ≤ lam := Real.sqrt_nonneg _
    have hlam_sq : lam ^ 2 = L * ((1 - η) / (1 - η ^ (M + 1))) :=
      Real.sq_sqrt hlam_rad_pos.le
    let k : ℕ := Fintype.card (BinaryWordLe M)
    have hk_pos : 1 ≤ k := by
      have hne : Nonempty (BinaryWordLe M) := ⟨⟨[], Nat.zero_le M⟩⟩
      exact Fintype.card_pos
    refine ⟨k, hk_pos, treeCoeffVec M lam s t, TreeSymbol M, inferInstance, inferInstance,
      treeSubsetA M, treeSubsetB M, treeSubsetC M, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hcard := card_treeSymbol M
      omega
    · intro j
      rw [treeCoeffVec_apply]
      exact treeWordWeight_nonneg hlam0 hs0 ht0 _
    · rw [sum_sq_treeCoeffVec, hlam_sq, hst_sq]
      have hgeom := geom_sum_mul_neg η (M + 1)
      have hden_ne : 1 - η ^ (M + 1) ≠ 0 := hden_pos.ne'
      have hrew : L * ((1 - η) / (1 - η ^ (M + 1))) * ∑ j ∈ Finset.range (M + 1), η ^ j =
          L * (((∑ j ∈ Finset.range (M + 1), η ^ j) * (1 - η)) / (1 - η ^ (M + 1))) := by ring
      rw [hrew, hgeom, div_self hden_ne, mul_one]
    · exact orderedOverlapForm_treeSubsetA_treeSubsetB M lam s t
    · rw [orderedOverlapForm_treeSubsetA_treeSubsetC, hlam_sq, hst_sq]
      have hgeom := geom_sum_mul_neg η M
      have hrew : s * (L * ((1 - η) / (1 - η ^ (M + 1))) * ∑ j ∈ Finset.range M, η ^ j) =
          p / r * L * (√η * (((∑ j ∈ Finset.range M, η ^ j) * (1 - η)) / (1 - η ^ (M + 1)))) := by
        dsimp [s]
        ring
      rw [hrew, hgeom, hη_eq]
      dsimp [ρ]
      have hr_ne : r ≠ 0 := hr_pos.ne'
      have hL_ne : L ≠ 0 := hL.ne'
      field_simp
    · rw [orderedOverlapForm_treeSubsetB_treeSubsetC, hlam_sq, hst_sq]
      have hgeom := geom_sum_mul_neg η M
      have hrew : t * (L * ((1 - η) / (1 - η ^ (M + 1))) * ∑ j ∈ Finset.range M, η ^ j) =
          q / r * L * (√η * (((∑ j ∈ Finset.range M, η ^ j) * (1 - η)) / (1 - η ^ (M + 1)))) := by
        dsimp [t]
        ring
      rw [hrew, hgeom, hη_eq]
      dsimp [ρ]
      have hr_ne : r ≠ 0 := hr_pos.ne'
      have hL_ne : L ≠ 0 := hL.ne'
      field_simp

/-- Finite binary-tree representation: for `L > 0` and `p, q \ge 0` satisfying
`p ^ 2 + q ^ 2 < L ^ 2`, there exist `k \ge 1`, non-negative coefficients
`\alpha : Fin k \to \mathbb{R}` with `\sum_j \alpha_j^2 = L`, a finite linearly ordered set
`\Omega`, and three `k`-subsets `A, B, C` of `\Omega` such that `\mu_\alpha(A, B) = 0`,
`\mu_\alpha(A, C) = p`, and `\mu_\alpha(B, C) = q`. -/
theorem lem_tree {L p q : ℝ} (hL : 0 < L) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hdisk : p ^ 2 + q ^ 2 < L ^ 2) :
    ∃ (k : ℕ) (_ : 1 ≤ k) (α : Fin k → ℝ) (Ω : Type) (_ : Fintype Ω) (_ : LinearOrder Ω)
      (A B C : {S : Finset Ω // S.card = k}),
      (∀ j, 0 ≤ α j) ∧
      (∑ j : Fin k, α j ^ 2 = L) ∧
      orderedOverlapForm α A B = 0 ∧
      orderedOverlapForm α A C = p ∧
      orderedOverlapForm α B C = q := by
  obtain ⟨k, hk, α, Ω, hfin, hlin, A, B, C, _, hα, hsum, hAB, hAC, hBC⟩ :=
    lem_tree_with_card_bound hL hp hq hdisk
  exact ⟨k, hk, α, Ω, hfin, hlin, A, B, C, hα, hsum, hAB, hAC, hBC⟩

end Papers.arxiv_2604_22090

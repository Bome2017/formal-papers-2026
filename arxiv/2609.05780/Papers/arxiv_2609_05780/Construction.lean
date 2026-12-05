module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Shallit, "An infinite walk in
   $\mathbb{N}^{16}$, using only unit steps, with no three collinear points", arXiv:2609.05780,
   https://arxiv.org/abs/2609.05780. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.WeakAbelian
public import PaperLib.Computability.AutomaticSequence.UniformMorphism
public import TauCeti.Data.Nat.Digits

/-!
# Walk Reformulation and Morphic Construction of the 16-Letter Sequence

This module formalizes Sections 1.1 and 2 of Jeffrey Shallit's preprint
*"An infinite walk in $\mathbb{N}^{16}$, using only unit steps, with no three collinear points"*
(`arXiv:2609.05780`), inside `namespace Papers.arxiv_2609_05780`:

1. **Good words and collinearity-free lattice walks (`prop_walk`)**:
   - `IsGoodWord`: weak-abelian-square-freeness of an infinite sequence `w : ℕ → Fin k`.
   - `walkVertex` and `walkVertexReal`: the standard-basis walk `(P_n)_{n ≥ 0}` in
     $\mathbb{N}^k \subset \mathbb{R}^k$ defined by `P_0 = 0` and
     `P_n = ∑ j < n, E_{b j}`.
   - `prop_walk`, `prop_walk_pi`, `prop_walk_ordered`: `(b_n)_{n ≥ 0}` is good if and only if no
     three distinct vertices of `(P_n)_{n ≥ 0}` are collinear.
2. **Binary digit-sum modulo 4 sequence and 2-uniform morphisms (`prop_morphism`)**:
   - `binDigitSum` ($s_2(n)$), `stateSeq` ($t_n = s_2(n) \bmod 4 \in \mathrm{Fin}\ 4$), `pairWord`
     ($a_n = (t_n, t_{n+1}) \in \mathrm{Fin}\ 4 \times \mathrm{Fin}\ 4$), `relabelEquiv`
     ($\rho(r, s) = 4r + s$), and `goodWord` ($b_n = \rho(a_n) \in \mathrm{Fin}\ 16$).
   - `pairMorphism`: the $2$-uniform morphism $H(r, s) = (r, r^+)(r^+, s)$ on
     $\{0, 1, 2, 3\}^2$, prolongable at $(0, 1)$, with `prop_morphism` proving that `pairWord` is
     its unique fixed point starting with $(0, 1)$ and `pairMorphism_expandWord_infPrefix` proving
     concatenation invariance on every finite prefix.
   - `numericMorphism`: the `16`-letter `2`-uniform morphism
     `(4r + s) ↦ (4r + r^+)(4r^+ + s)`, with `goodWord_eq_fixedPoint` and `table1_rules`
     verifying all `16` substitution rules.

## Source correspondence

- `three2.tex` (`arXiv:2609.05780`):
  - Section 1.1, `\label{prop:walk}`: `IsGoodWord`, `walkVertex`, `walkVertexReal`, `prop_walk`,
    `prop_walk_pi`, `prop_walk_ordered`.
  - Section 2, `\eqref{eq:word}`--`\eqref{eq:state-recursion}`: `binDigitSum`,
    `binDigitSum_two_mul`, `binDigitSum_two_mul_add_one`, `stateSeq`, `stateSeq_two_mul`,
    `stateSeq_two_mul_add_one`, `pairWord`, `relabelEquiv`, `goodWord`.
  - Section 2, `\eqref{eq:morphism}`--`\eqref{eq:numeric-morphism}`,
    `\label{tab1}`: `pairMorphism`, `isProlongable_pairMorphism`, `pairMorphism_step`,
    `pairMorphism_wordBlock_pairWord`, `pairMorphism_expandWord_infPrefix`, `prop_morphism`,
    `unique_fixedPoint_pairMorphism`, `infPrefix_pairWord_two_pow`, `numericMorphism`,
    `numericMorphism_formula`, `goodWord_eq_fixedPoint`, `table1_rules`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_05780

/-! ### 1. Good Sequences and Standard-Basis Walks (`prop:walk`) -/

/-- An infinite sequence `w : ℕ → Fin k` is **good** if it contains no two consecutive nonempty
blocks with identical normalized Parikh vectors. -/
abbrev IsGoodWord {k : ℕ} (w : ℕ → Fin k) : Prop :=
  InfiniteWord.IsWeakAbelianSquareFree w

/-- The standard-basis walk `(P_n)_{n ≥ 0}` in `ℕ^k` associated to `b : ℕ → Fin k`, defined by
`P_0 = 0` and `P_n = ∑ j < n, E_{b j}`. -/
abbrev walkVertex {k : ℕ} (b : ℕ → Fin k) (n : ℕ) : Fin k → ℕ :=
  InfiniteWord.unitStepWalk b n

/-- Real Euclidean embedding of the standard-basis walk `(P_n)_{n ≥ 0}` into
`EuclideanSpace ℝ (Fin k)`. -/
noncomputable abbrev walkVertexReal {k : ℕ} (b : ℕ → Fin k) (n : ℕ) :
    EuclideanSpace ℝ (Fin k) :=
  InfiniteWord.unitStepWalkReal b n

/-- **Walk collinearity equivalence**: the infinite word `(b_n)_{n ≥ 0}` over `{0, ..., k - 1}` is
good if and only if no three distinct vertices of `(P_n)_{n ≥ 0}` are collinear in Euclidean space
`ℝ^k`. -/
theorem prop_walk {k : ℕ} (b : ℕ → Fin k) :
    IsGoodWord b ↔
      ∀ ⦃u v w : EuclideanSpace ℝ (Fin k)⦄,
        u ∈ Set.range (walkVertexReal b) →
        v ∈ Set.range (walkVertexReal b) →
        w ∈ Set.range (walkVertexReal b) →
        u ≠ v → u ≠ w → v ≠ w →
        ¬ Collinear ℝ ({u, v, w} : Set (EuclideanSpace ℝ (Fin k))) :=
  InfiniteWord.isWeakAbelianSquareFree_iff_not_collinear b

/-- Coordinate-space (`Fin k → ℝ`) version of `prop_walk`. -/
theorem prop_walk_pi {k : ℕ} (b : ℕ → Fin k) :
    IsGoodWord b ↔
      ∀ ⦃u v w : Fin k → ℝ⦄,
        u ∈ Set.range (fun n i ↦ (walkVertex b n i : ℝ)) →
        v ∈ Set.range (fun n i ↦ (walkVertex b n i : ℝ)) →
        w ∈ Set.range (fun n i ↦ (walkVertex b n i : ℝ)) →
        u ≠ v → u ≠ w → v ≠ w →
        ¬ Collinear ℝ ({u, v, w} : Set (Fin k → ℝ)) :=
  InfiniteWord.isWeakAbelianSquareFree_iff_not_collinear_pi b

/-- Ordered-triple version of `prop_walk`. -/
theorem prop_walk_ordered {k : ℕ} (b : ℕ → Fin k) :
    IsGoodWord b ↔
      ∀ α β γ : ℕ, α < β → β < γ →
        ¬ Collinear ℝ ({walkVertexReal b α, walkVertexReal b β,
          walkVertexReal b γ} : Set (EuclideanSpace ℝ (Fin k))) :=
  InfiniteWord.isWeakAbelianSquareFree_iff_not_collinear_ordered b

/-! ### 2. Binary Digit-Sum Sequence and Morphisms (`prop:morphism`) -/

/-- The binary digit sum `s_2(n)`, i.e., the number of `1`s in the binary expansion of `n`. -/
def binDigitSum (n : ℕ) : ℕ :=
  (Nat.digits 2 n).sum

/-- Definitional unfolding of `binDigitSum`. -/
theorem binDigitSum_def (n : ℕ) :
    binDigitSum n = (Nat.digits 2 n).sum :=
  rfl

/-- At `n = 0`, the binary digit sum vanishes: `s_2(0) = 0`. -/
@[simp, grind =]
theorem binDigitSum_zero : binDigitSum 0 = 0 := by
  simp [binDigitSum_def]

/-- At `n = 1`, the binary digit sum equals `1`: `s_2(1) = 1`. -/
@[simp, grind =]
theorem binDigitSum_one : binDigitSum 1 = 1 := by
  simp [binDigitSum_def]

/-- Doubling an index preserves the binary digit sum: `s_2(2n) = s_2(n)`. -/
@[simp, grind =]
theorem binDigitSum_two_mul (n : ℕ) : binDigitSum (2 * n) = binDigitSum n := by
  simpa [binDigitSum_def] using Nat.sum_digits_add_mul (b := 2) (j := 0) (by decide) n

/-- Appending binary digit `1` increments the binary digit sum: `s_2(2n + 1) = s_2(n) + 1`. -/
@[simp, grind =]
theorem binDigitSum_two_mul_add_one (n : ℕ) :
    binDigitSum (2 * n + 1) = binDigitSum n + 1 := by
  have h := Nat.sum_digits_add_mul (b := 2) (j := 1) (by decide) n
  rw [add_comm 1 (2 * n), add_comm 1] at h
  exact h

/-- `binDigitSum n` coincides with the count of digit `1` in `Nat.digits 2 n`. -/
theorem binDigitSum_eq_count_one (n : ℕ) :
    binDigitSum n = (Nat.digits 2 n).count 1 := by
  induction n using Nat.binaryRec with
  | zero => simp
  | bit b n ih =>
    cases b
    · have h2 : Nat.bit false n = 2 * n := by simp [Nat.bit]
      rcases eq_or_ne n 0 with rfl | hn0
      · simp
      · rw [h2, binDigitSum_two_mul, ih, show 2 * n = 0 + 2 * n by omega,
          Nat.digits_add 2 (by decide) 0 n (by decide) (Or.inr hn0), List.count_cons]
        simp
    · have h2 : Nat.bit true n = 2 * n + 1 := by simp [Nat.bit]
      rw [h2, binDigitSum_two_mul_add_one, ih, show 2 * n + 1 = 1 + 2 * n by omega,
        Nat.digits_add 2 (by decide) 1 n (by decide) (Or.inl (by decide)), List.count_cons]
      simp

/-- The state sequence `t_n = s_2(n) mod 4` in `{0, 1, 2, 3}` (`Fin 4`). -/
def stateSeq (n : ℕ) : Fin 4 :=
  ⟨binDigitSum n % 4, Nat.mod_lt _ (by decide)⟩

/-- Definitional unfolding of `stateSeq`. -/
theorem stateSeq_def (n : ℕ) :
    stateSeq n = ⟨binDigitSum n % 4, Nat.mod_lt _ (by decide)⟩ :=
  rfl

/-- Initial value `t_0 = 0`. -/
@[simp, grind =]
theorem stateSeq_zero : stateSeq 0 = 0 := by
  decide

/-- First value `t_1 = 1`. -/
@[simp, grind =]
theorem stateSeq_one : stateSeq 1 = 1 := by
  decide

/-- Even recurrence `t_{2n} = t_n`. -/
@[simp, grind =]
theorem stateSeq_two_mul (n : ℕ) : stateSeq (2 * n) = stateSeq n := by
  ext
  simp [stateSeq_def]

/-- Odd recurrence `t_{2n + 1} = t_n + 1` in `Fin 4` (representing `t_n + 1 mod 4`). -/
@[simp, grind =]
theorem stateSeq_two_mul_add_one (n : ℕ) : stateSeq (2 * n + 1) = stateSeq n + 1 := by
  ext
  simp only [stateSeq_def, Fin.val_add, Fin.val_one, binDigitSum_two_mul_add_one]
  omega

/-- The infinite word `a_n = (t_n, t_{n+1})` over the `16`-letter alphabet `{0, 1, 2, 3}^2`. -/
def pairWord (n : ℕ) : Fin 4 × Fin 4 :=
  (stateSeq n, stateSeq (n + 1))

/-- Definitional unfolding of `pairWord`. -/
theorem pairWord_def (n : ℕ) :
    pairWord n = (stateSeq n, stateSeq (n + 1)) :=
  rfl

/-- Initial letter `a_0 = (0, 1)`. -/
@[simp, grind =]
theorem pairWord_zero : pairWord 0 = (0, 1) := by
  decide

/-- The bijective coding `ρ(r, s) = 4r + s` identifying `{0, 1, 2, 3}^2` with `{0, ..., 15}`. -/
def relabelEquiv : Fin 4 × Fin 4 ≃ Fin 16 where
  toFun x := ⟨4 * x.1.1 + x.2.1,
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left x.2.isLt (4 * x.1.1))
      (Nat.add_le_add_right (Nat.mul_le_mul_left 4 (Nat.le_of_lt_succ x.1.isLt)) 4)⟩
  invFun y :=
    (⟨y.1 / 4, Nat.div_lt_of_lt_mul y.isLt⟩, ⟨y.1 % 4, Nat.mod_lt y.1 (Nat.zero_lt_succ 3)⟩)
  left_inv x := by
    ext
    · simp
      omega
    · simp
  right_inv y := by
    ext
    simp only
    omega

/-- Value formula `(ρ(r, s) : ℕ) = 4r + s` for `relabelEquiv`. -/
@[simp, grind =]
theorem relabelEquiv_apply_val (x : Fin 4 × Fin 4) :
    (relabelEquiv x : ℕ) = 4 * x.1.1 + x.2.1 :=
  rfl

/-- First-coordinate inverse formula `(ρ⁻¹(y)).1.1 = y / 4` for `relabelEquiv`. -/
@[simp, grind =]
theorem relabelEquiv_symm_fst_val (y : Fin 16) :
    (relabelEquiv.symm y).1.1 = y.1 / 4 :=
  rfl

/-- Second-coordinate inverse formula `(ρ⁻¹(y)).2.1 = y % 4` for `relabelEquiv`. -/
@[simp, grind =]
theorem relabelEquiv_symm_snd_val (y : Fin 16) :
    (relabelEquiv.symm y).2.1 = y.1 % 4 :=
  rfl

/-- Inverse formula `ρ⁻¹(y) = (y / 4, y % 4)` for `relabelEquiv`. -/
theorem relabelEquiv_symm_apply (y : Fin 16) :
    relabelEquiv.symm y =
      (⟨y.1 / 4, Nat.div_lt_of_lt_mul y.isLt⟩, ⟨y.1 % 4, Nat.mod_lt y.1 (Nat.zero_lt_succ 3)⟩) :=
  rfl

/-- The `16`-letter infinite sequence `b_n = ρ(a_n) = 4 t_n + t_{n+1}` over `{0, ..., 15}`. -/
def goodWord (n : ℕ) : Fin 16 :=
  relabelEquiv (pairWord n)

/-- Definitional unfolding of `goodWord`. -/
theorem goodWord_def (n : ℕ) :
    goodWord n = relabelEquiv (pairWord n) :=
  rfl

/-- Initial value `b_0 = 1`. -/
@[simp, grind =]
theorem goodWord_zero : goodWord 0 = 1 := by
  decide

/-- Explicit numerical formula `(b_n : ℕ) = 4 * (t_n : ℕ) + (t_{n+1} : ℕ)`. -/
theorem goodWord_val (n : ℕ) :
    (goodWord n : ℕ) = 4 * (stateSeq n : ℕ) + (stateSeq (n + 1) : ℕ) :=
  rfl

/-- The first `16` letters of `goodWord` match `1, 5, 6, 9, 6, 10, 11, 13, 6, 10, 11, 14, 11, 15,
12, 1`. -/
theorem goodWord_prefix_16 :
    (List.range 16).map (fun n ↦ (goodWord n : ℕ)) =
      [1, 5, 6, 9, 6, 10, 11, 13, 6, 10, 11, 14, 11, 15, 12, 1] := by
  decide

/-- The first `32` letters of `goodWord` match the displayed prefix in Section 2 of the paper. -/
theorem goodWord_prefix_32 :
    (List.range 32).map (fun n ↦ (goodWord n : ℕ)) =
      [1, 5, 6, 9, 6, 10, 11, 13, 6, 10, 11, 14, 11, 15, 12, 1,
       6, 10, 11, 14, 11, 15, 12, 2, 11, 15, 12, 3, 12, 0, 1, 5] := by
  decide

/-- The `2`-uniform morphism `H(r, s) = (r, r^+)(r^+, s)` on `{0, 1, 2, 3}^2`. -/
def pairMorphism : TauCeti.UniformMorphism 2 (Fin 4 × Fin 4) where
  block x d := if d = 0 then (x.1, x.1 + 1) else (x.1 + 1, x.2)

/-- Definitional unfolding of `pairMorphism`. -/
theorem pairMorphism_def :
    pairMorphism = ⟨fun x d ↦ if d = 0 then (x.1, x.1 + 1) else (x.1 + 1, x.2)⟩ :=
  rfl

/-- Word-block formula `H(r, s) = [(r, r + 1), (r + 1, s)]`. -/
@[simp, grind =]
theorem pairMorphism_wordBlock (r s : Fin 4) :
    pairMorphism.wordBlock (r, s) = [(r, r + 1), (r + 1, s)] := by
  simp [TauCeti.UniformMorphism.wordBlock_def, List.finRange, pairMorphism_def]

/-- `pairMorphism` is prolongable at `(0, 1)`: the first letter of `H(0, 1)` is `(0, 1)`. -/
theorem isProlongable_pairMorphism : pairMorphism.IsProlongable (0, 1) := by
  rw [TauCeti.UniformMorphism.isProlongable_iff]
  rfl

/-- Single-letter substitution law on `pairWord`: `H(a_n) = a_{2n} a_{2n + 1}` for every `n`. -/
theorem pairMorphism_step (n : ℕ) :
    pairMorphism.block (pairWord n) 0 = pairWord (2 * n) ∧
      pairMorphism.block (pairWord n) 1 = pairWord (2 * n + 1) := by
  constructor
  · ext <;> simp [pairMorphism_def, pairWord_def]
  · ext
    · simp [pairMorphism_def, pairWord_def]
    · have h2 : 2 * n + 1 + 1 = 2 * (n + 1) := by omega
      simp [pairMorphism_def, pairWord_def, h2]

/-- Word-block identity `H(a_n) = [a_{2n}, a_{2n + 1}]` for all `n : ℕ`. -/
theorem pairMorphism_wordBlock_pairWord (n : ℕ) :
    pairMorphism.wordBlock (pairWord n) = [pairWord (2 * n), pairWord (2 * n + 1)] := by
  rw [pairMorphism_wordBlock]
  have h0 : (pairWord n).1 = (pairWord (2 * n)).1 := by simp [pairWord_def]
  have h1 : (pairWord n).1 + 1 = (pairWord (2 * n)).2 := by simp [pairWord_def]
  have h2 : (pairWord n).1 + 1 = (pairWord (2 * n + 1)).1 := by simp [pairWord_def]
  have h3 : (pairWord n).2 = (pairWord (2 * n + 1)).2 := by
    have h2n : 2 * n + 1 + 1 = 2 * (n + 1) := by omega
    simp [pairWord_def, h2n]
  rw [← Prod.eta (pairWord (2 * n)), ← Prod.eta (pairWord (2 * n + 1))]
  congr 1
  · exact Prod.ext h0 h1
  · congr 1
    exact Prod.ext h2 h3

/-- Prefix concatenation invariance: applying `pairMorphism.expandWord` to the prefix
`a_0 ... a_{n-1}` yields the prefix `a_0 ... a_{2n-1}` of length `2n`. -/
theorem pairMorphism_expandWord_infPrefix (n : ℕ) :
    pairMorphism.expandWord (List.infPrefix pairWord n) = List.infPrefix pairWord (2 * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hmul : 2 * (n + 1) = 2 * n + 1 + 1 := by omega
    rw [List.infPrefix_succ, TauCeti.UniformMorphism.expandWord_append, ih,
      TauCeti.UniformMorphism.expandWord_singleton, pairMorphism_wordBlock_pairWord, hmul,
      List.infPrefix_succ, List.infPrefix_succ, List.append_assoc]
    rfl

/-- **Fixed-point characterization**: `pairWord` equals the canonical morphic fixed point
`pairMorphism.fixedPoint (0, 1)`. -/
theorem prop_morphism : pairWord = pairMorphism.fixedPoint (0, 1) := by
  rw [isProlongable_pairMorphism.eq_fixedPoint_iff (by decide : 2 ≤ 2)]
  refine ⟨pairWord_zero, fun n d ↦ ?_⟩
  obtain ⟨v, hv⟩ := d
  rcases v with _ | _ | v
  · exact (pairMorphism_step n).1.symm
  · exact (pairMorphism_step n).2.symm
  · omega

/-- Uniqueness of the fixed point of `pairMorphism` starting with `(0, 1)`. -/
theorem unique_fixedPoint_pairMorphism (w : ℕ → Fin 4 × Fin 4) (hw0 : w 0 = (0, 1))
    (hwstep : ∀ n : ℕ, w (2 * n) = pairMorphism.block (w n) 0 ∧
      w (2 * n + 1) = pairMorphism.block (w n) 1) :
    w = pairWord := by
  rw [prop_morphism, isProlongable_pairMorphism.eq_fixedPoint_iff (by decide : 2 ≤ 2)]
  refine ⟨hw0, fun n d ↦ ?_⟩
  obtain ⟨v, hv⟩ := d
  rcases v with _ | _ | v
  · exact (hwstep n).1
  · exact (hwstep n).2
  · omega

/-- Every `2^j`-length prefix of `pairWord` equals the `j`-th iterate `H^j(0, 1)`. -/
theorem infPrefix_pairWord_two_pow (j : ℕ) :
    List.infPrefix pairWord (2 ^ j) = pairMorphism.iterWord (0, 1) j := by
  rw [prop_morphism, isProlongable_pairMorphism.iterWord_eq_map_range (by decide : 2 ≤ 2) j,
    List.infPrefix_def]

/-- Each iterated block `H^j(0, 1)` is a prefix of `H^{j+1}(0, 1)`. -/
theorem iterWord_pairMorphism_isPrefix_succ (j : ℕ) :
    pairMorphism.iterWord (0, 1) j <+: pairMorphism.iterWord (0, 1) (j + 1) :=
  isProlongable_pairMorphism.iterWord_isPrefix_succ (by decide : 2 ≤ 2) j

/-- The `16`-letter `2`-uniform morphism obtained by conjugating `pairMorphism` by `relabelEquiv`.
-/
def numericMorphism : TauCeti.UniformMorphism 2 (Fin 16) where
  block y d := relabelEquiv (pairMorphism.block (relabelEquiv.symm y) d)

/-- Definitional unfolding of `numericMorphism`. -/
theorem numericMorphism_def :
    numericMorphism =
      ⟨fun y d ↦ relabelEquiv (pairMorphism.block (relabelEquiv.symm y) d)⟩ :=
  rfl

/-- Explicit substitution rule `(4r + s) ↦ (4r + r^+)(4r^+ + s)` for `numericMorphism`. -/
theorem numericMorphism_formula (r s : Fin 4) :
    numericMorphism.wordBlock (relabelEquiv (r, s)) =
      [relabelEquiv (r, r + 1), relabelEquiv (r + 1, s)] := by
  rw [TauCeti.UniformMorphism.wordBlock_def, numericMorphism_def]
  simp [List.finRange_succ, pairMorphism_def]

/-- `numericMorphism` is prolongable at letter `1 = ρ(0, 1)`. -/
theorem isProlongable_numericMorphism : numericMorphism.IsProlongable 1 := by
  rw [TauCeti.UniformMorphism.isProlongable_iff]
  rfl

/-- The `16`-letter sequence `goodWord` is the fixed point of `numericMorphism` starting with `1`.
-/
theorem goodWord_eq_fixedPoint : goodWord = numericMorphism.fixedPoint 1 := by
  rw [isProlongable_numericMorphism.eq_fixedPoint_iff (by decide : 2 ≤ 2)]
  refine ⟨goodWord_zero, fun n d ↦ ?_⟩
  simp only [goodWord_def, numericMorphism_def, Equiv.symm_apply_apply]
  congr 1
  obtain ⟨v, hv⟩ := d
  rcases v with _ | _ | v
  · exact (pairMorphism_step n).1.symm
  · exact (pairMorphism_step n).2.symm
  · omega

/-- Verification of all `16` substitution rules of `numericMorphism` over `{0, ..., 15}`. -/
theorem table1_rules :
    (List.finRange 16).map (fun a ↦ (a.1, (numericMorphism.wordBlock a).map Fin.val)) =
      [(0, [1, 4]), (1, [1, 5]), (2, [1, 6]), (3, [1, 7]),
       (4, [6, 8]), (5, [6, 9]), (6, [6, 10]), (7, [6, 11]),
       (8, [11, 12]), (9, [11, 13]), (10, [11, 14]), (11, [11, 15]),
       (12, [12, 0]), (13, [12, 1]), (14, [12, 2]), (15, [12, 3])] := by
  simp only [TauCeti.UniformMorphism.wordBlock_def, List.finRange_succ, List.finRange_zero,
    numericMorphism_def, pairMorphism_def, Fin.isValue, List.map_cons, List.map_nil,
    relabelEquiv_apply_val]
  decide

end Papers.arxiv_2609_05780

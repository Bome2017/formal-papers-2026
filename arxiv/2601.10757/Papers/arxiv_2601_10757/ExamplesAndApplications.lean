module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenichi Takemura, "Rank Duality of
   Circulant Matrices from Primitive Roots", arXiv:2601.10757 (v1),
   https://arxiv.org/abs/2601.10757. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_10757.RankDuality
public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Numerical Examples, Coding-Theoretic & Spectral Applications, and Smith Normal Form

Formalizes Sections 5, 6, and 7 of Kenichi Takemura, *Rank Duality of Circulant Matrices from
Primitive Roots* (`arXiv:2601.10757v1`).

## Main declarations

- `primRootSeq_five_two`, `primRootCirculantNat_five_two`, `rank_primRootCirculantReal_five_two`,
  `rank_primRootCirculantZMod_five_two`: explicit $p = 5, g = 2$ sequence $(1, 2, 4, 3)$,
  $4 \times 4$ circulant matrix $T_5$, $\mathrm{rank}_{\mathbb{R}}(T_5) = 3$, and
  $\mathrm{rank}_{\mathbb{F}_5}(T_5) = 1$ (Section 5).
- `isPrimitiveRoot_three_mod_seven`, `primRootSeq_seven_three`,
  `rank_primRootCirculantReal_seven_three`, `rank_primRootCirculantZMod_seven_three`: small-prime
  verification at $p = 7, g = 3$ with sequence $(1, 3, 2, 6, 4, 5)$,
  $\mathrm{rank}_{\mathbb{R}}(T_7) = 4$, and $\mathrm{rank}_{\mathbb{F}_7}(T_7) = 1$ (Section 5 &
  Section 7).
- `isPrimitiveRoot_two_mod_eleven`, `primRootSeq_eleven_two`,
  `rank_primRootCirculantReal_eleven_two`, `rank_primRootCirculantZMod_eleven_two`: small-prime
  verification at $p = 11, g = 2$ with sequence $(1, 2, 4, 8, 5, 10, 9, 7, 3, 6)$,
  $\mathrm{rank}_{\mathbb{R}}(T_{11}) = 6$, and $\mathrm{rank}_{\mathbb{F}_{11}}(T_{11}) = 1$
  (Section 5 & Section 7).
- `primRootCodeZMod`, `finrank_primRootCodeZMod`, `mem_primRootCodeZMod_iff`,
  `hammingNorm_eq_sub_one_of_mem_primRootCodeZMod`,
  `hammingDist_eq_sub_one_of_mem_primRootCodeZMod`, `primRootCodeZMod_five_two_mem_iff`,
  `primRootCodeZMod_five_two_hammingNorm`, `primRootCodeZMod_five_two_hammingDist`,
  `rank_blockDiagonal_primRootCirculantZMod`, `blockDiagonalPrimRootCodeZMod`,
  `finrank_blockDiagonalPrimRootCodeZMod`,
  `hammingNorm_block_eq_sub_one_of_mem_blockDiagonalPrimRootCodeZMod`: 1-dimensional linear code
  over $\mathbb{F}_p$ with minimum distance $p - 1$ and $m$-copy block-diagonal code of
  dimension $m$ whose nonzero blocks have full Hamming weight $p - 1$ (Section 6.1).
- `finrank_ker_primRootCirculantReal`, `card_zero_primRootCirculantEigenvalues`,
  `rank_blockDiagonal_primRootCirculantReal`,
  `finrank_ker_blockDiagonal_primRootCirculantReal`: zero-eigenspace dimension and zero-eigenvalue
  multiplicity $(p - 3) / 2$ of $T_p$, and rank $m(p + 1)/2$ and nullity $m(p - 3)/2$ for $m$-block
  concatenations (Section 6.2).
- `smithNormalForm_witness_five_two`, `smithNormalForm_witness_seven_three`,
  `smithNormalForm_witness_eleven_two`, `smithNormalFormConjecture`,
  `standing_hypotheses_witness`: unimodular integer equivalences for $p = 5, 7, 11$, the general
  Smith normal form conjecture for odd primes (Section 7), and a standing-hypothesis witness.

## Source correspondence

- `main.tex` (Section 5, lines 240–263; Section 6.1, lines
  266–285; Section 6.2, lines 286–302; Section 7, lines 321–346)

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2601_10757

open Finset Matrix

/-! ### Section 5: Explicit examples ($p = 5, g = 2$, $p = 7, g = 3$, and $p = 11, g = 2$) -/

section NumericalExamples

/-- **Section 5** (`main.tex:246`): for $p = 5$ and $g = 2$, the primitive-root residue sequence
is $(a_0, a_1, a_2, a_3) = (1, 2, 4, 3)$. -/
theorem primRootSeq_five_two :
    primRootSeq 5 (⟨2, 3, rfl, rfl⟩ : (ZMod 5)ˣ) = ![1, 2, 4, 3] := by
  ext i
  fin_cases i <;> decide

/-- **Section 5** (`main.tex:248–253`): for $p = 5$ and $g = 2$, the circulant matrix is
$$T_5 = \begin{pmatrix} 1 & 2 & 4 & 3 \\ 3 & 1 & 2 & 4 \\ 4 & 3 & 1 & 2 \\ 2 & 4 & 3 & 1
\end{pmatrix}.$$ -/
theorem primRootCirculantNat_five_two :
    primRootCirculantNat 5 (⟨2, 3, rfl, rfl⟩ : (ZMod 5)ˣ) =
      Matrix.of ![![1, 2, 4, 3], ![3, 1, 2, 4], ![4, 3, 1, 2], ![2, 4, 3, 1]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- **Section 5** (`main.tex:257`): $\mathrm{rank}_{\mathbb{R}}(T_5) = 3 = (5 + 1) / 2$. -/
theorem rank_primRootCirculantReal_five_two :
    (primRootCirculantReal 5 (⟨2, 3, rfl, rfl⟩ : (ZMod 5)ˣ)).rank = 3 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact rank_primRootCirculantReal (by decide) isPrimitiveRoot_two_mod_five

/-- **Section 5** (`main.tex:257`): $\mathrm{rank}_{\mathbb{F}_5}(T_5) = 1$. -/
theorem rank_primRootCirculantZMod_five_two :
    (primRootCirculantZMod 5 (⟨2, 3, rfl, rfl⟩ : (ZMod 5)ˣ)).rank = 1 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact rank_primRootCirculantZMod isPrimitiveRoot_two_mod_five

/-- The residue class $3 \in (\mathbb{Z}/7\mathbb{Z})^\times$ is a primitive root modulo $7$. -/
theorem isPrimitiveRoot_three_mod_seven :
    IsPrimitiveRoot (⟨3, 5, rfl, rfl⟩ : (ZMod 7)ˣ) 6 := by
  let g : (ZMod 7)ˣ := ⟨3, 5, rfl, rfl⟩
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨by decide, fun l hl ↦ ?_⟩
  have hmod : l % 6 < 6 := Nat.mod_lt l (by decide)
  have hpow : g ^ (l % 6) = 1 := by
    have h6 : g ^ 6 = 1 := by decide
    have hdecomp : g ^ l = g ^ (l % 6) * (g ^ 6) ^ (l / 6) := by
      rw [← pow_mul, ← pow_add, Nat.mod_add_div]
    rw [hdecomp, h6, one_pow, mul_one] at hl
    exact hl
  have hrem : l % 6 = 0 := by
    have h0 : l % 6 = 0 ∨ l % 6 = 1 ∨ l % 6 = 2 ∨ l % 6 = 3 ∨ l % 6 = 4 ∨ l % 6 = 5 := by
      omega
    rcases h0 with h | h | h | h | h | h
    · exact h
    · rw [h] at hpow; exact absurd hpow (by decide)
    · rw [h] at hpow; exact absurd hpow (by decide)
    · rw [h] at hpow; exact absurd hpow (by decide)
    · rw [h] at hpow; exact absurd hpow (by decide)
    · rw [h] at hpow; exact absurd hpow (by decide)
  exact Nat.dvd_of_mod_eq_zero hrem

/-- **Section 5 & Section 7** (`main.tex:262, 334`): for $p = 7$ and $g = 3$, the residue sequence
is $(1, 3, 2, 6, 4, 5)$. -/
theorem primRootSeq_seven_three :
    primRootSeq 7 (⟨3, 5, rfl, rfl⟩ : (ZMod 7)ˣ) = ![1, 3, 2, 6, 4, 5] := by
  ext i
  fin_cases i <;> decide

/-- **Section 5** (`main.tex:262`): $\mathrm{rank}_{\mathbb{R}}(T_7) = 4 = (7 + 1) / 2$. -/
theorem rank_primRootCirculantReal_seven_three :
    (primRootCirculantReal 7 (⟨3, 5, rfl, rfl⟩ : (ZMod 7)ˣ)).rank = 4 := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact rank_primRootCirculantReal (by decide) isPrimitiveRoot_three_mod_seven

/-- **Section 5** (`main.tex:262`): $\mathrm{rank}_{\mathbb{F}_7}(T_7) = 1$. -/
theorem rank_primRootCirculantZMod_seven_three :
    (primRootCirculantZMod 7 (⟨3, 5, rfl, rfl⟩ : (ZMod 7)ˣ)).rank = 1 := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact rank_primRootCirculantZMod isPrimitiveRoot_three_mod_seven

/-- The residue class $2 \in (\mathbb{Z}/11\mathbb{Z})^\times$ is a primitive root modulo $11$. -/
theorem isPrimitiveRoot_two_mod_eleven :
    IsPrimitiveRoot (⟨2, 6, rfl, rfl⟩ : (ZMod 11)ˣ) 10 := by
  let g : (ZMod 11)ˣ := ⟨2, 6, rfl, rfl⟩
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨by decide, fun l hl ↦ ?_⟩
  have hmod : l % 10 < 10 := Nat.mod_lt l (by decide)
  have hpow : g ^ (l % 10) = 1 := by
    have h10 : g ^ 10 = 1 := by decide
    have hdecomp : g ^ l = g ^ (l % 10) * (g ^ 10) ^ (l / 10) := by
      rw [← pow_mul, ← pow_add, Nat.mod_add_div]
    rw [hdecomp, h10, one_pow, mul_one] at hl
    exact hl
  have hrem : l % 10 = 0 := by
    have h0 : l % 10 = 0 ∨ l % 10 = 1 ∨ l % 10 = 2 ∨ l % 10 = 3 ∨ l % 10 = 4 ∨
        l % 10 = 5 ∨ l % 10 = 6 ∨ l % 10 = 7 ∨ l % 10 = 8 ∨ l % 10 = 9 := by
      omega
    rcases h0 with h | h | h | h | h | h | h | h | h | h
    · exact h
    · rw [h] at hpow; exact absurd hpow (by decide)
    · rw [h] at hpow; exact absurd hpow (by decide)
    · rw [h] at hpow; exact absurd hpow (by decide)
    · rw [h] at hpow; exact absurd hpow (by decide)
    · rw [h] at hpow; exact absurd hpow (by decide)
    · rw [h] at hpow; exact absurd hpow (by decide)
    · rw [h] at hpow; exact absurd hpow (by decide)
    · rw [h] at hpow; exact absurd hpow (by decide)
    · rw [h] at hpow; exact absurd hpow (by decide)
  exact Nat.dvd_of_mod_eq_zero hrem

/-- **Section 5 & Section 7** (`main.tex:262, 335`): for $p = 11$ and $g = 2$, the residue
sequence is $(1, 2, 4, 8, 5, 10, 9, 7, 3, 6)$. -/
theorem primRootSeq_eleven_two :
    primRootSeq 11 (⟨2, 6, rfl, rfl⟩ : (ZMod 11)ˣ) = ![1, 2, 4, 8, 5, 10, 9, 7, 3, 6] := by
  ext i
  fin_cases i <;> decide

/-- **Section 5** (`main.tex:262`): $\mathrm{rank}_{\mathbb{R}}(T_{11}) = 6 = (11 + 1) / 2$. -/
theorem rank_primRootCirculantReal_eleven_two :
    (primRootCirculantReal 11 (⟨2, 6, rfl, rfl⟩ : (ZMod 11)ˣ)).rank = 6 := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  exact rank_primRootCirculantReal (by decide) isPrimitiveRoot_two_mod_eleven

/-- **Section 5** (`main.tex:262`): $\mathrm{rank}_{\mathbb{F}_{11}}(T_{11}) = 1$. -/
theorem rank_primRootCirculantZMod_eleven_two :
    (primRootCirculantZMod 11 (⟨2, 6, rfl, rfl⟩ : (ZMod 11)ˣ)).rank = 1 := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  exact rank_primRootCirculantZMod isPrimitiveRoot_two_mod_eleven

end NumericalExamples

/-! ### Section 6.1: Coding-theoretic properties over $\mathbb{F}_p$ -/

section CodingTheory

/-- The linear code $C \subseteq \mathbb{F}_p^{p-1}$ generated by the rows of $T_p \bmod p$,
defined as the range of `(primRootCirculantZMod p g)ᵀ.mulVecLin`. -/
noncomputable def primRootCodeZMod (p : ℕ) (g : (ZMod p)ˣ) :
    Submodule (ZMod p) (Fin (p - 1) → ZMod p) :=
  LinearMap.range (primRootCirculantZMod p g)ᵀ.mulVecLin

/-- Definitional unfolding of `primRootCodeZMod`. -/
theorem primRootCodeZMod_def (p : ℕ) (g : (ZMod p)ˣ) :
    primRootCodeZMod p g = LinearMap.range (primRootCirculantZMod p g)ᵀ.mulVecLin := by rfl

/-- **Section 6.1 (code dimension)** (`main.tex:267–268`): the linear code generated by
$T_p \bmod p$ has dimension $1$ over $\mathbb{F}_p$. -/
theorem finrank_primRootCodeZMod {p : ℕ} [Fact p.Prime] {g : (ZMod p)ˣ}
    (hg : IsPrimitiveRoot g (p - 1)) :
    Module.finrank (ZMod p) (primRootCodeZMod p g) = 1 := by
  change (primRootCirculantZMod p g)ᵀ.rank = 1
  rw [Matrix.rank_transpose]
  exact rank_primRootCirculantZMod hg

/-- **Section 6.1 (codeword characterization)** (`main.tex:268–270`): a vector
$w \in \mathbb{F}_p^{p-1}$ belongs to the linear code generated by $T_p \bmod p$ if and only if
$w = c \cdot R_1$ for some $c \in \mathbb{F}_p$, where $R_1 = (1, g, \dots, g^{p-2})$. -/
theorem mem_primRootCodeZMod_iff {p : ℕ} [Fact p.Prime] {g : (ZMod p)ˣ}
    (hg : IsPrimitiveRoot g (p - 1)) (w : Fin (p - 1) → ZMod p) :
    w ∈ primRootCodeZMod p g ↔ ∃ c : ZMod p, w = c • primRootFirstRowZMod p g := by
  rw [primRootCodeZMod, LinearMap.mem_range]
  constructor
  · rintro ⟨v, rfl⟩
    refine ⟨∑ i : Fin (p - 1), v i * (((g⁻¹) ^ i.1 : (ZMod p)ˣ) : ZMod p), ?_⟩
    ext j
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, Matrix.transpose_apply, dotProduct,
      Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hrow := congrFun (primRootCirculantZMod_row_eq_smul hg i) j
    simp only [Pi.smul_apply, smul_eq_mul] at hrow
    rw [hrow]
    ring
  · rintro ⟨c, rfl⟩
    have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt
    have : NeZero (p - 1) := ⟨hp1.ne'⟩
    refine ⟨Pi.single 0 c, ?_⟩
    ext j
    simp [primRootCirculantZMod_apply, primRootFirstRowZMod_apply]

/-- **Section 6.1 (full Hamming weight)** (`main.tex:272–273`): every nonzero codeword in
`primRootCodeZMod p g` has full Hamming weight $p - 1$ (so the code has minimum distance
$p - 1$). -/
theorem hammingNorm_eq_sub_one_of_mem_primRootCodeZMod {p : ℕ} [Fact p.Prime] {g : (ZMod p)ˣ}
    (hg : IsPrimitiveRoot g (p - 1)) {w : Fin (p - 1) → ZMod p}
    (hw : w ∈ primRootCodeZMod p g) (hw0 : w ≠ 0) :
    hammingNorm w = p - 1 := by
  obtain ⟨c, rfl⟩ := (mem_primRootCodeZMod_iff hg w).mp hw
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hw0 (zero_smul _ _)
  rw [hammingNorm]
  have hfilter : Finset.univ.filter (fun j : Fin (p - 1) ↦ (c • primRootFirstRowZMod p g) j ≠ 0) =
      Finset.univ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Pi.smul_apply,
      primRootFirstRowZMod_apply, smul_eq_mul, mul_ne_zero_iff]
    exact ⟨hc0, Units.ne_zero _⟩
  rw [hfilter, Finset.card_univ, Fintype.card_fin]

/-- **Section 6.1 (pairwise Hamming distance)** (`main.tex:272–273`): any two distinct codewords
in `primRootCodeZMod p g` have Hamming distance $p - 1$. -/
theorem hammingDist_eq_sub_one_of_mem_primRootCodeZMod {p : ℕ} [Fact p.Prime] {g : (ZMod p)ˣ}
    (hg : IsPrimitiveRoot g (p - 1)) {u v : Fin (p - 1) → ZMod p}
    (hu : u ∈ primRootCodeZMod p g) (hv : v ∈ primRootCodeZMod p g) (huv : u ≠ v) :
    hammingDist u v = p - 1 := by
  rw [hammingDist_eq_hammingNorm]
  have hmem : -u + v ∈ primRootCodeZMod p g :=
    (primRootCodeZMod p g).add_mem ((primRootCodeZMod p g).neg_mem hu) hv
  have hne : -u + v ≠ 0 := fun h ↦ huv (neg_add_eq_zero.mp h)
  exact hammingNorm_eq_sub_one_of_mem_primRootCodeZMod hg hmem hne

/-- **Section 6.1 ($p = 5$ code)** (`main.tex:270`): for $p = 5$ and $g = 2$, the generated code is
$C = \{(c, 2c, 4c, 3c) \mid c \in \mathbb{F}_5\}$. -/
theorem primRootCodeZMod_five_two_mem_iff (w : Fin 4 → ZMod 5) :
    w ∈ primRootCodeZMod 5 (⟨2, 3, rfl, rfl⟩ : (ZMod 5)ˣ) ↔
      ∃ c : ZMod 5, w = ![c, 2 * c, 4 * c, 3 * c] := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [mem_primRootCodeZMod_iff isPrimitiveRoot_two_mod_five]
  have h2 : ((2 : ZMod 5) ^ 2) = 4 := by decide
  have h3 : ((2 : ZMod 5) ^ 3) = 3 := by decide
  refine exists_congr fun c ↦ ?_
  constructor
  · rintro rfl
    ext j
    fin_cases j <;> simp [primRootFirstRowZMod_apply, h2, h3, mul_comm]
  · rintro rfl
    ext j
    fin_cases j <;> simp [primRootFirstRowZMod_apply, h2, h3, mul_comm]

/-- **Section 6.1 ($p = 5$ minimum distance $4$)** (`main.tex:272–273`): every nonzero codeword of
the $p = 5, g = 2$ code has Hamming weight $4$. -/
theorem primRootCodeZMod_five_two_hammingNorm {w : Fin 4 → ZMod 5}
    (hw : w ∈ primRootCodeZMod 5 (⟨2, 3, rfl, rfl⟩ : (ZMod 5)ˣ)) (hw0 : w ≠ 0) :
    hammingNorm w = 4 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact hammingNorm_eq_sub_one_of_mem_primRootCodeZMod isPrimitiveRoot_two_mod_five hw hw0

/-- **Section 6.1 ($p = 5$ pairwise Hamming distance $4$)** (`main.tex:272–273`): any two
distinct codewords of the $p = 5, g = 2$ code have Hamming distance $4$. -/
theorem primRootCodeZMod_five_two_hammingDist {u v : Fin 4 → ZMod 5}
    (hu : u ∈ primRootCodeZMod 5 (⟨2, 3, rfl, rfl⟩ : (ZMod 5)ˣ))
    (hv : v ∈ primRootCodeZMod 5 (⟨2, 3, rfl, rfl⟩ : (ZMod 5)ˣ)) (huv : u ≠ v) :
    hammingDist u v = 4 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact hammingDist_eq_sub_one_of_mem_primRootCodeZMod isPrimitiveRoot_two_mod_five hu hv huv

/-- **Section 6.1 (block-diagonal $m$-copy code)** (`main.tex:277–279`): arranging $m$ copies of
$T_p \bmod p$ in block-diagonal form produces a matrix of rank $m$ over $\mathbb{F}_p$. -/
theorem rank_blockDiagonal_primRootCirculantZMod {p : ℕ} [Fact p.Prime] {g : (ZMod p)ˣ}
    (hg : IsPrimitiveRoot g (p - 1)) (m : ℕ) :
    (Matrix.blockDiagonal (fun _ : Fin m ↦ primRootCirculantZMod p g)).rank = m := by
  classical
  let L : Matrix (Fin (p - 1) × Fin m) (Fin m) (ZMod p) :=
    Matrix.of fun ia b ↦ if ia.2 = b then (((g⁻¹) ^ ia.1.1 : (ZMod p)ˣ) : ZMod p) else 0
  let R : Matrix (Fin m) (Fin (p - 1) × Fin m) (ZMod p) :=
    Matrix.of fun b ja ↦ if ja.2 = b then (((g ^ ja.1.1 : (ZMod p)ˣ) : ZMod p)) else 0
  have hLR : L * R = Matrix.blockDiagonal (fun _ : Fin m ↦ primRootCirculantZMod p g) := by
    ext ia ja
    simp only [Matrix.mul_apply, L, R, Matrix.of_apply, Matrix.blockDiagonal_apply,
      ite_mul, zero_mul, mul_ite, mul_zero]
    by_cases h : ia.2 = ja.2
    · rw [h]
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single ja.2]
      · simp only [↓reduceIte]
        have hrow := congrFun (primRootCirculantZMod_row_eq_smul hg ia.1) ja.1
        simpa [Pi.smul_apply, primRootFirstRowZMod_apply, smul_eq_mul] using hrow.symm
      · intro b _ hb
        simp [Ne.symm hb]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    · simp only [h, ↓reduceIte]
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      by_cases hb : ia.2 = b
      · rw [hb]
        simp only [↓reduceIte, ite_eq_right_iff]
        intro hja
        exact absurd (hb.trans hja.symm) h
      · simp [hb]
  have hRL : R * L = (((p - 1 : ℕ) : ZMod p)) • (1 : Matrix (Fin m) (Fin m) (ZMod p)) := by
    ext b b'
    simp only [Matrix.mul_apply, R, L, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    rw [Fintype.sum_prod_type]
    by_cases hb : b = b'
    · subst hb
      simp only [↓reduceIte, mul_one]
      have hterm (j : Fin (p - 1)) :
          (((g ^ j.1 : (ZMod p)ˣ) : ZMod p)) * (((g⁻¹) ^ j.1 : (ZMod p)ˣ) : ZMod p) = 1 := by
        rw [← Units.val_mul, ← mul_pow, mul_inv_cancel, one_pow, Units.val_one]
      have hinner (i : Fin (p - 1)) :
          (∑ a : Fin m, (if a = b then (((g ^ i.1 : (ZMod p)ˣ) : ZMod p)) else 0) *
            if a = b then (((g⁻¹) ^ i.1 : (ZMod p)ˣ) : ZMod p) else 0) = 1 := by
        rw [Finset.sum_eq_single b]
        · simp only [↓reduceIte]
          exact hterm i
        · intro a _ ha
          simp [ha]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      simp only [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one]
    · simp only [hb, ↓reduceIte, mul_zero]
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun a _ ↦ ?_
      by_cases hab : a = b
      · subst hab
        simp [hb]
      · simp [hab]
  have hp : p.Prime := Fact.out
  have hp1_ne : (((p - 1 : ℕ) : ZMod p)) ≠ 0 := by
    intro h0
    have hdvd : p ∣ p - 1 := (ZMod.natCast_eq_zero_iff (p - 1) p).mp h0
    have h1lt : 1 < p := hp.one_lt
    have hpos : 0 < p - 1 := by omega
    have hle := Nat.le_of_dvd hpos hdvd
    omega
  have hle_m : (Matrix.blockDiagonal (fun _ : Fin m ↦ primRootCirculantZMod p g)).rank ≤ m := by
    have hL : L.rank ≤ m := by
      have h := LinearMap.finrank_range_le L.mulVecLin
      rwa [Module.finrank_fin_fun] at h
    rw [← hLR]
    exact (Matrix.rank_mul_le_left L R).trans hL
  have hm_le : m ≤ (Matrix.blockDiagonal (fun _ : Fin m ↦ primRootCirculantZMod p g)).rank := by
    have hsq : ((R * L) * (R * L)).rank = m := by
      rw [hRL]
      have hmul : ((((p - 1 : ℕ) : ZMod p)) • (1 : Matrix (Fin m) (Fin m) (ZMod p))) *
          ((((p - 1 : ℕ) : ZMod p)) • (1 : Matrix (Fin m) (Fin m) (ZMod p))) =
          Matrix.diagonal (fun _ : Fin m ↦ (((p - 1 : ℕ) : ZMod p) ^ 2)) := by
        ext i j
        simp [Matrix.one_apply, Matrix.diagonal_apply, sq]
      rw [hmul, Matrix.rank_diagonal]
      simp [pow_ne_zero 2 hp1_ne]
    have hassoc : (R * L) * (R * L) = (R * (L * R)) * L := by
      simp only [Matrix.mul_assoc]
    calc m = ((R * L) * (R * L)).rank := hsq.symm
      _ = ((R * (L * R)) * L).rank := by rw [hassoc]
      _ ≤ (R * (L * R)).rank := Matrix.rank_mul_le_left _ _
      _ ≤ (L * R).rank := Matrix.rank_mul_le_right _ _
      _ = (Matrix.blockDiagonal (fun _ : Fin m ↦ primRootCirculantZMod p g)).rank := by rw [hLR]
  omega

/-- The linear code in $\mathbb{F}_p^{(p-1)m}$ generated by the rows of the $m$-block diagonal
matrix $\mathrm{diag}(T_p, \dots, T_p) \bmod p$. -/
noncomputable def blockDiagonalPrimRootCodeZMod (p : ℕ) (g : (ZMod p)ˣ) (m : ℕ) :
    Submodule (ZMod p) (Fin (p - 1) × Fin m → ZMod p) :=
  LinearMap.range (Matrix.blockDiagonal (fun _ : Fin m ↦ primRootCirculantZMod p g))ᵀ.mulVecLin

/-- Definitional unfolding of `blockDiagonalPrimRootCodeZMod`. -/
theorem blockDiagonalPrimRootCodeZMod_def (p : ℕ) (g : (ZMod p)ˣ) (m : ℕ) :
    blockDiagonalPrimRootCodeZMod p g m =
      LinearMap.range
        (Matrix.blockDiagonal (fun _ : Fin m ↦ primRootCirculantZMod p g))ᵀ.mulVecLin := by
  rfl

/-- **Section 6.1 (dimension of block-diagonal $m$-copy code)** (`main.tex:277–279`): the
linear code generated by $m$ block-diagonal copies of $T_p \bmod p$ has dimension $m$ over
$\mathbb{F}_p$. -/
theorem finrank_blockDiagonalPrimRootCodeZMod {p : ℕ} [Fact p.Prime] {g : (ZMod p)ˣ}
    (hg : IsPrimitiveRoot g (p - 1)) (m : ℕ) :
    Module.finrank (ZMod p) (blockDiagonalPrimRootCodeZMod p g m) = m := by
  change (Matrix.blockDiagonal (fun _ : Fin m ↦ primRootCirculantZMod p g))ᵀ.rank = m
  rw [Matrix.rank_transpose]
  exact rank_blockDiagonal_primRootCirculantZMod hg m

/-- **Section 6.1 (full block Hamming weight)** (`main.tex:277–279`): in the $m$-copy
block-diagonal linear code, every coordinate block that is nonzero has full Hamming weight
$p - 1$. -/
theorem hammingNorm_block_eq_sub_one_of_mem_blockDiagonalPrimRootCodeZMod
    {p : ℕ} [Fact p.Prime] {g : (ZMod p)ˣ} (hg : IsPrimitiveRoot g (p - 1)) {m : ℕ}
    {w : Fin (p - 1) × Fin m → ZMod p} (hw : w ∈ blockDiagonalPrimRootCodeZMod p g m)
    (b : Fin m) (hb : (fun i : Fin (p - 1) ↦ w (i, b)) ≠ 0) :
    hammingNorm (fun i : Fin (p - 1) ↦ w (i, b)) = p - 1 := by
  classical
  obtain ⟨v, rfl⟩ := hw
  have hmem : (fun i : Fin (p - 1) ↦
      (Matrix.blockDiagonal (fun _ : Fin m ↦ primRootCirculantZMod p g))ᵀ.mulVecLin v (i, b)) ∈
      primRootCodeZMod p g := by
    refine ⟨fun j ↦ v (j, b), ?_⟩
    ext i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, Matrix.transpose_apply, dotProduct,
      Matrix.blockDiagonal_apply]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single b]
    · simp
    · intro a _ ha
      simp [ha]
    · intro hnotmem
      exact absurd (Finset.mem_univ _) hnotmem
  exact hammingNorm_eq_sub_one_of_mem_primRootCodeZMod hg hmem hb

end CodingTheory

/-! ### Section 6.2: Spectral graph theory multiplicity of the zero eigenvalue -/

section SpectralGraphTheory

/-- **Section 6.2 (zero-eigenspace dimension)** (`main.tex:288–294`): viewing $T_p$ as the
weighted adjacency matrix of a circulant graph on $p - 1$ vertices over $\mathbb{R}$, its
zero-eigenspace (nullspace) has dimension $(p - 3) / 2$. -/
theorem finrank_ker_primRootCirculantReal {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {g : (ZMod p)ˣ} (hg : IsPrimitiveRoot g (p - 1)) :
    Module.finrank ℝ (LinearMap.ker (primRootCirculantReal p g).mulVecLin) = (p - 3) / 2 := by
  have hp : p.Prime := Fact.out
  obtain ⟨m, hm⟩ := hp.even_sub_one hp2
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have hnull := LinearMap.finrank_range_add_finrank_ker (primRootCirculantReal p g).mulVecLin
  change (primRootCirculantReal p g).rank +
    Module.finrank ℝ (LinearMap.ker (primRootCirculantReal p g).mulVecLin) =
    Module.finrank ℝ (Fin (p - 1) → ℝ) at hnull
  rw [rank_primRootCirculantReal hp2 hg, Module.finrank_fin_fun] at hnull
  omega

/-- **Section 6.2 (zero-eigenvalue multiplicity)** (`main.tex:288–294`): among the $p - 1$
eigenvalues $S(\chi_0), \dots, S(\chi_{p-2})$ of $T_p$ over $\mathbb{C}$, the zero eigenvalue
has multiplicity $(p - 3) / 2$. -/
theorem card_zero_primRootCirculantEigenvalues {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {g : (ZMod p)ˣ} (hg : IsPrimitiveRoot g (p - 1)) :
    (Finset.univ.filter (fun k : Fin (p - 1) ↦ firstMoment p (primRootChar p hg k) = 0)).card =
      (p - 3) / 2 := by
  have hp : p.Prime := Fact.out
  obtain ⟨m, hm⟩ := hp.even_sub_one hp2
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (p - 1))))
    (p := fun k : Fin (p - 1) ↦ firstMoment p (primRootChar p hg k) ≠ 0)
  simp only [ne_eq, Decidable.not_not, Finset.card_univ, Fintype.card_fin] at hpart
  rw [card_nonzero_primRootCirculantEigenvalues hp2 hg] at hpart
  omega

private lemma rank_blockDiagonal_const_real {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (Matrix.blockDiagonal (fun _ : Fin m ↦ A)).rank = m * A.rank := by
  classical
  let B : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ := Matrix.blockDiagonal (fun _ : Fin m ↦ A)
  let e : (Fin n × Fin m → ℝ) ≃ₗ[ℝ] (Fin m → (Fin n → ℝ)) :=
    { toFun := fun x b i ↦ x (i, b)
      invFun := fun y ia ↦ y ia.2 ia.1
      left_inv := fun x ↦ by ext ⟨i, b⟩; rfl
      right_inv := fun y ↦ by ext b i; rfl
      map_add' := fun _ _ ↦ by ext b i; rfl
      map_smul' := fun _ _ ↦ by ext b i; rfl }
  have hslice (x : Fin n × Fin m → ℝ) (b : Fin m) :
      e (B.mulVecLin x) b = A.mulVecLin (fun j ↦ x (j, b)) := by
    ext i
    simp only [e, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVecLin_apply,
      Matrix.mulVec, dotProduct, B, Matrix.blockDiagonal_apply]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single b]
    · simp
    · intro a _ ha
      simp [Ne.symm ha]
    · intro hnotmem
      exact absurd (Finset.mem_univ _) hnotmem
  let S : Submodule ℝ (Fin m → (Fin n → ℝ)) :=
    Submodule.pi Set.univ (fun _ : Fin m ↦ LinearMap.range A.mulVecLin)
  have hmap : (LinearMap.range B.mulVecLin).map e.toLinearMap = S := by
    ext y
    simp only [Submodule.mem_map, LinearMap.mem_range, S, Submodule.mem_pi, Set.mem_univ,
      forall_true_left]
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩ b
      exact ⟨fun j ↦ x (j, b), (hslice x b).symm⟩
    · intro hy
      choose v hv using hy
      refine ⟨B.mulVecLin (e.symm v), ⟨e.symm v, rfl⟩, ?_⟩
      ext b i
      have hbi := congrFun (hslice (e.symm v) b) i
      simpa [e, hv b] using hbi
  let ePi : S ≃ₗ[ℝ] (Fin m → LinearMap.range A.mulVecLin) :=
    { toFun := fun y b ↦ ⟨y.1 b, y.2 b (Set.mem_univ b)⟩
      invFun := fun z ↦ ⟨fun b ↦ (z b).1, fun b _ ↦ (z b).2⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ funext fun _ ↦ Subtype.ext rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hfin1 : B.rank = Module.finrank ℝ S := by
    rw [← hmap]
    exact (e.submoduleMap (LinearMap.range B.mulVecLin)).finrank_eq
  have hfin2 : Module.finrank ℝ S = m * A.rank := by
    rw [ePi.finrank_eq, Module.finrank_pi_fintype]
    simp [Matrix.rank]
  exact hfin1.trans hfin2

/-- **Section 6.2 (rank of $m$-block circulant graph)** (`main.tex:294–297`): the block-diagonal
concatenation of $m$ copies of $T_p$ over $\mathbb{R}$ has rank $m(p + 1) / 2$ (and hence
zero-eigenvalue multiplicity $m(p - 3) / 2$). -/
theorem rank_blockDiagonal_primRootCirculantReal {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {g : (ZMod p)ˣ} (hg : IsPrimitiveRoot g (p - 1)) (m : ℕ) :
    (Matrix.blockDiagonal (fun _ : Fin m ↦ primRootCirculantReal p g)).rank =
      m * ((p + 1) / 2) := by
  rw [rank_blockDiagonal_const_real, rank_primRootCirculantReal hp2 hg]

/-- **Section 6.2 (zero-eigenspace dimension of $m$-block circulant graph)** (`main.tex:294–297`):
the block-diagonal concatenation of $m$ copies of $T_p$ over $\mathbb{R}$ has zero-eigenspace
(nullspace) of dimension $m(p - 3) / 2$. -/
theorem finrank_ker_blockDiagonal_primRootCirculantReal {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {g : (ZMod p)ˣ} (hg : IsPrimitiveRoot g (p - 1)) (m : ℕ) :
    Module.finrank ℝ
      (LinearMap.ker (Matrix.blockDiagonal (fun _ : Fin m ↦ primRootCirculantReal p g)).mulVecLin) =
      m * ((p - 3) / 2) := by
  have hp : p.Prime := Fact.out
  obtain ⟨k, hk⟩ := hp.even_sub_one hp2
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have hsum : (p + 1) / 2 + (p - 3) / 2 = p - 1 := by omega
  have hnull := LinearMap.finrank_range_add_finrank_ker
    (Matrix.blockDiagonal (fun _ : Fin m ↦ primRootCirculantReal p g)).mulVecLin
  change (Matrix.blockDiagonal (fun _ : Fin m ↦ primRootCirculantReal p g)).rank +
      Module.finrank ℝ
        (LinearMap.ker
          (Matrix.blockDiagonal (fun _ : Fin m ↦ primRootCirculantReal p g)).mulVecLin) =
      Module.finrank ℝ (Fin (p - 1) × Fin m → ℝ) at hnull
  rw [rank_blockDiagonal_primRootCirculantReal hp2 hg m, Module.finrank_pi_fintype] at hnull
  simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, smul_eq_mul, mul_one] at hnull
  have hprod : (p - 1) * m = m * ((p + 1) / 2) + m * ((p - 3) / 2) := by
    calc (p - 1) * m = m * (p - 1) := mul_comm _ _
      _ = m * ((p + 1) / 2 + (p - 3) / 2) := by rw [hsum]
      _ = m * ((p + 1) / 2) + m * ((p - 3) / 2) := mul_add _ _ _
  omega

end SpectralGraphTheory

/-! ### Section 7: Smith normal form unimodular witnesses ($p = 5, 7, 11$) and conjecture -/

section SmithNormalFormWitness

/-- **Section 7 (Smith normal form witness for $p = 5$)** (`main.tex:333`): there exist unimodular
integer matrices $U, V \in M_4(\mathbb{Z})$ ($\det U, \det V \in \{\pm 1\}$) such that
$U T_5 V = \mathrm{diag}(1, 5, 5, 0)$. -/
theorem smithNormalForm_witness_five_two :
    ∃ U V : Matrix (Fin 4) (Fin 4) ℤ,
      IsUnit U ∧ IsUnit V ∧
      U * (primRootCirculantNat 5 (⟨2, 3, rfl, rfl⟩ : (ZMod 5)ˣ)).map Nat.cast * V =
        Matrix.diagonal ![1, 5, 5, 0] := by
  let U : Matrix (Fin 4) (Fin 4) ℤ :=
    Matrix.of ![![1, 0, 0, 0], ![3, -1, 0, 0], ![1, 1, -1, 0], ![-1, 1, -1, 1]]
  let Uinv : Matrix (Fin 4) (Fin 4) ℤ :=
    Matrix.of ![![1, 0, 0, 0], ![3, -1, 0, 0], ![4, -1, -1, 0], ![2, 0, -1, 1]]
  let V : Matrix (Fin 4) (Fin 4) ℤ :=
    Matrix.of ![![1, -2, 0, -1], ![0, 1, -2, 1], ![0, 0, 1, -1], ![0, 0, 0, 1]]
  let Vinv : Matrix (Fin 4) (Fin 4) ℤ :=
    Matrix.of ![![1, 2, 4, 3], ![0, 1, 2, 1], ![0, 0, 1, 1], ![0, 0, 0, 1]]
  refine ⟨U, V, ?_, ?_, ?_⟩
  · exact isUnit_iff_exists.mpr ⟨Uinv, by decide, by decide⟩
  · exact isUnit_iff_exists.mpr ⟨Vinv, by decide, by decide⟩
  · decide

/-- **Section 7 (Smith normal form witness for $p = 7$)** (`main.tex:334`): there exist unimodular
integer matrices $U, V \in M_6(\mathbb{Z})$ ($\det U, \det V \in \{\pm 1\}$) such that
$U T_7 V = \mathrm{diag}(1, 7, 7, 7, 0, 0)$. -/
theorem smithNormalForm_witness_seven_three :
    ∃ U V : Matrix (Fin 6) (Fin 6) ℤ,
      IsUnit U ∧ IsUnit V ∧
      U * (primRootCirculantNat 7 (⟨3, 5, rfl, rfl⟩ : (ZMod 7)ˣ)).map Nat.cast * V =
        Matrix.diagonal ![1, 7, 7, 7, 0, 0] := by
  let U : Matrix (Fin 6) (Fin 6) ℤ :=
    Matrix.of
      ![![1, 0, 0, 0, 0, 0],
        ![5, -1, 0, 0, 0, 0],
        ![1, -1, 1, 0, 0, 0],
        ![1, 1, 0, -1, 0, 0],
        ![-1, 1, 0, -1, 1, 0],
        ![-1, 0, 1, -1, 0, 1]]
  let Uinv : Matrix (Fin 6) (Fin 6) ℤ :=
    Matrix.of
      ![![1, 0, 0, 0, 0, 0],
        ![5, -1, 0, 0, 0, 0],
        ![4, -1, 1, 0, 0, 0],
        ![6, -1, 0, -1, 0, 0],
        ![2, 0, 0, -1, 1, 0],
        ![3, 0, -1, -1, 0, 1]]
  let V : Matrix (Fin 6) (Fin 6) ℤ :=
    Matrix.of
      ![![1, -2, 1, 1, -1, -1],
        ![0, 0, 1, -1, 1, 0],
        ![0, 1, -2, -2, 0, 1],
        ![0, 0, 0, 1, -1, -1],
        ![0, 0, 0, 0, 1, 0],
        ![0, 0, 0, 0, 0, 1]]
  let Vinv : Matrix (Fin 6) (Fin 6) ℤ :=
    Matrix.of
      ![![1, 3, 2, 6, 4, 5],
        ![0, 2, 1, 4, 2, 3],
        ![0, 1, 0, 1, 0, 1],
        ![0, 0, 0, 1, 1, 1],
        ![0, 0, 0, 0, 1, 0],
        ![0, 0, 0, 0, 0, 1]]
  refine ⟨U, V, ?_, ?_, ?_⟩
  · exact isUnit_iff_exists.mpr ⟨Uinv, by decide, by decide⟩
  · exact isUnit_iff_exists.mpr ⟨Vinv, by decide, by decide⟩
  · decide

/-- **Section 7 (Smith normal form witness for $p = 11$)** (`main.tex:335`): there exist
unimodular integer matrices $U, V \in M_{10}(\mathbb{Z})$ ($\det U, \det V \in \{\pm 1\}$) such that
$U T_{11} V = \mathrm{diag}(1, 11, 11, 11, 11, 11, 0, 0, 0, 0)$. -/
theorem smithNormalForm_witness_eleven_two :
    ∃ U V : Matrix (Fin 10) (Fin 10) ℤ,
      IsUnit U ∧ IsUnit V ∧
      U * (primRootCirculantNat 11 (⟨2, 6, rfl, rfl⟩ : (ZMod 11)ˣ)).map Nat.cast * V =
        Matrix.diagonal ![1, 11, 11, 11, 11, 11, 0, 0, 0, 0] := by
  let U : Matrix (Fin 10) (Fin 10) ℤ :=
    Matrix.of
      ![![1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        ![6, -1, 0, 0, 0, 0, 0, 0, 0, 0],
        ![3, 0, -1, 0, 0, 0, 0, 0, 0, 0],
        ![1, 1, 0, -1, 0, 0, 0, 0, 0, 0],
        ![0, 1, 1, 0, -1, 0, 0, 0, 0, 0],
        ![0, 0, 1, 1, 0, -1, 0, 0, 0, 0],
        ![-1, 1, 0, 0, 0, -1, 1, 0, 0, 0],
        ![-1, 0, 1, 0, 0, -1, 0, 1, 0, 0],
        ![-1, 0, 0, 1, 0, -1, 0, 0, 1, 0],
        ![-1, 0, 0, 0, 1, -1, 0, 0, 0, 1]]
  let Uinv : Matrix (Fin 10) (Fin 10) ℤ :=
    Matrix.of
      ![![1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        ![6, -1, 0, 0, 0, 0, 0, 0, 0, 0],
        ![3, 0, -1, 0, 0, 0, 0, 0, 0, 0],
        ![7, -1, 0, -1, 0, 0, 0, 0, 0, 0],
        ![9, -1, -1, 0, -1, 0, 0, 0, 0, 0],
        ![10, -1, -1, -1, 0, -1, 0, 0, 0, 0],
        ![5, 0, -1, -1, 0, -1, 1, 0, 0, 0],
        ![8, -1, 0, -1, 0, -1, 0, 1, 0, 0],
        ![4, 0, -1, 0, 0, -1, 0, 0, 1, 0],
        ![2, 0, 0, -1, 1, -1, 0, 0, 0, 1]]
  let V : Matrix (Fin 10) (Fin 10) ℤ :=
    Matrix.of
      ![![1, -2, 0, 0, -1, 1, -1, -1, -1, -1],
        ![0, 1, -2, 0, 0, -1, 1, 0, 0, 0],
        ![0, 0, 1, -2, 1, -1, 0, 1, 0, 0],
        ![0, 0, 0, 1, -1, 0, 0, 0, 1, 0],
        ![0, 0, 0, 0, 1, -1, 0, 0, 0, 1],
        ![0, 0, 0, 0, 0, 1, -1, -1, -1, -1],
        ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
        ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
        ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
        ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]
  let Vinv : Matrix (Fin 10) (Fin 10) ℤ :=
    Matrix.of
      ![![1, 2, 4, 8, 5, 10, 9, 7, 3, 6],
        ![0, 1, 2, 4, 2, 5, 4, 3, 1, 3],
        ![0, 0, 1, 2, 1, 2, 2, 1, 0, 1],
        ![0, 0, 0, 1, 1, 1, 1, 1, 0, 0],
        ![0, 0, 0, 0, 1, 1, 1, 1, 1, 0],
        ![0, 0, 0, 0, 0, 1, 1, 1, 1, 1],
        ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
        ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
        ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
        ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]
  have hT : (primRootCirculantNat 11 (⟨2, 6, rfl, rfl⟩ : (ZMod 11)ˣ)).map Nat.cast =
      (Matrix.of
        ![![1, 2, 4, 8, 5, 10, 9, 7, 3, 6],
          ![6, 1, 2, 4, 8, 5, 10, 9, 7, 3],
          ![3, 6, 1, 2, 4, 8, 5, 10, 9, 7],
          ![7, 3, 6, 1, 2, 4, 8, 5, 10, 9],
          ![9, 7, 3, 6, 1, 2, 4, 8, 5, 10],
          ![10, 9, 7, 3, 6, 1, 2, 4, 8, 5],
          ![5, 10, 9, 7, 3, 6, 1, 2, 4, 8],
          ![8, 5, 10, 9, 7, 3, 6, 1, 2, 4],
          ![4, 8, 5, 10, 9, 7, 3, 6, 1, 2],
          ![2, 4, 8, 5, 10, 9, 7, 3, 6, 1]] : Matrix (Fin 10) (Fin 10) ℤ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  refine ⟨U, V, ?_, ?_, ?_⟩
  · exact isUnit_iff_exists.mpr ⟨Uinv, by decide, by decide⟩
  · exact isUnit_iff_exists.mpr ⟨Vinv, by decide, by decide⟩
  · rw [hT]
    decide

/-- **Section 7 (Smith normal form conjecture)** (`main.tex:340–346`): for every odd prime $p$
and primitive root $g \bmod p$, the Smith normal form of the integer matrix $T_p$ has
diagonal $\mathrm{diag}(1, p, \dots, p, 0, \dots, 0)$ with $(p - 1) / 2$ copies of $p$ and
$(p - 3) / 2$ zeros (hence $(p + 1) / 2$ nonzero invariant factors). -/
def smithNormalFormConjecture : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ (g : (ZMod p)ˣ), IsPrimitiveRoot g (p - 1) →
    ∃ U V : Matrix (Fin (p - 1)) (Fin (p - 1)) ℤ,
      IsUnit U ∧ IsUnit V ∧
      U * (primRootCirculantNat p g).map Nat.cast * V =
        Matrix.diagonal (fun j : Fin (p - 1) ↦
          if j.1 = 0 then 1 else if j.1 ≤ (p - 1) / 2 then (p : ℤ) else 0)

/-- Definitional unfolding of `smithNormalFormConjecture`. -/
theorem smithNormalFormConjecture_def :
    smithNormalFormConjecture =
      (∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ (g : (ZMod p)ˣ), IsPrimitiveRoot g (p - 1) →
        ∃ U V : Matrix (Fin (p - 1)) (Fin (p - 1)) ℤ,
          IsUnit U ∧ IsUnit V ∧
          U * (primRootCirculantNat p g).map Nat.cast * V =
            Matrix.diagonal (fun j : Fin (p - 1) ↦
              if j.1 = 0 then 1 else if j.1 ≤ (p - 1) / 2 then (p : ℤ) else 0)) := by
  rfl

/-- Logical equivalence unfolding `smithNormalFormConjecture`. -/
@[simp]
theorem smithNormalFormConjecture_iff :
    smithNormalFormConjecture ↔
      ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ (g : (ZMod p)ˣ), IsPrimitiveRoot g (p - 1) →
        ∃ U V : Matrix (Fin (p - 1)) (Fin (p - 1)) ℤ,
          IsUnit U ∧ IsUnit V ∧
          U * (primRootCirculantNat p g).map Nat.cast * V =
            Matrix.diagonal (fun j : Fin (p - 1) ↦
              if j.1 = 0 then 1 else if j.1 ≤ (p - 1) / 2 then (p : ℤ) else 0) := by
  rfl

/-- **Standing-hypothesis non-vacuity witness**: there exists an odd prime $p$ and a primitive
root $g \bmod p$ ($p = 5$, $g = 2$) satisfying all standing hypotheses of the paper together with
$\mathrm{rank}_{\mathbb{R}}(T_p) = (p + 1) / 2$ and $\mathrm{rank}_{\mathbb{F}_p}(T_p) = 1$. -/
theorem standing_hypotheses_witness :
    ∃ (p : ℕ) (_ : Fact p.Prime) (g : (ZMod p)ˣ),
      p ≠ 2 ∧ IsPrimitiveRoot g (p - 1) ∧
        (primRootCirculantReal p g).rank = (p + 1) / 2 ∧
        (primRootCirculantZMod p g).rank = 1 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine ⟨5, inferInstance, (⟨2, 3, rfl, rfl⟩ : (ZMod 5)ˣ), by decide,
    isPrimitiveRoot_two_mod_five, ?_, ?_⟩
  · exact rank_primRootCirculantReal_five_two
  · exact rank_primRootCirculantZMod_five_two

end SmithNormalFormWitness

end Papers.arxiv_2601_10757

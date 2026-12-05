module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: David Ramirez, Elvis Cabrera, Jyrko Correa-Morris,
"Structural Redundancy in Subspace Network Coding via Atomic Decompositions",
arXiv:2603.21390, https://arxiv.org/abs/2603.21390. Original paper copyright
(c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
Papers/arxiv_2603_21390/README.md. -/

public import Papers.arxiv_2603_21390.Decoding
public import Papers.arxiv_2603_21390.SingletonBound

import Mathlib.Tactic.NormNum.Prime

/-!
# Comparison with Dimension-Based Decoding

Formalization of the comparison between classical minimum-distance decoding under `subspaceDist`
($d$) and atomic minimum-distance decoding under `atomicDist` ($d_{\mathfrak{N}}$) from Section 9
of the source preprint:

1. **Minimum-distance decoder uniqueness characterizations (`Section 9`)**:
   unique-minimizer sufficient conditions (`IsSubspaceMinDistDecoder.eq_of_unique_subspaceMinDist`,
   `IsAtomicMinDistDecoder.eq_of_unique_atomicMinDist`) and exact equivalences between universal
   decoder agreement and strict unique minimization (`forall_isSubspaceMinDistDecoder_eq_iff`,
   `forall_isAtomicMinDistDecoder_eq_iff`).
2. **Constant-dimension decoder comparison (`Section 9`, Proposition `\ref{prop:M1-implies-M2}`)**:
   constant-dimension order reversals relating `subspaceDist` and `atomicDist` to intersection
   dimension and $\mathfrak{N}$ (`subspaceDist_le_subspaceDist_iff_of_isConstantDimCode`,
   `subspaceDist_lt_subspaceDist_iff_of_isConstantDimCode`,
   `atomicDist_le_atomicDist_iff_of_isConstantDimCode`,
   `atomicDist_lt_atomicDist_iff_of_isConstantDimCode`), unconditional preservation of optimality
   under $d_{\mathfrak{N}}$ (`atomicDist_le_of_subspaceDist_le_of_isConstantDimCode`,
   `isAtomicMinDist_of_unique_subspaceMinDist`), the repaired strict-uniqueness and decoder
   recovery guarantees when $2 \le \dim_F(U \cap S)$ or $d(U, S) + 4 \le \dim_F U + k$
   (`unique_atomicMinDist_of_unique_subspaceMinDist_of_two_le`,
   `IsAtomicMinDistDecoder.eq_of_unique_subspaceMinDist`,
   `IsAtomicMinDistDecoder.eq_of_unique_subspaceMinDist_of_dist_le`), the sharp equivalence
   `forall_isAtomicMinDistDecoder_eq_iff_two_le_of_nontrivial`, and a concrete $\mathbb{F}_2^5$
   channel counterexample (`exists_constantDimCode_subspaceUnique_not_atomicUnique`)
   exhibiting a $d_{\mathfrak{N}}$-tie at $\dim(U \cap S_1) = 1$, $\dim(U \cap S_2) = 0$.
3. **Worked mixed-dimension example on $\mathbb{F}_{257}^4$ (`Section 9`, Example)**:
   explicit nested codewords $S_1 = \langle e_0, e_1 \rangle \subsetneq
   S_2 = \langle e_0, e_1, e_2 \rangle$, an `AtomicOperatorChannel` configuration
   `exampleF257Channel` transmitting $S_1$ and producing $U = \langle e_0, e_2 \rangle$, exact
   decomposition counts $f(1) = 1$, $f(2) = 33153$, $f(3) = 48397976536193$, classical distances
   $d(U, S_1) = 2 > 1 = d(U, S_2)$ causing every classical decoder $M_1$ to output $S_2 \neq S_1$,
   and atomic distances $d_{\mathfrak{N}}(U, S_1) = 66304 < 48397976503040 =
   d_{\mathfrak{N}}(U, S_2)$ ensuring every atomic decoder $M_2$ recovers $S_1$.

## Main declarations

- `Papers.arxiv_2603_21390.IsSubspaceMinDistDecoder.eq_of_unique_subspaceMinDist`,
  `Papers.arxiv_2603_21390.IsAtomicMinDistDecoder.eq_of_unique_atomicMinDist`,
  `Papers.arxiv_2603_21390.forall_isSubspaceMinDistDecoder_eq_iff`,
  `Papers.arxiv_2603_21390.forall_isAtomicMinDistDecoder_eq_iff`: decoder unique-minimizer
  equivalences.
- `Papers.arxiv_2603_21390.atomicDecompCount_lt_iff_of_lt`,
  `Papers.arxiv_2603_21390.subspaceDist_le_subspaceDist_iff_of_isConstantDimCode`,
  `Papers.arxiv_2603_21390.subspaceDist_lt_subspaceDist_iff_of_isConstantDimCode`,
  `Papers.arxiv_2603_21390.atomicDist_le_atomicDist_iff_of_isConstantDimCode`,
  `Papers.arxiv_2603_21390.atomicDist_lt_atomicDist_iff_of_isConstantDimCode`,
  `Papers.arxiv_2603_21390.atomicDist_le_of_subspaceDist_le_of_isConstantDimCode`,
  `Papers.arxiv_2603_21390.isAtomicMinDist_of_unique_subspaceMinDist`,
  `Papers.arxiv_2603_21390.unique_atomicMinDist_of_unique_subspaceMinDist_of_two_le`,
  `Papers.arxiv_2603_21390.IsAtomicMinDistDecoder.eq_of_unique_subspaceMinDist`,
  `Papers.arxiv_2603_21390.IsAtomicMinDistDecoder.eq_of_unique_subspaceMinDist_of_dist_le`,
  `Papers.arxiv_2603_21390.forall_isAtomicMinDistDecoder_eq_iff_two_le_of_nontrivial`,
  `Papers.arxiv_2603_21390.exists_constantDimCode_subspaceUnique_not_atomicUnique`:
  constant-dimension decoder comparison, sharp repaired uniqueness, and boundary counterexample.
- `Papers.arxiv_2603_21390.exampleF257S1`, `Papers.arxiv_2603_21390.exampleF257S1_def`,
  `Papers.arxiv_2603_21390.exampleF257S2`, `Papers.arxiv_2603_21390.exampleF257S2_def`,
  `Papers.arxiv_2603_21390.exampleF257U`,
  `Papers.arxiv_2603_21390.exampleF257U_def`, `Papers.arxiv_2603_21390.exampleF257Channel`,
  `Papers.arxiv_2603_21390.exampleF257Channel_transmitted`,
  `Papers.arxiv_2603_21390.exampleF257Channel_received`,
  `Papers.arxiv_2603_21390.exampleF257Channel_survivingSubspace`,
  `Papers.arxiv_2603_21390.exampleF257Channel_inputAtoms_card`,
  `Papers.arxiv_2603_21390.exampleF257Channel_survivingAtoms_card`,
  `Papers.arxiv_2603_21390.exampleF257Channel_insertedAtoms_card`,
  `Papers.arxiv_2603_21390.exampleF257S1_le_exampleF257S2`,
  `Papers.arxiv_2603_21390.exampleF257U_le_exampleF257S2`,
  `Papers.arxiv_2603_21390.exampleF257S1_ne_exampleF257S2`,
  `Papers.arxiv_2603_21390.finrank_exampleF257S1`,
  `Papers.arxiv_2603_21390.finrank_exampleF257S2`,
  `Papers.arxiv_2603_21390.finrank_exampleF257U`,
  `Papers.arxiv_2603_21390.not_isConstantDimCode_exampleF257`,
  `Papers.arxiv_2603_21390.atomicDecompCount_257_one`,
  `Papers.arxiv_2603_21390.atomicDecompCount_257_two`,
  `Papers.arxiv_2603_21390.atomicDecompCount_257_three`,
  `Papers.arxiv_2603_21390.minAtomicCount_f257_of_finrank_eq_one`,
  `Papers.arxiv_2603_21390.minAtomicCount_f257_of_finrank_eq_two`,
  `Papers.arxiv_2603_21390.minAtomicCount_f257_of_finrank_eq_three`,
  `Papers.arxiv_2603_21390.subspaceDist_exampleF257U_exampleF257S1`,
  `Papers.arxiv_2603_21390.subspaceDist_exampleF257U_exampleF257S2`,
  `Papers.arxiv_2603_21390.subspaceDist_exampleF257U_S2_lt_S1`,
  `Papers.arxiv_2603_21390.IsSubspaceMinDistDecoder.apply_exampleF257U`,
  `Papers.arxiv_2603_21390.atomicDist_exampleF257U_exampleF257S1`,
  `Papers.arxiv_2603_21390.atomicDist_exampleF257U_exampleF257S2`,
  `Papers.arxiv_2603_21390.atomicDist_exampleF257U_S1_lt_S2`,
  `Papers.arxiv_2603_21390.IsAtomicMinDistDecoder.apply_exampleF257U`,
  `Papers.arxiv_2603_21390.exampleF257_subspace_fails_atomic_recovers`: worked
  $\mathbb{F}_{257}^4$
  mixed-dimension comparison example.

## Source correspondence

- `arXiv:2603.21390`, Section 9 (`\label{sec:comparison}`, lines 906–1056):
  - Decoder definitions (lines 913–929): `IsSubspaceMinDistDecoder` and `IsAtomicMinDistDecoder`
    (defined in `Defs.lean`, existence in `Decoding.lean`),
    `forall_isSubspaceMinDistDecoder_eq_iff`, `forall_isAtomicMinDistDecoder_eq_iff`.
  - Proposition `\label{prop:M1-implies-M2}` (lines 931–982):
    `subspaceDist_lt_subspaceDist_iff_of_isConstantDimCode` (`\label{eq:D1-ineq}` and
    `\label{eq:dim-int-D1}`), `atomicDist_lt_atomicDist_iff_of_isConstantDimCode`,
    `isAtomicMinDist_of_unique_subspaceMinDist`,
    `unique_atomicMinDist_of_unique_subspaceMinDist_of_two_le`,
    `IsAtomicMinDistDecoder.eq_of_unique_subspaceMinDist`,
    `IsAtomicMinDistDecoder.eq_of_unique_subspaceMinDist_of_dist_le`,
    `forall_isAtomicMinDistDecoder_eq_iff_two_le_of_nontrivial`.
  - Worked Example on $\mathbb{F}_{257}^4$ (lines 987–1056):
    `exampleF257S1`, `exampleF257S2`, `exampleF257U`, `exampleF257Channel`,
    `atomicDecompCount_257_one`, `atomicDecompCount_257_two`, `atomicDecompCount_257_three`,
    `minAtomicCount_f257_of_finrank_eq_one`, `minAtomicCount_f257_of_finrank_eq_two`,
    `minAtomicCount_f257_of_finrank_eq_three`,
    `subspaceDist_exampleF257U_exampleF257S1`, `subspaceDist_exampleF257U_exampleF257S2`,
    `IsSubspaceMinDistDecoder.apply_exampleF257U`,
    `atomicDist_exampleF257U_exampleF257S1`, `atomicDist_exampleF257U_exampleF257S2`,
    `IsAtomicMinDistDecoder.apply_exampleF257U`,
    `exampleF257_subspace_fails_atomic_recovers`.

## Formalization Notes

- **Section 9, Proposition `\ref{prop:M1-implies-M2}` (lines 931–982, `arXiv:2603.21390`)**:
  The proposition states that for a constant-dimension code
  $\mathcal{C} \subseteq \mathcal{G}_q(N, k)$, if a classical minimum-distance decoder $M_1$
  reconstructs a transmitted codeword $S \in \mathcal{C}$ from a received subspace $U$ (with
  $d(U, S) < d(U, S_i)$ for all $S_i \in \mathcal{C} \setminus \{S\}$), then an atomic
  minimum-distance decoder $M_2$ also reconstructs $S$. In lines 960–979, the proof writes the
  strict inequality $d_{\mathfrak{N}}(U, S_j) < d_{\mathfrak{N}}(U, S)$ for a competing output
  $S_j \neq S$ (omitting ties $d_{\mathfrak{N}}(U, S_j) = d_{\mathfrak{N}}(U, S)$) and invokes
  strict monotonicity of $\mathfrak{N}(\cdot)$ with respect to dimension. Because
  $f(0) = \mathfrak{N}(0) = 1 = \mathfrak{N}(1) = f(1)$, $\mathfrak{N}(\cdot)$ is strictly
  increasing only on dimensions $\ge 1$, not between dimensions $0$ and $1$. Whenever
  $\dim_F(U \cap S) = 1$ and $\dim_F(U \cap S_j) = 0$ for another codeword $S_j \in \mathcal{C}$,
  $S$ is the strict unique minimizer of $d(U, \cdot)$ on $\mathcal{C}$, yet
  $d_{\mathfrak{N}}(U, S) = d_{\mathfrak{N}}(U, S_j)$, so a valid minimum-distance decoder $M_2$
  under $d_{\mathfrak{N}}$ may output $S_j \neq S$
  (`exists_constantDimCode_subspaceUnique_not_atomicUnique` on $\mathbb{F}_2^5$
  with $k = 2$). Unconditionally, $S$ is always an optimal minimizer of $d_{\mathfrak{N}}(U, \cdot)$
  on $\mathcal{C}$ (`isAtomicMinDist_of_unique_subspaceMinDist`), so no $S_j \in \mathcal{C}$ has
  strictly smaller $d_{\mathfrak{N}}$-distance; moreover, for any nontrivial constant-dimension
  code, every atomic minimum-distance decoder $M_2$ is guaranteed to output $S$ if and only if
  $2 \le \dim_F(U \cap S)$ (`unique_atomicMinDist_of_unique_subspaceMinDist_of_two_le`,
  `IsAtomicMinDistDecoder.eq_of_unique_subspaceMinDist`, and
  `forall_isAtomicMinDistDecoder_eq_iff_two_le_of_nontrivial`).
-/

@[expose] public section

namespace Papers.arxiv_2603_21390

open SubspaceCode

section DecoderCharacterization

section GeneralDivisionRing

variable {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]

/-- If $S \in \mathcal{C}$ is the strict unique minimizer of `subspaceDist U` on $\mathcal{C}$,
then every classical minimum-distance decoder $M_1$ for $\mathcal{C}$ outputs $S$ on $U$. -/
theorem IsSubspaceMinDistDecoder.eq_of_unique_subspaceMinDist {C : Set (Submodule F V)}
    {M₁ : Submodule F V → Submodule F V} (hM₁ : IsSubspaceMinDistDecoder C M₁)
    {U S : Submodule F V} (hS : S ∈ C)
    (huniq : ∀ T ∈ C, T ≠ S → subspaceDist U S < subspaceDist U T) :
    M₁ U = S := by
  obtain ⟨hmem, hmin⟩ := isSubspaceMinDistDecoder_iff.mp hM₁ U
  by_contra hne
  exact (lt_irrefl _ ((huniq (M₁ U) hmem hne).trans_le (hmin S hS))).elim

/-- If $S \in \mathcal{C}$ is the strict unique minimizer of `atomicDist U` on $\mathcal{C}$,
then every atomic minimum-distance decoder $M_2$ for $\mathcal{C}$ outputs $S$ on $U$. -/
theorem IsAtomicMinDistDecoder.eq_of_unique_atomicMinDist {C : Set (Submodule F V)}
    {M₂ : Submodule F V → Submodule F V} (hM₂ : IsAtomicMinDistDecoder C M₂)
    {U S : Submodule F V} (hS : S ∈ C)
    (huniq : ∀ T ∈ C, T ≠ S → atomicDist U S < atomicDist U T) :
    M₂ U = S := by
  obtain ⟨hmem, hmin⟩ := isAtomicMinDistDecoder_iff.mp hM₂ U
  by_contra hne
  exact (lt_irrefl _ ((huniq (M₂ U) hmem hne).trans_le (hmin S hS))).elim

/-- Over any division ring, every classical minimum-distance decoder for $\mathcal{C}$ reconstructs
$S \in \mathcal{C}$ from $U$ if and only if $S$ is the strict unique minimizer of
`subspaceDist U` on $\mathcal{C}$. -/
theorem forall_isSubspaceMinDistDecoder_eq_iff {C : Set (Submodule F V)} {U S : Submodule F V}
    (hS : S ∈ C) :
    (∀ M₁, IsSubspaceMinDistDecoder C M₁ → M₁ U = S) ↔
      ∀ T ∈ C, T ≠ S → subspaceDist U S < subspaceDist U T := by
  classical
  refine ⟨fun hall T hT hne ↦ ?_,
    fun huniq M₁ hM₁ ↦ hM₁.eq_of_unique_subspaceMinDist hS huniq⟩
  obtain ⟨M₀, hM₀⟩ := exists_isSubspaceMinDistDecoder ⟨S, hS⟩
  have hM₀U : M₀ U = S := hall M₀ hM₀
  have hS_min : ∀ Z ∈ C, subspaceDist U S ≤ subspaceDist U Z := by
    rw [← hM₀U]
    exact (isSubspaceMinDistDecoder_iff.mp hM₀ U).2
  by_contra hnot_lt
  have hle : subspaceDist U T ≤ subspaceDist U S := Nat.le_of_not_lt hnot_lt
  let M₁ : Submodule F V → Submodule F V := fun W ↦ if W = U then T else M₀ W
  have hM₁ : IsSubspaceMinDistDecoder C M₁ := by
    rw [isSubspaceMinDistDecoder_iff]
    intro W
    by_cases hWU : W = U
    · subst hWU
      simp only [M₁, ↓reduceIte]
      exact ⟨hT, fun Z hZ ↦ hle.trans (hS_min Z hZ)⟩
    · simp only [M₁, hWU, ↓reduceIte]
      exact isSubspaceMinDistDecoder_iff.mp hM₀ W
  have hTU : M₁ U = S := hall M₁ hM₁
  simp only [M₁, ↓reduceIte] at hTU
  exact hne hTU

end GeneralDivisionRing

section FiniteFieldDecoders

variable {F V : Type*} [DivisionRing F] [Finite F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V]

/-- Over a finite division ring and finite-dimensional ambient space, every atomic minimum-distance
decoder for $\mathcal{C}$ reconstructs $S \in \mathcal{C}$ from $U$ if and only if $S$ is the
strict unique minimizer of `atomicDist U` on $\mathcal{C}$. -/
theorem forall_isAtomicMinDistDecoder_eq_iff {C : Set (Submodule F V)} {U S : Submodule F V}
    (hS : S ∈ C) :
    (∀ M₂, IsAtomicMinDistDecoder C M₂ → M₂ U = S) ↔
      ∀ T ∈ C, T ≠ S → atomicDist U S < atomicDist U T := by
  classical
  refine ⟨fun hall T hT hne ↦ ?_,
    fun huniq M₂ hM₂ ↦ hM₂.eq_of_unique_atomicMinDist hS huniq⟩
  obtain ⟨M₀, hM₀⟩ := exists_isAtomicMinDistDecoder ⟨S, hS⟩
  have hM₀U : M₀ U = S := hall M₀ hM₀
  have hS_min : ∀ Z ∈ C, atomicDist U S ≤ atomicDist U Z := by
    rw [← hM₀U]
    exact (isAtomicMinDistDecoder_iff.mp hM₀ U).2
  by_contra hnot_lt
  have hle : atomicDist U T ≤ atomicDist U S := le_of_not_gt hnot_lt
  let M₂ : Submodule F V → Submodule F V := fun W ↦ if W = U then T else M₀ W
  have hM₂ : IsAtomicMinDistDecoder C M₂ := by
    rw [isAtomicMinDistDecoder_iff]
    intro W
    by_cases hWU : W = U
    · subst hWU
      simp only [M₂, ↓reduceIte]
      exact ⟨hT, fun Z hZ ↦ hle.trans (hS_min Z hZ)⟩
    · simp only [M₂, hWU, ↓reduceIte]
      exact isAtomicMinDistDecoder_iff.mp hM₀ W
  have hTU : M₂ U = S := hall M₂ hM₂
  simp only [M₂, ↓reduceIte] at hTU
  exact hne hTU

end FiniteFieldDecoders

end DecoderCharacterization

section ConstantDimComparison

/-- Over a finite division ring $F$, for dimensions $m < n$, strict inequality
$f(m) < f(n)$ holds if and only if $2 \le n$ (reflecting $f(0) = f(1) = 1 < f(2)$). -/
theorem atomicDecompCount_lt_iff_of_lt (F : Type*) [DivisionRing F] [Finite F]
    {m n : ℕ} (hmn : m < n) :
    atomicDecompCount (Nat.card F) m < atomicDecompCount (Nat.card F) n ↔ 2 ≤ n := by
  have hq : 1 < Nat.card F := Finite.one_lt_card
  constructor
  · intro hlt
    by_contra hlt2
    have hm0 : m = 0 := by omega
    have hn1 : n = 1 := by omega
    rw [hm0, hn1, atomicDecompCount_zero, atomicDecompCount_one hq] at hlt
    exact lt_irrefl 1 hlt
  · intro hn2
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · rw [atomicDecompCount_zero, ← atomicDecompCount_one hq]
      exact atomicDecompCount_strictMonoOn_of_finiteField F
        (Set.mem_Ici.mpr (le_refl 1)) (Set.mem_Ici.mpr (by omega)) (by omega)
    · exact atomicDecompCount_strictMonoOn_of_finiteField F
        (Set.mem_Ici.mpr hm_pos) (Set.mem_Ici.mpr (by omega)) hmn

section ConstantDimSubspaceLemmas

variable {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- For codewords $S, T$ of a constant-dimension $k$ code, $d(U, S) \le d(U, T)$ holds if and only
if $\dim_F(U \cap T) \le \dim_F(U \cap S)$. -/
theorem subspaceDist_le_subspaceDist_iff_of_isConstantDimCode {k : ℕ} {C : Set (Submodule F V)}
    (hC : IsConstantDimCode k C) (U : Submodule F V) {S T : Submodule F V}
    (hS : S ∈ C) (hT : T ∈ C) :
    subspaceDist U S ≤ subspaceDist U T ↔
      Module.finrank F ↥(U ⊓ T) ≤ Module.finrank F ↥(U ⊓ S) := by
  have hUS := subspaceDist_add_two_mul_finrank_inf U S
  have hUT := subspaceDist_add_two_mul_finrank_inf U T
  rw [isConstantDimCode_iff.mp hC S hS] at hUS
  rw [isConstantDimCode_iff.mp hC T hT] at hUT
  omega

/-- For codewords $S, T$ of a constant-dimension $k$ code, $d(U, S) < d(U, T)$ holds if and only
if $\dim_F(U \cap T) < \dim_F(U \cap S)$. -/
theorem subspaceDist_lt_subspaceDist_iff_of_isConstantDimCode {k : ℕ} {C : Set (Submodule F V)}
    (hC : IsConstantDimCode k C) (U : Submodule F V) {S T : Submodule F V}
    (hS : S ∈ C) (hT : T ∈ C) :
    subspaceDist U S < subspaceDist U T ↔
      Module.finrank F ↥(U ⊓ T) < Module.finrank F ↥(U ⊓ S) := by
  have hUS := subspaceDist_add_two_mul_finrank_inf U S
  have hUT := subspaceDist_add_two_mul_finrank_inf U T
  rw [isConstantDimCode_iff.mp hC S hS] at hUS
  rw [isConstantDimCode_iff.mp hC T hT] at hUT
  omega

end ConstantDimSubspaceLemmas

section ConstantDimAtomicLemmas

variable {F V : Type*} [DivisionRing F] [Finite F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V]

/-- For codewords $S, T$ of a constant-dimension $k$ code over a finite division ring,
$d_{\mathfrak{N}}(U, S) \le d_{\mathfrak{N}}(U, T)$ holds if and only if
$\mathfrak{N}(U \cap T) \le \mathfrak{N}(U \cap S)$. -/
theorem atomicDist_le_atomicDist_iff_of_isConstantDimCode {k : ℕ} {C : Set (Submodule F V)}
    (hC : IsConstantDimCode k C) (U : Submodule F V) {S T : Submodule F V}
    (hS : S ∈ C) (hT : T ∈ C) :
    atomicDist U S ≤ atomicDist U T ↔
      minAtomicCount (U ⊓ T) ≤ minAtomicCount (U ⊓ S) := by
  rw [atomicDist_eq_atomicDecompCount U S, atomicDist_eq_atomicDecompCount U T,
    isConstantDimCode_iff.mp hC S hS, isConstantDimCode_iff.mp hC T hT,
    ← minAtomicCount_eq_atomicDecompCount (U ⊓ S),
    ← minAtomicCount_eq_atomicDecompCount (U ⊓ T)]
  constructor
  · intro h
    have hcast : (minAtomicCount (U ⊓ T) : ℝ) ≤ (minAtomicCount (U ⊓ S) : ℝ) := by linarith
    exact_mod_cast hcast
  · intro h
    have hcast : (minAtomicCount (U ⊓ T) : ℝ) ≤ (minAtomicCount (U ⊓ S) : ℝ) := by
      exact_mod_cast h
    linarith

/-- For codewords $S, T$ of a constant-dimension $k$ code over a finite division ring,
$d_{\mathfrak{N}}(U, S) < d_{\mathfrak{N}}(U, T)$ holds if and only if
$\mathfrak{N}(U \cap T) < \mathfrak{N}(U \cap S)$. -/
theorem atomicDist_lt_atomicDist_iff_of_isConstantDimCode {k : ℕ} {C : Set (Submodule F V)}
    (hC : IsConstantDimCode k C) (U : Submodule F V) {S T : Submodule F V}
    (hS : S ∈ C) (hT : T ∈ C) :
    atomicDist U S < atomicDist U T ↔
      minAtomicCount (U ⊓ T) < minAtomicCount (U ⊓ S) := by
  rw [atomicDist_eq_atomicDecompCount U S, atomicDist_eq_atomicDecompCount U T,
    isConstantDimCode_iff.mp hC S hS, isConstantDimCode_iff.mp hC T hT,
    ← minAtomicCount_eq_atomicDecompCount (U ⊓ S),
    ← minAtomicCount_eq_atomicDecompCount (U ⊓ T)]
  constructor
  · intro h
    have hcast : (minAtomicCount (U ⊓ T) : ℝ) < (minAtomicCount (U ⊓ S) : ℝ) := by linarith
    exact_mod_cast hcast
  · intro h
    have hcast : (minAtomicCount (U ⊓ T) : ℝ) < (minAtomicCount (U ⊓ S) : ℝ) := by
      exact_mod_cast h
    linarith

/-- Weak order preservation on constant-dimension codes: if $S, T \in \mathcal{C}$ satisfy
$d(U, S) \le d(U, T)$, then $d_{\mathfrak{N}}(U, S) \le d_{\mathfrak{N}}(U, T)$. -/
theorem atomicDist_le_of_subspaceDist_le_of_isConstantDimCode {k : ℕ} {C : Set (Submodule F V)}
    (hC : IsConstantDimCode k C) {U S T : Submodule F V} (hS : S ∈ C) (hT : T ∈ C)
    (hle : subspaceDist U S ≤ subspaceDist U T) :
    atomicDist U S ≤ atomicDist U T := by
  rw [atomicDist_le_atomicDist_iff_of_isConstantDimCode hC U hS hT,
    minAtomicCount_eq_atomicDecompCount, minAtomicCount_eq_atomicDecompCount]
  exact atomicDecompCount_mono_of_finiteField F
    ((subspaceDist_le_subspaceDist_iff_of_isConstantDimCode hC U hS hT).mp hle)

/-- **Unconditional optimality preservation for constant-dimension codes**: if $S \in \mathcal{C}$
is the unique minimizer of the classical subspace distance `subspaceDist U` on a constant-dimension
code $\mathcal{C}$, then $S$ is an optimal minimizer of `atomicDist U` on $\mathcal{C}$ (in
particular, no codeword $T \in \mathcal{C}$ can satisfy $d_{\mathfrak{N}}(U, T) <
d_{\mathfrak{N}}(U, S)$). -/
theorem isAtomicMinDist_of_unique_subspaceMinDist {k : ℕ} {C : Set (Submodule F V)}
    (hC : IsConstantDimCode k C) {U S : Submodule F V} (hS : S ∈ C)
    (huniq : ∀ T ∈ C, T ≠ S → subspaceDist U S < subspaceDist U T) :
    ∀ T ∈ C, atomicDist U S ≤ atomicDist U T := by
  intro T hT
  by_cases hTS : T = S
  · rw [hTS]
  · exact atomicDist_le_of_subspaceDist_le_of_isConstantDimCode hC hS hT (huniq T hT hTS).le

/-- **Repaired strict uniqueness for constant-dimension codes**: if $\mathcal{C}$ is a
constant-dimension $k$ code, $S \in \mathcal{C}$ is the strict unique minimizer of `subspaceDist U`
on $\mathcal{C}$, and $2 \le \dim_F(U \cap S)$, then $S$ is also the strict unique minimizer of
`atomicDist U` on $\mathcal{C}$. -/
theorem unique_atomicMinDist_of_unique_subspaceMinDist_of_two_le {k : ℕ} {C : Set (Submodule F V)}
    (hC : IsConstantDimCode k C) {U S : Submodule F V} (hS : S ∈ C)
    (hdim : 2 ≤ Module.finrank F ↥(U ⊓ S))
    (huniq : ∀ T ∈ C, T ≠ S → subspaceDist U S < subspaceDist U T) :
    ∀ T ∈ C, T ≠ S → atomicDist U S < atomicDist U T := by
  intro T hT hTS
  rw [atomicDist_lt_atomicDist_iff_of_isConstantDimCode hC U hS hT,
    minAtomicCount_eq_atomicDecompCount, minAtomicCount_eq_atomicDecompCount]
  have hlt_dim : Module.finrank F ↥(U ⊓ T) < Module.finrank F ↥(U ⊓ S) :=
    (subspaceDist_lt_subspaceDist_iff_of_isConstantDimCode hC U hS hT).mp (huniq T hT hTS)
  exact (atomicDecompCount_lt_iff_of_lt F hlt_dim).mpr hdim

/-- **Repaired decoder comparison for constant-dimension codes**: if $\mathcal{C}$ is a
constant-dimension $k$ code, $S \in \mathcal{C}$ is the strict unique minimizer of `subspaceDist U`
on $\mathcal{C}$, and $2 \le \dim_F(U \cap S)$, then every atomic minimum-distance decoder $M_2$
for $\mathcal{C}$ reconstructs $S$ from $U$ (`M₂ U = S`). -/
theorem IsAtomicMinDistDecoder.eq_of_unique_subspaceMinDist {k : ℕ} {C : Set (Submodule F V)}
    {M₂ : Submodule F V → Submodule F V} (hM₂ : IsAtomicMinDistDecoder C M₂)
    (hC : IsConstantDimCode k C) {U S : Submodule F V} (hS : S ∈ C)
    (hdim : 2 ≤ Module.finrank F ↥(U ⊓ S))
    (huniq : ∀ T ∈ C, T ≠ S → subspaceDist U S < subspaceDist U T) :
    M₂ U = S :=
  hM₂.eq_of_unique_atomicMinDist hS
    (unique_atomicMinDist_of_unique_subspaceMinDist_of_two_le hC hS hdim huniq)

/-- Distance-form of the repaired constant-dimension decoder comparison: if
$d(U, S) + 4 \le \dim_F U + k$ and $S \in \mathcal{C}$ is the strict unique minimizer of
`subspaceDist U` on the constant-dimension $k$ code $\mathcal{C}$, then every atomic
minimum-distance decoder $M_2$ satisfies `M₂ U = S`. -/
theorem IsAtomicMinDistDecoder.eq_of_unique_subspaceMinDist_of_dist_le {k : ℕ}
    {C : Set (Submodule F V)} {M₂ : Submodule F V → Submodule F V}
    (hM₂ : IsAtomicMinDistDecoder C M₂) (hC : IsConstantDimCode k C) {U S : Submodule F V}
    (hS : S ∈ C) (hdist : subspaceDist U S + 4 ≤ Module.finrank F U + k)
    (huniq : ∀ T ∈ C, T ≠ S → subspaceDist U S < subspaceDist U T) :
    M₂ U = S := by
  have hUS := subspaceDist_add_two_mul_finrank_inf U S
  rw [isConstantDimCode_iff.mp hC S hS] at hUS
  have hdim : 2 ≤ Module.finrank F ↥(U ⊓ S) := by omega
  exact hM₂.eq_of_unique_subspaceMinDist hC hS hdim huniq

/-- **Sharp characterization of unambiguous atomic decoding on nontrivial constant-dimension
codes**: when $\mathcal{C}$ is a nontrivial constant-dimension $k$ code and $S \in \mathcal{C}$ is
the strict unique minimizer of `subspaceDist U` on $\mathcal{C}$, every atomic minimum-distance
decoder $M_2$ reconstructs $S$ from $U$ if and only if $2 \le \dim_F(U \cap S)$. -/
theorem forall_isAtomicMinDistDecoder_eq_iff_two_le_of_nontrivial {k : ℕ} {C : Set (Submodule F V)}
    (hC : C.Nontrivial) (hdim : IsConstantDimCode k C) {U S : Submodule F V} (hS : S ∈ C)
    (huniq : ∀ T ∈ C, T ≠ S → subspaceDist U S < subspaceDist U T) :
    (∀ M₂, IsAtomicMinDistDecoder C M₂ → M₂ U = S) ↔ 2 ≤ Module.finrank F ↥(U ⊓ S) := by
  rw [forall_isAtomicMinDistDecoder_eq_iff hS]
  refine ⟨fun hatom ↦ ?_,
    fun h2 ↦ unique_atomicMinDist_of_unique_subspaceMinDist_of_two_le hdim hS h2 huniq⟩
  obtain ⟨T, hT, hTS⟩ := hC.exists_ne S
  have hlt_count : minAtomicCount (U ⊓ T) < minAtomicCount (U ⊓ S) :=
    (atomicDist_lt_atomicDist_iff_of_isConstantDimCode hdim U hS hT).mp (hatom T hT hTS)
  have hpos_UT : 0 < minAtomicCount (U ⊓ T) := minAtomicCount_pos (U ⊓ T)
  have hne_one : minAtomicCount (U ⊓ S) ≠ 1 := by omega
  have hnot_le_one : ¬ Module.finrank F ↥(U ⊓ S) ≤ 1 :=
    (minAtomicCount_eq_one_iff_finrank_le_one (U ⊓ S)).not.mp hne_one
  omega

end ConstantDimAtomicLemmas

end ConstantDimComparison

section CoordinateSubspaceHelpers

private def coordSpan (F : Type*) [DivisionRing F] {n : ℕ} (I : Finset (Fin n)) :
    Submodule F (Fin n → F) :=
  Submodule.span F ((fun i : Fin n ↦ Pi.single i (1 : F)) '' (I : Set (Fin n)))

private lemma mem_coordSpan {F : Type*} [DivisionRing F] {n : ℕ} {I : Finset (Fin n)}
    {v : Fin n → F} :
    v ∈ coordSpan F I ↔ ∀ i : Fin n, i ∉ I → v i = 0 := by
  constructor
  · intro hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro x ⟨j, hj, rfl⟩ i hi
      exact Pi.single_eq_of_ne (fun h ↦ hi (by subst h; exact hj)) 1
    · intro _ _
      rfl
    · intro x y _ _ hx hy i hi
      simp [hx i hi, hy i hi]
    · intro a x _ hx i hi
      simp [hx i hi]
  · intro hv
    have hv_sum : v = ∑ j ∈ I, v j • Pi.single j (1 : F) := by
      ext k
      rw [Finset.sum_apply]
      by_cases hk : k ∈ I
      · rw [Finset.sum_eq_single k]
        · simp
        · intro j _ hjk
          simp [Pi.single_eq_of_ne (Ne.symm hjk)]
        · intro hk'
          exact (hk' hk).elim
      · rw [hv k hk, Finset.sum_eq_zero]
        intro j hj
        have hkj : k ≠ j := fun h ↦ hk (h ▸ hj)
        simp [Pi.single_eq_of_ne hkj]
    rw [hv_sum]
    exact Submodule.sum_mem _ fun j hj ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)

private lemma coordSpan_inf {F : Type*} [DivisionRing F] {n : ℕ}
    (I J : Finset (Fin n)) :
    coordSpan F I ⊓ coordSpan F J = coordSpan F (I ∩ J) := by
  ext v
  simp only [Submodule.mem_inf, mem_coordSpan, Finset.mem_inter]
  exact ⟨fun ⟨hI, hJ⟩ i hi ↦ by
      by_cases h : i ∈ I
      · exact hJ i fun h' ↦ hi ⟨h, h'⟩
      · exact hI i h,
    fun h ↦ ⟨fun i hi ↦ h i fun h' ↦ hi h'.1, fun i hj ↦ h i fun h' ↦ hj h'.2⟩⟩

private lemma coordSpan_le_iff {F : Type*} [DivisionRing F] {n : ℕ}
    {I J : Finset (Fin n)} :
    coordSpan F I ≤ coordSpan F J ↔ I ⊆ J := by
  refine ⟨fun h i hi ↦ ?_, fun h ↦ Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr h))⟩
  by_contra hiJ
  have hmem : Pi.single i (1 : F) ∈ coordSpan F J :=
    h (Submodule.subset_span ⟨i, hi, rfl⟩)
  have h0 := (mem_coordSpan.mp hmem) i hiJ
  simp at h0

private lemma coordSpan_eq_iff {F : Type*} [DivisionRing F] {n : ℕ}
    {I J : Finset (Fin n)} :
    coordSpan F I = coordSpan F J ↔ I = J := by
  rw [le_antisymm_iff, coordSpan_le_iff, coordSpan_le_iff, Finset.Subset.antisymm_iff]

private lemma finrank_coordSpan {F : Type*} [DivisionRing F] {n : ℕ}
    (I : Finset (Fin n)) :
    Module.finrank F (coordSpan F I) = I.card := by
  let f : I → (Fin n → F) := fun i ↦ Pi.single i.1 (1 : F)
  have hf_li : LinearIndependent F f := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    have hj := congr_fun hg j.1
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, f] at hj
    rw [Finset.sum_eq_single j] at hj
    · simpa using hj
    · intro i _ hij
      have hij_val : j.1 ≠ i.1 := fun h ↦ hij (Subtype.ext h.symm)
      simp [Pi.single_eq_of_ne hij_val]
    · intro hj'
      exact (hj' (Finset.mem_univ j)).elim
  have hrange : Set.range f = (fun i : Fin n ↦ Pi.single i (1 : F)) '' (I : Set (Fin n)) := by
    ext x
    simp [f]
  rw [coordSpan, ← hrange, finrank_span_eq_card hf_li, Fintype.card_coe]

private lemma coordSpan_empty (F : Type*) [DivisionRing F] {n : ℕ} :
    coordSpan F (∅ : Finset (Fin n)) = ⊥ := by
  simp [coordSpan]

private lemma coordSpan_singleton (F : Type*) [DivisionRing F] {n : ℕ} (i : Fin n) :
    coordSpan F {i} = Submodule.span F {(Pi.single i (1 : F) : Fin n → F)} := by
  simp [coordSpan]

private lemma coordSpan_pair (F : Type*) [DivisionRing F] {n : ℕ} (i j : Fin n) :
    coordSpan F {i, j} =
      Submodule.span F {(Pi.single i (1 : F) : Fin n → F), (Pi.single j (1 : F) : Fin n → F)} := by
  simp [coordSpan, Set.image_insert_eq]

private lemma coordSpan_triple (F : Type*) [DivisionRing F] {n : ℕ} (i j k : Fin n) :
    coordSpan F {i, j, k} =
      Submodule.span F {(Pi.single i (1 : F) : Fin n → F),
        (Pi.single j (1 : F) : Fin n → F), (Pi.single k (1 : F) : Fin n → F)} := by
  simp [coordSpan, Set.image_insert_eq]

private lemma coordLine_notMem_singleton {F : Type*} [DivisionRing F] {n : ℕ}
    {i₀ i₁ : Fin n} (h01 : i₀ ≠ i₁) :
    Submodule.span F {(Pi.single i₀ (1 : F) : Fin n → F)} ∉
      ({Submodule.span F {(Pi.single i₁ (1 : F) : Fin n → F)}} :
        Finset (Submodule F (Fin n → F))) := by
  rw [Finset.mem_singleton, ← coordSpan_singleton, ← coordSpan_singleton, coordSpan_eq_iff]
  exact fun h ↦ h01 (Finset.singleton_injective h)

private lemma coordDiag_notMem_pair {F : Type*} [DivisionRing F] {n : ℕ}
    {i₀ i₁ : Fin n} (h01 : i₀ ≠ i₁) :
    (Submodule.span F {(Pi.single i₀ (1 : F) : Fin n → F) + (Pi.single i₁ (1 : F) : Fin n → F)} :
        Submodule F (Fin n → F)) ∉
      Finset.cons (Submodule.span F {(Pi.single i₀ (1 : F) : Fin n → F)})
        {Submodule.span F {(Pi.single i₁ (1 : F) : Fin n → F)}}
        (coordLine_notMem_singleton h01) := by
  intro hmem
  rcases Finset.mem_cons.mp hmem with h0 | h1
  · have hin : (Pi.single i₀ (1 : F) : Fin n → F) + (Pi.single i₁ (1 : F) : Fin n → F) ∈
        coordSpan F {i₀} := by
      rw [coordSpan_singleton, ← h0]
      exact Submodule.subset_span (Set.mem_singleton _)
    have hval := (mem_coordSpan.mp hin) i₁ (Finset.notMem_singleton.mpr h01.symm)
    simp [Pi.single_eq_of_ne h01.symm] at hval
  · rw [Finset.mem_singleton] at h1
    have hin : (Pi.single i₀ (1 : F) : Fin n → F) + (Pi.single i₁ (1 : F) : Fin n → F) ∈
        coordSpan F {i₁} := by
      rw [coordSpan_singleton, ← h1]
      exact Submodule.subset_span (Set.mem_singleton _)
    have hval := (mem_coordSpan.mp hin) i₀ (Finset.notMem_singleton.mpr h01)
    simp [Pi.single_eq_of_ne h01] at hval

private def coordPlaneInputAtoms (F : Type*) [DivisionRing F] {n : ℕ}
    (i₀ i₁ : Fin n) (h01 : i₀ ≠ i₁) : Finset (Submodule F (Fin n → F)) :=
  Finset.cons
    (Submodule.span F {(Pi.single i₀ (1 : F) : Fin n → F) + (Pi.single i₁ (1 : F) : Fin n → F)})
    (Finset.cons (Submodule.span F {(Pi.single i₀ (1 : F) : Fin n → F)})
      {Submodule.span F {(Pi.single i₁ (1 : F) : Fin n → F)}} (coordLine_notMem_singleton h01))
    (coordDiag_notMem_pair h01)

private lemma coordPlaneInputAtoms_isRedundant (F : Type*) [DivisionRing F] {n : ℕ}
    {i₀ i₁ : Fin n} (h01 : i₀ ≠ i₁)
    (hL₁ : Submodule.span F {(Pi.single i₀ (1 : F) : Fin n → F)} ∉
      ({Submodule.span F {(Pi.single i₁ (1 : F) : Fin n → F)}} :
        Finset (Submodule F (Fin n → F))))
    (hL₀₁ : (Submodule.span F
        {(Pi.single i₀ (1 : F) : Fin n → F) + (Pi.single i₁ (1 : F) : Fin n → F)} :
        Submodule F (Fin n → F)) ∉
      Finset.cons (Submodule.span F {(Pi.single i₀ (1 : F) : Fin n → F)})
        {Submodule.span F {(Pi.single i₁ (1 : F) : Fin n → F)}} hL₁) :
    IsRedundantAtomicDecomposition
      (Finset.cons
        (Submodule.span F
          {(Pi.single i₀ (1 : F) : Fin n → F) + (Pi.single i₁ (1 : F) : Fin n → F)})
        (Finset.cons (Submodule.span F {(Pi.single i₀ (1 : F) : Fin n → F)})
          {Submodule.span F {(Pi.single i₁ (1 : F) : Fin n → F)}} hL₁) hL₀₁)
      (Submodule.span F
        {(Pi.single i₀ (1 : F) : Fin n → F), (Pi.single i₁ (1 : F) : Fin n → F)}) := by
  have he₀ : (Pi.single i₀ (1 : F) : Fin n → F) ≠ 0 := fun h ↦ by
    have h0 := congr_fun h i₀
    simp at h0
  have he₁ : (Pi.single i₁ (1 : F) : Fin n → F) ≠ 0 := fun h ↦ by
    have h1 := congr_fun h i₁
    simp at h1
  have he₀₁ : ((Pi.single i₀ (1 : F) : Fin n → F) + (Pi.single i₁ (1 : F) : Fin n → F)) ≠ 0 :=
    fun h ↦ by
      have h0 := congr_fun h i₀
      simp [Pi.single_eq_of_ne h01] at h0
  rw [isRedundantAtomicDecomposition_iff, isAtomicDecomposition_iff]
  refine ⟨⟨fun A hA ↦ ?_, ?_⟩, ?_⟩
  · rcases Finset.mem_cons.mp hA with rfl | hA
    · exact isAtom_submodule_iff_finrank_eq_one.mpr (finrank_span_singleton he₀₁)
    · rcases Finset.mem_cons.mp hA with rfl | hA
      · exact isAtom_submodule_iff_finrank_eq_one.mpr (finrank_span_singleton he₀)
      · rw [Finset.mem_singleton.mp hA]
        exact isAtom_submodule_iff_finrank_eq_one.mpr (finrank_span_singleton he₁)
  · have hle_S :
        Submodule.span F
          {(Pi.single i₀ (1 : F) : Fin n → F) + (Pi.single i₁ (1 : F) : Fin n → F)} ≤
        Submodule.span F
          {(Pi.single i₀ (1 : F) : Fin n → F), (Pi.single i₁ (1 : F) : Fin n → F)} := by
      rw [Submodule.span_le, Set.singleton_subset_iff]
      exact Submodule.add_mem _ (Submodule.subset_span (Set.mem_insert _ _))
        (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    rw [Finset.sup_cons, Finset.sup_cons, Finset.sup_singleton,
      id_eq, id_eq, id_eq, ← Submodule.span_union, Set.singleton_union, sup_eq_right.mpr hle_S]
  · have hdim :
        Module.finrank F ↥(Submodule.span F
          {(Pi.single i₀ (1 : F) : Fin n → F), (Pi.single i₁ (1 : F) : Fin n → F)}) = 2 := by
      rw [← coordSpan_pair, finrank_coordSpan, Finset.card_pair h01]
    rw [hdim, Finset.card_cons, Finset.card_cons, Finset.card_singleton]
    decide

private lemma coordLine_isAtom (F : Type*) [DivisionRing F] {n : ℕ} (i : Fin n) :
    IsAtom (Submodule.span F {(Pi.single i (1 : F) : Fin n → F)}) := by
  have he : (Pi.single i (1 : F) : Fin n → F) ≠ 0 := fun h ↦ by
    have hi := congr_fun h i
    simp at hi
  exact isAtom_submodule_iff_finrank_eq_one.mpr (finrank_span_singleton he)

private lemma coordLine_disjoint_plane (F : Type*) [DivisionRing F] {n : ℕ}
    {i₀ i₁ i₂ : Fin n} (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂) :
    Disjoint (Submodule.span F {(Pi.single i₂ (1 : F) : Fin n → F)})
      (Submodule.span F
        {(Pi.single i₀ (1 : F) : Fin n → F), (Pi.single i₁ (1 : F) : Fin n → F)}) := by
  rw [disjoint_iff, ← coordSpan_singleton, ← coordSpan_pair, coordSpan_inf]
  have hempty : ({i₂} ∩ {i₀, i₁} : Finset (Fin n)) = ∅ := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_singleton, Finset.mem_insert, Finset.notMem_empty,
      iff_false, not_and]
    rintro rfl (h20 | h21)
    · exact h02 h20.symm
    · exact h12 h21.symm
  rw [hempty, coordSpan_empty]

private def coordPlaneChannel (F : Type*) [DivisionRing F] {n : ℕ}
    (i₀ i₁ i₂ : Fin n) (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂) :
    AtomicOperatorChannel F (Fin n → F) where
  transmitted := Submodule.span F
    {(Pi.single i₀ (1 : F) : Fin n → F), (Pi.single i₁ (1 : F) : Fin n → F)}
  inputAtoms := coordPlaneInputAtoms F i₀ i₁ h01
  survivingAtoms := {Submodule.span F {(Pi.single i₀ (1 : F) : Fin n → F)}}
  insertedAtoms := {Submodule.span F {(Pi.single i₂ (1 : F) : Fin n → F)}}
  isRedundant := coordPlaneInputAtoms_isRedundant F h01 _ _
  surviving_subset := Finset.singleton_subset_iff.mpr
    (Finset.mem_cons_of_mem (Finset.mem_cons_self _ _))
  inserted_isAtom B hB := by
    rw [Finset.mem_singleton.mp hB]
    exact coordLine_isAtom F i₂
  inserted_disjoint B hB := by
    rw [Finset.mem_singleton.mp hB]
    exact coordLine_disjoint_plane F h02 h12

private lemma coordPlaneChannel_received (F : Type*) [DivisionRing F] {n : ℕ}
    (i₀ i₁ i₂ : Fin n) (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂) :
    (coordPlaneChannel F i₀ i₁ i₂ h01 h02 h12).received =
      Submodule.span F
        {(Pi.single i₀ (1 : F) : Fin n → F), (Pi.single i₂ (1 : F) : Fin n → F)} := by
  rw [AtomicOperatorChannel.received_def, AtomicOperatorChannel.errorSpace_def]
  change ({Submodule.span F {(Pi.single i₀ (1 : F) : Fin n → F)}} : Finset _).sup id ⊔
    ({Submodule.span F {(Pi.single i₂ (1 : F) : Fin n → F)}} : Finset _).sup id = _
  rw [Finset.sup_singleton, Finset.sup_singleton, id_eq, id_eq, ← Submodule.span_union,
    Set.singleton_union]

end CoordinateSubspaceHelpers

section ErratumTwoCounterexample

/-- **Boundary counterexample for constant-dimension decoder comparison** on $\mathbb{F}_2^5$
($k = 2$): there exist a nontrivial constant-dimension $2$ code $\mathcal{C} = \{S_1, S_2\}$,
an `AtomicOperatorChannel` configuration `ch` transmitting $S_1 = \langle e_0, e_1 \rangle$ and
receiving $U = \langle e_0, e_4 \rangle$ ($\dim U = 2$, $\dim(U \cap S_1) = 1$,
$\dim(U \cap S_2) = 0$), and a valid atomic minimum-distance decoder $M_2$ such that:
1. $S_1$ is the strict unique minimizer of `subspaceDist U` on $\mathcal{C}$ ($d(U, S_1) = 2 < 4 =
   d(U, S_2)$), so every classical minimum-distance decoder $M_1$ outputs $S_1$;
2. $S_1$ and $S_2$ are tied under `atomicDist U` ($d_{\mathfrak{N}}(U, S_1) = 4 =
   d_{\mathfrak{N}}(U, S_2)$); and
3. `IsAtomicMinDistDecoder C M₂` holds while `M₂ U = S₂ ≠ S₁`. -/
theorem exists_constantDimCode_subspaceUnique_not_atomicUnique :
    ∃ (C : Set (Submodule (ZMod 2) (Fin 5 → ZMod 2)))
      (ch : AtomicOperatorChannel (ZMod 2) (Fin 5 → ZMod 2))
      (S₂ : Submodule (ZMod 2) (Fin 5 → ZMod 2))
      (M₂ : Submodule (ZMod 2) (Fin 5 → ZMod 2) → Submodule (ZMod 2) (Fin 5 → ZMod 2)),
      IsConstantDimCode 2 C ∧ C.Nontrivial ∧
        ch.transmitted ∈ C ∧ S₂ ∈ C ∧ S₂ ≠ ch.transmitted ∧
        ch.survivingAtoms.card = 1 ∧ ch.insertedAtoms.card = 1 ∧
        Module.finrank (ZMod 2) ch.received = 2 ∧
        subspaceDist ch.received ch.transmitted = 2 ∧
        subspaceDist ch.received S₂ = 4 ∧
        (∀ T ∈ C, T ≠ ch.transmitted →
          subspaceDist ch.received ch.transmitted < subspaceDist ch.received T) ∧
        (∀ M₁, IsSubspaceMinDistDecoder C M₁ → M₁ ch.received = ch.transmitted) ∧
        atomicDist ch.received ch.transmitted = 4 ∧
        atomicDist ch.received S₂ = 4 ∧
        IsAtomicMinDistDecoder C M₂ ∧ M₂ ch.received = S₂ := by
  classical
  let ch : AtomicOperatorChannel (ZMod 2) (Fin 5 → ZMod 2) :=
    coordPlaneChannel (ZMod 2) 0 1 4 (by decide) (by decide) (by decide)
  let S₁ : Submodule (ZMod 2) (Fin 5 → ZMod 2) := ch.transmitted
  let S₂ : Submodule (ZMod 2) (Fin 5 → ZMod 2) := coordSpan (ZMod 2) {2, 3}
  let U : Submodule (ZMod 2) (Fin 5 → ZMod 2) := ch.received
  let C : Set (Submodule (ZMod 2) (Fin 5 → ZMod 2)) := {S₁, S₂}
  have hS₁_eq : S₁ = coordSpan (ZMod 2) {0, 1} :=
    (coordSpan_pair (ZMod 2) 0 1).symm
  have hU_eq : U = coordSpan (ZMod 2) {0, 4} :=
    (coordPlaneChannel_received (ZMod 2) 0 1 4 (by decide) (by decide) (by decide)).trans
      (coordSpan_pair (ZMod 2) 0 4).symm
  have hdim_S₁ : Module.finrank (ZMod 2) S₁ = 2 := by
    rw [hS₁_eq, finrank_coordSpan]
    decide
  have hdim_S₂ : Module.finrank (ZMod 2) S₂ = 2 := by
    rw [finrank_coordSpan]
    decide
  have hdim_U : Module.finrank (ZMod 2) U = 2 := by
    rw [hU_eq, finrank_coordSpan]
    decide
  have hdim_US₁ : Module.finrank (ZMod 2) ↥(U ⊓ S₁) = 1 := by
    rw [hU_eq, hS₁_eq, coordSpan_inf, finrank_coordSpan]
    decide
  have hdim_US₂ : Module.finrank (ZMod 2) ↥(U ⊓ S₂) = 0 := by
    rw [hU_eq, coordSpan_inf, finrank_coordSpan]
    decide
  have hS₂_ne_S₁ : S₂ ≠ S₁ := by
    rw [hS₁_eq]
    exact mt coordSpan_eq_iff.mp (by decide)
  have hC_dim : IsConstantDimCode 2 C := by
    rw [isConstantDimCode_iff]
    rintro X (rfl | rfl)
    · exact hdim_S₁
    · exact hdim_S₂
  have hC_nontriv : C.Nontrivial :=
    ⟨S₁, Set.mem_insert S₁ {S₂}, S₂, Set.mem_insert_of_mem S₁ rfl, hS₂_ne_S₁.symm⟩
  have hd_US₁ : subspaceDist U S₁ = 2 := by
    rw [subspaceDist_eq_add_sub_two_mul, hdim_U, hdim_S₁, hdim_US₁]
  have hd_US₂ : subspaceDist U S₂ = 4 := by
    rw [subspaceDist_eq_add_sub_two_mul, hdim_U, hdim_S₂, hdim_US₂]
  have huniq_d : ∀ T ∈ C, T ≠ S₁ → subspaceDist U S₁ < subspaceDist U T := by
    rintro T (rfl | rfl) hne
    · exact (hne rfl).elim
    · rw [hd_US₁, hd_US₂]
      decide
  have hf2_2 : atomicDecompCount 2 2 = 3 := by
    rw [atomicDecompCount_def]
    decide
  have hatom_US₁ : atomicDist U S₁ = 4 := by
    rw [atomicDist_eq_atomicDecompCount, Nat.card_zmod, hdim_U, hdim_S₁, hdim_US₁, hf2_2,
      atomicDecompCount_one (by decide : 1 < 2)]
    norm_num
  have hatom_US₂ : atomicDist U S₂ = 4 := by
    rw [atomicDist_eq_atomicDecompCount, Nat.card_zmod, hdim_U, hdim_S₂, hdim_US₂, hf2_2,
      atomicDecompCount_zero]
    norm_num
  let M₂ : Submodule (ZMod 2) (Fin 5 → ZMod 2) → Submodule (ZMod 2) (Fin 5 → ZMod 2) :=
    fun W ↦ if atomicDist W S₂ ≤ atomicDist W S₁ then S₂ else S₁
  have hM₂ : IsAtomicMinDistDecoder C M₂ := by
    rw [isAtomicMinDistDecoder_iff]
    intro W
    by_cases hle : atomicDist W S₂ ≤ atomicDist W S₁
    · simp only [M₂, hle, ↓reduceIte]
      refine ⟨Set.mem_insert_of_mem S₁ rfl, ?_⟩
      rintro T (rfl | rfl)
      · exact hle
      · exact le_rfl
    · simp only [M₂, hle, ↓reduceIte]
      refine ⟨Set.mem_insert S₁ {S₂}, ?_⟩
      rintro T (rfl | rfl)
      · exact le_rfl
      · exact le_of_not_ge hle
  have hM₂U : M₂ U = S₂ := by
    simp only [M₂, hatom_US₁, hatom_US₂, le_refl, ↓reduceIte]
  refine ⟨C, ch, S₂, M₂, hC_dim, hC_nontriv, Set.mem_insert S₁ {S₂},
    Set.mem_insert_of_mem S₁ rfl, hS₂_ne_S₁, rfl, rfl, hdim_U, hd_US₁, hd_US₂, huniq_d,
    fun M₁ hM₁ ↦ hM₁.eq_of_unique_subspaceMinDist (Set.mem_insert S₁ {S₂}) huniq_d,
    hatom_US₁, hatom_US₂, hM₂, hM₂U⟩

end ErratumTwoCounterexample

section WorkedExampleF257

/-- Primality of `257`, equipping `ZMod 257` ($\mathbb{F}_{257}$) with its finite-field structure
for the mixed-dimension comparison example. -/
local instance instFactPrime257 : Fact (Nat.Prime 257) := ⟨by norm_num⟩

/-- First codeword $S_1 = \langle e_0, e_1 \rangle \le \mathbb{F}_{257}^4$ in the worked
mixed-dimension example. -/
def exampleF257S1 : Submodule (ZMod 257) (Fin 4 → ZMod 257) :=
  Submodule.span (ZMod 257) {Pi.single 0 1, Pi.single 1 1}

/-- Definitional expansion of `Papers.arxiv_2603_21390.exampleF257S1`. -/
theorem exampleF257S1_def :
    exampleF257S1 = Submodule.span (ZMod 257) {Pi.single 0 1, Pi.single 1 1} := rfl

/-- Second codeword $S_2 = \langle e_0, e_1, e_2 \rangle \le \mathbb{F}_{257}^4$ in the worked
mixed-dimension example. -/
def exampleF257S2 : Submodule (ZMod 257) (Fin 4 → ZMod 257) :=
  Submodule.span (ZMod 257) {Pi.single 0 1, Pi.single 1 1, Pi.single 2 1}

/-- Definitional expansion of `Papers.arxiv_2603_21390.exampleF257S2`. -/
theorem exampleF257S2_def :
    exampleF257S2 = Submodule.span (ZMod 257) {Pi.single 0 1, Pi.single 1 1, Pi.single 2 1} := rfl

/-- Received subspace $U = \langle e_0, e_2 \rangle \le \mathbb{F}_{257}^4$ in the worked
mixed-dimension example. -/
def exampleF257U : Submodule (ZMod 257) (Fin 4 → ZMod 257) :=
  Submodule.span (ZMod 257) {Pi.single 0 1, Pi.single 2 1}

/-- Definitional expansion of `Papers.arxiv_2603_21390.exampleF257U`. -/
theorem exampleF257U_def :
    exampleF257U = Submodule.span (ZMod 257) {Pi.single 0 1, Pi.single 2 1} := rfl

/-- Explicit `AtomicOperatorChannel` on $\mathbb{F}_{257}^4$ transmitting `exampleF257S1` via the
redundant $3$-atom input decomposition $\{\langle e_0 \rangle, \langle e_1 \rangle,
\langle e_0 + e_1 \rangle\}$, retaining $\{\langle e_0 \rangle\}$, and inserting the disjoint atom
$\{\langle e_2 \rangle\}$ to produce `exampleF257U`. -/
def exampleF257Channel : AtomicOperatorChannel (ZMod 257) (Fin 4 → ZMod 257) where
  transmitted := exampleF257S1
  inputAtoms :=
    Finset.cons
      (Submodule.span (ZMod 257)
        {(Pi.single 0 1 : Fin 4 → ZMod 257) + (Pi.single 1 1 : Fin 4 → ZMod 257)})
      (Finset.cons (Submodule.span (ZMod 257) {(Pi.single 0 1 : Fin 4 → ZMod 257)})
        {Submodule.span (ZMod 257) {(Pi.single 1 1 : Fin 4 → ZMod 257)}}
        (by exact coordLine_notMem_singleton (by decide)))
      (by exact coordDiag_notMem_pair (by decide))
  survivingAtoms := {Submodule.span (ZMod 257) {(Pi.single 0 1 : Fin 4 → ZMod 257)}}
  insertedAtoms := {Submodule.span (ZMod 257) {(Pi.single 2 1 : Fin 4 → ZMod 257)}}
  isRedundant := by
    rw [exampleF257S1_def]
    exact coordPlaneInputAtoms_isRedundant (ZMod 257) (by decide) _ _
  surviving_subset := Finset.singleton_subset_iff.mpr
    (Finset.mem_cons_of_mem (Finset.mem_cons_self _ _))
  inserted_isAtom B hB := by
    rw [Finset.mem_singleton.mp hB]
    exact coordLine_isAtom (ZMod 257) 2
  inserted_disjoint B hB := by
    rw [Finset.mem_singleton.mp hB, exampleF257S1_def]
    exact coordLine_disjoint_plane (ZMod 257) (by decide) (by decide)

/-- The transmitted subspace of `exampleF257Channel` is `exampleF257S1`. -/
@[simp, grind =]
theorem exampleF257Channel_transmitted :
    exampleF257Channel.transmitted = exampleF257S1 := rfl

/-- The received subspace of `exampleF257Channel` is `exampleF257U`. -/
theorem exampleF257Channel_received :
    exampleF257Channel.received = exampleF257U := by
  rw [AtomicOperatorChannel.received_def, AtomicOperatorChannel.errorSpace_def, exampleF257U_def]
  change ({Submodule.span (ZMod 257) {(Pi.single 0 1 : Fin 4 → ZMod 257)}} : Finset _).sup id ⊔
    ({Submodule.span (ZMod 257) {(Pi.single 2 1 : Fin 4 → ZMod 257)}} : Finset _).sup id = _
  rw [Finset.sup_singleton, Finset.sup_singleton, id_eq, id_eq, ← Submodule.span_union,
    Set.singleton_union]

/-- The surviving subspace $S_1 \cap U$ of `exampleF257Channel` is $\langle e_0 \rangle$. -/
theorem exampleF257Channel_survivingSubspace :
    exampleF257Channel.survivingSubspace =
      Submodule.span (ZMod 257) {(Pi.single 0 1 : Fin 4 → ZMod 257)} := by
  rw [AtomicOperatorChannel.survivingSubspace_def, exampleF257Channel_transmitted,
    exampleF257Channel_received, exampleF257S1_def, exampleF257U_def,
    ← coordSpan_pair, ← coordSpan_pair, coordSpan_inf]
  have hinter : ({0, 1} ∩ {0, 2} : Finset (Fin 4)) = {0} := by decide
  rw [hinter, coordSpan_singleton]

/-- The redundant input decomposition of `exampleF257Channel` consists of `3` atoms. -/
@[simp, grind =]
theorem exampleF257Channel_inputAtoms_card :
    exampleF257Channel.inputAtoms.card = 3 := rfl

/-- Exactly `1` input atom survives in `exampleF257Channel`. -/
@[simp, grind =]
theorem exampleF257Channel_survivingAtoms_card :
    exampleF257Channel.survivingAtoms.card = 1 := rfl

/-- Exactly `1` disjoint error atom is inserted in `exampleF257Channel`. -/
@[simp, grind =]
theorem exampleF257Channel_insertedAtoms_card :
    exampleF257Channel.insertedAtoms.card = 1 := rfl

private lemma exampleF257S1_eq_coordSpan :
    exampleF257S1 = coordSpan (ZMod 257) {0, 1} :=
  (coordSpan_pair (ZMod 257) 0 1).symm

private lemma exampleF257S2_eq_coordSpan :
    exampleF257S2 = coordSpan (ZMod 257) {0, 1, 2} :=
  (coordSpan_triple (ZMod 257) 0 1 2).symm

private lemma exampleF257U_eq_coordSpan :
    exampleF257U = coordSpan (ZMod 257) {0, 2} :=
  (coordSpan_pair (ZMod 257) 0 2).symm

/-- Containment $S_1 \le S_2$ between the two codewords in $\mathbb{F}_{257}^4$. -/
theorem exampleF257S1_le_exampleF257S2 : exampleF257S1 ≤ exampleF257S2 := by
  rw [exampleF257S1_eq_coordSpan, exampleF257S2_eq_coordSpan, coordSpan_le_iff]
  decide

/-- Containment $U \le S_2$ between the received subspace and $S_2$ in $\mathbb{F}_{257}^4$. -/
theorem exampleF257U_le_exampleF257S2 : exampleF257U ≤ exampleF257S2 := by
  rw [exampleF257U_eq_coordSpan, exampleF257S2_eq_coordSpan, coordSpan_le_iff]
  decide

/-- Distinctness $S_1 \neq S_2$ of the two codewords in $\mathbb{F}_{257}^4$. -/
theorem exampleF257S1_ne_exampleF257S2 : exampleF257S1 ≠ exampleF257S2 := by
  rw [exampleF257S1_eq_coordSpan, exampleF257S2_eq_coordSpan]
  exact mt coordSpan_eq_iff.mp (by decide)

/-- The codeword $S_1 \le \mathbb{F}_{257}^4$ has dimension `2`. -/
@[simp, grind =]
theorem finrank_exampleF257S1 : Module.finrank (ZMod 257) exampleF257S1 = 2 := by
  rw [exampleF257S1_eq_coordSpan, finrank_coordSpan]
  decide

/-- The codeword $S_2 \le \mathbb{F}_{257}^4$ has dimension `3`. -/
@[simp, grind =]
theorem finrank_exampleF257S2 : Module.finrank (ZMod 257) exampleF257S2 = 3 := by
  rw [exampleF257S2_eq_coordSpan, finrank_coordSpan]
  decide

/-- The received subspace $U \le \mathbb{F}_{257}^4$ has dimension `2`. -/
@[simp, grind =]
theorem finrank_exampleF257U : Module.finrank (ZMod 257) exampleF257U = 2 := by
  rw [exampleF257U_eq_coordSpan, finrank_coordSpan]
  decide

/-- The pair $\{S_1, S_2\}$ in $\mathbb{F}_{257}^4$ is a genuinely mixed-dimension code: it fails
`IsConstantDimCode k` for every $k \in \mathbb{N}$. -/
theorem not_isConstantDimCode_exampleF257 (k : ℕ) :
    ¬ IsConstantDimCode k ({exampleF257S1, exampleF257S2} :
      Set (Submodule (ZMod 257) (Fin 4 → ZMod 257))) := by
  intro hk
  have h1 := isConstantDimCode_iff.mp hk exampleF257S1 (Set.mem_insert _ _)
  have h2 := isConstantDimCode_iff.mp hk exampleF257S2 (Set.mem_insert_of_mem _ rfl)
  rw [finrank_exampleF257S1] at h1
  rw [finrank_exampleF257S2] at h2
  omega

/-- Over $\mathbb{F}_{257}$, a $1$-dimensional subspace has `1` minimal atomic decomposition. -/
theorem atomicDecompCount_257_one : atomicDecompCount 257 1 = 1 :=
  atomicDecompCount_one (by norm_num)

/-- Over $\mathbb{F}_{257}$, a $2$-dimensional subspace has `33153` minimal atomic decompositions.
-/
theorem atomicDecompCount_257_two : atomicDecompCount 257 2 = 33153 := by
  rw [atomicDecompCount_def]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, Nat.factorial]
  norm_num

/-- Over $\mathbb{F}_{257}$, a $3$-dimensional subspace has `48397976536193` minimal atomic
decompositions. -/
theorem atomicDecompCount_257_three : atomicDecompCount 257 3 = 48397976536193 := by
  rw [atomicDecompCount_def]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, Nat.factorial]
  norm_num

/-- Every $1$-dimensional subspace $A_1 \le \mathbb{F}_{257}^4$ satisfies $\mathfrak{N}(A_1) = 1$.
-/
theorem minAtomicCount_f257_of_finrank_eq_one
    {A₁ : Submodule (ZMod 257) (Fin 4 → ZMod 257)}
    (hA₁ : Module.finrank (ZMod 257) A₁ = 1) :
    minAtomicCount A₁ = 1 := by
  rw [minAtomicCount_eq_atomicDecompCount, Nat.card_zmod, hA₁, atomicDecompCount_257_one]

/-- Every $2$-dimensional subspace $A_2 \le \mathbb{F}_{257}^4$ satisfies
$\mathfrak{N}(A_2) = 33153$. -/
theorem minAtomicCount_f257_of_finrank_eq_two
    {A₂ : Submodule (ZMod 257) (Fin 4 → ZMod 257)}
    (hA₂ : Module.finrank (ZMod 257) A₂ = 2) :
    minAtomicCount A₂ = 33153 := by
  rw [minAtomicCount_eq_atomicDecompCount, Nat.card_zmod, hA₂, atomicDecompCount_257_two]

/-- Every $3$-dimensional subspace $A_3 \le \mathbb{F}_{257}^4$ satisfies
$\mathfrak{N}(A_3) = 48397976536193$. -/
theorem minAtomicCount_f257_of_finrank_eq_three
    {A₃ : Submodule (ZMod 257) (Fin 4 → ZMod 257)}
    (hA₃ : Module.finrank (ZMod 257) A₃ = 3) :
    minAtomicCount A₃ = 48397976536193 := by
  rw [minAtomicCount_eq_atomicDecompCount, Nat.card_zmod, hA₃, atomicDecompCount_257_three]

private lemma finrank_exampleF257U_inf_S1 :
    Module.finrank (ZMod 257) ↥(exampleF257U ⊓ exampleF257S1) = 1 := by
  rw [exampleF257U_eq_coordSpan, exampleF257S1_eq_coordSpan, coordSpan_inf, finrank_coordSpan]
  decide

private lemma finrank_exampleF257U_inf_S2 :
    Module.finrank (ZMod 257) ↥(exampleF257U ⊓ exampleF257S2) = 2 := by
  rw [inf_eq_left.mpr exampleF257U_le_exampleF257S2, finrank_exampleF257U]

/-- Classical subspace distance $d(U, S_1) = 2$ in the $\mathbb{F}_{257}^4$ example. -/
theorem subspaceDist_exampleF257U_exampleF257S1 :
    subspaceDist exampleF257U exampleF257S1 = 2 := by
  rw [subspaceDist_eq_add_sub_two_mul, finrank_exampleF257U, finrank_exampleF257S1,
    finrank_exampleF257U_inf_S1]

/-- Classical subspace distance $d(U, S_2) = 1$ in the $\mathbb{F}_{257}^4$ example. -/
theorem subspaceDist_exampleF257U_exampleF257S2 :
    subspaceDist exampleF257U exampleF257S2 = 1 := by
  rw [subspaceDist_eq_add_sub_two_mul, finrank_exampleF257U, finrank_exampleF257S2,
    finrank_exampleF257U_inf_S2]

/-- Under classical subspace distance, $U$ is strictly closer to $S_2$ than to the transmitted
codeword $S_1$ ($d(U, S_2) = 1 < 2 = d(U, S_1)$). -/
theorem subspaceDist_exampleF257U_S2_lt_S1 :
    subspaceDist exampleF257U exampleF257S2 < subspaceDist exampleF257U exampleF257S1 := by
  rw [subspaceDist_exampleF257U_exampleF257S2, subspaceDist_exampleF257U_exampleF257S1]
  norm_num

/-- Every classical minimum-distance decoder $M_1$ for $\{S_1, S_2\}$ outputs $S_2$ on $U$, failing
to recover the transmitted codeword $S_1$. -/
theorem IsSubspaceMinDistDecoder.apply_exampleF257U
    {M₁ : Submodule (ZMod 257) (Fin 4 → ZMod 257) → Submodule (ZMod 257) (Fin 4 → ZMod 257)}
    (hM₁ : IsSubspaceMinDistDecoder {exampleF257S1, exampleF257S2} M₁) :
    M₁ exampleF257U = exampleF257S2 := by
  refine hM₁.eq_of_unique_subspaceMinDist (Set.mem_insert_of_mem _ rfl) ?_
  rintro T (rfl | rfl) hne
  · exact subspaceDist_exampleF257U_S2_lt_S1
  · exact (hne rfl).elim

/-- Atomic distance $d_{\mathfrak{N}}(U, S_1) = 66304$ in the $\mathbb{F}_{257}^4$ example. -/
theorem atomicDist_exampleF257U_exampleF257S1 :
    atomicDist exampleF257U exampleF257S1 = 66304 := by
  rw [atomicDist_eq_atomicDecompCount, Nat.card_zmod, finrank_exampleF257U,
    finrank_exampleF257S1, finrank_exampleF257U_inf_S1, atomicDecompCount_257_two,
    atomicDecompCount_257_one]
  norm_num

/-- Atomic distance $d_{\mathfrak{N}}(U, S_2) = 48397976503040$ in the $\mathbb{F}_{257}^4$ example.
-/
theorem atomicDist_exampleF257U_exampleF257S2 :
    atomicDist exampleF257U exampleF257S2 = 48397976503040 := by
  rw [atomicDist_eq_atomicDecompCount, Nat.card_zmod, finrank_exampleF257U,
    finrank_exampleF257S2, finrank_exampleF257U_inf_S2, atomicDecompCount_257_two,
    atomicDecompCount_257_three]
  norm_num

/-- Under the $\mathfrak{N}$-induced distance, $U$ is strictly closer to the transmitted codeword
$S_1$ than to $S_2$ ($66304 < 48397976503040$). -/
theorem atomicDist_exampleF257U_S1_lt_S2 :
    atomicDist exampleF257U exampleF257S1 < atomicDist exampleF257U exampleF257S2 := by
  rw [atomicDist_exampleF257U_exampleF257S1, atomicDist_exampleF257U_exampleF257S2]
  norm_num

/-- Every atomic minimum-distance decoder $M_2$ for $\{S_1, S_2\}$ uniquely recovers the
transmitted codeword $S_1$ from $U$. -/
theorem IsAtomicMinDistDecoder.apply_exampleF257U
    {M₂ : Submodule (ZMod 257) (Fin 4 → ZMod 257) → Submodule (ZMod 257) (Fin 4 → ZMod 257)}
    (hM₂ : IsAtomicMinDistDecoder {exampleF257S1, exampleF257S2} M₂) :
    M₂ exampleF257U = exampleF257S1 := by
  refine hM₂.eq_of_unique_atomicMinDist (Set.mem_insert _ _) ?_
  rintro T (rfl | rfl) hne
  · exact (hne rfl).elim
  · exact atomicDist_exampleF257U_S1_lt_S2

/-- Complete summary of the worked $\mathbb{F}_{257}^4$ mixed-dimension example:
`exampleF257Channel` transmits $S_1$ and receives $U$, classical and atomic minimum-distance
decoders both exist on $\{S_1, S_2\}$, every classical decoder $M_1$ misdecodes $U$ to
$S_2 \neq S_1$, and every atomic decoder $M_2$ recovers $S_1$. -/
theorem exampleF257_subspace_fails_atomic_recovers :
    let C : Set (Submodule (ZMod 257) (Fin 4 → ZMod 257)) := {exampleF257S1, exampleF257S2}
    exampleF257Channel.transmitted = exampleF257S1 ∧
      exampleF257Channel.received = exampleF257U ∧
      (∃ M₁, IsSubspaceMinDistDecoder C M₁) ∧
      (∃ M₂, IsAtomicMinDistDecoder C M₂) ∧
      (∀ M₁, IsSubspaceMinDistDecoder C M₁ →
        M₁ exampleF257U = exampleF257S2 ∧ M₁ exampleF257U ≠ exampleF257S1) ∧
      (∀ M₂, IsAtomicMinDistDecoder C M₂ → M₂ exampleF257U = exampleF257S1) := by
  have hne_C : ({exampleF257S1, exampleF257S2} :
      Set (Submodule (ZMod 257) (Fin 4 → ZMod 257))).Nonempty :=
    ⟨exampleF257S1, Set.mem_insert _ _⟩
  exact ⟨exampleF257Channel_transmitted, exampleF257Channel_received,
    exists_isSubspaceMinDistDecoder hne_C, exists_isAtomicMinDistDecoder hne_C,
    fun M₁ hM₁ ↦ ⟨hM₁.apply_exampleF257U,
      fun h ↦ exampleF257S1_ne_exampleF257S2 (h.symm.trans hM₁.apply_exampleF257U)⟩,
    fun M₂ hM₂ ↦ hM₂.apply_exampleF257U⟩

end WorkedExampleF257

end Papers.arxiv_2603_21390

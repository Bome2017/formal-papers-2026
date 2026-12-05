module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noga Ron-Zewi, Mor Weiss, "Zero-knowledge
   and Quantum CSS Codes Are Equivalent", arXiv:2603.08941 (v1),
   https://arxiv.org/abs/2603.08941. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_08941.QuantumCSS

import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Section 3: Zero-Knowledge and Quantum CSS Codes Are Equivalent

This module formalizes Section 3 of Noga Ron-Zewi and Mor Weiss,
*"Zero-knowledge and Quantum CSS Codes Are Equivalent"* (`arXiv:2603.08941v1`, lines 152–263):

1. **Row restrictions and support characterizations** (Section 3, lines 191–235):
   * `restrictRows G I`: the row restriction
     $G|_{\mathcal{I}} \in \mathbb{F}^{\mathcal{I} \times k}$ of a matrix
     $G \in \mathbb{F}^{n \times k}$ to a coordinate subset $\mathcal{I} \subseteq [n]$.
   * `randEncodingRestrictPMF_eq_iff_zero_mem_support`: Claim 3.4, proving
     that $\mathsf{Enc}(\mathsf{m})|_{\mathcal{I}} \equiv \mathsf{Enc}(\mathsf{m}')|_{\mathcal{I}}$
     for all $\mathsf{m}, \mathsf{m}' \in \mathbb{F}^{k'}$ if and only if
     $0 \in \mathrm{Supp}(\mathsf{Enc}(\mathsf{m})|_{\mathcal{I}})$ for all
     $\mathsf{m} \in \mathbb{F}^{k'}$.
   * `zero_mem_support_randEncodingRestrictPMF_iff` and
     `zero_mem_support_randEncodingRestrictPMF_iff_not_exists`: Claim 3.5,
     proving that $0 \in \mathrm{Supp}(\mathsf{Enc}(\mathsf{m})|_{\mathcal{I}})$ for all
     $\mathsf{m} \in \mathbb{F}^{k'}$ if and only if no linear combination of the rows of
     $G|_{\mathcal{I}}$ yields a nonzero vector $w \in \mathbb{F}^k$ with
     $w|_{[k] \setminus [k']} = 0$.
2. **Equivalent linear-algebraic formulation of Zero-Knowledge codes** (Lemma 3.3, lines 183–195):
   * `isZeroKnowledgeEncoding_iff_restrictRows_vecMul`,
     `isZeroKnowledgeEncoding_iff_not_exists_restrictRows_vecMul`, and
     `isZeroKnowledgeEncoding_iff_hammingNorm_le`: the $k'$-randomized encoding map for $G$ is
     $t$-ZK if and only if no linear combination of $t$ rows of $G$ produces a nonzero
     $w \in \mathbb{F}^k$ with $w|_{[k] \setminus [k']} = 0$.
3. **Transformation from ZK codes to CSS codes** (Theorem 3.1, lines 157–165
   and 241–262):
   * `zkRandSubspace G k'`: the subspace of $\mathbb{F}^n$ spanned by the last $k - k'$ columns of
     $G$.
   * `zkCodeZ G k'`: the subspace $C_Z = (\mathrm{zkRandSubspace}\ G\ k')^\perp \subseteq
     \mathbb{F}^n$ orthogonal to the span of the last $k - k'$ columns of $G$.
   * `IsGeneratorMatrix.isCSSCode_zkCodeZ`, `IsGeneratorMatrix.sdiff_euclideanDual_zkCodeZ_eq`,
     `IsGeneratorMatrix.two_mul_lt_cssDistX_zkCodeZ_iff_isDecodableFromErrors`,
     `IsGeneratorMatrix.lt_cssDistZ_zkCodeZ_iff_isZeroKnowledgeEncoding`, and
     `IsGeneratorMatrix.zk_to_css_equiv`: the three-part equivalence of Theorem 3.1.
4. **Inverse transformation from CSS codes to ZK codes** (Corollary 3.2,
   lines 169–181):
   * `exists_isGeneratorMatrix_zkRandSubspace_eq_euclideanDual`: Footnote 1 (line 172), existence of
     a generator matrix $G \in \mathbb{F}^{n \times k}$ for $C_X$ whose last $k - k'$ columns span
     $C_Z^\perp$.
   * `css_to_zk_isDecodableFromErrors_iff`, `css_to_zk_isZeroKnowledgeEncoding_iff`,
     `css_to_zk_equiv`, and `exists_isGeneratorMatrix_css_to_zk_equiv`: Corollary 3.2.
5. **Non-degenerate intended-domain witnesses**:
   * `exists_zk_code_steane_fin_seven_zmod_two`: non-degenerate binary witness on $n = 7$, $k = 4$,
     $k' = 1$, $t = 2$, $e = 1$ derived from the Steane $\llbracket 7, 1, 3 \rrbracket$ CSS code
     with proper check code $C_X = C_Z \ne \top$.
   * `exists_zk_code_fin_three_zmod_two`: concrete binary witness on $n = 3$, $k = 3$, $k' = 2$,
     $t = 1$, $e = 0$ derived from the CSS code
     $(\top, \mathrm{singleParityCheckCode}\ (\mathrm{ZMod}\ 2)\ (\mathrm{Fin}\ 3))$.

## Main declarations

* `Papers.arxiv_2603_08941.restrictRows`,
  `Papers.arxiv_2603_08941.restrict_encodeMsgRand_eq_restrictRows_mulVec`: row restriction
  $G|_{\mathcal{I}}$ and compatibility with `encodeMsgRand`.
* `Papers.arxiv_2603_08941.randEncodingRestrictPMF_eq_iff_zero_mem_support`: Claim 3.4.
* `Papers.arxiv_2603_08941.zero_mem_support_randEncodingRestrictPMF_iff`,
  `Papers.arxiv_2603_08941.zero_mem_support_randEncodingRestrictPMF_iff_not_exists`: Claim 3.5.
* `Papers.arxiv_2603_08941.isZeroKnowledgeEncoding_iff_restrictRows_vecMul`,
  `Papers.arxiv_2603_08941.isZeroKnowledgeEncoding_iff_not_exists_restrictRows_vecMul`,
  `Papers.arxiv_2603_08941.isZeroKnowledgeEncoding_iff_hammingNorm_le`: Lemma 3.3.
* `Papers.arxiv_2603_08941.zkRandSubspace`, `Papers.arxiv_2603_08941.zkCodeZ`,
  `Papers.arxiv_2603_08941.IsGeneratorMatrix.isCSSCode_zkCodeZ`,
  `Papers.arxiv_2603_08941.IsGeneratorMatrix.sdiff_euclideanDual_zkCodeZ_eq`,
`Papers.arxiv_2603_08941.IsGeneratorMatrix.two_mul_lt_cssDistX_zkCodeZ_iff_isDecodableFromErrors`
  and `Papers.arxiv_2603_08941.IsGeneratorMatrix.lt_cssDistZ_zkCodeZ_iff_isZeroKnowledgeEncoding`,
  `Papers.arxiv_2603_08941.IsGeneratorMatrix.zk_to_css_equiv`: Theorem 3.1.
* `Papers.arxiv_2603_08941.exists_isGeneratorMatrix_zkRandSubspace_eq_euclideanDual`,
  `Papers.arxiv_2603_08941.css_to_zk_isDecodableFromErrors_iff`,
  `Papers.arxiv_2603_08941.css_to_zk_isZeroKnowledgeEncoding_iff`,
  `Papers.arxiv_2603_08941.css_to_zk_equiv`,
  `Papers.arxiv_2603_08941.exists_isGeneratorMatrix_css_to_zk_equiv`: Corollary 3.2 and
  Footnote 1.
* `Papers.arxiv_2603_08941.exists_zk_code_steane_fin_seven_zmod_two`,
  `Papers.arxiv_2603_08941.exists_zk_code_fin_three_zmod_two`: concrete binary witnesses.

## Source correspondence

* `main.tex` (`arXiv:2603.08941v1`, Section 3 `\label{s:equiv}`):
  * Claim 3.4 (`\label{clm:equiv_1}`, lines 196–213):
    `randEncodingRestrictPMF_eq_iff_zero_mem_support`.
  * Claim 3.5 (`\label{clm:equiv_2}`, lines 215–235):
    `zero_mem_support_randEncodingRestrictPMF_iff`,
    `zero_mem_support_randEncodingRestrictPMF_iff_not_exists`.
  * Lemma 3.3 (`\label{lem:equiv}`, lines 183–195):
    `isZeroKnowledgeEncoding_iff_restrictRows_vecMul`,
    `isZeroKnowledgeEncoding_iff_not_exists_restrictRows_vecMul`,
    `isZeroKnowledgeEncoding_iff_hammingNorm_le`.
  * Theorem 3.1 (`\label{thm:equiv}`, lines 157–165 and proof lines 241–262):
    `zkRandSubspace`, `zkCodeZ`, `IsGeneratorMatrix.isCSSCode_zkCodeZ`,
    `IsGeneratorMatrix.sdiff_euclideanDual_zkCodeZ_eq`,
    `IsGeneratorMatrix.two_mul_lt_cssDistX_zkCodeZ_iff_isDecodableFromErrors`,
    `IsGeneratorMatrix.lt_cssDistZ_zkCodeZ_iff_isZeroKnowledgeEncoding`,
    `IsGeneratorMatrix.zk_to_css_equiv`.
  * Corollary 3.2 (`\label{cor:equiv}`, lines 169–181, including Footnote 1 on line 172):
    `exists_isGeneratorMatrix_zkRandSubspace_eq_euclideanDual`,
    `zkCodeZ_eq_of_zkRandSubspace_eq_euclideanDual`,
    `css_to_zk_isDecodableFromErrors_iff`, `css_to_zk_isZeroKnowledgeEncoding_iff`,
    `css_to_zk_equiv`, `exists_isGeneratorMatrix_css_to_zk_equiv`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix Set
open scoped BigOperators ENNReal

namespace Papers.arxiv_2603_08941

/-! ### 1. Row Restriction $G|_{\mathcal{I}}$ and Claims 3.4–3.5 -/

section RowRestrictionAndClaims

variable {F : Type*} {n k k' : ℕ}

/-- The restriction $G|_{\mathcal{I}} \in \mathbb{F}^{\mathcal{I} \times k}$ of a matrix
$G \in \mathbb{F}^{n \times k}$ to the rows indexed by a subset $\mathcal{I} \subseteq [n]$. -/
def restrictRows (G : Matrix (Fin n) (Fin k) F) (I : Finset (Fin n)) :
    Matrix I (Fin k) F :=
  G.submatrix Subtype.val id

/-- Entrywise evaluation of `restrictRows G I`. -/
@[simp]
theorem restrictRows_apply (G : Matrix (Fin n) (Fin k) F) (I : Finset (Fin n))
    (i : I) (j : Fin k) :
    restrictRows G I i j = G i.1 j := rfl

/-- Matrix-vector multiplication by $G|_{\mathcal{I}}$ coincides with restricting $G \cdot z$ to
$\mathcal{I}$. -/
@[simp]
theorem restrictRows_mulVec [Semiring F] (G : Matrix (Fin n) (Fin k) F)
    (I : Finset (Fin n)) (z : Fin k → F) :
    (restrictRows G I).mulVec z = I.restrict (G.mulVec z) := rfl

/-- Restricting the deterministic encoding `encodeMsgRand G m r` to $\mathcal{I}$ equals multiplying
$G|_{\mathcal{I}}$ by `joinMsgRand m r`. -/
@[simp]
theorem restrict_encodeMsgRand_eq_restrictRows_mulVec [Field F]
    (G : Matrix (Fin n) (Fin k) F) (I : Finset (Fin n))
    (m : Fin k' → F) (r : Fin (k - k') → F) :
    I.restrict (encodeMsgRand G m r) = (restrictRows G I).mulVec (joinMsgRand m r) := rfl

variable [Field F] [Fintype F]

/-- For a coordinate subset $\mathcal{I} \subseteq [n]$, the restricted randomized encoding
distributions $\mathsf{Enc}(\mathsf{m})|_{\mathcal{I}}$ and
$\mathsf{Enc}(\mathsf{m}')|_{\mathcal{I}}$ coincide for all pairs of messages
$\mathsf{m}, \mathsf{m}' \in \mathbb{F}^{k'}$ if and only if
$0 \in \mathrm{Supp}(\mathsf{Enc}(\mathsf{m})|_{\mathcal{I}})$ for every message
$\mathsf{m} \in \mathbb{F}^{k'}$. -/
theorem randEncodingRestrictPMF_eq_iff_zero_mem_support
    (G : Matrix (Fin n) (Fin k) F) (I : Finset (Fin n)) :
    (∀ m m' : Fin k' → F,
      randEncodingRestrictPMF G I m = randEncodingRestrictPMF G I m') ↔
      (∀ m : Fin k' → F, 0 ∈ (randEncodingRestrictPMF G I m).support) := by
  refine ⟨fun h m ↦ ?_, fun h0 m m' ↦ ?_⟩
  · rw [h m 0, mem_support_randEncodingRestrictPMF_iff]
    exact ⟨0, by rw [encodeMsgRand_zero]; rfl⟩
  · obtain ⟨r₀, hr₀⟩ := (mem_support_randEncodingRestrictPMF_iff G I (m' - m) 0).mp (h0 (m' - m))
    exact randEncodingRestrictPMF_eq_of_sub_eq_zero G I m m' hr₀

/-- For $\mathcal{I} \subseteq [n]$ and $k' \le k$, the zero vector lies in the support of
$\mathsf{Enc}(\mathsf{m})|_{\mathcal{I}}$ for every message $\mathsf{m} \in \mathbb{F}^{k'}$ if and
only if every row combination $u^T G|_{\mathcal{I}}$ whose last $k - k'$ coordinates vanish is the
zero vector. -/
theorem zero_mem_support_randEncodingRestrictPMF_iff
    (G : Matrix (Fin n) (Fin k) F) (I : Finset (Fin n)) (hk : k' ≤ k) :
    (∀ m : Fin k' → F, 0 ∈ (randEncodingRestrictPMF G I m).support) ↔
      ∀ u : I → F,
        sndRand hk ((restrictRows G I).vecMul u) = 0 →
          (restrictRows G I).vecMul u = 0 := by
  refine ⟨fun h0 u hsnd ↦ ?_, fun hu m ↦ ?_⟩
  · have hfst : fstMsg hk ((restrictRows G I).vecMul u) = 0 := by
      ext j
      obtain ⟨r, hr⟩ :=
        (mem_support_randEncodingRestrictPMF_iff G I (Pi.single j 1) 0).mp (h0 (Pi.single j 1))
      rw [restrict_encodeMsgRand_eq_restrictRows_mulVec] at hr
      have hdot : u ⬝ᵥ (restrictRows G I).mulVec (joinMsgRand (Pi.single j 1) r) = 0 := by
        rw [hr, dotProduct_zero]
      rw [dotProduct_mulVec, dotProduct_joinMsgRand hk, hsnd, zero_dotProduct, add_zero,
        dotProduct_single, mul_one] at hdot
      exact hdot
    rw [← joinMsgRand_fstMsg_sndRand hk ((restrictRows G I).vecMul u), hfst, hsnd,
      joinMsgRand_zero]
  · rw [mem_support_randEncodingRestrictPMF_iff]
    let B : (Fin (k - k') → F) →ₗ[F] (I → F) :=
      (restrictRows G I).mulVecLin.comp (zeroJoinRandLin F k k')
    have hmem : (restrictRows G I).mulVec (joinMsgRand m 0) ∈
        (LinearMap.range B).euclideanDual.euclideanDual := by
      rw [Submodule.mem_euclideanDual]
      intro u huW
      have hsnd : sndRand hk ((restrictRows G I).vecMul u) = 0 := by
        ext j
        have hB : B (Pi.single j 1) ∈ LinearMap.range B := LinearMap.mem_range_self B _
        have hdot := Submodule.mem_euclideanDual.mp huW (B (Pi.single j 1)) hB
        change (restrictRows G I).mulVec (joinMsgRand 0 (Pi.single j 1)) ⬝ᵥ u = 0 at hdot
        rw [dotProduct_comm, dotProduct_mulVec, dotProduct_joinMsgRand hk, dotProduct_zero,
          zero_add, dotProduct_single, mul_one] at hdot
        exact hdot
      have hvec0 : (restrictRows G I).vecMul u = 0 := hu u hsnd
      rw [dotProduct_mulVec, hvec0, zero_dotProduct]
    rw [Submodule.euclideanDual_euclideanDual, LinearMap.mem_range] at hmem
    obtain ⟨r₀, hr₀⟩ := hmem
    refine ⟨-r₀, ?_⟩
    rw [restrict_encodeMsgRand_eq_restrictRows_mulVec]
    have hsplit : joinMsgRand m (-r₀) = joinMsgRand m 0 - joinMsgRand 0 r₀ := by
      simpa using joinMsgRand_sub m (0 : Fin k' → F) (0 : Fin (k - k') → F) r₀
    rw [hsplit, mulVec_sub, ← hr₀]
    exact sub_self _

/-- Negated-existential formulation of `zero_mem_support_randEncodingRestrictPMF_iff`:
$0 \in \mathrm{Supp}(\mathsf{Enc}(\mathsf{m})|_{\mathcal{I}})$ for all
$\mathsf{m} \in \mathbb{F}^{k'}$ if and only if no linear combination of the rows of
$G|_{\mathcal{I}}$ results in a nonzero $w \in \mathbb{F}^k$ with $w|_{[k] \setminus [k']} = 0$. -/
theorem zero_mem_support_randEncodingRestrictPMF_iff_not_exists
    (G : Matrix (Fin n) (Fin k) F) (I : Finset (Fin n)) (hk : k' ≤ k) :
    (∀ m : Fin k' → F, 0 ∈ (randEncodingRestrictPMF G I m).support) ↔
      ¬ ∃ u : I → F,
        (restrictRows G I).vecMul u ≠ 0 ∧
          sndRand hk ((restrictRows G I).vecMul u) = 0 := by
  rw [zero_mem_support_randEncodingRestrictPMF_iff G I hk]
  push Not
  refine forall_congr' fun u ↦ ⟨fun h hne hsnd ↦ hne (h hsnd), fun h hsnd ↦ ?_⟩
  by_contra hne
  exact h hne hsnd

end RowRestrictionAndClaims

/-! ### 2. Lemma 3.3: Equivalent Formulation of Zero-Knowledge Codes -/

section EquivalentZKFormulation

variable {F : Type*} [Field F] {n k k' t : ℕ}

/-- Extends a vector $u \in \mathbb{F}^{\mathcal{I}}$ by zero outside
$\mathcal{I} \subseteq [n]$. -/
private def extendZero (I : Finset (Fin n)) (u : I → F) (i : Fin n) : F :=
  if hi : i ∈ I then u ⟨i, hi⟩ else 0

/-- Row combination of $G$ by the zero-extension of $u \in \mathbb{F}^{\mathcal{I}}$ agrees with the
row combination of $G|_{\mathcal{I}}$ by $u$. -/
private theorem vecMul_extendZero (G : Matrix (Fin n) (Fin k) F)
    (I : Finset (Fin n)) (u : I → F) :
    G.vecMul (extendZero I u) = (restrictRows G I).vecMul u := by
  ext j
  change (∑ i : Fin n, extendZero I u i * G i j) = ∑ i : I, u i * G i.1 j
  rw [← Finset.sum_subset (Finset.subset_univ I)]
  · rw [← Finset.sum_attach I]
    refine Finset.sum_congr rfl fun ⟨i, hi⟩ _ ↦ ?_
    simp [extendZero, hi]
  · intro i _ hiI
    simp [extendZero, hiI]

/-- The Hamming weight of `extendZero I u` is at most `I.card`. -/
private theorem hammingNorm_extendZero_le [DecidableEq F] (I : Finset (Fin n)) (u : I → F) :
    hammingNorm (extendZero I u) ≤ I.card := by
  refine Finset.card_le_card fun i hi ↦ ?_
  rw [Finset.mem_filter] at hi
  by_contra hiI
  exact hi.2 (by simp [extendZero, hiI])

/-- Extending the restriction of $u \in \mathbb{F}^n$ to its support recovers $u$. -/
private theorem extendZero_restrict_support [DecidableEq F] (u : Fin n → F) :
    extendZero (Finset.univ.filter fun i : Fin n ↦ u i ≠ 0)
      ((Finset.univ.filter fun i : Fin n ↦ u i ≠ 0).restrict u) = u := by
  ext i
  by_cases hi : u i = 0 <;> simp [extendZero, hi]

variable [Fintype F]

/-- Linear-algebraic characterization of $t$-Zero-Knowledge encodings in terms of $t$-row
submatrices $G|_{\mathcal{I}}$: for $k' \le k$, `IsZeroKnowledgeEncoding G k' t` holds if and only
if for every subset $\mathcal{I} \subseteq [n]$ of cardinality $t$ and every $u \in
\mathbb{F}^{\mathcal{I}}$, $(u^T G|_{\mathcal{I}})|_{[k] \setminus [k']} = 0$ implies
$u^T G|_{\mathcal{I}} = 0$. -/
theorem isZeroKnowledgeEncoding_iff_restrictRows_vecMul
    (G : Matrix (Fin n) (Fin k) F) (hk : k' ≤ k) :
    IsZeroKnowledgeEncoding G k' t ↔
      ∀ I : Finset (Fin n), I.card = t →
        ∀ u : I → F,
          sndRand hk ((restrictRows G I).vecMul u) = 0 →
            (restrictRows G I).vecMul u = 0 := by
  rw [isZeroKnowledgeEncoding_def]
  refine forall₂_congr fun I _ ↦ ?_
  rw [randEncodingRestrictPMF_eq_iff_zero_mem_support,
    zero_mem_support_randEncodingRestrictPMF_iff G I hk]

/-- Negated-existential form of the $t$-row characterization of $t$-Zero-Knowledge encodings:
`IsZeroKnowledgeEncoding G k' t` holds if and only if for every $\mathcal{I} \subseteq [n]$ of size
$t$, no linear combination of the rows of $G|_{\mathcal{I}}$ produces a nonzero vector
$w \in \mathbb{F}^k$ with $w|_{[k] \setminus [k']} = 0$. -/
theorem isZeroKnowledgeEncoding_iff_not_exists_restrictRows_vecMul
    (G : Matrix (Fin n) (Fin k) F) (hk : k' ≤ k) :
    IsZeroKnowledgeEncoding G k' t ↔
      ∀ I : Finset (Fin n), I.card = t →
        ¬ ∃ u : I → F,
          (restrictRows G I).vecMul u ≠ 0 ∧
            sndRand hk ((restrictRows G I).vecMul u) = 0 := by
  rw [isZeroKnowledgeEncoding_def]
  refine forall₂_congr fun I _ ↦ ?_
  rw [randEncodingRestrictPMF_eq_iff_zero_mem_support,
    zero_mem_support_randEncodingRestrictPMF_iff_not_exists G I hk]

/-- Full-vector Hamming-weight characterization of $t$-Zero-Knowledge encodings: for $k' \le k$ and
$t \le n$, `IsZeroKnowledgeEncoding G k' t` holds if and only if every vector $u \in \mathbb{F}^n$
of Hamming weight $\mathrm{wt}(u) \le t$ with $(u^T G)|_{[k] \setminus [k']} = 0$ satisfies
$u^T G = 0$. -/
theorem isZeroKnowledgeEncoding_iff_hammingNorm_le [DecidableEq F]
    (G : Matrix (Fin n) (Fin k) F) (hk : k' ≤ k) (ht : t ≤ n) :
    IsZeroKnowledgeEncoding G k' t ↔
      ∀ u : Fin n → F, hammingNorm u ≤ t →
        sndRand hk (G.vecMul u) = 0 → G.vecMul u = 0 := by
  rw [isZeroKnowledgeEncoding_iff_card_le G k' ht]
  refine ⟨fun h u hwt hsnd ↦ ?_, fun h I hI ↦ ?_⟩
  · let I : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ u i ≠ 0
    have hIcard : I.card ≤ t := hwt
    have hvec : (restrictRows G I).vecMul (I.restrict u) = G.vecMul u := by
      rw [← vecMul_extendZero G I (I.restrict u), extendZero_restrict_support]
    have hI := ((zero_mem_support_randEncodingRestrictPMF_iff G I hk).mp
      ((randEncodingRestrictPMF_eq_iff_zero_mem_support G I).mp (h I hIcard)))
      (I.restrict u) (by rw [hvec]; exact hsnd)
    rwa [hvec] at hI
  · rw [randEncodingRestrictPMF_eq_iff_zero_mem_support,
      zero_mem_support_randEncodingRestrictPMF_iff G I hk]
    intro u hsnd
    rw [← vecMul_extendZero G I u] at hsnd ⊢
    exact h (extendZero I u) ((hammingNorm_extendZero_le I u).trans hI) hsnd

end EquivalentZKFormulation

/-! ### 3. Theorem 3.1: Transformation from ZK Codes to Quantum CSS Codes -/

section ZKToCSS

variable {F : Type*} [Field F] {n k k' t : ℕ}

/-- The subspace of $\mathbb{F}^n$ spanned by the last $k - k'$ columns of $G \in
\mathbb{F}^{n \times k}$, defined as the range of $r \mapsto G \cdot (0, r)$. -/
def zkRandSubspace (G : Matrix (Fin n) (Fin k) F) (k' : ℕ) :
    TauCeti.LinearCode F (Fin n) :=
  LinearMap.range (G.mulVecLin.comp (zeroJoinRandLin F k k'))

/-- Definitional expansion of `zkRandSubspace`. -/
theorem zkRandSubspace_def (G : Matrix (Fin n) (Fin k) F) (k' : ℕ) :
    zkRandSubspace G k' =
      LinearMap.range (G.mulVecLin.comp (zeroJoinRandLin F k k')) := rfl

/-- Membership in `zkRandSubspace G k'`: a vector $c \in \mathbb{F}^n$ lies in the span of the last
$k - k'$ columns of $G$ if and only if $c = G \cdot (0, r)$ for some $r \in \mathbb{F}^{k - k'}$. -/
theorem mem_zkRandSubspace_iff (G : Matrix (Fin n) (Fin k) F) (k' : ℕ) (c : Fin n → F) :
    c ∈ zkRandSubspace G k' ↔ ∃ r : Fin (k - k') → F, G.mulVec (joinMsgRand 0 r) = c := by
  rw [zkRandSubspace_def, LinearMap.mem_range]
  rfl

/-- The companion $Z$-code $C_Z = (\mathrm{zkRandSubspace}\ G\ k')^\perp \subseteq \mathbb{F}^n$
orthogonal to the span of the last $k - k'$ columns of $G$. -/
def zkCodeZ (G : Matrix (Fin n) (Fin k) F) (k' : ℕ) :
    TauCeti.LinearCode F (Fin n) :=
  (zkRandSubspace G k').euclideanDual

/-- Definitional expansion of `zkCodeZ`. -/
theorem zkCodeZ_def (G : Matrix (Fin n) (Fin k) F) (k' : ℕ) :
    zkCodeZ G k' = (zkRandSubspace G k').euclideanDual := rfl

/-- The Euclidean dual $C_Z^\perp$ of `zkCodeZ G k'` recovers the randomness column span
`zkRandSubspace G k'`. -/
@[simp]
theorem euclideanDual_zkCodeZ (G : Matrix (Fin n) (Fin k) F) (k' : ℕ) :
    (zkCodeZ G k').euclideanDual = zkRandSubspace G k' :=
  Submodule.euclideanDual_euclideanDual (zkRandSubspace G k')

/-- For $k' \le k$, a vector $u \in \mathbb{F}^n$ belongs to `zkCodeZ G k'` if and only if the last
$k - k'$ coordinates of $u^T G$ vanish. -/
theorem mem_zkCodeZ_iff (G : Matrix (Fin n) (Fin k) F) (hk : k' ≤ k) (u : Fin n → F) :
    u ∈ zkCodeZ G k' ↔ sndRand hk (G.vecMul u) = 0 := by
  rw [zkCodeZ_def, Submodule.mem_euclideanDual]
  refine ⟨fun h ↦ ?_, fun hsnd c hc ↦ ?_⟩
  · ext j
    have hmem : G.mulVec (joinMsgRand 0 (Pi.single j 1)) ∈ zkRandSubspace G k' :=
      (mem_zkRandSubspace_iff G k' _).mpr ⟨Pi.single j 1, rfl⟩
    have hdot := h _ hmem
    rw [dotProduct_comm, dotProduct_mulVec, dotProduct_joinMsgRand hk, dotProduct_zero, zero_add,
      dotProduct_single, mul_one] at hdot
    exact hdot
  · obtain ⟨r, rfl⟩ := (mem_zkRandSubspace_iff G k' c).mp hc
    rw [dotProduct_comm, dotProduct_mulVec, dotProduct_joinMsgRand hk, dotProduct_zero, hsnd,
      zero_dotProduct, add_zero]

/-- If $G$ is a generator matrix for $C$, the span of the last $k - k'$ columns of $G$ is a subcode
of $C$. -/
theorem IsGeneratorMatrix.zkRandSubspace_le {C : TauCeti.LinearCode F (Fin n)}
    {G : Matrix (Fin n) (Fin k) F} (hG : IsGeneratorMatrix C G) (k' : ℕ) :
    zkRandSubspace G k' ≤ C := by
  intro c hc
  obtain ⟨r, rfl⟩ := (mem_zkRandSubspace_iff G k' c).mp hc
  exact hG.mulVec_mem (joinMsgRand 0 r)

/-- If $G \in \mathbb{F}^{n \times k}$ is a generator matrix for $C$ and $k' \le k$, then the span
of the last $k - k'$ columns of $G$ has dimension $k - k'$. -/
theorem IsGeneratorMatrix.finrank_zkRandSubspace {C : TauCeti.LinearCode F (Fin n)}
    {G : Matrix (Fin n) (Fin k) F} (hG : IsGeneratorMatrix C G) (hk : k' ≤ k) :
    Module.finrank F (zkRandSubspace G k') = k - k' := by
  have hinj : Function.Injective (G.mulVecLin.comp (zeroJoinRandLin F k k')) := by
    intro r₁ r₂ hEq
    have h1 : joinMsgRand (0 : Fin k' → F) r₁ = joinMsgRand 0 r₂ := hG.injective_mulVec hEq
    simpa using congrArg (sndRand hk) h1
  rw [zkRandSubspace_def, LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]

/-- If $G \in \mathbb{F}^{n \times k}$ is a generator matrix for $C$ and $k' \le k$, the CSS pair
$(C, \mathrm{zkCodeZ}\ G\ k')$ has logical dimension $k'$. -/
theorem IsGeneratorMatrix.cssLogicalDim_zkCodeZ {C : TauCeti.LinearCode F (Fin n)}
    {G : Matrix (Fin n) (Fin k) F} (hG : IsGeneratorMatrix C G) (hk : k' ≤ k) :
    cssLogicalDim C (zkCodeZ G k') = k' := by
  rw [cssLogicalDim_def, euclideanDual_zkCodeZ, hG.finrank_eq,
    hG.finrank_zkRandSubspace hk]
  omega

/-- If $G$ is a generator matrix for $C$, then $C^\perp$ and $(\mathrm{zkCodeZ}\ G\ k')^\perp$ are
orthogonal, so $(C, \mathrm{zkCodeZ}\ G\ k')$ is a quantum CSS code. -/
theorem IsGeneratorMatrix.isCSSCode_zkCodeZ {C : TauCeti.LinearCode F (Fin n)}
    {G : Matrix (Fin n) (Fin k) F} (hG : IsGeneratorMatrix C G) (k' : ℕ) :
    IsCSSCode C (zkCodeZ G k') := by
  rw [isCSSCode_iff_euclideanDual_le_right, euclideanDual_zkCodeZ]
  exact hG.zkRandSubspace_le k'

/-- Coset-complement decomposition of $C \setminus C_Z^\perp$: for a generator matrix
$G \in \mathbb{F}^{n \times k}$ of $C$ and $k' \le k$, the set difference
$C \setminus (\mathrm{zkCodeZ}\ G\ k')^\perp$ consists precisely of all encodings
$G \cdot (\mathsf{m}, r)$ with nonzero message $\mathsf{m} \ne 0$. -/
theorem IsGeneratorMatrix.sdiff_euclideanDual_zkCodeZ_eq {C : TauCeti.LinearCode F (Fin n)}
    {G : Matrix (Fin n) (Fin k) F} (hG : IsGeneratorMatrix C G) (hk : k' ≤ k) :
    ((C : Set (Fin n → F)) \ ((zkCodeZ G k').euclideanDual : Set (Fin n → F))) =
      {c : Fin n → F |
        ∃ m : Fin k' → F, m ≠ 0 ∧ ∃ r : Fin (k - k') → F, encodeMsgRand G m r = c} := by
  ext c
  simp only [Set.mem_sdiff, SetLike.mem_coe, euclideanDual_zkCodeZ, Set.mem_ofPred_eq]
  refine ⟨fun ⟨hcC, hcZ⟩ ↦ ?_, fun ⟨m, hm, r, hcr⟩ ↦ ?_⟩
  · obtain ⟨z, rfl⟩ := (hG.mem_iff c).mp hcC
    refine ⟨fstMsg hk z, ?_, sndRand hk z, ?_⟩
    · intro hfst
      apply hcZ
      rw [mem_zkRandSubspace_iff]
      refine ⟨sndRand hk z, ?_⟩
      conv_rhs => rw [← joinMsgRand_fstMsg_sndRand hk z, hfst]
    · change G.mulVec (joinMsgRand (fstMsg hk z) (sndRand hk z)) = G.mulVec z
      rw [joinMsgRand_fstMsg_sndRand hk]
  · subst hcr
    refine ⟨hG.mulVec_mem (joinMsgRand m r), fun hcZ ↦ hm ?_⟩
    obtain ⟨r', hr'⟩ := (mem_zkRandSubspace_iff G k' _).mp hcZ
    have hEq : joinMsgRand (0 : Fin k' → F) r' = joinMsgRand m r := hG.injective_mulVec hr'
    simpa using congrArg (fstMsg hk) hEq.symm

variable [Fintype F] [DecidableEq F]

/-- For a generator matrix $G \in \mathbb{F}^{n \times k}$ of $C$ and $0 < k' \le k$, the CSS
$X$-distance satisfies $d_X(C, \mathrm{zkCodeZ}\ G\ k') > 2e$ if and only if the $k'$-randomized
encoding map for $G$ is decodable from $e$ errors. -/
theorem IsGeneratorMatrix.two_mul_lt_cssDistX_zkCodeZ_iff_isDecodableFromErrors
    {C : TauCeti.LinearCode F (Fin n)} {G : Matrix (Fin n) (Fin k) F}
    (hG : IsGeneratorMatrix C G) (hk0 : 0 < k') (hk : k' ≤ k) (e : ℕ) :
    2 * e < cssDistX C (zkCodeZ G k') ↔ IsDecodableFromErrors G k' e := by
  have hdim : 0 < cssLogicalDim C (zkCodeZ G k') := by
    rw [hG.cssLogicalDim_zkCodeZ hk]; exact hk0
  rw [lt_cssDistX_iff hdim, isDecodableFromErrors_iff_two_mul_lt_hammingNorm]
  have hsdiff := Set.ext_iff.mp (hG.sdiff_euclideanDual_zkCodeZ_eq hk)
  refine ⟨fun h m hm r ↦ ?_, fun h c hcC hcZ ↦ ?_⟩
  · have hmem : encodeMsgRand G m r ∈
        ((C : Set (Fin n → F)) \ ((zkCodeZ G k').euclideanDual : Set (Fin n → F))) :=
      (hsdiff _).mpr ⟨m, hm, r, rfl⟩
    exact h _ hmem.1 hmem.2
  · obtain ⟨m, hm, r, rfl⟩ := (hsdiff c).mp ⟨hcC, hcZ⟩
    exact h m hm r

/-- For a generator matrix $G \in \mathbb{F}^{n \times k}$ of $C$, $0 < k' \le k$, and $t \le n$,
the CSS $Z$-distance satisfies $d_Z(C, \mathrm{zkCodeZ}\ G\ k') > t$ if and only if the
$k'$-randomized encoding map for $G$ is $t$-Zero-Knowledge. -/
theorem IsGeneratorMatrix.lt_cssDistZ_zkCodeZ_iff_isZeroKnowledgeEncoding
    {C : TauCeti.LinearCode F (Fin n)} {G : Matrix (Fin n) (Fin k) F}
    (hG : IsGeneratorMatrix C G) (hk0 : 0 < k') (hk : k' ≤ k) (ht : t ≤ n) :
    t < cssDistZ C (zkCodeZ G k') ↔ IsZeroKnowledgeEncoding G k' t := by
  have hcss := hG.isCSSCode_zkCodeZ k'
  have hdim : 0 < cssLogicalDim C (zkCodeZ G k') := by
    rw [hG.cssLogicalDim_zkCodeZ hk]; exact hk0
  rw [hcss.lt_cssDistZ_iff hdim, isZeroKnowledgeEncoding_iff_hammingNorm_le G hk ht]
  refine ⟨fun h u hwt hsnd ↦ ?_, fun h u huZ huX ↦ ?_⟩
  · by_contra hne
    have huZ : u ∈ zkCodeZ G k' := (mem_zkCodeZ_iff G hk u).mpr hsnd
    have huX : u ∉ C.euclideanDual := by
      rw [hG.mem_euclideanDual_iff_vecMul_eq_zero]
      exact hne
    have hlt := h u huZ huX
    omega
  · by_contra! hwt
    have hsnd : sndRand hk (G.vecMul u) = 0 := (mem_zkCodeZ_iff G hk u).mp huZ
    have h0 : G.vecMul u = 0 := h u hwt hsnd
    exact huX ((hG.mem_euclideanDual_iff_vecMul_eq_zero u).mpr h0)

/-- **ZK codes are CSS codes**: for a linear code $C \subseteq \mathbb{F}^n$ with generator matrix
$G \in \mathbb{F}^{n \times k}$, parameter $0 < k' < k$, and $C_Z = \mathrm{zkCodeZ}\ G\ k'$,
(1) $(C, C_Z)$ is a quantum CSS code,
(2) $d_X(C, C_Z) > 2e$ if and only if the $k'$-randomized encoding map for $G$ is decodable from
$e$ errors, and
(3) for $t < n$, $d_Z(C, C_Z) > t$ if and only if the $k'$-randomized encoding map for $G$ is
$t$-Zero-Knowledge. -/
theorem IsGeneratorMatrix.zk_to_css_equiv
    {C : TauCeti.LinearCode F (Fin n)} {G : Matrix (Fin n) (Fin k) F}
    (hG : IsGeneratorMatrix C G) (hk0 : 0 < k') (hk : k' < k) (ht : t < n) (e : ℕ) :
    IsCSSCode C (zkCodeZ G k') ∧
      (2 * e < cssDistX C (zkCodeZ G k') ↔ IsDecodableFromErrors G k' e) ∧
      (t < cssDistZ C (zkCodeZ G k') ↔ IsZeroKnowledgeEncoding G k' t) :=
  ⟨hG.isCSSCode_zkCodeZ k',
    hG.two_mul_lt_cssDistX_zkCodeZ_iff_isDecodableFromErrors hk0 hk.le e,
    hG.lt_cssDistZ_zkCodeZ_iff_isZeroKnowledgeEncoding hk0 hk.le ht.le⟩

end ZKToCSS

/-! ### 4. Corollary 3.2: Inverse Transformation from Quantum CSS Codes to ZK Codes -/

section CSSToZK

variable {F : Type*} [Field F] {n k k' t : ℕ}

/-- Given a CSS code $(C_X, C_Z)$ in $\mathbb{F}^n$ with $k = \dim C_X$ and
$k' = k - \dim C_Z^\perp$, there exists a generator matrix $G \in \mathbb{F}^{n \times k}$ for
$C_X$ whose last $k - k'$ columns span $C_Z^\perp$ (`zkRandSubspace G k' = C_Z.euclideanDual`). -/
theorem exists_isGeneratorMatrix_zkRandSubspace_eq_euclideanDual
    {C_X C_Z : TauCeti.LinearCode F (Fin n)} (hcss : IsCSSCode C_X C_Z)
    (hk : Module.finrank F C_X = k) (hk' : k' = k - Module.finrank F C_Z.euclideanDual) :
    ∃ G : Matrix (Fin n) (Fin k) F,
      IsGeneratorMatrix C_X G ∧ zkRandSubspace G k' = C_Z.euclideanDual := by
  have hle_dim : Module.finrank F C_Z.euclideanDual ≤ k :=
    hk ▸ hcss.finrank_euclideanDual_le_left
  have hk_le : k' ≤ k := by omega
  have hdimZ : Module.finrank F C_Z.euclideanDual = k - k' := by omega
  let incl : C_Z.euclideanDual →ₗ[F] C_X := Submodule.inclusion hcss.euclideanDual_le_right
  let W : Submodule F C_X := LinearMap.range incl
  have hW_mem : ∀ x : C_X, x ∈ W ↔ (x : Fin n → F) ∈ C_Z.euclideanDual := by
    intro x
    rw [LinearMap.mem_range]
    refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun hx ↦ ⟨⟨x.1, hx⟩, rfl⟩⟩
    rw [← hy]
    exact y.2
  have hdimW : Module.finrank F W = k - k' := by
    rw [LinearMap.finrank_range_of_inj (Submodule.inclusion_injective _), hdimZ]
  obtain ⟨U, hWU⟩ := Submodule.exists_isCompl W
  have hUW : IsCompl U W := hWU.symm
  have hdimU : Module.finrank F U = k' := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hUW
    omega
  let bU : Module.Basis (Fin k') F U := (Module.finBasis F U).reindex (finCongr hdimU)
  let bW : Module.Basis (Fin (k - k')) F W := (Module.finBasis F W).reindex (finCongr hdimW)
  let G : Matrix (Fin n) (Fin k) F := fun i ↦
    joinMsgRand (fun j : Fin k' ↦ ((bU j : U) : Fin n → F) i)
      (fun j : Fin (k - k') ↦ ((bW j : W) : Fin n → F) i)
  have hmul : ∀ (m : Fin k' → F) (r : Fin (k - k') → F),
      G.mulVec (joinMsgRand m r) =
        (((bU.equivFun.symm m : U) : C_X) : Fin n → F) +
          (((bW.equivFun.symm r : W) : C_X) : Fin n → F) := by
    intro m r
    ext i
    change G i ⬝ᵥ joinMsgRand m r =
      (((bU.equivFun.symm m : U) : C_X) : Fin n → F) i +
        (((bW.equivFun.symm r : W) : C_X) : Fin n → F) i
    rw [dotProduct_joinMsgRand hk_le]
    congr 1
    · simp [G, dotProduct, Module.Basis.equivFun_symm_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, mul_comm]
    · simp [G, dotProduct, Module.Basis.equivFun_symm_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, mul_comm]
  refine ⟨G, ⟨?_, ?_⟩, ?_⟩
  · intro z₁ z₂ hz
    rw [← joinMsgRand_fstMsg_sndRand hk_le z₁, ← joinMsgRand_fstMsg_sndRand hk_le z₂] at hz ⊢
    rw [hmul, hmul] at hz
    let u₁ : U := bU.equivFun.symm (fstMsg hk_le z₁)
    let u₂ : U := bU.equivFun.symm (fstMsg hk_le z₂)
    let w₁ : W := bW.equivFun.symm (sndRand hk_le z₁)
    let w₂ : W := bW.equivFun.symm (sndRand hk_le z₂)
    have hCX : (u₁ : C_X) + (w₁ : C_X) = (u₂ : C_X) + (w₂ : C_X) := Subtype.ext hz
    have hmemU : (u₁ : C_X) - (u₂ : C_X) ∈ U := U.sub_mem u₁.2 u₂.2
    have hmemW : (u₁ : C_X) - (u₂ : C_X) ∈ W := by
      have hEq : (u₁ : C_X) - (u₂ : C_X) = (w₂ : C_X) - (w₁ : C_X) := by
        calc (u₁ : C_X) - (u₂ : C_X)
          _ = ((u₁ : C_X) + (w₁ : C_X)) - ((u₂ : C_X) + (w₁ : C_X)) := by abel
          _ = ((u₂ : C_X) + (w₂ : C_X)) - ((u₂ : C_X) + (w₁ : C_X)) := by rw [hCX]
          _ = (w₂ : C_X) - (w₁ : C_X) := by abel
      rw [hEq]
      exact W.sub_mem w₂.2 w₁.2
    have hinf : (u₁ : C_X) - (u₂ : C_X) ∈ U ⊓ W := ⟨hmemU, hmemW⟩
    rw [hUW.inf_eq_bot, Submodule.mem_bot, sub_eq_zero] at hinf
    have hw_eq : (w₁ : C_X) = (w₂ : C_X) := add_left_cancel (hinf ▸ hCX)
    have hu_eq : u₁ = u₂ := Subtype.ext hinf
    have hw_eq' : w₁ = w₂ := Subtype.ext hw_eq
    have hm_eq : fstMsg hk_le z₁ = fstMsg hk_le z₂ := bU.equivFun.symm.injective hu_eq
    have hr_eq : sndRand hk_le z₁ = sndRand hk_le z₂ := bW.equivFun.symm.injective hw_eq'
    rw [hm_eq, hr_eq]
  · ext c
    simp only [LinearMap.mem_range, mulVecLin_apply]
    refine ⟨fun ⟨z, hz⟩ ↦ ?_, fun hc ↦ ?_⟩
    · rw [← hz, ← joinMsgRand_fstMsg_sndRand hk_le z, hmul]
      exact C_X.add_mem ((bU.equivFun.symm _ : U) : C_X).2 ((bW.equivFun.symm _ : W) : C_X).2
    · have htop : (⟨c, hc⟩ : C_X) ∈ (⊤ : Submodule F C_X) := Submodule.mem_top
      rw [← hUW.sup_eq_top, Submodule.mem_sup] at htop
      obtain ⟨u, hu, w, hw, huw⟩ := htop
      refine ⟨joinMsgRand (bU.equivFun ⟨u, hu⟩) (bW.equivFun ⟨w, hw⟩), ?_⟩
      rw [hmul, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
      exact congrArg Subtype.val huw
  · ext c
    rw [mem_zkRandSubspace_iff]
    refine ⟨fun ⟨r, hr⟩ ↦ ?_, fun hc ↦ ?_⟩
    · rw [← hr, hmul, map_zero]
      change (0 : Fin n → F) + (((bW.equivFun.symm r : W) : C_X) : Fin n → F) ∈ C_Z.euclideanDual
      rw [zero_add]
      exact (hW_mem _).mp (bW.equivFun.symm r).2
    · have hcX : c ∈ C_X := hcss.euclideanDual_le_right hc
      have hcW : (⟨c, hcX⟩ : C_X) ∈ W := (hW_mem ⟨c, hcX⟩).mpr hc
      refine ⟨bW.equivFun ⟨⟨c, hcX⟩, hcW⟩, ?_⟩
      rw [hmul, map_zero, LinearEquiv.symm_apply_apply]
      exact zero_add c

/-- When the last $k - k'$ columns of $G$ span $C_Z^\perp$, the orthogonal code `zkCodeZ G k'`
equals $C_Z$. -/
theorem zkCodeZ_eq_of_zkRandSubspace_eq_euclideanDual
    {C_Z : TauCeti.LinearCode F (Fin n)} {G : Matrix (Fin n) (Fin k) F}
    (hZ : zkRandSubspace G k' = C_Z.euclideanDual) :
    zkCodeZ G k' = C_Z := by
  rw [zkCodeZ_def, hZ, Submodule.euclideanDual_euclideanDual]

variable [Fintype F] [DecidableEq F]

/-- If $(C_X, C_Z)$ is a CSS code and $G \in \mathbb{F}^{n \times k}$ is a generator matrix for
$C_X$ whose last $k - k'$ columns span $C_Z^\perp$ (with $0 < k' \le k$), then
$d_X(C_X, C_Z) > 2e$ if and only if the $k'$-randomized encoding map for $G$ is decodable from $e$
errors. -/
theorem css_to_zk_isDecodableFromErrors_iff
    {C_X C_Z : TauCeti.LinearCode F (Fin n)} {G : Matrix (Fin n) (Fin k) F}
    (hG : IsGeneratorMatrix C_X G) (hZ : zkRandSubspace G k' = C_Z.euclideanDual)
    (hk0 : 0 < k') (hk : k' ≤ k) (e : ℕ) :
    2 * e < cssDistX C_X C_Z ↔ IsDecodableFromErrors G k' e := by
  rw [← zkCodeZ_eq_of_zkRandSubspace_eq_euclideanDual hZ]
  exact hG.two_mul_lt_cssDistX_zkCodeZ_iff_isDecodableFromErrors hk0 hk e

/-- If $(C_X, C_Z)$ is a CSS code and $G \in \mathbb{F}^{n \times k}$ is a generator matrix for
$C_X$ whose last $k - k'$ columns span $C_Z^\perp$ (with $0 < k' \le k$ and $t \le n$), then
$d_Z(C_X, C_Z) > t$ if and only if the $k'$-randomized encoding map for $G$ is
$t$-Zero-Knowledge. -/
theorem css_to_zk_isZeroKnowledgeEncoding_iff
    {C_X C_Z : TauCeti.LinearCode F (Fin n)} {G : Matrix (Fin n) (Fin k) F}
    (hG : IsGeneratorMatrix C_X G) (hZ : zkRandSubspace G k' = C_Z.euclideanDual)
    (hk0 : 0 < k') (hk : k' ≤ k) (ht : t ≤ n) :
    t < cssDistZ C_X C_Z ↔ IsZeroKnowledgeEncoding G k' t := by
  rw [← zkCodeZ_eq_of_zkRandSubspace_eq_euclideanDual hZ]
  exact hG.lt_cssDistZ_zkCodeZ_iff_isZeroKnowledgeEncoding hk0 hk ht

/-- **CSS codes are ZK codes**: for any CSS code $(C_X, C_Z)$ and generator matrix
$G \in \mathbb{F}^{n \times k}$ for $C_X$ whose last $k - k'$ columns span $C_Z^\perp$
(with $0 < k' \le k$ and $t < n$),
(1) $d_X(C_X, C_Z) > 2e$ if and only if the $k'$-randomized encoding map for $G$ is decodable from
$e$ errors, and
(2) $d_Z(C_X, C_Z) > t$ if and only if the $k'$-randomized encoding map for $G$ is
$t$-Zero-Knowledge. -/
theorem css_to_zk_equiv
    {C_X C_Z : TauCeti.LinearCode F (Fin n)} {G : Matrix (Fin n) (Fin k) F}
    (hG : IsGeneratorMatrix C_X G) (hZ : zkRandSubspace G k' = C_Z.euclideanDual)
    (hk0 : 0 < k') (hk : k' ≤ k) (ht : t < n) (e : ℕ) :
    (2 * e < cssDistX C_X C_Z ↔ IsDecodableFromErrors G k' e) ∧
      (t < cssDistZ C_X C_Z ↔ IsZeroKnowledgeEncoding G k' t) :=
  ⟨css_to_zk_isDecodableFromErrors_iff hG hZ hk0 hk e,
    css_to_zk_isZeroKnowledgeEncoding_iff hG hZ hk0 hk ht.le⟩

/-- Combined existence and equivalence form of the CSS-to-ZK transformation: for every CSS code
$(C_X, C_Z)$ in $\mathbb{F}^n$ with $k = \dim C_X$, $k' = k - \dim C_Z^\perp > 0$, and $t < n$,
there exists a generator matrix $G \in \mathbb{F}^{n \times k}$ for $C_X$ whose last $k - k'$
columns span $C_Z^\perp$ such that decodability from $e$ errors is equivalent to $d_X > 2e$ and
$t$-Zero-Knowledge is equivalent to $d_Z > t$. -/
theorem exists_isGeneratorMatrix_css_to_zk_equiv
    {C_X C_Z : TauCeti.LinearCode F (Fin n)} (hcss : IsCSSCode C_X C_Z)
    (hk : Module.finrank F C_X = k) (hk' : k' = k - Module.finrank F C_Z.euclideanDual)
    (hk0 : 0 < k') (ht : t < n) (e : ℕ) :
    ∃ G : Matrix (Fin n) (Fin k) F,
      IsGeneratorMatrix C_X G ∧
        zkRandSubspace G k' = C_Z.euclideanDual ∧
        (2 * e < cssDistX C_X C_Z ↔ IsDecodableFromErrors G k' e) ∧
        (t < cssDistZ C_X C_Z ↔ IsZeroKnowledgeEncoding G k' t) := by
  obtain ⟨G, hG, hZ⟩ := exists_isGeneratorMatrix_zkRandSubspace_eq_euclideanDual hcss hk hk'
  have hk_le : k' ≤ k := by omega
  exact ⟨G, hG, hZ, css_to_zk_equiv hG hZ hk0 hk_le ht e⟩

end CSSToZK

/-! ### 5. Non-Degenerate Intended-Domain Witnesses -/

section ConcreteWitness

/-- Non-degenerate binary witness on $n = 7$, $k = 4$, $k' = 1$, $t = 2$, $e = 1$:
applying the CSS-to-ZK transformation to the Steane $\llbracket 7, 1, 3 \rrbracket$ binary CSS code
(whose check code $C_X = C_Z$ is the proper $[7, 4, 3]$ Hamming code, $C_X \ne \top$) yields a
generator matrix $G \in (\mathrm{ZMod}\ 2)^{7 \times 4}$ for $C_X$ whose $1$-randomized encoding
map is $2$-Zero-Knowledge and decodable from $1$ error. -/
theorem exists_zk_code_steane_fin_seven_zmod_two :
    ∃ G : Matrix (Fin 7) (Fin 4) (ZMod 2),
      InformationTheory.steaneTauCetiCSSCode.codeX ≠ ⊤ ∧
      IsGeneratorMatrix InformationTheory.steaneTauCetiCSSCode.codeX G ∧
      zkRandSubspace G 1 = InformationTheory.steaneTauCetiCSSCode.codeZ.euclideanDual ∧
      IsDecodableFromErrors G 1 1 ∧
      IsZeroKnowledgeEncoding G 1 2 := by
  have hcss := isCSSCode_steane
  have hdim_sum := Submodule.finrank_add_finrank_euclideanDual
    InformationTheory.steaneTauCetiCSSCode.codeX
  have hdual_eq : InformationTheory.steaneTauCetiCSSCode.codeX.euclideanDual =
      InformationTheory.steaneTauCetiCSSCode.codeZ.euclideanDual :=
    congrArg Submodule.euclideanDual InformationTheory.steaneTauCetiCSSCode_codeX_eq_codeZ
  have hlog := cssLogicalDim_steane
  rw [cssLogicalDim_def, ← hdual_eq] at hlog
  rw [Fintype.card_fin] at hdim_sum
  have hk : Module.finrank (ZMod 2) InformationTheory.steaneTauCetiCSSCode.codeX = 4 := by
    omega
  have hk' : 1 = 4 - Module.finrank (ZMod 2)
      InformationTheory.steaneTauCetiCSSCode.codeZ.euclideanDual := by
    rw [← hdual_eq]
    omega
  obtain ⟨G, hG, hZ, hdec, hzk⟩ :=
    exists_isGeneratorMatrix_css_to_zk_equiv hcss hk hk' (by decide : 0 < 1) (by decide : 2 < 7) 1
  have hdX : 2 * 1 < cssDistX InformationTheory.steaneTauCetiCSSCode.codeX
      InformationTheory.steaneTauCetiCSSCode.codeZ := by
    rw [cssDistX_steane]
    decide
  have hdZ : 2 < cssDistZ InformationTheory.steaneTauCetiCSSCode.codeX
      InformationTheory.steaneTauCetiCSSCode.codeZ := by
    rw [cssDistZ_steane]
    decide
  exact ⟨G, InformationTheory.steaneTauCetiCSSCode_codeX_ne_top, hG, hZ, hdec.mp hdX, hzk.mp hdZ⟩

/-- Concrete binary witness on $n = 3$, $k = 3$, $k' = 2$, $t = 1$, $e = 0$:
applying the CSS-to-ZK transformation to the binary CSS code
$(\top, \mathrm{singleParityCheckCode}\ (\mathrm{ZMod}\ 2)\ (\mathrm{Fin}\ 3))$ yields a
generator matrix $G \in (\mathrm{ZMod}\ 2)^{3 \times 3}$ for $\top$ whose $2$-randomized encoding
map is $1$-Zero-Knowledge and decodable from $0$ errors. -/
theorem exists_zk_code_fin_three_zmod_two :
    ∃ G : Matrix (Fin 3) (Fin 3) (ZMod 2),
      IsGeneratorMatrix (⊤ : TauCeti.LinearCode (ZMod 2) (Fin 3)) G ∧
        zkRandSubspace G 2 =
          (TauCeti.singleParityCheckCode (ZMod 2) (Fin 3)).euclideanDual ∧
        IsDecodableFromErrors G 2 0 ∧
        IsZeroKnowledgeEncoding G 2 1 := by
  have hcss := isCSSCode_top_singleParityCheck_fin_three_zmod_two
  have hk : Module.finrank (ZMod 2) (⊤ : TauCeti.LinearCode (ZMod 2) (Fin 3)) = 3 := by
    rw [finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hk' : 2 = 3 - Module.finrank (ZMod 2)
      (TauCeti.singleParityCheckCode (ZMod 2) (Fin 3)).euclideanDual := by
    have hlog := cssLogicalDim_top_singleParityCheck_fin_three_zmod_two
    rw [cssLogicalDim_def, hk] at hlog
    exact hlog.symm
  obtain ⟨G, hG, hZ, hdec, hzk⟩ :=
    exists_isGeneratorMatrix_css_to_zk_equiv hcss hk hk' (by decide : 0 < 2) (by decide : 1 < 3) 0
  have hdX : 2 * 0 < cssDistX (⊤ : TauCeti.LinearCode (ZMod 2) (Fin 3))
      (TauCeti.singleParityCheckCode (ZMod 2) (Fin 3)) := by
    rw [cssDistX_top_singleParityCheck_fin_three_zmod_two]
    decide
  have hdZ : 1 < cssDistZ (⊤ : TauCeti.LinearCode (ZMod 2) (Fin 3))
      (TauCeti.singleParityCheckCode (ZMod 2) (Fin 3)) := by
    rw [cssDistZ_top_singleParityCheck_fin_three_zmod_two]
    decide
  exact ⟨G, hG, hZ, hdec.mp hdX, hzk.mp hdZ⟩

end ConcreteWitness

end Papers.arxiv_2603_08941

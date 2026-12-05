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

public import Mathlib.Basic.Real.Basic
public import Mathlib.InformationTheory.Hamming
public import TauCeti.InformationTheory.Coding.Basic
public import TauCeti.InformationTheory.Coding.Elementary.Basic
public import TauCeti.InformationTheory.Coding.EuclideanDual
public import TauCeti.InformationTheory.Coding.Matrix
public import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Section 2 & 2.1: Preliminaries — Linear Codes and Zero-Knowledge Codes

This module formalizes the linear-code preliminaries and Section 2.1 of Noga Ron-Zewi and Mor Weiss,
*"A Note on the Equivalence Between Zero-knowledge and Quantum CSS Codes"* (`arXiv:2603.08941v1`,
lines 101–140):

1. **Generator matrices, parity-check matrices, and Euclidean dual codes** (Section 2,
   lines 102–116):
   * `IsGeneratorMatrix C G`: full-column-rank matrix $G \in \mathbb{F}^{n \times k}$ with
     $\mathrm{im}(G) = C$, and interoperability with `TauCeti.LinearCode.IsGeneratorMatrix`
     (`isGeneratorMatrix_iff_tauCeti`).
   * `IsParityCheckMatrix C H`: full-row-rank matrix $H \in \mathbb{F}^{m \times n}$ with
     $\ker(H) = C$, and interoperability with `TauCeti.LinearCode.IsParityCheckMatrix`
     (`isParityCheckMatrix_iff_tauCeti`).
   * `isParityCheckMatrix_iff_isGeneratorMatrix_transpose`: $H$ is a parity-check matrix for $C$
     if and only if $H^T$ is a generator matrix for $C^\perp$.
2. **Randomized encoding maps and Zero-Knowledge (ZK) codes** (Section 2.1):
   * `joinMsgRand`, `fstMsg`, `sndRand`: message-randomness concatenation
     $z = (\mathsf{m}, r) \in \mathbb{F}^k$ and coordinate projections $w|_{[k']}$ and
     $w|_{[k] \setminus [k']}$.
   * `encodeMsgRand`, `randEncodingPMF`, `randEncodingRestrictPMF`: Definition 2.1, the
     $k'$-randomized encoding map
     $\mathsf{Enc} : \mathbb{F}^{k'} \to C$ for $G$ and its coordinate restriction
     $\mathsf{Enc}(\mathsf{m})|_{\mathcal{I}}$.
   * `IsZeroKnowledgeEncoding`: Definition 2.2, the $t$-Zero-Knowledge
     ($t$-ZK) property $\mathsf{Enc}(\mathsf{m})|_{\mathcal{I}} \equiv
     \mathsf{Enc}(\mathsf{m}')|_{\mathcal{I}}$ for all $|\mathcal{I}| = t$ and
     $\mathsf{m}, \mathsf{m}' \in \mathbb{F}^{k'}$.
   * `IsDecodableFromErrors` and `isDecodableFromErrors_iff_two_mul_lt_hammingDist`: decodability
     from $e$ errors and its characterization by pairwise Hamming distance
     $\Delta(G \cdot (\mathsf{m}, r),\, G \cdot (\mathsf{m}', r')) > 2e$ for distinct messages
     $\mathsf{m} \ne \mathsf{m}'$ (Section 2.1, lines 136–140).

Section 2.2 (`\label{s:css}`, Definition 2.3 `\label{d:quantum_code}`) on quantum CSS codes is
formalized in `Papers.arxiv_2603_08941.QuantumCSS`.

## Main declarations

* `Papers.arxiv_2603_08941.IsGeneratorMatrix`,
  `Papers.arxiv_2603_08941.isGeneratorMatrix_iff_tauCeti`,
  `Papers.arxiv_2603_08941.exists_isGeneratorMatrix`,
  `Papers.arxiv_2603_08941.IsParityCheckMatrix`,
  `Papers.arxiv_2603_08941.isParityCheckMatrix_iff_tauCeti`,
  `Papers.arxiv_2603_08941.isParityCheckMatrix_iff_isGeneratorMatrix_transpose`:
  generator and parity-check matrices and transpose duality with $C^\perp$.
* `Papers.arxiv_2603_08941.joinMsgRand`, `Papers.arxiv_2603_08941.fstMsg`,
  `Papers.arxiv_2603_08941.sndRand`, `Papers.arxiv_2603_08941.dotProduct_joinMsgRand`,
  `Papers.arxiv_2603_08941.zeroJoinRandLin`: message-randomness concatenation and projections.
* `Papers.arxiv_2603_08941.encodeMsgRand`, `Papers.arxiv_2603_08941.uniformVecPMF`,
  `Papers.arxiv_2603_08941.randEncodingPMF`,
  `Papers.arxiv_2603_08941.randEncodingRestrictPMF`: the $k'$-randomized encoding map and its
  coordinate restrictions.
* `Papers.arxiv_2603_08941.IsZeroKnowledgeEncoding`,
  `Papers.arxiv_2603_08941.isZeroKnowledgeEncoding_iff_card_le`,
  `Papers.arxiv_2603_08941.IsDecodableFromErrors`,
  `Papers.arxiv_2603_08941.hammingDist_eq_hammingNorm_sub`,
  `Papers.arxiv_2603_08941.isDecodableFromErrors_iff_two_mul_lt_hammingDist`,
  `Papers.arxiv_2603_08941.isDecodableFromErrors_iff_two_mul_lt_hammingNorm`:
  $t$-Zero-Knowledge codes and decodability from $e$ errors.

## Source correspondence

* `main.tex` (`arXiv:2603.08941v1`, Section 2 `\label{s:prelims}`):
  * Lines 102–116 (codes, duals, generator/parity-check matrices):
    `IsGeneratorMatrix`, `isGeneratorMatrix_iff_tauCeti`, `IsParityCheckMatrix`,
    `isParityCheckMatrix_iff_tauCeti`, `isParityCheckMatrix_iff_isGeneratorMatrix_transpose`,
    `hammingDist_eq_hammingNorm_sub`.
  * Definition 2.1 (`\label{d:rand-enc-c}`, lines 121–125):
    `joinMsgRand`, `encodeMsgRand`, `randEncodingPMF`, `randEncodingRestrictPMF`.
  * Definition 2.2 (`\label{d:zk_code}`, lines 131–134) and Introduction (line 74):
    `IsZeroKnowledgeEncoding`, `isZeroKnowledgeEncoding_iff_card_le`.
  * Section 2.1 error correction in ZK codes (lines 136–140):
    `IsDecodableFromErrors`, `isDecodableFromErrors_iff_exists_decoder`,
    `isDecodableFromErrors_iff_two_mul_lt_hammingDist`,
    `isDecodableFromErrors_iff_two_mul_lt_hammingNorm`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix Set
open scoped BigOperators ENNReal

namespace Papers.arxiv_2603_08941

/-! ### 1. Generator Matrices, Parity-Check Matrices, and Dual Codes -/

section GeneratorAndParityCheck

variable {F : Type*} [Field F] {n k m : ℕ}

/-- A matrix $G \in \mathbb{F}^{n \times k}$ is a *generator matrix* for a linear code
$C \subseteq \mathbb{F}^n$ if $G$ has full column rank (`Function.Injective G.mulVec`) and image
equal to $C$ (`LinearMap.range G.mulVecLin = C`). -/
def IsGeneratorMatrix (C : TauCeti.LinearCode F (Fin n)) (G : Matrix (Fin n) (Fin k) F) : Prop :=
  Function.Injective G.mulVec ∧ LinearMap.range G.mulVecLin = C

/-- Definitional expansion of `IsGeneratorMatrix`. -/
theorem isGeneratorMatrix_def (C : TauCeti.LinearCode F (Fin n)) (G : Matrix (Fin n) (Fin k) F) :
    IsGeneratorMatrix C G = (Function.Injective G.mulVec ∧ LinearMap.range G.mulVecLin = C) := rfl

/-- Characterization of `IsGeneratorMatrix`. -/
@[grind =]
theorem isGeneratorMatrix_iff {C : TauCeti.LinearCode F (Fin n)} {G : Matrix (Fin n) (Fin k) F} :
    IsGeneratorMatrix C G ↔ Function.Injective G.mulVec ∧ LinearMap.range G.mulVecLin = C :=
  Iff.rfl

/-- If $G \in \mathbb{F}^{n \times k}$ is a generator matrix for $C$, then multiplication by $G$ is
injective. -/
theorem IsGeneratorMatrix.injective_mulVec {C : TauCeti.LinearCode F (Fin n)}
    {G : Matrix (Fin n) (Fin k) F} (hG : IsGeneratorMatrix C G) :
    Function.Injective G.mulVec :=
  hG.1

/-- If $G \in \mathbb{F}^{n \times k}$ is a generator matrix for $C$, then the range of
`G.mulVecLin` is $C$. -/
theorem IsGeneratorMatrix.range_mulVecLin {C : TauCeti.LinearCode F (Fin n)}
    {G : Matrix (Fin n) (Fin k) F} (hG : IsGeneratorMatrix C G) :
    LinearMap.range G.mulVecLin = C :=
  hG.2

/-- For a generator matrix $G$ of $C$, every vector $G \cdot z$ belongs to $C$. -/
theorem IsGeneratorMatrix.mulVec_mem {C : TauCeti.LinearCode F (Fin n)}
    {G : Matrix (Fin n) (Fin k) F} (hG : IsGeneratorMatrix C G) (z : Fin k → F) :
    G.mulVec z ∈ C := by
  rw [← hG.range_mulVecLin]
  exact ⟨z, rfl⟩

/-- A word $c \in \mathbb{F}^n$ belongs to $C$ if and only if $c = G \cdot z$ for some
$z \in \mathbb{F}^k$. -/
theorem IsGeneratorMatrix.mem_iff {C : TauCeti.LinearCode F (Fin n)}
    {G : Matrix (Fin n) (Fin k) F} (hG : IsGeneratorMatrix C G) (c : Fin n → F) :
    c ∈ C ↔ ∃ z : Fin k → F, G.mulVec z = c := by
  rw [← hG.range_mulVecLin, LinearMap.mem_range]
  rfl

/-- If $G \in \mathbb{F}^{n \times k}$ is a generator matrix for $C$, then
$\dim_{\mathbb{F}} C = k$. -/
theorem IsGeneratorMatrix.finrank_eq {C : TauCeti.LinearCode F (Fin n)}
    {G : Matrix (Fin n) (Fin k) F} (hG : IsGeneratorMatrix C G) :
    Module.finrank F C = k := by
  rw [← hG.range_mulVecLin, LinearMap.finrank_range_of_inj hG.injective_mulVec,
    Module.finrank_fin_fun]

/-- A vector $u \in \mathbb{F}^n$ lies in the dual code $C^\perp$ if and only if $u^T G = 0$. -/
theorem IsGeneratorMatrix.mem_euclideanDual_iff_vecMul_eq_zero
    {C : TauCeti.LinearCode F (Fin n)} {G : Matrix (Fin n) (Fin k) F}
    (hG : IsGeneratorMatrix C G) (u : Fin n → F) :
    u ∈ C.euclideanDual ↔ G.vecMul u = 0 := by
  rw [Submodule.mem_euclideanDual]
  refine ⟨fun h ↦ ?_, fun h c hc ↦ ?_⟩
  · ext j
    have hmem : G.mulVec (Pi.single j 1) ∈ C := hG.mulVec_mem (Pi.single j 1)
    have hdot := h (G.mulVec (Pi.single j 1)) hmem
    rw [dotProduct_comm, dotProduct_mulVec, dotProduct_single, mul_one] at hdot
    exact hdot
  · obtain ⟨z, rfl⟩ := (hG.mem_iff c).mp hc
    rw [dotProduct_comm, dotProduct_mulVec, h, zero_dotProduct]

/-- Every linear code $C \subseteq \mathbb{F}^n$ of dimension $k$ admits a generator matrix
$G \in \mathbb{F}^{n \times k}$. -/
theorem exists_isGeneratorMatrix (C : TauCeti.LinearCode F (Fin n))
    (hk : Module.finrank F C = k) :
    ∃ G : Matrix (Fin n) (Fin k) F, IsGeneratorMatrix C G := by
  let b : Module.Basis (Fin k) F C := (Module.finBasis F C).reindex (finCongr hk)
  let G : Matrix (Fin n) (Fin k) F := fun i j ↦ (b j : Fin n → F) i
  have hmul : ∀ z : Fin k → F, G.mulVec z = (b.equivFun.symm z : Fin n → F) := by
    intro z
    ext i
    simp [G, mulVec, dotProduct, Module.Basis.equivFun_symm_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  refine ⟨G, ?_, ?_⟩
  · intro z₁ z₂ hz
    have h1 : (b.equivFun.symm z₁ : Fin n → F) = (b.equivFun.symm z₂ : Fin n → F) := by
      rw [← hmul z₁, ← hmul z₂, hz]
    exact b.equivFun.symm.injective (Subtype.ext h1)
  · ext c
    simp only [LinearMap.mem_range, mulVecLin_apply, hmul]
    refine ⟨fun ⟨z, hz⟩ ↦ hz ▸ (b.equivFun.symm z).2, fun hc ↦ ?_⟩
    exact ⟨b.equivFun ⟨c, hc⟩, by simp⟩

/-- A matrix $H \in \mathbb{F}^{m \times n}$ is a *parity-check matrix* for a linear code
$C \subseteq \mathbb{F}^n$ if $H$ has full row rank (`Function.Surjective H.mulVec`) and kernel
equal to $C$ (`LinearMap.ker H.mulVecLin = C`). -/
def IsParityCheckMatrix (C : TauCeti.LinearCode F (Fin n)) (H : Matrix (Fin m) (Fin n) F) : Prop :=
  Function.Surjective H.mulVec ∧ LinearMap.ker H.mulVecLin = C

/-- Definitional expansion of `IsParityCheckMatrix`. -/
theorem isParityCheckMatrix_def (C : TauCeti.LinearCode F (Fin n))
    (H : Matrix (Fin m) (Fin n) F) :
    IsParityCheckMatrix C H = (Function.Surjective H.mulVec ∧ LinearMap.ker H.mulVecLin = C) := rfl

/-- The kernel of `H.mulVecLin` is the Euclidean dual of the range of `H.transpose.mulVecLin`. -/
theorem ker_mulVecLin_eq_euclideanDual_range_transpose
    {ρ ι : Type*} [Fintype ρ] [Fintype ι] (H : Matrix ρ ι F) :
    LinearMap.ker H.mulVecLin = (LinearMap.range H.transpose.mulVecLin).euclideanDual := by
  ext c
  simp only [LinearMap.mem_ker, mulVecLin_apply, Submodule.mem_euclideanDual,
    LinearMap.mem_range, forall_exists_index, forall_apply_eq_imp_iff]
  refine ⟨fun hc y ↦ ?_, fun h ↦ ?_⟩
  · rw [dotProduct_comm, dotProduct_mulVec, vecMul_transpose, hc, zero_dotProduct]
  · classical
    ext i
    have hi := h (Pi.single i 1)
    rw [dotProduct_comm, dotProduct_mulVec, vecMul_transpose, dotProduct_single, mul_one] at hi
    exact hi

/-- A matrix $H \in \mathbb{F}^{m \times n}$ has surjective `H.mulVec` if and only if
$H^T \in \mathbb{F}^{n \times m}$ has injective `H.transpose.mulVec`. -/
theorem surjective_mulVec_iff_injective_transpose_mulVec (H : Matrix (Fin m) (Fin n) F) :
    Function.Surjective H.mulVec ↔ Function.Injective H.transpose.mulVec := by
  have hker := ker_mulVecLin_eq_euclideanDual_range_transpose H.transpose
  rw [transpose_transpose] at hker
  change Function.Surjective H.mulVecLin ↔ Function.Injective H.transpose.mulVecLin
  rw [← LinearMap.range_eq_top, ← LinearMap.ker_eq_bot, hker]
  refine ⟨fun htop ↦ ?_, fun hbot ↦ ?_⟩
  · rw [htop, Submodule.euclideanDual_top_eq_bot]
  · rw [← Submodule.euclideanDual_euclideanDual (LinearMap.range H.mulVecLin), hbot,
      Submodule.euclideanDual_bot_eq_top]

/-- Interoperability with `TauCeti.LinearCode.IsGeneratorMatrix`: $G \in \mathbb{F}^{n \times k}$
is a full-column-rank generator matrix for $C$ if and only if multiplication by $G$ is injective
and $G^T \in \mathbb{F}^{k \times n}$ is a row generator matrix for $C$ in the sense of
`TauCeti.LinearCode.IsGeneratorMatrix`. -/
theorem isGeneratorMatrix_iff_tauCeti (C : TauCeti.LinearCode F (Fin n))
    (G : Matrix (Fin n) (Fin k) F) :
    IsGeneratorMatrix C G ↔
      Function.Injective G.mulVec ∧ C.IsGeneratorMatrix G.transpose := by
  rw [isGeneratorMatrix_def, TauCeti.LinearCode.isGeneratorMatrix_def, Matrix.generatedBy_def]
  refine and_congr_right fun _ ↦ ?_
  have hrange : LinearMap.range G.transpose.vecMulLinear = LinearMap.range G.mulVecLin := by
    ext x
    simp
  rw [hrange]

/-- Interoperability with `TauCeti.LinearCode.IsParityCheckMatrix`: $H \in \mathbb{F}^{m \times n}$
is a full-row-rank parity-check matrix for $C$ if and only if multiplication by $H$ is surjective
and $H$ is a parity-check matrix for $C$ in the sense of
`TauCeti.LinearCode.IsParityCheckMatrix`. -/
theorem isParityCheckMatrix_iff_tauCeti (C : TauCeti.LinearCode F (Fin n))
    (H : Matrix (Fin m) (Fin n) F) :
    IsParityCheckMatrix C H ↔
      Function.Surjective H.mulVec ∧ C.IsParityCheckMatrix H := by
  rw [isParityCheckMatrix_def, TauCeti.LinearCode.isParityCheckMatrix_def, Matrix.checkedBy_def]

/-- Duality between parity-check and generator matrices:
$H \in \mathbb{F}^{m \times n}$ is a parity-check matrix for $C \subseteq \mathbb{F}^n$ if and only
if $H^T \in \mathbb{F}^{n \times m}$ is a generator matrix for the dual code $C^\perp$. -/
theorem isParityCheckMatrix_iff_isGeneratorMatrix_transpose
    (C : TauCeti.LinearCode F (Fin n)) (H : Matrix (Fin m) (Fin n) F) :
    IsParityCheckMatrix C H ↔ IsGeneratorMatrix C.euclideanDual H.transpose := by
  rw [isParityCheckMatrix_def, isGeneratorMatrix_def,
    surjective_mulVec_iff_injective_transpose_mulVec,
    ker_mulVecLin_eq_euclideanDual_range_transpose]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← h, Submodule.euclideanDual_euclideanDual]
  · rw [h, Submodule.euclideanDual_euclideanDual]

end GeneratorAndParityCheck

/-! ### 2. Message-Randomness Concatenation and Randomized Encoding Maps -/

section RandomizedEncoding

variable {F : Type*}

/-- Concatenates a message $\mathsf{m} \in \mathbb{F}^{k'}$ and a randomness vector
$r \in \mathbb{F}^{k - k'}$ into a vector $z = (\mathsf{m}, r) \in \mathbb{F}^k$. -/
def joinMsgRand {k k' : ℕ} (m : Fin k' → F) (r : Fin (k - k') → F) (i : Fin k) : F :=
  if h : i.1 < k' then m ⟨i.1, h⟩ else r ⟨i.1 - k', by omega⟩

/-- Projection $w|_{[k']}$ onto the first $k'$ coordinates of $w \in \mathbb{F}^k$ when
$k' \le k$. -/
def fstMsg {k k' : ℕ} (hk : k' ≤ k) (w : Fin k → F) (i : Fin k') : F :=
  w ⟨i.1, i.2.trans_le hk⟩

/-- Projection $w|_{[k] \setminus [k']}$ onto the last $k - k'$ coordinates of $w \in \mathbb{F}^k$
when $k' \le k$. -/
def sndRand {k k' : ℕ} (hk : k' ≤ k) (w : Fin k → F) (i : Fin (k - k')) : F :=
  w ⟨k' + i.1, by omega⟩

@[simp]
theorem fstMsg_joinMsgRand {k k' : ℕ} (hk : k' ≤ k) (m : Fin k' → F) (r : Fin (k - k') → F) :
    fstMsg hk (joinMsgRand m r) = m := by
  ext ⟨i, hi⟩
  simp [fstMsg, joinMsgRand, hi]

@[simp]
theorem sndRand_joinMsgRand {k k' : ℕ} (hk : k' ≤ k) (m : Fin k' → F) (r : Fin (k - k') → F) :
    sndRand hk (joinMsgRand m r) = r := by
  ext ⟨i, hi⟩
  have hnot : ¬ (k' + i < k') := by omega
  simp [sndRand, joinMsgRand, hnot]

@[simp]
theorem joinMsgRand_fstMsg_sndRand {k k' : ℕ} (hk : k' ≤ k) (w : Fin k → F) :
    joinMsgRand (fstMsg hk w) (sndRand hk w) = w := by
  ext ⟨i, hi⟩
  by_cases hlt : i < k'
  · simp [joinMsgRand, fstMsg, hlt]
  · have hEq : k' + (i - k') = i := by omega
    simp [joinMsgRand, sndRand, hlt, hEq]

/-- When $k' \le k$, message-randomness concatenation $(\mathsf{m}, r) \mapsto \mathrm{joinMsgRand}\
\mathsf{m}\ r$ is injective. -/
theorem joinMsgRand_injective {k k' : ℕ} (hk : k' ≤ k) :
    Function.Injective (fun p : (Fin k' → F) × (Fin (k - k') → F) ↦ joinMsgRand p.1 p.2) := by
  intro ⟨m₁, r₁⟩ ⟨m₂, r₂⟩ h
  have hm : m₁ = m₂ := by
    simpa using congrArg (fstMsg hk) h
  have hr : r₁ = r₂ := by
    simpa using congrArg (sndRand hk) h
  exact Prod.ext hm hr

variable [Field F]

@[simp]
theorem joinMsgRand_zero (k k' : ℕ) :
    joinMsgRand (0 : Fin k' → F) (0 : Fin (k - k') → F) = (0 : Fin k → F) := by
  ext i
  by_cases h : i.1 < k' <;> simp [joinMsgRand, h]

/-- Message-randomness concatenation preserves componentwise addition. -/
theorem joinMsgRand_add {k k' : ℕ} (m₁ m₂ : Fin k' → F) (r₁ r₂ : Fin (k - k') → F) :
    joinMsgRand (m₁ + m₂) (r₁ + r₂) = joinMsgRand m₁ r₁ + joinMsgRand m₂ r₂ := by
  ext i
  by_cases h : i.1 < k' <;> simp [joinMsgRand, h]

/-- Message-randomness concatenation preserves componentwise subtraction. -/
theorem joinMsgRand_sub {k k' : ℕ} (m₁ m₂ : Fin k' → F) (r₁ r₂ : Fin (k - k') → F) :
    joinMsgRand (m₁ - m₂) (r₁ - r₂) = joinMsgRand m₁ r₁ - joinMsgRand m₂ r₂ := by
  ext i
  by_cases h : i.1 < k' <;> simp [joinMsgRand, h]

/-- Message-randomness concatenation preserves scalar multiplication. -/
theorem joinMsgRand_smul {k k' : ℕ} (a : F) (m : Fin k' → F) (r : Fin (k - k') → F) :
    joinMsgRand (a • m) (a • r) = a • joinMsgRand m r := by
  ext i
  by_cases h : i.1 < k' <;> simp [joinMsgRand, h]

@[simp]
theorem fstMsg_zero {k k' : ℕ} (hk : k' ≤ k) :
    fstMsg hk (0 : Fin k → F) = 0 := rfl

@[simp]
theorem sndRand_zero {k k' : ℕ} (hk : k' ≤ k) :
    sndRand hk (0 : Fin k → F) = 0 := rfl

/-- If $w \in \mathbb{F}^k$ is nonzero and $w|_{[k] \setminus [k']} = 0$ (for $k' \le k$), then
$w|_{[k']} \ne 0$. -/
theorem fstMsg_ne_zero_of_ne_zero_of_sndRand_eq_zero {k k' : ℕ} (hk : k' ≤ k)
    {w : Fin k → F} (hw : w ≠ 0) (hsnd : sndRand hk w = 0) :
    fstMsg hk w ≠ 0 := by
  intro hfst
  apply hw
  rw [← joinMsgRand_fstMsg_sndRand hk w, hfst, hsnd, joinMsgRand_zero]

/-- Dot product decomposition $\langle w, (\mathsf{m}, r) \rangle =
\langle w|_{[k']}, \mathsf{m} \rangle + \langle w|_{[k] \setminus [k']}, r \rangle$
for $k' \le k$. -/
theorem dotProduct_joinMsgRand {k k' : ℕ} (hk : k' ≤ k) (w : Fin k → F)
    (m : Fin k' → F) (r : Fin (k - k') → F) :
    w ⬝ᵥ joinMsgRand m r = fstMsg hk w ⬝ᵥ m + sndRand hk w ⬝ᵥ r := by
  let e : Fin k' ⊕ Fin (k - k') ≃ Fin k :=
    (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hk)))
  have hsum := Fintype.sum_equiv e.symm
    (fun i : Fin k ↦ w i * joinMsgRand m r i)
    (fun s : Fin k' ⊕ Fin (k - k') ↦ w (e s) * joinMsgRand m r (e s))
    (fun i ↦ by simp)
  change (∑ i : Fin k, w i * joinMsgRand m r i) =
    (∑ i : Fin k', fstMsg hk w i * m i) + (∑ i : Fin (k - k'), sndRand hk w i * r i)
  rw [hsum, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hfin : e (Sum.inl i) = ⟨i.1, i.2.trans_le hk⟩ := Fin.ext rfl
    rw [hfin]
    simp [fstMsg, joinMsgRand, i.2]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hfin : e (Sum.inr i) = ⟨k' + i.1, by omega⟩ := Fin.ext rfl
    have hnot : ¬ (k' + i.1 < k') := by omega
    rw [hfin]
    simp [sndRand, joinMsgRand, hnot]

variable (F) in
/-- Linear embedding $r \mapsto (0, r) \in \mathbb{F}^k$ into the last $k - k'$ coordinates. -/
def zeroJoinRandLin (k k' : ℕ) :
    (Fin (k - k') → F) →ₗ[F] (Fin k → F) where
  toFun r := joinMsgRand 0 r
  map_add' r₁ r₂ := by rw [← joinMsgRand_add, add_zero]
  map_smul' a r := by rw [← joinMsgRand_smul, smul_zero, RingHom.id_apply]

@[simp]
theorem zeroJoinRandLin_apply (k k' : ℕ) (r : Fin (k - k') → F) :
    zeroJoinRandLin F k k' r = joinMsgRand 0 r := rfl

/-- Deterministic encoding evaluation $\mathsf{Enc}_G(\mathsf{m}; r) = G \cdot (\mathsf{m}, r)
\in \mathbb{F}^n$ for message $\mathsf{m} \in \mathbb{F}^{k'}$ and randomness
$r \in \mathbb{F}^{k - k'}$. -/
def encodeMsgRand {n k k' : ℕ} (G : Matrix (Fin n) (Fin k) F)
    (m : Fin k' → F) (r : Fin (k - k') → F) : Fin n → F :=
  G.mulVec (joinMsgRand m r)

@[simp]
theorem encodeMsgRand_zero {n k k' : ℕ} (G : Matrix (Fin n) (Fin k) F) :
    encodeMsgRand G (0 : Fin k' → F) (0 : Fin (k - k') → F) = 0 := by
  simp [encodeMsgRand]

/-- Additivity of `encodeMsgRand` in the message and randomness arguments. -/
theorem encodeMsgRand_add {n k k' : ℕ} (G : Matrix (Fin n) (Fin k) F)
    (m₁ m₂ : Fin k' → F) (r₁ r₂ : Fin (k - k') → F) :
    encodeMsgRand G (m₁ + m₂) (r₁ + r₂) =
      encodeMsgRand G m₁ r₁ + encodeMsgRand G m₂ r₂ := by
  simp [encodeMsgRand, joinMsgRand_add, mulVec_add]

/-- Subtraction linearity of `encodeMsgRand` in the message and randomness arguments. -/
theorem encodeMsgRand_sub {n k k' : ℕ} (G : Matrix (Fin n) (Fin k) F)
    (m₁ m₂ : Fin k' → F) (r₁ r₂ : Fin (k - k') → F) :
    encodeMsgRand G (m₁ - m₂) (r₁ - r₂) =
      encodeMsgRand G m₁ r₁ - encodeMsgRand G m₂ r₂ := by
  simp [encodeMsgRand, joinMsgRand_sub, mulVec_sub]

/-- The uniform probability mass function over `Fin d → F` for a finite field `F`. -/
def uniformVecPMF (F : Type*) [Fintype F] [Nonempty F] (d : ℕ) : PMF (Fin d → F) :=
  PMF.ofFintype (fun _ ↦ (Fintype.card (Fin d → F) : ℝ≥0∞)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
        (ENNReal.natCast_ne_top _)])

/-- Evaluation of `uniformVecPMF` at any vector $r \in \mathbb{F}^d$. -/
theorem uniformVecPMF_apply [Fintype F] (d : ℕ) (r : Fin d → F) :
    uniformVecPMF F d r = (Fintype.card (Fin d → F) : ℝ≥0∞)⁻¹ :=
  PMF.ofFintype_apply _ r

@[simp]
theorem uniformVecPMF_ne_zero [Fintype F] (d : ℕ) (r : Fin d → F) :
    uniformVecPMF F d r ≠ 0 := by
  rw [uniformVecPMF_apply]
  exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)

/-- Every vector $r \in \mathbb{F}^d$ lies in the support of `uniformVecPMF F d`. -/
theorem mem_support_uniformVecPMF [Fintype F] (d : ℕ) (r : Fin d → F) :
    r ∈ (uniformVecPMF F d).support := by
  rw [PMF.mem_support_iff]
  exact uniformVecPMF_ne_zero d r

/-- Translation invariance of `uniformVecPMF F d` under addition by a fixed vector $r_0$. -/
theorem uniformVecPMF_map_add_right [Fintype F] (d : ℕ) (r₀ : Fin d → F) :
    (uniformVecPMF F d).map (fun r ↦ r + r₀) = uniformVecPMF F d := by
  classical
  ext s
  rw [PMF.map_apply, uniformVecPMF_apply]
  rw [tsum_eq_single (s - r₀)]
  · simp [uniformVecPMF_apply]
  · intro r hr
    have hne : s ≠ r + r₀ := fun hEq ↦ hr (by rw [hEq, add_sub_cancel_right])
    simp [hne]

/-- The $k'$-randomized encoding map for $G \in \mathbb{F}^{n \times k}$: on input message
$\mathsf{m} \in \mathbb{F}^{k'}$, samples a uniformly random $r \in \mathbb{F}^{k - k'}$ and outputs
$G \cdot (\mathsf{m}, r)$. -/
def randEncodingPMF [Fintype F] {n k k' : ℕ} (G : Matrix (Fin n) (Fin k) F)
    (m : Fin k' → F) : PMF (Fin n → F) :=
  (uniformVecPMF F (k - k')).map (encodeMsgRand G m)

/-- The restriction $\mathsf{Enc}(\mathsf{m})|_{\mathcal{I}}$ of the $k'$-randomized encoding map
to a coordinate subset $\mathcal{I} \subseteq [n]$. -/
def randEncodingRestrictPMF [Fintype F] {n k k' : ℕ} (G : Matrix (Fin n) (Fin k) F)
    (I : Finset (Fin n)) (m : Fin k' → F) : PMF (I → F) :=
  (randEncodingPMF G m).map I.restrict

/-- The restricted randomized encoding distribution is the pushforward of the uniform distribution
over $r \in \mathbb{F}^{k - k'}$ by $r \mapsto (G \cdot (\mathsf{m}, r))|_{\mathcal{I}}$. -/
theorem randEncodingRestrictPMF_eq_map [Fintype F] {n k k' : ℕ}
    (G : Matrix (Fin n) (Fin k) F) (I : Finset (Fin n)) (m : Fin k' → F) :
    randEncodingRestrictPMF G I m =
      (uniformVecPMF F (k - k')).map (fun r ↦ I.restrict (encodeMsgRand G m r)) := by
  rw [randEncodingRestrictPMF, randEncodingPMF, PMF.map_comp]
  rfl

/-- Characterization of the support of `randEncodingPMF G m`. -/
theorem mem_support_randEncodingPMF_iff [Fintype F] {n k k' : ℕ}
    (G : Matrix (Fin n) (Fin k) F) (m : Fin k' → F) (c : Fin n → F) :
    c ∈ (randEncodingPMF G m).support ↔ ∃ r : Fin (k - k') → F, encodeMsgRand G m r = c := by
  simp [randEncodingPMF]

/-- Characterization of the support of $\mathsf{Enc}(\mathsf{m})|_{\mathcal{I}}$. -/
theorem mem_support_randEncodingRestrictPMF_iff [Fintype F] {n k k' : ℕ}
    (G : Matrix (Fin n) (Fin k) F) (I : Finset (Fin n)) (m : Fin k' → F) (v : I → F) :
    v ∈ (randEncodingRestrictPMF G I m).support ↔
      ∃ r : Fin (k - k') → F, I.restrict (encodeMsgRand G m r) = v := by
  simp [randEncodingRestrictPMF_eq_map]

/-- Every codeword in the support of `randEncodingPMF G m` belongs to $C$ when $G$ is a generator
matrix for $C$. -/
theorem support_randEncodingPMF_subset [Fintype F] {n k k' : ℕ}
    {C : TauCeti.LinearCode F (Fin n)} {G : Matrix (Fin n) (Fin k) F}
    (hG : IsGeneratorMatrix C G) (m : Fin k' → F) :
    ((randEncodingPMF G m).support : Set (Fin n → F)) ⊆ (C : Set (Fin n → F)) := by
  intro c hc
  obtain ⟨r, rfl⟩ := (mem_support_randEncodingPMF_iff G m c).mp hc
  exact hG.mulVec_mem (joinMsgRand m r)

/-- Translation invariance of `randEncodingRestrictPMF`: if there exists $r_\Delta$ such that
$(G \cdot (\mathsf{m}' - \mathsf{m}, r_\Delta))|_{\mathcal{I}} = 0$, then
$\mathsf{Enc}(\mathsf{m})|_{\mathcal{I}} \equiv \mathsf{Enc}(\mathsf{m}')|_{\mathcal{I}}$. -/
theorem randEncodingRestrictPMF_eq_of_sub_eq_zero [Fintype F] {n k k' : ℕ}
    (G : Matrix (Fin n) (Fin k) F) (I : Finset (Fin n)) (m m' : Fin k' → F)
    {r₀ : Fin (k - k') → F} (hr₀ : I.restrict (encodeMsgRand G (m' - m) r₀) = 0) :
    randEncodingRestrictPMF G I m = randEncodingRestrictPMF G I m' := by
  rw [randEncodingRestrictPMF_eq_map, randEncodingRestrictPMF_eq_map]
  conv_rhs => rw [← uniformVecPMF_map_add_right (k - k') r₀, PMF.map_comp]
  congr 1
  ext r i
  have hlin : encodeMsgRand G m' (r + r₀) =
      encodeMsgRand G m r + encodeMsgRand G (m' - m) r₀ := by
    have hm : m' = m + (m' - m) := (add_sub_cancel m m').symm
    conv_lhs => rw [hm]
    exact encodeMsgRand_add G m (m' - m) r r₀
  have hi0 : encodeMsgRand G (m' - m) r₀ i.1 = 0 := congrFun hr₀ i
  change encodeMsgRand G m r i.1 = encodeMsgRand G m' (r + r₀) i.1
  rw [hlin, Pi.add_apply, hi0, add_zero]

/-! ### 3. Zero-Knowledge (ZK) Codes and Error Correction -/

/-- The $k'$-randomized encoding map for $G \in \mathbb{F}^{n \times k}$ is $t$-Zero-Knowledge
($t$-ZK) if for every subset $\mathcal{I} \subseteq [n]$ of size $|\mathcal{I}| = t$ and every pair
of messages $\mathsf{m}, \mathsf{m}' \in \mathbb{F}^{k'}$, the restricted distributions
$\mathsf{Enc}(\mathsf{m})|_{\mathcal{I}}$ and $\mathsf{Enc}(\mathsf{m}')|_{\mathcal{I}}$ are
identical. -/
def IsZeroKnowledgeEncoding [Fintype F] {n k : ℕ} (G : Matrix (Fin n) (Fin k) F)
    (k' t : ℕ) : Prop :=
  ∀ I : Finset (Fin n), I.card = t →
    ∀ m m' : Fin k' → F, randEncodingRestrictPMF G I m = randEncodingRestrictPMF G I m'

/-- Definitional expansion of `IsZeroKnowledgeEncoding`. -/
theorem isZeroKnowledgeEncoding_def [Fintype F] {n k : ℕ}
    (G : Matrix (Fin n) (Fin k) F) (k' t : ℕ) :
    IsZeroKnowledgeEncoding G k' t =
      (∀ I : Finset (Fin n), I.card = t →
        ∀ m m' : Fin k' → F,
          randEncodingRestrictPMF G I m = randEncodingRestrictPMF G I m') := rfl

/-- When $t \le n$, `IsZeroKnowledgeEncoding G k' t` (quantifying over subsets $|\mathcal{I}| = t$)
is equivalent to quantifying over all subsets $|\mathcal{I}| \le t$. -/
theorem isZeroKnowledgeEncoding_iff_card_le [Fintype F] {n k : ℕ}
    (G : Matrix (Fin n) (Fin k) F) (k' : ℕ) {t : ℕ} (ht : t ≤ n) :
    IsZeroKnowledgeEncoding G k' t ↔
      ∀ I : Finset (Fin n), I.card ≤ t →
        ∀ m m' : Fin k' → F,
          randEncodingRestrictPMF G I m = randEncodingRestrictPMF G I m' := by
  refine ⟨fun h I hI m m' ↦ ?_, fun h I hI m m' ↦ h I hI.le m m'⟩
  obtain ⟨J, hIJ, hJcard⟩ := Finset.exists_superset_card_eq hI (by simpa using ht)
  have hEqJ : randEncodingRestrictPMF G J m = randEncodingRestrictPMF G J m' :=
    h J hJcard m m'
  let proj : (J → F) → (I → F) := fun v i ↦ v ⟨i.1, hIJ i.2⟩
  have hproj : ∀ m₀ : Fin k' → F,
      (randEncodingRestrictPMF G J m₀).map proj = randEncodingRestrictPMF G I m₀ := by
    intro m₀
    rw [randEncodingRestrictPMF, randEncodingRestrictPMF, PMF.map_comp]
    rfl
  rw [← hproj m, ← hproj m', hEqJ]

/-- The $k'$-randomized encoding map $\mathsf{Enc} : \mathbb{F}^{k'} \to C$ for $G$ is *decodable
from $e$ errors* if there exists a deterministic decoding algorithm
$D : \mathbb{F}^n \to \mathbb{F}^{k'}$ such that for every message $\mathsf{m} \in \mathbb{F}^{k'}$
and every error vector $y \in \mathbb{F}^n$ with $\mathrm{wt}(y) \le e$,
$\Pr[D(\mathsf{Enc}(\mathsf{m}) + y) = \mathsf{m}] = 1$. -/
def IsDecodableFromErrors [Fintype F] [DecidableEq F] {n k : ℕ}
    (G : Matrix (Fin n) (Fin k) F) (k' e : ℕ) : Prop :=
  ∃ D : (Fin n → F) → (Fin k' → F),
    ∀ (m : Fin k' → F) (y : Fin n → F), hammingNorm y ≤ e →
      ((randEncodingPMF G m).map (fun c ↦ D (c + y))) m = 1

/-- Definitional expansion of `IsDecodableFromErrors`. -/
theorem isDecodableFromErrors_def [Fintype F] [DecidableEq F] {n k : ℕ}
    (G : Matrix (Fin n) (Fin k) F) (k' e : ℕ) :
    IsDecodableFromErrors G k' e =
      (∃ D : (Fin n → F) → (Fin k' → F),
        ∀ (m : Fin k' → F) (y : Fin n → F), hammingNorm y ≤ e →
          ((randEncodingPMF G m).map (fun c ↦ D (c + y))) m = 1) := rfl

/-- Pointwise characterization of `IsDecodableFromErrors`: $\Pr[D(\mathsf{Enc}(\mathsf{m}) + y) =
\mathsf{m}] = 1$ holds if and only if $D(G \cdot (\mathsf{m}, r) + y) = \mathsf{m}$ for every
randomness vector $r \in \mathbb{F}^{k - k'}$. -/
theorem isDecodableFromErrors_iff_exists_decoder [Fintype F] [DecidableEq F] {n k : ℕ}
    (G : Matrix (Fin n) (Fin k) F) (k' e : ℕ) :
    IsDecodableFromErrors G k' e ↔
      ∃ D : (Fin n → F) → (Fin k' → F),
        ∀ (m : Fin k' → F) (r : Fin (k - k') → F) (y : Fin n → F),
          hammingNorm y ≤ e → D (encodeMsgRand G m r + y) = m := by
  refine exists_congr fun D ↦ ⟨fun h m r y hy ↦ ?_, fun h m y hy ↦ ?_⟩
  · have h1 := h m y hy
    rw [PMF.apply_eq_one_iff] at h1
    have hmem : D (encodeMsgRand G m r + y) ∈
        ((randEncodingPMF G m).map (fun c ↦ D (c + y))).support := by
      rw [PMF.support_map]
      exact ⟨encodeMsgRand G m r,
        (mem_support_randEncodingPMF_iff G m _).mpr ⟨r, rfl⟩, rfl⟩
    rw [h1] at hmem
    exact Set.mem_singleton_iff.mp hmem
  · rw [PMF.apply_eq_one_iff]
    ext m'
    rw [PMF.support_map, Set.mem_image, Set.mem_singleton_iff]
    refine ⟨fun ⟨c, hc, hEq⟩ ↦ ?_, ?_⟩
    · obtain ⟨r, rfl⟩ := (mem_support_randEncodingPMF_iff G m c).mp hc
      rw [← hEq, h m r y hy]
    · rintro rfl
      exact ⟨encodeMsgRand G m' 0,
        (mem_support_randEncodingPMF_iff G m' _).mpr ⟨0, rfl⟩, h m' 0 y hy⟩

/-- For vectors over an additive group, the Hamming distance $\Delta(u, v)$ equals the Hamming
weight $\mathrm{wt}(u - v)$. -/
theorem hammingDist_eq_hammingNorm_sub [DecidableEq F] {n : ℕ} (u v : Fin n → F) :
    hammingDist u v = hammingNorm (u - v) := by
  simp [hammingDist, hammingNorm, sub_ne_zero]

/-- Helper lemma: if two vectors $u, v \in \mathbb{F}^n$ satisfy $\Delta(u, v) \le 2e$, then there
exists a midpoint $w \in \mathbb{F}^n$ within Hamming distance $e$ of both $u$ and $v$. -/
private theorem exists_midpoint_of_hammingDist_le_two_mul [DecidableEq F] {n e : ℕ}
    {u v : Fin n → F} (hdist : hammingDist u v ≤ 2 * e) :
    ∃ w : Fin n → F, hammingNorm (w - u) ≤ e ∧ hammingNorm (w - v) ≤ e := by
  let S : Finset (Fin n) := Finset.univ.filter (fun i ↦ u i ≠ v i)
  have hScard : S.card = hammingDist u v := rfl
  obtain ⟨A, hAS, hAcard⟩ :=
    Finset.exists_subset_card_eq (n := min e S.card) (Nat.min_le_right e S.card)
  let w : Fin n → F := fun i ↦ if i ∈ A then v i else u i
  refine ⟨w, ?_, ?_⟩
  · have hsub : (Finset.univ.filter fun i : Fin n ↦ (w - u) i ≠ 0) ⊆ A := by
      intro i hi
      rw [Finset.mem_filter] at hi
      by_contra hiA
      apply hi.2
      simp [w, hiA]
    calc hammingNorm (w - u)
      _ ≤ A.card := Finset.card_le_card hsub
      _ = min e S.card := hAcard
      _ ≤ e := Nat.min_le_left e S.card
  · have hsub : (Finset.univ.filter fun i : Fin n ↦ (w - v) i ≠ 0) ⊆ S \ A := by
      intro i hi
      rw [Finset.mem_filter] at hi
      rw [Finset.mem_sdiff]
      have hiA : i ∉ A := by
        intro hmem
        apply hi.2
        simp [w, hmem]
      refine ⟨?_, hiA⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ i, ?_⟩
      have hne := hi.2
      simp only [w, hiA, ↓reduceIte, Pi.sub_apply, sub_ne_zero] at hne
      exact hne
    have hcard_sdiff : (S \ A).card = S.card - A.card := Finset.card_sdiff_of_subset hAS
    calc hammingNorm (w - v)
      _ ≤ (S \ A).card := Finset.card_le_card hsub
      _ = S.card - min e S.card := by rw [hcard_sdiff, hAcard]
      _ ≤ e := by omega

/-- The $k'$-randomized encoding map for $G \in \mathbb{F}^{n \times k}$ is decodable from $e$
errors if and only if for every pair of distinct messages $\mathsf{m} \ne \mathsf{m}' \in
\mathbb{F}^{k'}$ and all $r, r' \in \mathbb{F}^{k - k'}$,
$\Delta(G \cdot (\mathsf{m}, r),\, G \cdot (\mathsf{m}', r')) > 2e$. -/
theorem isDecodableFromErrors_iff_two_mul_lt_hammingDist [Fintype F] [DecidableEq F]
    {n k : ℕ} (G : Matrix (Fin n) (Fin k) F) (k' e : ℕ) :
    IsDecodableFromErrors G k' e ↔
      ∀ (m m' : Fin k' → F), m ≠ m' → ∀ r r' : Fin (k - k') → F,
        2 * e < hammingDist (encodeMsgRand G m r) (encodeMsgRand G m' r') := by
  rw [isDecodableFromErrors_iff_exists_decoder]
  refine ⟨fun ⟨D, hD⟩ m m' hne r r' ↦ ?_, fun hdist ↦ ?_⟩
  · by_contra! hle
    obtain ⟨w, hwu, hwv⟩ := exists_midpoint_of_hammingDist_le_two_mul hle
    have h1 : D w = m := by
      have hEq : encodeMsgRand G m r + (w - encodeMsgRand G m r) = w := add_sub_cancel _ _
      rw [← hEq]
      exact hD m r (w - encodeMsgRand G m r) hwu
    have h2 : D w = m' := by
      have hEq : encodeMsgRand G m' r' + (w - encodeMsgRand G m' r') = w := add_sub_cancel _ _
      rw [← hEq]
      exact hD m' r' (w - encodeMsgRand G m' r') hwv
    exact hne (h1.symm.trans h2)
  · classical
    let D (w : Fin n → F) : Fin k' → F :=
      if h : ∃ m : Fin k' → F, ∃ r : Fin (k - k') → F,
          hammingNorm (w - encodeMsgRand G m r) ≤ e then
        Classical.choose h
      else 0
    refine ⟨D, fun m r y hy ↦ ?_⟩
    let w := encodeMsgRand G m r + y
    have hex : ∃ m' : Fin k' → F, ∃ r' : Fin (k - k') → F,
        hammingNorm (w - encodeMsgRand G m' r') ≤ e :=
      ⟨m, r, by simpa [w] using hy⟩
    have hD : D w = Classical.choose hex := by simp [D, hex]
    obtain ⟨r', hr'⟩ := Classical.choose_spec hex
    rw [show D (encodeMsgRand G m r + y) = Classical.choose hex from hD]
    by_contra hne
    have hlt := hdist (Classical.choose hex) m hne r' r
    have htri : hammingDist (encodeMsgRand G (Classical.choose hex) r') (encodeMsgRand G m r) ≤
        hammingDist (encodeMsgRand G (Classical.choose hex) r') w +
          hammingDist w (encodeMsgRand G m r) :=
      hammingDist_triangle _ w _
    have hd1 : hammingDist (encodeMsgRand G (Classical.choose hex) r') w ≤ e := by
      rw [hammingDist_comm, hammingDist_eq_hammingNorm_sub]
      exact hr'
    have hd2 : hammingDist w (encodeMsgRand G m r) ≤ e := by
      rw [hammingDist_eq_hammingNorm_sub]
      simpa [w] using hy
    omega

/-- By linearity of `encodeMsgRand`, pairwise distance $> 2e$ between distinct messages is
equivalent to requiring $\mathrm{wt}(G \cdot (\mathsf{m}, r)) > 2e$ for all nonzero messages
$\mathsf{m} \ne 0$ and all $r \in \mathbb{F}^{k - k'}$. -/
theorem isDecodableFromErrors_iff_two_mul_lt_hammingNorm [Fintype F] [DecidableEq F]
    {n k : ℕ} (G : Matrix (Fin n) (Fin k) F) (k' e : ℕ) :
    IsDecodableFromErrors G k' e ↔
      ∀ (m : Fin k' → F), m ≠ 0 → ∀ r : Fin (k - k') → F,
        2 * e < hammingNorm (encodeMsgRand G m r) := by
  rw [isDecodableFromErrors_iff_two_mul_lt_hammingDist]
  refine ⟨fun h m hm r ↦ ?_, fun h m m' hne r r' ↦ ?_⟩
  · have h0 := h m 0 hm r 0
    simpa [encodeMsgRand_zero, hammingDist_zero_right] using h0
  · have hsub : m - m' ≠ 0 := sub_ne_zero.mpr hne
    have h0 := h (m - m') hsub (r - r')
    rw [encodeMsgRand_sub, ← hammingDist_eq_hammingNorm_sub] at h0
    exact h0

end RandomizedEncoding

end Papers.arxiv_2603_08941

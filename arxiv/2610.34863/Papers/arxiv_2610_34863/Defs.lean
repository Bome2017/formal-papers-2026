module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manasa Suresh B P, Vinayak Ramkumar, Myna
   Vajha, "Constructions of Secure Convertible Codes", arXiv:2610.34863 (v1),
   https://arxiv.org/abs/2610.34863v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.ReedSolomon
public import PaperLib.InformationTheory.Coding.SingletonBound
public import PaperLib.InformationTheory.Coding.Superregular
public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import TauCeti.InformationTheory.Coding.GeneratorParityCheck

/-!
# Definitions for Secure Convertible Codes

This module defines the probabilistic and linear-algebraic objects for *Constructions of Secure
Convertible Codes* (`arXiv:2610.34863v1`) on canonical `Mathlib`, `TauCeti`, and `PaperLib`
carriers:

* Uniform message-key probability space (`uniformMsgKeyMeasure`) and linear code encoding
  (`encodeVec`, `encodeProj`).
* Definition 1 (`HasDecodingProperty`, `HasEllSecrecy`, `IsSecureConvertibleEncoding`):
  $(\ell, k_S)$-secure $[n^I, k^I; n^F, k^F]$ convertible codes via conditional Shannon entropy
  `InformationTheory.condEntropyRVReal`.
* Definition 2 (`IsSecureGeneratorSplit`, `IsSecureLinearCode`): $(\ell, \hat{k})$-secure linear
  codes via `InformationTheory.mutualInfoRV`.
* Definition 3 (`IsNestedMatrix`): $[n, k]$ $\ell$-nested generator matrices on `TauCeti.IsMDS`.
* Section 3 precoding and unified generator matrices (`blockDiagMat`, `precoderDiag`,
  `extFinalGen`, `jointGenGe`, `extInitialGen`, `jointGenLt`, `HasTwoSidedInverse`).
* Definition 5 (`IsParallelBlockReconstructible`): parallel-block-reconstructible matrices on
  `Matrix.IsSuperregular`.
-/

public section

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory InformationTheory

namespace Papers.arxiv_2610_34863

/-! ### 1. Uniform Message-Key Probability Space and Linear Encoding -/

section Encoding

variable {F ι : Type*}

/-- Uniform probability measure on message-key pairs `(s, κ) ∈ (Fin kS → F) × (Fin kK → F)`. -/
noncomputable def uniformMsgKeyMeasure (F : Type*) [Field F] [Fintype F]
    [MeasurableSpace F] (kS kK : ℕ) :
    Measure ((Fin kS → F) × (Fin kK → F)) :=
  (PMF.uniformFintype ((Fin kS → F) × (Fin kK → F))).toMeasure

/-- Definitional unfolding of `uniformMsgKeyMeasure`. -/
lemma uniformMsgKeyMeasure_def (F : Type*) [Field F] [Fintype F] [MeasurableSpace F]
    (kS kK : ℕ) :
    uniformMsgKeyMeasure F kS kK =
      (PMF.uniformFintype ((Fin kS → F) × (Fin kK → F))).toMeasure := by
  rfl

/-- `uniformMsgKeyMeasure` is a probability measure. -/
instance instIsProbabilityMeasureUniformMsgKeyMeasure (F : Type*) [Field F] [Fintype F]
    [MeasurableSpace F] (kS kK : ℕ) :
    IsProbabilityMeasure (uniformMsgKeyMeasure F kS kK) := by
  rw [uniformMsgKeyMeasure_def]
  infer_instance

/-- Singleton probability under `uniformMsgKeyMeasure`. -/
@[simp]
theorem uniformMsgKeyMeasure_singleton (F : Type*) [Field F] [Fintype F] [MeasurableSpace F]
    [DiscreteMeasurableSpace F] (kS kK : ℕ) (ω : (Fin kS → F) × (Fin kK → F)) :
    uniformMsgKeyMeasure F kS kK {ω} =
      (Fintype.card ((Fin kS → F) × (Fin kK → F)) : ENNReal)⁻¹ := by
  rw [uniformMsgKeyMeasure_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.uniformFintype_apply]

/-- Linear encoding `[s, κ] ↦ s G_s + κ G_κ` for a split generator matrix `[G_sᵀ G_κᵀ]ᵀ`. -/
def encodeVec [Field F] {α β : Type*} [Fintype α] [Fintype β]
    (G_s : Matrix α ι F) (G_κ : Matrix β ι F) (ω : (α → F) × (β → F)) : ι → F :=
  ω.1 ᵥ* G_s + ω.2 ᵥ* G_κ

/-- Definitional unfolding of `encodeVec`. -/
lemma encodeVec_def [Field F] {α β : Type*} [Fintype α] [Fintype β]
    (G_s : Matrix α ι F) (G_κ : Matrix β ι F) (ω : (α → F) × (β → F)) :
    encodeVec G_s G_κ ω = ω.1 ᵥ* G_s + ω.2 ᵥ* G_κ := by
  rfl

/-- Coordinatewise evaluation of `encodeVec`. -/
@[simp]
lemma encodeVec_apply [Field F] {α β : Type*} [Fintype α] [Fintype β]
    (G_s : Matrix α ι F) (G_κ : Matrix β ι F) (ω : (α → F) × (β → F)) (j : ι) :
    encodeVec G_s G_κ ω j = (ω.1 ᵥ* G_s) j + (ω.2 ᵥ* G_κ) j := by
  rfl

/-- Projection of the encoded codeword onto a coordinate subset `B : Finset ι`. -/
def encodeProj [Field F] {α β : Type*} [Fintype α] [Fintype β]
    (G_s : Matrix α ι F) (G_κ : Matrix β ι F) (B : Finset ι)
    (ω : (α → F) × (β → F)) : B → F :=
  fun j ↦ encodeVec G_s G_κ ω j.1

/-- Definitional unfolding of `encodeProj`. -/
lemma encodeProj_def [Field F] {α β : Type*} [Fintype α] [Fintype β]
    (G_s : Matrix α ι F) (G_κ : Matrix β ι F) (B : Finset ι)
    (ω : (α → F) × (β → F)) :
    encodeProj G_s G_κ B ω = fun j ↦ encodeVec G_s G_κ ω j.1 := by
  rfl

/-- Coordinatewise evaluation of `encodeProj`. -/
@[simp]
lemma encodeProj_apply [Field F] {α β : Type*} [Fintype α] [Fintype β]
    (G_s : Matrix α ι F) (G_κ : Matrix β ι F) (B : Finset ι)
    (ω : (α → F) × (β → F)) (j : B) :
    encodeProj G_s G_κ B ω j = encodeVec G_s G_κ ω j.1 := by
  rfl

/-- `encodeVec` coincides with `vecMul` against the stacked matrix `Matrix.fromRows G_s G_κ`. -/
theorem encodeVec_eq_vecMul_fromRows [Field F] {α β : Type*} [Fintype α] [Fintype β]
    (G_s : Matrix α ι F) (G_κ : Matrix β ι F) (ω : (α → F) × (β → F)) :
    encodeVec G_s G_κ ω = Sum.elim ω.1 ω.2 ᵥ* Matrix.fromRows G_s G_κ := by
  ext j
  simp [Matrix.vecMul, dotProduct, Fintype.sum_sum_type]

end Encoding

/-! ### 2. Definitions 1, 2, and 3 (Security and Nested Matrices) -/

section SecurityDefinitions

variable {F : Type*}

/-- **Definition 1 (Decoding Property)** (`ITW_full_version.tex:250-254`):
for each initial codeword `i` and any `kI` coordinates `B₁`, `H(S_i^I | X_{i, B₁}^I) = 0`, and
for each final codeword `j` and any `kF` coordinates `B₂`, `H(S_j^F | X_{j, B₂}^F) = 0`. -/
def HasDecodingProperty {Ω αI αF : Type*} [MeasurableSpace Ω]
    [Fintype F] [MeasurableSpace F]
    [Fintype αI] [MeasurableSpace αI] [Fintype αF] [MeasurableSpace αF]
    {lI nI lF nF : ℕ} (kI kF : ℕ)
    (S_I : Fin lI → Ω → αI) (S_F : Fin lF → Ω → αF)
    (X_I : Ω → Fin lI × Fin nI → F) (X_F : Ω → Fin lF × Fin nF → F)
    (P : Measure Ω) : Prop :=
  (∀ (i : Fin lI) (B₁ : Finset (Fin nI)), B₁.card = kI →
    condEntropyRVReal (S_I i) (fun ω (b : B₁) ↦ X_I ω (i, b.1)) P = 0) ∧
  (∀ (j : Fin lF) (B₂ : Finset (Fin nF)), B₂.card = kF →
    condEntropyRVReal (S_F j) (fun ω (b : B₂) ↦ X_F ω (j, b.1)) P = 0)

/-- Definitional unfolding of `HasDecodingProperty`. -/
lemma hasDecodingProperty_def {Ω αI αF : Type*} [MeasurableSpace Ω]
    [Fintype F] [MeasurableSpace F]
    [Fintype αI] [MeasurableSpace αI] [Fintype αF] [MeasurableSpace αF]
    {lI nI lF nF : ℕ} (kI kF : ℕ)
    (S_I : Fin lI → Ω → αI) (S_F : Fin lF → Ω → αF)
    (X_I : Ω → Fin lI × Fin nI → F) (X_F : Ω → Fin lF × Fin nF → F)
    (P : Measure Ω) :
    HasDecodingProperty kI kF S_I S_F X_I X_F P =
      ((∀ (i : Fin lI) (B₁ : Finset (Fin nI)), B₁.card = kI →
        condEntropyRVReal (S_I i) (fun ω (b : B₁) ↦ X_I ω (i, b.1)) P = 0) ∧
      (∀ (j : Fin lF) (B₂ : Finset (Fin nF)), B₂.card = kF →
        condEntropyRVReal (S_F j) (fun ω (b : B₂) ↦ X_F ω (j, b.1)) P = 0)) := by
  rfl

/-- **Definition 1 ($\ell$-Secrecy)** (`ITW_full_version.tex:255-258`):
for any subsets `EI ⊆ [lI × nI]` and `EF ⊆ [lF × nF]` with `|EI| + |EF| ≤ ℓ`,
`H(S | X_{EI}^I, X_{EF}^F) = H(S)`. -/
def HasEllSecrecy {Ω β : Type*} [MeasurableSpace Ω]
    [Fintype F] [MeasurableSpace F] [Fintype β] [MeasurableSpace β]
    {lI nI lF nF : ℕ} (ℓ : ℕ)
    (S : Ω → β) (X_I : Ω → Fin lI × Fin nI → F) (X_F : Ω → Fin lF × Fin nF → F)
    (P : Measure Ω) : Prop :=
  ∀ (EI : Finset (Fin lI × Fin nI)) (EF : Finset (Fin lF × Fin nF)),
    EI.card + EF.card ≤ ℓ →
    condEntropyRVReal S
      (fun ω ↦ (fun e : EI ↦ X_I ω e.1, fun e : EF ↦ X_F ω e.1)) P =
      shannonEntropyRVReal S P

/-- Definitional unfolding of `HasEllSecrecy`. -/
lemma hasEllSecrecy_def {Ω β : Type*} [MeasurableSpace Ω]
    [Fintype F] [MeasurableSpace F] [Fintype β] [MeasurableSpace β]
    {lI nI lF nF : ℕ} (ℓ : ℕ)
    (S : Ω → β) (X_I : Ω → Fin lI × Fin nI → F) (X_F : Ω → Fin lF × Fin nF → F)
    (P : Measure Ω) :
    HasEllSecrecy ℓ S X_I X_F P =
      (∀ (EI : Finset (Fin lI × Fin nI)) (EF : Finset (Fin lF × Fin nF)),
        EI.card + EF.card ≤ ℓ →
        condEntropyRVReal S
          (fun ω ↦ (fun e : EI ↦ X_I ω e.1, fun e : EF ↦ X_F ω e.1)) P =
          shannonEntropyRVReal S P) := by
  rfl

/-- **Definition 1 (Secure Convertible Code)** (`ITW_full_version.tex:242-260`):
a convertible code encoding satisfies both the decoding property and $\ell$-secrecy. -/
def IsSecureConvertibleEncoding {Ω β αI αF : Type*} [MeasurableSpace Ω]
    [Fintype F] [MeasurableSpace F]
    [Fintype β] [MeasurableSpace β]
    [Fintype αI] [MeasurableSpace αI] [Fintype αF] [MeasurableSpace αF]
    {lI nI lF nF : ℕ} (kI kF ℓ : ℕ)
    (S : Ω → β) (S_I : Fin lI → Ω → αI) (S_F : Fin lF → Ω → αF)
    (X_I : Ω → Fin lI × Fin nI → F) (X_F : Ω → Fin lF × Fin nF → F)
    (P : Measure Ω) : Prop :=
  HasDecodingProperty kI kF S_I S_F X_I X_F P ∧ HasEllSecrecy ℓ S X_I X_F P

/-- Characterization of `IsSecureConvertibleEncoding`. -/
@[simp]
lemma isSecureConvertibleEncoding_iff {Ω β αI αF : Type*} [MeasurableSpace Ω]
    [Fintype F] [MeasurableSpace F]
    [Fintype β] [MeasurableSpace β]
    [Fintype αI] [MeasurableSpace αI] [Fintype αF] [MeasurableSpace αF]
    {lI nI lF nF : ℕ} (kI kF ℓ : ℕ)
    (S : Ω → β) (S_I : Fin lI → Ω → αI) (S_F : Fin lF → Ω → αF)
    (X_I : Ω → Fin lI × Fin nI → F) (X_F : Ω → Fin lF × Fin nF → F)
    (P : Measure Ω) :
    IsSecureConvertibleEncoding kI kF ℓ S S_I S_F X_I X_F P ↔
      HasDecodingProperty kI kF S_I S_F X_I X_F P ∧ HasEllSecrecy ℓ S X_I X_F P := by
  rfl

/-- **Definition 2 (Fixed Generator Matrix)** (`ITW_full_version.tex:317-323`):
a split generator matrix `G = [G_sᵀ G_κᵀ]ᵀ` is `ℓ`-secure if `I(S; C_B) = 0` for every subset
`B` of `ℓ` codeword coordinates under uniform independent `(S, K)`. -/
def IsSecureGeneratorSplit [Field F] [Fintype F] [MeasurableSpace F]
    {ι : Type*} {kS kK : ℕ}
    (G_s : Matrix (Fin kS) ι F) (G_κ : Matrix (Fin kK) ι F) (ℓ : ℕ) : Prop :=
  ∀ B : Finset ι, B.card = ℓ →
    mutualInfoRV Prod.fst (encodeProj G_s G_κ B) (uniformMsgKeyMeasure F kS kK) = 0

/-- Definitional unfolding of `IsSecureGeneratorSplit`. -/
lemma isSecureGeneratorSplit_def [Field F] [Fintype F] [MeasurableSpace F]
    {ι : Type*} {kS kK : ℕ}
    (G_s : Matrix (Fin kS) ι F) (G_κ : Matrix (Fin kK) ι F) (ℓ : ℕ) :
    IsSecureGeneratorSplit G_s G_κ ℓ =
      (∀ B : Finset ι, B.card = ℓ →
        mutualInfoRV Prod.fst (encodeProj G_s G_κ B) (uniformMsgKeyMeasure F kS kK) = 0) := by
  rfl

/-- **Definition 2 (`(ℓ, kHat)`-secure linear code)** (`ITW_full_version.tex:317-323`):
an `[n, k]` linear code `C` is `(ℓ, kHat)`-secure (for `kHat ≤ k - ℓ`) if there exists a
full-row-rank generator matrix `G = [G_sᵀ G_κᵀ]ᵀ` with `kHat` secret rows and `k - kHat` key
rows achieving `I(S; C_B) = 0` for every `B` of size `ℓ`. -/
def IsSecureLinearCode [Field F] [Fintype F] [MeasurableSpace F]
    {ι : Type*} (C : TauCeti.LinearCode F ι) (ℓ kHat : ℕ) : Prop :=
  kHat + ℓ ≤ Module.finrank F C ∧
  ∃ (G_s : Matrix (Fin kHat) ι F) (G_κ : Matrix (Fin (Module.finrank F C - kHat)) ι F),
    C.IsGeneratorMatrix (Matrix.fromRows G_s G_κ) ∧
    LinearIndependent F (Matrix.fromRows G_s G_κ).row ∧
    IsSecureGeneratorSplit G_s G_κ ℓ

/-- Definitional unfolding of `IsSecureLinearCode`. -/
lemma isSecureLinearCode_def [Field F] [Fintype F] [MeasurableSpace F]
    {ι : Type*} (C : TauCeti.LinearCode F ι) (ℓ kHat : ℕ) :
    IsSecureLinearCode C ℓ kHat =
      (kHat + ℓ ≤ Module.finrank F C ∧
      ∃ (G_s : Matrix (Fin kHat) ι F) (G_κ : Matrix (Fin (Module.finrank F C - kHat)) ι F),
        C.IsGeneratorMatrix (Matrix.fromRows G_s G_κ) ∧
        LinearIndependent F (Matrix.fromRows G_s G_κ).row ∧
        IsSecureGeneratorSplit G_s G_κ ℓ) := by
  rfl

/-- **Definition 3 (Nested Matrix)** (`ITW_full_version.tex:359-360`):
a split matrix `G = [G_sᵀ G_κᵀ]ᵀ` is `[n, k]` `ℓ`-nested (where `k = kS + kK`, `ℓ = kK`) if
(a) `G` is a full-row-rank generator matrix of an `[n, k]` MDS code and
(b) `G_κ` is a full-row-rank generator matrix of an `[n, ℓ]` MDS code. -/
def IsNestedMatrix [Field F] [DecidableEq F] {ι : Type*} [Fintype ι] {kS kK : ℕ}
    (G_s : Matrix (Fin kS) ι F) (G_κ : Matrix (Fin kK) ι F) : Prop :=
  TauCeti.IsMDS (Matrix.fromRows G_s G_κ).generatedBy ∧
  LinearIndependent F (Matrix.fromRows G_s G_κ).row ∧
  TauCeti.IsMDS G_κ.generatedBy ∧
  LinearIndependent F G_κ.row

/-- Characterization of `IsNestedMatrix`. -/
@[simp]
lemma isNestedMatrix_iff [Field F] [DecidableEq F] {ι : Type*} [Fintype ι] {kS kK : ℕ}
    (G_s : Matrix (Fin kS) ι F) (G_κ : Matrix (Fin kK) ι F) :
    IsNestedMatrix G_s G_κ ↔
      TauCeti.IsMDS (Matrix.fromRows G_s G_κ).generatedBy ∧
      LinearIndependent F (Matrix.fromRows G_s G_κ).row ∧
      TauCeti.IsMDS G_κ.generatedBy ∧
      LinearIndependent F G_κ.row := by
  rfl

end SecurityDefinitions

/-! ### 3. Section 3 Precoding, Extended Generators, and Unified Generator Matrices -/

section FrameworkDefinitions

variable {F : Type*}

/-- Two-sided matrix invertibility `A * B = 1 ∧ B * A = 1` for matrices indexed by arbitrary finite
types `α` and `β`. -/
def HasTwoSidedInverse [Field F] {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (A : Matrix α β F) : Prop :=
  ∃ B : Matrix β α F, A * B = 1 ∧ B * A = 1

/-- Definitional unfolding of `HasTwoSidedInverse`. -/
lemma hasTwoSidedInverse_def [Field F] {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (A : Matrix α β F) :
    HasTwoSidedInverse A = ∃ B : Matrix β α F, A * B = 1 ∧ B * A = 1 := by
  rfl

/-- Block-diagonal matrix `diag(A, ..., A)` with `l` copies of `A`. -/
def blockDiagMat [Zero F] {l r c : ℕ} (A : Matrix (Fin r) (Fin c) F) :
    Matrix (Fin l × Fin r) (Fin l × Fin c) F :=
  Matrix.of fun p q ↦ if p.1 = q.1 then A p.2 q.2 else 0

/-- Entry evaluation for `blockDiagMat`. -/
@[simp]
lemma blockDiagMat_apply [Zero F] {l r c : ℕ} (A : Matrix (Fin r) (Fin c) F)
    (i j : Fin l) (a : Fin r) (b : Fin c) :
    blockDiagMat (l := l) A (i, a) (j, b) = if i = j then A a b else 0 := by
  rfl

/-- Block-diagonal precoder `P_D = [P_{s,D}ᵀ P_{κ,D}ᵀ]ᵀ` where `P_{u,D} = diag(P_u, ..., P_u)`
(`ITW_full_version.tex:519-525` and `751-759`). -/
def precoderDiag [Zero F] {l kS kK k : ℕ}
    (P_s : Matrix (Fin kS) (Fin k) F) (P_κ : Matrix (Fin kK) (Fin k) F) :
    Matrix ((Fin l × Fin kS) ⊕ (Fin l × Fin kK)) (Fin l × Fin k) F :=
  Matrix.fromRows (blockDiagMat (l := l) P_s) (blockDiagMat (l := l) P_κ)

/-- Definitional unfolding of `precoderDiag`. -/
lemma precoderDiag_def [Zero F] {l kS kK k : ℕ}
    (P_s : Matrix (Fin kS) (Fin k) F) (P_κ : Matrix (Fin kK) (Fin k) F) :
    precoderDiag (l := l) P_s P_κ =
      Matrix.fromRows (blockDiagMat (l := l) P_s) (blockDiagMat (l := l) P_κ) := by
  rfl

/-- Top secret-row block of `precoderDiag`. -/
@[simp]
lemma precoderDiag_inl [Zero F] {l kS kK k : ℕ}
    (P_s : Matrix (Fin kS) (Fin k) F) (P_κ : Matrix (Fin kK) (Fin k) F)
    (i : Fin l) (a : Fin kS) (q : Fin l × Fin k) :
    precoderDiag (l := l) P_s P_κ (Sum.inl (i, a)) q =
      if i = q.1 then P_s a q.2 else 0 := by
  rfl

/-- Bottom key-row block of `precoderDiag`. -/
@[simp]
lemma precoderDiag_inr [Zero F] {l kS kK k : ℕ}
    (P_s : Matrix (Fin kS) (Fin k) F) (P_κ : Matrix (Fin kK) (Fin k) F)
    (i : Fin l) (a : Fin kK) (q : Fin l × Fin k) :
    precoderDiag (l := l) P_s P_κ (Sum.inr (i, a)) q =
      if i = q.1 then P_κ a q.2 else 0 := by
  rfl

/-- Extended final generator matrix `Ĝ_{ext, j}^F` (`ITW_full_version.tex:585-611`) associated to
a partition bijection `π : Fin lF × Fin kF ≃ Fin lI × Fin kI`. -/
def extFinalGen [Zero F] {lI kI lF kF nF : ℕ}
    (π : Fin lF × Fin kF ≃ Fin lI × Fin kI)
    (GhatF : Matrix (Fin kF) (Fin nF) F) (j : Fin lF) :
    Matrix (Fin lI × Fin kI) (Fin nF) F :=
  Matrix.of fun p c ↦ if (π.symm p).1 = j then GhatF (π.symm p).2 c else 0

/-- Entry evaluation for `extFinalGen`. -/
@[simp]
lemma extFinalGen_apply [Zero F] {lI kI lF kF nF : ℕ}
    (π : Fin lF × Fin kF ≃ Fin lI × Fin kI)
    (GhatF : Matrix (Fin kF) (Fin nF) F) (j : Fin lF) (p : Fin lI × Fin kI) (c : Fin nF) :
    extFinalGen π GhatF j p c = if (π.symm p).1 = j then GhatF (π.symm p).2 c else 0 := by
  rfl

/-- Unified base generator matrix `Ĝ_joint` for `λ^I ≥ λ^F` (`ITW_full_version.tex:535-543`):
`[diag(Ĝ^I, ..., Ĝ^I) | Ĝ_{ext, 1}^F ... Ĝ_{ext, λ^F}^F]`. -/
def jointGenGe [Zero F] {lI kI nI lF kF nF : ℕ}
    (π : Fin lF × Fin kF ≃ Fin lI × Fin kI)
    (GhatI : Matrix (Fin kI) (Fin nI) F) (GhatF : Matrix (Fin kF) (Fin nF) F) :
    Matrix (Fin lI × Fin kI) ((Fin lI × Fin nI) ⊕ (Fin lF × Fin nF)) F :=
  Matrix.fromCols
    (blockDiagMat (l := lI) GhatI)
    (Matrix.of fun p q ↦ extFinalGen π GhatF q.1 p q.2)

/-- Left (initial-codeword) entries of `jointGenGe`. -/
@[simp]
lemma jointGenGe_apply_inl [Zero F] {lI kI nI lF kF nF : ℕ}
    (π : Fin lF × Fin kF ≃ Fin lI × Fin kI)
    (GhatI : Matrix (Fin kI) (Fin nI) F) (GhatF : Matrix (Fin kF) (Fin nF) F)
    (p : Fin lI × Fin kI) (q : Fin lI × Fin nI) :
    jointGenGe π GhatI GhatF p (Sum.inl q) = if p.1 = q.1 then GhatI p.2 q.2 else 0 := by
  rfl

/-- Right (final-codeword) entries of `jointGenGe`. -/
@[simp]
lemma jointGenGe_apply_inr [Zero F] {lI kI nI lF kF nF : ℕ}
    (π : Fin lF × Fin kF ≃ Fin lI × Fin kI)
    (GhatI : Matrix (Fin kI) (Fin nI) F) (GhatF : Matrix (Fin kF) (Fin nF) F)
    (p : Fin lI × Fin kI) (q : Fin lF × Fin nF) :
    jointGenGe π GhatI GhatF p (Sum.inr q) = extFinalGen π GhatF q.1 p q.2 := by
  rfl

/-- Extended initial generator matrix `Ĝ_{ext, i}^I` for `λ^I < λ^F`
(`ITW_full_version.tex:760-785`), symmetric to `extFinalGen`. -/
def extInitialGen [Zero F] {lI kI nI lF kF : ℕ}
    (π : Fin lI × Fin kI ≃ Fin lF × Fin kF)
    (GhatI : Matrix (Fin kI) (Fin nI) F) (i : Fin lI) :
    Matrix (Fin lF × Fin kF) (Fin nI) F :=
  Matrix.of fun p c ↦ if (π.symm p).1 = i then GhatI (π.symm p).2 c else 0

/-- Entry evaluation for `extInitialGen`. -/
@[simp]
lemma extInitialGen_apply [Zero F] {lI kI nI lF kF : ℕ}
    (π : Fin lI × Fin kI ≃ Fin lF × Fin kF)
    (GhatI : Matrix (Fin kI) (Fin nI) F) (i : Fin lI) (p : Fin lF × Fin kF) (c : Fin nI) :
    extInitialGen π GhatI i p c = if (π.symm p).1 = i then GhatI (π.symm p).2 c else 0 := by
  rfl

/-- Unified base generator matrix `Ĝ_joint` for `λ^I < λ^F` (`ITW_full_version.tex:814-836`):
`[Ĝ_{ext, 1}^I ... Ĝ_{ext, λ^I}^I | diag(Ĝ^F, ..., Ĝ^F)]`. -/
def jointGenLt [Zero F] {lI kI nI lF kF nF : ℕ}
    (π : Fin lI × Fin kI ≃ Fin lF × Fin kF)
    (GhatI : Matrix (Fin kI) (Fin nI) F) (GhatF : Matrix (Fin kF) (Fin nF) F) :
    Matrix (Fin lF × Fin kF) ((Fin lI × Fin nI) ⊕ (Fin lF × Fin nF)) F :=
  Matrix.fromCols
    (Matrix.of fun p q ↦ extInitialGen π GhatI q.1 p q.2)
    (blockDiagMat (l := lF) GhatF)

/-- Left (initial-codeword) entries of `jointGenLt`. -/
@[simp]
lemma jointGenLt_apply_inl [Zero F] {lI kI nI lF kF nF : ℕ}
    (π : Fin lI × Fin kI ≃ Fin lF × Fin kF)
    (GhatI : Matrix (Fin kI) (Fin nI) F) (GhatF : Matrix (Fin kF) (Fin nF) F)
    (p : Fin lF × Fin kF) (q : Fin lI × Fin nI) :
    jointGenLt π GhatI GhatF p (Sum.inl q) = extInitialGen π GhatI q.1 p q.2 := by
  rfl

/-- Right (final-codeword) entries of `jointGenLt`. -/
@[simp]
lemma jointGenLt_apply_inr [Zero F] {lI kI nI lF kF nF : ℕ}
    (π : Fin lI × Fin kI ≃ Fin lF × Fin kF)
    (GhatI : Matrix (Fin kI) (Fin nI) F) (GhatF : Matrix (Fin kF) (Fin nF) F)
    (p : Fin lF × Fin kF) (q : Fin lF × Fin nF) :
    jointGenLt π GhatI GhatF p (Sum.inr q) = if p.1 = q.1 then GhatF p.2 q.2 else 0 := by
  rfl

/-- Canonical partition equivalence in the merge regime (`λ^F = 1`, `k^F = λ^I * k^I`). -/
def mergePartitionEquiv (lI kI : ℕ) : Fin 1 × Fin (lI * kI) ≃ Fin lI × Fin kI :=
  (Equiv.uniqueProd (Fin (lI * kI)) (Fin 1)).trans finProdFinEquiv.symm

/-- Canonical partition equivalence in the split regime (`λ^I = 1`, `k^I = λ^F * k^F`). -/
def splitPartitionEquiv (lF kF : ℕ) : Fin 1 × Fin (lF * kF) ≃ Fin lF × Fin kF :=
  (Equiv.uniqueProd (Fin (lF * kF)) (Fin 1)).trans finProdFinEquiv.symm

/-- Entry evaluation of `mergePartitionEquiv.symm` (first coordinate). -/
@[simp]
lemma mergePartitionEquiv_symm_fst (lI kI : ℕ) (p : Fin lI × Fin kI) :
    ((mergePartitionEquiv lI kI).symm p).1 = 0 :=
  Subsingleton.elim _ _

/-- Entry evaluation of `mergePartitionEquiv.symm` (second coordinate). -/
@[simp]
lemma mergePartitionEquiv_symm_snd (lI kI : ℕ) (p : Fin lI × Fin kI) :
    ((mergePartitionEquiv lI kI).symm p).2 = finProdFinEquiv p := by
  rfl

/-- Entry evaluation of `mergePartitionEquiv`. -/
@[simp]
lemma mergePartitionEquiv_apply (lI kI : ℕ) (q : Fin 1 × Fin (lI * kI)) :
    mergePartitionEquiv lI kI q = finProdFinEquiv.symm q.2 := by
  rfl

/-- Entry evaluation of `splitPartitionEquiv.symm` (first coordinate). -/
@[simp]
lemma splitPartitionEquiv_symm_fst (lF kF : ℕ) (p : Fin lF × Fin kF) :
    ((splitPartitionEquiv lF kF).symm p).1 = 0 :=
  Subsingleton.elim _ _

/-- Entry evaluation of `splitPartitionEquiv.symm` (second coordinate). -/
@[simp]
lemma splitPartitionEquiv_symm_snd (lF kF : ℕ) (p : Fin lF × Fin kF) :
    ((splitPartitionEquiv lF kF).symm p).2 = finProdFinEquiv p := by
  rfl

/-- Entry evaluation of `splitPartitionEquiv`. -/
@[simp]
lemma splitPartitionEquiv_apply (lF kF : ℕ) (q : Fin 1 × Fin (lF * kF)) :
    splitPartitionEquiv lF kF q = finProdFinEquiv.symm q.2 := by
  rfl

/-- `splitPartitionEquiv` coincides with `mergePartitionEquiv`. -/
lemma splitPartitionEquiv_eq_mergePartitionEquiv (l k : ℕ) :
    splitPartitionEquiv l k = mergePartitionEquiv l k := by
  rfl

end FrameworkDefinitions

/-! ### 4. Definition 5 (Parallel-Block-Reconstructible Matrix) -/

section PBR

/-- **Definition 5 (Parallel-block-reconstructible matrix)** (`ITW_full_version.tex:1031-1032`):
a super-regular matrix `M ∈ F^{(λ^I k^I) × r}` is parallel-block-reconstructible if, for every
block `j ∈ Fin λ^I` and every column `i ∈ Fin r`, there exist a column index `i_j ∈ Fin r` and a
nonzero scalar `c_{i, j} ∈ F` such that the `j`-th block of column `i` equals `c_{i, j}` times the
first block of column `i_j`. -/
def IsParallelBlockReconstructible {F : Type*} [Field F] {lI kI r : ℕ}
    (M : Matrix (Fin lI × Fin kI) (Fin r) F) : Prop :=
  M.IsSuperregular ∧
  ∀ (j : Fin lI) (i : Fin r) (h0 : 0 < lI),
    ∃ (ij : Fin r) (c : F), c ≠ 0 ∧ ∀ u : Fin kI, M (j, u) i = c * M (⟨0, h0⟩, u) ij

/-- Characterization of `IsParallelBlockReconstructible`. -/
@[simp]
lemma isParallelBlockReconstructible_iff {F : Type*} [Field F] {lI kI r : ℕ}
    (M : Matrix (Fin lI × Fin kI) (Fin r) F) :
    IsParallelBlockReconstructible M ↔
      M.IsSuperregular ∧
      ∀ (j : Fin lI) (i : Fin r) (h0 : 0 < lI),
        ∃ (ij : Fin r) (c : F), c ≠ 0 ∧ ∀ u : Fin kI, M (j, u) i = c * M (⟨0, h0⟩, u) ij := by
  rfl

end PBR

end Papers.arxiv_2610_34863

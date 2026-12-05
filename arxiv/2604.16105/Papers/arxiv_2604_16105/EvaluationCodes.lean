module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eimear Byrne, Alain Couvreur, Lucien
   François, "Decoding Algorithms for Tensor Codes", arXiv:2604.16105 (v1),
   https://arxiv.org/abs/2604.16105v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_16105.BilinearizedQuotient
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import TauCeti.InformationTheory.Coding.Basic
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

import Mathlib.Data.Finset.Powerset
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Dual

/-!
# Evaluation Roth-Tensor Codes, Roth's Code $\mathcal{C}(n, \mu, 3; q)$, and Duality

This module formalizes Subsection 3.2 of Eimear Byrne, Alain
Couvreur, and Lucien François, *"Decoding Algorithms for Tensor Codes"* (`arXiv:2604.16105v1`):

1. **Polynomial and Evaluation Roth-Tensor Codes (Definition 3.8, Proposition 3.9,
   Corollary 3.10)**:
   - Polynomial Roth-tensor code $\mathcal{C}(\mathcal{S})$ (`polyRothCode`) and evaluation
     Roth-tensor code $\mathcal{C}_\alpha(\mathcal{S})$ (`evalRothCode`, Definition 3.8), with
     $\mathrm{ev}(\mathcal{C}(\mathcal{S})) =
     \mathcal{C}_\alpha(\mathcal{S})$ and $\dim_L \mathcal{C}(\mathcal{S}) =
     \dim_L \mathcal{C}_\alpha(\mathcal{S}) = |\mathcal{S}|$.
   - Row and column embeddings `phi2RowMap` ($\phi_2$) and `phi1ColMap` ($\phi_1$) into direct
     powers of Gabidulin codes and exact isomorphism criteria (Proposition 3.9), together with
     the concrete counterexample
     `prop3_9_phi1_counterexample` for the $j = 1$ Cartesian product factor order documented in
     `## Formalization Notes` of `Papers/arxiv_2604_16105/README.md`.
   - Rectangular support characterization (`mem_evalRothCode_product_iff`) and canonical
     tensor-product isomorphism `evalRothCodeProductEquivTensor` via `TensorProduct.lift` with
     $\mathscr{G}_{\mu_2+1}(\alpha) \otimes_L \mathscr{G}_{\mu_1+1}(\alpha)$ (Corollary 3.10).

2. **Roth's Code $\mathcal{C}(n, \mu, 3; q)$ (Subsection 3.2, lines 411–424)**:
   - Parity-check index set `rothParityPairs` ($\mathcal{S}(n, \mu, 3; q)$) defined via existence
     of $\mathbb{F}_q$-$[\mu-1, r_1+1, r_2+1]$ Hamming-metric codes (`TauCeti.LinearCode`,
     `Set.hammingMinDist`), complement support `rothSupport` ($\mathcal{S}^{(\mathrm{Roth})}_\mu$),
     and $\mathcal{C}(n, \mu, 3; q)$ (`rothCode`).
   - Exact equivalence $\mathfrak{s}_\alpha(\mathcal{C}(n, \mu, 3; q)) =
     \mathcal{C}_\alpha(\mathcal{S}^{(\mathrm{Roth})}_\mu)$ (`map_tensorToMatrixEquiv_rothCode`),
     redundancy bound $|\mathcal{S}(n, \mu, 3; q)| \le \binom{\mu}{2}$
     (`card_rothParityPairs_le`), and dimension lower bound
     $\dim_F \mathcal{C}(n, \mu, 3; q) \ge n^3 - n \binom{\mu}{2}$ (`finrank_rothCode_ge`).

3. **Matrix Trace-Duality, Monotonicity, and Shift Equivalence (Definition 3.11,
   Proposition 3.12, Remark 3.13, Lemma 3.14, Proposition 3.15)**:
   - Matrix trace-dual code `matrixDualCode` ($\mathcal{C}^\perp$, Definition 3.11), basis
     $\{M_r = \alpha^{q^{r_1}} \otimes \alpha^{q^{r_2}}\}$ (`mooreOuterBasis`), duality theorem
     $\mathcal{C}_\alpha(\mathcal{S})^\perp =
     \mathcal{C}_{\alpha^\perp}(\llbracket 0, n-1\rrbracket^2 \setminus \mathcal{S})$
     (`matrixDualCode_evalRothCode`, Proposition 3.12), parity-check characterizations
     (`mem_associatedTensorCode_evalRothCode_iff`, `mem_matrixDualCode_evalRothCode_iff`), and
     matrix code equivalence with
     $\mathcal{C}_\alpha(\llbracket 0, n-1\rrbracket^2 \setminus \mathcal{S})$ (Remark 3.13).
   - Inclusion monotonicity in $\mathcal{S}$ (`polyRothCode_mono`, `evalRothCode_mono`,
     Lemma 3.14) and modular integer shift equivalence
     $L_{\mathrm{mat}} \mathcal{C}_\alpha(\mathcal{S}) R_{\mathrm{mat}} =
     \mathcal{C}_\alpha(\mathcal{S}')$ for $(r_1, r_2) \in \mathbb{Z}^2$ with
     $L_{\mathrm{mat}}, R_{\mathrm{mat}} \in \mathrm{GL}_n(F)$
     (`evalRothCode_modShift`, Proposition 3.15).

## Main declarations

- `Papers.arxiv_2604_16105.polyRothCode`, `Papers.arxiv_2604_16105.evalRothCode`,
  `Papers.arxiv_2604_16105.finrank_polyRothCode`,
  `Papers.arxiv_2604_16105.finrank_evalRothCode`
- `Papers.arxiv_2604_16105.phi2RowMap`, `Papers.arxiv_2604_16105.phi1ColMap`,
  `Papers.arxiv_2604_16105.phi2RowMap_bijective_iff`,
  `Papers.arxiv_2604_16105.phi1ColMap_bijective_iff`,
  `Papers.arxiv_2604_16105.prop3_9_phi1_counterexample`
- `Papers.arxiv_2604_16105.mem_evalRothCode_product_iff`,
  `Papers.arxiv_2604_16105.evalRothCodeProductEquivTensor`
- `Papers.arxiv_2604_16105.rothParityPairs`, `Papers.arxiv_2604_16105.rothSupport`,
  `Papers.arxiv_2604_16105.rothCode`,
  `Papers.arxiv_2604_16105.map_tensorToMatrixEquiv_rothCode`,
  `Papers.arxiv_2604_16105.card_rothParityPairs_le`,
  `Papers.arxiv_2604_16105.finrank_rothCode_ge`
- `Papers.arxiv_2604_16105.matrixDualCode`, `Papers.arxiv_2604_16105.mooreOuterBasis`,
  `Papers.arxiv_2604_16105.matrixDualCode_evalRothCode`,
  `Papers.arxiv_2604_16105.matrixDualCode_evalRothCode_equiv`,
  `Papers.arxiv_2604_16105.evalRothCode_mono`,
  `Papers.arxiv_2604_16105.modShiftSupport`,
  `Papers.arxiv_2604_16105.evalRothCode_modShift`

## Source correspondence

- Subsection 3.2: all results of
  Subsection 3.2, including Roth's $\mathcal{C}(n, \mu, 3; q)$, Definition 3.8, Proposition 3.9,
  Corollary 3.10, Definition 3.11, Proposition 3.12, Remark 3.13, Lemma 3.14, and
  Proposition 3.15.

## Formalization Notes

- In Proposition 3.9 (`\label{prop:GabidulinColumns}`, line 484), the isomorphism criterion is
  written simultaneously for $j \in \{1, 2\}$ as
  $\mathcal{S} = \llbracket 0, n-1\rrbracket \times
  \llbracket 0, \max(\pi_j(\mathcal{S}))\rrbracket$.
  For $j = 2$ (rows) this holds as stated (`phi2RowMap_bijective_iff`), whereas for $j = 1$
  (columns) the Cartesian factors are transposed:
  $\mathcal{S} = \llbracket 0, \max(\pi_1(\mathcal{S}))\rrbracket \times
  \llbracket 0, n-1\rrbracket$
  (`phi1ColMap_bijective_iff`; see `prop3_9_phi1_counterexample` and
  `## Formalization Notes` in `Papers/arxiv_2604_16105/README.md`).
-/

@[expose] public section

open scoped Matrix TensorProduct

namespace Papers.arxiv_2604_16105

section RothTensorCodes

variable {F L : Type*} [Field F] [Fintype F] [Field L] [Algebra F L]

variable (L) in
/-- **Definition 3.8**: The polynomial Roth-tensor code
$\mathcal{C}(\mathcal{S}) \le \mathscr{M}_{q, L}[X, Y] / U_{X, Y}$ associated to
$\mathcal{S} \subseteq \llbracket 0, n-1\rrbracket^2$. -/
noncomputable def polyRothCode {n : ℕ} [NeZero n] (S : Finset (Fin n × Fin n)) :
    Submodule L (BilinearizedPoly L ⧸ subspaceUXY L n) :=
  Submodule.span L ((quotBasis L n) '' (S : Set (Fin n × Fin n)))

theorem polyRothCode_def {n : ℕ} [NeZero n] (S : Finset (Fin n × Fin n)) :
    polyRothCode L S = Submodule.span L ((quotBasis L n) '' (S : Set (Fin n × Fin n))) := rfl

@[simp, grind =] theorem mem_polyRothCode {n : ℕ} [NeZero n] (S : Finset (Fin n × Fin n))
    (q : BilinearizedPoly L ⧸ subspaceUXY L n) :
    q ∈ polyRothCode L S ↔ quotSupp q ⊆ S := by
  rw [polyRothCode, Module.Basis.mem_span_image, ← quotSupp_def]
  exact Finset.coe_subset

variable (L) in
/-- The subspace of $n \times n$ matrices over $L$ supported on $\mathcal{S} \subseteq
\mathrm{Fin}\ n \times \mathrm{Fin}\ n$, equal to $I_1(\mathcal{C}(\mathcal{S}))$. -/
def supportedMatrixSubmodule {n : ℕ} (S : Finset (Fin n × Fin n)) :
    Submodule L (Matrix (Fin n) (Fin n) L) where
  carrier := {K : Matrix (Fin n) (Fin n) L | ∀ i₁ i₂ : Fin n, (i₁, i₂) ∉ S → K i₁ i₂ = 0}
  add_mem' {K₁ K₂} h₁ h₂ i₁ i₂ hi := by simp [h₁ i₁ i₂ hi, h₂ i₁ i₂ hi]
  zero_mem' _ _ _ := rfl
  smul_mem' c {K} hK i₁ i₂ hi := by simp [hK i₁ i₂ hi]

@[simp, grind =] lemma mem_supportedMatrixSubmodule {n : ℕ} (S : Finset (Fin n × Fin n))
    (K : Matrix (Fin n) (Fin n) L) :
    K ∈ supportedMatrixSubmodule L S ↔ ∀ i₁ i₂ : Fin n, (i₁, i₂) ∉ S → K i₁ i₂ = 0 := Iff.rfl

lemma map_isoI1_polyRothCode {n : ℕ} [NeZero n] (S : Finset (Fin n × Fin n)) :
    (polyRothCode L S).map (isoI1 L n).toLinearMap = supportedMatrixSubmodule L S := by
  ext K
  simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap, mem_polyRothCode,
    mem_supportedMatrixSubmodule]
  constructor
  · rintro ⟨q, hq, rfl⟩ i₁ i₂ hi
    by_contra hne
    exact hi (hq ((mem_quotSupp q (i₁, i₂)).mpr hne))
  · intro hK
    refine ⟨(isoI1 L n).symm K, ?_, (isoI1 L n).apply_symm_apply K⟩
    intro ⟨i₁, i₂⟩ hi
    rw [mem_quotSupp, isoI1_symm_apply] at hi
    by_contra hnot
    exact hi (hK i₁ i₂ hnot)

/-- **Definition 3.8**: The evaluation Roth-tensor code
$\mathcal{C}_\alpha(\mathcal{S}) \le L^{n \times n}$ associated to
$\mathcal{S} \subseteq \llbracket 0, n-1\rrbracket^2$ and an $F$-basis $\alpha$ of $L$, equal to
$\mathrm{ev}(\mathcal{C}(\mathcal{S}))$. -/
noncomputable def evalRothCode {n : ℕ} [NeZero n] (α : Module.Basis (Fin n) F L)
    (S : Finset (Fin n × Fin n)) : Submodule L (Matrix (Fin n) (Fin n) L) :=
  (polyRothCode L S).map (quotEvalEquiv α).toLinearMap

theorem evalRothCode_def {n : ℕ} [NeZero n] (α : Module.Basis (Fin n) F L)
    (S : Finset (Fin n × Fin n)) :
    evalRothCode α S = (polyRothCode L S).map (quotEvalEquiv α).toLinearMap := rfl

/-- Immediate consequence of Definition 3.8 and Proposition 3.6 (line 456):
$\mathrm{ev}(\mathcal{C}(\mathcal{S})) = \mathcal{C}_\alpha(\mathcal{S})$. -/
theorem map_quotEvalEquiv_polyRothCode {n : ℕ} [NeZero n] (α : Module.Basis (Fin n) F L)
    (S : Finset (Fin n × Fin n)) :
    (polyRothCode L S).map (quotEvalEquiv α).toLinearMap = evalRothCode α S := rfl

/-- Characterization of $\mathcal{C}_\alpha(\mathcal{S})$ via the isomorphism $I_2$:
$\mathcal{C}_\alpha(\mathcal{S}) = I_2(I_1(\mathcal{C}(\mathcal{S})))$. -/
theorem evalRothCode_eq_map_isoI2 {n : ℕ} [NeZero n] (α : Module.Basis (Fin n) F L)
    (S : Finset (Fin n × Fin n)) :
    evalRothCode α S = (supportedMatrixSubmodule L S).map (isoI2 α).toLinearMap := by
  rw [evalRothCode, quotEvalEquiv_eq_comp, ← map_isoI1_polyRothCode, ← Submodule.map_comp]
  rfl

@[simp, grind =] theorem mem_evalRothCode_iff_symm_isoI2 {n : ℕ} [NeZero n]
    (α : Module.Basis (Fin n) F L) (S : Finset (Fin n × Fin n))
    (C : Matrix (Fin n) (Fin n) L) :
    C ∈ evalRothCode α S ↔
      ∀ i₁ i₂ : Fin n, (i₁, i₂) ∉ S → ((isoI2 α).symm C) i₁ i₂ = 0 := by
  rw [evalRothCode_eq_map_isoI2, Submodule.mem_map]
  constructor
  · rintro ⟨K, hK, rfl⟩
    change ∀ i₁ i₂ : Fin n, (i₁, i₂) ∉ S → ((isoI2 α).symm ((isoI2 α) K)) i₁ i₂ = 0
    rw [LinearEquiv.symm_apply_apply]
    exact hK
  · intro h
    exact ⟨(isoI2 α).symm C, h, (isoI2 α).apply_symm_apply C⟩

/-- Linear isomorphism $\mathcal{C}(\mathcal{S}) \simeqₗ[L] \mathcal{C}_\alpha(\mathcal{S})$
induced by $\mathrm{ev}$ (Proposition 3.9). -/
noncomputable def polyToEvalRothCodeEquiv {n : ℕ} [NeZero n] (α : Module.Basis (Fin n) F L)
    (S : Finset (Fin n × Fin n)) :
    polyRothCode L S ≃ₗ[L] evalRothCode α S :=
  (quotEvalEquiv α).submoduleMap (polyRothCode L S)

/-- **Proposition 3.9**: The polynomial Roth-tensor code
$\mathcal{C}(\mathcal{S})$ has $L$-dimension $|\mathcal{S}|$. -/
theorem finrank_polyRothCode {n : ℕ} [NeZero n] (S : Finset (Fin n × Fin n)) :
    Module.finrank L (polyRothCode L S) = S.card := by
  rw [polyRothCode, Set.image_eq_range]
  exact (finrank_span_eq_card
    ((quotBasis L n).linearIndependent.comp Subtype.val Subtype.val_injective)).trans
    (Fintype.card_coe S)

/-- **Proposition 3.9**: The evaluation Roth-tensor code
$\mathcal{C}_\alpha(\mathcal{S})$ has $L$-dimension $|\mathcal{S}|$. -/
theorem finrank_evalRothCode {n : ℕ} [NeZero n] (α : Module.Basis (Fin n) F L)
    (S : Finset (Fin n × Fin n)) :
    Module.finrank L (evalRothCode α S) = S.card := by
  rw [← (polyToEvalRothCodeEquiv α S).finrank_eq, finrank_polyRothCode]

/-- Maximum first coordinate $\max(\pi_1(\mathcal{S}))$ of a subset
$\mathcal{S} \subseteq \llbracket 0, n-1\rrbracket^2$. -/
def maxProj1 {n : ℕ} (S : Finset (Fin n × Fin n)) : ℕ :=
  S.sup (fun s ↦ s.1.val)

/-- Maximum second coordinate $\max(\pi_2(\mathcal{S}))$ of a subset
$\mathcal{S} \subseteq \llbracket 0, n-1\rrbracket^2$. -/
def maxProj2 {n : ℕ} (S : Finset (Fin n × Fin n)) : ℕ :=
  S.sup (fun s ↦ s.2.val)

lemma maxProj1_def {n : ℕ} (S : Finset (Fin n × Fin n)) :
    maxProj1 S = S.sup (fun s ↦ s.1.val) := rfl

lemma maxProj2_def {n : ℕ} (S : Finset (Fin n × Fin n)) :
    maxProj2 S = S.sup (fun s ↦ s.2.val) := rfl

lemma fst_le_maxProj1 {n : ℕ} {S : Finset (Fin n × Fin n)} {s : Fin n × Fin n} (hs : s ∈ S) :
    s.1.val ≤ maxProj1 S :=
  Finset.le_sup (f := fun p : Fin n × Fin n ↦ p.1.val) hs

lemma snd_le_maxProj2 {n : ℕ} {S : Finset (Fin n × Fin n)} {s : Fin n × Fin n} (hs : s ∈ S) :
    s.2.val ≤ maxProj2 S :=
  Finset.le_sup (f := fun p : Fin n × Fin n ↦ p.2.val) hs

lemma maxProj1_lt {n : ℕ} [NeZero n] (S : Finset (Fin n × Fin n)) :
    maxProj1 S < n := by
  rw [maxProj1, Finset.sup_lt_iff (NeZero.pos n)]
  intro s _
  exact s.1.isLt

lemma maxProj2_lt {n : ℕ} [NeZero n] (S : Finset (Fin n × Fin n)) :
    maxProj2 S < n := by
  rw [maxProj2, Finset.sup_lt_iff (NeZero.pos n)]
  intro s _
  exact s.2.isLt

/-- **Proposition 3.9**: Every row $C[i_1, :]$ of a codeword
$C \in \mathcal{C}_\alpha(\mathcal{S})$ belongs to the Gabidulin code
$\mathscr{G}_{\max(\pi_2(\mathcal{S}))+1}(\alpha)$. -/
theorem row_mem_gabidulinCode_of_mem_evalRothCode {n : ℕ} [NeZero n]
    (α : Module.Basis (Fin n) F L) (S : Finset (Fin n × Fin n))
    {C : Matrix (Fin n) (Fin n) L} (hC : C ∈ evalRothCode α S) (i₁ : Fin n) :
    (fun i₂ ↦ C i₁ i₂) ∈ gabidulinCode F (maxProj2 S + 1) α := by
  rw [evalRothCode_eq_map_isoI2, Submodule.mem_map] at hC
  obtain ⟨K, hK, rfl⟩ := hC
  rw [mem_gabidulinCode]
  let W : Matrix (Fin n) (Fin n) L := (mooreMatrix F α)ᵀ * K
  refine ⟨fun ℓ : Fin (maxProj2 S + 1) ↦
    if hℓ : ℓ.val < n then W i₁ ⟨ℓ.val, hℓ⟩ else 0, fun i₂ ↦ ?_⟩
  rw [evalLinearized_apply]
  symm
  change ((mooreMatrix F α)ᵀ * K * mooreMatrix F α) i₁ i₂ = _
  simp only [Matrix.mul_apply, mooreMatrix_apply]
  change (∑ r₂ : Fin n, W i₁ r₂ * α i₂ ^ (Fintype.card F ^ r₂.val)) =
    ∑ ℓ : Fin (maxProj2 S + 1),
      (if hℓ : ℓ.val < n then W i₁ ⟨ℓ.val, hℓ⟩ else 0) *
        α i₂ ^ (Fintype.card F ^ ℓ.val)
  have hmax_lt : maxProj2 S + 1 ≤ n := Nat.succ_le_of_lt (maxProj2_lt S)
  have hsplit :
      (∑ r₂ : Fin n, W i₁ r₂ * α i₂ ^ (Fintype.card F ^ r₂.val)) =
        ∑ r₂ ∈ Finset.univ.filter (fun r₂ : Fin n ↦ r₂.val < maxProj2 S + 1),
          W i₁ r₂ * α i₂ ^ (Fintype.card F ^ r₂.val) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun r₂ _ hr₂ ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hr₂
    have hW0 : W i₁ r₂ = 0 := by
      simp only [W, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun r₁ _ ↦ ?_
      have hnotS : (r₁, r₂) ∉ S := fun hs ↦ by
        have hle : r₂.val ≤ maxProj2 S := snd_le_maxProj2 hs
        omega
      rw [hK r₁ r₂ hnotS, mul_zero]
    rw [hW0, zero_mul]
  rw [hsplit]
  refine Finset.sum_bij (fun (r₂ : Fin n) hr₂ ↦ ⟨r₂.val, (Finset.mem_filter.mp hr₂).2⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj_iff.mp h))
    (fun ℓ _ ↦ ⟨⟨ℓ.val, lt_of_lt_of_le ℓ.isLt hmax_lt⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ℓ.isLt⟩, rfl⟩)
    (fun r₂ _ ↦ by simp [r₂.isLt])

/-- **Proposition 3.9**: Every column $C[:, i_2]$ of a codeword
$C \in \mathcal{C}_\alpha(\mathcal{S})$ belongs to the Gabidulin code
$\mathscr{G}_{\max(\pi_1(\mathcal{S}))+1}(\alpha)$. -/
theorem col_mem_gabidulinCode_of_mem_evalRothCode {n : ℕ} [NeZero n]
    (α : Module.Basis (Fin n) F L) (S : Finset (Fin n × Fin n))
    {C : Matrix (Fin n) (Fin n) L} (hC : C ∈ evalRothCode α S) (i₂ : Fin n) :
    (fun i₁ ↦ C i₁ i₂) ∈ gabidulinCode F (maxProj1 S + 1) α := by
  rw [evalRothCode_eq_map_isoI2, Submodule.mem_map] at hC
  obtain ⟨K, hK, rfl⟩ := hC
  rw [mem_gabidulinCode]
  let W : Matrix (Fin n) (Fin n) L := K * mooreMatrix F α
  refine ⟨fun ℓ : Fin (maxProj1 S + 1) ↦
    if hℓ : ℓ.val < n then W ⟨ℓ.val, hℓ⟩ i₂ else 0, fun i₁ ↦ ?_⟩
  rw [evalLinearized_apply]
  symm
  change ((mooreMatrix F α)ᵀ * K * mooreMatrix F α) i₁ i₂ = _
  have hassoc : (mooreMatrix F α)ᵀ * K * mooreMatrix F α = (mooreMatrix F α)ᵀ * W := by
    simp [W, Matrix.mul_assoc]
  rw [hassoc]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, mooreMatrix_apply]
  have hmax_lt : maxProj1 S + 1 ≤ n := Nat.succ_le_of_lt (maxProj1_lt S)
  have hsplit :
      (∑ r₁ : Fin n, α i₁ ^ (Fintype.card F ^ r₁.val) * W r₁ i₂) =
        ∑ r₁ ∈ Finset.univ.filter (fun r₁ : Fin n ↦ r₁.val < maxProj1 S + 1),
          α i₁ ^ (Fintype.card F ^ r₁.val) * W r₁ i₂ := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun r₁ _ hr₁ ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hr₁
    have hW0 : W r₁ i₂ = 0 := by
      simp only [W, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun r₂ _ ↦ ?_
      have hnotS : (r₁, r₂) ∉ S := fun hs ↦ by
        have hle : r₁.val ≤ maxProj1 S := fst_le_maxProj1 hs
        omega
      rw [hK r₁ r₂ hnotS, zero_mul]
    rw [hW0, mul_zero]
  rw [hsplit]
  refine Finset.sum_bij (fun (r₁ : Fin n) hr₁ ↦ ⟨r₁.val, (Finset.mem_filter.mp hr₁).2⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj_iff.mp h))
    (fun ℓ _ ↦ ⟨⟨ℓ.val, lt_of_lt_of_le ℓ.isLt hmax_lt⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ℓ.isLt⟩, rfl⟩)
    (fun r₁ _ ↦ by simp [r₁.isLt, mul_comm])

/-- **Proposition 3.9**: The row decomposition monomorphism
$\phi_2 : \mathcal{C}_\alpha(\mathcal{S}) \toₗ[L]
(\mathscr{G}_{\max(\pi_2(\mathcal{S}))+1}(\alpha))^n$
sending $C \mapsto (C[i_1, :])_{i_1 \in \llbracket 1, n\rrbracket}$. -/
noncomputable def phi2RowMap {n : ℕ} [NeZero n] (α : Module.Basis (Fin n) F L)
    (S : Finset (Fin n × Fin n)) :
    evalRothCode α S →ₗ[L] (Fin n → gabidulinCode F (maxProj2 S + 1) α) where
  toFun C i₁ := ⟨fun i₂ ↦ C.1 i₁ i₂, row_mem_gabidulinCode_of_mem_evalRothCode α S C.2 i₁⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **Proposition 3.9**: The column decomposition monomorphism
$\phi_1 : \mathcal{C}_\alpha(\mathcal{S}) \toₗ[L]
(\mathscr{G}_{\max(\pi_1(\mathcal{S}))+1}(\alpha))^n$
sending $C \mapsto (C[:, i_2])_{i_2 \in \llbracket 1, n\rrbracket}$. -/
noncomputable def phi1ColMap {n : ℕ} [NeZero n] (α : Module.Basis (Fin n) F L)
    (S : Finset (Fin n × Fin n)) :
    evalRothCode α S →ₗ[L] (Fin n → gabidulinCode F (maxProj1 S + 1) α) where
  toFun C i₂ := ⟨fun i₁ ↦ C.1 i₁ i₂, col_mem_gabidulinCode_of_mem_evalRothCode α S C.2 i₂⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- $\phi_2$ is injective (Proposition 3.9). -/
theorem phi2RowMap_injective {n : ℕ} [NeZero n] (α : Module.Basis (Fin n) F L)
    (S : Finset (Fin n × Fin n)) :
    Function.Injective (phi2RowMap α S) := by
  intro C₁ C₂ h
  ext i₁ i₂
  exact congr_fun (congrArg Subtype.val (congr_fun h i₁)) i₂

/-- $\phi_1$ is injective (Proposition 3.9). -/
theorem phi1ColMap_injective {n : ℕ} [NeZero n] (α : Module.Basis (Fin n) F L)
    (S : Finset (Fin n × Fin n)) :
    Function.Injective (phi1ColMap α S) := by
  intro C₁ C₂ h
  ext i₁ i₂
  exact congr_fun (congrArg Subtype.val (congr_fun h i₂)) i₁

/-- Initial interval $\llbracket 0, \mu\rrbracket \subseteq \mathrm{Fin}\ n$. -/
def finIic {n : ℕ} (μ : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n ↦ i.val ≤ μ)

theorem finIic_def {n : ℕ} (μ : ℕ) :
    finIic (n := n) μ = Finset.univ.filter (fun i : Fin n ↦ i.val ≤ μ) := rfl

@[simp, grind =] lemma mem_finIic {n : ℕ} (μ : ℕ) (i : Fin n) :
    i ∈ finIic μ ↔ i.val ≤ μ := by
  simp [finIic]

lemma card_finIic {n : ℕ} {μ : ℕ} (hμ : μ < n) :
    (finIic (n := n) μ).card = μ + 1 := by
  refine (Finset.card_bij (fun (i : Fin n) _ ↦ i.val) ?_ ?_ ?_).trans (Finset.card_range (μ + 1))
  · intro i hi
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact (mem_finIic μ i).mp hi
  · intro a _ b _ h; exact Fin.ext h
  · intro r hr
    have hr_le : r ≤ μ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    exact ⟨⟨r, lt_of_le_of_lt hr_le hμ⟩, (mem_finIic μ _).mpr hr_le, rfl⟩

private lemma bijective_iff_finrank_eq_of_injective
    {M N : Type*} [AddCommGroup M] [Module L M] [AddCommGroup N] [Module L N]
    [FiniteDimensional L N] {f : M →ₗ[L] N} (hinj : Function.Injective f) :
    Function.Bijective f ↔ Module.finrank L M = Module.finrank L N := by
  constructor
  · intro hbij
    exact (LinearEquiv.ofBijective f hbij).finrank_eq
  · intro hdim
    refine ⟨hinj, LinearMap.range_eq_top.mp ?_⟩
    exact Submodule.eq_top_of_finrank_eq ((LinearMap.finrank_range_of_inj hinj).trans hdim)

/-- **Proposition 3.9 (`\label{prop:GabidulinColumns}`, $j = 2$)**: $\phi_2$ is an isomorphism if
and only if $\mathcal{S} = \llbracket 0, n-1\rrbracket \times
\llbracket 0, \max(\pi_2(\mathcal{S}))\rrbracket$. -/
theorem phi2RowMap_bijective_iff {n : ℕ} [NeZero n] (α : Module.Basis (Fin n) F L)
    (S : Finset (Fin n × Fin n)) :
    Function.Bijective (phi2RowMap α S) ↔
      S = Finset.univ ×ˢ finIic (maxProj2 S) := by
  have hinj := phi2RowMap_injective α S
  have hsub : S ⊆ Finset.univ ×ˢ finIic (maxProj2 S) := fun s hs ↦
    Finset.mem_product.mpr ⟨Finset.mem_univ _, (mem_finIic _ _).mpr (snd_le_maxProj2 hs)⟩
  have hmax : maxProj2 S + 1 ≤ n := Nat.succ_le_of_lt (maxProj2_lt S)
  have hdim_cod :
      Module.finrank L (Fin n → gabidulinCode F (maxProj2 S + 1) α) =
        n * (maxProj2 S + 1) := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, finrank_gabidulinCode hmax α]
  have hcard_box :
      ((Finset.univ : Finset (Fin n)) ×ˢ (finIic (maxProj2 S) : Finset (Fin n))).card =
        n * (maxProj2 S + 1) := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, card_finIic (maxProj2_lt S)]
  rw [bijective_iff_finrank_eq_of_injective hinj, finrank_evalRothCode, hdim_cod, ← hcard_box]
  exact ⟨fun hcard ↦ Finset.eq_of_subset_of_card_le hsub hcard.ge, congrArg Finset.card⟩

/-- **Proposition 3.9 (`\label{prop:GabidulinColumns}`, $j = 1$ repaired)**: $\phi_1$ is an
isomorphism if and only if $\mathcal{S} = \llbracket 0, \max(\pi_1(\mathcal{S}))\rrbracket \times
\llbracket 0, n-1\rrbracket$. -/
theorem phi1ColMap_bijective_iff {n : ℕ} [NeZero n] (α : Module.Basis (Fin n) F L)
    (S : Finset (Fin n × Fin n)) :
    Function.Bijective (phi1ColMap α S) ↔
      S = finIic (maxProj1 S) ×ˢ Finset.univ := by
  have hinj := phi1ColMap_injective α S
  have hsub : S ⊆ finIic (maxProj1 S) ×ˢ Finset.univ := fun s hs ↦
    Finset.mem_product.mpr ⟨(mem_finIic _ _).mpr (fst_le_maxProj1 hs), Finset.mem_univ _⟩
  have hmax : maxProj1 S + 1 ≤ n := Nat.succ_le_of_lt (maxProj1_lt S)
  have hdim_cod :
      Module.finrank L (Fin n → gabidulinCode F (maxProj1 S + 1) α) =
        (maxProj1 S + 1) * n := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, finrank_gabidulinCode hmax α, mul_comm]
  have hcard_box :
      ((finIic (maxProj1 S) : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n))).card =
        (maxProj1 S + 1) * n := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, card_finIic (maxProj1_lt S)]
  rw [bijective_iff_finrank_eq_of_injective hinj, finrank_evalRothCode, hdim_cod, ← hcard_box]
  exact ⟨fun hcard ↦ Finset.eq_of_subset_of_card_le hsub hcard.ge, congrArg Finset.card⟩

/-- **Counterexample to the literal $j = 1$ formula in Proposition 3.9**
(see `## Formalization Notes` in `Papers/arxiv_2604_16105/README.md`):
For $n = 2$ and
$\mathcal{S} = \{(0, 0), (0, 1)\} = \llbracket 0, 0\rrbracket \times \llbracket 0, 1\rrbracket$,
we have $\max(\pi_1(\mathcal{S})) = 0$ and $\phi_1$ is bijective, yet
$\mathcal{S} \ne \llbracket 0, 1\rrbracket \times \llbracket 0, \max(\pi_1(\mathcal{S}))\rrbracket =
\{(0, 0), (1, 0)\}$. -/
theorem prop3_9_phi1_counterexample (α : Module.Basis (Fin 2) F L) :
    let S : Finset (Fin 2 × Fin 2) := finIic 0 ×ˢ Finset.univ
    Function.Bijective (phi1ColMap α S) ∧
      S ≠ Finset.univ ×ˢ finIic (maxProj1 S) := by
  intro S
  have hmax : maxProj1 S = 0 := by
    apply Nat.eq_zero_of_le_zero
    rw [maxProj1, Finset.sup_le_iff]
    intro s hs
    exact (mem_finIic 0 s.1).mp (Finset.mem_product.mp hs).1
  refine ⟨(phi1ColMap_bijective_iff α S).mpr (by rw [hmax]), ?_⟩
  intro hEq
  have hmem : ((0 : Fin 2), (1 : Fin 2)) ∈ S := by
    simp [S, finIic]
  rw [hEq, hmax] at hmem
  have h1 : (1 : Fin 2).val ≤ 0 := (mem_finIic 0 (1 : Fin 2)).mp (Finset.mem_product.mp hmem).2
  omega

/-- **Corollary 3.10**: For
$\mu_1, \mu_2 \in \llbracket 0, n-1\rrbracket$, a matrix $C \in L^{n \times n}$ belongs to
$\mathcal{C}_\alpha(\llbracket 0, \mu_1\rrbracket \times \llbracket 0, \mu_2\rrbracket)$ if and
only if every row $C[i_1, :]$ belongs to $\mathscr{G}_{\mu_2+1}(\alpha)$ and every column
$C[:, i_2]$ belongs to $\mathscr{G}_{\mu_1+1}(\alpha)$. -/
theorem mem_evalRothCode_product_iff {n : ℕ} [NeZero n] (α : Module.Basis (Fin n) F L)
    {μ₁ μ₂ : ℕ} (hμ₁ : μ₁ < n) (hμ₂ : μ₂ < n) (C : Matrix (Fin n) (Fin n) L) :
    C ∈ evalRothCode α (finIic μ₁ ×ˢ finIic μ₂) ↔
      (∀ i₁ : Fin n, (fun i₂ ↦ C i₁ i₂) ∈ gabidulinCode F (μ₂ + 1) α) ∧
        (∀ i₂ : Fin n, (fun i₁ ↦ C i₁ i₂) ∈ gabidulinCode F (μ₁ + 1) α) := by
  let S : Finset (Fin n × Fin n) := finIic μ₁ ×ˢ finIic μ₂
  have hmax1 : maxProj1 S = μ₁ := by
    apply le_antisymm
    · rw [maxProj1, Finset.sup_le_iff]
      intro s hs
      exact (mem_finIic μ₁ s.1).mp (Finset.mem_product.mp hs).1
    · have hmem : ((⟨μ₁, hμ₁⟩ : Fin n), (⟨μ₂, hμ₂⟩ : Fin n)) ∈ S :=
        Finset.mem_product.mpr ⟨(mem_finIic μ₁ _).mpr le_rfl, (mem_finIic μ₂ _).mpr le_rfl⟩
      exact fst_le_maxProj1 hmem
  have hmax2 : maxProj2 S = μ₂ := by
    apply le_antisymm
    · rw [maxProj2, Finset.sup_le_iff]
      intro s hs
      exact (mem_finIic μ₂ s.2).mp (Finset.mem_product.mp hs).2
    · have hmem : ((⟨μ₁, hμ₁⟩ : Fin n), (⟨μ₂, hμ₂⟩ : Fin n)) ∈ S :=
        Finset.mem_product.mpr ⟨(mem_finIic μ₁ _).mpr le_rfl, (mem_finIic μ₂ _).mpr le_rfl⟩
      exact snd_le_maxProj2 hmem
  constructor
  · intro hC
    refine ⟨fun i₁ ↦ ?_, fun i₂ ↦ ?_⟩
    · simpa [hmax2] using row_mem_gabidulinCode_of_mem_evalRothCode α S hC i₁
    · simpa [hmax1] using col_mem_gabidulinCode_of_mem_evalRothCode α S hC i₂
  · rintro ⟨hrows, hcols⟩
    rw [mem_evalRothCode_iff_symm_isoI2]
    intro r₁ r₂ hr
    simp only [Finset.mem_product, mem_finIic, not_and_or, not_le] at hr
    rcases hr with hr₁ | hr₂
    · have hcol_zero : ∀ i₂ : Fin n, (mooreMatrix F (dualBasis α) * C) r₁ i₂ = 0 := by
        intro i₂
        obtain ⟨v, hv⟩ := (mem_gabidulinCode (μ₁ + 1) α _).mp (hcols i₂)
        simp only [Matrix.mul_apply, ← hv, evalLinearized_apply, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
        have hsum :
            (∑ i₁ : Fin n,
              mooreMatrix F (dualBasis α) r₁ i₁ *
                (v ℓ * α i₁ ^ (Fintype.card F ^ ℓ.val))) =
              v ℓ * ∑ i₁ : Fin n,
                α i₁ ^ (Fintype.card F ^ ℓ.val) *
                  (dualBasis α i₁) ^ (Fintype.card F ^ r₁.val) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
          simp only [mooreMatrix_apply]; ring
        rw [hsum, sum_mooreMatrix_mul_dualBasis α ⟨ℓ.val, lt_of_lt_of_le ℓ.isLt hμ₁⟩ r₁]
        have hne : (⟨ℓ.val, lt_of_lt_of_le ℓ.isLt hμ₁⟩ : Fin n) ≠ r₁ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        simp [hne]
      simp only [isoI2_symm_apply, Matrix.mul_apply, hcol_zero, zero_mul, Finset.sum_const_zero]
    · have hrow_zero : ∀ i₁ : Fin n, (C * (mooreMatrix F (dualBasis α))ᵀ) i₁ r₂ = 0 := by
        intro i₁
        obtain ⟨v, hv⟩ := (mem_gabidulinCode (μ₂ + 1) α _).mp (hrows i₁)
        simp only [Matrix.mul_apply, Matrix.transpose_apply, ← hv, evalLinearized_apply,
          Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
        have hsum :
            (∑ i₂ : Fin n,
              v ℓ * α i₂ ^ (Fintype.card F ^ ℓ.val) *
                mooreMatrix F (dualBasis α) r₂ i₂) =
              v ℓ * ∑ i₂ : Fin n,
                α i₂ ^ (Fintype.card F ^ ℓ.val) *
                  (dualBasis α i₂) ^ (Fintype.card F ^ r₂.val) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
          simp only [mooreMatrix_apply]; ring
        rw [hsum, sum_mooreMatrix_mul_dualBasis α ⟨ℓ.val, lt_of_lt_of_le ℓ.isLt hμ₂⟩ r₂]
        have hne : (⟨ℓ.val, lt_of_lt_of_le ℓ.isLt hμ₂⟩ : Fin n) ≠ r₂ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        simp [hne]
      have hassoc :
          mooreMatrix F (dualBasis α) * C * (mooreMatrix F (dualBasis α))ᵀ =
            mooreMatrix F (dualBasis α) * (C * (mooreMatrix F (dualBasis α))ᵀ) := by
        simp [Matrix.mul_assoc]
      rw [isoI2_symm_apply, hassoc, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun i₁ _ ↦ ?_
      rw [hrow_zero i₁, mul_zero]

lemma mem_evalRothCode_outer {n : ℕ} [NeZero n] (α : Module.Basis (Fin n) F L)
    {μ₁ μ₂ : ℕ} (hμ₁ : μ₁ < n) (hμ₂ : μ₂ < n)
    (v : gabidulinCode F (μ₂ + 1) α) (u : gabidulinCode F (μ₁ + 1) α) :
    Matrix.of (fun i₁ i₂ : Fin n ↦ u.1 i₁ * v.1 i₂) ∈
      evalRothCode α (finIic μ₁ ×ˢ finIic μ₂) := by
  rw [mem_evalRothCode_product_iff α hμ₁ hμ₂]
  refine ⟨fun i₁ ↦ ?_, fun i₂ ↦ ?_⟩
  · have h : (fun i₂ ↦ (Matrix.of fun a b ↦ u.1 a * v.1 b) i₁ i₂) = u.1 i₁ • v.1 := by
      ext i₂; simp [smul_eq_mul]
    rw [h]
    exact Submodule.smul_mem _ _ v.2
  · have h : (fun i₁ ↦ (Matrix.of fun a b ↦ u.1 a * v.1 b) i₁ i₂) = v.1 i₂ • u.1 := by
      ext i₁; simp [smul_eq_mul, mul_comm]
    rw [h]
    exact Submodule.smul_mem _ _ u.2

/-- Canonical outer-product linear map from
$\mathscr{G}_{\mu_2+1}(\alpha) \otimes_L \mathscr{G}_{\mu_1+1}(\alpha)$ into
$\mathcal{C}_\alpha(\llbracket 0, \mu_1\rrbracket \times \llbracket 0, \mu_2\rrbracket)$
constructed via `TensorProduct.lift` (Corollary 3.10). -/
noncomputable def tensorToEvalRothCode {n : ℕ} [NeZero n] (α : Module.Basis (Fin n) F L)
    {μ₁ μ₂ : ℕ} (hμ₁ : μ₁ < n) (hμ₂ : μ₂ < n) :
    (gabidulinCode F (μ₂ + 1) α ⊗[L] gabidulinCode F (μ₁ + 1) α) →ₗ[L]
      evalRothCode α (finIic μ₁ ×ˢ finIic μ₂) :=
  TensorProduct.lift
    { toFun := fun v ↦
        { toFun := fun u ↦ ⟨Matrix.of fun i₁ i₂ ↦ u.1 i₁ * v.1 i₂,
            mem_evalRothCode_outer α hμ₁ hμ₂ v u⟩
          map_add' := fun u₁ u₂ ↦ by ext i₁ i₂; simp [add_mul]
          map_smul' := fun c u ↦ by ext i₁ i₂; simp [mul_assoc] }
      map_add' := fun v₁ v₂ ↦ by ext u i₁ i₂; simp [mul_add]
      map_smul' := fun c v ↦ by ext u i₁ i₂; simp [mul_left_comm] }

@[simp] lemma tensorToEvalRothCode_tmul {n : ℕ} [NeZero n] (α : Module.Basis (Fin n) F L)
    {μ₁ μ₂ : ℕ} (hμ₁ : μ₁ < n) (hμ₂ : μ₂ < n)
    (v : gabidulinCode F (μ₂ + 1) α) (u : gabidulinCode F (μ₁ + 1) α) :
    (tensorToEvalRothCode α hμ₁ hμ₂ (v ⊗ₜ[L] u) : Matrix (Fin n) (Fin n) L) =
      Matrix.of (fun i₁ i₂ ↦ u.1 i₁ * v.1 i₂) := rfl

lemma tensorToEvalRothCode_bijective {n : ℕ} [NeZero n] (α : Module.Basis (Fin n) F L)
    {μ₁ μ₂ : ℕ} (hμ₁ : μ₁ < n) (hμ₂ : μ₂ < n) :
    Function.Bijective (tensorToEvalRothCode α hμ₁ hμ₂) := by
  classical
  have h1 : μ₁ + 1 ≤ n := Nat.succ_le_of_lt hμ₁
  have h2 : μ₂ + 1 ≤ n := Nat.succ_le_of_lt hμ₂
  have hdim :
      Module.finrank L (gabidulinCode F (μ₂ + 1) α ⊗[L] gabidulinCode F (μ₁ + 1) α) =
        Module.finrank L (evalRothCode α (finIic μ₁ ×ˢ finIic μ₂)) := by
    rw [Module.finrank_tensorProduct, finrank_gabidulinCode h2 α, finrank_gabidulinCode h1 α,
      finrank_evalRothCode, Finset.card_product, card_finIic hμ₁, card_finIic hμ₂, mul_comm]
  have hsurj : Function.Surjective (tensorToEvalRothCode α hμ₁ hμ₂) := by
    rw [← LinearMap.range_eq_top, eq_top_iff]
    rintro ⟨C, hC⟩ _
    rw [evalRothCode_eq_map_isoI2, Submodule.mem_map] at hC
    rcases hC with ⟨K, hK, rfl⟩
    have hKsum :
        K = ∑ s ∈ finIic μ₁ ×ˢ finIic μ₂, K s.1 s.2 • Matrix.single s.1 s.2 (1 : L) := by
      ext a b
      rw [Matrix.sum_apply]
      by_cases hab : (a, b) ∈ finIic μ₁ ×ˢ finIic μ₂
      · rw [Finset.sum_eq_single (a, b)]
        · simp [Matrix.single]
        · rintro ⟨s₁, s₂⟩ _ hsne
          simp [Matrix.single, Prod.ext_iff.not.mp hsne]
        · intro hnot; exact (hnot hab).elim
      · rw [hK a b hab]
        symm
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        have hne : ¬ (s.1 = a ∧ s.2 = b) := fun ⟨h1, h2⟩ ↦ hab (by rwa [← h1, ← h2])
        simp [Matrix.single, hne]
    have hC_mem :
        (⟨isoI2 α K, (evalRothCode_eq_map_isoI2 α _).symm ▸ Submodule.mem_map_of_mem hK⟩ :
          evalRothCode α (finIic μ₁ ×ˢ finIic μ₂)) ∈
          LinearMap.range (tensorToEvalRothCode α hμ₁ hμ₂) := by
      have hterm : ∀ s ∈ finIic μ₁ ×ˢ finIic μ₂,
          ∃ z : gabidulinCode F (μ₂ + 1) α ⊗[L] gabidulinCode F (μ₁ + 1) α,
            (tensorToEvalRothCode α hμ₁ hμ₂ z : Matrix (Fin n) (Fin n) L) =
              isoI2 α (Matrix.single s.1 s.2 (1 : L)) := by
        rintro ⟨s₁, s₂⟩ hs
        simp only [Finset.mem_product, mem_finIic] at hs
        let uvec : Fin n → L := gabidulinEncodeLinearMap (F := F) (μ₁ + 1) α
          (Pi.single ⟨s₁.1, Nat.lt_succ_of_le hs.1⟩ 1)
        let vvec : Fin n → L := gabidulinEncodeLinearMap (F := F) (μ₂ + 1) α
          (Pi.single ⟨s₂.1, Nat.lt_succ_of_le hs.2⟩ 1)
        let u : gabidulinCode F (μ₁ + 1) α := ⟨uvec, LinearMap.mem_range_self _ _⟩
        let v : gabidulinCode F (μ₂ + 1) α := ⟨vvec, LinearMap.mem_range_self _ _⟩
        refine ⟨v ⊗ₜ[L] u, ?_⟩
        ext i₁ i₂
        rw [tensorToEvalRothCode_tmul, Matrix.of_apply, isoI2_apply]
        have hu : u.1 i₁ = α i₁ ^ (Fintype.card F ^ s₁.1) := by
          simp only [u, uvec, gabidulinEncodeLinearMap_apply, evalLinearized_apply]
          rw [Finset.sum_eq_single ⟨s₁.1, Nat.lt_succ_of_le hs.1⟩]
          · simp
          · intro b _ hb
            simp [Pi.single_eq_of_ne hb]
          · intro h0; exact (h0 (Finset.mem_univ _)).elim
        have hv : v.1 i₂ = α i₂ ^ (Fintype.card F ^ s₂.1) := by
          simp only [v, vvec, gabidulinEncodeLinearMap_apply, evalLinearized_apply]
          rw [Finset.sum_eq_single ⟨s₂.1, Nat.lt_succ_of_le hs.2⟩]
          · simp
          · intro b _ hb
            simp [Pi.single_eq_of_ne hb]
          · intro h0; exact (h0 (Finset.mem_univ _)).elim
        rw [hu, hv]
        simp only [Matrix.mul_apply, Matrix.transpose_apply, mooreMatrix_apply]
        rw [Finset.sum_eq_single s₂]
        · rw [Finset.sum_eq_single s₁]
          · simp [Matrix.single]
          · intro y _ hy
            rw [Matrix.single_apply]
            split_ifs with hEq
            · exact (hy hEq.1.symm).elim
            · simp
          · intro h0; exact (h0 (Finset.mem_univ _)).elim
        · intro x _ hx
          convert zero_mul (α i₂ ^ (Fintype.card F ^ x.1))
          refine Finset.sum_eq_zero fun y _ ↦ ?_
          rw [Matrix.single_apply]
          split_ifs with hEq
          · exact (hx hEq.2.symm).elim
          · simp
        · intro h0; exact (h0 (Finset.mem_univ _)).elim
      choose z hz using fun s : ↥(finIic μ₁ ×ˢ finIic μ₂) ↦ hterm s.1 s.2
      refine ⟨∑ s : ↥(finIic μ₁ ×ˢ finIic μ₂), K s.1.1 s.1.2 • z s, ?_⟩
      ext i₁ i₂
      rw [map_sum, Submodule.coe_sum, Matrix.sum_apply]
      change _ = isoI2 α K i₁ i₂
      conv_rhs =>
        rw [hKsum, map_sum, Matrix.sum_apply, ← Finset.sum_coe_sort (finIic μ₁ ×ˢ finIic μ₂)]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [map_smul, SetLike.val_smul, hz s, map_smul, Matrix.smul_apply]
    exact hC_mem
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hsurj, hsurj⟩

/-- **Corollary 3.10**: For
$\mu_1, \mu_2 \in \llbracket 0, n-1\rrbracket$, we have the canonical $L$-linear isomorphism
$$\mathcal{C}_\alpha(\llbracket 0, \mu_1\rrbracket \times \llbracket 0, \mu_2\rrbracket) \simeqₗ[L]
\mathscr{G}_{\mu_2+1}(\alpha) \otimes_L \mathscr{G}_{\mu_1+1}(\alpha)$$
induced by the outer-product map $v \otimes u \mapsto (u_{i_1} v_{i_2})_{i_1, i_2}$. -/
noncomputable def evalRothCodeProductEquivTensor {n : ℕ} [NeZero n]
    (α : Module.Basis (Fin n) F L) {μ₁ μ₂ : ℕ} (hμ₁ : μ₁ < n) (hμ₂ : μ₂ < n) :
    evalRothCode α (finIic μ₁ ×ˢ finIic μ₂) ≃ₗ[L]
      (gabidulinCode F (μ₂ + 1) α ⊗[L] gabidulinCode F (μ₁ + 1) α) :=
  (LinearEquiv.ofBijective (tensorToEvalRothCode α hμ₁ hμ₂)
    (tensorToEvalRothCode_bijective α hμ₁ hμ₂)).symm

@[simp] theorem evalRothCodeProductEquivTensor_symm_tmul {n : ℕ} [NeZero n]
    (α : Module.Basis (Fin n) F L) {μ₁ μ₂ : ℕ} (hμ₁ : μ₁ < n) (hμ₂ : μ₂ < n)
    (v : gabidulinCode F (μ₂ + 1) α) (u : gabidulinCode F (μ₁ + 1) α) :
    ((evalRothCodeProductEquivTensor α hμ₁ hμ₂).symm (v ⊗ₜ[L] u) : Matrix (Fin n) (Fin n) L) =
      Matrix.of (fun i₁ i₂ ↦ u.1 i₁ * v.1 i₂) := rfl

private lemma symm_isoI2_tensorToMatrixEquiv_eq {n : ℕ} (α : Module.Basis (Fin n) F L)
    (Γ : Tensor3 n F) (r : Fin n × Fin n) :
    (isoI2 α).symm (tensorToMatrixEquiv α Γ) r.1 r.2 =
      ∑ i₁ : Fin n, ∑ i₂ : Fin n, ∑ i₃ : Fin n,
        Γ i₁ i₂ i₃ • ((dualBasis α i₁) ^ (Fintype.card F ^ r.1.1) *
          (dualBasis α i₂) ^ (Fintype.card F ^ r.2.1) * α i₃) := by
  simp only [isoI2_symm_apply, Matrix.mul_apply, Matrix.transpose_apply, mooreMatrix_apply,
    tensorToMatrixEquiv_apply, Finset.sum_mul, Finset.mul_sum, Algebra.smul_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦
    Finset.sum_congr rfl fun i₃ _ ↦ ?_
  ring

/-! ### Roth's Tensor Code $\mathcal{C}(n, \mu, 3; q)$ (Subsection 3.2, lines 411–424) -/

section RothCodeSection

variable (F) in
/-- The parity-check index set $\mathcal{S}(n, \mu, 3; q) \subseteq \llbracket 0, n-1\rrbracket^2$
of pairs $(r_1, r_2)$ with $r_1 + r_2 \le \mu - 2$ for which there exists an
$\mathbb{F}_q$-$[\mu - 1, r_1 + 1, r_2 + 1]$ linear Hamming-metric code (lines 414–415). -/
noncomputable def rothParityPairs (n μ : ℕ) : Finset (Fin n × Fin n) := by
  classical
  exact Finset.univ.filter fun r : Fin n × Fin n ↦
    r.1.1 + r.2.1 + 2 ≤ μ ∧
      ∃ C : TauCeti.LinearCode F (Fin (μ - 1)),
        Module.finrank F C = r.1.1 + 1 ∧
          @Set.hammingMinDist (Fin (μ - 1)) (fun _ ↦ F) _
            (fun _ ↦ Classical.decEq F) (C : Set (Fin (μ - 1) → F)) = r.2.1 + 1

@[simp] theorem mem_rothParityPairs {n μ : ℕ} (r : Fin n × Fin n) :
    r ∈ rothParityPairs F n μ ↔
      r.1.1 + r.2.1 + 2 ≤ μ ∧
        ∃ C : TauCeti.LinearCode F (Fin (μ - 1)),
          Module.finrank F C = r.1.1 + 1 ∧
            @Set.hammingMinDist (Fin (μ - 1)) (fun _ ↦ F) _
              (fun _ ↦ Classical.decEq F) (C : Set (Fin (μ - 1) → F)) = r.2.1 + 1 := by
  classical
  simp [rothParityPairs]

variable (F) in
/-- The complement evaluation support $\mathcal{S}^{(\mathrm{Roth})}_\mu :=
\llbracket 0, n-1\rrbracket^2 \setminus \mathcal{S}(n, \mu, 3; q)$ from line 416. -/
noncomputable def rothSupport (n μ : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ \ rothParityPairs F n μ

theorem rothSupport_def (n μ : ℕ) :
    rothSupport F n μ = Finset.univ \ rothParityPairs F n μ := rfl

variable (F) in
/-- Roth's $3$-tensor code $\mathcal{C}(n, \mu, 3; q) \le (F^n)^{\otimes 3}$ defined by the
parity-check equations indexed by $\mathcal{S}(n, \mu, 3; q)$ (line 413). -/
noncomputable def rothCode {n : ℕ} (α : Module.Basis (Fin n) F L) (μ : ℕ) :
    Submodule F (Tensor3 n F) where
  carrier := {Γ : Tensor3 n F | ∀ r ∈ rothParityPairs F n μ,
    ∑ i₁ : Fin n, ∑ i₂ : Fin n, ∑ i₃ : Fin n,
      Γ i₁ i₂ i₃ • ((dualBasis α i₁) ^ (Fintype.card F ^ r.1.1) *
        (dualBasis α i₂) ^ (Fintype.card F ^ r.2.1) * α i₃) = 0}
  add_mem' {Γ₁ Γ₂} h₁ h₂ r hr := by
    have hadd : ∀ i₁ i₂ i₃ : Fin n,
        (Γ₁ + Γ₂) i₁ i₂ i₃ • ((dualBasis α i₁) ^ (Fintype.card F ^ r.1.1) *
          (dualBasis α i₂) ^ (Fintype.card F ^ r.2.1) * α i₃) =
        Γ₁ i₁ i₂ i₃ • ((dualBasis α i₁) ^ (Fintype.card F ^ r.1.1) *
          (dualBasis α i₂) ^ (Fintype.card F ^ r.2.1) * α i₃) +
        Γ₂ i₁ i₂ i₃ • ((dualBasis α i₁) ^ (Fintype.card F ^ r.1.1) *
          (dualBasis α i₂) ^ (Fintype.card F ^ r.2.1) * α i₃) := fun _ _ _ ↦ add_smul _ _ _
    simp_rw [hadd, Finset.sum_add_distrib]
    rw [h₁ r hr, h₂ r hr, add_zero]
  zero_mem' r _ := by simp
  smul_mem' c {Γ} hΓ r hr := by
    have hsm : ∀ i₁ i₂ i₃ : Fin n,
        (c • Γ) i₁ i₂ i₃ • ((dualBasis α i₁) ^ (Fintype.card F ^ r.1.1) *
          (dualBasis α i₂) ^ (Fintype.card F ^ r.2.1) * α i₃) =
        c • (Γ i₁ i₂ i₃ • ((dualBasis α i₁) ^ (Fintype.card F ^ r.1.1) *
          (dualBasis α i₂) ^ (Fintype.card F ^ r.2.1) * α i₃)) := fun _ _ _ ↦ mul_smul _ _ _
    simp_rw [hsm, ← Finset.smul_sum]
    rw [hΓ r hr, smul_zero]

@[simp, grind =] theorem mem_rothCode {n : ℕ} (α : Module.Basis (Fin n) F L) (μ : ℕ)
    (Γ : Tensor3 n F) :
    Γ ∈ rothCode F α μ ↔ ∀ r ∈ rothParityPairs F n μ,
      ∑ i₁ : Fin n, ∑ i₂ : Fin n, ∑ i₃ : Fin n,
        Γ i₁ i₂ i₃ • ((dualBasis α i₁) ^ (Fintype.card F ^ r.1.1) *
          (dualBasis α i₂) ^ (Fintype.card F ^ r.2.1) * α i₃) = 0 := Iff.rfl

/-- Characterization of Roth's code under $\mathfrak{s}_\alpha$ (lines 417–419):
$\mathfrak{s}_\alpha(\mathcal{C}(n, \mu, 3; q)) =
\mathcal{C}_\alpha(\mathcal{S}^{(\mathrm{Roth})}_\mu)$. -/
theorem mem_rothCode_iff_evalRothCode {n : ℕ} [NeZero n] (α : Module.Basis (Fin n) F L)
    (μ : ℕ) (Γ : Tensor3 n F) :
    Γ ∈ rothCode F α μ ↔
      tensorToMatrixEquiv α Γ ∈ evalRothCode α (rothSupport F n μ) := by
  rw [mem_rothCode, mem_evalRothCode_iff_symm_isoI2]
  simp only [rothSupport_def, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]
  constructor
  · intro h r₁ r₂ hr
    rw [symm_isoI2_tensorToMatrixEquiv_eq α Γ (r₁, r₂)]
    exact h (r₁, r₂) hr
  · intro h r hr
    rw [← symm_isoI2_tensorToMatrixEquiv_eq α Γ r]
    exact h r.1 r.2 hr

/-- Image identity (lines 417–419):
$\mathfrak{s}_\alpha(\mathcal{C}(n, \mu, 3; q)) =
\mathcal{C}_\alpha(\mathcal{S}^{(\mathrm{Roth})}_\mu)$ as $F$-subspaces of $L^{n \times n}$. -/
theorem map_tensorToMatrixEquiv_rothCode {n : ℕ} [NeZero n] (α : Module.Basis (Fin n) F L)
    (μ : ℕ) :
    (rothCode F α μ).map (tensorToMatrixEquiv α).toLinearMap =
      (evalRothCode α (rothSupport F n μ)).restrictScalars F := by
  ext T
  simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap]
  change (∃ x ∈ rothCode F α μ, tensorToMatrixEquiv α x = T) ↔
    T ∈ evalRothCode α (rothSupport F n μ)
  constructor
  · rintro ⟨Γ, hΓ, rfl⟩
    exact (mem_rothCode_iff_evalRothCode α μ Γ).mp hΓ
  · intro hT
    refine ⟨(tensorToMatrixEquiv α).symm T, ?_, (tensorToMatrixEquiv α).apply_symm_apply T⟩
    rw [mem_rothCode_iff_evalRothCode, (tensorToMatrixEquiv α).apply_symm_apply]
    exact hT

/-- Redundancy bound for Roth's code (line 423):
$|\mathcal{S}(n, \mu, 3; q)| \le \binom{\mu}{2}$. -/
theorem card_rothParityPairs_le (n μ : ℕ) :
    (rothParityPairs F n μ).card ≤ μ.choose 2 := by
  classical
  let φ : Fin n × Fin n → Finset ℕ := fun r ↦ {r.1.1, r.1.1 + r.2.1 + 1}
  have hcard : μ.choose 2 = ((Finset.range μ).powersetCard 2).card := by
    rw [Finset.card_powersetCard, Finset.card_range]
  rw [hcard]
  refine Finset.card_le_card_of_injOn φ ?_ ?_
  · intro r hr
    have hrsum : r.1.1 + r.2.1 + 2 ≤ μ := ((mem_rothParityPairs r).mp (Finset.mem_coe.mp hr)).1
    rw [Finset.mem_coe, Finset.mem_powersetCard]
    refine ⟨?_, Finset.card_pair (by omega)⟩
    intro x hx
    simp only [φ, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
  · intro a _ b _ hab
    dsimp only [φ] at hab
    have h1a : a.1.1 ∈ ({b.1.1, b.1.1 + b.2.1 + 1} : Finset ℕ) :=
      hab ▸ Finset.mem_insert_self a.1.1 _
    have h1b : b.1.1 ∈ ({a.1.1, a.1.1 + a.2.1 + 1} : Finset ℕ) :=
      hab.symm ▸ Finset.mem_insert_self b.1.1 _
    have hf : a.1.1 = b.1.1 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1a h1b
      omega
    have h2a : a.1.1 + a.2.1 + 1 ∈ ({b.1.1, b.1.1 + b.2.1 + 1} : Finset ℕ) :=
      hab ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp only [Finset.mem_insert, Finset.mem_singleton] at h2a
    have hs : a.2.1 = b.2.1 := by omega
    exact Prod.ext (Fin.ext hf) (Fin.ext hs)

/-- $\mathbb{F}_q$-dimension of Roth's code $\mathcal{C}(n, \mu, 3; q)$ (line 423):
$\dim_{\mathbb{F}_q} \mathcal{C}(n, \mu, 3; q) = n |\mathcal{S}^{(\mathrm{Roth})}_\mu|$. -/
theorem finrank_rothCode {n : ℕ} [NeZero n] (α : Module.Basis (Fin n) F L) (μ : ℕ) :
    Module.finrank F (rothCode F α μ) = n * (rothSupport F n μ).card := by
  have : FiniteDimensional F L := Module.Finite.of_basis α
  have hfinL : Module.finrank F L = n := by
    rw [Module.finrank_eq_card_basis α, Fintype.card_fin]
  let e : rothCode F α μ ≃ₗ[F] evalRothCode α (rothSupport F n μ) :=
    { toFun := fun ⟨Γ, hΓ⟩ ↦
        ⟨tensorToMatrixEquiv α Γ, (mem_rothCode_iff_evalRothCode α μ Γ).mp hΓ⟩
      invFun := fun ⟨T, hT⟩ ↦
        ⟨(tensorToMatrixEquiv α).symm T,
          (mem_rothCode_iff_evalRothCode α μ _).mpr (by simpa using hT)⟩
      left_inv := fun ⟨Γ, _⟩ ↦ Subtype.ext ((tensorToMatrixEquiv α).symm_apply_apply Γ)
      right_inv := fun ⟨T, _⟩ ↦ Subtype.ext ((tensorToMatrixEquiv α).apply_symm_apply T)
      map_add' := fun ⟨Γ₁, _⟩ ⟨Γ₂, _⟩ ↦ Subtype.ext (map_add (tensorToMatrixEquiv α) Γ₁ Γ₂)
      map_smul' := fun c ⟨Γ, _⟩ ↦ Subtype.ext (map_smul (tensorToMatrixEquiv α) c Γ) }
  have hmul := Module.finrank_mul_finrank F L (evalRothCode α (rothSupport F n μ))
  rw [e.finrank_eq, ← hmul, hfinL, finrank_evalRothCode α (rothSupport F n μ)]

/-- $\mathbb{F}_q$-redundancy and dimension bounds for Roth's code $\mathcal{C}(n, \mu, 3; q)$
(line 423): $n |\mathcal{S}(n, \mu, 3; q)| \le n \binom{\mu}{2}$ and
$\dim_{\mathbb{F}_q} \mathcal{C}(n, \mu, 3; q) \ge n^3 - n \binom{\mu}{2}$. -/
theorem finrank_rothCode_ge {n : ℕ} [NeZero n] (α : Module.Basis (Fin n) F L) (μ : ℕ) :
    n * (rothParityPairs F n μ).card ≤ n * μ.choose 2 ∧
      n ^ 3 - n * μ.choose 2 ≤ Module.finrank F (rothCode F α μ) := by
  have hred : n * (rothParityPairs F n μ).card ≤ n * μ.choose 2 :=
    Nat.mul_le_mul_left n (card_rothParityPairs_le n μ)
  have hsum : (rothSupport F n μ).card + (rothParityPairs F n μ).card = n * n := by
    have h := Finset.card_sdiff_add_card_inter
      (Finset.univ : Finset (Fin n × Fin n)) (rothParityPairs F n μ)
    rw [Finset.univ_inter, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at h
    exact h
  have htot : n * (rothSupport F n μ).card + n * (rothParityPairs F n μ).card = n ^ 3 := by
    calc n * (rothSupport F n μ).card + n * (rothParityPairs F n μ).card
        = n * ((rothSupport F n μ).card + (rothParityPairs F n μ).card) := by ring
      _ = n * (n * n) := by rw [hsum]
      _ = n ^ 3 := by ring
  refine ⟨hred, ?_⟩
  rw [finrank_rothCode α μ]
  omega

end RothCodeSection

/-! ### Matrix Dual Code, Outer-Product Basis, Monotonicity, and Shifts -/

variable (L) in
/-- **Definition 3.11**: The dual code
$\mathcal{C}^\perp :=
\{X \in L^{n \times n} \mid \forall Y \in \mathcal{C},\; \mathrm{tr}(X Y^\top) = 0\}$
of a matrix code $\mathcal{C} \le L^{n \times n}$. -/
def matrixDualCode {n : ℕ} (C : Submodule L (Matrix (Fin n) (Fin n) L)) :
    Submodule L (Matrix (Fin n) (Fin n) L) where
  carrier := {X : Matrix (Fin n) (Fin n) L | ∀ Y ∈ C, Matrix.trace (X * Yᵀ) = 0}
  add_mem' {X₁ X₂} h₁ h₂ Y hY := by
    rw [Matrix.add_mul, Matrix.trace_add, h₁ Y hY, h₂ Y hY, add_zero]
  zero_mem' Y _ := by simp
  smul_mem' c {X} hX Y hY := by
    rw [Matrix.smul_mul, Matrix.trace_smul, hX Y hY, smul_zero]

theorem matrixDualCode_def {n : ℕ} (C : Submodule L (Matrix (Fin n) (Fin n) L)) :
    matrixDualCode L C =
      { carrier := {X : Matrix (Fin n) (Fin n) L | ∀ Y ∈ C, Matrix.trace (X * Yᵀ) = 0}
        add_mem' := (matrixDualCode L C).add_mem'
        zero_mem' := (matrixDualCode L C).zero_mem'
        smul_mem' := (matrixDualCode L C).smul_mem' } := rfl

@[simp, grind =] lemma mem_matrixDualCode {n : ℕ} (C : Submodule L (Matrix (Fin n) (Fin n) L))
    (X : Matrix (Fin n) (Fin n) L) :
    X ∈ matrixDualCode L C ↔ ∀ Y ∈ C, Matrix.trace (X * Yᵀ) = 0 := Iff.rfl

/-- Fact 1 (line 518): For an $F$-basis $\alpha$ of $L$, the matrices
$M_r = \alpha^{q^{r_1}} \otimes \alpha^{q^{r_2}}$ with
$(M_r)_{i_1, i_2} = \alpha_{i_1}^{q^{r_1}} \alpha_{i_2}^{q^{r_2}}$ form an $L$-basis of
$L^{n \times n}$, obtained as the image of `quotBasis L n` under `quotEvalEquiv α`. -/
noncomputable def mooreOuterBasis {n : ℕ} [NeZero n] (α : Module.Basis (Fin n) F L) :
    Module.Basis (Fin n × Fin n) L (Matrix (Fin n) (Fin n) L) :=
  (quotBasis L n).map (quotEvalEquiv α)

@[simp, grind =] theorem mooreOuterBasis_apply {n : ℕ} [NeZero n]
    (α : Module.Basis (Fin n) F L) (r : Fin n × Fin n) (i₁ i₂ : Fin n) :
    mooreOuterBasis α r i₁ i₂ =
      α i₁ ^ (Fintype.card F ^ r.1.1) * α i₂ ^ (Fintype.card F ^ r.2.1) := by
  simp only [mooreOuterBasis, Module.Basis.map_apply, quotBasis_apply, quotEvalEquiv_mk_apply,
    evalBilinear_single, one_mul]

/-- Parity-check characterization of $\mathfrak{s}_\alpha^{-1}(\mathcal{C}_\alpha(\mathcal{S}))$:
a $3$-tensor $\Gamma \in (F^n)^{\otimes 3}$ maps into $\mathcal{C}_\alpha(\mathcal{S})$ iff
$\sum_{i_1, i_2, i_3} \Gamma(i_1, i_2, i_3) (\alpha^\perp_{i_1})^{q^{r_1}}
(\alpha^\perp_{i_2})^{q^{r_2}} \alpha_{i_3} = 0$ for every
$r \in \llbracket 0, n-1\rrbracket^2 \setminus \mathcal{S}$. -/
theorem mem_associatedTensorCode_evalRothCode_iff {n : ℕ} [NeZero n]
    (α : Module.Basis (Fin n) F L) (S : Finset (Fin n × Fin n)) (Γ : Tensor3 n F) :
    Γ ∈ associatedTensorCode α ((evalRothCode α S).restrictScalars F) ↔
      ∀ r : Fin n × Fin n, r ∉ S →
        ∑ i₁ : Fin n, ∑ i₂ : Fin n, ∑ i₃ : Fin n,
          Γ i₁ i₂ i₃ • ((dualBasis α i₁) ^ (Fintype.card F ^ r.1.1) *
            (dualBasis α i₂) ^ (Fintype.card F ^ r.2.1) * α i₃) = 0 := by
  rw [mem_associatedTensorCode]
  change tensorToMatrixEquiv α Γ ∈ evalRothCode α S ↔ _
  rw [mem_evalRothCode_iff_symm_isoI2]
  constructor
  · intro h r hr
    rw [← symm_isoI2_tensorToMatrixEquiv_eq α Γ r]
    exact h r.1 r.2 hr
  · intro h r₁ r₂ hr
    rw [symm_isoI2_tensorToMatrixEquiv_eq α Γ (r₁, r₂)]
    exact h (r₁, r₂) hr

private lemma trace_isoI2_mul_transpose_isoI2_dualBasis {n : ℕ}
    (α : Module.Basis (Fin n) F L) (K₁ K₂ : Matrix (Fin n) (Fin n) L) :
    Matrix.trace (isoI2 (dualBasis α) K₁ * (isoI2 α K₂)ᵀ) =
      Matrix.trace (K₁ * K₂ᵀ) := by
  have h1 : mooreMatrix F α * (mooreMatrix F (dualBasis α))ᵀ = 1 :=
    mooreMatrix_mul_transpose_dualBasis α
  have h2 : mooreMatrix F (dualBasis α) * (mooreMatrix F α)ᵀ = 1 :=
    mul_eq_one_comm.mpr (transpose_mooreMatrix_mul_dualBasis α)
  calc Matrix.trace (isoI2 (dualBasis α) K₁ * (isoI2 α K₂)ᵀ)
      = Matrix.trace
          (((mooreMatrix F (dualBasis α))ᵀ * K₁ *
            (mooreMatrix F (dualBasis α) * (mooreMatrix F α)ᵀ) * K₂ᵀ) *
            mooreMatrix F α) := by
        simp only [isoI2_apply, Matrix.transpose_mul, Matrix.transpose_transpose,
          Matrix.mul_assoc]
    _ = Matrix.trace
          (mooreMatrix F α *
            ((mooreMatrix F (dualBasis α))ᵀ * K₁ *
              (mooreMatrix F (dualBasis α) * (mooreMatrix F α)ᵀ) * K₂ᵀ)) :=
        Matrix.trace_mul_comm _ _
    _ = Matrix.trace
          ((mooreMatrix F α * (mooreMatrix F (dualBasis α))ᵀ) * K₁ *
            (mooreMatrix F (dualBasis α) * (mooreMatrix F α)ᵀ) * K₂ᵀ) := by
        simp only [Matrix.mul_assoc]
    _ = Matrix.trace (K₁ * K₂ᵀ) := by
        rw [h1, h2, Matrix.one_mul, Matrix.mul_one]

/-- **Proposition 3.12**: The dual code of an evaluation Roth-tensor code is the evaluation
Roth-tensor code of the complement support evaluated at the dual basis:
$$\mathcal{C}_\alpha(\mathcal{S})^\perp =
\mathcal{C}_{\alpha^\perp}(\llbracket 0, n-1\rrbracket^2 \setminus \mathcal{S}).$$ -/
theorem matrixDualCode_evalRothCode {n : ℕ} [NeZero n]
    (α : Module.Basis (Fin n) F L) (S : Finset (Fin n × Fin n)) :
    matrixDualCode L (evalRothCode α S) =
      evalRothCode (dualBasis α) (Finset.univ \ S) := by
  ext X
  rw [mem_matrixDualCode, evalRothCode_eq_map_isoI2 (dualBasis α)]
  obtain ⟨K₁, rfl⟩ := (isoI2 (dualBasis α)).surjective X
  simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap,
    (isoI2 (dualBasis α)).injective.eq_iff, exists_eq_right, mem_supportedMatrixSubmodule,
    Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]
  constructor
  · intro h i₁ i₂ hiS
    have hE : isoI2 α (Matrix.single i₁ i₂ 1) ∈ evalRothCode α S := by
      rw [evalRothCode_eq_map_isoI2, Submodule.mem_map]
      refine ⟨Matrix.single i₁ i₂ 1, ?_, rfl⟩
      intro j₁ j₂ hj
      rw [Matrix.single_apply]
      split_ifs with hEq
      · rcases hEq with ⟨rfl, rfl⟩
        exact (hj hiS).elim
      · rfl
    have htr := h (isoI2 α (Matrix.single i₁ i₂ 1)) hE
    rw [trace_isoI2_mul_transpose_isoI2_dualBasis] at htr
    have hval : Matrix.trace (K₁ * (Matrix.single i₁ i₂ (1 : L))ᵀ) = K₁ i₁ i₂ := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.single]
      rw [Finset.sum_eq_single i₁]
      · rw [Finset.sum_eq_single i₂]
        · simp
        · intro y _ hy; simp [hy.symm]
        · intro h0; exact (h0 (Finset.mem_univ i₂)).elim
      · intro x _ hx
        refine Finset.sum_eq_zero fun y _ ↦ ?_
        simp [hx.symm]
      · intro h0; exact (h0 (Finset.mem_univ i₁)).elim
    rwa [hval] at htr
  · intro hK₁ Y hY
    rw [evalRothCode_eq_map_isoI2, Submodule.mem_map] at hY
    obtain ⟨K₂, hK₂, rfl⟩ := hY
    change Matrix.trace (isoI2 (dualBasis α) K₁ * (isoI2 α K₂)ᵀ) = 0
    rw [trace_isoI2_mul_transpose_isoI2_dualBasis]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
    refine Finset.sum_eq_zero fun i₁ _ ↦ Finset.sum_eq_zero fun i₂ _ ↦ ?_
    by_cases hi : (i₁, i₂) ∈ S
    · rw [hK₁ i₁ i₂ hi, zero_mul]
    · rw [hK₂ i₁ i₂ hi, mul_zero]

/-- Explicit trace parity-check characterization of $\mathcal{C}_\alpha(\mathcal{S})^\perp$:
$X \in \mathcal{C}_\alpha(\mathcal{S})^\perp$ iff
$\forall r \in \mathcal{S},\; \mathrm{tr}(X M_r^\top) = 0$. -/
theorem mem_matrixDualCode_evalRothCode_iff_trace {n : ℕ} [NeZero n]
    (α : Module.Basis (Fin n) F L) (S : Finset (Fin n × Fin n))
    (X : Matrix (Fin n) (Fin n) L) :
    X ∈ matrixDualCode L (evalRothCode α S) ↔
      ∀ r ∈ S, Matrix.trace (X * (mooreOuterBasis α r)ᵀ) = 0 := by
  constructor
  · intro hX r hr
    refine (mem_matrixDualCode _ X).mp hX _ ?_
    rw [evalRothCode_def, Submodule.mem_map]
    refine ⟨quotBasis L n r, ?_, ?_⟩
    · rw [polyRothCode_def]
      exact Submodule.subset_span ⟨r, hr, rfl⟩
    · rfl
  · intro h X' hX'
    rw [evalRothCode_def, Submodule.mem_map] at hX'
    rcases hX' with ⟨q, hq, rfl⟩
    rw [polyRothCode_def] at hq
    induction hq using Submodule.span_induction with
    | mem _ hmem =>
      rcases hmem with ⟨r, hr, rfl⟩
      exact h r hr
    | zero => simp
    | add _ _ _ _ h1 h2 =>
      rw [map_add, Matrix.transpose_add, Matrix.mul_add, Matrix.trace_add, h1, h2, add_zero]
    | smul c _ _ h1 =>
      rw [map_smul, Matrix.transpose_smul, Matrix.mul_smul, Matrix.trace_smul, h1, smul_zero]

/-- **Remark 3.13**: $\mathcal{C}_\alpha(\mathcal{S})^\perp$ and
$\mathcal{C}_\alpha(\llbracket 0, n-1\rrbracket^2 \setminus \mathcal{S})$ are equivalent as
$L$-linear matrix codes: there exist $P, Q \in \mathrm{GL}_n(L)$ such that
$\mathcal{C}_\alpha(\mathcal{S})^\perp =
P\,\mathcal{C}_\alpha(\llbracket 0, n-1\rrbracket^2 \setminus \mathcal{S})\,Q$. -/
theorem matrixDualCode_evalRothCode_equiv {n : ℕ} [NeZero n]
    (α : Module.Basis (Fin n) F L) (S : Finset (Fin n × Fin n)) :
    ∃ P Q : Matrix.GeneralLinearGroup (Fin n) L,
      (matrixDualCode L (evalRothCode α S) : Set (Matrix (Fin n) (Fin n) L)) =
        (fun C ↦ P.1 * C * Q.1) ''
          (evalRothCode α (Finset.univ \ S) : Set (Matrix (Fin n) (Fin n) L)) := by
  have h1 : mooreMatrix F α * (mooreMatrix F (dualBasis α))ᵀ = 1 :=
    mooreMatrix_mul_transpose_dualBasis α
  have h2 : mooreMatrix F (dualBasis α) * (mooreMatrix F α)ᵀ = 1 :=
    mul_eq_one_comm.mpr (transpose_mooreMatrix_mul_dualBasis α)
  have h1t : mooreMatrix F (dualBasis α) * (mooreMatrix F α)ᵀ = 1 := h2
  have h2t : (mooreMatrix F (dualBasis α))ᵀ * mooreMatrix F α = 1 :=
    transpose_dualBasis_mul_mooreMatrix α
  let Mα : Matrix.GeneralLinearGroup (Fin n) L :=
    { val := mooreMatrix F α
      inv := (mooreMatrix F (dualBasis α))ᵀ
      val_inv := h1
      inv_val := h2t }
  let Mαt : Matrix.GeneralLinearGroup (Fin n) L :=
    { val := (mooreMatrix F α)ᵀ
      inv := mooreMatrix F (dualBasis α)
      val_inv := transpose_mooreMatrix_mul_dualBasis α
      inv_val := h1t }
  let Mdual : Matrix.GeneralLinearGroup (Fin n) L :=
    { val := mooreMatrix F (dualBasis α)
      inv := (mooreMatrix F α)ᵀ
      val_inv := h1t
      inv_val := transpose_mooreMatrix_mul_dualBasis α }
  let Mdualt : Matrix.GeneralLinearGroup (Fin n) L :=
    { val := (mooreMatrix F (dualBasis α))ᵀ
      inv := mooreMatrix F α
      val_inv := h2t
      inv_val := h1 }
  refine ⟨Mdualt * Mαt⁻¹, Mα⁻¹ * Mdual, ?_⟩
  ext X
  rw [SetLike.mem_coe, matrixDualCode_evalRothCode α S,
    evalRothCode_eq_map_isoI2 (dualBasis α), evalRothCode_eq_map_isoI2 α (Finset.univ \ S),
    Set.mem_image]
  simp only [SetLike.mem_coe, Submodule.mem_map, LinearEquiv.coe_toLinearMap]
  constructor
  · rintro ⟨K, hK, rfl⟩
    refine ⟨isoI2 α K, ⟨K, hK, rfl⟩, ?_⟩
    change ((mooreMatrix F (dualBasis α))ᵀ * mooreMatrix F (dualBasis α)) *
      ((mooreMatrix F α)ᵀ * K * mooreMatrix F α) *
      ((mooreMatrix F (dualBasis α))ᵀ * mooreMatrix F (dualBasis α)) =
      (mooreMatrix F (dualBasis α))ᵀ * K * mooreMatrix F (dualBasis α)
    calc ((mooreMatrix F (dualBasis α))ᵀ * mooreMatrix F (dualBasis α)) *
          ((mooreMatrix F α)ᵀ * K * mooreMatrix F α) *
          ((mooreMatrix F (dualBasis α))ᵀ * mooreMatrix F (dualBasis α))
        = (mooreMatrix F (dualBasis α))ᵀ *
            (mooreMatrix F (dualBasis α) * (mooreMatrix F α)ᵀ) * K *
            (mooreMatrix F α * (mooreMatrix F (dualBasis α))ᵀ) *
            mooreMatrix F (dualBasis α) := by simp only [Matrix.mul_assoc]
      _ = (mooreMatrix F (dualBasis α))ᵀ * K * mooreMatrix F (dualBasis α) := by
          simp only [h1t, h1, Matrix.mul_one]
  · rintro ⟨_, ⟨K, hK, rfl⟩, rfl⟩
    refine ⟨K, hK, ?_⟩
    symm
    change ((mooreMatrix F (dualBasis α))ᵀ * mooreMatrix F (dualBasis α)) *
      ((mooreMatrix F α)ᵀ * K * mooreMatrix F α) *
      ((mooreMatrix F (dualBasis α))ᵀ * mooreMatrix F (dualBasis α)) =
      (mooreMatrix F (dualBasis α))ᵀ * K * mooreMatrix F (dualBasis α)
    calc ((mooreMatrix F (dualBasis α))ᵀ * mooreMatrix F (dualBasis α)) *
          ((mooreMatrix F α)ᵀ * K * mooreMatrix F α) *
          ((mooreMatrix F (dualBasis α))ᵀ * mooreMatrix F (dualBasis α))
        = (mooreMatrix F (dualBasis α))ᵀ *
            (mooreMatrix F (dualBasis α) * (mooreMatrix F α)ᵀ) * K *
            (mooreMatrix F α * (mooreMatrix F (dualBasis α))ᵀ) *
            mooreMatrix F (dualBasis α) := by simp only [Matrix.mul_assoc]
      _ = (mooreMatrix F (dualBasis α))ᵀ * K * mooreMatrix F (dualBasis α) := by
          simp only [h1t, h1, Matrix.mul_one]

/-- **Lemma 3.14**: If $\mathcal{S} \subseteq \mathcal{S}' \subseteq \llbracket 0, n-1\rrbracket^2$,
then $\mathcal{C}(\mathcal{S}) \le \mathcal{C}(\mathcal{S}')$ and
$\mathcal{C}_\alpha(\mathcal{S}) \le \mathcal{C}_\alpha(\mathcal{S}')$. -/
theorem polyRothCode_mono {n : ℕ} [NeZero n] {S S' : Finset (Fin n × Fin n)} (h : S ⊆ S') :
    polyRothCode L S ≤ polyRothCode L S' :=
  Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr h))

/-- **Lemma 3.14**: Monotonicity of $\mathcal{C}_\alpha(\mathcal{S})$ with respect to
$\mathcal{S}$. -/
theorem evalRothCode_mono {n : ℕ} [NeZero n] (α : Module.Basis (Fin n) F L)
    {S S' : Finset (Fin n × Fin n)} (h : S ⊆ S') :
    evalRothCode α S ≤ evalRothCode α S' :=
  Submodule.map_mono (polyRothCode_mono h)

/-- Cyclic modular translation of a support set $\mathcal{S} \subseteq \mathrm{Fin}\ n \times
\mathrm{Fin}\ n$ by $(r_1, r_2) \in \mathbb{Z}^2$ (Proposition 3.15). -/
def modShiftSupport {n : ℕ} [NeZero n] (S : Finset (Fin n × Fin n)) (r₁ r₂ : ℤ) :
    Finset (Fin n × Fin n) :=
  S.image fun s ↦
    (⟨(((s.1.1 : ℤ) + r₁) % (n : ℤ)).toNat,
        (Int.toNat_lt (Int.emod_nonneg _ (Nat.cast_ne_zero.mpr (NeZero.ne n)))).mpr
          (Int.emod_lt_of_pos _ (Int.natCast_pos.mpr (NeZero.pos n)))⟩,
     ⟨(((s.2.1 : ℤ) + r₂) % (n : ℤ)).toNat,
        (Int.toNat_lt (Int.emod_nonneg _ (Nat.cast_ne_zero.mpr (NeZero.ne n)))).mpr
          (Int.emod_lt_of_pos _ (Int.natCast_pos.mpr (NeZero.pos n)))⟩)

theorem modShiftSupport_def {n : ℕ} [NeZero n] (S : Finset (Fin n × Fin n)) (r₁ r₂ : ℤ) :
    modShiftSupport S r₁ r₂ = S.image (fun s ↦
      (⟨(((s.1.1 : ℤ) + r₁) % (n : ℤ)).toNat,
          (Int.toNat_lt (Int.emod_nonneg _ (Nat.cast_ne_zero.mpr (NeZero.ne n)))).mpr
            (Int.emod_lt_of_pos _ (Int.natCast_pos.mpr (NeZero.pos n)))⟩,
       ⟨(((s.2.1 : ℤ) + r₂) % (n : ℤ)).toNat,
          (Int.toNat_lt (Int.emod_nonneg _ (Nat.cast_ne_zero.mpr (NeZero.ne n)))).mpr
            (Int.emod_lt_of_pos _ (Int.natCast_pos.mpr (NeZero.pos n)))⟩)) := rfl

private lemma emod_toNat_eq_add_mod {n : ℕ} [NeZero n] (s : Fin n) (r : ℤ) :
    (((s.1 : ℤ) + r) % (n : ℤ)).toNat = (s.1 + (r % (n : ℤ)).toNat) % n := by
  have hn : (0 : ℤ) < (n : ℤ) := Int.natCast_pos.mpr (NeZero.pos n)
  have hr_nonneg : 0 ≤ r % (n : ℤ) := Int.emod_nonneg _ (ne_of_gt hn)
  have hs_nonneg : 0 ≤ ((s.1 : ℤ) + r) % (n : ℤ) := Int.emod_nonneg _ (ne_of_gt hn)
  have hmod_eq : ((s.1 : ℤ) + r) % (n : ℤ) = ((s.1 + (r % (n : ℤ)).toNat : ℕ) : ℤ) % (n : ℤ) := by
    conv_lhs => rw [Int.add_emod]
    conv_rhs => rw [Nat.cast_add, Int.toNat_of_nonneg hr_nonneg, Int.add_emod, Int.emod_emod]
  apply Int.ofNat.inj
  simp only [Int.ofNat_eq_natCast]
  rw [Int.toNat_of_nonneg hs_nonneg, hmod_eq, ← Int.natCast_emod]

@[simp] theorem mem_modShiftSupport {n : ℕ} [NeZero n] (S : Finset (Fin n × Fin n))
    (r₁ r₂ : ℤ) (p : Fin n × Fin n) :
    p ∈ modShiftSupport S r₁ r₂ ↔
      ∃ s ∈ S,
        (⟨(s.1.1 + (r₁ % (n : ℤ)).toNat) % n, Nat.mod_lt _ (NeZero.pos n)⟩,
         ⟨(s.2.1 + (r₂ % (n : ℤ)).toNat) % n, Nat.mod_lt _ (NeZero.pos n)⟩) = p := by
  simp only [modShiftSupport_def, Finset.mem_image]
  constructor <;> rintro ⟨s, hs, hEq⟩ <;> refine ⟨s, hs, ?_⟩
  · ext
    · dsimp only; rw [← emod_toNat_eq_add_mod s.1 r₁]
      exact congrArg Fin.val (Prod.ext_iff.mp hEq).1
    · dsimp only; rw [← emod_toNat_eq_add_mod s.2 r₂]
      exact congrArg Fin.val (Prod.ext_iff.mp hEq).2
  · ext
    · dsimp only; rw [emod_toNat_eq_add_mod s.1 r₁]
      exact congrArg Fin.val (Prod.ext_iff.mp hEq).1
    · dsimp only; rw [emod_toNat_eq_add_mod s.2 r₂]
      exact congrArg Fin.val (Prod.ext_iff.mp hEq).2

/-- **Proposition 3.15**: For any integer shift
$(r_1, r_2) \in \mathbb{Z}^2$ and
$\mathcal{S}' = \{((s_1 + r_1) \bmod n, (s_2 + r_2) \bmod n) \mid (s_1, s_2) \in \mathcal{S}\}$,
there exist invertible matrices $L_{\mathrm{mat}}, R_{\mathrm{mat}} \in \mathrm{GL}_n(F)$ over the
base field $F$ such that
$$L_{\mathrm{mat}} \mathcal{C}_\alpha(\mathcal{S}) R_{\mathrm{mat}} =
\mathcal{C}_\alpha(\mathcal{S}').$$ -/
theorem evalRothCode_modShift {n : ℕ} [NeZero n]
    (α : Module.Basis (Fin n) F L) (S : Finset (Fin n × Fin n)) (r₁ r₂ : ℤ) :
    ∃ Lmat Rmat : Matrix.GeneralLinearGroup (Fin n) F,
      (evalRothCode α (modShiftSupport S r₁ r₂) : Set (Matrix (Fin n) (Fin n) L)) =
        (fun C ↦ (Lmat.1.map (algebraMap F L)) * C * (Rmat.1.map (algebraMap F L))) ''
          (evalRothCode α S : Set (Matrix (Fin n) (Fin n) L)) := by
  have : FiniteDimensional F L := Module.Finite.of_basis α
  let r₁' : ℕ := (r₁ % (n : ℤ)).toNat
  let r₂' : ℕ := (r₂ % (n : ℤ)).toNat
  let σ₁ : L ≃ₗ[F] L := ((frobEquiv (F := F) : L ≃ₐ[F] L) ^ r₁').toLinearEquiv
  let σ₂ : L ≃ₗ[F] L := ((frobEquiv (F := F) : L ≃ₐ[F] L) ^ r₂').toLinearEquiv
  let A : Matrix.GeneralLinearGroup (Fin n) F :=
    { val := LinearMap.toMatrix α α σ₁.toLinearMap
      inv := LinearMap.toMatrix α α σ₁.symm.toLinearMap
      val_inv := by
        rw [← LinearMap.toMatrix_comp, LinearEquiv.comp_coe,
          LinearEquiv.symm_trans_self, LinearEquiv.refl_toLinearMap, LinearMap.toMatrix_id]
      inv_val := by
        rw [← LinearMap.toMatrix_comp, LinearEquiv.comp_coe,
          LinearEquiv.self_trans_symm, LinearEquiv.refl_toLinearMap, LinearMap.toMatrix_id] }
  let B : Matrix.GeneralLinearGroup (Fin n) F :=
    { val := LinearMap.toMatrix α α σ₂.toLinearMap
      inv := LinearMap.toMatrix α α σ₂.symm.toLinearMap
      val_inv := by
        rw [← LinearMap.toMatrix_comp, LinearEquiv.comp_coe,
          LinearEquiv.symm_trans_self, LinearEquiv.refl_toLinearMap, LinearMap.toMatrix_id]
      inv_val := by
        rw [← LinearMap.toMatrix_comp, LinearEquiv.comp_coe,
          LinearEquiv.self_trans_symm, LinearEquiv.refl_toLinearMap, LinearMap.toMatrix_id] }
  have hA_apply : ∀ j : Fin n,
      α j ^ (Fintype.card F ^ r₁') =
        ∑ i : Fin n, algebraMap F L (A.val i j) * α i := by
    intro j
    have h := (α.sum_repr (σ₁ (α j))).symm
    simpa [A, σ₁, LinearMap.toMatrix_apply, frobEquiv_pow_apply, Algebra.smul_def] using h
  have hB_apply : ∀ j : Fin n,
      α j ^ (Fintype.card F ^ r₂') =
        ∑ i : Fin n, algebraMap F L (B.val i j) * α i := by
    intro j
    have h := (α.sum_repr (σ₂ (α j))).symm
    simpa [B, σ₂, LinearMap.toMatrix_apply, frobEquiv_pow_apply, Algebra.smul_def] using h
  have hsum_frob : ∀ (k : ℕ) (f : Fin n → L),
      (∑ i : Fin n, f i) ^ (Fintype.card F ^ k) =
        ∑ i : Fin n, (f i) ^ (Fintype.card F ^ k) := fun k f ↦ by
    have h := map_sum (FiniteField.frobeniusAlgHom F L ^ k) f Finset.univ
    simpa only [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate] using h
  have halg_frob : ∀ (k : ℕ) (c : F),
      (algebraMap F L c) ^ (Fintype.card F ^ k) = algebraMap F L c := fun k c ↦ by
    have h := (FiniteField.frobeniusAlgHom F L ^ k).commutes c
    simpa only [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate] using h
  have hMooreA : ∀ (s₁ : Fin n) (j : Fin n),
      α j ^ (Fintype.card F ^ ((s₁.val + r₁') % n)) =
        ∑ i : Fin n, α i ^ (Fintype.card F ^ s₁.val) * algebraMap F L (A.val i j) := by
    intro s₁ j
    rw [← pow_card_pow_mod_eq α (α j) (s₁.val + r₁'), add_comm s₁.val r₁', pow_add, pow_mul,
      hA_apply j, hsum_frob]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_pow, halg_frob, mul_comm]
  have hMooreB : ∀ (s₂ : Fin n) (j : Fin n),
      α j ^ (Fintype.card F ^ ((s₂.val + r₂') % n)) =
        ∑ i : Fin n, α i ^ (Fintype.card F ^ s₂.val) * algebraMap F L (B.val i j) := by
    intro s₂ j
    rw [← pow_card_pow_mod_eq α (α j) (s₂.val + r₂'), add_comm s₂.val r₂', pow_add, pow_mul,
      hB_apply j, hsum_frob]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_pow, halg_frob, mul_comm]
  let e1 : Fin n ≃ Fin n :=
    Equiv.ofBijective (fun s₁ : Fin n ↦ ⟨(s₁.val + r₁') % n, Nat.mod_lt _ (NeZero.pos n)⟩)
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a b h ↦ by
        have hmod : (a.val + r₁') % n = (b.val + r₁') % n := congrArg Fin.val h
        have hcong : a.val ≡ b.val [MOD n] := Nat.ModEq.add_right_cancel' r₁' hmod
        exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt hcong a.isLt b.isLt), rfl⟩)
  let e2 : Fin n ≃ Fin n :=
    Equiv.ofBijective (fun s₂ : Fin n ↦ ⟨(s₂.val + r₂') % n, Nat.mod_lt _ (NeZero.pos n)⟩)
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a b h ↦ by
        have hmod : (a.val + r₂') % n = (b.val + r₂') % n := congrArg Fin.val h
        have hcong : a.val ≡ b.val [MOD n] := Nat.ModEq.add_right_cancel' r₂' hmod
        exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt hcong a.isLt b.isLt), rfl⟩)
  let At : Matrix.GeneralLinearGroup (Fin n) F :=
    { val := (A.val)ᵀ
      inv := (A.inv)ᵀ
      val_inv := by rw [← Matrix.transpose_mul, A.inv_val, Matrix.transpose_one]
      inv_val := by rw [← Matrix.transpose_mul, A.val_inv, Matrix.transpose_one] }
  refine ⟨At, B, ?_⟩
  ext C
  simp only [SetLike.mem_coe, evalRothCode_eq_map_isoI2, Submodule.mem_map,
    LinearEquiv.coe_toLinearMap, Set.mem_image]
  constructor
  · rintro ⟨K', hK', rfl⟩
    let K : Matrix (Fin n) (Fin n) L := Matrix.of fun s₁ s₂ ↦ K' (e1 s₁) (e2 s₂)
    have hK_mem : K ∈ supportedMatrixSubmodule L S := by
      intro s₁ s₂ hs
      change K' (e1 s₁) (e2 s₂) = 0
      apply hK'
      rw [mem_modShiftSupport]
      rintro ⟨⟨a, b⟩, hab, hEq⟩
      have ha : a = s₁ := e1.injective (Prod.ext_iff.mp hEq).1
      have hb : b = s₂ := e2.injective (Prod.ext_iff.mp hEq).2
      subst ha hb
      exact hs hab
    refine ⟨isoI2 α K, ⟨K, hK_mem, rfl⟩, ?_⟩
    have hM1 : (mooreMatrix F α)ᵀ * K' * mooreMatrix F α =
        ((mooreMatrix F α) * (A.val.map (algebraMap F L)))ᵀ * K *
          ((mooreMatrix F α) * (B.val.map (algebraMap F L))) := by
      ext i₁ i₂
      simp only [Matrix.mul_apply, Matrix.transpose_apply, mooreMatrix_apply, K, Matrix.of_apply,
        Matrix.map_apply]
      rw [← e2.sum_comp]
      refine Finset.sum_congr rfl fun s₂ _ ↦ ?_
      rw [← e1.sum_comp]
      have hB2 := hMooreB s₂ i₂
      change α i₂ ^ (Fintype.card F ^ (e2 s₂).val) = _ at hB2
      rw [hB2]
      congr 1
      refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
      have hA1 := hMooreA s₁ i₁
      change α i₁ ^ (Fintype.card F ^ (e1 s₁).val) = _ at hA1
      rw [hA1]
    simp only [isoI2_apply]
    rw [hM1]
    simp [At, Matrix.transpose_mul, ← Matrix.transpose_map, Matrix.mul_assoc]
  · rintro ⟨_, ⟨K, hK, rfl⟩, rfl⟩
    let K' : Matrix (Fin n) (Fin n) L := Matrix.of fun r₁' r₂' ↦ K (e1.symm r₁') (e2.symm r₂')
    have hK'_mem : K' ∈ supportedMatrixSubmodule L (modShiftSupport S r₁ r₂) := by
      intro p₁ p₂ hp
      change K (e1.symm p₁) (e2.symm p₂) = 0
      apply hK
      intro hs
      apply hp
      rw [mem_modShiftSupport]
      exact ⟨(e1.symm p₁, e2.symm p₂), hs,
        Prod.ext (e1.apply_symm_apply p₁) (e2.apply_symm_apply p₂)⟩
    refine ⟨K', hK'_mem, ?_⟩
    have hM1 : (mooreMatrix F α)ᵀ * K' * mooreMatrix F α =
        ((mooreMatrix F α) * (A.val.map (algebraMap F L)))ᵀ * K *
          ((mooreMatrix F α) * (B.val.map (algebraMap F L))) := by
      ext i₁ i₂
      simp only [Matrix.mul_apply, Matrix.transpose_apply, mooreMatrix_apply, K', Matrix.of_apply,
        Matrix.map_apply]
      rw [← e2.sum_comp]
      refine Finset.sum_congr rfl fun s₂ _ ↦ ?_
      rw [← e1.sum_comp]
      have hB2 := hMooreB s₂ i₂
      change α i₂ ^ (Fintype.card F ^ (e2 s₂).val) = _ at hB2
      rw [hB2, e2.symm_apply_apply]
      congr 1
      refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
      have hA1 := hMooreA s₁ i₁
      change α i₁ ^ (Fintype.card F ^ (e1 s₁).val) = _ at hA1
      rw [hA1, e1.symm_apply_apply]
    simp only [isoI2_apply]
    rw [hM1]
    simp [At, Matrix.transpose_mul, ← Matrix.transpose_map, Matrix.mul_assoc]

end RothTensorCodes

end Papers.arxiv_2604_16105

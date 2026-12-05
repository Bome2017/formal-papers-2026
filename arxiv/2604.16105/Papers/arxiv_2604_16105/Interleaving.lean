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

public import Papers.arxiv_2604_16105.Distances

/-!
# Interleaved Rank-Metric Codes and Roth-Tensor Isomorphisms

This module formalizes Subsection 4.5 (`\label{subsec:interleaving}`, lines 1288–1342) of
Eimear Byrne, Alain Couvreur, and Lucien François, *"Decoding Algorithms for Tensor Codes"*
(`arXiv:2604.16105v1`):

1. **Vertically and Horizontally Interleaved Codes (Equation (16))**:
   - Vertically $M$-interleaved code `vertInterleavedCode` ($\mathcal{C}_V \le K^{M \times n}$)
     whose rows lie in component codes $\mathcal{C}^{(\ell)}$, and horizontally $M$-interleaved code
     `horizInterleavedCode` ($\le K^{n \times M}$) whose columns lie in $\mathcal{C}^{(\ell)}$,
     together with dimension formulas `finrank_vertInterleavedCode` and
     `finrank_horizInterleavedCode`.

2. **Univariate Support Codes and Proposition 4.14**:
   - Univariate linearized evaluation code `evalUniSupportCode α I` supported on $I \subseteq
     \mathrm{Fin}\ n$, with dimension $|I|$ (`finrank_evalUniSupportCode`) and identification with
     `gabidulinCode` on initial intervals (`evalUniSupportCode_finIic`).
   - **Part (1)**: $\mathcal{C}_\alpha(\mathcal{S})$ embeds into the transpose of the vertically
     $n$-interleaved code for $C_1 = \mathcal{C}_\alpha(\pi_1(\mathcal{S}))$ with equality iff
     $\mathcal{S} = \pi_1(\mathcal{S}) \times \llbracket 0, n-1\rrbracket$
     (`map_transpose_evalRothCode_le_vertInterleavedCode`,
     `map_transpose_evalRothCode_eq_vertInterleavedCode_iff`).
   - **Part (2)**: $\mathcal{C}_\alpha(\mathcal{S})$ embeds into the vertically $n$-interleaved
     code for $C_2 = \mathcal{C}_\alpha(\pi_2(\mathcal{S}))$ with equality iff
     $\mathcal{S} = \llbracket 0, n-1\rrbracket \times \pi_2(\mathcal{S})$
     (`evalRothCode_le_vertInterleavedCode`, `evalRothCode_eq_vertInterleavedCode_iff`).
   - **Part (3)**: Explicit linear isomorphisms
     `evalRothCodeEquivVertInterleavedRows` ($C \mapsto M_{\mu_2+1}(\alpha^\perp) C^\top$) and
     `evalRothCodeEquivVertInterleavedCols` ($C \mapsto M_{\mu_1+1}(\alpha^\perp) C$) for
     $\mathcal{S} = \llbracket 0, \mu_1\rrbracket \times \llbracket 0, \mu_2\rrbracket$.
   - **Part (4)**: Monomorphism `horizInterleavePsi` ($C \mapsto [C[1,:],\dots,C[n,:],
     C[:,1],\dots,C[:,n]]$) embedding $\mathcal{C}_\alpha(\mathcal{S})$ into the horizontal
     $2n$-interleaved code while preserving entry span (`rectEntrySpan_horizInterleavePsi`) and
     matching $\mathrm{rank}_F(\psi(C)) = w_{\mathrm{fs}_3}(C)$
     (`vecRankWeight_flatten_horizInterleavePsi`).

3. **Remark 4.15 (Non-Isometry for $w_{\mathrm{fs}_3}$)**:
   - The interleaving transform `phiInterleaveMat` ($M \mapsto M_{\mu_2+1}(\alpha^\perp) M^\top$)
     is not an isometry for $w_{\mathrm{fs}_3}$: for $n \ge 2$, $w_{\mathrm{fs}_3}(I_n) = 1$
     (`fibreWeight3_one`) whereas the $F$-span of entries of $M_{\mu_2+1}(\alpha^\perp) I_n^\top$
     has dimension $n > 1$ (`rectFibreWeight3_phiInterleaveMat_one`,
     `phiInterleaveMat_not_isometry`).

## Main declarations

- `Papers.arxiv_2604_16105.vertInterleavedCode`,
  `Papers.arxiv_2604_16105.horizInterleavedCode`,
  `Papers.arxiv_2604_16105.finrank_vertInterleavedCode`
- `Papers.arxiv_2604_16105.evalUniSupportCode`,
  `Papers.arxiv_2604_16105.finrank_evalUniSupportCode`,
  `Papers.arxiv_2604_16105.evalUniSupportCode_finIic`
- `Papers.arxiv_2604_16105.map_transpose_evalRothCode_le_vertInterleavedCode`,
  `Papers.arxiv_2604_16105.map_transpose_evalRothCode_eq_vertInterleavedCode_iff`,
  `Papers.arxiv_2604_16105.evalRothCode_le_vertInterleavedCode`,
  `Papers.arxiv_2604_16105.evalRothCode_eq_vertInterleavedCode_iff`
- `Papers.arxiv_2604_16105.evalRothCodeEquivVertInterleavedRows`,
  `Papers.arxiv_2604_16105.evalRothCodeEquivVertInterleavedCols`
- `Papers.arxiv_2604_16105.horizInterleavePsi`,
  `Papers.arxiv_2604_16105.horizInterleavePsi_injective`,
  `Papers.arxiv_2604_16105.map_horizInterleavePsi_evalRothCode_le`,
  `Papers.arxiv_2604_16105.rectEntrySpan`,
  `Papers.arxiv_2604_16105.rectFibreWeight3`,
  `Papers.arxiv_2604_16105.rectEntrySpan_horizInterleavePsi`,
  `Papers.arxiv_2604_16105.vecRankWeight_flatten_horizInterleavePsi`
- `Papers.arxiv_2604_16105.phiInterleaveMat`,
  `Papers.arxiv_2604_16105.fibreWeight3_one`,
  `Papers.arxiv_2604_16105.rectFibreWeight3_phiInterleaveMat_one`,
  `Papers.arxiv_2604_16105.phiInterleaveMat_not_isometry`

## Source correspondence

- Subsection 4.5, lines 1288–1342: Equation (16),
  Proposition 4.14 (`\label{prop:InterleavingIsomorphisms}`, parts 1–4), and Remark 4.15.

## Formalization Notes

None. (Note minor typographical notation in Proposition 4.14(4), line 1306 writing
$\mathbb{F}_{q^n}^{n\times n} \times \mathbb{F}_{q^n}^{2n^2}$ for the map type
$\mathbb{F}_{q^n}^{n\times n} \to \mathbb{F}_{q^n}^{n \times 2n}$, and in Remark 4.15,
line 1333 writing codomain $\mathbb{F}_{q^n}^{n \times n}$ while applying
$M_{\mu_2+1}(\alpha^\perp) M^\top \in \mathbb{F}_{q^n}^{(\mu_2+1)\times n}$.)
-/

public section

open scoped Matrix

namespace Papers.arxiv_2604_16105

/-! ### Vertically and Horizontally Interleaved Codes (Equation (16)) -/

section InterleavedCodes

/-- **Equation (16)**: Vertically $M$-interleaved code $\mathcal{C}_V \le
K^{M \times n}$ whose $\ell$-th row lies in $\mathcal{C}^{(\ell)}$. -/
def vertInterleavedCode {K : Type*} [Semiring K] {M n : ℕ}
    (C : Fin M → Submodule K (Fin n → K)) : Submodule K (Matrix (Fin M) (Fin n) K) where
  carrier := {A : Matrix (Fin M) (Fin n) K | ∀ ℓ : Fin M, A ℓ ∈ C ℓ}
  add_mem' {_ _} hA hB ℓ := (C ℓ).add_mem (hA ℓ) (hB ℓ)
  zero_mem' ℓ := (C ℓ).zero_mem
  smul_mem' c {_} hA ℓ := (C ℓ).smul_mem c (hA ℓ)

/-- Unfolding definition of `vertInterleavedCode`. -/
theorem vertInterleavedCode_def {K : Type*} [Semiring K] {M n : ℕ}
    (C : Fin M → Submodule K (Fin n → K)) :
    vertInterleavedCode C =
      { carrier := {A : Matrix (Fin M) (Fin n) K | ∀ ℓ : Fin M, A ℓ ∈ C ℓ}
        add_mem' := fun {_ _} hA hB ℓ ↦ (C ℓ).add_mem (hA ℓ) (hB ℓ)
        zero_mem' := fun ℓ ↦ (C ℓ).zero_mem
        smul_mem' := fun c {_} hA ℓ ↦ (C ℓ).smul_mem c (hA ℓ) } := (rfl)

@[simp, grind =] lemma mem_vertInterleavedCode {K : Type*} [Semiring K] {M n : ℕ}
    (C : Fin M → Submodule K (Fin n → K)) (A : Matrix (Fin M) (Fin n) K) :
    A ∈ vertInterleavedCode C ↔ ∀ ℓ : Fin M, A ℓ ∈ C ℓ := (Iff.rfl)

/-- Canonical $K$-linear equivalence between `vertInterleavedCode C` and the direct product
$\prod_{\ell < M} \mathcal{C}^{(\ell)}$. -/
def vertInterleavedCodeEquivPi {K : Type*} [Semiring K] {M n : ℕ}
    (C : Fin M → Submodule K (Fin n → K)) :
    vertInterleavedCode C ≃ₗ[K] (∀ ℓ : Fin M, C ℓ) where
  toFun A ℓ := ⟨A.1 ℓ, A.2 ℓ⟩
  invFun f := ⟨Matrix.of fun ℓ j ↦ (f ℓ).1 j, fun ℓ ↦ (f ℓ).2⟩
  left_inv A := Subtype.ext <| by ext ℓ j; rfl
  right_inv f := funext fun ℓ ↦ Subtype.ext <| funext fun j ↦ rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma vertInterleavedCodeEquivPi_apply {K : Type*} [Semiring K] {M n : ℕ}
    (C : Fin M → Submodule K (Fin n → K)) (A : vertInterleavedCode C) (ℓ : Fin M) :
    (vertInterleavedCodeEquivPi C A ℓ : Fin n → K) = A.1 ℓ := (rfl)

@[simp] lemma vertInterleavedCodeEquivPi_symm_apply {K : Type*} [Semiring K] {M n : ℕ}
    (C : Fin M → Submodule K (Fin n → K)) (f : ∀ ℓ : Fin M, C ℓ) (ℓ : Fin M) (j : Fin n) :
    ((vertInterleavedCodeEquivPi C).symm f : Matrix (Fin M) (Fin n) K) ℓ j = (f ℓ).1 j := (rfl)

/-- Dimension of a vertically $M$-interleaved code (Subsection 4.5, line 1289):
$\dim_K(\mathcal{C}_V) = \sum_{\ell = 0}^{M - 1} \dim_K(\mathcal{C}^{(\ell)})$. -/
theorem finrank_vertInterleavedCode {K : Type*} [Field K] {M n : ℕ}
    (C : Fin M → Submodule K (Fin n → K)) :
    Module.finrank K (vertInterleavedCode C) = ∑ ℓ : Fin M, Module.finrank K (C ℓ) := by
  rw [(vertInterleavedCodeEquivPi C).finrank_eq, Module.finrank_pi_fintype]

/-- Horizontally $M$-interleaved code $\mathcal{C}_H \le K^{n \times M}$ whose $\ell$-th column
lies in $\mathcal{C}^{(\ell)}$ (Proposition 4.14(4), line 1306). -/
def horizInterleavedCode {K : Type*} [Semiring K] {M n : ℕ}
    (C : Fin M → Submodule K (Fin n → K)) : Submodule K (Matrix (Fin n) (Fin M) K) where
  carrier := {A : Matrix (Fin n) (Fin M) K | ∀ ℓ : Fin M, (fun i ↦ A i ℓ) ∈ C ℓ}
  add_mem' {_ _} hA hB ℓ := (C ℓ).add_mem (hA ℓ) (hB ℓ)
  zero_mem' ℓ := (C ℓ).zero_mem
  smul_mem' c {_} hA ℓ := (C ℓ).smul_mem c (hA ℓ)

/-- Unfolding definition of `horizInterleavedCode`. -/
theorem horizInterleavedCode_def {K : Type*} [Semiring K] {M n : ℕ}
    (C : Fin M → Submodule K (Fin n → K)) :
    horizInterleavedCode C =
      { carrier := {A : Matrix (Fin n) (Fin M) K | ∀ ℓ : Fin M, (fun i ↦ A i ℓ) ∈ C ℓ}
        add_mem' := fun {_ _} hA hB ℓ ↦ (C ℓ).add_mem (hA ℓ) (hB ℓ)
        zero_mem' := fun ℓ ↦ (C ℓ).zero_mem
        smul_mem' := fun c {_} hA ℓ ↦ (C ℓ).smul_mem c (hA ℓ) } := (rfl)

@[simp, grind =] lemma mem_horizInterleavedCode {K : Type*} [Semiring K] {M n : ℕ}
    (C : Fin M → Submodule K (Fin n → K)) (A : Matrix (Fin n) (Fin M) K) :
    A ∈ horizInterleavedCode C ↔ ∀ ℓ : Fin M, (fun i ↦ A i ℓ) ∈ C ℓ := (Iff.rfl)

lemma transpose_mem_horizInterleavedCode_iff {K : Type*} [Semiring K] {M n : ℕ}
    (C : Fin M → Submodule K (Fin n → K)) (A : Matrix (Fin M) (Fin n) K) :
    Aᵀ ∈ horizInterleavedCode C ↔ A ∈ vertInterleavedCode C := (Iff.rfl)

lemma transpose_mem_vertInterleavedCode_iff {K : Type*} [Semiring K] {M n : ℕ}
    (C : Fin M → Submodule K (Fin n → K)) (A : Matrix (Fin n) (Fin M) K) :
    Aᵀ ∈ vertInterleavedCode C ↔ A ∈ horizInterleavedCode C := (Iff.rfl)

/-- Dimension of a horizontally $M$-interleaved code:
$\dim_K(\mathcal{C}_H) = \sum_{\ell = 0}^{M - 1} \dim_K(\mathcal{C}^{(\ell)})$. -/
theorem finrank_horizInterleavedCode {K : Type*} [Field K] {M n : ℕ}
    (C : Fin M → Submodule K (Fin n → K)) :
    Module.finrank K (horizInterleavedCode C) = ∑ ℓ : Fin M, Module.finrank K (C ℓ) := by
  have heq : horizInterleavedCode C =
      (vertInterleavedCode C).map
        (Matrix.transposeLinearEquiv (Fin M) (Fin n) K K).toLinearMap := by
    ext A
    simp only [mem_horizInterleavedCode, Submodule.mem_map, LinearEquiv.coe_toLinearMap,
      Matrix.transposeLinearEquiv_apply]
    exact ⟨fun h ↦ ⟨Aᵀ, h, Matrix.transpose_transpose A⟩, fun ⟨B, hB, hBA⟩ ↦ by
      subst hBA; exact hB⟩
  rw [heq, ((Matrix.transposeLinearEquiv (Fin M) (Fin n) K K).submoduleMap
    (vertInterleavedCode C)).finrank_eq.symm, finrank_vertInterleavedCode]

end InterleavedCodes

/-! ### Univariate Support Codes and Proposition 4.14 -/

section Proposition416

variable {F L : Type*} [Field F] [Fintype F] [Field L] [Algebra F L]

/-- Evaluation code of univariate linearized $q$-polynomials supported on $I \subseteq
\mathrm{Fin}\ n$: $\mathrm{Span}_L \{(\alpha_1^{q^r}, \dots, \alpha_n^{q^r}) \mid r \in I\}$
(Proposition 4.14, line 1298). -/
noncomputable def evalUniSupportCode {n : ℕ} (α : Module.Basis (Fin n) F L) (I : Finset (Fin n)) :
    Submodule L (Fin n → L) :=
  Submodule.span L
    ((fun r : Fin n ↦ fun i : Fin n ↦ α i ^ (Fintype.card F ^ r.val)) '' (I : Set (Fin n)))

/-- Unfolding definition of `evalUniSupportCode`. -/
theorem evalUniSupportCode_def {n : ℕ} (α : Module.Basis (Fin n) F L) (I : Finset (Fin n)) :
    evalUniSupportCode α I = Submodule.span L
      ((fun r : Fin n ↦ fun i : Fin n ↦ α i ^ (Fintype.card F ^ r.val)) ''
        (I : Set (Fin n))) := (rfl)

private lemma linearIndependent_mooreRows {n : ℕ} (α : Module.Basis (Fin n) F L) :
    LinearIndependent L (fun r : Fin n ↦ fun i : Fin n ↦ α i ^ (Fintype.card F ^ r.val)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc r
  have hmul : ∀ j : Fin n,
      (∑ s : Fin n, c s * α j ^ (Fintype.card F ^ s.val)) = 0 := fun j ↦ by
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congr_fun hc j
  calc c r
      = ∑ s : Fin n, c s * (if s = r then 1 else 0) := by simp
    _ = ∑ s : Fin n, c s *
          ∑ j : Fin n, α j ^ (Fintype.card F ^ s.val) *
            (dualBasis α j) ^ (Fintype.card F ^ r.val) := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [sum_mooreMatrix_mul_dualBasis α s r]
    _ = ∑ j : Fin n,
          (∑ s : Fin n, c s * α j ^ (Fintype.card F ^ s.val)) *
            (dualBasis α j) ^ (Fintype.card F ^ r.val) := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
        ring
    _ = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [hmul j, zero_mul]

/-- Dimension of `evalUniSupportCode α I` equals $|I|$. -/
theorem finrank_evalUniSupportCode {n : ℕ} (α : Module.Basis (Fin n) F L) (I : Finset (Fin n)) :
    Module.finrank L (evalUniSupportCode α I) = I.card := by
  rw [evalUniSupportCode_def, Set.image_eq_range]
  exact (finrank_span_eq_card
    ((linearIndependent_mooreRows α).comp Subtype.val Subtype.val_injective)).trans
    (Fintype.card_coe I)

/-- On an initial interval $\llbracket 0, \mu \rrbracket$ ($\mu < n$), `evalUniSupportCode`
coincides with the Gabidulin code $\mathscr{G}_{\mu+1}(\alpha)$. -/
theorem evalUniSupportCode_finIic {n : ℕ} (α : Module.Basis (Fin n) F L) {μ : ℕ} (hμ : μ < n) :
    evalUniSupportCode α (finIic μ) = gabidulinCode F (μ + 1) α := by
  rw [evalUniSupportCode_def]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨r, hr, rfl⟩
    have hrle : r.val ≤ μ := (mem_finIic μ r).mp (Finset.mem_coe.mp hr)
    rw [SetLike.mem_coe, mem_gabidulinCode]
    refine ⟨Pi.single ⟨r.val, Nat.lt_succ_of_le hrle⟩ 1, fun j ↦ ?_⟩
    rw [evalLinearized_apply, Finset.sum_eq_single ⟨r.val, Nat.lt_succ_of_le hrle⟩]
    · simp
    · intro ℓ _ hℓ
      simp [Pi.single_eq_of_ne hℓ]
    · intro h0; exact (h0 (Finset.mem_univ _)).elim
  · intro c hc
    rw [mem_gabidulinCode] at hc
    obtain ⟨v, hv⟩ := hc
    have hsum : c = ∑ ℓ : Fin (μ + 1),
        v ℓ • (fun j : Fin n ↦ α j ^ (Fintype.card F ^ ℓ.val)) := by
      ext j
      rw [← hv j, evalLinearized_apply]
      simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hsum]
    refine Submodule.sum_mem _ fun ℓ _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    refine ⟨⟨ℓ.val, lt_of_lt_of_le ℓ.isLt (Nat.succ_le_of_lt hμ)⟩, ?_, rfl⟩
    exact Finset.mem_coe.mpr ((mem_finIic μ _).mpr (Nat.lt_succ_iff.mp ℓ.isLt))

private lemma col_mem_evalUniSupportCode_of_mem_evalRothCode {n : ℕ} [NeZero n]
    (α : Module.Basis (Fin n) F L) (S : Finset (Fin n × Fin n))
    {C : Matrix (Fin n) (Fin n) L} (hC : C ∈ evalRothCode α S) (i₂ : Fin n) :
    (fun i₁ ↦ C i₁ i₂) ∈ evalUniSupportCode α (S.image Prod.fst) := by
  rw [evalRothCode_eq_map_isoI2, Submodule.mem_map] at hC
  obtain ⟨K, hK, hKC⟩ := hC
  rw [← hKC]
  change (fun i₁ ↦ (isoI2 α) K i₁ i₂) ∈ _
  let W : Matrix (Fin n) (Fin n) L := K * mooreMatrix F α
  have hcol : (fun i₁ ↦ (isoI2 α) K i₁ i₂) =
      ∑ r₁ ∈ S.image Prod.fst,
        W r₁ i₂ • (fun i₁ : Fin n ↦ α i₁ ^ (Fintype.card F ^ r₁.val)) := by
    ext i₁
    rw [isoI2_apply, Matrix.mul_assoc]
    change ((mooreMatrix F α)ᵀ * W) i₁ i₂ = _
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply, mooreMatrix_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    calc (∑ r₁ : Fin n, α i₁ ^ (Fintype.card F ^ r₁.val) * W r₁ i₂)
        = ∑ r₁ : Fin n, W r₁ i₂ * α i₁ ^ (Fintype.card F ^ r₁.val) := by
          refine Finset.sum_congr rfl fun r₁ _ ↦ mul_comm _ _
      _ = ∑ r₁ ∈ S.image Prod.fst, W r₁ i₂ * α i₁ ^ (Fintype.card F ^ r₁.val) := by
          refine (Finset.sum_subset (Finset.subset_univ _) fun r₁ _ hr₁ ↦ ?_).symm
          have hW0 : W r₁ i₂ = 0 := by
            simp only [W, Matrix.mul_apply]
            refine Finset.sum_eq_zero fun r₂ _ ↦ ?_
            have hnotS : (r₁, r₂) ∉ S := fun hs ↦
              hr₁ (Finset.mem_image.mpr ⟨(r₁, r₂), hs, rfl⟩)
            rw [(mem_supportedMatrixSubmodule S K).mp hK r₁ r₂ hnotS, zero_mul]
          rw [hW0, zero_mul]
  rw [hcol, evalUniSupportCode_def]
  exact Submodule.sum_mem _ fun r₁ hr₁ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨r₁, Finset.mem_coe.mpr hr₁, rfl⟩)

private lemma row_mem_evalUniSupportCode_of_mem_evalRothCode {n : ℕ} [NeZero n]
    (α : Module.Basis (Fin n) F L) (S : Finset (Fin n × Fin n))
    {C : Matrix (Fin n) (Fin n) L} (hC : C ∈ evalRothCode α S) (i₁ : Fin n) :
    C i₁ ∈ evalUniSupportCode α (S.image Prod.snd) := by
  rw [evalRothCode_eq_map_isoI2, Submodule.mem_map] at hC
  obtain ⟨K, hK, hKC⟩ := hC
  rw [← hKC]
  change (isoI2 α) K i₁ ∈ _
  let W : Matrix (Fin n) (Fin n) L := (mooreMatrix F α)ᵀ * K
  have hrow : (isoI2 α) K i₁ =
      ∑ r₂ ∈ S.image Prod.snd,
        W i₁ r₂ • (fun i₂ : Fin n ↦ α i₂ ^ (Fintype.card F ^ r₂.val)) := by
    ext i₂
    rw [isoI2_apply]
    change (W * mooreMatrix F α) i₁ i₂ = _
    rw [Matrix.mul_apply]
    simp only [mooreMatrix_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine (Finset.sum_subset (Finset.subset_univ _) fun r₂ _ hr₂ ↦ ?_).symm
    have hW0 : W i₁ r₂ = 0 := by
      simp only [W, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun r₁ _ ↦ ?_
      have hnotS : (r₁, r₂) ∉ S := fun hs ↦
        hr₂ (Finset.mem_image.mpr ⟨(r₁, r₂), hs, rfl⟩)
      rw [(mem_supportedMatrixSubmodule S K).mp hK r₁ r₂ hnotS, mul_zero]
    rw [hW0, zero_mul]
  rw [hrow, evalUniSupportCode_def]
  exact Submodule.sum_mem _ fun r₂ hr₂ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨r₂, Finset.mem_coe.mpr hr₂, rfl⟩)

/-- **Proposition 4.14(1)**: The transpose of
$\mathcal{C}_\alpha(\mathcal{S})$ is a subcode of the vertically $n$-interleaved code for
$C_1 = \mathrm{Span}_L \{(\alpha_1^{q^{s_1}}, \dots, \alpha_n^{q^{s_1}}) \mid s_1 \in
\pi_1(\mathcal{S})\}$. -/
theorem map_transpose_evalRothCode_le_vertInterleavedCode {n : ℕ} [NeZero n]
    (α : Module.Basis (Fin n) F L) (S : Finset (Fin n × Fin n)) :
    (evalRothCode α S).map (Matrix.transposeLinearEquiv (Fin n) (Fin n) L L).toLinearMap ≤
      vertInterleavedCode (fun _ : Fin n ↦ evalUniSupportCode α (S.image Prod.fst)) := by
  rintro _ ⟨C, hC, rfl⟩ i₂
  exact col_mem_evalUniSupportCode_of_mem_evalRothCode α S hC i₂

/-- **Proposition 4.14(1)** in horizontal interleaved form: $\mathcal{C}_\alpha(\mathcal{S})$
is a subcode of `horizInterleavedCode (fun _ ↦ C₁)`. -/
theorem evalRothCode_le_horizInterleavedCode {n : ℕ} [NeZero n]
    (α : Module.Basis (Fin n) F L) (S : Finset (Fin n × Fin n)) :
    evalRothCode α S ≤
      horizInterleavedCode (fun _ : Fin n ↦ evalUniSupportCode α (S.image Prod.fst)) :=
  fun _ hC i₂ ↦ col_mem_evalUniSupportCode_of_mem_evalRothCode α S hC i₂

/-- **Proposition 4.14(1) equality criterion**:
equality holds in Part (1) if and only if
$\mathcal{S} = \pi_1(\mathcal{S}) \times \llbracket 0, n-1\rrbracket$. -/
theorem map_transpose_evalRothCode_eq_vertInterleavedCode_iff {n : ℕ} [NeZero n]
    (α : Module.Basis (Fin n) F L) (S : Finset (Fin n × Fin n)) :
    (evalRothCode α S).map (Matrix.transposeLinearEquiv (Fin n) (Fin n) L L).toLinearMap =
        vertInterleavedCode (fun _ : Fin n ↦ evalUniSupportCode α (S.image Prod.fst)) ↔
      S = (S.image Prod.fst) ×ˢ Finset.univ := by
  have hle := map_transpose_evalRothCode_le_vertInterleavedCode α S
  have hsub : S ⊆ (S.image Prod.fst) ×ˢ Finset.univ := fun s hs ↦
    Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨s, hs, rfl⟩, Finset.mem_univ _⟩
  have hdim1 :
      Module.finrank L
          ((evalRothCode α S).map
            (Matrix.transposeLinearEquiv (Fin n) (Fin n) L L).toLinearMap) =
        S.card := by
    rw [((Matrix.transposeLinearEquiv (Fin n) (Fin n) L L).submoduleMap
      (evalRothCode α S)).finrank_eq.symm, finrank_evalRothCode]
  have hdim2 :
      Module.finrank L
          (vertInterleavedCode (fun _ : Fin n ↦ evalUniSupportCode α (S.image Prod.fst))) =
        ((S.image Prod.fst) ×ˢ (Finset.univ : Finset (Fin n))).card := by
    rw [finrank_vertInterleavedCode, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, finrank_evalUniSupportCode, Finset.card_product, Finset.card_univ,
      Fintype.card_fin, mul_comm]
  constructor
  · intro heq
    have hcard : S.card = ((S.image Prod.fst) ×ˢ (Finset.univ : Finset (Fin n))).card := by
      rw [← hdim1, ← hdim2, heq]
    exact Finset.eq_of_subset_of_card_le hsub hcard.ge
  · intro hS
    refine Submodule.eq_of_le_of_finrank_eq hle ?_
    rw [hdim1, hdim2, ← hS]

/-- **Proposition 4.14(2)**:
$\mathcal{C}_\alpha(\mathcal{S})$ is a subcode of the vertically $n$-interleaved code for
$C_2 = \mathrm{Span}_L \{(\alpha_1^{q^{s_2}}, \dots, \alpha_n^{q^{s_2}}) \mid s_2 \in
\pi_2(\mathcal{S})\}$. -/
theorem evalRothCode_le_vertInterleavedCode {n : ℕ} [NeZero n]
    (α : Module.Basis (Fin n) F L) (S : Finset (Fin n × Fin n)) :
    evalRothCode α S ≤
      vertInterleavedCode (fun _ : Fin n ↦ evalUniSupportCode α (S.image Prod.snd)) :=
  fun _ hC i₁ ↦ row_mem_evalUniSupportCode_of_mem_evalRothCode α S hC i₁

/-- **Proposition 4.14(2) equality criterion**:
equality holds in Part (2) if and only if
$\mathcal{S} = \llbracket 0, n-1\rrbracket \times \pi_2(\mathcal{S})$. -/
theorem evalRothCode_eq_vertInterleavedCode_iff {n : ℕ} [NeZero n]
    (α : Module.Basis (Fin n) F L) (S : Finset (Fin n × Fin n)) :
    evalRothCode α S =
        vertInterleavedCode (fun _ : Fin n ↦ evalUniSupportCode α (S.image Prod.snd)) ↔
      S = Finset.univ ×ˢ (S.image Prod.snd) := by
  have hle := evalRothCode_le_vertInterleavedCode α S
  have hsub : S ⊆ Finset.univ ×ˢ (S.image Prod.snd) := fun s hs ↦
    Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_image.mpr ⟨s, hs, rfl⟩⟩
  have hdim2 :
      Module.finrank L
          (vertInterleavedCode (fun _ : Fin n ↦ evalUniSupportCode α (S.image Prod.snd))) =
        ((Finset.univ : Finset (Fin n)) ×ˢ (S.image Prod.snd)).card := by
    rw [finrank_vertInterleavedCode, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, finrank_evalUniSupportCode, Finset.card_product, Finset.card_univ,
      Fintype.card_fin]
  constructor
  · intro heq
    have hcard : S.card = ((Finset.univ : Finset (Fin n)) ×ˢ (S.image Prod.snd)).card := by
      rw [← finrank_evalRothCode α S, ← hdim2, heq]
    exact Finset.eq_of_subset_of_card_le hsub hcard.ge
  · intro hS
    refine Submodule.eq_of_le_of_finrank_eq hle ?_
    rw [finrank_evalRothCode, hdim2, ← hS]

private lemma truncMoore_dual_mul_transpose_mem_vert {n μ₁ μ₂ : ℕ} [NeZero n]
    (α : Module.Basis (Fin n) F L) (hμ₁ : μ₁ < n) (hμ₂ : μ₂ < n)
    {C : Matrix (Fin n) (Fin n) L} (hC : C ∈ evalRothCode α (finIic μ₁ ×ˢ finIic μ₂)) :
    truncMooreMatrix F (μ₂ + 1) (dualBasis α) * Cᵀ ∈
      vertInterleavedCode (fun _ : Fin (μ₂ + 1) ↦ gabidulinCode F (μ₁ + 1) α) := by
  have hcols := ((mem_evalRothCode_product_iff α hμ₁ hμ₂ C).mp hC).2
  intro ℓ
  have hrow : (truncMooreMatrix F (μ₂ + 1) (dualBasis α) * Cᵀ) ℓ =
      ∑ i₂ : Fin n, truncMooreMatrix F (μ₂ + 1) (dualBasis α) ℓ i₂ • (fun i₁ ↦ C i₁ i₂) := by
    ext i₁
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
  rw [hrow]
  exact Submodule.sum_mem _ fun i₂ _ ↦ Submodule.smul_mem _ _ (hcols i₂)

private lemma transpose_mul_truncMoore_mem_evalRoth {n μ₁ μ₂ : ℕ} [NeZero n]
    (α : Module.Basis (Fin n) F L) (hμ₁ : μ₁ < n) (hμ₂ : μ₂ < n)
    {Y : Matrix (Fin (μ₂ + 1)) (Fin n) L}
    (hY : Y ∈ vertInterleavedCode (fun _ : Fin (μ₂ + 1) ↦ gabidulinCode F (μ₁ + 1) α)) :
    Yᵀ * truncMooreMatrix F (μ₂ + 1) α ∈ evalRothCode α (finIic μ₁ ×ˢ finIic μ₂) := by
  rw [mem_evalRothCode_product_iff α hμ₁ hμ₂]
  refine ⟨fun i₁ ↦ ?_, fun i₂ ↦ ?_⟩
  · rw [mem_gabidulinCode]
    refine ⟨fun ℓ ↦ Y ℓ i₁, fun j ↦ ?_⟩
    simp [Matrix.mul_apply, evalLinearized_apply]
  · have hcol : (fun i₁ ↦ (Yᵀ * truncMooreMatrix F (μ₂ + 1) α) i₁ i₂) =
        ∑ ℓ : Fin (μ₂ + 1), truncMooreMatrix F (μ₂ + 1) α ℓ i₂ • Y ℓ := by
      ext i₁
      simp [Matrix.mul_apply, Finset.sum_apply, mul_comm]
    rw [hcol]
    exact Submodule.sum_mem _ fun ℓ _ ↦ Submodule.smul_mem _ _ (hY ℓ)

private lemma truncMoore_dual_mul_transpose_mul_self {n μ₁ μ₂ : ℕ} [NeZero n]
    (α : Module.Basis (Fin n) F L) (hμ₁ : μ₁ < n) (hμ₂ : μ₂ < n)
    {C : Matrix (Fin n) (Fin n) L} (hC : C ∈ evalRothCode α (finIic μ₁ ×ˢ finIic μ₂)) :
    (truncMooreMatrix F (μ₂ + 1) (dualBasis α) * Cᵀ)ᵀ * truncMooreMatrix F (μ₂ + 1) α = C := by
  have hrows := ((mem_evalRothCode_product_iff α hμ₁ hμ₂ C).mp hC).1
  ext i₁ i₂
  obtain ⟨v, hv⟩ := (mem_gabidulinCode (μ₂ + 1) α _).mp (hrows i₁)
  have hmid : ∀ m : Fin (μ₂ + 1),
      (C * (truncMooreMatrix F (μ₂ + 1) (dualBasis α))ᵀ) i₁ m = v m := fun m ↦ by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, truncMooreMatrix_apply]
    calc (∑ j : Fin n, C i₁ j * (dualBasis α j) ^ (Fintype.card F ^ m.val))
        = ∑ j : Fin n, (∑ ℓ : Fin (μ₂ + 1), v ℓ * α j ^ (Fintype.card F ^ ℓ.val)) *
            (dualBasis α j) ^ (Fintype.card F ^ m.val) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← hv j, evalLinearized_apply]
      _ = ∑ ℓ : Fin (μ₂ + 1), v ℓ *
            ∑ j : Fin n, α j ^ (Fintype.card F ^ ℓ.val) *
              (dualBasis α j) ^ (Fintype.card F ^ m.val) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          ring
      _ = ∑ ℓ : Fin (μ₂ + 1), v ℓ * (if ℓ = m then 1 else 0) := by
          refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
          have hsum := sum_mooreMatrix_mul_dualBasis α
            ⟨ℓ.val, lt_of_lt_of_le ℓ.isLt (Nat.succ_le_of_lt hμ₂)⟩
            ⟨m.val, lt_of_lt_of_le m.isLt (Nat.succ_le_of_lt hμ₂)⟩
          have hiff :
              ((⟨ℓ.val, lt_of_lt_of_le ℓ.isLt (Nat.succ_le_of_lt hμ₂)⟩ : Fin n) =
                ⟨m.val, lt_of_lt_of_le m.isLt (Nat.succ_le_of_lt hμ₂)⟩) ↔ ℓ = m := by
            simp [Fin.ext_iff]
          simp only [hsum, hiff]
      _ = v m := by simp
  rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_apply]
  calc (∑ m : Fin (μ₂ + 1), (C * (truncMooreMatrix F (μ₂ + 1) (dualBasis α))ᵀ) i₁ m *
          truncMooreMatrix F (μ₂ + 1) α m i₂)
      = ∑ m : Fin (μ₂ + 1), v m * α i₂ ^ (Fintype.card F ^ m.val) := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [hmid m, truncMooreMatrix_apply]
    _ = C i₁ i₂ := by simpa [evalLinearized_apply] using hv i₂

private lemma truncMoore_dual_mul_transpose_mul_truncMoore {n k : ℕ} (hk : k ≤ n)
    (α : Module.Basis (Fin n) F L) (Y : Matrix (Fin k) (Fin n) L) :
    truncMooreMatrix F k (dualBasis α) * (Yᵀ * truncMooreMatrix F k α)ᵀ = Y := by
  have h1 : truncMooreMatrix F k (dualBasis α) * (truncMooreMatrix F k α)ᵀ = 1 := by
    have h := congrArg Matrix.transpose (truncMooreMatrix_mul_transpose_dualBasis hk α)
    simpa [Matrix.transpose_mul] using h
  rw [Matrix.transpose_mul, Matrix.transpose_transpose, ← Matrix.mul_assoc, h1, Matrix.one_mul]

/-- **Proposition 4.14(3), first isomorphism**:
For $\mu_1, \mu_2 < n$, $\mathcal{C}_\alpha(\llbracket 0, \mu_1\rrbracket \times
\llbracket 0, \mu_2\rrbracket)$ is $L$-linearly isomorphic to the vertically
$(\mu_2 + 1)$-interleaved code of $\mathscr{G}_{\mu_1 + 1}(\alpha)$ via
$C \mapsto M_{\mu_2 + 1}(\alpha^\perp) C^\top$. -/
noncomputable def evalRothCodeEquivVertInterleavedRows {n : ℕ} [NeZero n]
    (α : Module.Basis (Fin n) F L) {μ₁ μ₂ : ℕ} (hμ₁ : μ₁ < n) (hμ₂ : μ₂ < n) :
    evalRothCode α (finIic μ₁ ×ˢ finIic μ₂) ≃ₗ[L]
      vertInterleavedCode (fun _ : Fin (μ₂ + 1) ↦ gabidulinCode F (μ₁ + 1) α) where
  toFun C := ⟨truncMooreMatrix F (μ₂ + 1) (dualBasis α) * C.1ᵀ,
    truncMoore_dual_mul_transpose_mem_vert α hμ₁ hμ₂ C.2⟩
  invFun Y := ⟨Y.1ᵀ * truncMooreMatrix F (μ₂ + 1) α,
    transpose_mul_truncMoore_mem_evalRoth α hμ₁ hμ₂ Y.2⟩
  left_inv C := Subtype.ext (truncMoore_dual_mul_transpose_mul_self α hμ₁ hμ₂ C.2)
  right_inv Y := Subtype.ext
    (truncMoore_dual_mul_transpose_mul_truncMoore (Nat.succ_le_of_lt hμ₂) α Y.1)
  map_add' C₁ C₂ := Subtype.ext <| by
    simp [Matrix.transpose_add, Matrix.mul_add]
  map_smul' c C := Subtype.ext <| by
    simp [Matrix.transpose_smul, Matrix.mul_smul]

@[simp] lemma evalRothCodeEquivVertInterleavedRows_apply {n : ℕ} [NeZero n]
    (α : Module.Basis (Fin n) F L) {μ₁ μ₂ : ℕ} (hμ₁ : μ₁ < n) (hμ₂ : μ₂ < n)
    (C : evalRothCode α (finIic μ₁ ×ˢ finIic μ₂)) :
    (evalRothCodeEquivVertInterleavedRows α hμ₁ hμ₂ C : Matrix (Fin (μ₂ + 1)) (Fin n) L) =
      truncMooreMatrix F (μ₂ + 1) (dualBasis α) * C.1ᵀ := (rfl)

@[simp] lemma evalRothCodeEquivVertInterleavedRows_symm_apply {n : ℕ} [NeZero n]
    (α : Module.Basis (Fin n) F L) {μ₁ μ₂ : ℕ} (hμ₁ : μ₁ < n) (hμ₂ : μ₂ < n)
    (Y : vertInterleavedCode (fun _ : Fin (μ₂ + 1) ↦ gabidulinCode F (μ₁ + 1) α)) :
    ((evalRothCodeEquivVertInterleavedRows α hμ₁ hμ₂).symm Y : Matrix (Fin n) (Fin n) L) =
      Y.1ᵀ * truncMooreMatrix F (μ₂ + 1) α := (rfl)

private lemma mem_evalRothCode_product_transpose_iff {n μ₁ μ₂ : ℕ} [NeZero n]
    (α : Module.Basis (Fin n) F L) (hμ₁ : μ₁ < n) (hμ₂ : μ₂ < n) (C : Matrix (Fin n) (Fin n) L) :
    C ∈ evalRothCode α (finIic μ₁ ×ˢ finIic μ₂) ↔
      Cᵀ ∈ evalRothCode α (finIic μ₂ ×ˢ finIic μ₁) := by
  rw [mem_evalRothCode_product_iff α hμ₁ hμ₂, mem_evalRothCode_product_iff α hμ₂ hμ₁]
  exact and_comm

/-- **Proposition 4.14(3), second isomorphism**:
For $\mu_1, \mu_2 < n$, $\mathcal{C}_\alpha(\llbracket 0, \mu_1\rrbracket \times
\llbracket 0, \mu_2\rrbracket)$ is $L$-linearly isomorphic to the vertically
$(\mu_1 + 1)$-interleaved code of $\mathscr{G}_{\mu_2 + 1}(\alpha)$ via
$C \mapsto M_{\mu_1 + 1}(\alpha^\perp) C$. -/
noncomputable def evalRothCodeEquivVertInterleavedCols {n : ℕ} [NeZero n]
    (α : Module.Basis (Fin n) F L) {μ₁ μ₂ : ℕ} (hμ₁ : μ₁ < n) (hμ₂ : μ₂ < n) :
    evalRothCode α (finIic μ₁ ×ˢ finIic μ₂) ≃ₗ[L]
      vertInterleavedCode (fun _ : Fin (μ₁ + 1) ↦ gabidulinCode F (μ₂ + 1) α) where
  toFun C := ⟨truncMooreMatrix F (μ₁ + 1) (dualBasis α) * C.1, by
    simpa [Matrix.transpose_transpose] using
      truncMoore_dual_mul_transpose_mem_vert α hμ₂ hμ₁
        ((mem_evalRothCode_product_transpose_iff α hμ₁ hμ₂ C.1).mp C.2)⟩
  invFun Y := ⟨(truncMooreMatrix F (μ₁ + 1) α)ᵀ * Y.1, by
    rw [mem_evalRothCode_product_transpose_iff α hμ₁ hμ₂]
    simpa [Matrix.transpose_mul, Matrix.transpose_transpose] using
      transpose_mul_truncMoore_mem_evalRoth α hμ₂ hμ₁ Y.2⟩
  left_inv C := Subtype.ext <| by
    have h := truncMoore_dual_mul_transpose_mul_self α hμ₂ hμ₁
      ((mem_evalRothCode_product_transpose_iff α hμ₁ hμ₂ C.1).mp C.2)
    have ht := congrArg Matrix.transpose h
    simpa [Matrix.transpose_mul, Matrix.transpose_transpose] using ht
  right_inv Y := Subtype.ext <| by
    have h := truncMoore_dual_mul_transpose_mul_truncMoore (Nat.succ_le_of_lt hμ₁) α Y.1
    simpa [Matrix.transpose_mul, Matrix.transpose_transpose] using h
  map_add' C₁ C₂ := Subtype.ext <| by simp [Matrix.mul_add]
  map_smul' c C := Subtype.ext <| by simp [Matrix.mul_smul]

@[simp] lemma evalRothCodeEquivVertInterleavedCols_apply {n : ℕ} [NeZero n]
    (α : Module.Basis (Fin n) F L) {μ₁ μ₂ : ℕ} (hμ₁ : μ₁ < n) (hμ₂ : μ₂ < n)
    (C : evalRothCode α (finIic μ₁ ×ˢ finIic μ₂)) :
    (evalRothCodeEquivVertInterleavedCols α hμ₁ hμ₂ C : Matrix (Fin (μ₁ + 1)) (Fin n) L) =
      truncMooreMatrix F (μ₁ + 1) (dualBasis α) * C.1 := (rfl)

@[simp] lemma evalRothCodeEquivVertInterleavedCols_symm_apply {n : ℕ} [NeZero n]
    (α : Module.Basis (Fin n) F L) {μ₁ μ₂ : ℕ} (hμ₁ : μ₁ < n) (hμ₂ : μ₂ < n)
    (Y : vertInterleavedCode (fun _ : Fin (μ₁ + 1) ↦ gabidulinCode F (μ₂ + 1) α)) :
    ((evalRothCodeEquivVertInterleavedCols α hμ₁ hμ₂).symm Y : Matrix (Fin n) (Fin n) L) =
      (truncMooreMatrix F (μ₁ + 1) α)ᵀ * Y.1 := (rfl)

/-- The embedding $\psi : L^{n \times n} \toₗ[L] L^{n \times 2n}$ from Proposition 4.14(4),
placing the rows of $C$ in columns $0, \dots, n - 1$ and the columns of $C$ in columns
$n, \dots, 2n - 1$. -/
def horizInterleavePsi {n : ℕ} :
    Matrix (Fin n) (Fin n) L →ₗ[L] Matrix (Fin n) (Fin (n + n)) L where
  toFun C := Matrix.of fun i ℓ ↦
    if h : ℓ.val < n then C ⟨ℓ.val, h⟩ i else C i ⟨ℓ.val - n, by omega⟩
  map_add' C₁ C₂ := by
    ext i ℓ
    by_cases h : ℓ.val < n <;> simp [h]
  map_smul' c C := by
    ext i ℓ
    by_cases h : ℓ.val < n <;> simp [h]

/-- Unfolding definition of `horizInterleavePsi`. -/
theorem horizInterleavePsi_def {n : ℕ} (C : Matrix (Fin n) (Fin n) L) :
    horizInterleavePsi C = Matrix.of fun i ℓ ↦
      if h : ℓ.val < n then C ⟨ℓ.val, h⟩ i else C i ⟨ℓ.val - n, by omega⟩ := (rfl)

@[simp] lemma horizInterleavePsi_apply_castAdd {n : ℕ} (C : Matrix (Fin n) (Fin n) L)
    (i j : Fin n) :
    horizInterleavePsi (L := L) C i (Fin.castAdd n j) = C j i := by
  rw [horizInterleavePsi_def]
  simp

@[simp] lemma horizInterleavePsi_apply_addNat {n : ℕ} (C : Matrix (Fin n) (Fin n) L)
    (i j : Fin n) :
    horizInterleavePsi (L := L) C i (j.addNat n) = C i j := by
  rw [horizInterleavePsi_def]
  simp [Fin.addNat]

lemma horizInterleavePsi_apply_natAdd {n : ℕ} (C : Matrix (Fin n) (Fin n) L)
    (i j : Fin n) :
    horizInterleavePsi (L := L) C i (Fin.natAdd n j) = C i j := by
  rw [Fin.natAdd_eq_addNat, horizInterleavePsi_apply_addNat]

/-- $\psi$ is injective (`\label{prop:InterleavingIsomorphisms}`, part 4). -/
theorem horizInterleavePsi_injective {n : ℕ} :
    Function.Injective (horizInterleavePsi (n := n) (L := L)) := by
  intro C₁ C₂ h
  ext i j
  have hij := congr_fun (congr_fun h i) (j.addNat n)
  simpa using hij

/-- **Proposition 4.14(4)**: For
$\mu_1, \mu_2 < n$, $\psi(\mathcal{C}_\alpha(\llbracket 0, \mu_1\rrbracket \times
\llbracket 0, \mu_2\rrbracket))$ is a subcode of the horizontal $2n$-interleaved code with
first $n$ component codes $\mathscr{G}_{\mu_2+1}(\alpha)$ and last $n$ component codes
$\mathscr{G}_{\mu_1+1}(\alpha)$. -/
theorem map_horizInterleavePsi_evalRothCode_le {n : ℕ} [NeZero n]
    (α : Module.Basis (Fin n) F L) {μ₁ μ₂ : ℕ} (hμ₁ : μ₁ < n) (hμ₂ : μ₂ < n) :
    (evalRothCode α (finIic μ₁ ×ˢ finIic μ₂)).map (horizInterleavePsi (n := n) (L := L)) ≤
      horizInterleavedCode (fun ℓ : Fin (n + n) ↦
        if ℓ.val < n then gabidulinCode F (μ₂ + 1) α else gabidulinCode F (μ₁ + 1) α) := by
  rintro _ ⟨C, hC, rfl⟩ ℓ
  have hrc := (mem_evalRothCode_product_iff α hμ₁ hμ₂ C).mp hC
  by_cases h : ℓ.val < n
  · have hcol : (fun i ↦ horizInterleavePsi C i ℓ) = C ⟨ℓ.val, h⟩ := by
      ext i
      rw [horizInterleavePsi_def]
      simp [h]
    simp only [h, ↓reduceIte, hcol]
    exact hrc.1 ⟨ℓ.val, h⟩
  · have hcol : (fun i ↦ horizInterleavePsi C i ℓ) = fun i ↦ C i ⟨ℓ.val - n, by omega⟩ := by
      ext i
      rw [horizInterleavePsi_def]
      simp [h]
    simp only [h, ↓reduceIte, hcol]
    exact hrc.2 ⟨ℓ.val - n, by omega⟩

end Proposition416

section RectEntrySpan

variable {F L : Type*} [Field F] [Field L] [Algebra F L]

variable (F) in
/-- $F$-subspace of $L$ spanned by all entries of a rectangular matrix $M \in L^{m \times k}$. -/
def rectEntrySpan {m k : ℕ} (M : Matrix (Fin m) (Fin k) L) : Submodule F L :=
  Submodule.span F (Set.range fun p : Fin m × Fin k ↦ M p.1 p.2)

variable (F) in
theorem rectEntrySpan_def {m k : ℕ} (M : Matrix (Fin m) (Fin k) L) :
    rectEntrySpan F M = Submodule.span F (Set.range fun p : Fin m × Fin k ↦ M p.1 p.2) := (rfl)

variable (F) in
/-- Extension of the fibre weight $w_{\mathrm{fs}_3}$ to rectangular matrices
$M \in L^{m \times k}$: $\dim_F \mathrm{Span}_F \{M_{i, j} \mid i, j\}$. -/
noncomputable def rectFibreWeight3 {m k : ℕ} (M : Matrix (Fin m) (Fin k) L) : ℕ :=
  Module.finrank F (rectEntrySpan F M)

variable (F) in
theorem rectFibreWeight3_def {m k : ℕ} (M : Matrix (Fin m) (Fin k) L) :
    rectFibreWeight3 F M = Module.finrank F (rectEntrySpan F M) := (rfl)

@[simp] lemma rectEntrySpan_square {n : ℕ} (M : Matrix (Fin n) (Fin n) L) :
    rectEntrySpan F M = entrySpan F M := by
  rw [rectEntrySpan_def, entrySpan_def]

@[simp] lemma rectFibreWeight3_square {n : ℕ} (M : Matrix (Fin n) (Fin n) L) :
    rectFibreWeight3 F M = fibreWeight3 F M := by
  rw [rectFibreWeight3_def, fibreWeight3_def, rectEntrySpan_square]

/-- Entry span preservation under $\psi$: the $F$-span of the entries of $\psi(C)$ equals
`entrySpan F C`. -/
theorem rectEntrySpan_horizInterleavePsi {n : ℕ} (C : Matrix (Fin n) (Fin n) L) :
    rectEntrySpan F (horizInterleavePsi (n := n) (L := L) C) = entrySpan F C := by
  rw [rectEntrySpan_def, entrySpan_def]
  have hset :
      Set.range (fun p : Fin n × Fin (n + n) ↦ horizInterleavePsi (n := n) (L := L) C p.1 p.2) =
        Set.range (fun p : Fin n × Fin n ↦ C p.1 p.2) := by
    ext x
    simp only [Set.mem_range, Prod.exists]
    constructor
    · rintro ⟨i, ℓ, rfl⟩
      rw [horizInterleavePsi_def]
      by_cases h : ℓ.val < n
      · refine ⟨⟨ℓ.val, h⟩, i, ?_⟩
        simp [h]
      · refine ⟨i, ⟨ℓ.val - n, by omega⟩, ?_⟩
        simp [h]
    · rintro ⟨i, j, rfl⟩
      exact ⟨i, Fin.natAdd n j, horizInterleavePsi_apply_natAdd C i j⟩
  rw [hset]

/-- **Proposition 4.14(4), weight preservation**:
For every $C \in L^{n \times n}$ and any flattening bijection
$\sigma : \mathrm{Fin}(n (n + n)) \simeq \mathrm{Fin}\ n \times \mathrm{Fin}(n + n)$,
$\mathrm{rank}_F(\hat{\sigma}(\psi(C))) = w_{\mathrm{fs}_3}(C)$. -/
theorem vecRankWeight_flatten_horizInterleavePsi {n : ℕ}
    (σ : Fin (n * (n + n)) ≃ Fin n × Fin (n + n)) (C : Matrix (Fin n) (Fin n) L) :
    vecRankWeight F
        (fun ℓ : Fin (n * (n + n)) ↦ horizInterleavePsi (n := n) (L := L) C (σ ℓ).1 (σ ℓ).2) =
      fibreWeight3 F C := by
  have hrange :
      Set.range
          (fun ℓ : Fin (n * (n + n)) ↦
            horizInterleavePsi (n := n) (L := L) C (σ ℓ).1 (σ ℓ).2) =
        Set.range (fun p : Fin n × Fin (n + n) ↦ horizInterleavePsi C p.1 p.2) := by
    ext x
    simp only [Set.mem_range]
    exact ⟨fun ⟨ℓ, hℓ⟩ ↦ ⟨σ ℓ, hℓ⟩, fun ⟨p, hp⟩ ↦ ⟨σ.symm p, by simp [hp]⟩⟩
  rw [vecRankWeight_def, hrange, ← rectEntrySpan_def, rectEntrySpan_horizInterleavePsi,
    fibreWeight3_def]

/-- Canonical `finProdFinEquiv.symm` specialization of
`vecRankWeight_flatten_horizInterleavePsi`. -/
theorem vecRankWeight_finProd_horizInterleavePsi {n : ℕ} (C : Matrix (Fin n) (Fin n) L) :
    vecRankWeight F
        (fun ℓ : Fin (n * (n + n)) ↦
          horizInterleavePsi (n := n) (L := L) C
            (finProdFinEquiv.symm ℓ).1 (finProdFinEquiv.symm ℓ).2) =
      fibreWeight3 F C :=
  vecRankWeight_flatten_horizInterleavePsi finProdFinEquiv.symm C

end RectEntrySpan

/-! ### Remark 4.15: Non-Isometry of the Interleaving Isomorphism -/

section Remark417

/-- For $n \ge 1$, the identity matrix $I_n$ has fibre weight $w_{\mathrm{fs}_3}(I_n) = 1$
(Remark 4.15, line 1333). -/
theorem fibreWeight3_one {F L : Type*} [Field F] [Field L] [Algebra F L] {n : ℕ} [NeZero n] :
    fibreWeight3 F (1 : Matrix (Fin n) (Fin n) L) = 1 := by
  have hspan :
      entrySpan F (1 : Matrix (Fin n) (Fin n) L) = Submodule.span F ({(1 : L)} : Set L) := by
    rw [entrySpan_def]
    apply le_antisymm <;> rw [Submodule.span_le]
    · rintro _ ⟨⟨i, j⟩, rfl⟩
      dsimp only
      rw [Matrix.one_apply]
      split_ifs
      · exact Submodule.subset_span rfl
      · exact Submodule.zero_mem _
    · rintro _ rfl
      exact Submodule.subset_span ⟨(0, 0), by simp⟩
  rw [fibreWeight3_def, hspan, finrank_span_singleton (one_ne_zero)]

variable {F L : Type*} [Field F] [Fintype F] [Field L] [Algebra F L]

/-- The interleaving map $M \mapsto M_{\mu_2 + 1}(\alpha^\perp) M^\top$ from Remark 4.15
(line 1333). -/
noncomputable def phiInterleaveMat {n : ℕ} (μ₂ : ℕ) (α : Module.Basis (Fin n) F L)
    (M : Matrix (Fin n) (Fin n) L) : Matrix (Fin (μ₂ + 1)) (Fin n) L :=
  truncMooreMatrix F (μ₂ + 1) (dualBasis α) * Mᵀ

/-- Unfolding definition of `phiInterleaveMat`. -/
theorem phiInterleaveMat_def {n : ℕ} (μ₂ : ℕ) (α : Module.Basis (Fin n) F L)
    (M : Matrix (Fin n) (Fin n) L) :
    phiInterleaveMat μ₂ α M = truncMooreMatrix F (μ₂ + 1) (dualBasis α) * Mᵀ := (rfl)

@[simp] lemma phiInterleaveMat_apply {n : ℕ} (μ₂ : ℕ) (α : Module.Basis (Fin n) F L)
    (M : Matrix (Fin n) (Fin n) L) (i : Fin (μ₂ + 1)) (j : Fin n) :
    phiInterleaveMat μ₂ α M i j =
      (truncMooreMatrix F (μ₂ + 1) (dualBasis α) * Mᵀ) i j := (rfl)

/-- For any $\mu_2 \in \mathbb{N}$ and $F$-basis $\alpha$ of $L$, the $F$-span of the entries of
$\phi(I_n) = M_{\mu_2 + 1}(\alpha^\perp)$ is all of $L$, hence has $F$-dimension $n$
(Remark 4.15, line 1333). -/
theorem rectEntrySpan_phiInterleaveMat_one {n : ℕ} (μ₂ : ℕ) (α : Module.Basis (Fin n) F L) :
    rectEntrySpan F (phiInterleaveMat μ₂ α (1 : Matrix (Fin n) (Fin n) L)) = ⊤ := by
  rw [phiInterleaveMat_def, rectEntrySpan_def, eq_top_iff, ← (dualBasis α).span_eq,
    Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  refine Submodule.subset_span ⟨(0, j), ?_⟩
  simp [truncMooreMatrix_apply]

/-- Consequently, $w_{\mathrm{fs}_3}(M_{\mu_2 + 1}(\alpha^\perp) I_n^\top) = n$
(Remark 4.15, line 1333). -/
theorem rectFibreWeight3_phiInterleaveMat_one {n : ℕ} (μ₂ : ℕ) (α : Module.Basis (Fin n) F L) :
    rectFibreWeight3 F (phiInterleaveMat μ₂ α (1 : Matrix (Fin n) (Fin n) L)) = n := by
  have : FiniteDimensional F L := Module.Finite.of_basis α
  rw [rectFibreWeight3_def, rectEntrySpan_phiInterleaveMat_one, finrank_top,
    Module.finrank_eq_card_basis α, Fintype.card_fin]

/-- **Remark 4.15 (Non-isometry)**: For $n \ge 2$ and $\mu_2 < n$, the interleaving map
$M \mapsto M_{\mu_2 + 1}(\alpha^\perp) M^\top$ strictly increases $w_{\mathrm{fs}_3}$ on $I_n$:
$w_{\mathrm{fs}_3}(I_n) = 1 < n = w_{\mathrm{fs}_3}(\phi(I_n))$. -/
theorem phiInterleaveMat_not_isometry {n : ℕ} (hn : 2 ≤ n) (μ₂ : ℕ)
    (α : Module.Basis (Fin n) F L) :
    fibreWeight3 F (1 : Matrix (Fin n) (Fin n) L) = 1 ∧
      rectFibreWeight3 F (phiInterleaveMat μ₂ α (1 : Matrix (Fin n) (Fin n) L)) = n ∧
      fibreWeight3 F (1 : Matrix (Fin n) (Fin n) L) <
        rectFibreWeight3 F (phiInterleaveMat μ₂ α (1 : Matrix (Fin n) (Fin n) L)) := by
  have : NeZero n := ⟨by omega⟩
  refine ⟨fibreWeight3_one, rectFibreWeight3_phiInterleaveMat_one μ₂ α, ?_⟩
  rw [fibreWeight3_one, rectFibreWeight3_phiInterleaveMat_one]
  omega

/-- Square-matrix case $\mu_2 = n - 1$ of Remark 4.15: for $n \ge 2$,
$w_{\mathrm{fs}_3}(I_n) = 1 < n = w_{\mathrm{fs}_3}(M(\alpha^\perp) I_n^\top)$. -/
theorem mooreDual_mul_one_not_isometry {n : ℕ} (hn : 2 ≤ n) (α : Module.Basis (Fin n) F L) :
    fibreWeight3 F (1 : Matrix (Fin n) (Fin n) L) <
      fibreWeight3 F (mooreMatrix F (dualBasis α) * (1 : Matrix (Fin n) (Fin n) L)ᵀ) := by
  have : NeZero n := ⟨by omega⟩
  have h := (phiInterleaveMat_not_isometry hn (n - 1) α).2.2
  have hsq : rectFibreWeight3 F (phiInterleaveMat (n - 1) α (1 : Matrix (Fin n) (Fin n) L)) =
      fibreWeight3 F (mooreMatrix F (dualBasis α) * (1 : Matrix (Fin n) (Fin n) L)ᵀ) := by
    have hidx : n - 1 + 1 = n := by omega
    rw [phiInterleaveMat_def, rectFibreWeight3_def, fibreWeight3_def, entrySpan_def,
      rectEntrySpan_def]
    have hset :
        Set.range (fun p : Fin (n - 1 + 1) × Fin n ↦
            (truncMooreMatrix F (n - 1 + 1) (dualBasis α) *
              (1 : Matrix (Fin n) (Fin n) L)ᵀ) p.1 p.2) =
          Set.range (fun p : Fin n × Fin n ↦
            (mooreMatrix F (dualBasis α) * (1 : Matrix (Fin n) (Fin n) L)ᵀ) p.1 p.2) := by
      ext x
      simp only [Set.mem_range, Prod.exists, Matrix.transpose_one, Matrix.mul_one]
      constructor
      · rintro ⟨i, j, rfl⟩
        refine ⟨⟨i.val, by omega⟩, j, ?_⟩
        simp [truncMooreMatrix_apply, mooreMatrix_apply]
      · rintro ⟨i, j, rfl⟩
        refine ⟨⟨i.val, by omega⟩, j, ?_⟩
        simp [truncMooreMatrix_apply, mooreMatrix_apply]
    rw [hset]
  omega

end Remark417

end Papers.arxiv_2604_16105

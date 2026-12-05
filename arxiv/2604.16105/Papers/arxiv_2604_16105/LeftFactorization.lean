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

public import Papers.arxiv_2604_16105.EvaluationCodes

/-!
# Left Factorisation of Bilinearised $q$-Polynomials

This module formalizes Subsection 4.2 and Appendix B of Eimear Byrne, Alain Couvreur, and Lucien
François,
*"Decoding Algorithms for Tensor Codes"* (`arXiv:2604.16105v1`):

1. **Diagonal Decomposition and Lemma 4.6**:
   - Diagonal component extraction `diagPoly` ($N_\delta(Z)$) and diagonal embedding
     `shiftDiagBivar` ($P(X Y^{q^\delta})$).
   - Compatibility of symbolic left composition with diagonal shifts (`compBivar_shiftDiagBivar`)
     and full diagonal decomposition (`diagPoly_compBivar`, `compBivar_eq_finsum_diagPoly`).
   - Repaired Lemma 4.6 (`exists_compBivar_eq_iff_diagPoly`) with the sharp lower $q$-degree
     bound $\tau \ge -\delta$ and explicit reconstruction `compBivar_finsum_shiftDiagBivar`.
   - Concrete counterexample `lemma4_8_counterexample` to the paper's literal lower bound
     $\tau \ge n - \delta$ in condition (ii) of Lemma 4.6.

2. **Coefficient Recurrence and Algorithm 8**:
   - Minimum $q$-degree `minQDeg` ($\ell_{\min}$) and inverse Frobenius power `invFrobPow`
     ($u \mapsto u^{1 / q^\ell}$).
   - Explicit recursive coefficient formula (Lemma B.1, Equation (24),
     `coeff_eq_invFrobPow_of_compBivar`).
   - Left-factorisation algorithm `algLeftFactor` (Algorithm 8) via well-founded recursion along
     diagonals, solving Problem 4.5 (`\label{pb:leftdivisionbilinear}`, `algLeftFactor_compBivar`),
     uniqueness for non-zero $V$ (`compBivar_inj_of_ne_zero`), and verification of Example B.2.

## Main declarations

- `Papers.arxiv_2604_16105.diagPoly`, `Papers.arxiv_2604_16105.shiftDiagBivar`,
  `Papers.arxiv_2604_16105.diagSupport`
- `Papers.arxiv_2604_16105.compBivar_shiftDiagBivar`,
  `Papers.arxiv_2604_16105.diagPoly_compBivar`,
  `Papers.arxiv_2604_16105.compBivar_finsum_shiftDiagBivar`,
  `Papers.arxiv_2604_16105.exists_compBivar_eq_iff_diagPoly`,
  `Papers.arxiv_2604_16105.lemma4_8_counterexample`
- `Papers.arxiv_2604_16105.minQDeg`, `Papers.arxiv_2604_16105.invFrobPow`,
  `Papers.arxiv_2604_16105.coeff_eq_invFrobPow_of_compBivar`
- `Papers.arxiv_2604_16105.algLeftFactor`,
  `Papers.arxiv_2604_16105.algLeftFactor_compBivar`,
  `Papers.arxiv_2604_16105.compBivar_inj_of_ne_zero`
- `Papers.arxiv_2604_16105.exampleB2_V`, `Papers.arxiv_2604_16105.exampleB2_f`,
  `Papers.arxiv_2604_16105.exampleB2_S`, `Papers.arxiv_2604_16105.exampleB2_compBivar`,
  `Papers.arxiv_2604_16105.exampleB2_algLeftFactor`

## Source correspondence

- Subsection 4.2: `diagPoly`, `shiftDiagBivar`,
  `compBivar_shiftDiagBivar`, `exists_compBivar_eq_iff_diagPoly`,
  `compBivar_finsum_shiftDiagBivar`, `lemma4_8_counterexample`.
- Appendix B (`\label{sec:DetailsFactoringAlgorithm}`, Equation (24),
  Example B.2): `minQDeg`, `invFrobPow`,
  `coeff_eq_invFrobPow_of_compBivar`, `algLeftFactor`, `algLeftFactor_compBivar`,
  `exampleB2_compBivar`, `exampleB2_algLeftFactor`.

## Formalization Notes

- In Lemma 4.6(ii) (line 1077), the paper states that all monomials in $f_\delta(Z)$ have
  $q$-degree at least $n - \delta$ (and writes $\mathscr{M}_{q,\mathbb{F}_{q^n}}[X, Y]$ instead of
  $\mathscr{M}_{q,\mathbb{F}_{q^n}}[Z]$). The sharp condition is $q$-degree at least $-\delta$
  (as used in the paper's own proof at line 1092); see `lemma4_8_counterexample` and
  `exists_compBivar_eq_iff_diagPoly`.
-/

public section

namespace Papers.arxiv_2604_16105

/-! ### Subsection 4.2: Diagonal Decomposition and Lemma 4.6 -/

section DiagonalComponents

variable {L : Type*} [Zero L]

/-- The $\delta$-th diagonal component $N_\delta(Z) = \sum_{\tau + \delta \ge 0}
n_{(\tau, \tau + \delta)} Z^{q^\tau}$ of a bilinearised $q$-polynomial
$N(X, Y) \in \mathscr{M}_{q, L}[X, Y]$ (Lemma 4.6, line 1073). -/
noncomputable def diagPoly (N : BilinearizedPoly L) (δ : ℤ) : LinearizedPoly L :=
  Finsupp.onFinset (N.support.image Prod.fst)
    (fun τ : ℕ ↦ if 0 ≤ (τ : ℤ) + δ then N (τ, ((τ : ℤ) + δ).toNat) else 0)
    (fun τ hτ ↦ by
      by_cases hnonneg : 0 ≤ (τ : ℤ) + δ
      · simp only [hnonneg, ↓reduceIte] at hτ
        exact Finset.mem_image.mpr ⟨(τ, ((τ : ℤ) + δ).toNat), Finsupp.mem_support_iff.mpr hτ, rfl⟩
      · simp only [hnonneg, ↓reduceIte] at hτ
        exact False.elim (hτ rfl))

/-- Defining equation for `diagPoly`. -/
theorem diagPoly_def (N : BilinearizedPoly L) (δ : ℤ) :
    diagPoly N δ = Finsupp.onFinset (N.support.image Prod.fst)
      (fun τ : ℕ ↦ if 0 ≤ (τ : ℤ) + δ then N (τ, ((τ : ℤ) + δ).toNat) else 0)
      (fun τ hτ ↦ by
        by_cases hnonneg : 0 ≤ (τ : ℤ) + δ
        · simp only [hnonneg, ↓reduceIte] at hτ
          exact Finset.mem_image.mpr
            ⟨(τ, ((τ : ℤ) + δ).toNat), Finsupp.mem_support_iff.mpr hτ, rfl⟩
        · simp only [hnonneg, ↓reduceIte] at hτ
          exact False.elim (hτ rfl)) := by rfl

@[simp, grind =] lemma diagPoly_apply (N : BilinearizedPoly L) (δ : ℤ) (τ : ℕ) :
    diagPoly N δ τ = if 0 ≤ (τ : ℤ) + δ then N (τ, ((τ : ℤ) + δ).toNat) else 0 := by rfl

@[simp] lemma diagPoly_zero (δ : ℤ) : diagPoly (0 : BilinearizedPoly L) δ = 0 := by
  ext τ
  simp

lemma mem_support_diagPoly {N : BilinearizedPoly L} {δ : ℤ} {τ : ℕ}
    (hτ : τ ∈ (diagPoly N δ).support) :
    0 ≤ (τ : ℤ) + δ ∧ (τ, ((τ : ℤ) + δ).toNat) ∈ N.support := by
  rw [Finsupp.mem_support_iff, diagPoly_apply] at hτ
  by_cases hnonneg : 0 ≤ (τ : ℤ) + δ
  · simp only [hnonneg, ↓reduceIte] at hτ
    exact ⟨hnonneg, Finsupp.mem_support_iff.mpr hτ⟩
  · simp only [hnonneg, ↓reduceIte] at hτ
    exact False.elim (hτ rfl)

/-- The finite set of diagonal offsets $\delta \in \mathbb{Z}$ occurring in the support of $N$. -/
def diagSupport (N : BilinearizedPoly L) : Finset ℤ :=
  N.support.image fun s ↦ (s.2 : ℤ) - (s.1 : ℤ)

theorem diagSupport_def (N : BilinearizedPoly L) :
    diagSupport N = N.support.image (fun s ↦ (s.2 : ℤ) - (s.1 : ℤ)) := by rfl

lemma diagPoly_eq_zero_of_notMem_diagSupport {N : BilinearizedPoly L} {δ : ℤ}
    (hδ : δ ∉ diagSupport N) : diagPoly N δ = 0 := by
  ext τ
  rw [diagPoly_apply, Finsupp.coe_zero, Pi.zero_apply]
  split_ifs with hnonneg
  · by_contra hne
    apply hδ
    rw [diagSupport_def, Finset.mem_image]
    refine ⟨(τ, ((τ : ℤ) + δ).toNat), Finsupp.mem_support_iff.mpr hne, ?_⟩
    dsimp only
    omega
  · rfl

lemma finite_support_diagPoly (N : BilinearizedPoly L) :
    {δ : ℤ | diagPoly N δ ≠ 0}.Finite :=
  (diagSupport N).finite_toSet.subset fun _ hδ ↦
    Finset.mem_coe.mpr (by_contra fun hnot ↦ hδ (diagPoly_eq_zero_of_notMem_diagSupport hnot))

end DiagonalComponents

section ShiftDiagBivar

variable {L : Type*} [AddCommMonoid L]

lemma diagPoly_add (N₁ N₂ : BilinearizedPoly L) (δ : ℤ) :
    diagPoly (N₁ + N₂) δ = diagPoly N₁ δ + diagPoly N₂ δ := by
  ext τ
  simp only [diagPoly_apply, Finsupp.add_apply]
  split_ifs <;> simp

/-- Diagonal embedding of a univariate linearised polynomial $P(Z)$ along offset $\delta \in
\mathbb{Z}$, representing $P(X Y^{q^\delta})$ when $\tau + \delta \ge 0$ for all $\tau \in
\mathrm{Supp}(P)$ (Lemma 4.6, line 1079). -/
noncomputable def shiftDiagBivar (P : LinearizedPoly L) (δ : ℤ) : BilinearizedPoly L :=
  P.sum fun τ c ↦
    if 0 ≤ (τ : ℤ) + δ then Finsupp.single (τ, ((τ : ℤ) + δ).toNat) c else 0

/-- Defining equation for `shiftDiagBivar`. -/
theorem shiftDiagBivar_def (P : LinearizedPoly L) (δ : ℤ) :
    shiftDiagBivar P δ = P.sum fun τ c ↦
      if 0 ≤ (τ : ℤ) + δ then Finsupp.single (τ, ((τ : ℤ) + δ).toNat) c else 0 := by rfl

@[simp, grind =] lemma shiftDiagBivar_apply (P : LinearizedPoly L) (δ : ℤ) (s : ℕ × ℕ) :
    shiftDiagBivar P δ s = if (s.2 : ℤ) - (s.1 : ℤ) = δ then P s.1 else 0 := by
  rw [shiftDiagBivar_def, Finsupp.sum]
  have hsum :
      (∑ τ ∈ P.support,
        if 0 ≤ (τ : ℤ) + δ then Finsupp.single (τ, ((τ : ℤ) + δ).toNat) (P τ) else 0) s =
      ∑ τ ∈ P.support,
        (if 0 ≤ (τ : ℤ) + δ then Finsupp.single (τ, ((τ : ℤ) + δ).toNat) (P τ) else 0) s :=
    map_sum (Finsupp.applyAddHom s) _ P.support
  rw [hsum]
  split_ifs with hdiff
  · have hnonneg : 0 ≤ (s.1 : ℤ) + δ := by omega
    by_cases hs : s.1 ∈ P.support
    · rw [Finset.sum_eq_single s.1]
      · have heq : (s.1, ((s.1 : ℤ) + δ).toNat) = s := Prod.ext rfl (by dsimp only; omega)
        simp [hnonneg, heq]
      · intro τ _ hne
        split_ifs
        · rw [Finsupp.single_apply, ite_eq_right_iff]
          intro hEq
          exact False.elim (hne (congrArg Prod.fst hEq))
        · rfl
      · intro hnot; exact (hnot hs).elim
    · rw [Finsupp.notMem_support_iff.mp hs]
      refine Finset.sum_eq_zero fun τ hτ ↦ ?_
      split_ifs
      · rw [Finsupp.single_apply, ite_eq_right_iff]
        intro hEq
        exact False.elim (hs (congrArg Prod.fst hEq ▸ hτ))
      · rfl
  · refine Finset.sum_eq_zero fun τ _ ↦ ?_
    split_ifs with hnonneg
    · rw [Finsupp.single_apply, ite_eq_right_iff]
      intro hEq
      have h1 : τ = s.1 := (Prod.ext_iff.mp hEq).1
      have h2 : ((τ : ℤ) + δ).toNat = s.2 := (Prod.ext_iff.mp hEq).2
      exact False.elim (hdiff (by omega))
    · rfl

@[simp] lemma shiftDiagBivar_zero (δ : ℤ) :
    shiftDiagBivar (0 : LinearizedPoly L) δ = 0 := by
  ext s
  simp

lemma shiftDiagBivar_add (P₁ P₂ : LinearizedPoly L) (δ : ℤ) :
    shiftDiagBivar (P₁ + P₂) δ = shiftDiagBivar P₁ δ + shiftDiagBivar P₂ δ := by
  ext s
  simp only [shiftDiagBivar_apply, Finsupp.add_apply]
  split_ifs <;> simp

lemma diagPoly_shiftDiagBivar {P : LinearizedPoly L} {δ : ℤ}
    (hdeg : ∀ τ ∈ P.support, 0 ≤ (τ : ℤ) + δ) (δ' : ℤ) :
    diagPoly (shiftDiagBivar P δ) δ' = if δ' = δ then P else 0 := by
  ext τ
  rw [diagPoly_apply]
  split_ifs with hnonneg hEq hEq
  · rw [shiftDiagBivar_apply]
    dsimp only
    split_ifs with hdiff
    · rfl
    · exact False.elim (hdiff (by omega))
  · rw [shiftDiagBivar_apply]
    dsimp only
    split_ifs with hdiff
    · exact False.elim (hEq (by omega))
    · simp
  · subst hEq
    by_contra hne
    have hmem : τ ∈ P.support := Finsupp.mem_support_iff.mpr (Ne.symm hne)
    exact hnonneg (hdeg τ hmem)
  · simp

lemma finsum_shiftDiagBivar_diagPoly (N : BilinearizedPoly L) :
    (∑ᶠ δ : ℤ, shiftDiagBivar (diagPoly N δ) δ) = N := by
  have hsupp : Function.support (fun δ : ℤ ↦ shiftDiagBivar (diagPoly N δ) δ) ⊆
      (diagSupport N : Set ℤ) := by
    intro δ hδ
    rw [Function.mem_support] at hδ
    rw [Finset.mem_coe]
    by_contra hnot
    exact hδ (by rw [diagPoly_eq_zero_of_notMem_diagSupport hnot, shiftDiagBivar_zero])
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  ext ⟨s₁, s₂⟩
  have hsum :
      (∑ δ ∈ diagSupport N, shiftDiagBivar (diagPoly N δ) δ) (s₁, s₂) =
        ∑ δ ∈ diagSupport N, shiftDiagBivar (diagPoly N δ) δ (s₁, s₂) :=
    map_sum (Finsupp.applyAddHom (s₁, s₂)) _ (diagSupport N)
  rw [hsum]
  by_cases hs : (s₁, s₂) ∈ N.support
  · have hmem : (s₂ : ℤ) - (s₁ : ℤ) ∈ diagSupport N :=
      Finset.mem_image.mpr ⟨(s₁, s₂), hs, rfl⟩
    rw [Finset.sum_eq_single ((s₂ : ℤ) - (s₁ : ℤ))]
    · rw [shiftDiagBivar_apply]
      dsimp only
      simp only [↓reduceIte, diagPoly_apply]
      have hnonneg : 0 ≤ (s₁ : ℤ) + ((s₂ : ℤ) - (s₁ : ℤ)) := by omega
      have heq : (s₁, ((s₁ : ℤ) + ((s₂ : ℤ) - (s₁ : ℤ))).toNat) = (s₁, s₂) :=
        Prod.ext rfl (by dsimp only; omega)
      simp only [hnonneg, ↓reduceIte, heq]
    · intro δ _ hne
      rw [shiftDiagBivar_apply]
      dsimp only
      simp [hne.symm]
    · intro hnot; exact (hnot hmem).elim
  · rw [Finsupp.notMem_support_iff.mp hs]
    refine Finset.sum_eq_zero fun δ _ ↦ ?_
    rw [shiftDiagBivar_apply]
    split_ifs with hdiff
    · rw [diagPoly_apply]
      have hnonneg : 0 ≤ (s₁ : ℤ) + δ := by omega
      have heq : (s₁, ((s₁ : ℤ) + δ).toNat) = (s₁, s₂) := Prod.ext rfl (by dsimp only; omega)
      simp only [hnonneg, ↓reduceIte, heq]
      exact Finsupp.notMem_support_iff.mp hs
    · rfl

end ShiftDiagBivar

section DiagonalComposition

variable {F L : Type*} [Field F] [Fintype F] [Field L] [Algebra F L]

lemma shiftDiagBivar_smul (c : L) (P : LinearizedPoly L) (δ : ℤ) :
    shiftDiagBivar (c • P) δ = c • shiftDiagBivar P δ := by
  ext s
  simp only [shiftDiagBivar_apply, Finsupp.smul_apply, smul_eq_mul]
  split_ifs <;> simp

/-- Compatibility of `compBivar` with `shiftDiagBivar` when $P(X Y^{q^\delta})$ is a valid
bilinearised $q$-polynomial, i.e. $\tau + \delta \ge 0$ for all $\tau \in \mathrm{Supp}(P)$
(Lemma 4.6, line 1089). -/
theorem compBivar_shiftDiagBivar (V P : LinearizedPoly L) (δ : ℤ)
    (hdeg : ∀ τ ∈ P.support, 0 ≤ (τ : ℤ) + δ) :
    compBivar F V (shiftDiagBivar P δ) = shiftDiagBivar (compUni F V P) δ := by
  ext ⟨s₁, s₂⟩
  rw [compBivar_apply, shiftDiagBivar_apply]
  dsimp only
  split_ifs with hdiff
  · rw [compUni_apply]
    have hcongr :
        (∑ ℓ ∈ V.support.filter (fun ℓ ↦ ℓ ≤ s₁ ∧ ℓ ≤ s₂),
          V ℓ * (shiftDiagBivar P δ (s₁ - ℓ, s₂ - ℓ)) ^ (Fintype.card F ^ ℓ)) =
        ∑ ℓ ∈ V.support.filter (fun ℓ ↦ ℓ ≤ s₁ ∧ ℓ ≤ s₂),
          V ℓ * P (s₁ - ℓ) ^ (Fintype.card F ^ ℓ) := by
      refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
      rcases Finset.mem_filter.mp hℓ with ⟨_, h1, h2⟩
      rw [shiftDiagBivar_apply]
      dsimp only
      have hdiff' : ((s₂ - ℓ : ℕ) : ℤ) - ((s₁ - ℓ : ℕ) : ℤ) = δ := by omega
      simp only [hdiff', ↓reduceIte]
    rw [hcongr]
    have hsub :
        V.support.filter (fun ℓ ↦ ℓ ≤ s₁ ∧ ℓ ≤ s₂) ⊆ V.support.filter (· ≤ s₁) := by
      intro ℓ hℓ
      rcases Finset.mem_filter.mp hℓ with ⟨hV, h1, _⟩
      exact Finset.mem_filter.mpr ⟨hV, h1⟩
    refine Finset.sum_subset hsub fun ℓ hℓ hnot ↦ ?_
    rcases Finset.mem_filter.mp hℓ with ⟨hV, h1⟩
    have hs₂ : s₂ < ℓ := by
      by_contra h2
      exact hnot (Finset.mem_filter.mpr ⟨hV, h1, Nat.le_of_not_lt h2⟩)
    have hP0 : P (s₁ - ℓ) = 0 := by
      by_contra hne
      have hnonneg := hdeg (s₁ - ℓ) (Finsupp.mem_support_iff.mpr hne)
      omega
    rw [hP0, zero_pow (pow_ne_zero ℓ Fintype.card_ne_zero), mul_zero]
  · refine Finset.sum_eq_zero fun ℓ hℓ ↦ ?_
    rcases Finset.mem_filter.mp hℓ with ⟨_, h1, h2⟩
    rw [shiftDiagBivar_apply]
    dsimp only
    have hne : ((s₂ - ℓ : ℕ) : ℤ) - ((s₁ - ℓ : ℕ) : ℤ) ≠ δ := by omega
    simp only [hne, ↓reduceIte, zero_pow (pow_ne_zero ℓ Fintype.card_ne_zero), mul_zero]

/-- Diagonal components commute with symbolic left composition:
$(V \circ f)_\delta = V \circ f_\delta$. -/
theorem diagPoly_compBivar (V : LinearizedPoly L) (f : BilinearizedPoly L) (δ : ℤ) :
    diagPoly (compBivar F V f) δ = compUni F V (diagPoly f δ) := by
  ext τ
  rw [diagPoly_apply, compUni_apply]
  split_ifs with hnonneg
  · rw [compBivar_apply]
    dsimp only
    set s₂ : ℕ := ((τ : ℤ) + δ).toNat
    have hs₂_int : (s₂ : ℤ) = (τ : ℤ) + δ := Int.toNat_of_nonneg hnonneg
    have hcongr :
        (∑ ℓ ∈ V.support.filter (fun ℓ ↦ ℓ ≤ τ ∧ ℓ ≤ s₂),
          V ℓ * f (τ - ℓ, s₂ - ℓ) ^ (Fintype.card F ^ ℓ)) =
        ∑ ℓ ∈ V.support.filter (fun ℓ ↦ ℓ ≤ τ ∧ ℓ ≤ s₂),
          V ℓ * diagPoly f δ (τ - ℓ) ^ (Fintype.card F ^ ℓ) := by
      refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
      rcases Finset.mem_filter.mp hℓ with ⟨_, h1, h2⟩
      rw [diagPoly_apply]
      have hnonneg' : 0 ≤ ((τ - ℓ : ℕ) : ℤ) + δ := by omega
      have hs₂' : (((τ - ℓ : ℕ) : ℤ) + δ).toNat = s₂ - ℓ := by omega
      simp only [hnonneg', ↓reduceIte, hs₂']
    rw [hcongr]
    have hsub : V.support.filter (fun ℓ ↦ ℓ ≤ τ ∧ ℓ ≤ s₂) ⊆ V.support.filter (· ≤ τ) := by
      intro ℓ hℓ
      rcases Finset.mem_filter.mp hℓ with ⟨hV, h1, _⟩
      exact Finset.mem_filter.mpr ⟨hV, h1⟩
    refine Finset.sum_subset hsub fun ℓ hℓ hnot ↦ ?_
    rcases Finset.mem_filter.mp hℓ with ⟨hV, h1⟩
    have hs₂ : s₂ < ℓ := by
      by_contra h2
      exact hnot (Finset.mem_filter.mpr ⟨hV, h1, Nat.le_of_not_lt h2⟩)
    rw [diagPoly_apply]
    have hneg' : ¬ (0 ≤ ((τ - ℓ : ℕ) : ℤ) + δ) := by omega
    simp only [hneg', ↓reduceIte, zero_pow (pow_ne_zero ℓ Fintype.card_ne_zero), mul_zero]
  · symm
    refine Finset.sum_eq_zero fun ℓ hℓ ↦ ?_
    rcases Finset.mem_filter.mp hℓ with ⟨_, h1⟩
    rw [diagPoly_apply]
    have hneg' : ¬ (0 ≤ ((τ - ℓ : ℕ) : ℤ) + δ) := by omega
    simp only [hneg', ↓reduceIte, zero_pow (pow_ne_zero ℓ Fintype.card_ne_zero), mul_zero]

/-- Diagonal decomposition of $V(f(X, Y))$ along offsets $\delta \in \mathbb{Z}$. -/
theorem compBivar_eq_finsum_diagPoly (V : LinearizedPoly L) (f : BilinearizedPoly L) :
    compBivar F V f = ∑ᶠ δ : ℤ, shiftDiagBivar (compUni F V (diagPoly f δ)) δ := by
  conv_lhs => rw [← finsum_shiftDiagBivar_diagPoly (compBivar F V f)]
  refine finsum_congr fun δ ↦ ?_
  rw [diagPoly_compBivar]

private lemma compBivar_sum_right {ι : Type*} (s : Finset ι) (V : LinearizedPoly L)
    (g : ι → BilinearizedPoly L) :
    compBivar F V (∑ i ∈ s, g i) = ∑ i ∈ s, compBivar F V (g i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, compBivar_add_right, ih]

/-- Reconstruction clause of **Lemma 4.6**:
if $(f_\delta)_{\delta \in \mathbb{Z}}$ is finitely supported with $\tau \ge -\delta$ for all
$\tau \in \mathrm{Supp}(f_\delta)$ and $V \circ f_\delta = N_\delta$, then
$f(X, Y) = \sum_{\delta \in \mathbb{Z}} f_\delta(X Y^{q^\delta})$ satisfies $V \circ f = N$. -/
theorem compBivar_finsum_shiftDiagBivar {V : LinearizedPoly L} {N : BilinearizedPoly L}
    {f_diag : ℤ → LinearizedPoly L}
    (hfin : {δ : ℤ | f_diag δ ≠ 0}.Finite)
    (hdeg : ∀ δ : ℤ, ∀ τ ∈ (f_diag δ).support, -(τ : ℤ) ≤ δ)
    (hcomp : ∀ δ : ℤ, compUni F V (f_diag δ) = diagPoly N δ) :
    compBivar F V (∑ᶠ δ : ℤ, shiftDiagBivar (f_diag δ) δ) = N := by
  have hsupp : Function.support (fun δ : ℤ ↦ shiftDiagBivar (f_diag δ) δ) ⊆ hfin.toFinset := by
    intro δ hδ
    rw [Function.mem_support] at hδ
    rw [Finset.mem_coe, hfin.mem_toFinset]
    by_contra hnot
    rw [Set.mem_ofPred_eq, not_not] at hnot
    exact hδ (by rw [hnot, shiftDiagBivar_zero])
  rw [finsum_eq_sum_of_support_subset _ hsupp, compBivar_sum_right]
  have hterm :
      (∑ δ ∈ hfin.toFinset, compBivar F V (shiftDiagBivar (f_diag δ) δ)) =
        ∑ δ ∈ hfin.toFinset, shiftDiagBivar (diagPoly N δ) δ := by
    refine Finset.sum_congr rfl fun δ _ ↦ ?_
    rw [compBivar_shiftDiagBivar V (f_diag δ) δ (fun τ hτ ↦ by linarith [hdeg δ τ hτ]), hcomp δ]
  rw [hterm, ← finsum_eq_sum_of_support_subset]
  · exact finsum_shiftDiagBivar_diagPoly N
  · intro δ hδ
    rw [Function.mem_support] at hδ
    rw [Finset.mem_coe, hfin.mem_toFinset]
    intro hf0
    have h0 := hcomp δ
    rw [hf0, compUni_zero_right] at h0
    exact hδ (by rw [← h0, shiftDiagBivar_zero])

/-- **Repaired Lemma 4.6**:
$N(X, Y)$ has a left factorisation $V(f(X, Y)) = N(X, Y)$ if and only if there exists a finitely
supported family $(f_\delta(Z))_{\delta \in \mathbb{Z}}$ of univariate linearised $q$-polynomials
whose monomials in $f_\delta$ all have $q$-degree $\tau \ge -\delta$ and satisfy
$V(f_\delta(Z)) = N_\delta(Z)$ for all $\delta \in \mathbb{Z}$. -/
theorem exists_compBivar_eq_iff_diagPoly (V : LinearizedPoly L) (N : BilinearizedPoly L) :
    (∃ f : BilinearizedPoly L, compBivar F V f = N) ↔
      ∃ f_diag : ℤ → LinearizedPoly L,
        {δ : ℤ | f_diag δ ≠ 0}.Finite ∧
        (∀ δ : ℤ, ∀ τ ∈ (f_diag δ).support, -(τ : ℤ) ≤ δ) ∧
        (∀ δ : ℤ, compUni F V (f_diag δ) = diagPoly N δ) := by
  constructor
  · rintro ⟨f, rfl⟩
    refine ⟨diagPoly f, finite_support_diagPoly f, ?_, ?_⟩
    · intro δ τ hτ
      linarith [(mem_support_diagPoly hτ).1]
    · intro δ
      exact (diagPoly_compBivar V f δ).symm
  · rintro ⟨f_diag, hfin, hdeg, hcomp⟩
    exact ⟨∑ᶠ δ : ℤ, shiftDiagBivar (f_diag δ) δ,
      compBivar_finsum_shiftDiagBivar hfin hdeg hcomp⟩

/-- **Counterexample to the literal $q$-degree condition in Lemma 4.6(ii)** (line 1077; see
`## Formalization Notes` in `Papers/arxiv_2604_16105/README.md`): for every $n \ge 1$, taking
$V(Z) = Z$ and $N(X, Y) = X Y$, condition (i) holds for $f(X, Y) = X Y$, yet every family
$(f_\delta)_{\delta \in \mathbb{Z}}$ satisfying $V(f_\delta) = N_\delta$ has
$0 \in \mathrm{Supp}(f_0)$, violating the printed lower bound $\tau \ge n - \delta$ at
$\delta = 0$. -/
theorem lemma4_8_counterexample {n : ℕ} (hn : 1 ≤ n) :
    let V : LinearizedPoly L := Finsupp.single 0 1
    let N : BilinearizedPoly L := Finsupp.single (0, 0) 1
    (∃ f : BilinearizedPoly L, compBivar F V f = N) ∧
      ∀ f_diag : ℤ → LinearizedPoly L,
        (∀ δ : ℤ, compUni F V (f_diag δ) = diagPoly N δ) →
        ∃ δ : ℤ, ∃ τ ∈ (f_diag δ).support, ¬ ((n : ℤ) - δ ≤ (τ : ℤ)) := by
  intro V N
  refine ⟨⟨N, compBivar_one_left N⟩, fun f_diag hcomp ↦ ?_⟩
  have h0 := hcomp 0
  rw [show V = Finsupp.single 0 (1 : L) from rfl, compUni_one_left] at h0
  refine ⟨0, 0, ?_, by omega⟩
  rw [h0, Finsupp.mem_support_iff, diagPoly_apply]
  simp [N]

end DiagonalComposition

/-! ### Appendix B: Lemma B.1, Equation (24), and Algorithm 8 -/

section MinimumQDeg

variable {L : Type*} [Zero L]

/-- Minimum $q$-degree $\ell_{\min} = \min \{\ell \mid v_\ell \ne 0\}$ of a univariate linearised
$q$-polynomial $V(Z) \in \mathscr{M}_{q, L}[Z]$ (totalized to $0$ when $V = 0$; Lemma B.1, line
1908). -/
def minQDeg (V : LinearizedPoly L) : ℕ :=
  if h : V.support.Nonempty then V.support.min' h else 0

/-- Defining equation for `minQDeg`. -/
theorem minQDeg_def (V : LinearizedPoly L) :
    minQDeg V = if h : V.support.Nonempty then V.support.min' h else 0 := by rfl

@[simp] lemma minQDeg_zero : minQDeg (0 : LinearizedPoly L) = 0 := by
  simp [minQDeg_def]

lemma minQDeg_mem_support {V : LinearizedPoly L} (hV : V ≠ 0) :
    minQDeg V ∈ V.support := by
  have hne : V.support.Nonempty := Finsupp.support_nonempty_iff.mpr hV
  rw [minQDeg_def]
  split_ifs
  exact Finset.min'_mem V.support hne

lemma minQDeg_le_of_mem_support {V : LinearizedPoly L} {ℓ : ℕ} (hℓ : ℓ ∈ V.support) :
    minQDeg V ≤ ℓ := by
  have hne : V.support.Nonempty := ⟨ℓ, hℓ⟩
  rw [minQDeg_def]
  split_ifs
  exact Finset.min'_le V.support ℓ hℓ

lemma coeff_minQDeg_ne_zero {V : LinearizedPoly L} (hV : V ≠ 0) :
    V (minQDeg V) ≠ 0 :=
  Finsupp.mem_support_iff.mp (minQDeg_mem_support hV)

end MinimumQDeg

section LeftFactorizationAlgorithm

variable {F L : Type*} [Field F] [Fintype F] [Field L] [Algebra F L]

lemma minQDeg_le_qDeg {V : LinearizedPoly L} : minQDeg V ≤ qDeg V := by
  by_cases hV : V = 0
  · simp [hV]
  · exact le_qDeg_of_mem_support (minQDeg_mem_support hV)

variable [FiniteDimensional F L]

variable (F) in
/-- Inverse $q^\ell$-th power $F$-algebra automorphism $u \mapsto u^{1 / q^\ell}$ on a finite
extension $L / F$ (Appendix B, line 1904). -/
noncomputable def invFrobPow (ℓ : ℕ) : L ≃ₐ[F] L :=
  (frobEquiv (F := F)).symm ^ ℓ

variable (F L) in
/-- Defining equation for `invFrobPow`. -/
theorem invFrobPow_def (ℓ : ℕ) :
    (invFrobPow F ℓ : L ≃ₐ[F] L) = (frobEquiv (F := F)).symm ^ ℓ := by rfl

variable (F) in
@[simp] lemma invFrobPow_pow_card_pow (ℓ : ℕ) (x : L) :
    invFrobPow F ℓ (x ^ (Fintype.card F ^ ℓ)) = x := by
  rw [invFrobPow_def]
  induction ℓ generalizing x with
  | zero => simp
  | succ ℓ ih =>
    rw [pow_succ', AlgEquiv.mul_apply, pow_succ', pow_mul, ih (x ^ Fintype.card F),
      ← frobEquiv_apply (F := F), (frobEquiv (F := F)).symm_apply_apply]

variable (F) in
lemma pow_card_pow_invFrobPow (ℓ : ℕ) (y : L) :
    (invFrobPow F ℓ y) ^ (Fintype.card F ^ ℓ) = y := by
  rw [invFrobPow_def]
  induction ℓ generalizing y with
  | zero => simp
  | succ ℓ ih =>
    rw [pow_succ, AlgEquiv.mul_apply, pow_succ, pow_mul,
      ih ((frobEquiv (F := F)).symm y), ← frobEquiv_apply (F := F),
      (frobEquiv (F := F)).apply_symm_apply]

/-- **Lemma B.1 (`\label{label:AlgoFindf}`, Equation (24))**: For non-zero $V(Z)$ with minimum
$q$-degree $\ell_{\min} = \mathrm{minQDeg}(V)$ and $q$-degree $t = \mathrm{qDeg}(V)$,
$\mathrm{Supp}(f) \subseteq \mathcal{S}$, and $N = V \circ f$, every coefficient $f_s$ ($s \in
\mathcal{S}$) satisfies
$$f_s = \left( v_{\ell_{\min}}^{-1} \left( n_{s + \ell_{\min}} -
\sum_{\substack{\ell \in \llbracket \ell_{\min} + 1, t \rrbracket \\
s + \ell_{\min} - \ell \in \mathcal{S}}}
v_\ell f_{s + \ell_{\min} - \ell}^{q^\ell} \right) \right)^{1 / q^{\ell_{\min}}}.$$ -/
theorem coeff_eq_invFrobPow_of_compBivar {S : Finset (ℕ × ℕ)} {V : LinearizedPoly L}
    {f N : BilinearizedPoly L} (hV : V ≠ 0) (hf : f.support ⊆ S)
    (hN : N = compBivar F V f) {s : ℕ × ℕ} (hs : s ∈ S) :
    let ℓmin := minQDeg V
    let t := qDeg V
    f s = invFrobPow F ℓmin ((V ℓmin)⁻¹ *
      (N (s.1 + ℓmin, s.2 + ℓmin) -
        ∑ ℓ ∈ (Finset.Icc (ℓmin + 1) t).filter
          (fun ℓ ↦ ℓ ≤ s.1 + ℓmin ∧ ℓ ≤ s.2 + ℓmin ∧
            (s.1 + ℓmin - ℓ, s.2 + ℓmin - ℓ) ∈ S),
          V ℓ * (f (s.1 + ℓmin - ℓ, s.2 + ℓmin - ℓ)) ^ (Fintype.card F ^ ℓ))) := by
  intro ℓmin t
  have hV_sub : V.support ⊆ Finset.Icc ℓmin t := fun ℓ hℓ ↦
    Finset.mem_Icc.mpr ⟨minQDeg_le_of_mem_support hℓ, le_qDeg_of_mem_support hℓ⟩
  have hN_apply : N (s.1 + ℓmin, s.2 + ℓmin) =
      ∑ ℓ ∈ (Finset.Icc ℓmin t).filter
        (fun ℓ ↦ ℓ ≤ s.1 + ℓmin ∧ ℓ ≤ s.2 + ℓmin ∧
          (s.1 + ℓmin - ℓ, s.2 + ℓmin - ℓ) ∈ S),
        V ℓ * (f (s.1 + ℓmin - ℓ, s.2 + ℓmin - ℓ)) ^ (Fintype.card F ^ ℓ) := by
    rw [hN]
    exact compBivar_apply_eq_sum hV_sub hf (s.1 + ℓmin, s.2 + ℓmin)
  let A : Finset ℕ := (Finset.Icc ℓmin t).filter
    (fun ℓ ↦ ℓ ≤ s.1 + ℓmin ∧ ℓ ≤ s.2 + ℓmin ∧
      (s.1 + ℓmin - ℓ, s.2 + ℓmin - ℓ) ∈ S)
  let B : Finset ℕ := (Finset.Icc (ℓmin + 1) t).filter
    (fun ℓ ↦ ℓ ≤ s.1 + ℓmin ∧ ℓ ≤ s.2 + ℓmin ∧
      (s.1 + ℓmin - ℓ, s.2 + ℓmin - ℓ) ∈ S)
  have hℓmin_mem : ℓmin ∈ A := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, minQDeg_le_qDeg⟩, ?_⟩
    refine ⟨Nat.le_add_left _ _, Nat.le_add_left _ _, ?_⟩
    simpa [Nat.add_sub_cancel] using hs
  have hAer : A.erase ℓmin = B := by
    ext ℓ
    simp only [Finset.mem_erase, A, B, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hne, ⟨hle, hle_t⟩, hrest⟩
      exact ⟨⟨by omega, hle_t⟩, hrest⟩
    · rintro ⟨⟨hle, hle_t⟩, hrest⟩
      exact ⟨by omega, ⟨by omega, hle_t⟩, hrest⟩
  have hsplit := Finset.add_sum_erase A
    (fun ℓ ↦ V ℓ * (f (s.1 + ℓmin - ℓ, s.2 + ℓmin - ℓ)) ^ (Fintype.card F ^ ℓ)) hℓmin_mem
  rw [hAer] at hsplit
  have hN_eq : N (s.1 + ℓmin, s.2 + ℓmin) =
      V ℓmin * (f s) ^ (Fintype.card F ^ ℓmin) +
        ∑ ℓ ∈ B, V ℓ * (f (s.1 + ℓmin - ℓ, s.2 + ℓmin - ℓ)) ^ (Fintype.card F ^ ℓ) := by
    rw [hN_apply, ← hsplit]
    simp
  have hV_ne : V ℓmin ≠ 0 := coeff_minQDeg_ne_zero hV
  have hpow : (f s) ^ (Fintype.card F ^ ℓmin) =
      (V ℓmin)⁻¹ * (N (s.1 + ℓmin, s.2 + ℓmin) -
        ∑ ℓ ∈ B, V ℓ * (f (s.1 + ℓmin - ℓ, s.2 + ℓmin - ℓ)) ^ (Fintype.card F ^ ℓ)) := by
    rw [hN_eq, add_sub_cancel_right, inv_mul_cancel_left₀ hV_ne]
  rw [← hpow, invFrobPow_pow_card_pow]

variable (F) in
private noncomputable def algLeftFactorCoeff
    (S : Finset (ℕ × ℕ)) (V : LinearizedPoly L) (N : BilinearizedPoly L)
    (s : ℕ × ℕ) : L :=
  let ℓmin := minQDeg V
  let t := qDeg V
  if s ∈ S then
    invFrobPow F ℓmin ((V ℓmin)⁻¹ *
      (N (s.1 + ℓmin, s.2 + ℓmin) -
        ∑ ℓ ∈ ((Finset.Icc (ℓmin + 1) t).filter
          (fun ℓ ↦ ℓ ≤ s.1 + ℓmin ∧ ℓ ≤ s.2 + ℓmin ∧
            (s.1 + ℓmin - ℓ, s.2 + ℓmin - ℓ) ∈ S)).attach,
          V ℓ.1 * (algLeftFactorCoeff S V N
            (s.1 + ℓmin - ℓ.1, s.2 + ℓmin - ℓ.1)) ^ (Fintype.card F ^ ℓ.1)))
  else 0
termination_by s.2
decreasing_by
  have hmem := Finset.mem_filter.mp ℓ.2
  have hIcc := Finset.mem_Icc.mp hmem.1
  omega

private lemma algLeftFactorCoeff_eq
    (S : Finset (ℕ × ℕ)) (V : LinearizedPoly L) (N : BilinearizedPoly L)
    {s : ℕ × ℕ} (hs : s ∈ S) :
    let ℓmin := minQDeg V
    let t := qDeg V
    algLeftFactorCoeff F S V N s =
      invFrobPow F ℓmin ((V ℓmin)⁻¹ *
        (N (s.1 + ℓmin, s.2 + ℓmin) -
          ∑ ℓ ∈ (Finset.Icc (ℓmin + 1) t).filter
            (fun ℓ ↦ ℓ ≤ s.1 + ℓmin ∧ ℓ ≤ s.2 + ℓmin ∧
              (s.1 + ℓmin - ℓ, s.2 + ℓmin - ℓ) ∈ S),
            V ℓ * (algLeftFactorCoeff F S V N
              (s.1 + ℓmin - ℓ, s.2 + ℓmin - ℓ)) ^ (Fintype.card F ^ ℓ))) := by
  intro ℓmin t
  dsimp only [ℓmin, t]
  conv_lhs => rw [algLeftFactorCoeff]
  simp only [hs, ↓reduceIte]
  congr 2
  rw [Finset.sum_attach
    ((Finset.Icc (minQDeg V + 1) (qDeg V)).filter
      (fun ℓ ↦ ℓ ≤ s.1 + minQDeg V ∧ ℓ ≤ s.2 + minQDeg V ∧
        (s.1 + minQDeg V - ℓ, s.2 + minQDeg V - ℓ) ∈ S))
    (fun ℓ ↦ V ℓ * (algLeftFactorCoeff F S V N
      (s.1 + minQDeg V - ℓ, s.2 + minQDeg V - ℓ)) ^ (Fintype.card F ^ ℓ))]

private lemma algLeftFactorCoeff_zero
    (S : Finset (ℕ × ℕ)) (V : LinearizedPoly L) (s : ℕ × ℕ) :
    algLeftFactorCoeff F S V 0 s = 0 := by
  suffices h : ∀ k : ℕ, ∀ s' : ℕ × ℕ, s'.2 < k → algLeftFactorCoeff F S V 0 s' = 0 from
    h (s.2 + 1) s (Nat.lt_succ_self s.2)
  intro k
  induction k with
  | zero => intro s' hs'; exact absurd hs' (Nat.not_lt_zero _)
  | succ k ih =>
    intro s' hs'
    by_cases hmem : s' ∈ S
    · rw [algLeftFactorCoeff_eq S V 0 hmem]
      have hsum :
          (∑ ℓ ∈ (Finset.Icc (minQDeg V + 1) (qDeg V)).filter
            (fun ℓ ↦ ℓ ≤ s'.1 + minQDeg V ∧ ℓ ≤ s'.2 + minQDeg V ∧
              (s'.1 + minQDeg V - ℓ, s'.2 + minQDeg V - ℓ) ∈ S),
            V ℓ * (algLeftFactorCoeff F S V 0
              (s'.1 + minQDeg V - ℓ, s'.2 + minQDeg V - ℓ)) ^ (Fintype.card F ^ ℓ)) = 0 := by
        refine Finset.sum_eq_zero fun ℓ hℓ ↦ ?_
        have hf := Finset.mem_filter.mp hℓ
        have hIcc := Finset.mem_Icc.mp hf.1
        rw [ih (s'.1 + minQDeg V - ℓ, s'.2 + minQDeg V - ℓ) (by dsimp only; omega),
          zero_pow (pow_ne_zero ℓ Fintype.card_ne_zero), mul_zero]
      simp [hsum]
    · conv_lhs => rw [algLeftFactorCoeff]
      simp [hmem]

variable (F) in
/-- **Algorithm 8**: Left factorisation of a bilinearised
$q$-polynomial $N(X, Y)$ by a univariate linearised $q$-polynomial $V(Z)$ over a target support
$\mathcal{S} \subseteq \mathbb{N}_0^2$, returning $0$ when $V = 0$ or $N = 0$ and otherwise
computing coefficients via Equation (24) in increasing order of the second coordinate $\tau = s_2$
along each diagonal $\delta = s_1 - s_2$. -/
noncomputable def algLeftFactor (S : Finset (ℕ × ℕ)) (V : LinearizedPoly L)
    (N : BilinearizedPoly L) : BilinearizedPoly L := by
  classical
  exact if V = 0 ∨ N = 0 then 0
  else
    Finsupp.onFinset S (fun s ↦ if s ∈ S then algLeftFactorCoeff F S V N s else 0)
      fun _ hs ↦ by_contra fun hnot ↦ hs (by simp [hnot])

@[simp] lemma algLeftFactor_zero_left (S : Finset (ℕ × ℕ)) (N : BilinearizedPoly L) :
    algLeftFactor F S 0 N = 0 := by
  classical
  change (if (0 : LinearizedPoly L) = 0 ∨ N = 0 then 0 else _) = 0
  simp

@[simp] lemma algLeftFactor_zero_right (S : Finset (ℕ × ℕ)) (V : LinearizedPoly L) :
    algLeftFactor F S V 0 = 0 := by
  classical
  change (if V = 0 ∨ (0 : BilinearizedPoly L) = 0 then 0 else _) = 0
  simp

lemma supp_algLeftFactor_subset (S : Finset (ℕ × ℕ)) (V : LinearizedPoly L)
    (N : BilinearizedPoly L) :
    (algLeftFactor F S V N).support ⊆ S := by
  classical
  change (if V = 0 ∨ N = 0 then (0 : BilinearizedPoly L) else _).support ⊆ S
  split_ifs
  · simp
  · exact Finsupp.support_onFinset_subset

lemma algLeftFactor_apply_eq {S : Finset (ℕ × ℕ)} {V : LinearizedPoly L}
    {N : BilinearizedPoly L} (hV : V ≠ 0) (hN : N ≠ 0) {s : ℕ × ℕ} (hs : s ∈ S) :
    let ℓmin := minQDeg V
    let t := qDeg V
    algLeftFactor F S V N s =
      invFrobPow F ℓmin ((V ℓmin)⁻¹ *
        (N (s.1 + ℓmin, s.2 + ℓmin) -
          ∑ ℓ ∈ (Finset.Icc (ℓmin + 1) t).filter
            (fun ℓ ↦ ℓ ≤ s.1 + ℓmin ∧ ℓ ≤ s.2 + ℓmin ∧
              (s.1 + ℓmin - ℓ, s.2 + ℓmin - ℓ) ∈ S),
            V ℓ * (algLeftFactor F S V N
              (s.1 + ℓmin - ℓ, s.2 + ℓmin - ℓ)) ^ (Fintype.card F ^ ℓ))) := by
  classical
  intro ℓmin t
  have hcond : ¬ (V = 0 ∨ N = 0) := by push Not; exact ⟨hV, hN⟩
  have hval : ∀ x ∈ S, algLeftFactor F S V N x = algLeftFactorCoeff F S V N x := by
    intro x hx
    change (if V = 0 ∨ N = 0 then (0 : BilinearizedPoly L) else _) x = _
    simp [hcond, hx]
  rw [hval s hs, algLeftFactorCoeff_eq S V N hs]
  congr 3
  refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
  have hmem := (Finset.mem_filter.mp hℓ).2.2.2
  rw [hval _ hmem]

private lemma algLeftFactorCoeff_compBivar {S : Finset (ℕ × ℕ)} {V : LinearizedPoly L}
    {f : BilinearizedPoly L} (hV : V ≠ 0) (hf : f.support ⊆ S) :
    ∀ s ∈ S, algLeftFactorCoeff F S V (compBivar F V f) s = f s := by
  suffices h : ∀ k : ℕ, ∀ s : ℕ × ℕ, s.2 < k → s ∈ S →
      algLeftFactorCoeff F S V (compBivar F V f) s = f s from
    fun s hs ↦ h (s.2 + 1) s (Nat.lt_succ_self s.2) hs
  intro k
  induction k with
  | zero => intro s hs; exact absurd hs (Nat.not_lt_zero _)
  | succ k ih =>
    intro s hs_lt hs
    rw [algLeftFactorCoeff_eq S V (compBivar F V f) hs]
    have hsum :
        (∑ ℓ ∈ (Finset.Icc (minQDeg V + 1) (qDeg V)).filter
          (fun ℓ ↦ ℓ ≤ s.1 + minQDeg V ∧ ℓ ≤ s.2 + minQDeg V ∧
            (s.1 + minQDeg V - ℓ, s.2 + minQDeg V - ℓ) ∈ S),
          V ℓ * (algLeftFactorCoeff F S V (compBivar F V f)
            (s.1 + minQDeg V - ℓ, s.2 + minQDeg V - ℓ)) ^ (Fintype.card F ^ ℓ)) =
        ∑ ℓ ∈ (Finset.Icc (minQDeg V + 1) (qDeg V)).filter
          (fun ℓ ↦ ℓ ≤ s.1 + minQDeg V ∧ ℓ ≤ s.2 + minQDeg V ∧
            (s.1 + minQDeg V - ℓ, s.2 + minQDeg V - ℓ) ∈ S),
          V ℓ * (f (s.1 + minQDeg V - ℓ, s.2 + minQDeg V - ℓ)) ^ (Fintype.card F ^ ℓ) := by
      refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
      have hfilt := Finset.mem_filter.mp hℓ
      have hIcc := Finset.mem_Icc.mp hfilt.1
      rw [ih (s.1 + minQDeg V - ℓ, s.2 + minQDeg V - ℓ) (by dsimp only; omega) hfilt.2.2.2]
    rw [hsum, ← coeff_eq_invFrobPow_of_compBivar hV hf rfl hs]

/-- **Soundness of Algorithm 8 for Problem 4.5**: for any non-zero univariate linearised
polynomial $V(Z)$ and
any $f(X, Y)$ with $\mathrm{Supp}(f) \subseteq \mathcal{S}$, `algLeftFactor` exactly recovers
$f$ from $V \circ f$. -/
theorem algLeftFactor_compBivar (S : Finset (ℕ × ℕ)) {V : LinearizedPoly L}
    {f : BilinearizedPoly L} (hV : V ≠ 0) (hf : f.support ⊆ S) :
    algLeftFactor F S V (compBivar F V f) = f := by
  classical
  have hall : ∀ s ∈ S, algLeftFactorCoeff F S V (compBivar F V f) s = f s :=
    algLeftFactorCoeff_compBivar hV hf
  by_cases hN : compBivar F V f = 0
  · rw [hN, algLeftFactor_zero_right]
    ext s
    rw [Finsupp.coe_zero, Pi.zero_apply]
    by_cases hs : s ∈ S
    · have hs' := hall s hs
      rw [hN, algLeftFactorCoeff_zero] at hs'
      exact hs'
    · exact (Finsupp.notMem_support_iff.mp fun hsupp ↦ hs (hf hsupp)).symm
  · have hcond : ¬ (V = 0 ∨ compBivar F V f = 0) := by push Not; exact ⟨hV, hN⟩
    ext s
    change (if V = 0 ∨ compBivar F V f = 0 then (0 : BilinearizedPoly L) else _) s = f s
    simp only [hcond, ↓reduceIte, Finsupp.onFinset_apply]
    by_cases hs : s ∈ S
    · simp only [hs, ↓reduceIte, hall s hs]
    · simp only [hs, ↓reduceIte]
      exact (Finsupp.notMem_support_iff.mp fun hsupp ↦ hs (hf hsupp)).symm

/-- Uniqueness of left factorisation: for non-zero $V(Z)$, the map $f \mapsto V \circ f$ is
injective on $\mathscr{M}_{q, L}[X, Y]$. -/
theorem compBivar_inj_of_ne_zero {V : LinearizedPoly L} (hV : V ≠ 0) :
    Function.Injective (compBivar F V) := by
  intro f₁ f₂ hEq
  let S : Finset (ℕ × ℕ) := f₁.support ∪ f₂.support
  have h1 : algLeftFactor F S V (compBivar F V f₁) = f₁ :=
    algLeftFactor_compBivar S hV Finset.subset_union_left
  have h2 : algLeftFactor F S V (compBivar F V f₂) = f₂ :=
    algLeftFactor_compBivar S hV Finset.subset_union_right
  rw [← h1, ← h2, hEq]

end LeftFactorizationAlgorithm

section ExampleB2

variable {F L : Type*} [Field F] [Fintype F] [Field L] [Algebra F L]

/-- Example B.2: $V(Z) = Z^q + Z$. -/
noncomputable def exampleB2_V : LinearizedPoly L :=
  Finsupp.single 1 1 + Finsupp.single 0 1

/-- Example B.2: $f(X, Y) = a X^q Y^q + b X^q Y + c X Y^q + d X Y$. -/
noncomputable def exampleB2_f (a b c d : L) : BilinearizedPoly L :=
  Finsupp.single (1, 1) a + Finsupp.single (1, 0) b +
    Finsupp.single (0, 1) c + Finsupp.single (0, 0) d

/-- Example B.2: target support $\mathcal{S} = \llbracket 0, 1 \rrbracket^2$. -/
def exampleB2_S : Finset (ℕ × ℕ) :=
  Finset.Iic 1 ×ˢ Finset.Iic 1

lemma exampleB2_V_ne_zero : (exampleB2_V (L := L)) ≠ 0 := by
  intro h
  have h0 : (exampleB2_V (L := L)) 0 = 0 := by rw [h]; rfl
  simp [exampleB2_V] at h0

lemma exampleB2_f_supp (a b c d : L) :
    (exampleB2_f a b c d).support ⊆ exampleB2_S := by
  intro ⟨x, y⟩ hxy
  rw [Finsupp.mem_support_iff] at hxy
  have hxy' : x ≤ 1 ∧ y ≤ 1 := by
    by_contra hnot
    apply hxy
    simp only [exampleB2_f, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply,
      Prod.mk.injEq]
    have hx : ¬ (1 = x ∧ 1 = y) := fun ⟨h1, h2⟩ ↦ hnot ⟨by omega, by omega⟩
    have hx2 : ¬ (1 = x ∧ 0 = y) := fun ⟨h1, h2⟩ ↦ hnot ⟨by omega, by omega⟩
    have hx3 : ¬ (0 = x ∧ 1 = y) := fun ⟨h1, h2⟩ ↦ hnot ⟨by omega, by omega⟩
    have hx4 : ¬ (0 = x ∧ 0 = y) := fun ⟨h1, h2⟩ ↦ hnot ⟨by omega, by omega⟩
    simp [hx, hx2, hx3, hx4]
  exact Finset.mem_product.mpr ⟨Finset.mem_Iic.mpr hxy'.1, Finset.mem_Iic.mpr hxy'.2⟩

/-- **Example B.2 (lines 1923–1925)**: Expansion of $(Z^q + Z) \circ
(a X^q Y^q + b X^q Y + c X Y^q + d X Y)$ as
$a^q X^{q^2} Y^{q^2} + b^q X^{q^2} Y^q + c^q X^q Y^{q^2} + (a + d^q) X^q Y^q +
b X^q Y + c X Y^q + d X Y$. -/
theorem exampleB2_compBivar (a b c d : L) :
    compBivar F exampleB2_V (exampleB2_f a b c d) =
      Finsupp.single (2, 2) (a ^ Fintype.card F) +
        Finsupp.single (2, 1) (b ^ Fintype.card F) +
        Finsupp.single (1, 2) (c ^ Fintype.card F) +
        Finsupp.single (1, 1) (a + d ^ Fintype.card F) +
        Finsupp.single (1, 0) b +
        Finsupp.single (0, 1) c +
        Finsupp.single (0, 0) d := by
  rw [exampleB2_V, compBivar_add_left, compBivar_single_left, one_smul, compBivar_one_left]
  rw [exampleB2_f, map_add, map_add, map_add]
  simp only [frobPowBivar_single, diagShift_apply, pow_one, Nat.reduceAdd, zero_add,
    Finsupp.single_add]
  abel

/-- **Example B.2 (lines 1923–1925)**: `algLeftFactor` recovers
$f(X, Y) = a X^q Y^q + b X^q Y + c X Y^q + d X Y$ from $N = (Z^q + Z) \circ f$ on
$\mathcal{S} = \llbracket 0, 1 \rrbracket^2$. -/
theorem exampleB2_algLeftFactor [FiniteDimensional F L] (a b c d : L) :
    algLeftFactor F exampleB2_S exampleB2_V (compBivar F exampleB2_V (exampleB2_f a b c d)) =
      exampleB2_f a b c d :=
  algLeftFactor_compBivar exampleB2_S exampleB2_V_ne_zero (exampleB2_f_supp a b c d)

end ExampleB2

end Papers.arxiv_2604_16105

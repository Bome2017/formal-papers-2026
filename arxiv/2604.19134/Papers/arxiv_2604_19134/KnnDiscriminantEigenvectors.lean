module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sho Kubota, Kiyoto Yoshino, "Arc search in
   graphs via Szegedy walks", arXiv:2604.19134 (v1), https://arxiv.org/abs/2604.19134v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_19134.KnnGraph

/-!
# Eigenvectors of $T_{\sigma_a}$ and Boundary Images on $K_{n,n}$

Formalizes the principal eigenvector $\mathbf{f}$ (Eq. (5.1) at `main_02.tex:754`), the remaining
non-zero and zero eigenvalue branches of $T_{\sigma_a}$ in Theorem 5.3, and Lemma 5.5 from Section 5
of Sho Kubota and Kiyoto Yoshino, *Arc search in graphs via Szegedy walks* (`arXiv:2604.19134v1`,
`main_02.tex`).

## Main declarations

- **Principal eigenvector $\mathbf{f}$ (Eq. (5.1))**: `knnPrincipalEigenvectorReal`,
  `knnPrincipalEigenvector`, `sum_norm_sq_knnPrincipalEigenvector_eq_one`,
  `discriminantMatrix_knnGraph_mulVec_knnPrincipalEigenvector`.
- **Remaining eigenspaces of $T_{\sigma_a}$**: `knnBipartiteSignFlip`,
  `discriminantMatrix_knnGraph_mulVec_bipartiteSignFlip`,
  `discriminantMatrix_knnGraph_mulVec_bipartiteSignFlip_principal`, `knnSecondEigenvector`,
  `discriminantMatrix_knnGraph_mulVec_knnSecondEigenvector`,
  `discriminantMatrix_knnGraph_mulVec_bipartiteSignFlip_second`,
  `discriminantMatrix_knnGraph_mulVec_eq_zero_of_orth`.
- **Lemma 5.5**:
  `signedBoundary_conjTranspose_knnGraph_mulVec_knnPrincipalEigenvector`,
  `groverShift_mul_signedBoundary_conjTranspose_knnGraph_mulVec_principal`.

## Source correspondence

- Section 5 (`main_02.tex:744–825`): Theorem 5.3 and Eq. (5.1) (`main_02.tex:744–768`)
  eigenvector equations and Lemma 5.5 (`main_02.tex:794–824`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_19134

open Finset Matrix SimpleGraph

/-! ### 1. Principal Eigenvector $\mathbf{f}$ and Eigenvalue Branches of $T_{\sigma_a}$ -/

section Eigenbranches

/-- The real normalized principal eigenvector $\mathbf{f} \in \mathbb{R}^{V(K_{n,n})}$ of
$T_{\sigma_a}$ associated with the largest eigenvalue $\lambda(n)$:
$\mathbf{f}_x = \frac{1}{\sqrt{\Delta - n\sqrt{\Delta}}} \frac{-n + \sqrt{\Delta}}{2}$ if
$x \in \{o(a), t(a)\}$, and $\frac{1}{\sqrt{\Delta - n\sqrt{\Delta}}}$ otherwise. -/
@[nolint defsWithUnderscore]
noncomputable def knnPrincipalEigenvectorReal {n : ℕ} (a : (knnGraph n).Dart)
    (x : Fin n ⊕ Fin n) : ℝ :=
  (1 / Real.sqrt (knnDiscriminant n - (n : ℝ) * Real.sqrt (knnDiscriminant n))) *
    if x = a.fst ∨ x = a.snd then (-(n : ℝ) + Real.sqrt (knnDiscriminant n)) / 2 else 1

/-- Definitional expansion of `knnPrincipalEigenvectorReal`. -/
theorem knnPrincipalEigenvectorReal_def {n : ℕ} (a : (knnGraph n).Dart) (x : Fin n ⊕ Fin n) :
    knnPrincipalEigenvectorReal a x =
      (1 / Real.sqrt (knnDiscriminant n - (n : ℝ) * Real.sqrt (knnDiscriminant n))) *
        if x = a.fst ∨ x = a.snd then (-(n : ℝ) + Real.sqrt (knnDiscriminant n)) / 2 else 1 := by
  rfl

/-- The complex-valued normalized principal eigenvector $\mathbf{f} \in \mathbb{C}^{V(K_{n,n})}$
of $T_{\sigma_a}$ associated with the largest eigenvalue $\lambda(n)$. -/
@[nolint defsWithUnderscore]
noncomputable def knnPrincipalEigenvector {n : ℕ} (a : (knnGraph n).Dart)
    (x : Fin n ⊕ Fin n) : ℂ :=
  (knnPrincipalEigenvectorReal a x : ℂ)

/-- Definitional expansion of `knnPrincipalEigenvector`. -/
theorem knnPrincipalEigenvector_def {n : ℕ} (a : (knnGraph n).Dart) (x : Fin n ⊕ Fin n) :
    knnPrincipalEigenvector a x =
      ((1 / Real.sqrt (knnDiscriminant n - (n : ℝ) * Real.sqrt (knnDiscriminant n)) : ℝ) : ℂ) *
        if x = a.fst ∨ x = a.snd then
          (((-(n : ℝ) + Real.sqrt (knnDiscriminant n)) / 2 : ℝ) : ℂ)
        else 1 := by
  dsimp [knnPrincipalEigenvector, knnPrincipalEigenvectorReal]
  split_ifs <;> push_cast <;> ring

@[simp, grind =]
theorem knnPrincipalEigenvector_apply {n : ℕ} (a : (knnGraph n).Dart) (x : Fin n ⊕ Fin n) :
    knnPrincipalEigenvector a x = (knnPrincipalEigenvectorReal a x : ℂ) := by rfl

/-- For `2 ≤ n`, the principal eigenvector $\mathbf{f}$ is unit-norm normalized:
$\sum_{x \in V(K_{n,n})} \|\mathbf{f}_x\|^2 = 1$. -/
theorem sum_norm_sq_knnPrincipalEigenvector_eq_one {n : ℕ} (hn : 2 ≤ n)
    (a : (knnGraph n).Dart) :
    ∑ x : Fin n ⊕ Fin n, ‖knnPrincipalEigenvector a x‖ ^ 2 = 1 := by
  have hsub : 0 < knnDiscriminant n - (n : ℝ) * Real.sqrt (knnDiscriminant n) :=
    knnDiscriminant_sub_mul_sqrt_pos hn
  have hsqD : Real.sqrt (knnDiscriminant n) ^ 2 = (n : ℝ) ^ 2 + 4 * (n : ℝ) - 4 := by
    rw [Real.sq_sqrt (knnDiscriminant_pos hn).le, knnDiscriminant_def]
  let c : ℝ := 1 / Real.sqrt (knnDiscriminant n - (n : ℝ) * Real.sqrt (knnDiscriminant n))
  let α : ℝ := (-(n : ℝ) + Real.sqrt (knnDiscriminant n)) / 2
  have hc2 : c ^ 2 = 1 / (knnDiscriminant n - (n : ℝ) * Real.sqrt (knnDiscriminant n)) := by
    dsimp [c]; rw [div_pow, one_pow, Real.sq_sqrt hsub.le]
  have hpt (x : Fin n ⊕ Fin n) :
      ‖knnPrincipalEigenvector a x‖ ^ 2 =
        if x = a.fst ∨ x = a.snd then c ^ 2 * α ^ 2 else c ^ 2 := by
    rw [knnPrincipalEigenvector_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      knnPrincipalEigenvectorReal_def]
    split_ifs <;> { dsimp [c, α]; ring }
  simp_rw [hpt]
  rw [Fintype.sum_sum_type]
  simp only [inl_eq_fst_or_snd_iff, inr_eq_fst_or_snd_iff, sum_fin_ite_eq_real]
  rw [hc2]
  have hnum : 2 * α ^ 2 + 2 * ((n : ℝ) - 1) =
      knnDiscriminant n - (n : ℝ) * Real.sqrt (knnDiscriminant n) := by
    dsimp [α]
    calc 2 * ((-(n : ℝ) + Real.sqrt (knnDiscriminant n)) / 2) ^ 2 + 2 * ((n : ℝ) - 1)
        = ((n : ℝ) ^ 2 - 2 * (n : ℝ) * Real.sqrt (knnDiscriminant n) +
            Real.sqrt (knnDiscriminant n) ^ 2) / 2 + 2 * ((n : ℝ) - 1) := by ring
      _ = knnDiscriminant n - (n : ℝ) * Real.sqrt (knnDiscriminant n) := by
            rw [hsqD, knnDiscriminant_def]; ring
  calc (1 / (knnDiscriminant n - (n : ℝ) * Real.sqrt (knnDiscriminant n)) * α ^ 2 +
          ((n : ℝ) - 1) * (1 / (knnDiscriminant n - (n : ℝ) * Real.sqrt (knnDiscriminant n)))) +
        (1 / (knnDiscriminant n - (n : ℝ) * Real.sqrt (knnDiscriminant n)) * α ^ 2 +
          ((n : ℝ) - 1) * (1 / (knnDiscriminant n - (n : ℝ) * Real.sqrt (knnDiscriminant n))))
      = (2 * α ^ 2 + 2 * ((n : ℝ) - 1)) /
          (knnDiscriminant n - (n : ℝ) * Real.sqrt (knnDiscriminant n)) := by ring
    _ = 1 := by rw [hnum, div_self hsub.ne']

/-- For `2 ≤ n` and any marked arc `a : (knnGraph n).Dart`, `knnPrincipalEigenvector a` is an
eigenvector of $T_{\sigma_a}$ with eigenvalue $\lambda(n) = \frac{n - 2 + \sqrt{\Delta(n)}}{2n}$:
$T_{\sigma_a} \mathbf{f} = \lambda(n) \mathbf{f}$. -/
theorem discriminantMatrix_knnGraph_mulVec_knnPrincipalEigenvector
    {n : ℕ} (hn : 2 ≤ n) (a : (knnGraph n).Dart) :
    discriminantMatrix (knnGraph n) (singleArcSign (knnGraph n) a) *ᵥ
        knnPrincipalEigenvector a =
      (knnLargestEigenvalue n : ℂ) • knnPrincipalEigenvector a := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsqD : Real.sqrt (knnDiscriminant n) ^ 2 = (n : ℝ) ^ 2 + 4 * (n : ℝ) - 4 := by
    rw [Real.sq_sqrt (knnDiscriminant_pos hn).le, knnDiscriminant_def]
  let c : ℂ :=
    ((1 / Real.sqrt (knnDiscriminant n - (n : ℝ) * Real.sqrt (knnDiscriminant n)) : ℝ) : ℂ)
  let α : ℂ := (((-(n : ℝ) + Real.sqrt (knnDiscriminant n)) / 2 : ℝ) : ℂ)
  have hα_marked : (- (c * α) + ((n : ℂ) - 1) * c) / (n : ℂ) =
      (knnLargestEigenvalue n : ℂ) * (c * α) := by
    have hreal : (-((-(n : ℝ) + Real.sqrt (knnDiscriminant n)) / 2) + ((n : ℝ) - 1)) / (n : ℝ) =
        knnLargestEigenvalue n * ((-(n : ℝ) + Real.sqrt (knnDiscriminant n)) / 2) := by
      rw [knnLargestEigenvalue_def]
      calc (-((-(n : ℝ) + Real.sqrt (knnDiscriminant n)) / 2) + ((n : ℝ) - 1)) / (n : ℝ)
          = (2 * (3 * (n : ℝ) - 2 - Real.sqrt (knnDiscriminant n))) / (4 * (n : ℝ)) := by
              field_simp; ring
        _ = ((n : ℝ) ^ 2 + 4 * (n : ℝ) - 4 - (n : ℝ) ^ 2 + 2 * (n : ℝ) -
              2 * Real.sqrt (knnDiscriminant n)) / (4 * (n : ℝ)) := by ring
        _ = (Real.sqrt (knnDiscriminant n) ^ 2 - (n : ℝ) ^ 2 + 2 * (n : ℝ) -
              2 * Real.sqrt (knnDiscriminant n)) / (4 * (n : ℝ)) := by rw [hsqD]
        _ = (((n : ℝ) - 2 + Real.sqrt (knnDiscriminant n)) / (2 * (n : ℝ))) *
              ((-(n : ℝ) + Real.sqrt (knnDiscriminant n)) / 2) := by field_simp; ring
    have hc_eq : (knnLargestEigenvalue n : ℂ) * α = (-α + ((n : ℂ) - 1)) / (n : ℂ) := by
      dsimp [α]; exact_mod_cast hreal.symm
    calc (- (c * α) + ((n : ℂ) - 1) * c) / (n : ℂ)
        = c * ((-α + ((n : ℂ) - 1)) / (n : ℂ)) := by ring
      _ = (knnLargestEigenvalue n : ℂ) * (c * α) := by rw [← hc_eq]; ring
  have hα_unmarked : (c * α + ((n : ℂ) - 1) * c) / (n : ℂ) =
      (knnLargestEigenvalue n : ℂ) * c := by
    have hreal : ((-(n : ℝ) + Real.sqrt (knnDiscriminant n)) / 2 + ((n : ℝ) - 1)) / (n : ℝ) =
        knnLargestEigenvalue n := by rw [knnLargestEigenvalue_def]; field_simp; ring
    have hc_eq : (knnLargestEigenvalue n : ℂ) = (α + ((n : ℂ) - 1)) / (n : ℂ) := by
      dsimp [α]; exact_mod_cast hreal.symm
    rw [hc_eq]; ring
  have hw_eq : knnPrincipalEigenvector a = fun x ↦
      match x with
      | Sum.inl i => if i = knnDartLeft a then c * α else c
      | Sum.inr j => if j = knnDartRight a then c * α else c := by
    ext x
    rcases x with i | j <;>
      { rw [knnPrincipalEigenvector_def]
        simp only [inl_eq_fst_or_snd_iff, inr_eq_fst_or_snd_iff]
        split_ifs <;> [rfl; exact mul_one c] }
  obtain ⟨hL, hR⟩ := discriminantMatrix_knnGraph_mulVec_template a (c * α) c (c * α) c
  ext x; rw [hw_eq]
  rcases x with i | j
  · refine Eq.trans (hL i) ?_
    dsimp only [Pi.smul_apply, smul_eq_mul]
    split_ifs <;> [exact hα_marked; exact hα_unmarked]
  · refine Eq.trans (hR j) ?_
    dsimp only [Pi.smul_apply, smul_eq_mul]
    split_ifs <;> [exact hα_marked; exact hα_unmarked]

/-- Bipartite sign-flip involutive operator on `Fin n ⊕ Fin n → ℂ` preserving the left partite set
and negating the right partite set. -/
@[nolint defsWithUnderscore]
def knnBipartiteSignFlip {n : ℕ} (v : Fin n ⊕ Fin n → ℂ) : Fin n ⊕ Fin n → ℂ
  | Sum.inl i => v (Sum.inl i)
  | Sum.inr j => -v (Sum.inr j)

@[simp, grind =]
theorem knnBipartiteSignFlip_inl {n : ℕ} (v : Fin n ⊕ Fin n → ℂ) (i : Fin n) :
    knnBipartiteSignFlip v (Sum.inl i) = v (Sum.inl i) := by rfl

@[simp, grind =]
theorem knnBipartiteSignFlip_inr {n : ℕ} (v : Fin n ⊕ Fin n → ℂ) (j : Fin n) :
    knnBipartiteSignFlip v (Sum.inr j) = -v (Sum.inr j) := by rfl

/-- Since $K_{n,n}$ is bipartite, $T_{\sigma_a}$ anticommutes with `knnBipartiteSignFlip`:
$T_{\sigma_a} (\mathrm{knnBipartiteSignFlip}\ v) =
-\mathrm{knnBipartiteSignFlip}\ (T_{\sigma_a} v)$. -/
theorem discriminantMatrix_knnGraph_mulVec_bipartiteSignFlip
    {n : ℕ} (a : (knnGraph n).Dart) (v : Fin n ⊕ Fin n → ℂ) :
    discriminantMatrix (knnGraph n) (singleArcSign (knnGraph n) a) *ᵥ knnBipartiteSignFlip v =
      -knnBipartiteSignFlip
        (discriminantMatrix (knnGraph n) (singleArcSign (knnGraph n) a) *ᵥ v) := by
  ext x
  rcases x with i | j <;>
    { rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
      simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Finset.sum_neg_distrib] }

/-- For `2 ≤ n`, `knnBipartiteSignFlip (knnPrincipalEigenvector a)` is an eigenvector of
$T_{\sigma_a}$ with eigenvalue $-\lambda(n)$. -/
theorem discriminantMatrix_knnGraph_mulVec_bipartiteSignFlip_principal
    {n : ℕ} (hn : 2 ≤ n) (a : (knnGraph n).Dart) :
    discriminantMatrix (knnGraph n) (singleArcSign (knnGraph n) a) *ᵥ
        knnBipartiteSignFlip (knnPrincipalEigenvector a) =
      (-(knnLargestEigenvalue n : ℂ)) • knnBipartiteSignFlip (knnPrincipalEigenvector a) := by
  rw [discriminantMatrix_knnGraph_mulVec_bipartiteSignFlip,
    discriminantMatrix_knnGraph_mulVec_knnPrincipalEigenvector hn]
  ext x; rcases x with i | j <;> simp

/-- Eigenvector of $T_{\sigma_a}$ on $K_{n,n}$ associated with the positive non-principal
eigenvalue $\mu(n) = \frac{-(n - 2) + \sqrt{\Delta(n)}}{2n}$. -/
@[nolint defsWithUnderscore]
noncomputable def knnSecondEigenvector {n : ℕ} (a : (knnGraph n).Dart) : Fin n ⊕ Fin n → ℂ
  | Sum.inl i =>
    if i = knnDartLeft a then (((-(n : ℝ) - Real.sqrt (knnDiscriminant n)) / 2 : ℝ) : ℂ) else 1
  | Sum.inr j =>
    if j = knnDartRight a then (-(((-(n : ℝ) - Real.sqrt (knnDiscriminant n)) / 2 : ℝ) : ℂ))
    else -1

@[simp, grind =]
theorem knnSecondEigenvector_inl {n : ℕ} (a : (knnGraph n).Dart) (i : Fin n) :
    knnSecondEigenvector a (Sum.inl i) =
      if i = knnDartLeft a then (((-(n : ℝ) - Real.sqrt (knnDiscriminant n)) / 2 : ℝ) : ℂ)
      else 1 := by rfl

@[simp, grind =]
theorem knnSecondEigenvector_inr {n : ℕ} (a : (knnGraph n).Dart) (j : Fin n) :
    knnSecondEigenvector a (Sum.inr j) =
      if j = knnDartRight a then (-(((-(n : ℝ) - Real.sqrt (knnDiscriminant n)) / 2 : ℝ) : ℂ))
      else -1 := by rfl

/-- For `2 ≤ n`, `knnSecondEigenvector a` is an eigenvector of $T_{\sigma_a}$ with eigenvalue
$\mu(n) = \frac{-(n - 2) + \sqrt{\Delta(n)}}{2n}$. -/
theorem discriminantMatrix_knnGraph_mulVec_knnSecondEigenvector
    {n : ℕ} (hn : 2 ≤ n) (a : (knnGraph n).Dart) :
    discriminantMatrix (knnGraph n) (singleArcSign (knnGraph n) a) *ᵥ knnSecondEigenvector a =
      (knnSecondEigenvalue n : ℂ) • knnSecondEigenvector a := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsqD : Real.sqrt (knnDiscriminant n) ^ 2 = (n : ℝ) ^ 2 + 4 * (n : ℝ) - 4 := by
    rw [Real.sq_sqrt (knnDiscriminant_pos hn).le, knnDiscriminant_def]
  let β : ℂ := (((-(n : ℝ) - Real.sqrt (knnDiscriminant n)) / 2 : ℝ) : ℂ)
  have hβ_marked : (β - ((n : ℂ) - 1)) / (n : ℂ) = (knnSecondEigenvalue n : ℂ) * β := by
    have hreal : ((-(n : ℝ) - Real.sqrt (knnDiscriminant n)) / 2 - ((n : ℝ) - 1)) / (n : ℝ) =
        knnSecondEigenvalue n * ((-(n : ℝ) - Real.sqrt (knnDiscriminant n)) / 2) := by
      rw [knnSecondEigenvalue_def]
      calc ((-(n : ℝ) - Real.sqrt (knnDiscriminant n)) / 2 - ((n : ℝ) - 1)) / (n : ℝ)
          = (2 * (-3 * (n : ℝ) + 2 - Real.sqrt (knnDiscriminant n))) / (4 * (n : ℝ)) := by
              field_simp; ring
        _ = ((n : ℝ) ^ 2 - 2 * (n : ℝ) - 2 * Real.sqrt (knnDiscriminant n) -
              ((n : ℝ) ^ 2 + 4 * (n : ℝ) - 4)) / (4 * (n : ℝ)) := by ring
        _ = ((n : ℝ) ^ 2 - 2 * (n : ℝ) - 2 * Real.sqrt (knnDiscriminant n) -
              Real.sqrt (knnDiscriminant n) ^ 2) / (4 * (n : ℝ)) := by rw [hsqD]
        _ = ((-((n : ℝ) - 2) + Real.sqrt (knnDiscriminant n)) / (2 * (n : ℝ))) *
              ((-(n : ℝ) - Real.sqrt (knnDiscriminant n)) / 2) := by field_simp; ring
    dsimp [β]; exact_mod_cast hreal
  have hβ_unmarked : (-β - ((n : ℂ) - 1)) / (n : ℂ) = (knnSecondEigenvalue n : ℂ) := by
    have hreal : (-((-(n : ℝ) - Real.sqrt (knnDiscriminant n)) / 2) - ((n : ℝ) - 1)) / (n : ℝ) =
        knnSecondEigenvalue n := by rw [knnSecondEigenvalue_def]; field_simp; ring
    dsimp [β]; exact_mod_cast hreal
  have hw_eq : knnSecondEigenvector a = fun x ↦
      match x with
      | Sum.inl i => if i = knnDartLeft a then β else 1
      | Sum.inr j => if j = knnDartRight a then -β else -1 := by
    ext x; rcases x with i | j <;> simp [β]
  obtain ⟨hL, hR⟩ := discriminantMatrix_knnGraph_mulVec_template a β 1 (-β) (-1)
  ext x; rw [hw_eq]
  rcases x with i | j
  · refine Eq.trans (hL i) ?_
    dsimp only [Pi.smul_apply, smul_eq_mul]
    split_ifs
    · rw [show (- -β + ((n : ℂ) - 1) * -1) / (n : ℂ) = (β - ((n : ℂ) - 1)) / (n : ℂ) by ring,
        hβ_marked]
    · rw [show (-β + ((n : ℂ) - 1) * -1) / (n : ℂ) = (-β - ((n : ℂ) - 1)) / (n : ℂ) by ring,
        hβ_unmarked, mul_one]
  · refine Eq.trans (hR j) ?_
    dsimp only [Pi.smul_apply, smul_eq_mul]
    split_ifs
    · rw [show (-β + ((n : ℂ) - 1) * 1) / (n : ℂ) = -((β - ((n : ℂ) - 1)) / (n : ℂ)) by ring,
        hβ_marked, mul_neg]
    · rw [show (β + ((n : ℂ) - 1) * 1) / (n : ℂ) = -((-β - ((n : ℂ) - 1)) / (n : ℂ)) by ring,
        hβ_unmarked, mul_neg_one]

/-- For `2 ≤ n`, `knnBipartiteSignFlip (knnSecondEigenvector a)` is an eigenvector of
$T_{\sigma_a}$ with eigenvalue $-\mu(n)$. -/
theorem discriminantMatrix_knnGraph_mulVec_bipartiteSignFlip_second
    {n : ℕ} (hn : 2 ≤ n) (a : (knnGraph n).Dart) :
    discriminantMatrix (knnGraph n) (singleArcSign (knnGraph n) a) *ᵥ
        knnBipartiteSignFlip (knnSecondEigenvector a) =
      (-(knnSecondEigenvalue n : ℂ)) • knnBipartiteSignFlip (knnSecondEigenvector a) := by
  rw [discriminantMatrix_knnGraph_mulVec_bipartiteSignFlip,
    discriminantMatrix_knnGraph_mulVec_knnSecondEigenvector hn]
  ext x; rcases x with i | j <;> { simp; split_ifs <;> ring }

/-- Any vector `v : Fin n ⊕ Fin n → ℂ` supported away from the endpoints of `a`
(`v (inl (knnDartLeft a)) = 0` and `v (inr (knnDartRight a)) = 0`) whose coordinate sums on both
partite sets vanish satisfies $T_{\sigma_a} v = 0$. -/
theorem discriminantMatrix_knnGraph_mulVec_eq_zero_of_orth
    {n : ℕ} (a : (knnGraph n).Dart) {v : Fin n ⊕ Fin n → ℂ}
    (hL0 : v (Sum.inl (knnDartLeft a)) = 0) (hR0 : v (Sum.inr (knnDartRight a)) = 0)
    (hsumL : ∑ i : Fin n, v (Sum.inl i) = 0) (hsumR : ∑ j : Fin n, v (Sum.inr j) = 0) :
    discriminantMatrix (knnGraph n) (singleArcSign (knnGraph n) a) *ᵥ v = 0 := by
  ext x
  rcases x with i | j
  · rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    simp only [discriminantMatrix_knnGraph_inl_inl, zero_mul, Finset.sum_const_zero, zero_add,
      discriminantMatrix_knnGraph_inl_inr, Pi.zero_apply]
    have hcongr : (∑ j : Fin n,
        (if i = knnDartLeft a ∧ j = knnDartRight a then -(1 / (n : ℂ)) else 1 / (n : ℂ)) *
          v (Sum.inr j)) =
        (1 / (n : ℂ)) * ∑ j : Fin n, v (Sum.inr j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : j = knnDartRight a <;> [ { subst hj; simp [hR0] } ; simp [hj] ]
    rw [hcongr, hsumR, mul_zero]
  · rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    simp only [discriminantMatrix_knnGraph_inr_inr, zero_mul, Finset.sum_const_zero, add_zero,
      discriminantMatrix_knnGraph_inr_inl, Pi.zero_apply]
    have hcongr : (∑ i : Fin n,
        (if i = knnDartLeft a ∧ j = knnDartRight a then -(1 / (n : ℂ)) else 1 / (n : ℂ)) *
          v (Sum.inl i)) =
        (1 / (n : ℂ)) * ∑ i : Fin n, v (Sum.inl i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : i = knnDartLeft a <;> [ { subst hi; simp [hL0] } ; simp [hi] ]
    rw [hcongr, hsumL, mul_zero]

end Eigenbranches

/-! ### 2. Boundary and Shift-Boundary Images of $\mathbf{f}$ -/

section LemmaFiveFive

/-- For every arc `z : (knnGraph n).Dart`,
$(d_{\sigma_a}^* \mathbf{f})_z = \frac{\sigma_a(z)}{\sqrt{n}} \mathbf{f}_{t(z)}$. -/
theorem signedBoundary_conjTranspose_knnGraph_mulVec_knnPrincipalEigenvector
    {n : ℕ} (a z : (knnGraph n).Dart) :
    ((signedBoundary (knnGraph n) (singleArcSign (knnGraph n) a))ᴴ *ᵥ
        knnPrincipalEigenvector a) z =
      ((singleArcSign (knnGraph n) a z / Real.sqrt (n : ℝ) : ℝ) : ℂ) *
        knnPrincipalEigenvector a z.snd := by
  rw [signedBoundary_conjTranspose_mulVec_apply, knnGraph_degree, Complex.ofReal_div]

/-- For every arc `z : (knnGraph n).Dart`,
$(S d_{\sigma_a}^* \mathbf{f})_z = \frac{\sigma_a(z^{-1})}{\sqrt{n}} \mathbf{f}_{o(z)}$. -/
theorem groverShift_mul_signedBoundary_conjTranspose_knnGraph_mulVec_principal
    {n : ℕ} (a z : (knnGraph n).Dart) :
    ((groverShift (knnGraph n) *
        (signedBoundary (knnGraph n) (singleArcSign (knnGraph n) a))ᴴ) *ᵥ
        knnPrincipalEigenvector a) z =
      ((singleArcSign (knnGraph n) a z.symm / Real.sqrt (n : ℝ) : ℝ) : ℂ) *
        knnPrincipalEigenvector a z.fst := by
  rw [groverShift_mul_signedBoundary_conjTranspose_mulVec_apply, knnGraph_degree,
    Complex.ofReal_div]

end LemmaFiveFive

end Papers.arxiv_2604_19134

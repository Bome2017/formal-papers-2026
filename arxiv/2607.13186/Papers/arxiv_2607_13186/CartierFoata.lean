module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Pak, Daniel Soskin, "Quantum
   determinants in polynomial time", arXiv:2607.13186 (v1), https://arxiv.org/abs/2607.13186v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_13186.Factorization
public import Papers.arxiv_2607_13186.ClowInvolution

/-!
# Cartier–Foata Matrices: Cayley, Moore, and Valiant Determinantal Equalities

This module formalizes Section 7 of `arXiv:2607.13186v1`, establishing the
adjacent-interchange invariance of multiparameter $\mathbf{q}$-weights for
$\mathbf{q}$-Cartier–Foata matrices, the cycle-decomposition weight identity, and the equalities
$\mathrm{Cdet}_{\mathbf{q}} = \mathrm{Mdet}_{\mathbf{q}} = \mathrm{Vdet}_{\mathbf{q}}$ (together
with their universal `QCFAlgebra`, single-parameter $q$-CF, and characteristic-free arbitrary-ring
Cartier–Foata specializations) under standard Lean axioms.

## Main declarations

- `bqArcsWeight`, `bqWordWeight_swap_adj`, `bqWordWeight_swap_adj_of_isQCFMatrix`,
  `bqArcsWeight_eq_of_adjRowNeqSwap`, `matrixWordProd_eq_of_adjRowNeqSwap_of_isCFMatrix`:
  arc-list $\mathbf{q}$-weights and adjacent-interchange invariance.
- `adjRowNeqSwap_of_perm_of_nodup_snd`, `adjRowNeqSwap_arcs_permEquivCycleDecomp`,
  `clowSeqBqWeight_permEquivCycleDecomp_of_isQCFMatrix`,
  `clowSeqBqWeight_permEquivCycleDecomp_qcfGenMatrix`,
  `clowSeqWeight_permEquivCycleDecomp_of_isCFMatrix`: sorting distinct-row permutations by
  adjacent swaps and the cycle-decomposition $\mathbf{q}$-weight identity.
- `cdetQ_eq_mdetQ_of_isQCFMatrix`, `cdetQ_eq_mdetQ_qcfGenMatrix`,
  `cdetSingle_eq_mdetSingle_of_isSingleQCFMatrix`, `cdet_eq_mdet_of_isCFMatrix`,
  `cdet_eq_mdet_cfGenMatrix`: Cayley–Moore determinantal equality.
- `sum_defected_eq_zero_of_weight_mvInvolution`, `defectedSignedBqSum_eq_zero_of_isQCFMatrix`,
  `defectedSignedSum_eq_zero_of_isCFMatrix`, `mdetQ_eq_vdetQ_of_isQCFMatrix`,
  `mdetQ_eq_vdetQ_qcfGenMatrix`, `mdetSingle_eq_vdetSingle_of_isSingleQCFMatrix`,
  `mdet_eq_vdet_of_isCFMatrix`, `mdet_eq_vdet_cfGenMatrix`, `cdetQ_eq_vdetQ_of_isQCFMatrix`,
  `cdet_eq_vdet_of_isCFMatrix`: characteristic-free merged/split involution cancellation and
  Moore–Valiant / Cayley–Valiant determinantal equalities.

## Source correspondence

Formalizes Section 7 (`\label{s:CF}`, `main.tex:2114-2321`) of `arXiv:2607.13186v1`:
- Lemma 7.1 (`\label{l:interchange}`, `main.tex:2135-2163`): `bqWordWeight_swap_adj`,
  `bqWordWeight_swap_adj_of_isQCFMatrix`, `bqWordWeight_swap_adj_qcfGenMatrix`.
- Lemma 7.2 (`\label{l:clow-cancel}`, `main.tex:2170-2191`):
  `clowSeqBqWeight_permEquivCycleDecomp_of_isQCFMatrix`,
  `clowSeqBqWeight_permEquivCycleDecomp_qcfGenMatrix`.
- Corollary 7.3 (`\label{c:C-M-cf}`, `main.tex:2195-2205`): `cdetQ_eq_mdetQ_of_isQCFMatrix`,
  `cdetQ_eq_mdetQ_qcfGenMatrix`.
- Lemma 7.4 (`\label{t:clow-cf-qij}`, `main.tex:2216-2263`): `mdetQ_eq_vdetQ_of_isQCFMatrix`,
  `mdetQ_eq_vdetQ_qcfGenMatrix`.

## Formalization Notes

In `arXiv:2607.13186v1` (`\label{t:clow-cf-qij}`, `main.tex:2217`), the statement prints
`A = (a_{ij}) \in \mathcal{A}_n^{\mathrm{cf}}` while describing a $\mathbf{q}$-CF matrix (and the
proof at `main.tex:2258` works in $\mathcal{A}_n^{\mathbf{q}}$). Both the multiparameter
$\mathbf{q}$-CF (`qcfGenMatrix 𝕜 n q`) and un-deformed CF (`cfGenMatrix 𝕜 n`) forms are proved
below.
-/

public section

namespace Papers.arxiv_2607_13186

/-! ### Arc-list weights and coordinate projections -/

private theorem zip_map_fst_snd {α β : Type*} (l : List (α × β)) :
    List.zip (l.map Prod.fst) (l.map Prod.snd) = l := by
  induction l with
  | nil => rfl
  | cons x xs ih => cases x; simp [ih]

private theorem zip_map_right {α β : Type*} (f : α → β) (l : List α) :
    List.zip l (l.map f) = l.map fun x ↦ (x, f x) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [ih]

/-- First coordinates of `C.arcs` recover `C.lambdaWord`. -/
theorem ClowSeq.map_fst_arcs {n : ℕ} (C : ClowSeq n) : C.arcs.map Prod.fst = C.lambdaWord := by
  rw [C.arcs_eq_zip, List.map_fst_zip (by rw [C.length_lambdaWord, C.length_muWord])]

/-- Second coordinates of `C.arcs` recover `C.muWord`. -/
theorem ClowSeq.map_snd_arcs {n : ℕ} (C : ClowSeq n) : C.arcs.map Prod.snd = C.muWord := by
  rw [C.arcs_eq_zip, List.map_snd_zip (by rw [C.length_lambdaWord, C.length_muWord])]

/-- Zipping the first and second projections of an arc list recovers `matrixWordProd`. -/
theorem biwordProd_map_fst_snd {A : Type*} [Semiring A] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) A) (arcs : List (Fin n × Fin n)) :
    biwordProd M (arcs.map Prod.fst) (arcs.map Prod.snd) = matrixWordProd M arcs := by
  rw [biwordProd_def, zip_map_fst_snd]

section ArcsWeight

variable {𝕜 A : Type*} [Field 𝕜] [Ring A] [Algebra 𝕜 A] {n : ℕ}

/-- Multiparameter $\mathbf{q}$-weight of a list of directed arcs `(c, r)`, defined via its
column-word and row-word projections. -/
def bqArcsWeight (q : StrictPair n → 𝕜) (M : Matrix (Fin n) (Fin n) A)
    (arcs : List (Fin n × Fin n)) : A :=
  bqWordWeight q M (arcs.map Prod.fst) (arcs.map Prod.snd)

theorem bqArcsWeight_def (q : StrictPair n → 𝕜) (M : Matrix (Fin n) (Fin n) A)
    (arcs : List (Fin n × Fin n)) :
    bqArcsWeight q M arcs = bqWordWeight q M (arcs.map Prod.fst) (arcs.map Prod.snd) := by rfl

/-- Scalar-multiple expansion of `bqArcsWeight` in terms of `matrixWordProd`. -/
theorem bqArcsWeight_eq_smul_matrixWordProd (q : StrictPair n → 𝕜)
    (M : Matrix (Fin n) (Fin n) A) (arcs : List (Fin n × Fin n)) :
    bqArcsWeight q M arcs =
      (bqInvProd q (arcs.map Prod.fst) * (bqInvProd q (arcs.map Prod.snd))⁻¹) •
        matrixWordProd M arcs := by
  rw [bqArcsWeight_def, bqWordWeight_def, biwordProd_map_fst_snd]

/-- The arc-list $\mathbf{q}$-weight of a clow sequence equals its `clowSeqBqWeight`. -/
theorem bqArcsWeight_clowSeq_arcs (q : StrictPair n → 𝕜) (M : Matrix (Fin n) (Fin n) A)
    (C : ClowSeq n) : bqArcsWeight q M C.arcs = clowSeqBqWeight q M C := by
  rw [bqArcsWeight_def, C.map_fst_arcs, C.map_snd_arcs, clowSeqBqWeight_def]

end ArcsWeight

/-! ### Lemma 7.1: Adjacent-interchange invariance -/

section Interchange

private theorem bqWordWeight_swap_adj_lt {𝕜 A : Type*} [Field 𝕜] [Ring A] [Algebra 𝕜 A] {n : ℕ}
    {q : StrictPair n → 𝕜} {M : Matrix (Fin n) (Fin n) A}
    (hM : IsQCFMatrix q M) (hq : NonzeroParam q)
    (u₁ u₂ v₁ v₂ : List (Fin n)) (hu : u₁.length = u₂.length)
    {k ℓ i j : Fin n} (hij : i < j) :
    bqWordWeight q M (u₁ ++ ℓ :: k :: v₁) (u₂ ++ j :: i :: v₂) =
      bqWordWeight q M (u₁ ++ k :: ℓ :: v₁) (u₂ ++ i :: j :: v₂) := by
  rw [isQCFMatrix_def] at hM
  let qij : 𝕜 := q ⟨(i, j), hij⟩
  have hqij : qij ≠ 0 := (nonzeroParam_iff.mp hq) ⟨(i, j), hij⟩
  let P₁ : A := biwordProd M u₁ u₂
  let P₂ : A := biwordProd M v₁ v₂
  have hprod₁ : biwordProd M (u₁ ++ ℓ :: k :: v₁) (u₂ ++ j :: i :: v₂) =
      P₁ * (M ℓ j * M k i) * P₂ := by
    rw [biwordProd_append M hu, biwordProd_cons, biwordProd_cons, ← mul_assoc (M ℓ j),
      ← mul_assoc P₁]
  have hprod₂ : biwordProd M (u₁ ++ k :: ℓ :: v₁) (u₂ ++ i :: j :: v₂) =
      P₁ * (M k i * M ℓ j) * P₂ := by
    rw [biwordProd_append M hu, biwordProd_cons, biwordProd_cons, ← mul_assoc (M k i),
      ← mul_assoc P₁]
  have hmu : bqInvProd q (u₂ ++ j :: i :: v₂) = qij * bqInvProd q (u₂ ++ i :: j :: v₂) :=
    bqInvProd_swap_adj q u₂ v₂ hij
  rw [bqWordWeight_def, bqWordWeight_def, hprod₁, hprod₂, hmu, mul_inv]
  rcases lt_trichotomy k ℓ with hkℓ | rfl | hℓk
  · let qkl : 𝕜 := q ⟨(k, ℓ), hkℓ⟩
    have hlam : bqInvProd q (u₁ ++ ℓ :: k :: v₁) = qkl * bqInvProd q (u₁ ++ k :: ℓ :: v₁) :=
      bqInvProd_swap_adj q u₁ v₁ hkℓ
    have hcoeff : qkl * bqInvProd q (u₁ ++ k :: ℓ :: v₁) *
        (qij⁻¹ * (bqInvProd q (u₂ ++ i :: j :: v₂))⁻¹) =
        (bqInvProd q (u₁ ++ k :: ℓ :: v₁) *
          (bqInvProd q (u₂ ++ i :: j :: v₂))⁻¹ * qij⁻¹) * qkl := by ring
    have hcancel : bqInvProd q (u₁ ++ k :: ℓ :: v₁) *
        (bqInvProd q (u₂ ++ i :: j :: v₂))⁻¹ * qij⁻¹ * qij =
        bqInvProd q (u₁ ++ k :: ℓ :: v₁) * (bqInvProd q (u₂ ++ i :: j :: v₂))⁻¹ := by
      rw [mul_assoc, inv_mul_cancel₀ hqij, mul_one]
    have hrel : qkl • (M ℓ j * M k i) = qij • (M k i * M ℓ j) := hM.1 k ℓ i j hij hkℓ
    have hstep : qkl • (P₁ * (M ℓ j * M k i) * P₂) = qij • (P₁ * (M k i * M ℓ j) * P₂) := by
      calc qkl • (P₁ * (M ℓ j * M k i) * P₂)
          = P₁ * (qkl • (M ℓ j * M k i)) * P₂ := by rw [mul_smul_comm, smul_mul_assoc]
        _ = P₁ * (qij • (M k i * M ℓ j)) * P₂ := by rw [hrel]
        _ = qij • (P₁ * (M k i * M ℓ j) * P₂) := by rw [mul_smul_comm, smul_mul_assoc]
    rw [hlam, hcoeff, mul_smul, hstep, smul_smul, hcancel]
  · have hcancel : bqInvProd q (u₁ ++ k :: k :: v₁) *
        (qij⁻¹ * (bqInvProd q (u₂ ++ i :: j :: v₂))⁻¹) * qij =
        bqInvProd q (u₁ ++ k :: k :: v₁) * (bqInvProd q (u₂ ++ i :: j :: v₂))⁻¹ := by
      calc bqInvProd q (u₁ ++ k :: k :: v₁) *
            (qij⁻¹ * (bqInvProd q (u₂ ++ i :: j :: v₂))⁻¹) * qij
          = bqInvProd q (u₁ ++ k :: k :: v₁) *
              (bqInvProd q (u₂ ++ i :: j :: v₂))⁻¹ * (qij⁻¹ * qij) := by ring
        _ = bqInvProd q (u₁ ++ k :: k :: v₁) *
              (bqInvProd q (u₂ ++ i :: j :: v₂))⁻¹ := by rw [inv_mul_cancel₀ hqij, mul_one]
    rw [hM.2.2 k i j hij, mul_smul_comm, smul_mul_assoc, smul_smul, hcancel]
  · let qlk : 𝕜 := q ⟨(ℓ, k), hℓk⟩
    have hlam : bqInvProd q (u₁ ++ k :: ℓ :: v₁) = qlk * bqInvProd q (u₁ ++ ℓ :: k :: v₁) :=
      bqInvProd_swap_adj q u₁ v₁ hℓk
    have hcancel : bqInvProd q (u₁ ++ ℓ :: k :: v₁) *
        (qij⁻¹ * (bqInvProd q (u₂ ++ i :: j :: v₂))⁻¹) * (qij * qlk) =
        qlk * bqInvProd q (u₁ ++ ℓ :: k :: v₁) * (bqInvProd q (u₂ ++ i :: j :: v₂))⁻¹ := by
      calc bqInvProd q (u₁ ++ ℓ :: k :: v₁) *
            (qij⁻¹ * (bqInvProd q (u₂ ++ i :: j :: v₂))⁻¹) * (qij * qlk)
          = qlk * bqInvProd q (u₁ ++ ℓ :: k :: v₁) *
              (bqInvProd q (u₂ ++ i :: j :: v₂))⁻¹ * (qij⁻¹ * qij) := by ring
        _ = qlk * bqInvProd q (u₁ ++ ℓ :: k :: v₁) *
              (bqInvProd q (u₂ ++ i :: j :: v₂))⁻¹ := by rw [inv_mul_cancel₀ hqij, mul_one]
    rw [hlam, hM.2.1 k ℓ i j hij hℓk, mul_smul_comm, smul_mul_assoc, smul_smul, hcancel]

/-- Adjacent-interchange invariance (biword form): interchanging two adjacent factors `M ℓ j` and
`M k i` with `i ≠ j` in a matrix biword preserves `bqWordWeight q M` for any
$\mathbf{q}$-Cartier–Foata matrix `M` with everywhere-nonzero `q`. -/
theorem bqWordWeight_swap_adj {𝕜 A : Type*} [Field 𝕜] [Ring A] [Algebra 𝕜 A] {n : ℕ}
    {q : StrictPair n → 𝕜} {M : Matrix (Fin n) (Fin n) A}
    (hM : IsQCFMatrix q M) (hq : NonzeroParam q)
    (u₁ u₂ v₁ v₂ : List (Fin n)) (hu : u₁.length = u₂.length)
    {k ℓ i j : Fin n} (hij : i ≠ j) :
    bqWordWeight q M (u₁ ++ ℓ :: k :: v₁) (u₂ ++ j :: i :: v₂) =
      bqWordWeight q M (u₁ ++ k :: ℓ :: v₁) (u₂ ++ i :: j :: v₂) :=
  (lt_or_gt_of_ne hij).elim (bqWordWeight_swap_adj_lt hM hq u₁ u₂ v₁ v₂ hu)
    fun hji ↦ (bqWordWeight_swap_adj_lt hM hq u₁ u₂ v₁ v₂ hu hji).symm

/-- Universal $\mathbf{q}$-CF adjacent-interchange invariance: interchanging two adjacent factors
with distinct row indices preserves `bqWordWeight q (qcfGenMatrix 𝕜 n q)`. -/
theorem bqWordWeight_swap_adj_qcfGenMatrix {𝕜 : Type*} [Field 𝕜] {n : ℕ}
    {q : StrictPair n → 𝕜} (hq : NonzeroParam q)
    (u₁ u₂ v₁ v₂ : List (Fin n)) (hu : u₁.length = u₂.length)
    {k ℓ i j : Fin n} (hij : i ≠ j) :
    bqWordWeight q (qcfGenMatrix 𝕜 n q) (u₁ ++ ℓ :: k :: v₁) (u₂ ++ j :: i :: v₂) =
      bqWordWeight q (qcfGenMatrix 𝕜 n q) (u₁ ++ k :: ℓ :: v₁) (u₂ ++ i :: j :: v₂) :=
  bqWordWeight_swap_adj (isQCFMatrix_qcfGenMatrix 𝕜 n q) hq u₁ u₂ v₁ v₂ hu hij

/-- Reflexive-transitive adjacent-interchange invariance (`AdjRowNeqSwap` closure): any sequence of
adjacent swaps of arcs with distinct second coordinates preserves `bqWordWeight q M` for a
$\mathbf{q}$-CF matrix `M` with everywhere-nonzero `q`. -/
theorem bqWordWeight_swap_adj_of_isQCFMatrix {𝕜 A : Type*} [Field 𝕜] [Ring A] [Algebra 𝕜 A]
    {n : ℕ} {q : StrictPair n → 𝕜} {M : Matrix (Fin n) (Fin n) A}
    {arcs₁ arcs₂ : List (Fin n × Fin n)}
    (hswap : AdjRowNeqSwap arcs₁ arcs₂) (hM : IsQCFMatrix q M) (hq : NonzeroParam q) :
    bqWordWeight q M (arcs₁.map Prod.fst) (arcs₁.map Prod.snd) =
      bqWordWeight q M (arcs₂.map Prod.fst) (arcs₂.map Prod.snd) := by
  induction hswap with
  | refl _ => rfl
  | swap u v ℓ k r₁ r₂ hne =>
      simp only [List.map_append, List.map_cons]
      exact bqWordWeight_swap_adj hM hq (u.map Prod.fst) (u.map Prod.snd)
        (v.map Prod.fst) (v.map Prod.snd) (by simp) hne
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Arc-list formulation of `bqWordWeight_swap_adj_of_isQCFMatrix`. -/
theorem bqArcsWeight_eq_of_adjRowNeqSwap {𝕜 A : Type*} [Field 𝕜] [Ring A] [Algebra 𝕜 A]
    {n : ℕ} {q : StrictPair n → 𝕜} {M : Matrix (Fin n) (Fin n) A}
    {arcs₁ arcs₂ : List (Fin n × Fin n)}
    (hswap : AdjRowNeqSwap arcs₁ arcs₂) (hM : IsQCFMatrix q M) (hq : NonzeroParam q) :
    bqArcsWeight q M arcs₁ = bqArcsWeight q M arcs₂ :=
  bqWordWeight_swap_adj_of_isQCFMatrix hswap hM hq

/-- Arbitrary-ring Cartier–Foata invariance: adjacent swaps of arcs with distinct row indices
preserve `matrixWordProd M`. -/
theorem matrixWordProd_eq_of_adjRowNeqSwap_of_isCFMatrix {A : Type*} [Ring A] {n : ℕ}
    {M : Matrix (Fin n) (Fin n) A} {arcs₁ arcs₂ : List (Fin n × Fin n)}
    (hswap : AdjRowNeqSwap arcs₁ arcs₂) (hM : IsCFMatrix M) :
    matrixWordProd M arcs₁ = matrixWordProd M arcs₂ := by
  rw [isCFMatrix_def] at hM
  induction hswap with
  | refl _ => rfl
  | swap u v ℓ k r₁ r₂ hne =>
      simp only [matrixWordProd_append, matrixWordProd_cons]
      rw [← mul_assoc (M ℓ r₂), hM k ℓ r₁ r₂ hne, mul_assoc (M k r₁)]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- For any $\mathbf{q}$-CF matrix `M` with everywhere-nonzero `q`, the involution `mvInvolution`
preserves `clowSeqBqWeight q M`. -/
theorem clowSeqBqWeight_mvInvolution_of_isQCFMatrix {𝕜 A : Type*} [Field 𝕜] [Ring A]
    [Algebra 𝕜 A] {n : ℕ} {q : StrictPair n → 𝕜} {M : Matrix (Fin n) (Fin n) A}
    (hM : IsQCFMatrix q M) (hq : NonzeroParam q) (C : NonNodupClowSeq n) :
    clowSeqBqWeight q M (mvInvolution C).1 = clowSeqBqWeight q M C.1 := by
  rw [← bqArcsWeight_clowSeq_arcs, ← bqArcsWeight_clowSeq_arcs]
  exact (bqArcsWeight_eq_of_adjRowNeqSwap (adjRowNeqSwap_arcs_mvInvolution C) hM hq).symm

/-- For any Cartier–Foata matrix `M` over an arbitrary ring `A`, `mvInvolution` preserves
`clowSeqWeight M`. -/
theorem clowSeqWeight_mvInvolution_of_isCFMatrix {A : Type*} [Ring A] {n : ℕ}
    {M : Matrix (Fin n) (Fin n) A} (hM : IsCFMatrix M) (C : NonNodupClowSeq n) :
    clowSeqWeight M (mvInvolution C).1 = clowSeqWeight M C.1 := by
  rw [clowSeqWeight_def, clowSeqWeight_def]
  exact (matrixWordProd_eq_of_adjRowNeqSwap_of_isCFMatrix
    (adjRowNeqSwap_arcs_mvInvolution C) hM).symm

end Interchange

/-! ### Lemma 7.2: Sorting distinct-row permutations and cycle-decomposition weights -/

section ClowCancel

private theorem adjRowNeqSwap_cons {n : ℕ} (e : Fin n × Fin n)
    {w₁ w₂ : List (Fin n × Fin n)} (h : AdjRowNeqSwap w₁ w₂) :
    AdjRowNeqSwap (e :: w₁) (e :: w₂) := by
  induction h with
  | refl w => exact .refl (e :: w)
  | swap u v ℓ k r₁ r₂ hne => exact .swap (e :: u) v ℓ k r₁ r₂ hne
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem adjRowNeqSwap_move_front {n : ℕ} (e : Fin n × Fin n) :
    ∀ (u v : List (Fin n × Fin n)), (∀ x ∈ u, x.2 ≠ e.2) →
      AdjRowNeqSwap (u ++ e :: v) (e :: (u ++ v))
  | [], v, _ => .refl (e :: v)
  | x :: u, v, hne => by
      have h1 : AdjRowNeqSwap (x :: (u ++ e :: v)) (x :: e :: (u ++ v)) :=
        adjRowNeqSwap_cons x
          (adjRowNeqSwap_move_front e u v fun y hy ↦ hne y (List.mem_cons_of_mem x hy))
      have h2 : AdjRowNeqSwap ([] ++ (x.1, x.2) :: (e.1, e.2) :: (u ++ v))
          ([] ++ (e.1, e.2) :: (x.1, x.2) :: (u ++ v)) :=
        AdjRowNeqSwap.swap [] (u ++ v) x.1 e.1 e.2 x.2 (hne x List.mem_cons_self).symm
      exact h1.trans h2

/-- Any two permutations of an arc list with pairwise distinct second coordinates are connected
by adjacent swaps of arcs with distinct second coordinates. -/
theorem adjRowNeqSwap_of_perm_of_nodup_snd {n : ℕ} :
    ∀ {arcs₁ arcs₂ : List (Fin n × Fin n)},
      arcs₁.Perm arcs₂ → (arcs₁.map Prod.snd).Nodup → AdjRowNeqSwap arcs₁ arcs₂
  | arcs₁, [], hperm, _ => by
      rw [hperm.eq_nil]; exact .refl []
  | arcs₁, e :: rest, hperm, hnodup => by
      have he : e ∈ arcs₁ := hperm.mem_iff.mpr List.mem_cons_self
      obtain ⟨u, v, rfl⟩ := List.append_of_mem he
      have hdisj : ∀ x ∈ u, x.2 ≠ e.2 := by
        intro x hx
        have hnd := hnodup
        rw [List.map_append, List.map_cons, List.nodup_append] at hnd
        exact hnd.2.2 x.2 (List.mem_map_of_mem hx) e.2 List.mem_cons_self
      have hmove : AdjRowNeqSwap (u ++ e :: v) (e :: (u ++ v)) :=
        adjRowNeqSwap_move_front e u v hdisj
      have hperm' : (u ++ v).Perm rest :=
        (List.perm_middle.symm.trans hperm).cons_inv
      have hsub : List.Sublist (u ++ v) (u ++ e :: v) :=
        List.Sublist.append (List.Sublist.refl u) (List.sublist_cons_self e v)
      have hnodup' : ((u ++ v).map Prod.snd).Nodup := hnodup.sublist (hsub.map Prod.snd)
      exact hmove.trans (adjRowNeqSwap_cons e (adjRowNeqSwap_of_perm_of_nodup_snd hperm' hnodup'))

/-- For every permutation `σ : Equiv.Perm (Fin n)`, the arc list of `permEquivCycleDecomp n σ`
is connected to `(List.finRange n).map (fun c ↦ (c, σ c))` via `AdjRowNeqSwap`. -/
theorem adjRowNeqSwap_arcs_permEquivCycleDecomp {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    AdjRowNeqSwap (permEquivCycleDecomp n σ).1.1.arcs
      ((List.finRange n).map fun c ↦ (c, σ c)) := by
  have harcs : (permEquivCycleDecomp n σ).1.1.arcs =
      (permEquivCycleDecomp n σ).1.1.lambdaWord.map fun c ↦ (c, σ c) := by
    rw [(permEquivCycleDecomp n σ).1.1.arcs_eq_zip, muWord_permEquivCycleDecomp, zip_map_right]
  have hperm : (permEquivCycleDecomp n σ).1.1.arcs.Perm
      ((List.finRange n).map fun c ↦ (c, σ c)) := by
    rw [harcs]
    exact (perm_lambdaWord_permEquivCycleDecomp σ).map (fun c ↦ (c, σ c))
  have hnodup : ((permEquivCycleDecomp n σ).1.1.arcs.map Prod.snd).Nodup := by
    rw [(permEquivCycleDecomp n σ).1.1.map_snd_arcs]
    exact (permEquivCycleDecomp n σ).1.1.muWord_perm_lambdaWord.nodup_iff.mpr
      (permEquivCycleDecomp n σ).2
  exact adjRowNeqSwap_of_perm_of_nodup_snd hperm hnodup

private theorem map_fst_permArcs {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ((List.finRange n).map fun c ↦ (c, σ c)).map Prod.fst = List.finRange n := by
  rw [List.map_map]; exact List.map_id _

private theorem map_snd_permArcs {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ((List.finRange n).map fun c ↦ (c, σ c)).map Prod.snd = List.ofFn σ := by
  rw [List.map_map, List.ofFn_eq_map]; rfl

private theorem matrixWordProd_permArcs {A : Type*} [Semiring A] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) A) (σ : Equiv.Perm (Fin n)) :
    matrixWordProd M ((List.finRange n).map fun c ↦ (c, σ c)) =
      ((List.finRange n).map fun c ↦ M c (σ c)).prod := by
  rw [matrixWordProd_def, List.map_map]; rfl

/-- Biword-weight form of Lemma 7.2 (`l:clow-cancel`): for a $\mathbf{q}$-CF matrix `M` with
everywhere-nonzero `q`, the $\mathbf{q}$-weight of `permEquivCycleDecomp n σ` equals the
$\mathbf{q}$-weight of the column word `(List.finRange n, List.ofFn σ)`. -/
theorem clowSeqBqWeight_permEquivCycleDecomp_eq_bqWordWeight {𝕜 A : Type*}
    [Field 𝕜] [Ring A] [Algebra 𝕜 A] {n : ℕ} {q : StrictPair n → 𝕜}
    {M : Matrix (Fin n) (Fin n) A} (hM : IsQCFMatrix q M) (hq : NonzeroParam q)
    (σ : Equiv.Perm (Fin n)) :
    clowSeqBqWeight q M (permEquivCycleDecomp n σ).1.1 =
      bqWordWeight q M (List.finRange n) (List.ofFn σ) := by
  rw [← bqArcsWeight_clowSeq_arcs,
    bqArcsWeight_eq_of_adjRowNeqSwap (adjRowNeqSwap_arcs_permEquivCycleDecomp σ) hM hq,
    bqArcsWeight_def, map_fst_permArcs, map_snd_permArcs]

/-- Lemma 7.2 (`l:clow-cancel`): for any $\mathbf{q}$-CF matrix `M` with everywhere-nonzero `q`
and any permutation `σ : Equiv.Perm (Fin n)`, the $\mathbf{q}$-weight of the canonical cycle
decomposition `permEquivCycleDecomp n σ` equals
$\mathbf{q}^{-\mathrm{INV}(\sigma)} M_{1,\sigma(1)} \cdots M_{n,\sigma(n)}$. -/
theorem clowSeqBqWeight_permEquivCycleDecomp_of_isQCFMatrix {𝕜 A : Type*}
    [Field 𝕜] [Ring A] [Algebra 𝕜 A] {n : ℕ} {q : StrictPair n → 𝕜}
    {M : Matrix (Fin n) (Fin n) A} (hM : IsQCFMatrix q M) (hq : NonzeroParam q)
    (σ : Equiv.Perm (Fin n)) :
    clowSeqBqWeight q M (permEquivCycleDecomp n σ).1.1 =
      (bqInvProd q (List.ofFn σ))⁻¹ • ((List.finRange n).map fun c ↦ M c (σ c)).prod := by
  rw [← bqArcsWeight_clowSeq_arcs,
    bqArcsWeight_eq_of_adjRowNeqSwap (adjRowNeqSwap_arcs_permEquivCycleDecomp σ) hM hq,
    bqArcsWeight_eq_smul_matrixWordProd, map_fst_permArcs, map_snd_permArcs,
    bqInvProd_finRange, one_mul, matrixWordProd_permArcs]

/-- Lemma 7.2 (`l:clow-cancel`) in the universal $\mathbf{q}$-CF algebra `QCFAlgebra 𝕜 n q`. -/
theorem clowSeqBqWeight_permEquivCycleDecomp_qcfGenMatrix {𝕜 : Type*} [Field 𝕜] {n : ℕ}
    {q : StrictPair n → 𝕜} (hq : NonzeroParam q) (σ : Equiv.Perm (Fin n)) :
    clowSeqBqWeight q (qcfGenMatrix 𝕜 n q) (permEquivCycleDecomp n σ).1.1 =
      (bqInvProd q (List.ofFn σ))⁻¹ •
        ((List.finRange n).map fun c ↦ qcfGenMatrix 𝕜 n q c (σ c)).prod :=
  clowSeqBqWeight_permEquivCycleDecomp_of_isQCFMatrix (isQCFMatrix_qcfGenMatrix 𝕜 n q) hq σ

/-- Arbitrary-ring Cartier–Foata form of Lemma 7.2: for any CF matrix `M`, the cycle-decomposition
weight of `permEquivCycleDecomp n σ` equals the column-ordered product
$M_{1,\sigma(1)} \cdots M_{n,\sigma(n)}$. -/
theorem clowSeqWeight_permEquivCycleDecomp_of_isCFMatrix {A : Type*} [Ring A] {n : ℕ}
    {M : Matrix (Fin n) (Fin n) A} (hM : IsCFMatrix M) (σ : Equiv.Perm (Fin n)) :
    clowSeqWeight M (permEquivCycleDecomp n σ).1.1 =
      ((List.finRange n).map fun c ↦ M c (σ c)).prod := by
  rw [clowSeqWeight_def,
    matrixWordProd_eq_of_adjRowNeqSwap_of_isCFMatrix
      (adjRowNeqSwap_arcs_permEquivCycleDecomp σ) hM,
    matrixWordProd_permArcs]

end ClowCancel

/-! ### Corollary 7.3: Cayley–Moore determinantal equality -/

section CayleyMooreCF

/-- Corollary 7.3 (`c:C-M-cf`): for any $\mathbf{q}$-Cartier–Foata matrix `M` over a `𝕜`-algebra
`A` with everywhere-nonzero `q`,
$\mathrm{Cdet}_{\mathbf{q}}(M) = \mathrm{Mdet}_{\mathbf{q}}(M)$. -/
theorem cdetQ_eq_mdetQ_of_isQCFMatrix {𝕜 A : Type*} [Field 𝕜] [Ring A] [Algebra 𝕜 A] {n : ℕ}
    {q : StrictPair n → 𝕜} {M : Matrix (Fin n) (Fin n) A}
    (hM : IsQCFMatrix q M) (hq : NonzeroParam q) :
    cdetQ q M = mdetQ q M := by
  rw [cdetQ_eq_sum_bqWordWeight, mdetQ_eq_sum_perm]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [clowSeqBqWeight_permEquivCycleDecomp_eq_bqWordWeight hM hq σ]

/-- Corollary 7.3 (`c:C-M-cf`) in the universal $\mathbf{q}$-CF algebra `QCFAlgebra 𝕜 n q`. -/
theorem cdetQ_eq_mdetQ_qcfGenMatrix {𝕜 : Type*} [Field 𝕜] {n : ℕ}
    {q : StrictPair n → 𝕜} (hq : NonzeroParam q) :
    cdetQ q (qcfGenMatrix 𝕜 n q) = mdetQ q (qcfGenMatrix 𝕜 n q) :=
  cdetQ_eq_mdetQ_of_isQCFMatrix (isQCFMatrix_qcfGenMatrix 𝕜 n q) hq

/-- Single-parameter specialization of Corollary 7.3: for `q ≠ 0` and any $q$-CF matrix `M`,
$\mathrm{Cdet}_q(M) = \mathrm{Mdet}_q(M)$. -/
theorem cdetSingle_eq_mdetSingle_of_isSingleQCFMatrix {𝕜 A : Type*} [Field 𝕜] [Ring A]
    [Algebra 𝕜 A] {n : ℕ} {q : 𝕜} {M : Matrix (Fin n) (Fin n) A}
    (hM : IsSingleQCFMatrix q M) (hq : q ≠ 0) :
    cdetSingle q M = mdetSingle q M := by
  rw [← cdetQ_constParam, ← mdetQ_constParam]
  exact cdetQ_eq_mdetQ_of_isQCFMatrix ((isQCFMatrix_constParam_iff hq M).mpr hM)
    (nonzeroParam_constParam n hq)

/-- Arbitrary-ring Cartier–Foata specialization of Corollary 7.3: for any CF matrix `M` over any
ring `A`, $\mathrm{Cdet}(M) = \mathrm{Mdet}(M)$. -/
theorem cdet_eq_mdet_of_isCFMatrix {A : Type*} [Ring A] {n : ℕ}
    {M : Matrix (Fin n) (Fin n) A} (hM : IsCFMatrix M) :
    cdet M = mdet M := by
  rw [cdet_def, mdet_eq_sum_perm]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [clowSeqWeight_permEquivCycleDecomp_of_isCFMatrix hM σ]

/-- Universal Cartier–Foata algebra specialization of Corollary 7.3 over any commutative ring
`𝕜`. -/
theorem cdet_eq_mdet_cfGenMatrix {𝕜 : Type*} [CommRing 𝕜] {n : ℕ} :
    cdet (cfGenMatrix 𝕜 n) = mdet (cfGenMatrix 𝕜 n) :=
  cdet_eq_mdet_of_isCFMatrix (isCFMatrix_cfGenMatrix 𝕜 n)

end CayleyMooreCF

/-! ### Lemma 7.4: Merged/split cancellation and Moore–Valiant equality -/

section MooreValiantCF

/-- Characteristic-free cancellation over `DefectedClowSeq n`: if a weight function `w` is
invariant under `mvInvolution`, then the signed sum over all defected clow sequences vanishes.
Partitioning by `IsMerged` pairs merged and split orbits without dividing by `2`. -/
theorem sum_defected_eq_zero_of_weight_mvInvolution {A : Type*} [AddCommGroup A] {n : ℕ}
    (w : ClowSeq n → A)
    (hw : ∀ C : NonNodupClowSeq n, w (mvInvolution C).1 = w C.1) :
    ∑ C : DefectedClowSeq n, (C.1.1.sign : ℤ) • w C.1.1 = 0 := by
  let S₁ : Finset (DefectedClowSeq n) :=
    Finset.univ.filter fun C : DefectedClowSeq n ↦ IsMerged ⟨C.1.1, C.2⟩
  let S₂ : Finset (DefectedClowSeq n) :=
    Finset.univ.filter fun C : DefectedClowSeq n ↦ ¬ IsMerged ⟨C.1.1, C.2⟩
  have hsplit : (∑ C : DefectedClowSeq n, (C.1.1.sign : ℤ) • w C.1.1) =
      (∑ C ∈ S₁, (C.1.1.sign : ℤ) • w C.1.1) +
        (∑ C ∈ S₂, (C.1.1.sign : ℤ) • w C.1.1) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun C : DefectedClowSeq n ↦ IsMerged ⟨C.1.1, C.2⟩) _).symm
  have hsub : ∀ C : DefectedClowSeq n,
      (⟨(mvInvolutionN n C).1.1, (mvInvolutionN n C).2⟩ : NonNodupClowSeq n) =
        mvInvolution ⟨C.1.1, C.2⟩ := fun C ↦ Subtype.ext (coe_mvInvolutionN C)
  have hinv : ∀ D : DefectedClowSeq n, mvInvolutionN n (mvInvolutionN n D) = D := fun D ↦ by
    ext1; ext1
    rw [coe_mvInvolutionN, hsub D, mvInvolution_mvInvolution]
  have hbij : (∑ C ∈ S₂, (C.1.1.sign : ℤ) • w C.1.1) =
      ∑ C ∈ S₁, -((C.1.1.sign : ℤ) • w C.1.1) := by
    symm
    refine Finset.sum_nbij (mvInvolutionN n) ?_ (mvInvolutionN n).injective.injOn ?_ ?_
    · intro C hC
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [hsub C, isMerged_mvInvolution_iff]
      exact not_not.mpr (Finset.mem_filter.mp hC).2
    · intro D hD
      refine ⟨mvInvolutionN n D, ?_, hinv D⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [hsub D, isMerged_mvInvolution_iff]
      exact (Finset.mem_filter.mp hD).2
    · intro C _
      rw [coe_mvInvolutionN, sign_mvInvolution, hw ⟨C.1.1, C.2⟩, Units.val_neg, neg_zsmul]
  rw [hsplit, hbij, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun _ _ ↦ add_neg_cancel _

/-- Vanishing of the signed $\mathbf{q}$-weight sum over defected clow sequences for any
$\mathbf{q}$-CF matrix `M` with everywhere-nonzero `q`. -/
theorem defectedSignedBqSum_eq_zero_of_isQCFMatrix {𝕜 A : Type*} [Field 𝕜] [Ring A]
    [Algebra 𝕜 A] {n : ℕ} {q : StrictPair n → 𝕜} {M : Matrix (Fin n) (Fin n) A}
    (hM : IsQCFMatrix q M) (hq : NonzeroParam q) :
    defectedSignedBqSum q M = 0 := by
  rw [defectedSignedBqSum_def]
  exact sum_defected_eq_zero_of_weight_mvInvolution (clowSeqBqWeight q M)
    (clowSeqBqWeight_mvInvolution_of_isQCFMatrix hM hq)

/-- Vanishing of the signed weight sum over defected clow sequences for any Cartier–Foata matrix
`M` over an arbitrary ring `A`. -/
theorem defectedSignedSum_eq_zero_of_isCFMatrix {A : Type*} [Ring A] {n : ℕ}
    {M : Matrix (Fin n) (Fin n) A} (hM : IsCFMatrix M) :
    defectedSignedSum M = 0 := by
  rw [defectedSignedSum_def]
  exact sum_defected_eq_zero_of_weight_mvInvolution (clowSeqWeight M)
    (clowSeqWeight_mvInvolution_of_isCFMatrix hM)

/-- Lemma 7.4 (`t:clow-cf-qij`): for any $\mathbf{q}$-Cartier–Foata matrix `M` over a
`𝕜`-algebra `A` with everywhere-nonzero `q`,
$\mathrm{Mdet}_{\mathbf{q}}(M) = \mathrm{Vdet}_{\mathbf{q}}(M)$. -/
theorem mdetQ_eq_vdetQ_of_isQCFMatrix {𝕜 A : Type*} [Field 𝕜] [Ring A] [Algebra 𝕜 A] {n : ℕ}
    {q : StrictPair n → 𝕜} {M : Matrix (Fin n) (Fin n) A}
    (hM : IsQCFMatrix q M) (hq : NonzeroParam q) :
    mdetQ q M = vdetQ q M := by
  rw [vdetQ_eq_mdetQ_add_defected, defectedSignedBqSum_eq_zero_of_isQCFMatrix hM hq, add_zero]

/-- Lemma 7.4 (`t:clow-cf-qij`) in the universal $\mathbf{q}$-CF algebra `QCFAlgebra 𝕜 n q`. -/
theorem mdetQ_eq_vdetQ_qcfGenMatrix {𝕜 : Type*} [Field 𝕜] {n : ℕ}
    {q : StrictPair n → 𝕜} (hq : NonzeroParam q) :
    mdetQ q (qcfGenMatrix 𝕜 n q) = vdetQ q (qcfGenMatrix 𝕜 n q) :=
  mdetQ_eq_vdetQ_of_isQCFMatrix (isQCFMatrix_qcfGenMatrix 𝕜 n q) hq

/-- Single-parameter specialization of Lemma 7.4: for `q ≠ 0` and any $q$-CF matrix `M`,
$\mathrm{Mdet}_q(M) = \mathrm{Vdet}_q(M)$. -/
theorem mdetSingle_eq_vdetSingle_of_isSingleQCFMatrix {𝕜 A : Type*} [Field 𝕜] [Ring A]
    [Algebra 𝕜 A] {n : ℕ} {q : 𝕜} {M : Matrix (Fin n) (Fin n) A}
    (hM : IsSingleQCFMatrix q M) (hq : q ≠ 0) :
    mdetSingle q M = vdetSingle q M := by
  rw [← mdetQ_constParam, ← vdetQ_constParam]
  exact mdetQ_eq_vdetQ_of_isQCFMatrix ((isQCFMatrix_constParam_iff hq M).mpr hM)
    (nonzeroParam_constParam n hq)

/-- Arbitrary-ring Cartier–Foata specialization of Lemma 7.4: for any CF matrix `M` over any
ring `A`, $\mathrm{Mdet}(M) = \mathrm{Vdet}(M)$. -/
theorem mdet_eq_vdet_of_isCFMatrix {A : Type*} [Ring A] {n : ℕ}
    {M : Matrix (Fin n) (Fin n) A} (hM : IsCFMatrix M) :
    mdet M = vdet M := by
  rw [vdet_eq_mdet_add_defected, defectedSignedSum_eq_zero_of_isCFMatrix hM, add_zero]

/-- Universal Cartier–Foata algebra specialization of Lemma 7.4 over any commutative ring `𝕜`. -/
theorem mdet_eq_vdet_cfGenMatrix {𝕜 : Type*} [CommRing 𝕜] {n : ℕ} :
    mdet (cfGenMatrix 𝕜 n) = vdet (cfGenMatrix 𝕜 n) :=
  mdet_eq_vdet_of_isCFMatrix (isCFMatrix_cfGenMatrix 𝕜 n)

/-- Combined Cayley–Valiant determinantal equality for $\mathbf{q}$-Cartier–Foata matrices:
$\mathrm{Cdet}_{\mathbf{q}}(M) = \mathrm{Vdet}_{\mathbf{q}}(M)$. -/
theorem cdetQ_eq_vdetQ_of_isQCFMatrix {𝕜 A : Type*} [Field 𝕜] [Ring A] [Algebra 𝕜 A] {n : ℕ}
    {q : StrictPair n → 𝕜} {M : Matrix (Fin n) (Fin n) A}
    (hM : IsQCFMatrix q M) (hq : NonzeroParam q) :
    cdetQ q M = vdetQ q M :=
  (cdetQ_eq_mdetQ_of_isQCFMatrix hM hq).trans (mdetQ_eq_vdetQ_of_isQCFMatrix hM hq)

/-- Combined Cayley–Valiant determinantal equality in the universal $\mathbf{q}$-CF algebra. -/
theorem cdetQ_eq_vdetQ_qcfGenMatrix {𝕜 : Type*} [Field 𝕜] {n : ℕ}
    {q : StrictPair n → 𝕜} (hq : NonzeroParam q) :
    cdetQ q (qcfGenMatrix 𝕜 n q) = vdetQ q (qcfGenMatrix 𝕜 n q) :=
  cdetQ_eq_vdetQ_of_isQCFMatrix (isQCFMatrix_qcfGenMatrix 𝕜 n q) hq

/-- Combined single-parameter Cayley–Valiant equality for $q$-CF matrices with `q ≠ 0`. -/
theorem cdetSingle_eq_vdetSingle_of_isSingleQCFMatrix {𝕜 A : Type*} [Field 𝕜] [Ring A]
    [Algebra 𝕜 A] {n : ℕ} {q : 𝕜} {M : Matrix (Fin n) (Fin n) A}
    (hM : IsSingleQCFMatrix q M) (hq : q ≠ 0) :
    cdetSingle q M = vdetSingle q M :=
  (cdetSingle_eq_mdetSingle_of_isSingleQCFMatrix hM hq).trans
    (mdetSingle_eq_vdetSingle_of_isSingleQCFMatrix hM hq)

/-- Combined arbitrary-ring Cayley–Valiant determinantal equality for Cartier–Foata matrices:
$\mathrm{Cdet}(M) = \mathrm{Vdet}(M)$. -/
theorem cdet_eq_vdet_of_isCFMatrix {A : Type*} [Ring A] {n : ℕ}
    {M : Matrix (Fin n) (Fin n) A} (hM : IsCFMatrix M) :
    cdet M = vdet M :=
  (cdet_eq_mdet_of_isCFMatrix hM).trans (mdet_eq_vdet_of_isCFMatrix hM)

/-- Combined Cayley–Valiant equality in the universal Cartier–Foata algebra over any commutative
ring `𝕜`. -/
theorem cdet_eq_vdet_cfGenMatrix {𝕜 : Type*} [CommRing 𝕜] {n : ℕ} :
    cdet (cfGenMatrix 𝕜 n) = vdet (cfGenMatrix 𝕜 n) :=
  cdet_eq_vdet_of_isCFMatrix (isCFMatrix_cfGenMatrix 𝕜 n)

end MooreValiantCF

end Papers.arxiv_2607_13186

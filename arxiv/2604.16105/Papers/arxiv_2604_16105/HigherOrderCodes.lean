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

public import PaperLib.LinearAlgebra.PiTensorProduct.Basic
public import PaperLib.LinearAlgebra.PiTensorProduct.SegreCone
public import Papers.arxiv_2604_16105.BilinearizedQuotient

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Higher-Order Tensors, Multilinearised $q$-Polynomials, and Roth-Tensor Codes

This module formalizes the first part of the Section 6 introduction
(`\label{sec:Generalisation}`, lines 1538–1556 and 1571–1573) of Eimear Byrne, Alain Couvreur,
and Lucien François, *"Decoding Algorithms for Tensor Codes"* (`arXiv:2604.16105v1`), with
higher-order weights, slices, fibres, Proposition 6.1, and Subsection 6.1 fibre-wise decoders
continued in `Papers/arxiv_2604_16105/HigherOrderFibreDecoding.lean`:

1. **Higher-Order Tensors and Canonical `PiTensorProduct` Bridge (lines 1541–1556, 1572)**:
   - $(m+1)$-tensors `TensorHigher m n F` and $m$-arrays `ArrayM m n L`.
   - Canonical bridge `tensorHigherToPiTensorEquiv` onto
     $\bigotimes_{j : \mathrm{Fin}\,(m+1)} (F^n)$ via `PiTensorProduct.piFunEquiv`, coordinate
     tensor rank `higherTensorRank`, array isomorphism `tensorHigherToArrayEquiv`
     ($\mathfrak{s}_\omega$), `arrayTensorRank`, basis independence
     `arrayTensorRank_tensorHigherToArrayEquiv`, and the $m = 1$ identification
     `arrayTensorRank_eq_vecRankWeight`.

2. **Multilinearised $q$-Polynomials, Quotient, and $\mathcal{C}_\alpha(\mathcal{S})$**:
   - `MultilinearizedPoly m L` ($\mathscr{M}_{q, L}[X_1, \dots, X_m]$), partial $q$-degrees
     `qDegCoord`, multilinear evaluation `evalMultilinearMap` / `evalMultilinear`.
   - Modulo-$n$ reduction `reduceMultiMod`, subspace `subspaceUXBullet` ($U_{X_\bullet}$),
     quotient basis `quotBasisHigher`, isomorphisms `isoI1Higher` and `isoI2Higher`,
     $\mathrm{ev} = I_2 \circ I_1$ (`quotEvalEquivHigher`), `evalMultiRothCode`
     ($\mathcal{C}_\alpha(\mathcal{S})$), dimension $|\mathcal{S}|$, parity checks, and
     evaluation-vanishing uniqueness `eq_zero_of_evalMultilinear_eq_zero`.

## Main declarations

- `Papers.arxiv_2604_16105.TensorHigher`, `Papers.arxiv_2604_16105.ArrayM`,
  `Papers.arxiv_2604_16105.tensorHigherToPiTensorEquiv`,
  `Papers.arxiv_2604_16105.higherTensorRank`,
  `Papers.arxiv_2604_16105.tensorHigherToArrayEquiv`,
  `Papers.arxiv_2604_16105.HasArrayTensorRankLe`,
  `Papers.arxiv_2604_16105.arrayTensorRank`,
  `Papers.arxiv_2604_16105.arrayTensorRank_tensorHigherToArrayEquiv`,
  `Papers.arxiv_2604_16105.arrayTensorRank_eq_vecRankWeight`
- `Papers.arxiv_2604_16105.MultilinearizedPoly`, `Papers.arxiv_2604_16105.qDegCoord`,
  `Papers.arxiv_2604_16105.evalMultilinear`, `Papers.arxiv_2604_16105.evalMultilinearMap`,
  `Papers.arxiv_2604_16105.subspaceUXBullet`,
  `Papers.arxiv_2604_16105.subspaceUXBullet_eq_iSup_range`,
  `Papers.arxiv_2604_16105.quotBasisHigher`, `Papers.arxiv_2604_16105.isoI1Higher`,
  `Papers.arxiv_2604_16105.isoI2Higher`, `Papers.arxiv_2604_16105.quotEvalEquivHigher`,
  `Papers.arxiv_2604_16105.evalMultiRothCode`,
  `Papers.arxiv_2604_16105.finrank_evalMultiRothCode`,
  `Papers.arxiv_2604_16105.mem_associatedHigherTensorCode_evalMultiRothCode_iff`,
  `Papers.arxiv_2604_16105.eq_zero_of_evalMultilinear_eq_zero`

## Source correspondence

- Section 6 intro (`\label{sec:Generalisation}`, lines 1538–1556, 1571–1573): higher-order
  tensors, `PiTensorProduct` tensor rank, $\mathfrak{s}_\omega$, $m = 1$ remark,
  `MultilinearizedPoly`, $U_{X_\bullet}$, `evalMultiRothCode`, dimension, and parity checks.

## Formalization Notes

None (minor prose typos at lines 1548 and 1549 — $\mathscr{M}_{n,\mathbb{F}_{q^n}}$ for
$\mathscr{M}_{q,\mathbb{F}_{q^n}}$ and $X_n$ for $X_m$ — are silently corrected).
-/

public section

open scoped BigOperators TensorProduct

namespace Papers.arxiv_2604_16105

/-! ### Higher-Order Tensors and Canonical `PiTensorProduct` Bridge -/

section HigherTensorBridge

/-- Coordinate $(m+1)$-tensor of size $n \times \cdots \times n$ over $F$. -/
abbrev TensorHigher (m n : ℕ) (F : Type*) := (Fin (m + 1) → Fin n) → F

/-- $m$-dimensional array of size $n \times \cdots \times n$ with entries in $L$. -/
abbrev ArrayM (m n : ℕ) (L : Type*) := (Fin m → Fin n) → L

/-- Canonical $F$-linear equivalence between $(m+1)$-tensors `TensorHigher m n F` and the
indexed tensor product $\bigotimes_{j : \mathrm{Fin}\,(m+1)} (F^n)$ via
`PiTensorProduct.piFunEquiv`. -/
noncomputable def tensorHigherToPiTensorEquiv (m n : ℕ) (F : Type*) [Field F] :
    TensorHigher m n F ≃ₗ[F] (⨂[F] _ : Fin (m + 1), (Fin n → F)) :=
  (PiTensorProduct.piFunEquiv (R := F) (fun _ : Fin (m + 1) ↦ Fin n)).symm

lemma tensorHigherToPiTensorEquiv_def (m n : ℕ) (F : Type*) [Field F] :
    tensorHigherToPiTensorEquiv m n F =
      (PiTensorProduct.piFunEquiv (R := F) (fun _ : Fin (m + 1) ↦ Fin n)).symm := by rfl

@[simp, grind =] lemma tensorHigherToPiTensorEquiv_symm_tprod {m n : ℕ} {F : Type*} [Field F]
    (u : Fin (m + 1) → Fin n → F) (g : Fin (m + 1) → Fin n) :
    (tensorHigherToPiTensorEquiv m n F).symm (⨂ₜ[F] k, u k) g = ∏ k : Fin (m + 1), u k (g k) := by
  change (PiTensorProduct.piFunEquiv (R := F) (fun _ : Fin (m + 1) ↦ Fin n)) (⨂ₜ[F] k, u k) g = _
  exact PiTensorProduct.piFunEquiv_tprod_apply _ u g

/-- Tensor-rank of $\Gamma \in (F^n)^{\otimes (m+1)}$ defined via the canonical
`PiTensorProduct.tensorRank`. -/
noncomputable def higherTensorRank {m n : ℕ} (F : Type*) [Field F] (Γ : TensorHigher m n F) : ℕ :=
  PiTensorProduct.tensorRank F (fun _ : Fin (m + 1) ↦ Fin n → F)
    (tensorHigherToPiTensorEquiv m n F Γ)

theorem higherTensorRank_def {m n : ℕ} (F : Type*) [Field F] (Γ : TensorHigher m n F) :
    higherTensorRank F Γ =
      PiTensorProduct.tensorRank F (fun _ : Fin (m + 1) ↦ Fin n → F)
        (tensorHigherToPiTensorEquiv m n F Γ) := by rfl

@[simp, grind =] lemma higherTensorRank_zero {m n : ℕ} {F : Type*} [Field F] :
    higherTensorRank F (0 : TensorHigher m n F) = 0 := by
  simp [higherTensorRank_def]

@[simp, grind =] lemma higherTensorRank_eq_zero_iff {m n : ℕ} {F : Type*} [Field F]
    (Γ : TensorHigher m n F) :
    higherTensorRank F Γ = 0 ↔ Γ = 0 := by
  rw [higherTensorRank_def, PiTensorProduct.tensorRank_eq_zero_iff]
  exact (tensorHigherToPiTensorEquiv m n F).map_eq_zero_iff

lemma higherTensorRank_le_iff {m n : ℕ} {F : Type*} [Field F] (Γ : TensorHigher m n F) (R : ℕ) :
    higherTensorRank F Γ ≤ R ↔
      PiTensorProduct.HasTensorRankAtMost F (fun _ : Fin (m + 1) ↦ Fin n → F) R
        (tensorHigherToPiTensorEquiv m n F Γ) :=
  PiTensorProduct.tensorRank_le_iff

/-- The $F$-linear isomorphism $\mathfrak{s}_\omega : (F^n)^{\otimes (m+1)} \simeqₗ[F]
L^{n^{\times m}}$ induced by an $F$-basis $\omega$ of $L$. -/
noncomputable def tensorHigherToArrayEquiv {m n : ℕ} {F L : Type*} [Field F] [Field L]
    [Algebra F L] (ω : Module.Basis (Fin n) F L) :
    TensorHigher m n F ≃ₗ[F] ArrayM m n L where
  toFun Γ i := ∑ k : Fin n, Γ (Fin.snoc i k) • ω k
  invFun T g := ω.repr (T (Fin.init g)) (g (Fin.last m))
  left_inv Γ := by
    ext g
    simp [map_sum, map_smul, Module.Basis.repr_self, Finsupp.single_apply, Fin.snoc_init_self]
  right_inv T := by
    ext i
    simp [Fin.init_snoc, Fin.snoc_last, ω.sum_repr]
  map_add' Γ₁ Γ₂ := by
    ext i
    simp [add_smul, Finset.sum_add_distrib]
  map_smul' c Γ := by
    ext i
    simp [Finset.smul_sum, mul_smul]

@[simp, grind =] lemma tensorHigherToArrayEquiv_apply {m n : ℕ} {F L : Type*} [Field F] [Field L]
    [Algebra F L] (ω : Module.Basis (Fin n) F L) (Γ : TensorHigher m n F) (i : Fin m → Fin n) :
    tensorHigherToArrayEquiv ω Γ i = ∑ k : Fin n, Γ (Fin.snoc i k) • ω k := by rfl

@[simp, grind =] lemma tensorHigherToArrayEquiv_symm_apply {m n : ℕ} {F L : Type*} [Field F]
    [Field L] [Algebra F L] (ω : Module.Basis (Fin n) F L) (T : ArrayM m n L)
    (g : Fin (m + 1) → Fin n) :
    (tensorHigherToArrayEquiv ω).symm T g = ω.repr (T (Fin.init g)) (g (Fin.last m)) := by rfl

/-- Predicate that an $m$-array $T \in L^{n^{\times m}}$ admits an $R$-term rank-$1$ decomposition
$T = \sum_{r=1}^R \gamma_r \otimes \bigotimes_{j=1}^m u_{r, j}$ over $F$. -/
def HasArrayTensorRankLe {m n : ℕ} (F : Type*) {L : Type*} [CommSemiring F] [AddCommMonoid L]
    [Module F L] (T : ArrayM m n L) (R : ℕ) : Prop :=
  ∃ (u : Fin R → Fin m → Fin n → F) (γ : Fin R → L),
    T = ∑ r : Fin R, fun i ↦ (∏ j : Fin m, u r j (i j)) • γ r

@[grind =] lemma hasArrayTensorRankLe_iff {m n : ℕ} (F : Type*) {L : Type*} [CommSemiring F]
    [AddCommMonoid L] [Module F L] (T : ArrayM m n L) (R : ℕ) :
    HasArrayTensorRankLe F T R ↔
      ∃ (u : Fin R → Fin m → Fin n → F) (γ : Fin R → L),
        T = ∑ r : Fin R, fun i ↦ (∏ j : Fin m, u r j (i j)) • γ r := Iff.rfl

/-- Tensor-rank $\mathrm{trank}_F(T)$ of an $m$-array $T \in L^{n^{\times m}}$. -/
noncomputable def arrayTensorRank {m n : ℕ} (F : Type*) {L : Type*} [CommSemiring F]
    [AddCommMonoid L] [Module F L] (T : ArrayM m n L) : ℕ :=
  sInf {R : ℕ | HasArrayTensorRankLe F T R}

theorem arrayTensorRank_def {m n : ℕ} (F : Type*) {L : Type*} [CommSemiring F] [AddCommMonoid L]
    [Module F L] (T : ArrayM m n L) :
    arrayTensorRank F T = sInf {R : ℕ | HasArrayTensorRankLe F T R} := by rfl

lemma arrayTensorRank_le_of_hasArrayTensorRankLe {m n : ℕ} {F L : Type*} [CommSemiring F]
    [AddCommMonoid L] [Module F L] {T : ArrayM m n L} {R : ℕ}
    (h : HasArrayTensorRankLe F T R) : arrayTensorRank F T ≤ R :=
  Nat.sInf_le h

lemma hasArrayTensorRankLe_pow {m n : ℕ} {F L : Type*} [CommSemiring F] [AddCommMonoid L]
    [Module F L] (T : ArrayM m n L) : HasArrayTensorRankLe F T (n ^ m) := by
  classical
  let e : Fin (n ^ m) ≃ (Fin m → Fin n) := (Fintype.equivFinOfCardEq (by simp)).symm
  refine ⟨fun r j ↦ Pi.single (M := fun _ ↦ F) (e r j) 1, fun r ↦ T (e r), ?_⟩
  ext i
  simp only [Finset.sum_apply]
  rw [Finset.sum_eq_single (e.symm i)]
  · simp
  · intro r _ hr
    have hne : e r ≠ i := fun h ↦ hr (by rw [← h, Equiv.symm_apply_apply])
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
    have h0 : (∏ k : Fin m, Pi.single (M := fun _ ↦ F) (e r k) 1 (i k)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj.symm])
    rw [h0, zero_smul]
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma hasArrayTensorRankLe_arrayTensorRank {m n : ℕ} {F L : Type*} [CommSemiring F]
    [AddCommMonoid L] [Module F L] (T : ArrayM m n L) :
    HasArrayTensorRankLe F T (arrayTensorRank F T) :=
  Nat.sInf_mem (s := {R : ℕ | HasArrayTensorRankLe F T R}) ⟨n ^ m, hasArrayTensorRankLe_pow T⟩

lemma hasArrayTensorRankLe_mono {m n : ℕ} {F L : Type*} [CommSemiring F] [AddCommMonoid L]
    [Module F L] {T : ArrayM m n L} {R₁ R₂ : ℕ} (hR : R₁ ≤ R₂)
    (h : HasArrayTensorRankLe F T R₁) : HasArrayTensorRankLe F T R₂ := by
  rcases h with ⟨u, γ, rfl⟩
  refine ⟨fun r ↦ if hr : r.1 < R₁ then u ⟨r.1, hr⟩ else 0,
    fun r ↦ if hr : r.1 < R₁ then γ ⟨r.1, hr⟩ else 0, ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hR
  ext i
  simp only [Finset.sum_apply, Fin.sum_univ_add, Fin.val_castAdd, Fin.isLt, ↓reduceDIte,
    Fin.eta, Fin.val_natAdd]
  have hzero : (∑ x : Fin k, (∏ j : Fin m,
      (if h : R₁ + x.1 < R₁ then u ⟨R₁ + x.1, h⟩ else 0) j (i j)) •
      (if h : R₁ + x.1 < R₁ then γ ⟨R₁ + x.1, h⟩ else 0)) = 0 :=
    Finset.sum_eq_zero fun x _ ↦ by
      have hnot : ¬ R₁ + x.1 < R₁ := by omega
      simp [hnot]
  rw [hzero, add_zero]

lemma arrayTensorRank_le_iff {m n : ℕ} {F L : Type*} [CommSemiring F] [AddCommMonoid L]
    [Module F L] (T : ArrayM m n L) (R : ℕ) :
    arrayTensorRank F T ≤ R ↔ HasArrayTensorRankLe F T R :=
  ⟨fun h ↦ hasArrayTensorRankLe_mono h (hasArrayTensorRankLe_arrayTensorRank T),
    arrayTensorRank_le_of_hasArrayTensorRankLe⟩

@[simp, grind =] lemma arrayTensorRank_zero {m n : ℕ} {F L : Type*} [CommSemiring F]
    [AddCommMonoid L] [Module F L] :
    arrayTensorRank F (0 : ArrayM m n L) = 0 :=
  Nat.eq_zero_of_le_zero <|
    arrayTensorRank_le_of_hasArrayTensorRankLe ⟨Fin.elim0, Fin.elim0, by simp⟩

@[simp, grind =] lemma arrayTensorRank_eq_zero_iff {m n : ℕ} {F L : Type*} [CommSemiring F]
    [AddCommMonoid L] [Module F L] (T : ArrayM m n L) :
    arrayTensorRank F T = 0 ↔ T = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ arrayTensorRank_zero⟩
  have h0 := hasArrayTensorRankLe_arrayTensorRank (F := F) T
  rw [h] at h0
  rcases h0 with ⟨_, _, hT⟩
  simpa using hT

@[simp, grind =] lemma arrayTensorRank_neg {m n : ℕ} {F L : Type*} [CommRing F]
    [AddCommGroup L] [Module F L] (T : ArrayM m n L) :
    arrayTensorRank F (-T) = arrayTensorRank F T := by
  rw [arrayTensorRank_def, arrayTensorRank_def]
  congr 1; ext R
  constructor <;> (rintro ⟨u, γ, h⟩; refine ⟨u, -γ, ?_⟩)
  · have h' : T = -∑ r : Fin R, fun i ↦ (∏ j : Fin m, u r j (i j)) • γ r :=
      neg_eq_iff_eq_neg.mp h
    rw [h', ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by ext i; simp
  · rw [h, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by ext i; simp

lemma arrayTensorRank_add_le {m n : ℕ} {F L : Type*} [CommSemiring F]
    [AddCommMonoid L] [Module F L] (T₁ T₂ : ArrayM m n L) :
    arrayTensorRank F (T₁ + T₂) ≤ arrayTensorRank F T₁ + arrayTensorRank F T₂ := by
  rcases hasArrayTensorRankLe_arrayTensorRank (F := F) T₁ with ⟨u₁, γ₁, h₁⟩
  rcases hasArrayTensorRankLe_arrayTensorRank (F := F) T₂ with ⟨u₂, γ₂, h₂⟩
  refine arrayTensorRank_le_of_hasArrayTensorRankLe
    ⟨Fin.append u₁ u₂, Fin.append γ₁ γ₂, ?_⟩
  ext i
  have h₁i : T₁ i = ∑ r, (∏ j : Fin m, u₁ r j (i j)) • γ₁ r := by simpa using congr_fun h₁ i
  have h₂i : T₂ i = ∑ r, (∏ j : Fin m, u₂ r j (i j)) • γ₂ r := by simpa using congr_fun h₂ i
  simp only [Pi.add_apply, Finset.sum_apply, Fin.sum_univ_add, Fin.append_left, Fin.append_right]
  rw [h₁i, h₂i]

lemma hasArrayTensorRankLe_tensorHigherToArrayEquiv_iff {m n : ℕ} {F L : Type*} [Field F]
    [Field L] [Algebra F L] (ω : Module.Basis (Fin n) F L) (Γ : TensorHigher m n F) (R : ℕ) :
    HasArrayTensorRankLe F (tensorHigherToArrayEquiv ω Γ) R ↔
      PiTensorProduct.HasTensorRankAtMost F (fun _ : Fin (m + 1) ↦ Fin n → F) R
        (tensorHigherToPiTensorEquiv m n F Γ) := by
  rw [PiTensorProduct.hasTensorRankAtMost_iff]
  constructor
  · rintro ⟨u, γ, hT⟩
    refine ⟨fun r ↦ Fin.snoc (u r) (fun k ↦ ω.repr (γ r) k), ?_⟩
    apply (tensorHigherToPiTensorEquiv m n F).symm.injective
    rw [LinearEquiv.symm_apply_apply, map_sum]
    apply (tensorHigherToArrayEquiv ω).injective
    rw [hT, map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    ext i
    simp only [tensorHigherToArrayEquiv_apply, tensorHigherToPiTensorEquiv_symm_tprod,
      Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
    have hsm : (∑ k : Fin n, ((∏ j : Fin m, u r j (i j)) * ω.repr (γ r) k) • ω k) =
        (∏ j : Fin m, u r j (i j)) • ∑ k : Fin n, ω.repr (γ r) k • ω k := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by rw [smul_smul]
    rw [hsm, ω.sum_repr (γ r)]
  · rintro ⟨f, hf⟩
    refine ⟨fun r j ↦ f r j.castSucc, fun r ↦ ∑ k : Fin n, f r (Fin.last m) k • ω k, ?_⟩
    have h := congr_arg (tensorHigherToPiTensorEquiv m n F).symm hf
    rw [LinearEquiv.symm_apply_apply, map_sum] at h
    rw [← h, map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    ext i
    simp only [tensorHigherToArrayEquiv_apply, tensorHigherToPiTensorEquiv_symm_tprod,
      Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_smul]

/-- Basis-independence of tensor rank (lines 1545 & 1552): for any $F$-basis $\omega$ of $L$
and $\Gamma \in (F^n)^{\otimes (m+1)}$, $\mathrm{trank}_F(\mathfrak{s}_\omega(\Gamma)) =
\mathrm{trank}(\Gamma)$. -/
theorem arrayTensorRank_tensorHigherToArrayEquiv {m n : ℕ} {F L : Type*} [Field F] [Field L]
    [Algebra F L] (ω : Module.Basis (Fin n) F L) (Γ : TensorHigher m n F) :
    arrayTensorRank F (tensorHigherToArrayEquiv ω Γ) = higherTensorRank F Γ := by
  rw [arrayTensorRank_def, higherTensorRank_def, PiTensorProduct.tensorRank_def]
  congr 1; ext R
  exact hasArrayTensorRankLe_tensorHigherToArrayEquiv_iff ω Γ R

theorem arrayTensorRank_eq_higherTensorRank_symm {m n : ℕ} {F L : Type*} [Field F] [Field L]
    [Algebra F L] (ω : Module.Basis (Fin n) F L) (T : ArrayM m n L) :
    arrayTensorRank F T = higherTensorRank F ((tensorHigherToArrayEquiv ω).symm T) := by
  simpa using arrayTensorRank_tensorHigherToArrayEquiv ω ((tensorHigherToArrayEquiv ω).symm T)

/-- Remark 6.2 (line 1572): For $m = 1$, the tensor-rank of $T \in L^{n}$ coincides with its
$\mathbb{F}_q$-rank weight $\mathrm{rank}_F(T)$. -/
theorem arrayTensorRank_eq_vecRankWeight {n : ℕ} {F L : Type*} [Field F] [Field L] [Algebra F L]
    [FiniteDimensional F L] (T : ArrayM 1 n L) :
    arrayTensorRank F T = vecRankWeight F (fun k : Fin n ↦ T (fun _ ↦ k)) := by
  classical
  let v : Fin n → L := fun k ↦ T (fun _ ↦ k)
  let W : Submodule F L := Submodule.span F (Set.range v)
  refine le_antisymm ?_ ?_
  · let b := Module.finBasis F W
    let R := Module.finrank F W
    refine arrayTensorRank_le_of_hasArrayTensorRankLe
      ⟨fun r _ k ↦ b.repr ⟨v k, Submodule.subset_span ⟨k, rfl⟩⟩ r, fun r ↦ (b r).1, ?_⟩
    ext i
    simp only [Finset.sum_apply, Fin.prod_univ_one]
    have hi : i = (fun _ ↦ i 0) := funext fun j ↦ by rw [Fin.fin_one_eq_zero j]
    have hsum : (∑ r : Fin R, b.repr ⟨v (i 0), Submodule.subset_span ⟨i 0, rfl⟩⟩ r • (b r).1) =
        v (i 0) := by
      calc (∑ r : Fin R, b.repr ⟨v (i 0), Submodule.subset_span ⟨i 0, rfl⟩⟩ r • (b r).1)
          = (∑ r : Fin R, b.repr ⟨v (i 0), Submodule.subset_span ⟨i 0, rfl⟩⟩ r • b r).1 := by
            simp only [Submodule.coe_sum, SetLike.val_smul]
        _ = v (i 0) := by rw [b.sum_repr]
    rw [congrArg T hi]
    exact hsum.symm
  · rcases hasArrayTensorRankLe_arrayTensorRank (F := F) T with ⟨u, γ, hT⟩
    rw [vecRankWeight_def]
    have hsub : W ≤ Submodule.span F (Set.range γ) := by
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      have hTk : T (fun _ ↦ k) =
          ∑ r : Fin (arrayTensorRank F T), (∏ j : Fin 1, u r j k) • γ r := by
        simpa using congr_fun hT (fun _ ↦ k)
      change T (fun _ ↦ k) ∈ Submodule.span F (Set.range γ)
      rw [hTk]
      exact Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
    have _ : Module.Finite F (Submodule.span F (Set.range γ)) :=
      Module.Finite.span_of_finite F (Set.finite_range γ)
    calc Module.finrank F W
        ≤ Module.finrank F (Submodule.span F (Set.range γ)) := Submodule.finrank_mono hsub
      _ ≤ (Set.range γ).toFinset.card := finrank_span_le_card (Set.range γ)
      _ ≤ arrayTensorRank F T := by
          rw [Set.toFinset_range]
          exact Finset.card_image_le.trans (by simp)

end HigherTensorBridge

/-! ### Multilinearised $q$-Polynomials, Quotient, and $\mathcal{C}_\alpha(\mathcal{S})$ -/

section MultilinearizedPolynomials

/-- Multilinearised $q$-polynomials $\mathscr{M}_{q, L}[X_1, \dots, X_m]$, represented by finitely
supported coefficients $(P_s)_{s \in \mathbb{N}_0^m}$ for
$\sum_s P_s \prod_{j=1}^m X_j^{q^{s_j}}$ (lines 1548–1549). -/
abbrev MultilinearizedPoly (m : ℕ) (L : Type*) [Zero L] := (Fin m → ℕ) →₀ L

/-- Partial $q$-degree along the $j$-th variable of $P \in \mathscr{M}_{q, L}[X_1, \dots, X_m]$. -/
def qDegCoord {m : ℕ} {L : Type*} [Zero L] (j : Fin m) (P : MultilinearizedPoly m L) : ℕ :=
  P.support.sup (fun s ↦ s j)

lemma qDegCoord_def {m : ℕ} {L : Type*} [Zero L] (j : Fin m) (P : MultilinearizedPoly m L) :
    qDegCoord j P = P.support.sup (fun s ↦ s j) := by rfl

@[simp, grind =] lemma qDegCoord_zero {m : ℕ} {L : Type*} [Zero L] (j : Fin m) :
    qDegCoord j (0 : MultilinearizedPoly m L) = 0 := by
  simp [qDegCoord_def]

lemma coord_le_qDegCoord {m : ℕ} {L : Type*} [Zero L] {j : Fin m}
    {P : MultilinearizedPoly m L} {s : Fin m → ℕ} (hs : s ∈ P.support) :
    s j ≤ qDegCoord j P :=
  Finset.le_sup (f := fun t : Fin m → ℕ ↦ t j) hs

section EvalMultilinear

variable (F : Type*) [Field F] [Fintype F] {L : Type*} [Field L] [Algebra F L]

/-- Evaluation of a multilinearised $q$-polynomial $P \in \mathscr{M}_{q, L}[X_1, \dots, X_m]$
as an $F$-multilinear map $L^m \to L$. -/
noncomputable def evalMultilinearMap {m : ℕ} (P : MultilinearizedPoly m L) :
    MultilinearMap (RingHom.id F) (fun _ : Fin m ↦ L) L :=
  P.sum fun s c ↦
    (LinearMap.mulLeft F c).compMultilinearMap
      ((MultilinearMap.mkPiAlgebra F (Fin m) L).compLinearMap
        (fun j ↦ (FiniteField.frobeniusAlgHom F L ^ s j).toLinearMap))

/-- Evaluation of a multilinearised $q$-polynomial $P$ at $x \in L^m$. -/
noncomputable def evalMultilinear {m : ℕ} (P : MultilinearizedPoly m L) (x : Fin m → L) : L :=
  evalMultilinearMap F P x

variable {F}

@[simp, grind =] lemma evalMultilinearMap_apply {m : ℕ} (P : MultilinearizedPoly m L)
    (x : Fin m → L) :
    evalMultilinearMap F P x =
      ∑ s ∈ P.support, P s * ∏ j : Fin m, x j ^ (Fintype.card F ^ s j) := by
  simp [evalMultilinearMap, Finsupp.sum, AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom,
    pow_iterate]

@[simp, grind =] lemma evalMultilinear_apply {m : ℕ} (P : MultilinearizedPoly m L)
    (x : Fin m → L) :
    evalMultilinear F P x =
      ∑ s ∈ P.support, P s * ∏ j : Fin m, x j ^ (Fintype.card F ^ s j) :=
  evalMultilinearMap_apply P x

lemma evalMultilinear_eq_evalMultilinearMap {m : ℕ} (P : MultilinearizedPoly m L)
    (x : Fin m → L) :
    evalMultilinear F P x = evalMultilinearMap F P x := by rfl

@[simp] lemma evalMultilinearMap_zero {m : ℕ} :
    evalMultilinearMap F (0 : MultilinearizedPoly m L) = 0 := by
  ext x; simp

lemma evalMultilinear_zero {m : ℕ} (x : Fin m → L) :
    evalMultilinear F (0 : MultilinearizedPoly m L) x = 0 := by
  simp

lemma evalMultilinearMap_add {m : ℕ} (P₁ P₂ : MultilinearizedPoly m L) :
    evalMultilinearMap F (P₁ + P₂) = evalMultilinearMap F P₁ + evalMultilinearMap F P₂ := by
  ext x
  simp only [evalMultilinearMap_apply, add_apply]
  have hsub₁ : P₁.support ⊆ (P₁ + P₂).support ∪ (P₁.support ∪ P₂.support) := by
    intro s hs; exact Finset.mem_union_right _ (Finset.mem_union_left _ hs)
  have hsub₂ : P₂.support ⊆ (P₁ + P₂).support ∪ (P₁.support ∪ P₂.support) := by
    intro s hs; exact Finset.mem_union_right _ (Finset.mem_union_right _ hs)
  have hsub₃ : (P₁ + P₂).support ⊆ (P₁ + P₂).support ∪ (P₁.support ∪ P₂.support) :=
    Finset.subset_union_left
  rw [Finset.sum_subset hsub₃ (fun s _ hs ↦ by
      rw [Finsupp.notMem_support_iff.mp hs, zero_mul]),
    Finset.sum_subset hsub₁ (fun s _ hs ↦ by
      rw [Finsupp.notMem_support_iff.mp hs, zero_mul]),
    Finset.sum_subset hsub₂ (fun s _ hs ↦ by
      rw [Finsupp.notMem_support_iff.mp hs, zero_mul]),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finsupp.add_apply, add_mul]

lemma evalMultilinear_add {m : ℕ} (P₁ P₂ : MultilinearizedPoly m L) (x : Fin m → L) :
    evalMultilinear F (P₁ + P₂) x = evalMultilinear F P₁ x + evalMultilinear F P₂ x := by
  simp only [evalMultilinear_eq_evalMultilinearMap, evalMultilinearMap_add, add_apply]

lemma evalMultilinear_single {m : ℕ} (s : Fin m → ℕ) (c : L) (x : Fin m → L) :
    evalMultilinear F (Finsupp.single s c) x =
      c * ∏ j : Fin m, x j ^ (Fintype.card F ^ s j) := by
  rw [evalMultilinear_eq_evalMultilinearMap, evalMultilinearMap]
  rw [Finsupp.sum_single_index (by ext; simp)]
  simp [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate]

lemma evalMultilinear_smul {m : ℕ} (c : L) (P : MultilinearizedPoly m L) (x : Fin m → L) :
    evalMultilinear F (c • P) x = c * evalMultilinear F P x := by
  induction P using Finsupp.induction_linear with
  | zero => simp
  | add P₁ P₂ h₁ h₂ => rw [smul_add, evalMultilinear_add, evalMultilinear_add, h₁, h₂, mul_add]
  | single s a =>
    rw [Finsupp.smul_single, smul_eq_mul, evalMultilinear_single, evalMultilinear_single,
      mul_assoc]

lemma evalMultilinear_sub {m : ℕ} (P₁ P₂ : MultilinearizedPoly m L) (x : Fin m → L) :
    evalMultilinear F (P₁ - P₂) x = evalMultilinear F P₁ x - evalMultilinear F P₂ x := by
  refine eq_sub_of_add_eq ?_
  rw [← evalMultilinear_add, sub_add_cancel]

lemma evalMultilinearMap_sub {m : ℕ} (P₁ P₂ : MultilinearizedPoly m L) :
    evalMultilinearMap F (P₁ - P₂) = evalMultilinearMap F P₁ - evalMultilinearMap F P₂ := by
  ext x
  exact evalMultilinear_sub P₁ P₂ x

end EvalMultilinear

section HigherQuotientAndEval

variable {F L : Type*} [Field F] [Fintype F] [Field L] [Algebra F L]

variable (L) in
/-- Modulo-$n$ partial $q$-degree reduction $\mathscr{M}_{q, L}[X_1, \dots, X_m] \toₗ[L]
L^{n^{\times m}}$. -/
noncomputable def reduceMultiMod (m n : ℕ) [NeZero n] :
    MultilinearizedPoly m L →ₗ[L] ArrayM m n L :=
  Finsupp.lsum L fun s : Fin m → ℕ ↦
    LinearMap.pi fun p : Fin m → Fin n ↦
      if (fun j : Fin m ↦ (⟨s j % n, Nat.mod_lt (s j) (NeZero.pos n)⟩ : Fin n)) = p then
        LinearMap.id
      else 0

@[simp] lemma reduceMultiMod_single {m n : ℕ} [NeZero n] (s : Fin m → ℕ) (c : L)
    (p : Fin m → Fin n) :
    reduceMultiMod L m n (Finsupp.single s c) p =
      if (fun j : Fin m ↦ (⟨s j % n, Nat.mod_lt (s j) (NeZero.pos n)⟩ : Fin n)) = p then
        c
      else 0 := by
  unfold reduceMultiMod
  rw [Finsupp.lsum_apply, Finsupp.sum_single_index (by ext; simp)]
  change (if (fun j : Fin m ↦ (⟨s j % n, Nat.mod_lt (s j) (NeZero.pos n)⟩ : Fin n)) = p then
      LinearMap.id else 0) c = _
  split_ifs <;> rfl

variable (L) in
/-- Canonical reduced embedding $L^{n^{\times m}} \toₗ[L] \mathscr{M}_{q, L}[X_1, \dots, X_m]$
supported on $\llbracket 0, n - 1 \rrbracket^m$. -/
noncomputable def embedReducedMulti (m n : ℕ) :
    ArrayM m n L →ₗ[L] MultilinearizedPoly m L where
  toFun g := ∑ p : Fin m → Fin n, Finsupp.single (fun j ↦ (p j).val) (g p)
  map_add' g₁ g₂ := by simp [Finsupp.single_add, Finset.sum_add_distrib]
  map_smul' c g := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← smul_eq_mul, ← Finsupp.smul_single]

@[simp] lemma reduceMultiMod_embedReducedMulti {m n : ℕ} [NeZero n] (g : ArrayM m n L) :
    reduceMultiMod L m n (embedReducedMulti L m n g) = g := by
  ext i
  simp only [embedReducedMulti, LinearMap.coe_mk, AddHom.coe_mk, map_sum, Finset.sum_apply,
    reduceMultiMod_single]
  have hmod : ∀ p : Fin m → Fin n,
      ((fun j ↦ (⟨(p j).val % n, Nat.mod_lt (p j).val (NeZero.pos n)⟩ : Fin n)) = i) ↔
        p = i := fun p ↦ by
    constructor <;> intro h
    · ext j; simpa [Nat.mod_eq_of_lt (p j).isLt] using congrArg Fin.val (congr_fun h j)
    · subst h; ext j; simp [Nat.mod_eq_of_lt (p j).isLt]
  simp [hmod]

variable (L) in
/-- Substitution operator $f(X_1, \dots, X_m) \mapsto f(X_1, \dots, X_j^{q^n} - X_j, \dots, X_m)$
along coordinate $j \in \mathrm{Fin}\,m$ (line 1549). -/
noncomputable def substCoordFrobSub (m n : ℕ) (j : Fin m) :
    MultilinearizedPoly m L →ₗ[L] MultilinearizedPoly m L :=
  Finsupp.lsum L fun s : Fin m → ℕ ↦
    LinearMap.smulRight LinearMap.id
      (Finsupp.single (Function.update s j (s j + n)) (1 : L) - Finsupp.single s (1 : L))

@[simp] lemma substCoordFrobSub_single {m n : ℕ} (j : Fin m) (s : Fin m → ℕ) (c : L) :
    substCoordFrobSub L m n j (Finsupp.single s c) =
      Finsupp.single (Function.update s j (s j + n)) c - Finsupp.single s c := by
  unfold substCoordFrobSub
  rw [Finsupp.lsum_apply, Finsupp.sum_single_index (by ext; simp)]
  simp [smul_sub, Finsupp.smul_single]

variable (L) in
/-- The reduction subspace $U_{X_\bullet} \le \mathscr{M}_{q, L}[X_1, \dots, X_m]$ defined as
the kernel of modulo-$n$ exponent reduction (line 1549). -/
noncomputable def subspaceUXBullet (m n : ℕ) [NeZero n] :
    Submodule L (MultilinearizedPoly m L) :=
  LinearMap.ker (reduceMultiMod L m n)

lemma subspaceUXBullet_def (m n : ℕ) [NeZero n] :
    subspaceUXBullet L m n = LinearMap.ker (reduceMultiMod L m n) := by rfl

theorem sub_shift_coord_mem_subspaceUXBullet {m n : ℕ} [NeZero n] (j : Fin m)
    (s : Fin m → ℕ) (c : L) :
    Finsupp.single (Function.update s j (s j + n)) c - Finsupp.single s c ∈
      subspaceUXBullet L m n := by
  rw [subspaceUXBullet_def, LinearMap.mem_ker, map_sub, sub_eq_zero]
  ext p
  simp only [reduceMultiMod_single]
  have heq : (fun a ↦ (⟨Function.update s j (s j + n) a % n,
      Nat.mod_lt _ (NeZero.pos n)⟩ : Fin n)) =
      fun a ↦ ⟨s a % n, Nat.mod_lt _ (NeZero.pos n)⟩ := by
    ext a
    by_cases ha : a = j
    · subst ha; simp [Nat.add_mod_right]
    · simp [Function.update_of_ne ha]
  rw [heq]

private lemma single_shift_coord_mem_range {m n : ℕ} (j : Fin m) (s : Fin m → ℕ) (k : ℕ) (c : L) :
    Finsupp.single (Function.update s j (s j + k * n)) c - Finsupp.single s c ∈
      LinearMap.range (substCoordFrobSub L m n j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : Finsupp.single (Function.update s j (s j + (k + 1) * n)) c -
        Finsupp.single (Function.update s j (s j + k * n)) c ∈
        LinearMap.range (substCoordFrobSub L m n j) := by
      refine ⟨Finsupp.single (Function.update s j (s j + k * n)) c, ?_⟩
      rw [substCoordFrobSub_single, Function.update_idem, Function.update_self,
        add_mul, one_mul, ← add_assoc]
    have heq : Finsupp.single (Function.update s j (s j + (k + 1) * n)) c - Finsupp.single s c =
        (Finsupp.single (Function.update s j (s j + (k + 1) * n)) c -
          Finsupp.single (Function.update s j (s j + k * n)) c) +
        (Finsupp.single (Function.update s j (s j + k * n)) c - Finsupp.single s c) := by
      abel
    rw [heq]
    exact Submodule.add_mem _ hstep ih

/-- Characterization of $U_{X_\bullet}$ (line 1549): `subspaceUXBullet L m n` equals the
span of the ranges of $f \mapsto f(X_1, \dots, X_j^{q^n} - X_j, \dots, X_m)$ over
$j \in \mathrm{Fin}\,m$. -/
theorem subspaceUXBullet_eq_iSup_range (m n : ℕ) [NeZero n] :
    subspaceUXBullet L m n = ⨆ j : Fin m, LinearMap.range (substCoordFrobSub L m n j) := by
  refine le_antisymm ?_ (iSup_le ?_)
  · intro P hP
    let U : Submodule L (MultilinearizedPoly m L) :=
      ⨆ j : Fin m, LinearMap.range (substCoordFrobSub L m n j)
    let R : MultilinearizedPoly m L :=
      ∑ s ∈ P.support, Finsupp.single (fun j ↦ s j % n) (P s)
    have hPsum : ∑ s ∈ P.support, Finsupp.single s (P s) = P := by
      simpa [Finsupp.sum] using Finsupp.sum_single P
    have hPR : P - R ∈ U := by
      have hdiff : P - R =
          ∑ s ∈ P.support, (Finsupp.single s (P s) - Finsupp.single (fun j ↦ s j % n) (P s)) := by
        rw [Finset.sum_sub_distrib, hPsum]
      rw [hdiff]
      refine Submodule.sum_mem U fun s _ ↦ ?_
      let t : ℕ → (Fin m → ℕ) := fun k j ↦ if j.1 < k then s j else s j % n
      have hstep : ∀ k : ℕ, (hk : k < m) →
          Finsupp.single (t (k + 1)) (P s) - Finsupp.single (t k) (P s) ∈ U := fun k hk ↦ by
        let j₀ : Fin m := ⟨k, hk⟩
        let s₀ : Fin m → ℕ := t k
        have ht_upd : t (k + 1) =
            Function.update s₀ j₀ (s₀ j₀ + (s j₀ / n) * n) := by
          ext j
          by_cases hj : j = j₀
          · subst hj
            have hlt1 : j₀.1 < k + 1 := by simp [j₀]
            have hnot : ¬ j₀.1 < k := by simp [j₀]
            simp only [t, hlt1, ↓reduceIte, s₀, hnot, Function.update_self]
            rw [mul_comm]; exact (Nat.mod_add_div (s j₀) n).symm
          · have hne : j.1 ≠ k := fun h ↦ hj (Fin.ext h)
            have hiff : j.1 < k + 1 ↔ j.1 < k := by omega
            simp only [t, hiff, s₀, Function.update_of_ne hj]
        rw [ht_upd]
        exact Submodule.mem_iSup_of_mem j₀ (single_shift_coord_mem_range j₀ s₀ (s j₀ / n) (P s))
      have htel : ∀ k : ℕ, k ≤ m → Finsupp.single (t k) (P s) - Finsupp.single (t 0) (P s) ∈ U := by
        intro k hk
        induction k with
        | zero => simp
        | succ k ih =>
          have heq : Finsupp.single (t (k + 1)) (P s) - Finsupp.single (t 0) (P s) =
              (Finsupp.single (t (k + 1)) (P s) - Finsupp.single (t k) (P s)) +
              (Finsupp.single (t k) (P s) - Finsupp.single (t 0) (P s)) := by abel
          rw [heq]
          exact U.add_mem (hstep k hk) (ih (Nat.le_of_succ_le hk))
      have h0 : t 0 = fun j ↦ s j % n := by ext j; simp [t]
      have hm : t m = s := by ext j; simp [t, j.isLt]
      simpa [h0, hm] using htel m le_rfl
    have hredR : reduceMultiMod L m n R = 0 := by
      rw [subspaceUXBullet_def, LinearMap.mem_ker] at hP
      rw [← hP]
      calc reduceMultiMod L m n R
          = ∑ s ∈ P.support, reduceMultiMod L m n (Finsupp.single (fun j ↦ s j % n) (P s)) :=
            map_sum _ _ _
        _ = ∑ s ∈ P.support, reduceMultiMod L m n (Finsupp.single s (P s)) := by
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            ext p
            simp [Nat.mod_eq_of_lt (Nat.mod_lt _ (NeZero.pos n))]
        _ = reduceMultiMod L m n (∑ s ∈ P.support, Finsupp.single s (P s)) := (map_sum _ _ _).symm
        _ = reduceMultiMod L m n P := by rw [hPsum]
    have hR0 : R = 0 := by
      ext a
      rw [Finsupp.coe_zero, Pi.zero_apply]
      have hsum_R : R a = ∑ s ∈ P.support, Finsupp.single (fun j ↦ s j % n) (P s) a := by
        dsimp only [R]; exact map_sum (Finsupp.applyAddHom a) _ P.support
      by_cases ha : ∀ j : Fin m, a j < n
      · have hR_eval : R a = reduceMultiMod L m n R (fun j ↦ ⟨a j, ha j⟩) := by
          rw [hsum_R]
          dsimp only [R]
          rw [map_sum, Finset.sum_apply]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [reduceMultiMod_single, Finsupp.single_apply]
          have hiff :
              ((fun j ↦ (⟨s j % n % n, Nat.mod_lt _ (NeZero.pos n)⟩ : Fin n)) =
                fun j ↦ ⟨a j, ha j⟩) ↔ (fun j ↦ s j % n) = a := by
            simp [funext_iff, Fin.ext_iff, Nat.mod_eq_of_lt (Nat.mod_lt _ (NeZero.pos n))]
          exact ite_congr (propext hiff.symm) (fun _ ↦ rfl) (fun _ ↦ rfl)
        rw [hR_eval, hredR]; rfl
      · push Not at ha
        rcases ha with ⟨j₀, hj₀⟩
        rw [hsum_R]
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        rw [Finsupp.single_apply]
        split_ifs with hEq
        · have hlt : s j₀ % n < n := Nat.mod_lt _ (NeZero.pos n)
          rw [congr_fun hEq j₀] at hlt
          omega
        · rfl
    simpa [hR0] using hPR
  · rintro j _ ⟨f, rfl⟩
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f₁ f₂ h₁ h₂ => rw [map_add]; exact Submodule.add_mem _ h₁ h₂
    | single s c => rw [substCoordFrobSub_single]; exact sub_shift_coord_mem_subspaceUXBullet j s c

variable (L) in
/-- Linear equivalence between $\mathscr{M}_{q, L}[X_1, \dots, X_m] / U_{X_\bullet}$ and
$L^{n^{\times m}}$. -/
noncomputable def quotUXBulletEquivFun (m n : ℕ) [NeZero n] :
    (MultilinearizedPoly m L ⧸ subspaceUXBullet L m n) ≃ₗ[L] ArrayM m n L :=
  { (subspaceUXBullet L m n).liftQ (reduceMultiMod L m n) le_rfl with
    invFun := (subspaceUXBullet L m n).mkQ.comp (embedReducedMulti L m n)
    left_inv := fun q ↦ by
      obtain ⟨P, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      apply (Submodule.Quotient.eq (subspaceUXBullet L m n)).mpr
      change embedReducedMulti L m n (reduceMultiMod L m n P) - P ∈
        LinearMap.ker (reduceMultiMod L m n)
      rw [LinearMap.mem_ker, map_sub, reduceMultiMod_embedReducedMulti, sub_self]
    right_inv := fun g ↦ by
      change reduceMultiMod L m n (embedReducedMulti L m n g) = g
      exact reduceMultiMod_embedReducedMulti g }

@[simp] lemma quotUXBulletEquivFun_mk_single {m n : ℕ} [NeZero n] (s : Fin m → ℕ) (c : L)
    (p : Fin m → Fin n) :
    quotUXBulletEquivFun L m n (Submodule.Quotient.mk (Finsupp.single s c)) p =
      if (fun j ↦ (⟨s j % n, Nat.mod_lt (s j) (NeZero.pos n)⟩ : Fin n)) = p then c else 0 := by
  change reduceMultiMod L m n (Finsupp.single s c) p = _
  exact reduceMultiMod_single s c p

variable (L) in
/-- The canonical $L$-basis $\{\overline{\prod_{j=1}^m X_j^{q^{i_j}}}\}$ of
$\mathscr{M}_{q, L}[X_1, \dots, X_m] / U_{X_\bullet}$. -/
noncomputable def quotBasisHigher (m n : ℕ) [NeZero n] :
    Module.Basis (Fin m → Fin n) L (MultilinearizedPoly m L ⧸ subspaceUXBullet L m n) :=
  (Pi.basisFun L (Fin m → Fin n)).map (quotUXBulletEquivFun L m n).symm

@[simp] lemma quotBasisHigher_apply {m n : ℕ} [NeZero n] (i : Fin m → Fin n) :
    quotBasisHigher L m n i = Submodule.Quotient.mk (Finsupp.single (fun j ↦ (i j).val) 1) := by
  apply (quotUXBulletEquivFun L m n).injective
  ext p
  simp only [quotBasisHigher, Module.Basis.map_apply, LinearEquiv.apply_symm_apply,
    Pi.basisFun_apply, quotUXBulletEquivFun_mk_single, Pi.single_apply]
  have hmod : ((fun j ↦ (⟨(i j).val % n, Nat.mod_lt _ (NeZero.pos n)⟩ : Fin n)) = p) ↔
      p = i := by
    constructor <;> intro h
    · rw [← h]; ext j; simp [Nat.mod_eq_of_lt (i j).isLt]
    · subst h; ext j; simp [Nat.mod_eq_of_lt (p j).isLt]
  simp [hmod]

@[simp] lemma quotBasisHigher_repr_apply {m n : ℕ} [NeZero n]
    (q : MultilinearizedPoly m L ⧸ subspaceUXBullet L m n) (i : Fin m → Fin n) :
    (quotBasisHigher L m n).repr q i = quotUXBulletEquivFun L m n q i := by rfl

/-- Reduced support $\mathrm{Supp}(\overline{f}) \subseteq \llbracket 0, n - 1 \rrbracket^m$. -/
noncomputable def quotSuppHigher {m n : ℕ} [NeZero n]
    (q : MultilinearizedPoly m L ⧸ subspaceUXBullet L m n) : Finset (Fin m → Fin n) :=
  ((quotBasisHigher L m n).repr q).support

lemma quotSuppHigher_def {m n : ℕ} [NeZero n]
    (q : MultilinearizedPoly m L ⧸ subspaceUXBullet L m n) :
    quotSuppHigher q = ((quotBasisHigher L m n).repr q).support := by rfl

@[simp, grind =] lemma mem_quotSuppHigher {m n : ℕ} [NeZero n]
    (q : MultilinearizedPoly m L ⧸ subspaceUXBullet L m n) (i : Fin m → Fin n) :
    i ∈ quotSuppHigher q ↔ quotUXBulletEquivFun L m n q i ≠ 0 :=
  Finsupp.mem_support_iff

variable (L) in
/-- Higher-order coefficient isomorphism
$I_1 : \mathscr{M}_{q, L}[X_1, \dots, X_m] / U_{X_\bullet} \simeqₗ[L] L^{n^{\times m}}$. -/
noncomputable def isoI1Higher (m n : ℕ) [NeZero n] :
    (MultilinearizedPoly m L ⧸ subspaceUXBullet L m n) ≃ₗ[L] ArrayM m n L :=
  quotUXBulletEquivFun L m n

@[simp] lemma isoI1Higher_apply {m n : ℕ} [NeZero n]
    (q : MultilinearizedPoly m L ⧸ subspaceUXBullet L m n) (i : Fin m → Fin n) :
    isoI1Higher L m n q i = quotUXBulletEquivFun L m n q i := by rfl

@[simp] lemma isoI1Higher_symm_apply {m n : ℕ} [NeZero n]
    (M : ArrayM m n L) (i : Fin m → Fin n) :
    quotUXBulletEquivFun L m n ((isoI1Higher L m n).symm M) i = M i :=
  congr_fun ((quotUXBulletEquivFun L m n).apply_symm_apply M) i

theorem isoI1Higher_quotBasisHigher {m n : ℕ} [NeZero n] (i : Fin m → Fin n) :
    isoI1Higher L m n (quotBasisHigher L m n i) = Pi.single i 1 := by
  classical
  ext p
  rw [isoI1Higher_apply, ← quotBasisHigher_repr_apply, Module.Basis.repr_self,
    Finsupp.single_apply, Pi.single_apply]
  simp [eq_comm]

/-- Higher-order Moore transform $I_2 : L^{n^{\times m}} \simeqₗ[L] L^{n^{\times m}}$ sending
$K \mapsto \left(\sum_r K_r \prod_{j=1}^m \alpha_{i_j}^{q^{r_j}}\right)_i$ with inverse
$M \mapsto \left(\sum_i M_i \prod_{j=1}^m (\alpha^\perp_{i_j})^{q^{r_j}}\right)_r$. -/
noncomputable def isoI2Higher {m n : ℕ} (α : Module.Basis (Fin n) F L) :
    ArrayM m n L ≃ₗ[L] ArrayM m n L where
  toFun K i := ∑ r : Fin m → Fin n, K r * ∏ j : Fin m, α (i j) ^ (Fintype.card F ^ (r j).val)
  invFun M r := ∑ i : Fin m → Fin n,
    M i * ∏ j : Fin m, (dualBasis α (i j)) ^ (Fintype.card F ^ (r j).val)
  left_inv K := by
    classical
    ext r'
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    have hterm : ∀ r : Fin m → Fin n,
        (∑ i : Fin m → Fin n,
          K r * (∏ j : Fin m, α (i j) ^ (Fintype.card F ^ (r j).val)) *
            ∏ j : Fin m, (dualBasis α (i j)) ^ (Fintype.card F ^ (r' j).val)) =
          K r * if r = r' then 1 else 0 := fun r ↦ by
      have hfactor :
          (∑ i : Fin m → Fin n,
            K r * (∏ j : Fin m, α (i j) ^ (Fintype.card F ^ (r j).val)) *
              ∏ j : Fin m, (dualBasis α (i j)) ^ (Fintype.card F ^ (r' j).val)) =
            K r * ∑ i : Fin m → Fin n, ∏ j : Fin m,
              α (i j) ^ (Fintype.card F ^ (r j).val) *
                (dualBasis α (i j)) ^ (Fintype.card F ^ (r' j).val) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [mul_assoc, ← Finset.prod_mul_distrib]
      rw [hfactor, ← Fintype.prod_sum
        (fun j k ↦ α k ^ (Fintype.card F ^ (r j).val) *
          (dualBasis α k) ^ (Fintype.card F ^ (r' j).val))]
      congr 1
      have hprod : (∏ j : Fin m, ∑ k : Fin n, α k ^ (Fintype.card F ^ (r j).val) *
          (dualBasis α k) ^ (Fintype.card F ^ (r' j).val)) =
          ∏ j : Fin m, if r j = r' j then (1 : L) else 0 :=
        Finset.prod_congr rfl fun j _ ↦ sum_mooreMatrix_mul_dualBasis α (r j) (r' j)
      rw [hprod]
      by_cases hrr : r = r'
      · subst hrr; simp
      · simp only [hrr, ↓reduceIte]
        obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hrr
        exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])
    simp_rw [hterm]
    simp
  right_inv M := by
    classical
    ext i'
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    have hterm : ∀ i : Fin m → Fin n,
        (∑ r : Fin m → Fin n,
          M i * (∏ j : Fin m, (dualBasis α (i j)) ^ (Fintype.card F ^ (r j).val)) *
            ∏ j : Fin m, α (i' j) ^ (Fintype.card F ^ (r j).val)) =
          M i * if i' = i then 1 else 0 := fun i ↦ by
      have hfactor :
          (∑ r : Fin m → Fin n,
            M i * (∏ j : Fin m, (dualBasis α (i j)) ^ (Fintype.card F ^ (r j).val)) *
              ∏ j : Fin m, α (i' j) ^ (Fintype.card F ^ (r j).val)) =
            M i * ∑ r : Fin m → Fin n, ∏ j : Fin m,
              (α (i' j) * dualBasis α (i j)) ^ (Fintype.card F ^ (r j).val) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [mul_assoc, ← Finset.prod_mul_distrib]
        congr 1
        exact Finset.prod_congr rfl fun j _ ↦ by rw [mul_pow, mul_comm]
      have hps : (∑ r : Fin m → Fin n, ∏ j : Fin m,
            (α (i' j) * dualBasis α (i j)) ^ (Fintype.card F ^ (r j).val)) =
          ∏ j : Fin m, ∑ k : Fin n,
            (α (i' j) * dualBasis α (i j)) ^ (Fintype.card F ^ k.val) :=
        (Fintype.prod_sum
          (fun j (k : Fin n) ↦ (α (i' j) * dualBasis α (i j)) ^ (Fintype.card F ^ k.val))).symm
      rw [hfactor, hps]
      congr 1
      have hprod : (∏ j : Fin m, ∑ k : Fin n,
          (α (i' j) * dualBasis α (i j)) ^ (Fintype.card F ^ k.val)) =
          ∏ j : Fin m, if i' j = i j then (1 : L) else 0 :=
        Finset.prod_congr rfl fun j _ ↦ sum_pow_card_pow_mul_dualBasis α (i' j) (i j)
      rw [hprod]
      by_cases hii : i' = i
      · subst hii; simp
      · simp only [hii, ↓reduceIte]
        obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hii
        exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])
    simp_rw [hterm]
    simp
  map_add' K₁ K₂ := by ext i; simp [add_mul, Finset.sum_add_distrib]
  map_smul' c K := by ext i; simp [Finset.mul_sum, mul_assoc]

@[simp, grind =] lemma isoI2Higher_apply {m n : ℕ} (α : Module.Basis (Fin n) F L)
    (K : ArrayM m n L) (i : Fin m → Fin n) :
    isoI2Higher α K i =
      ∑ r : Fin m → Fin n, K r * ∏ j : Fin m, α (i j) ^ (Fintype.card F ^ (r j).val) := by rfl

@[simp, grind =] lemma isoI2Higher_symm_apply {m n : ℕ} (α : Module.Basis (Fin n) F L)
    (M : ArrayM m n L) (r : Fin m → Fin n) :
    (isoI2Higher α).symm M r =
      ∑ i : Fin m → Fin n,
        M i * ∏ j : Fin m, (dualBasis α (i j)) ^ (Fintype.card F ^ (r j).val) := by rfl

/-- Higher-order evaluation isomorphism
$\mathrm{ev} : \mathscr{M}_{q, L}[X_1, \dots, X_m] / U_{X_\bullet} \simeqₗ[L] L^{n^{\times m}}$
factoring as $\mathrm{ev} = I_2 \circ I_1$. -/
noncomputable def quotEvalEquivHigher {m n : ℕ} [NeZero n] (α : Module.Basis (Fin n) F L) :
    (MultilinearizedPoly m L ⧸ subspaceUXBullet L m n) ≃ₗ[L] ArrayM m n L :=
  (isoI1Higher L m n).trans (isoI2Higher α)

theorem quotEvalEquivHigher_eq_comp {m n : ℕ} [NeZero n] (α : Module.Basis (Fin n) F L) :
    quotEvalEquivHigher α = (isoI1Higher L m n).trans (isoI2Higher α) := by rfl

@[simp] theorem quotEvalEquivHigher_mk_apply {m n : ℕ} [NeZero n]
    (α : Module.Basis (Fin n) F L) (P : MultilinearizedPoly m L) (i : Fin m → Fin n) :
    quotEvalEquivHigher α (Submodule.Quotient.mk P) i =
      evalMultilinear F P (fun j ↦ α (i j)) := by
  induction P using Finsupp.induction_linear with
  | zero => simp
  | add P₁ P₂ h₁ h₂ =>
    rw [evalMultilinear_add, Submodule.Quotient.mk_add, map_add, Pi.add_apply, h₁, h₂]
  | single s c =>
    classical
    rw [evalMultilinear_single]
    have hpow : ∀ j : Fin m, α (i j) ^ (Fintype.card F ^ s j) =
        α (i j) ^ (Fintype.card F ^ (s j % n)) := fun j ↦ pow_card_pow_mod_eq α (α (i j)) (s j)
    let r₀ : Fin m → Fin n := fun j ↦ ⟨s j % n, Nat.mod_lt (s j) (NeZero.pos n)⟩
    simp only [quotEvalEquivHigher, LinearEquiv.trans_apply, isoI2Higher_apply, isoI1Higher_apply,
      quotUXBulletEquivFun_mk_single]
    rw [Finset.sum_eq_single r₀]
    · simp only [↓reduceIte, r₀]
      congr 1
      exact Finset.prod_congr rfl fun j _ ↦ (hpow j).symm
    · intro r _ hr
      have hne : r₀ ≠ r := hr.symm
      rw [ite_eq_right_iff.mpr (fun h ↦ (hne h).elim), zero_mul]
    · intro h; exact (h (Finset.mem_univ r₀)).elim

end HigherQuotientAndEval

section HigherRothCodes

variable {F L : Type*} [Field F] [Fintype F] [Field L] [Algebra F L]

variable (L) in
/-- Higher-order polynomial Roth-tensor code $\mathcal{C}(\mathcal{S}) \le
\mathscr{M}_{q, L}[X_1, \dots, X_m] / U_{X_\bullet}$. -/
noncomputable def polyMultiRothCode {m n : ℕ} [NeZero n] (S : Finset (Fin m → Fin n)) :
    Submodule L (MultilinearizedPoly m L ⧸ subspaceUXBullet L m n) :=
  Submodule.span L ((quotBasisHigher L m n) '' (S : Set (Fin m → Fin n)))

theorem polyMultiRothCode_def {m n : ℕ} [NeZero n] (S : Finset (Fin m → Fin n)) :
    polyMultiRothCode L S =
      Submodule.span L ((quotBasisHigher L m n) '' (S : Set (Fin m → Fin n))) := by rfl

@[simp, grind =] theorem mem_polyMultiRothCode {m n : ℕ} [NeZero n]
    (S : Finset (Fin m → Fin n)) (q : MultilinearizedPoly m L ⧸ subspaceUXBullet L m n) :
    q ∈ polyMultiRothCode L S ↔ quotSuppHigher q ⊆ S := by
  rw [polyMultiRothCode, Module.Basis.mem_span_image, ← quotSuppHigher_def]
  exact Finset.coe_subset

variable (L) in
/-- Arrays supported on $\mathcal{S} \subseteq \mathrm{Fin}\,m \to \mathrm{Fin}\,n$, equal to
$I_1(\mathcal{C}(\mathcal{S}))$. -/
def supportedArraySubmodule {m n : ℕ} (S : Finset (Fin m → Fin n)) :
    Submodule L (ArrayM m n L) where
  carrier := {K : ArrayM m n L | ∀ r, r ∉ S → K r = 0}
  add_mem' {K₁ K₂} h₁ h₂ r hr := by simp [h₁ r hr, h₂ r hr]
  zero_mem' _ _ := rfl
  smul_mem' c {K} hK r hr := by simp [hK r hr]

@[simp, grind =] lemma mem_supportedArraySubmodule {m n : ℕ} (S : Finset (Fin m → Fin n))
    (K : ArrayM m n L) :
    K ∈ supportedArraySubmodule L S ↔ ∀ r, r ∉ S → K r = 0 := Iff.rfl

private lemma map_isoI1Higher_polyMultiRothCode {m n : ℕ} [NeZero n]
    (S : Finset (Fin m → Fin n)) :
    (polyMultiRothCode L S).map (isoI1Higher L m n).toLinearMap = supportedArraySubmodule L S := by
  ext K
  simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap, mem_polyMultiRothCode,
    mem_supportedArraySubmodule]
  constructor
  · rintro ⟨q, hq, rfl⟩ r hr
    by_contra hne
    exact hr (hq ((mem_quotSuppHigher q r).mpr hne))
  · intro hK
    refine ⟨(isoI1Higher L m n).symm K, ?_, (isoI1Higher L m n).apply_symm_apply K⟩
    intro r hr
    rw [mem_quotSuppHigher, isoI1Higher_symm_apply] at hr
    by_contra hnot
    exact hr (hK r hnot)

/-- Higher-order evaluation Roth-tensor code $\mathcal{C}_\alpha(\mathcal{S}) \le
L^{n^{\times m}}$ (line 1548). -/
noncomputable def evalMultiRothCode {m n : ℕ} [NeZero n] (α : Module.Basis (Fin n) F L)
    (S : Finset (Fin m → Fin n)) : Submodule L (ArrayM m n L) :=
  (polyMultiRothCode L S).map (quotEvalEquivHigher α).toLinearMap

theorem evalMultiRothCode_def {m n : ℕ} [NeZero n] (α : Module.Basis (Fin n) F L)
    (S : Finset (Fin m → Fin n)) :
    evalMultiRothCode α S = (polyMultiRothCode L S).map (quotEvalEquivHigher α).toLinearMap := by
  rfl

theorem evalMultiRothCode_eq_map_isoI2Higher {m n : ℕ} [NeZero n] (α : Module.Basis (Fin n) F L)
    (S : Finset (Fin m → Fin n)) :
    evalMultiRothCode α S = (supportedArraySubmodule L S).map (isoI2Higher α).toLinearMap := by
  rw [evalMultiRothCode_def, quotEvalEquivHigher_eq_comp, ← map_isoI1Higher_polyMultiRothCode,
    ← Submodule.map_comp]
  rfl

@[simp, grind =] theorem mem_evalMultiRothCode_iff_symm_isoI2Higher {m n : ℕ} [NeZero n]
    (α : Module.Basis (Fin n) F L) (S : Finset (Fin m → Fin n)) (C : ArrayM m n L) :
    C ∈ evalMultiRothCode α S ↔ ∀ r, r ∉ S → (isoI2Higher α).symm C r = 0 := by
  rw [evalMultiRothCode_eq_map_isoI2Higher, Submodule.mem_map]
  constructor
  · rintro ⟨K, hK, rfl⟩ r hr
    change (isoI2Higher α).symm (isoI2Higher α K) r = 0
    rw [LinearEquiv.symm_apply_apply]
    exact hK r hr
  · intro h
    exact ⟨(isoI2Higher α).symm C, h, (isoI2Higher α).apply_symm_apply C⟩

/-- $\dim_L \mathcal{C}(\mathcal{S}) = |\mathcal{S}|$. -/
theorem finrank_polyMultiRothCode {m n : ℕ} [NeZero n] (S : Finset (Fin m → Fin n)) :
    Module.finrank L (polyMultiRothCode L S) = S.card := by
  rw [polyMultiRothCode_def, Set.image_eq_range]
  exact (finrank_span_eq_card
    ((quotBasisHigher L m n).linearIndependent.comp Subtype.val Subtype.val_injective)).trans
    (Fintype.card_coe S)

/-- $\dim_L \mathcal{C}_\alpha(\mathcal{S}) = |\mathcal{S}|$ (line 1549). -/
theorem finrank_evalMultiRothCode {m n : ℕ} [NeZero n] (α : Module.Basis (Fin n) F L)
    (S : Finset (Fin m → Fin n)) :
    Module.finrank L (evalMultiRothCode α S) = S.card := by
  rw [evalMultiRothCode_def,
    ← ((quotEvalEquivHigher α).submoduleMap (polyMultiRothCode L S)).finrank_eq,
    finrank_polyMultiRothCode]

/-- Parity-check characterization of $\mathfrak{s}_\alpha^{-1}(\mathcal{C}_\alpha(\mathcal{S}))$
in $(F^n)^{\otimes (m+1)}$ (line 1549). -/
theorem mem_associatedHigherTensorCode_evalMultiRothCode_iff {m n : ℕ} [NeZero n]
    (α : Module.Basis (Fin n) F L) (S : Finset (Fin m → Fin n)) (Γ : TensorHigher m n F) :
    tensorHigherToArrayEquiv α Γ ∈ evalMultiRothCode α S ↔
      ∀ r : Fin m → Fin n, r ∉ S →
        ∑ i : Fin m → Fin n, ∑ k : Fin n,
          Γ (Fin.snoc i k) •
            ((∏ j : Fin m, (dualBasis α (i j)) ^ (Fintype.card F ^ (r j).val)) * α k) = 0 := by
  rw [mem_evalMultiRothCode_iff_symm_isoI2Higher]
  refine forall₂_congr fun r _ ↦ ?_
  rw [isoI2Higher_symm_apply]
  suffices heq :
      (∑ i : Fin m → Fin n,
        tensorHigherToArrayEquiv α Γ i *
          ∏ j : Fin m, (dualBasis α (i j)) ^ (Fintype.card F ^ (r j).val)) =
      ∑ i : Fin m → Fin n, ∑ k : Fin n,
        Γ (Fin.snoc i k) •
          ((∏ j : Fin m, (dualBasis α (i j)) ^ (Fintype.card F ^ (r j).val)) * α k) by
    rw [heq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [tensorHigherToArrayEquiv_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Algebra.smul_def, Algebra.smul_def]
  ring

lemma evalMultiRothCode_mono {m n : ℕ} [NeZero n] (α : Module.Basis (Fin n) F L)
    {S₁ S₂ : Finset (Fin m → Fin n)} (hS : S₁ ⊆ S₂) :
    evalMultiRothCode α S₁ ≤ evalMultiRothCode α S₂ := by
  intro C hC
  rw [mem_evalMultiRothCode_iff_symm_isoI2Higher] at hC ⊢
  exact fun r hr ↦ hC r (fun hr1 ↦ hr (hS hr1))

lemma exists_ne_zero_mem_evalMultiRothCode {m n : ℕ} [NeZero n]
    (α : Module.Basis (Fin n) F L) {S : Finset (Fin m → Fin n)} (hS : S.Nonempty) :
    ∃ C ∈ evalMultiRothCode α S, C ≠ 0 := by
  have hdim : 0 < Module.finrank L (evalMultiRothCode α S) := by
    rw [finrank_evalMultiRothCode]
    exact Finset.card_pos.mpr hS
  have hne_bot : evalMultiRothCode α S ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hdim
    exact Nat.lt_irrefl 0 hdim
  exact Submodule.exists_mem_ne_zero_of_ne_bot hne_bot

private lemma finsupp_sum_apply_eval {ι α M : Type*} [AddCommMonoid M]
    (s : Finset ι) (f : ι → (α →₀ M)) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a :=
  map_sum (Finsupp.applyAddHom (M := M) a) f s

/-- Evaluation of any multilinearised $q$-polynomial supported in $\mathcal{S} \subseteq
\llbracket 0, n - 1 \rrbracket^m$ lies in $\mathcal{C}_\alpha(\mathcal{S})$. -/
theorem evalMultilinear_mem_evalMultiRothCode {m n : ℕ} [NeZero n]
    (α : Module.Basis (Fin n) F L) {S : Finset (Fin m → Fin n)} {P : MultilinearizedPoly m L}
    (hP : ∀ s ∈ P.support, ∃ p ∈ S, (fun j : Fin m ↦ (p j).1) = s) :
    (fun i : Fin m → Fin n ↦ evalMultilinear F P (fun j ↦ α (i j))) ∈
      evalMultiRothCode α S := by
  let q : MultilinearizedPoly m L ⧸ subspaceUXBullet L m n := Submodule.Quotient.mk P
  have hq_mem : q ∈ polyMultiRothCode L S := by
    have hPsum : ∑ s ∈ P.support, Finsupp.single s (P s) = P := by
      simpa [Finsupp.sum] using Finsupp.sum_single P
    have hq_sum : q = ∑ s ∈ P.support,
        P s • Submodule.Quotient.mk (Finsupp.single s (1 : L)) := by
      change (subspaceUXBullet L m n).mkQ P = _
      conv_lhs => rw [← hPsum, map_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      change Submodule.Quotient.mk (Finsupp.single s (P s)) = _
      rw [← Submodule.Quotient.mk_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hq_sum]
    refine Submodule.sum_mem _ fun s hs ↦ Submodule.smul_mem _ _ ?_
    obtain ⟨p, hp, hp_eq⟩ := hP s hs
    have hqp : Submodule.Quotient.mk (Finsupp.single s (1 : L)) = quotBasisHigher L m n p := by
      rw [quotBasisHigher_apply, hp_eq]
    rw [hqp, polyMultiRothCode_def]
    exact Submodule.subset_span ⟨p, hp, rfl⟩
  rw [evalMultiRothCode_def, Submodule.mem_map]
  refine ⟨q, hq_mem, ?_⟩
  ext i
  exact quotEvalEquivHigher_mk_apply α P i

/-- Any multilinearised $q$-polynomial with all partial $q$-degrees strictly less than $n$ that
vanishes at all evaluation points $(\alpha_{i_1}, \dots, \alpha_{i_m})$ is identically zero. -/
theorem eq_zero_of_evalMultilinear_eq_zero {m n : ℕ} [NeZero n]
    (α : Module.Basis (Fin n) F L) {D : MultilinearizedPoly m L}
    (hD_lt : ∀ s ∈ D.support, ∀ j : Fin m, s j < n)
    (heval : ∀ i : Fin m → Fin n, evalMultilinear F D (fun j ↦ α (i j)) = 0) :
    D = 0 := by
  classical
  have hq : quotEvalEquivHigher α (Submodule.Quotient.mk D) = 0 := by
    ext i
    rw [quotEvalEquivHigher_mk_apply, heval i]
    rfl
  have hmk : (Submodule.Quotient.mk D : MultilinearizedPoly m L ⧸ subspaceUXBullet L m n) = 0 :=
    (quotEvalEquivHigher α).injective (hq.trans (map_zero _).symm)
  let toFin : (Fin m → ℕ) → (Fin m → Fin n) := fun s j ↦
    if hs : s j < n then ⟨s j, hs⟩ else 0
  have hDsum : ∑ s ∈ D.support, Finsupp.single s (D s) = D := by
    simpa [Finsupp.sum] using Finsupp.sum_single D
  have hmk_sum : (∑ s ∈ D.support, D s • quotBasisHigher L m n (toFin s)) = 0 := by
    rw [← hmk]
    change _ = (subspaceUXBullet L m n).mkQ D
    conv_rhs => rw [← hDsum, map_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hslt := hD_lt s hs
    have hto : (fun j ↦ (toFin s j).val) = s := by
      ext j
      simp [toFin, hslt j]
    change _ = Submodule.Quotient.mk (Finsupp.single s (D s))
    rw [quotBasisHigher_apply, hto, ← Submodule.Quotient.mk_smul, Finsupp.smul_single,
      smul_eq_mul, mul_one]
  ext s
  rw [Finsupp.coe_zero, Pi.zero_apply]
  by_cases hs : s ∈ D.support
  · have hrepr := congrArg (fun q ↦ (quotBasisHigher L m n).repr q (toFin s)) hmk_sum
    rw [map_sum, finsupp_sum_apply_eval, map_zero, Finsupp.coe_zero, Pi.zero_apply] at hrepr
    rw [Finset.sum_eq_single s] at hrepr
    · simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
        Finsupp.single_eq_same] at hrepr
      exact hrepr
    · intro s' hs' hne
      have hneq : toFin s' ≠ toFin s := by
        intro heq
        apply hne
        ext j
        have h1 := hD_lt s' hs' j
        have h2 := hD_lt s hs j
        have hj := congrArg Fin.val (congr_fun heq j)
        simpa [toFin, h1, h2] using hj
      simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
        Finsupp.single_apply, hneq, ↓reduceIte]
    · intro hnot; exact (hnot hs).elim
  · exact Finsupp.notMem_support_iff.mp hs

end HigherRothCodes

end MultilinearizedPolynomials

end Papers.arxiv_2604_16105

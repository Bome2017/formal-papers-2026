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

public import PaperLib.InformationTheory.Coding.FerrersDiagram
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.RingTheory.Trace.Basic

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Preliminaries: Rank-Metric Codes, Gabidulin Codes, Moore Matrices, and 3-Tensors

This module formalizes Section 2 of Eimear Byrne, Alain Couvreur, and
Lucien François, *"Decoding Algorithms for Tensor Codes"* (`arXiv:2604.16105v1`):

1. **Notation and Radicals (Subsection 2.1)**:
   - Coordinate projections `proj1`, `proj2` on `ℕ × ℕ`, diagonal translation `diagShift` and
     setwise diagonal sum `diagSetAdd`.
   - Left and right radicals `leftRadical` ($\mathfrak{Rad}_1(b)$) and `rightRadical`
     ($\mathfrak{Rad}_2(b)$) of an $F$-bilinear map $b : L \times L \to L$.
   - Finite-field Frobenius automorphism `frobEquiv` ($x \mapsto x^q$ for $q = |F|$), its
     fixed-field characterization, and trace-dual basis `dualBasis` ($\alpha^\perp$) with its
     Frobenius sum identity $\sum_{\ell < n} (\alpha_i \alpha^\perp_j)^{q^\ell} = \delta_{i, j}$.

2. **Rank-Metric Codes, Gabidulin Codes, and Moore Matrices (Subsection 2.2)**:
   - Vector $F$-rank weight `vecRankWeight` ($\mathrm{rank}_F(w)$), rank distance `rankDist`
     ($d_{\mathrm{rank}}(u, v)$), metric laws, linear rank-metric codes, and minimum rank distance
     `minRankDist`.
   - Full Moore matrix `mooreMatrix` ($M(\alpha)$) and $k \times n$ truncated Moore matrix
     `truncMooreMatrix` ($M_k(\alpha)$), non-singularity of $M(\alpha)$, inverse identity
     $M(\alpha) M(\alpha^\perp)^\top = 1$ and $M(\alpha)^\top M(\alpha^\perp) = 1$, and truncated
     biorthogonality $M_k(\alpha) M_k(\alpha^\perp)^\top = 1$.
   - Gabidulin code `gabidulinCode` ($\mathscr{G}_k(\alpha)$), generator-matrix row-span
     equivalence with $M_k(\alpha)$, dimension $\dim_L \mathscr{G}_k(\alpha) = k$, and the Maximum
     Rank Distance (MRD) theorem $d_{\mathrm{rank}}(\mathscr{G}_k(\alpha)) = n - k + 1$.

3. **3-Tensors, Matrix Representation, Slices, and Fibres (Subsection 2.3)**:
   - Coordinate 3-tensors `Tensor3 n F := Fin n → Fin n → Fin n → F` over $F$, the $F$-linear
     isomorphism `tensorToMatrixEquiv` ($\mathfrak{s}_\omega$), associated tensor codes
     `associatedTensorCode`, and concrete verification of Example 2.6
     (Figure 1).
   - $1$-, $2$-, and $3$-slices (`slice1`, `slice2`, `slice3`) and slice spaces
     (`sliceSpace1`, `sliceSpace2`, `sliceSpace3` in $F^{n \times n}$).
   - $1$-, $2$-, and $3$-fibres (`fibre1`, `fibre2`, `fibre3`) and fibre spaces
     (`fibreSpace1`, `fibreSpace2`, `fibreSpace3` in $F^n$).

## Main declarations

- `Papers.arxiv_2604_16105.proj1`, `Papers.arxiv_2604_16105.proj2`,
  `Papers.arxiv_2604_16105.diagShift`, `Papers.arxiv_2604_16105.diagSetAdd`
- `Papers.arxiv_2604_16105.leftRadical`, `Papers.arxiv_2604_16105.rightRadical`,
  `Papers.arxiv_2604_16105.leftRadicalSubmodule`,
  `Papers.arxiv_2604_16105.rightRadicalSubmodule`
- `Papers.arxiv_2604_16105.frobEquiv`, `Papers.arxiv_2604_16105.dualBasis`,
  `Papers.arxiv_2604_16105.sum_pow_card_pow_mul_dualBasis`
- `Papers.arxiv_2604_16105.vecRankWeight`, `Papers.arxiv_2604_16105.rankDist`,
  `Papers.arxiv_2604_16105.minRankDist`
- `Papers.arxiv_2604_16105.mooreMatrix`, `Papers.arxiv_2604_16105.truncMooreMatrix`,
  `Papers.arxiv_2604_16105.mooreMatrix_mul_transpose_dualBasis`,
  `Papers.arxiv_2604_16105.transpose_mooreMatrix_mul_dualBasis`,
  `Papers.arxiv_2604_16105.truncMooreMatrix_mul_transpose_dualBasis`
- `Papers.arxiv_2604_16105.gabidulinCode`, `Papers.arxiv_2604_16105.finrank_gabidulinCode`,
  `Papers.arxiv_2604_16105.minRankDist_gabidulinCode`
- `Papers.arxiv_2604_16105.Tensor3`, `Papers.arxiv_2604_16105.tensorToMatrixEquiv`,
  `Papers.arxiv_2604_16105.associatedTensorCode`, `Papers.arxiv_2604_16105.example2_6_tensor`,
  `Papers.arxiv_2604_16105.tensorToMatrixEquiv_example2_6`
- `Papers.arxiv_2604_16105.slice1`, `Papers.arxiv_2604_16105.slice2`,
  `Papers.arxiv_2604_16105.slice3`, `Papers.arxiv_2604_16105.sliceSpace1`,
  `Papers.arxiv_2604_16105.sliceSpace2`, `Papers.arxiv_2604_16105.sliceSpace3`
- `Papers.arxiv_2604_16105.fibre1`, `Papers.arxiv_2604_16105.fibre2`,
  `Papers.arxiv_2604_16105.fibre3`, `Papers.arxiv_2604_16105.fibreSpace1`,
  `Papers.arxiv_2604_16105.fibreSpace2`, `Papers.arxiv_2604_16105.fibreSpace3`

## Source correspondence

- Subsection 2.1: `proj1`, `proj2`, `diagShift`, `diagSetAdd`,
  `leftRadical`, `rightRadical`.
- Subsection 2.2: `vecRankWeight`, `rankDist`, `minRankDist`, `gabidulinCode`,
  `mooreMatrix`, `truncMooreMatrix`, `finrank_gabidulinCode`, `minRankDist_gabidulinCode`,
  `mooreMatrix_mul_transpose_dualBasis`.
- Subsection 2.3:
  `Tensor3`, `tensorToMatrixEquiv`, `associatedTensorCode`, `example2_6_tensor`,
  `tensorToMatrixEquiv_example2_6`, `slice1`, `slice2`, `slice3`, `sliceSpace1`, `sliceSpace2`,
  `sliceSpace3`, `fibre1`, `fibre2`, `fibre3`, `fibreSpace1`, `fibreSpace2`, `fibreSpace3`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2604_16105

/-! ### Subsection 2.1: Projections, Diagonal Shifts, and Radicals -/

/-- First coordinate projection $\pi_1 : \mathbb{N}_0^2 \to \mathbb{N}_0$,
$(x_1, x_2) \mapsto x_1$. -/
def proj1 (x : ℕ × ℕ) : ℕ := x.1

/-- Second coordinate projection $\pi_2 : \mathbb{N}_0^2 \to \mathbb{N}_0$,
$(x_1, x_2) \mapsto x_2$. -/
def proj2 (x : ℕ × ℕ) : ℕ := x.2

@[simp, grind =] lemma proj1_apply (x : ℕ × ℕ) : proj1 x = x.1 := rfl
@[simp, grind =] lemma proj2_apply (x : ℕ × ℕ) : proj2 x = x.2 := rfl

/-- Diagonal translation $i + r := (i_1 + r, i_2 + r)$ for $i \in \mathbb{N}_0^2$ and
$r \in \mathbb{N}_0$. -/
def diagShift (i : ℕ × ℕ) (r : ℕ) : ℕ × ℕ := (i.1 + r, i.2 + r)

@[simp, grind =] lemma diagShift_apply (i : ℕ × ℕ) (r : ℕ) :
    diagShift i r = (i.1 + r, i.2 + r) := rfl

lemma diagShift_zero (i : ℕ × ℕ) : diagShift i 0 = i := by
  ext <;> simp [diagShift]

lemma diagShift_add (i : ℕ × ℕ) (r s : ℕ) :
    diagShift (diagShift i r) s = diagShift i (r + s) := by
  ext <;> simp [diagShift, add_assoc]

/-- Setwise diagonal sum $I + R := \{i + r \mid i \in I, r \in R\}$ for finsets
$I \subseteq \mathbb{N}_0^2$ and $R \subseteq \mathbb{N}_0$. -/
def diagSetAdd (I : Finset (ℕ × ℕ)) (R : Finset ℕ) : Finset (ℕ × ℕ) :=
  (I ×ˢ R).image (fun p ↦ diagShift p.1 p.2)

@[simp, grind =] lemma mem_diagSetAdd {I : Finset (ℕ × ℕ)} {R : Finset ℕ} {x : ℕ × ℕ} :
    x ∈ diagSetAdd I R ↔ ∃ i ∈ I, ∃ r ∈ R, diagShift i r = x := by
  simp only [diagSetAdd, Finset.mem_image, Finset.mem_product]
  constructor
  · rintro ⟨⟨i, r⟩, ⟨hi, hr⟩, h⟩
    exact ⟨i, hi, r, hr, h⟩
  · rintro ⟨i, hi, r, hr, h⟩
    exact ⟨(i, r), ⟨hi, hr⟩, h⟩

/-- Left radical $\mathfrak{Rad}_1(b) := \{x \in L \mid \forall y \in L, b(x, y) = 0\}$ of a binary
map $b : L \to L \to L$. -/
def leftRadical {L : Type*} [Zero L] (b : L → L → L) : Set L :=
  {x : L | ∀ y : L, b x y = 0}

@[simp, grind =] lemma mem_leftRadical {L : Type*} [Zero L] (b : L → L → L) (x : L) :
    x ∈ leftRadical b ↔ ∀ y : L, b x y = 0 := Iff.rfl

/-- Right radical $\mathfrak{Rad}_2(b) := \{y \in L \mid \forall x \in L, b(x, y) = 0\}$ of a binary
map $b : L \to L \to L$. -/
def rightRadical {L : Type*} [Zero L] (b : L → L → L) : Set L :=
  {y : L | ∀ x : L, b x y = 0}

@[simp, grind =] lemma mem_rightRadical {L : Type*} [Zero L] (b : L → L → L) (y : L) :
    y ∈ rightRadical b ↔ ∀ x : L, b x y = 0 := Iff.rfl

/-- Left radical $\mathfrak{Rad}_1(b)$ of an $F$-bilinear map $b : L \toₗ[F] L \toₗ[F] L$ as an
$F$-submodule of $L$, equal to $\ker b$. -/
def leftRadicalSubmodule {F L : Type*} [CommSemiring F] [AddCommMonoid L] [Module F L]
    (b : L →ₗ[F] L →ₗ[F] L) : Submodule F L :=
  LinearMap.ker b

@[simp, grind =] lemma mem_leftRadicalSubmodule {F L : Type*} [CommSemiring F] [AddCommMonoid L]
    [Module F L] (b : L →ₗ[F] L →ₗ[F] L) (x : L) :
    x ∈ leftRadicalSubmodule b ↔ ∀ y : L, b x y = 0 := by
  simp [leftRadicalSubmodule, LinearMap.ext_iff]

@[simp] lemma coe_leftRadicalSubmodule {F L : Type*} [CommSemiring F] [AddCommMonoid L]
    [Module F L] (b : L →ₗ[F] L →ₗ[F] L) :
    (leftRadicalSubmodule b : Set L) = leftRadical (fun x y ↦ b x y) := by
  ext x; simp

/-- Right radical $\mathfrak{Rad}_2(b)$ of an $F$-bilinear map $b : L \toₗ[F] L \toₗ[F] L$ as an
$F$-submodule of $L$, equal to $\ker b.\mathrm{flip}$. -/
def rightRadicalSubmodule {F L : Type*} [CommSemiring F] [AddCommMonoid L] [Module F L]
    (b : L →ₗ[F] L →ₗ[F] L) : Submodule F L :=
  LinearMap.ker b.flip

@[simp, grind =] lemma mem_rightRadicalSubmodule {F L : Type*} [CommSemiring F] [AddCommMonoid L]
    [Module F L] (b : L →ₗ[F] L →ₗ[F] L) (y : L) :
    y ∈ rightRadicalSubmodule b ↔ ∀ x : L, b x y = 0 := by
  simp [rightRadicalSubmodule, LinearMap.ext_iff]

@[simp] lemma coe_rightRadicalSubmodule {F L : Type*} [CommSemiring F] [AddCommMonoid L]
    [Module F L] (b : L →ₗ[F] L →ₗ[F] L) :
    (rightRadicalSubmodule b : Set L) = rightRadical (fun x y ↦ b x y) := by
  ext y; simp

/-! ### Finite-Field Frobenius Automorphism and Trace-Dual Basis -/

section FrobeniusAndDualBasis

variable {F L : Type*} [Field F] [Fintype F] [Field L] [Algebra F L]

/-- The $q$-Frobenius $F$-algebra automorphism $x \mapsto x^q$ (where $q = |F|$) on a
finite-dimensional field extension $L / F$. -/
noncomputable def frobEquiv [FiniteDimensional F L] : L ≃ₐ[F] L :=
  FiniteField.frobeniusAlgEquivOfAlgebraic F L

@[simp, grind =] lemma frobEquiv_apply [FiniteDimensional F L] (x : L) :
    frobEquiv (F := F) x = x ^ Fintype.card F := rfl

@[simp, grind =] lemma frobEquiv_pow_apply [FiniteDimensional F L] (j : ℕ) (x : L) :
    ((frobEquiv (F := F) : L ≃ₐ[F] L) ^ j) x = x ^ (Fintype.card F ^ j) := by
  rw [AlgEquiv.coe_pow]
  exact congr_fun (FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate F L j) x

/-- In a finite-dimensional field extension $L / F$ over a finite field $F$ of order $q = |F|$,
an element $x \in L$ satisfies $x^q = x$ if and only if $x$ lies in the base field $F$. -/
theorem frobEquiv_fixed_iff_mem_range [FiniteDimensional F L] (x : L) :
    frobEquiv (F := F) x = x ↔ x ∈ Set.range (algebraMap F L) := by
  have : Finite L := Module.finite_of_finite F
  have hgen : Subgroup.zpowers (frobEquiv (F := F) : L ≃ₐ[F] L) = ⊤ := by
    rw [Subgroup.eq_top_iff']
    intro σ
    obtain ⟨k, hk⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow F L).2 σ
    exact ⟨k.1, by simpa [frobEquiv] using hk⟩
  refine ⟨RankMetric.fixedPoints_eq_range_of_zpowers_eq_top (frobEquiv (F := F)) hgen x, ?_⟩
  rintro ⟨c, rfl⟩
  exact (frobEquiv (F := F) : L ≃ₐ[F] L).commutes c

/-- In a finite-dimensional extension $L / F$ of degree $n$ over a finite field $F$ of order $q$,
every element $x \in L$ satisfies $x^{q^n} = x$. -/
theorem pow_card_pow_finrank [FiniteDimensional F L] (x : L) :
    x ^ (Fintype.card F ^ Module.finrank F L) = x := by
  have : Finite L := Module.finite_of_finite F
  let _ : Fintype L := Fintype.ofFinite L
  have hcard : Fintype.card L = Fintype.card F ^ Module.finrank F L :=
    Module.card_eq_pow_finrank
  rw [← hcard]
  exact FiniteField.pow_card x

/-- In a finite extension $L / F$ over a finite field $F$ with an $F$-basis
$\alpha : \mathrm{Basis}\ (\mathrm{Fin}\ n)\ F\ L$, the field trace $\mathrm{Tr}_{L/F}(x)$ embedded
in $L$ equals the Frobenius sum $\sum_{\ell \in \mathrm{Fin}\ n} x^{q^\ell}$. -/
theorem algebraMap_trace_eq_sum_pow_card_pow {n : ℕ} (α : Module.Basis (Fin n) F L) (x : L) :
    algebraMap F L (Algebra.trace F L x) =
      ∑ ℓ : Fin n, x ^ (Fintype.card F ^ ℓ.val) := by
  have : FiniteDimensional F L := Module.Finite.of_basis α
  have : Finite L := Module.finite_of_finite F
  have hfin : Module.finrank F L = n := by
    rw [Module.finrank_eq_card_basis α, Fintype.card_fin]
  rw [trace_eq_sum_automorphisms x]
  let e : Fin n ≃ Gal(L/F) :=
    (finCongr hfin.symm).trans
      (Equiv.ofBijective _ (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow F L))
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  change ((frobEquiv (F := F) : L ≃ₐ[F] L) ^ ℓ.val) x = x ^ (Fintype.card F ^ ℓ.val)
  exact frobEquiv_pow_apply ℓ.val x

/-- The trace-dual basis $\alpha^\perp$ of an $F$-basis
$\alpha : \mathrm{Basis}\ (\mathrm{Fin}\ n)\ F\ L$ of $L / F$. -/
noncomputable def dualBasis {n : ℕ} (α : Module.Basis (Fin n) F L) :
    Module.Basis (Fin n) F L :=
  have : FiniteDimensional F L := Module.Finite.of_basis α
  have : Finite L := Module.finite_of_finite F
  α.traceDual

/-- Defining equation for `dualBasis`. -/
theorem dualBasis_def {n : ℕ} (α : Module.Basis (Fin n) F L) :
    have : FiniteDimensional F L := Module.Finite.of_basis α
    have : Finite L := Module.finite_of_finite F
    dualBasis α = α.traceDual := rfl

/-- The dual basis $\alpha^\perp$ satisfies
$\sum_{\ell = 0}^{n-1} (\alpha_i \alpha^\perp_j)^{q^\ell} = \mathds{1}_{i = j}$. -/
theorem sum_pow_card_pow_mul_dualBasis {n : ℕ} (α : Module.Basis (Fin n) F L) (i j : Fin n) :
    (∑ ℓ : Fin n, (α i * dualBasis α j) ^ (Fintype.card F ^ ℓ.val)) =
      if i = j then 1 else 0 := by
  have : FiniteDimensional F L := Module.Finite.of_basis α
  have : Finite L := Module.finite_of_finite F
  rw [← algebraMap_trace_eq_sum_pow_card_pow α, dualBasis_def,
    Module.Basis.trace_mul_traceDual α i j]
  split_ifs <;> simp

end FrobeniusAndDualBasis

/-! ### Subsection 2.2: Rank-Metric Codes, Moore Matrices, and Gabidulin Codes -/

section RankMetricAndGabidulin

variable {F L : Type*} [Field F] [Field L] [Algebra F L]

variable (F) in
/-- Definition 2.1: The $\mathbb{F}_q$-rank weight $\mathrm{rank}_F(w)$ of a vector $w \in L^n$ is
$\dim_F \mathrm{Span}_F(w_1, \dots, w_n)$. -/
noncomputable def vecRankWeight {n : ℕ} (w : Fin n → L) : ℕ :=
  Module.finrank F (Submodule.span F (Set.range w))

variable (F) in
/-- Unfolding definition of `vecRankWeight`. -/
theorem vecRankWeight_def {n : ℕ} (w : Fin n → L) :
    vecRankWeight F w = Module.finrank F (Submodule.span F (Set.range w)) := rfl

@[simp] theorem vecRankWeight_zero {n : ℕ} :
    vecRankWeight F (0 : Fin n → L) = 0 := by
  rw [vecRankWeight_def]
  have h : Submodule.span F (Set.range (0 : Fin n → L)) = ⊥ := by
    rw [Submodule.span_eq_bot]; rintro _ ⟨i, rfl⟩; rfl
  rw [h, finrank_bot]

@[simp] theorem vecRankWeight_neg {n : ℕ} (w : Fin n → L) :
    vecRankWeight F (-w) = vecRankWeight F w := by
  rw [vecRankWeight_def, vecRankWeight_def]
  have h : Submodule.span F (Set.range (-w)) = Submodule.span F (Set.range w) := by
    apply le_antisymm <;> rw [Submodule.span_le] <;> rintro _ ⟨i, rfl⟩
    · have hmem : w i ∈ Submodule.span F (Set.range w) := Submodule.subset_span ⟨i, rfl⟩
      simpa using Submodule.neg_mem (Submodule.span F (Set.range w)) hmem
    · have hmem : (-w) i ∈ Submodule.span F (Set.range (-w)) := Submodule.subset_span ⟨i, rfl⟩
      simpa using Submodule.neg_mem (Submodule.span F (Set.range (-w))) hmem
  rw [h]

theorem vecRankWeight_eq_zero_iff {n : ℕ} (w : Fin n → L) :
    vecRankWeight F w = 0 ↔ w = 0 := by
  have hfg : (Submodule.span F (Set.range w)).FG :=
    Submodule.fg_span (Set.finite_range w)
  have _ : Module.Finite F (Submodule.span F (Set.range w)) :=
    Module.Finite.iff_fg.mpr hfg
  rw [vecRankWeight_def, Submodule.finrank_eq_zero, Submodule.span_eq_bot]
  refine ⟨fun h ↦ funext fun i ↦ h (w i) ⟨i, rfl⟩, ?_⟩
  rintro rfl _ ⟨i, rfl⟩; rfl

theorem vecRankWeight_le_length {n : ℕ} (w : Fin n → L) :
    vecRankWeight F w ≤ n := by
  classical
  rw [vecRankWeight_def]
  have h : Set.range w = (Finset.univ.image w : Set L) := by simp
  rw [h]
  have _ : Module.Finite F (Submodule.span F (Finset.univ.image w : Set L)) :=
    Module.Finite.iff_fg.mpr (Submodule.fg_def.mpr ⟨_, Finset.finite_toSet _, rfl⟩)
  exact (finrank_span_finset_le_card (Finset.univ.image w)).trans
    (Finset.card_image_le.trans (by simp))

theorem vecRankWeight_le_finrank [FiniteDimensional F L] {n : ℕ} (w : Fin n → L) :
    vecRankWeight F w ≤ Module.finrank F L :=
  Submodule.finrank_le _

theorem vecRankWeight_add_le {n : ℕ} (u v : Fin n → L) :
    vecRankWeight F (u + v) ≤ vecRankWeight F u + vecRankWeight F v := by
  have _ : Module.Finite F (Submodule.span F (Set.range u)) :=
    Module.Finite.iff_fg.mpr (Submodule.fg_span (Set.finite_range u))
  have _ : Module.Finite F (Submodule.span F (Set.range v)) :=
    Module.Finite.iff_fg.mpr (Submodule.fg_span (Set.finite_range v))
  have hsub : Submodule.span F (Set.range (u + v)) ≤
      Submodule.span F (Set.range u) ⊔ Submodule.span F (Set.range v) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact Submodule.add_mem_sup (Submodule.subset_span ⟨i, rfl⟩)
      (Submodule.subset_span ⟨i, rfl⟩)
  have hle := Submodule.finrank_mono hsub
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    (Submodule.span F (Set.range u)) (Submodule.span F (Set.range v))
  rw [vecRankWeight_def, vecRankWeight_def, vecRankWeight_def]
  omega

/-- The $\mathbb{F}_q$-rank weight of a vector $u \in L^n$ is at most its Hamming weight
$|\{i \mid u_i \ne 0\}|$ (Section 4.1, line 952). -/
theorem vecRankWeight_le_hammingWeight [DecidableEq L] {n : ℕ} (u : Fin n → L) :
    vecRankWeight F u ≤ (Finset.univ.filter (fun i : Fin n ↦ u i ≠ 0)).card := by
  let S : Finset L := (Finset.univ.filter (fun i : Fin n ↦ u i ≠ 0)).image u
  have hsub : Submodule.span F (Set.range u) ≤ Submodule.span F (S : Set L) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    by_cases hi : u i = 0
    · rw [hi]; exact Submodule.zero_mem _
    · apply Submodule.subset_span
      exact Finset.mem_coe.mpr
        (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩)
  have _ : Module.Finite F (Submodule.span F (S : Set L)) :=
    Module.Finite.iff_fg.mpr (Submodule.fg_def.mpr ⟨S, Finset.finite_toSet S, rfl⟩)
  calc vecRankWeight F u
      ≤ Module.finrank F (Submodule.span F (S : Set L)) := Submodule.finrank_mono hsub
    _ ≤ S.card := finrank_span_finset_le_card S
    _ ≤ (Finset.univ.filter (fun i : Fin n ↦ u i ≠ 0)).card := Finset.card_image_le

variable (F) in
/-- Definition 2.1: The rank distance $d_{\mathrm{rank}}(u, v) := \mathrm{rank}_F(u - v)$
on $L^n$. -/
noncomputable def rankDist {n : ℕ} (u v : Fin n → L) : ℕ :=
  vecRankWeight F (u - v)

variable (F) in
theorem rankDist_def {n : ℕ} (u v : Fin n → L) :
    rankDist F u v = vecRankWeight F (u - v) := rfl

@[simp] theorem rankDist_self {n : ℕ} (u : Fin n → L) :
    rankDist F u u = 0 := by
  simp [rankDist_def]

theorem rankDist_eq_zero_iff {n : ℕ} (u v : Fin n → L) :
    rankDist F u v = 0 ↔ u = v := by
  rw [rankDist_def, vecRankWeight_eq_zero_iff, sub_eq_zero]

theorem rankDist_comm {n : ℕ} (u v : Fin n → L) :
    rankDist F u v = rankDist F v u := by
  rw [rankDist_def, rankDist_def, ← neg_sub, vecRankWeight_neg]

theorem rankDist_triangle {n : ℕ} (u v w : Fin n → L) :
    rankDist F u w ≤ rankDist F u v + rankDist F v w := by
  rw [rankDist_def, rankDist_def, rankDist_def]
  have h : u - w = (u - v) + (v - w) := by abel
  rw [h]
  exact vecRankWeight_add_le (u - v) (v - w)

variable (F) in
/-- Definition 2.2: Minimum rank distance $d_{\mathrm{rank}}(\mathcal{C})$ of an $L$-linear
rank-metric code $\mathcal{C} \le L^n$, defined as the minimum of $\mathrm{rank}_F(c)$ over all
non-zero codewords $c \in \mathcal{C}$. -/
noncomputable def minRankDist {n : ℕ} (C : Submodule L (Fin n → L)) : ℕ :=
  sInf {d : ℕ | ∃ c ∈ C, c ≠ 0 ∧ vecRankWeight F c = d}

variable (F) in
theorem minRankDist_def {n : ℕ} (C : Submodule L (Fin n → L)) :
    minRankDist F C = sInf {d : ℕ | ∃ c ∈ C, c ≠ 0 ∧ vecRankWeight F c = d} := rfl

theorem minRankDist_le_vecRankWeight {n : ℕ} {C : Submodule L (Fin n → L)} {c : Fin n → L}
    (hc : c ∈ C) (hne : c ≠ 0) :
    minRankDist F C ≤ vecRankWeight F c :=
  Nat.sInf_le ⟨c, hc, hne, rfl⟩

theorem minRankDist_le_rankDist {n : ℕ} {C : Submodule L (Fin n → L)} {u v : Fin n → L}
    (hu : u ∈ C) (hv : v ∈ C) (hne : u ≠ v) :
    minRankDist F C ≤ rankDist F u v :=
  minRankDist_le_vecRankWeight (C.sub_mem hu hv) (sub_ne_zero.mpr hne)

theorem le_minRankDist_iff {n : ℕ} {C : Submodule L (Fin n → L)} (hC : C ≠ ⊥) (d : ℕ) :
    d ≤ minRankDist F C ↔ ∀ c ∈ C, c ≠ 0 → d ≤ vecRankWeight F c := by
  obtain ⟨c₀, hc₀, hne₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC
  have hne : ({w : ℕ | ∃ c ∈ C, c ≠ 0 ∧ vecRankWeight F c = w}).Nonempty :=
    ⟨vecRankWeight F c₀, c₀, hc₀, hne₀, rfl⟩
  constructor
  · intro hd c hc hne_c
    exact hd.trans (minRankDist_le_vecRankWeight hc hne_c)
  · intro h
    obtain ⟨c, hc, hne_c, heq⟩ := Nat.sInf_mem hne
    rw [minRankDist_def, ← heq]
    exact h c hc hne_c

/-- Singleton upper bound for the minimum rank distance of any non-zero $L$-linear code
$C \le L^n$: $d_{\mathrm{rank}}(C) \le n - \dim_L C + 1$. -/
theorem minRankDist_le_singleton {n : ℕ} (C : Submodule L (Fin n → L)) (hC : C ≠ ⊥) :
    minRankDist F C ≤ n - Module.finrank L C + 1 := by
  classical
  let k := Module.finrank L C
  by_cases hk : k = 0
  · obtain ⟨c, hc, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC
    have hbot : C = ⊥ := Submodule.finrank_eq_zero.mp hk
    exact (hne ((Submodule.mem_bot L).mp (hbot ▸ hc))).elim
  have hk_le : k ≤ n := by
    calc k ≤ Module.finrank L (Fin n → L) := Submodule.finrank_le C
      _ = n := Module.finrank_fin_fun L
  let π : (Fin n → L) →ₗ[L] (Fin (k - 1) → L) :=
    { toFun := fun v (i : Fin (k - 1)) ↦ v ⟨i.val, lt_of_lt_of_le i.isLt (by omega)⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let πC : C →ₗ[L] (Fin (k - 1) → L) := π.comp C.subtype
  have hker_ne : LinearMap.ker πC ≠ ⊥ := by
    intro hbot
    have hinj : Function.Injective πC := LinearMap.ker_eq_bot.mp hbot
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_fin_fun] at hle
    change k ≤ k - 1 at hle
    omega
  obtain ⟨⟨c, hc⟩, hker, hne0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hc_ne : c ≠ 0 := fun h ↦ hne0 (Subtype.ext h)
  have hham : (Finset.univ.filter (fun j : Fin n ↦ c j ≠ 0)).card ≤ n - (k - 1) := by
    have hsub : Finset.univ.filter (fun j : Fin n ↦ c j ≠ 0) ⊆
        Finset.univ.filter (fun j : Fin n ↦ k - 1 ≤ j.val) := by
      intro j hj
      rw [Finset.mem_filter] at hj ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      by_contra hlt_j
      push Not at hlt_j
      have hπ : πC ⟨c, hc⟩ ⟨j.val, hlt_j⟩ = 0 := by
        rw [LinearMap.mem_ker.mp hker]; rfl
      exact hj.2 hπ
    have hcard_ge : (Finset.univ.filter (fun j : Fin n ↦ k - 1 ≤ j.val)).card = n - (k - 1) := by
      have hpart := Finset.card_filter_add_card_filter_not (fun j : Fin n ↦ j.val < k - 1)
        (s := Finset.univ)
      have hlt_card : (Finset.univ.filter (fun j : Fin n ↦ j.val < k - 1)).card = k - 1 := by
        refine (Finset.card_bij (fun j _ ↦ j.val) ?_ ?_ ?_).trans (Finset.card_range (k - 1))
        · intro j hj; exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
        · intro a _ b _ hab; exact Fin.ext hab
        · intro r hr
          have hr_lt : r < k - 1 := Finset.mem_range.mp hr
          exact ⟨⟨r, lt_of_lt_of_le hr_lt (by omega)⟩, by simpa using hr_lt, rfl⟩
      simp only [not_lt] at hpart
      rw [Finset.card_univ, Fintype.card_fin, hlt_card] at hpart
      omega
    exact (Finset.card_le_card hsub).trans_eq hcard_ge
  calc minRankDist F C
      ≤ vecRankWeight F c := minRankDist_le_vecRankWeight hc hc_ne
    _ ≤ (Finset.univ.filter (fun j : Fin n ↦ c j ≠ 0)).card := vecRankWeight_le_hammingWeight c
    _ ≤ n - (k - 1) := hham
    _ = n - k + 1 := by omega

end RankMetricAndGabidulin

/-! ### Moore Matrices and Gabidulin Codes -/

section MooreAndGabidulin

variable {F L : Type*} [Field F] [Fintype F] [Field L] [Algebra F L]

variable (F) in
/-- Definition 2.4: The $k \times n$ truncated Moore matrix
$M_k(\alpha)$ of an $n$-tuple $\alpha : \mathrm{Fin}\ n \to L$, with entry $(i, j)$ equal to
$\alpha_j^{q^i}$ where $q = |F|$. -/
def truncMooreMatrix {n : ℕ} (k : ℕ) (α : Fin n → L) : Matrix (Fin k) (Fin n) L :=
  Matrix.of fun (i : Fin k) (j : Fin n) ↦ α j ^ (Fintype.card F ^ i.val)

omit [Field F] [Algebra F L] in
@[simp, grind =] lemma truncMooreMatrix_apply {n : ℕ} (k : ℕ) (α : Fin n → L)
    (i : Fin k) (j : Fin n) :
    truncMooreMatrix F k α i j = α j ^ (Fintype.card F ^ i.val) := rfl

variable (F) in
/-- Definition 2.4: The full $n \times n$ Moore matrix $M(\alpha)$ of
$\alpha : \mathrm{Fin}\ n \to L$, with entry $(i, j)$ equal to $\alpha_j^{q^i}$. -/
def mooreMatrix {n : ℕ} (α : Fin n → L) : Matrix (Fin n) (Fin n) L :=
  truncMooreMatrix F n α

omit [Field F] [Algebra F L] in
@[simp, grind =] lemma mooreMatrix_apply {n : ℕ} (α : Fin n → L) (i j : Fin n) :
    mooreMatrix F α i j = α j ^ (Fintype.card F ^ i.val) := rfl

/-- For an $F$-basis $\alpha$ of $L$, $M(\alpha)^\top M(\alpha^\perp) = I_n$, where $\alpha^\perp$
is the trace-dual basis `dualBasis α` (Section 2.2, line 191; Section 3.2, Fact 2, line 520). -/
theorem transpose_mooreMatrix_mul_dualBasis {n : ℕ} (α : Module.Basis (Fin n) F L) :
    (mooreMatrix F α)ᵀ * mooreMatrix F (dualBasis α) = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, mooreMatrix_apply, ← mul_pow,
    Matrix.one_apply]
  exact sum_pow_card_pow_mul_dualBasis α i j

/-- For an $F$-basis $\alpha$ of $L$, $M(\alpha^\perp)^\top M(\alpha) = I_n$. -/
theorem transpose_dualBasis_mul_mooreMatrix {n : ℕ} (α : Module.Basis (Fin n) F L) :
    (mooreMatrix F (dualBasis α))ᵀ * mooreMatrix F α = 1 := by
  have h := congrArg Matrix.transpose (transpose_mooreMatrix_mul_dualBasis α)
  simpa [Matrix.transpose_mul] using h

/-- For an $F$-basis $\alpha$ of $L$, $M(\alpha) M(\alpha^\perp)^\top = I_n$, i.e. the inverse of
the Moore matrix $M(\alpha)$ is $M(\alpha^\perp)^\top$ (Section 2.2, line 191; Section 3.2,
Fact 2, line 520). -/
theorem mooreMatrix_mul_transpose_dualBasis {n : ℕ} (α : Module.Basis (Fin n) F L) :
    mooreMatrix F α * (mooreMatrix F (dualBasis α))ᵀ = 1 :=
  mul_eq_one_comm.mpr (transpose_dualBasis_mul_mooreMatrix α)

/-- Entrywise form of $M(\alpha) M(\alpha^\perp)^\top = I_n$ (Section 3.2, Fact 2, line 520):
$\sum_{i=1}^n \alpha_i^{q^u} (\alpha^\perp_i)^{q^v} = \mathds{1}_{u = v}$ for all
$u, v \in \llbracket 0, n-1\rrbracket$. -/
theorem sum_mooreMatrix_mul_dualBasis {n : ℕ} (α : Module.Basis (Fin n) F L) (u v : Fin n) :
    (∑ i : Fin n, α i ^ (Fintype.card F ^ u.val) *
      (dualBasis α i) ^ (Fintype.card F ^ v.val)) = if u = v then 1 else 0 := by
  have h := congr_fun (congr_fun (mooreMatrix_mul_transpose_dualBasis α) u) v
  simpa [Matrix.mul_apply, Matrix.one_apply] using h

/-- The Moore matrix $M(\alpha)$ of an $F$-basis $\alpha$ of $L$ is invertible over $L$. -/
theorem isUnit_mooreMatrix {n : ℕ} (α : Module.Basis (Fin n) F L) :
    IsUnit (mooreMatrix F α) :=
  Matrix.isUnit_iff_isUnit_det _ |>.mpr <|
    IsUnit.of_mul_eq_one ((mooreMatrix F (dualBasis α))ᵀ).det <| by
      rw [← Matrix.det_mul, mooreMatrix_mul_transpose_dualBasis, Matrix.det_one]

/-- The transpose $M(\alpha)^\top$ of the Moore matrix of an $F$-basis $\alpha$ is invertible
over $L$. -/
theorem isUnit_transpose_mooreMatrix {n : ℕ} (α : Module.Basis (Fin n) F L) :
    IsUnit (mooreMatrix F α)ᵀ :=
  Matrix.isUnit_iff_isUnit_det _ |>.mpr <|
    IsUnit.of_mul_eq_one (mooreMatrix F (dualBasis α)).det <| by
      rw [← Matrix.det_mul, transpose_mooreMatrix_mul_dualBasis, Matrix.det_one]

/-- Truncated Moore matrix biorthogonality $M_k(\alpha) M_k(\alpha^\perp)^\top = I_k$ for $k \le n$
(used in the proof of Proposition 4.14, line 1311). -/
theorem truncMooreMatrix_mul_transpose_dualBasis {n k : ℕ} (hk : k ≤ n)
    (α : Module.Basis (Fin n) F L) :
    truncMooreMatrix F k α * (truncMooreMatrix F k (dualBasis α))ᵀ = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, truncMooreMatrix_apply, Matrix.one_apply]
  let i' : Fin n := ⟨i.val, lt_of_lt_of_le i.isLt hk⟩
  let j' : Fin n := ⟨j.val, lt_of_lt_of_le j.isLt hk⟩
  have h := sum_mooreMatrix_mul_dualBasis α i' j'
  have hij : (i' = j') ↔ (i = j) := by
    simp [i', j', Fin.ext_iff]
  simpa [i', j', hij] using h

variable (F) in
/-- Evaluation of a univariate linearized $q$-polynomial $\sum_{\ell < k} v_\ell Z^{q^\ell}$
with coefficients $v : \mathrm{Fin}\ k \to L$ at $z \in L$. -/
def evalLinearized {k : ℕ} (v : Fin k → L) (z : L) : L :=
  ∑ ℓ : Fin k, v ℓ * z ^ (Fintype.card F ^ ℓ.val)

omit [Field F] [Algebra F L] in
@[simp, grind =] lemma evalLinearized_apply {k : ℕ} (v : Fin k → L) (z : L) :
    evalLinearized F v z = ∑ ℓ : Fin k, v ℓ * z ^ (Fintype.card F ^ ℓ.val) := rfl

lemma evalLinearized_eq_skewPolyEval [FiniteDimensional F L] {k : ℕ} (v : Fin k → L) (z : L) :
    evalLinearized F v z = RankMetric.skewPolyEval F (frobEquiv (F := F)) v z := by
  simp [evalLinearized_apply, RankMetric.skewPolyEval_apply]

/-- The evaluation map $v \mapsto (V(\alpha_1), \dots, V(\alpha_n))$ sending coefficients
$v : \mathrm{Fin}\ k \to L$ to `v ᵥ* truncMooreMatrix F k α`. -/
def gabidulinEncodeLinearMap {n : ℕ} (k : ℕ) (α : Fin n → L) :
    (Fin k → L) →ₗ[L] (Fin n → L) :=
  Matrix.vecMulLinear (truncMooreMatrix F k α)

omit [Field F] [Algebra F L] in
@[simp, grind =] lemma gabidulinEncodeLinearMap_apply {n : ℕ} (k : ℕ) (α : Fin n → L)
    (v : Fin k → L) (j : Fin n) :
    gabidulinEncodeLinearMap (F := F) k α v j = evalLinearized F v (α j) := by
  simp [gabidulinEncodeLinearMap, Matrix.vecMul, dotProduct, evalLinearized_apply]

variable (F) in
/-- Definition 2.3: The length-$n$ Gabidulin code
$\mathscr{G}_k(\alpha)$ of dimension $k$ over $L$ evaluated at $\alpha$, defined as the range of
`gabidulinEncodeLinearMap k α`. -/
def gabidulinCode {n : ℕ} (k : ℕ) (α : Fin n → L) : Submodule L (Fin n → L) :=
  LinearMap.range (gabidulinEncodeLinearMap (F := F) k α)

omit [Field F] [Algebra F L] in
@[simp, grind =] lemma mem_gabidulinCode {n : ℕ} (k : ℕ) (α : Fin n → L) (c : Fin n → L) :
    c ∈ gabidulinCode F k α ↔
      ∃ v : Fin k → L, ∀ j : Fin n, evalLinearized F v (α j) = c j := by
  simp [gabidulinCode, funext_iff]

/-- The encoding map `(Fin k → L) →ₗ[L] (Fin n → L)` for $\mathscr{G}_k(\alpha)$ is injective
whenever $k \le n$ and $\alpha$ is an $F$-basis of $L$. -/
theorem gabidulinEncodeLinearMap_injective {n k : ℕ} (hk : k ≤ n)
    (α : Module.Basis (Fin n) F L) :
    Function.Injective (gabidulinEncodeLinearMap (F := F) k α) := by
  intro v₁ v₂ h
  have hmul : (v₁ - v₂) ᵥ* truncMooreMatrix F k α = 0 := by
    rw [Matrix.sub_vecMul, sub_eq_zero]
    exact h
  have hright := congrArg (fun w ↦ w ᵥ* (truncMooreMatrix F k (dualBasis α))ᵀ) hmul
  rw [Matrix.vecMul_vecMul, truncMooreMatrix_mul_transpose_dualBasis hk α,
    Matrix.vecMul_one, Matrix.zero_vecMul] at hright
  exact sub_eq_zero.mp hright

/-- Linear equivalence between $\mathrm{Fin}\ k \to L$ and the Gabidulin code
$\mathscr{G}_k(\alpha)$ for $k \le n$. -/
noncomputable def gabidulinCodeEquiv {n k : ℕ} (hk : k ≤ n) (α : Module.Basis (Fin n) F L) :
    (Fin k → L) ≃ₗ[L] gabidulinCode F k α :=
  LinearEquiv.ofInjective (gabidulinEncodeLinearMap (F := F) k α)
    (gabidulinEncodeLinearMap_injective hk α)

/-- For $k \le n$ and an $F$-basis $\alpha$ of $L$, the Gabidulin code $\mathscr{G}_k(\alpha)$ has
$L$-dimension $k$ (Definition 2.3). -/
theorem finrank_gabidulinCode {n k : ℕ} (hk : k ≤ n) (α : Module.Basis (Fin n) F L) :
    Module.finrank L (gabidulinCode F k α) = k := by
  rw [← (gabidulinCodeEquiv hk α).finrank_eq, Module.finrank_fin_fun]

/-- Every non-zero codeword in $\mathscr{G}_k(\alpha)$ (with $1 \le k \le n$) has
$\mathbb{F}_q$-rank weight at least $n - k + 1$. -/
theorem le_vecRankWeight_of_mem_gabidulinCode {n k : ℕ} (hk : k ≤ n)
    (α : Module.Basis (Fin n) F L) {c : Fin n → L} (hc : c ∈ gabidulinCode F k α) (hne : c ≠ 0) :
    n - k + 1 ≤ vecRankWeight F c := by
  have : FiniteDimensional F L := Module.Finite.of_basis α
  rcases k with _ | k'
  · obtain ⟨v, hv⟩ := (mem_gabidulinCode 0 α c).mp hc
    exact (hne (funext fun j ↦ by simp [← hv j, evalLinearized])).elim
  · obtain ⟨v, hv⟩ := (mem_gabidulinCode (k' + 1) α c).mp hc
    let f : Module.End F L := RankMetric.skewPolyEval F (frobEquiv (F := F)) v
    have hf_ne : f ≠ 0 := by
      intro hf0
      apply hne
      ext j
      rw [← hv j, evalLinearized_eq_skewPolyEval]
      exact congr_fun (congrArg DFunLike.coe hf0) (α j)
    have hker : Module.finrank F (LinearMap.ker f) ≤ k' :=
      RankMetric.finrank_ker_skewPolyEval_le (frobEquiv (F := F))
        (fun x hx ↦ (frobEquiv_fixed_iff_mem_range x).mp hx) v hf_ne
    have hrange_eq : Submodule.span F (Set.range c) = LinearMap.range f := by
      have hc_eq : c = f ∘ α := funext fun j ↦ by
        rw [← hv j, Function.comp_apply, evalLinearized_eq_skewPolyEval]
      rw [hc_eq, Set.range_comp, ← Submodule.map_span, α.span_eq, Submodule.map_top]
    have hrn := LinearMap.finrank_range_add_finrank_ker f
    have hfin : Module.finrank F L = n := by
      rw [Module.finrank_eq_card_basis α, Fintype.card_fin]
    rw [vecRankWeight_def, hrange_eq]
    omega

/-- **Maximum Rank Distance (MRD) Lower Bound for Gabidulin Codes** (Section 2.2, line 170):
For $1 \le k \le n$ and an $F$-basis $\alpha$ of $L$, the minimum $\mathbb{F}_q$-rank distance of
$\mathscr{G}_k(\alpha)$ satisfies $n - k + 1 \le d_{\mathrm{rank}}(\mathscr{G}_k(\alpha))$. -/
theorem le_minRankDist_gabidulinCode {n k : ℕ} (hk0 : 1 ≤ k) (hk : k ≤ n)
    (α : Module.Basis (Fin n) F L) :
    n - k + 1 ≤ minRankDist F (gabidulinCode F k α) := by
  have hne_bot : gabidulinCode F k α ≠ ⊥ := by
    intro hbot
    have hdim := finrank_gabidulinCode hk α
    rw [hbot, finrank_bot] at hdim
    omega
  rw [le_minRankDist_iff hne_bot]
  intro c hc hne
  exact le_vecRankWeight_of_mem_gabidulinCode hk α hc hne

/-- **Gabidulin Codes are Maximum Rank Distance (MRD) Codes** (Section 2.2, Definition 2.3 and
line 170): For $1 \le k \le n$ and an $F$-basis $\alpha$ of $L$,
$d_{\mathrm{rank}}(\mathscr{G}_k(\alpha)) = n - k + 1$. -/
theorem minRankDist_gabidulinCode {n k : ℕ} (hk0 : 1 ≤ k) (hk : k ≤ n)
    (α : Module.Basis (Fin n) F L) :
    minRankDist F (gabidulinCode F k α) = n - k + 1 := by
  have hne_bot : gabidulinCode F k α ≠ ⊥ := by
    intro hbot
    have hdim := finrank_gabidulinCode hk α
    rw [hbot, finrank_bot] at hdim
    omega
  apply le_antisymm
  · have hsing := minRankDist_le_singleton (F := F) (gabidulinCode F k α) hne_bot
    rwa [finrank_gabidulinCode hk α] at hsing
  · exact le_minRankDist_gabidulinCode hk0 hk α

end MooreAndGabidulin

/-! ### Subsection 2.3: 3-Tensors, Matrix Isomorphism $\mathfrak{s}_\omega$, Slices, and Fibres -/

section TensorsSlicesFibres

/-- Coordinate $3$-tensor of size $n \times n \times n$ over a field $F$ (Subsection 2.3,
line 197). -/
abbrev Tensor3 (n : ℕ) (F : Type*) := Fin n → Fin n → Fin n → F

variable {F L : Type*} [Field F] [Field L] [Algebra F L]

/-- The $F$-linear isomorphism $\mathfrak{s}_\omega : (F^n)^{\otimes 3} \simeqₗ[F] L^{n \times n}$
associated to an $F$-basis $\omega$ of $L / F$, defined by
$\mathfrak{s}_\omega(\Gamma)_{i_1, i_2} = \sum_{i_3} \Gamma(i_1, i_2, i_3) \omega_{i_3}$
(Subsection 2.3, lines 201--203). -/
noncomputable def tensorToMatrixEquiv {n : ℕ} (ω : Module.Basis (Fin n) F L) :
    Tensor3 n F ≃ₗ[F] Matrix (Fin n) (Fin n) L where
  toFun Γ := Matrix.of fun i₁ i₂ ↦ ∑ i₃ : Fin n, Γ i₁ i₂ i₃ • ω i₃
  invFun T i₁ i₂ i₃ := ω.repr (T i₁ i₂) i₃
  left_inv Γ := by
    ext i₁ i₂ i₃
    simp only [Matrix.of_apply]
    have h : (∑ x : Fin n, Γ i₁ i₂ x • ω x) = ω.equivFun.symm (Γ i₁ i₂) := by
      simp [Module.Basis.equivFun_symm_apply]
    rw [h]
    exact congr_fun (ω.equivFun.apply_symm_apply (Γ i₁ i₂)) i₃
  right_inv T := by
    ext i₁ i₂
    simp only [Matrix.of_apply]
    exact ω.sum_repr (T i₁ i₂)
  map_add' Γ₁ Γ₂ := by
    ext i₁ i₂
    simp [add_smul, Finset.sum_add_distrib]
  map_smul' c Γ := by
    ext i₁ i₂
    simp [Finset.smul_sum, mul_smul]

@[simp, grind =] lemma tensorToMatrixEquiv_apply {n : ℕ} (ω : Module.Basis (Fin n) F L)
    (Γ : Tensor3 n F) (i₁ i₂ : Fin n) :
    tensorToMatrixEquiv ω Γ i₁ i₂ = ∑ i₃ : Fin n, Γ i₁ i₂ i₃ • ω i₃ := rfl

@[simp, grind =] lemma tensorToMatrixEquiv_symm_apply {n : ℕ} (ω : Module.Basis (Fin n) F L)
    (T : Matrix (Fin n) (Fin n) L) (i₁ i₂ i₃ : Fin n) :
    (tensorToMatrixEquiv ω).symm T i₁ i₂ i₃ = ω.repr (T i₁ i₂) i₃ := rfl

/-- The associated tensor code $\mathfrak{s}_\omega^{-1}(\mathcal{C}) \le (F^n)^{\otimes 3}$ of an
$F$-subspace $\mathcal{C} \le L^{n \times n}$ with respect to the basis $\omega$
(Subsection 2.3, line 203). -/
noncomputable def associatedTensorCode {n : ℕ} (ω : Module.Basis (Fin n) F L)
    (C : Submodule F (Matrix (Fin n) (Fin n) L)) : Submodule F (Tensor3 n F) :=
  C.map (tensorToMatrixEquiv ω).symm.toLinearMap

@[simp, grind =] lemma mem_associatedTensorCode {n : ℕ} (ω : Module.Basis (Fin n) F L)
    (C : Submodule F (Matrix (Fin n) (Fin n) L)) (Γ : Tensor3 n F) :
    Γ ∈ associatedTensorCode ω C ↔ tensorToMatrixEquiv ω Γ ∈ C := by
  rw [associatedTensorCode, Submodule.mem_map]
  refine ⟨?_, fun h ↦ ⟨tensorToMatrixEquiv ω Γ, h, (tensorToMatrixEquiv ω).symm_apply_apply Γ⟩⟩
  rintro ⟨T, hT, rfl⟩
  simpa using hT

/-- The concrete $3 \times 3 \times 3$ tensor of Example 2.6 / Figure 1:
$e_1 \otimes (e_1 + e_2 + e_3) \otimes e_1 +
(e_1 \otimes e_1 + e_2 \otimes e_2 + e_3 \otimes e_3) \otimes e_2 +
(e_1 + e_2 + e_3) \otimes e_1 \otimes e_3$. -/
def example2_6_tensor : Tensor3 3 F := fun i₁ i₂ i₃ ↦
  (if i₁ = 0 ∧ i₃ = 0 then 1 else 0) +
  (if i₁ = i₂ ∧ i₃ = 1 then 1 else 0) +
  (if i₂ = 0 ∧ i₃ = 2 then 1 else 0)

/-- Verification of Example 2.6 / Figure 1: under
$\mathfrak{s}_\omega$, `example2_6_tensor` maps to the $3 \times 3$ matrix shown on the right-hand
side of Figure 1. -/
theorem tensorToMatrixEquiv_example2_6 (ω : Module.Basis (Fin 3) F L) :
    tensorToMatrixEquiv ω (example2_6_tensor (F := F)) =
      Matrix.of fun i j : Fin 3 ↦
        match i.val, j.val with
        | 0, 0 => ω 0 + ω 1 + ω 2
        | 0, 1 => ω 0
        | 0, 2 => ω 0
        | 1, 0 => ω 2
        | 1, 1 => ω 1
        | 1, 2 => 0
        | 2, 0 => ω 2
        | 2, 1 => 0
        | _, _ => ω 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tensorToMatrixEquiv_apply, example2_6_tensor, Fin.sum_univ_three]

/-- Definition 2.7: The $i_1$-th $1$-slice $\Gamma[i_1, :, :] \in F^{n \times n}$ of a $3$-tensor
$\Gamma \in (F^n)^{\otimes 3}$. -/
def slice1 {n : ℕ} (Γ : Tensor3 n F) (i₁ : Fin n) : Matrix (Fin n) (Fin n) F :=
  Matrix.of fun i₂ i₃ ↦ Γ i₁ i₂ i₃

/-- Definition 2.7: The $i_2$-th $2$-slice $\Gamma[:, i_2, :] \in F^{n \times n}$ of a $3$-tensor
$\Gamma \in (F^n)^{\otimes 3}$. -/
def slice2 {n : ℕ} (Γ : Tensor3 n F) (i₂ : Fin n) : Matrix (Fin n) (Fin n) F :=
  Matrix.of fun i₁ i₃ ↦ Γ i₁ i₂ i₃

/-- Definition 2.7: The $i_3$-th $3$-slice $\Gamma[:, :, i_3] \in F^{n \times n}$ of a $3$-tensor
$\Gamma \in (F^n)^{\otimes 3}$. -/
def slice3 {n : ℕ} (Γ : Tensor3 n F) (i₃ : Fin n) : Matrix (Fin n) (Fin n) F :=
  Matrix.of fun i₁ i₂ ↦ Γ i₁ i₂ i₃

omit [Field F] in
@[simp, grind =] lemma slice1_apply {n : ℕ} (Γ : Tensor3 n F) (i₁ i₂ i₃ : Fin n) :
    slice1 Γ i₁ i₂ i₃ = Γ i₁ i₂ i₃ := rfl

omit [Field F] in
@[simp, grind =] lemma slice2_apply {n : ℕ} (Γ : Tensor3 n F) (i₁ i₂ i₃ : Fin n) :
    slice2 Γ i₂ i₁ i₃ = Γ i₁ i₂ i₃ := rfl

omit [Field F] in
@[simp, grind =] lemma slice3_apply {n : ℕ} (Γ : Tensor3 n F) (i₁ i₂ i₃ : Fin n) :
    slice3 Γ i₃ i₁ i₂ = Γ i₁ i₂ i₃ := rfl

/-- Definition 2.7: The $1$-st slice space $\mathrm{ss}_1(\Gamma) \le F^{n \times n}$ spanned by the
$1$-slices of $\Gamma$. -/
def sliceSpace1 {n : ℕ} (Γ : Tensor3 n F) : Submodule F (Matrix (Fin n) (Fin n) F) :=
  Submodule.span F (Set.range (slice1 Γ))

/-- Definition 2.7: The $2$-nd slice space $\mathrm{ss}_2(\Gamma) \le F^{n \times n}$ spanned by the
$2$-slices of $\Gamma$. -/
def sliceSpace2 {n : ℕ} (Γ : Tensor3 n F) : Submodule F (Matrix (Fin n) (Fin n) F) :=
  Submodule.span F (Set.range (slice2 Γ))

/-- Definition 2.7: The $3$-rd slice space $\mathrm{ss}_3(\Gamma) \le F^{n \times n}$ spanned by the
$3$-slices of $\Gamma$. -/
def sliceSpace3 {n : ℕ} (Γ : Tensor3 n F) : Submodule F (Matrix (Fin n) (Fin n) F) :=
  Submodule.span F (Set.range (slice3 Γ))

/-- Definition 2.8: The $1$-fibre $\Gamma[:, i_2, i_3] \in F^n$ of $\Gamma$ at $(i_2, i_3)$. -/
def fibre1 {n : ℕ} (Γ : Tensor3 n F) (p : Fin n × Fin n) : Fin n → F :=
  fun i₁ ↦ Γ i₁ p.1 p.2

/-- Definition 2.8: The $2$-fibre $\Gamma[i_1, :, i_3] \in F^n$ of $\Gamma$ at $(i_1, i_3)$. -/
def fibre2 {n : ℕ} (Γ : Tensor3 n F) (p : Fin n × Fin n) : Fin n → F :=
  fun i₂ ↦ Γ p.1 i₂ p.2

/-- Definition 2.8: The $3$-fibre $\Gamma[i_1, i_2, :] \in F^n$ of $\Gamma$ at $(i_1, i_2)$. -/
def fibre3 {n : ℕ} (Γ : Tensor3 n F) (p : Fin n × Fin n) : Fin n → F :=
  fun i₃ ↦ Γ p.1 p.2 i₃

omit [Field F] in
@[simp, grind =] lemma fibre1_apply {n : ℕ} (Γ : Tensor3 n F) (p : Fin n × Fin n) (i₁ : Fin n) :
    fibre1 Γ p i₁ = Γ i₁ p.1 p.2 := rfl

omit [Field F] in
@[simp, grind =] lemma fibre2_apply {n : ℕ} (Γ : Tensor3 n F) (p : Fin n × Fin n) (i₂ : Fin n) :
    fibre2 Γ p i₂ = Γ p.1 i₂ p.2 := rfl

omit [Field F] in
@[simp, grind =] lemma fibre3_apply {n : ℕ} (Γ : Tensor3 n F) (p : Fin n × Fin n) (i₃ : Fin n) :
    fibre3 Γ p i₃ = Γ p.1 p.2 i₃ := rfl

/-- Definition 2.8: The $1$-st fibre space $\mathrm{fs}_1(\Gamma) \le F^n$ spanned by all
$1$-fibres of $\Gamma$. -/
def fibreSpace1 {n : ℕ} (Γ : Tensor3 n F) : Submodule F (Fin n → F) :=
  Submodule.span F (Set.range (fibre1 Γ))

/-- Definition 2.8: The $2$-nd fibre space $\mathrm{fs}_2(\Gamma) \le F^n$ spanned by all
$2$-fibres of $\Gamma$. -/
def fibreSpace2 {n : ℕ} (Γ : Tensor3 n F) : Submodule F (Fin n → F) :=
  Submodule.span F (Set.range (fibre2 Γ))

/-- Definition 2.8: The $3$-rd fibre space $\mathrm{fs}_3(\Gamma) \le F^n$ spanned by all
$3$-fibres of $\Gamma$. -/
def fibreSpace3 {n : ℕ} (Γ : Tensor3 n F) : Submodule F (Fin n → F) :=
  Submodule.span F (Set.range (fibre3 Γ))

lemma sliceSpace1_def {n : ℕ} (Γ : Tensor3 n F) :
    sliceSpace1 Γ = Submodule.span F (Set.range (slice1 Γ)) := rfl

lemma sliceSpace2_def {n : ℕ} (Γ : Tensor3 n F) :
    sliceSpace2 Γ = Submodule.span F (Set.range (slice2 Γ)) := rfl

lemma sliceSpace3_def {n : ℕ} (Γ : Tensor3 n F) :
    sliceSpace3 Γ = Submodule.span F (Set.range (slice3 Γ)) := rfl

lemma fibreSpace1_def {n : ℕ} (Γ : Tensor3 n F) :
    fibreSpace1 Γ = Submodule.span F (Set.range (fibre1 Γ)) := rfl

lemma fibreSpace2_def {n : ℕ} (Γ : Tensor3 n F) :
    fibreSpace2 Γ = Submodule.span F (Set.range (fibre2 Γ)) := rfl

lemma fibreSpace3_def {n : ℕ} (Γ : Tensor3 n F) :
    fibreSpace3 Γ = Submodule.span F (Set.range (fibre3 Γ)) := rfl

end TensorsSlicesFibres

end Papers.arxiv_2604_16105

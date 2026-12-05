module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ari Pomeranz, "Caged Retractions of
   Polymatroids", arXiv:2608.17130, https://arxiv.org/abs/2608.17130. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.MatroidHodge.LorentzianLogConcave
public import Papers.arxiv_2608_17130.GeneratingFunctions

import Mathlib.Data.Fin.VecNotation

/-!
# Lorentzian Generating Functions, Embedded Minors, and Section Retractions

This module formalizes Definition 6.1, Theorem 6.2, Corollary 6.3, and Examples 6.4 and 6.5 from
Section 6 of Ari Pomeranz, *Caged Retractions of Polymatroids* (`arXiv:2608.17130`):

1. **Lorentzian generating functions** (Definition 6.1): `IsLorentzianGenFun`, accessors, the
   Hessian-coefficient formula `scalarHessian_iterPDeriv_toMvPolynomial`, and the exact
   equivalence `isLorentzianGenFun_iff_def` with the paper's eigenvalue definition.
2. **Embedded minor preservation** (Theorem 6.2 & Corollary 6.3): deletion
   (`isLorentzianGenFun_gfDelete`), contraction (`isLorentzianGenFun_gfContract`), translation
   (`isLorentzianGenFun_gfTranslate`), and section retraction (`isLorentzianGenFun_gfRetract`)
   preserve the Lorentzian property.
3. **Examples 6.4 and 6.5**: exponential generating functions `expGenFunOne` of M-convex sets
   (`isLorentzianGenFun_expGenFun`, `gfRetract_expGenFunOne`) and the two-variable cubic example
   `example_lorentzian_sections` exhibiting distinct yet projectively equivalent section
   retractions.

## Main declarations

- `IsLorentzianGenFun`, `isLorentzianGenFun_def`, `isLorentzianGenFun_iff`,
  `scalarHessian_iterPDeriv_toMvPolynomial`, `isLorentzianGenFun_iff_def`.
- `isLorentzianGenFun_gfDelete`, `isLorentzianGenFun_gfContract`, `isLorentzianGenFun_gfTranslate`,
  `isLorentzianGenFun_gfRetract`.
- `expGenFunOne`, `isLorentzianGenFun_expGenFun`, `gfRetract_expGenFunOne`,
  `example_lorentzian_sections`.

## Source correspondence

In `Caged_Retraction.tex` (`arXiv:2608.17130`):
- `\label{def:lorentzian_poly}`: `IsLorentzianGenFun`, `scalarHessian_iterPDeriv_toMvPolynomial`,
  `isLorentzianGenFun_iff_def`.
- `\label{thm:embedded_minor_of_lorentzian_works}`: `isLorentzianGenFun_gfDelete`,
  `isLorentzianGenFun_gfContract`, `isLorentzianGenFun_gfTranslate`.
- `\label{cor:section_retraction_lorentzian}`: `isLorentzianGenFun_gfRetract`.
- Section 6, Examples 6.4 & 6.5: `expGenFunOne`, `isLorentzianGenFun_expGenFun`,
  `gfRetract_expGenFunOne`, `example_lorentzian_sections`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2608_17130

public section

open Set Function
open scoped BigOperators

/-! ### 1. Lorentzian Generating Functions and Hessian Characterization -/

section LorentzianDef

/-- A finite exponential generating function $f \in \mathcal{E}_{\mathbb{R}}(w)$ lies in
$L_n^r$ if it has M-convex support of rank $r$, nonnegative coefficients, and its polynomial
normalization `toMvPolynomial f` is Lorentzian of degree $r$. -/
def IsLorentzianGenFun {n : ℕ} (r : ℕ) (f : ExpGenFun n ℝ) : Prop :=
  IsMConvexGenFun f ∧ (∀ α, 0 ≤ f.coeff α) ∧ mConvexRank f.supp = r ∧
    (toMvPolynomial f).IsLorentzian r

lemma isLorentzianGenFun_def {n : ℕ} (r : ℕ) (f : ExpGenFun n ℝ) :
    IsLorentzianGenFun r f = (IsMConvexGenFun f ∧ (∀ α, 0 ≤ f.coeff α) ∧
      mConvexRank f.supp = r ∧ (toMvPolynomial f).IsLorentzian r) := by rfl

@[simp] theorem isLorentzianGenFun_iff {n : ℕ} {r : ℕ} {f : ExpGenFun n ℝ} :
    IsLorentzianGenFun r f ↔ IsMConvexGenFun f ∧ (∀ α, 0 ≤ f.coeff α) ∧
      mConvexRank f.supp = r ∧ (toMvPolynomial f).IsLorentzian r := Iff.rfl

namespace IsLorentzianGenFun

theorem isMConvexGenFun {n r : ℕ} {f : ExpGenFun n ℝ} (hf : IsLorentzianGenFun r f) :
    IsMConvexGenFun f := hf.1

theorem isMConvexSet {n r : ℕ} {f : ExpGenFun n ℝ} (hf : IsLorentzianGenFun r f) :
    IsMConvexSet f.supp := hf.1.isMConvexSet

theorem ne_zero {n r : ℕ} {f : ExpGenFun n ℝ} (hf : IsLorentzianGenFun r f) : f ≠ 0 :=
  hf.1.ne_zero

theorem coeff_nonneg {n r : ℕ} {f : ExpGenFun n ℝ} (hf : IsLorentzianGenFun r f)
    (α : Fin n → ℕ) : 0 ≤ f.coeff α := hf.2.1 α

theorem mConvexRank_eq {n r : ℕ} {f : ExpGenFun n ℝ} (hf : IsLorentzianGenFun r f) :
    mConvexRank f.supp = r := hf.2.2.1

theorem isLorentzian {n r : ℕ} {f : ExpGenFun n ℝ} (hf : IsLorentzianGenFun r f) :
    (toMvPolynomial f).IsLorentzian r := hf.2.2.2

theorem isHomogeneous {n r : ℕ} {f : ExpGenFun n ℝ} (hf : IsLorentzianGenFun r f) :
    (toMvPolynomial f).IsHomogeneous r := hf.isLorentzian.isHomogeneous

theorem smul_of_pos {n r : ℕ} {f : ExpGenFun n ℝ} (hf : IsLorentzianGenFun r f) {c : ℝ}
    (hc : 0 < c) : IsLorentzianGenFun r (c • f) := by
  have hsupp : (c • f).supp = f.supp := ExpGenFun.supp_smul_of_ne_zero hc.ne' f
  refine ⟨(isMConvexGenFun_iff).mpr (hsupp ▸ hf.isMConvexSet), fun α ↦ ?_,
    by rw [hsupp, hf.mConvexRank_eq], ?_⟩
  · rw [ExpGenFun.coeff_smul]
    exact mul_nonneg hc.le (hf.coeff_nonneg α)
  · rw [toMvPolynomial_smul]
    exact hf.isLorentzian.smul_of_nonneg hc.le

end IsLorentzianGenFun

/-- For a nonzero homogeneous generating function of degree `r ≤ 1` with nonnegative coefficients,
`IsLorentzianGenFun r f` holds automatically. -/
theorem isLorentzianGenFun_of_le_one {n r : ℕ} {f : ExpGenFun n ℝ} (hr : r ≤ 1) (hf0 : f ≠ 0)
    (hhom : (toMvPolynomial f).IsHomogeneous r) (hnn : ∀ α, 0 ≤ f.coeff α) :
    IsLorentzianGenFun r f := by
  have hM_mv : IsMConvex ((toMvPolynomial f).support : Set (Fin n →₀ ℕ)) :=
    isMConvex_degree_le_one hr fun m hm ↦ by
      rw [Finsupp.degree_apply]
      exact (hhom.degree_eq_sum_deg_support hm).symm
  have hne : f.supp.Nonempty := ExpGenFun.supp_nonempty_iff.mpr hf0
  have hMc : IsMConvexGenFun f := (isMConvex_support_toMvPolynomial_iff f).mp ⟨hM_mv, hne⟩
  have hrank : mConvexRank f.supp = r := by
    obtain ⟨α, hα⟩ := hne
    have hmem : finsuppEquivFin.symm α ∈ (toMvPolynomial f).support := by
      rw [support_toMvPolynomial, Finset.mem_image]
      rw [ExpGenFun.supp_def] at hα
      exact ⟨α, hα, rfl⟩
    have hdeg : (finsuppEquivFin.symm α).degree = r := by
      rw [Finsupp.degree_apply]
      exact (hhom.degree_eq_sum_deg_support hmem).symm
    rw [finsuppEquivFin_degree] at hdeg
    simpa [hMc.isMConvexSet.vecSize_eq_mConvexRank hα] using hdeg
  have hlor : (toMvPolynomial f).IsLorentzian r := by
    have hnn_mv : ∀ m : Fin n →₀ ℕ, 0 ≤ (toMvPolynomial f).coeff m := fun m ↦ by
      rw [coeff_toMvPolynomial]
      exact div_nonneg (hnn _) (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr with rfl | rfl
    · exact MvPolynomial.isLorentzian_zero_iff.mpr ⟨hhom, hnn_mv⟩
    · exact MvPolynomial.isLorentzian_one_iff.mpr ⟨hhom, hnn_mv⟩
  exact ⟨hMc, hnn, hrank, hlor⟩

/-- Entries of the scalar Hessian of `∂^β (toMvPolynomial f)` match coefficients of `f`:
`(scalarHessian (iterPDeriv β (toMvPolynomial f))) u v = f.coeff (β + e_u + e_v)`. -/
theorem scalarHessian_iterPDeriv_toMvPolynomial {n : ℕ} (f : ExpGenFun n ℝ) (β : Fin n → ℕ)
    (u v : Fin n) :
    MvPolynomial.scalarHessian
        (MvPolynomial.iterPDeriv (finsuppEquivFin.symm β) (toMvPolynomial f)) u v =
      f.coeff (β + Pi.single u 1 + Pi.single v 1) := by
  rw [MvPolynomial.scalarHessian_apply, MvPolynomial.constantCoeff_eq,
    ← toMvPolynomial_gfTranslate_neg, ← toMvPolynomial_gfTranslate_neg_single,
    ← toMvPolynomial_gfTranslate_neg_single, coeff_toMvPolynomial]
  have hprod : (∏ i : Fin n, (((0 : Fin n →₀ ℕ) i).factorial : ℝ)) = 1 := by simp
  have h0 : finsuppEquivFin (0 : Fin n →₀ ℕ) = 0 := map_zero _
  rw [hprod, div_one, h0, coeff_gfTranslate_neg_toIntVec, coeff_gfTranslate_neg_toIntVec,
    coeff_gfTranslate_neg_toIntVec]
  congr 1
  ext i
  simp only [zero_add, Pi.add_apply]
  ring

/-- The scalar Hessian of any iterated partial derivative of `toMvPolynomial f` over `ℝ` is
Hermitian. -/
theorem scalarHessian_iterPDeriv_isHermitian {n : ℕ} (f : ExpGenFun n ℝ) (β : Fin n → ℕ) :
    (MvPolynomial.scalarHessian
      (MvPolynomial.iterPDeriv (finsuppEquivFin.symm β) (toMvPolynomial f))).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact MvPolynomial.scalarHessian_isSymm _

/-- **Definition 6.1**: exact equivalence between `IsLorentzianGenFun r f` and the paper's
definition of $L_n^r$ (nonzero, homogeneous of degree $r$, nonnegative coefficients, and for
$r \ge 2$, M-convex support and at most one positive eigenvalue on every
$\mathrm{hess}(\partial^\beta f)$ with $\beta \in \Delta_n^{r-2}$). -/
theorem isLorentzianGenFun_iff_def {n r : ℕ} {f : ExpGenFun n ℝ} :
    IsLorentzianGenFun r f ↔
      f ≠ 0 ∧ (toMvPolynomial f).IsHomogeneous r ∧ (∀ α, 0 ≤ f.coeff α) ∧
        (2 ≤ r → IsMConvexGenFun f ∧
          ∀ β ∈ simplex n (r - 2),
            ∀ hH : (MvPolynomial.scalarHessian
              (MvPolynomial.iterPDeriv (finsuppEquivFin.symm β)
                (toMvPolynomial f))).IsHermitian,
              Fintype.card {i : Fin n // 0 < hH.eigenvalues i} ≤ 1) := by
  constructor
  · intro hf
    refine ⟨hf.ne_zero, hf.isHomogeneous, hf.coeff_nonneg, fun hr ↦ ⟨hf.isMConvexGenFun, ?_⟩⟩
    intro β hβ hH
    rw [Matrix.IsHermitian.card_pos_eigenvalues_iff_hasLorentzianSignature]
    refine hf.isLorentzian.hasLorentzianQuadDerivs.2.2 (finsuppEquivFin.symm β) ?_
    have hdeg : ((finsuppEquivFin.symm β).sum fun _ k ↦ k) = vecSize β := by
      have hd := finsuppEquivFin_degree (finsuppEquivFin.symm β)
      rw [Finsupp.degree_apply, finsuppEquivFin.apply_symm_apply] at hd
      exact hd
    rw [hdeg, mem_simplex_iff.mp hβ]
    omega
  · rintro ⟨hf0, hhom, hnn, hge2⟩
    by_cases hr : 2 ≤ r
    · obtain ⟨hMc, heig⟩ := hge2 hr
      have hrank : mConvexRank f.supp = r := by
        obtain ⟨α, hα⟩ := hMc.isMConvexSet.nonempty
        have hmem : finsuppEquivFin.symm α ∈ (toMvPolynomial f).support := by
          rw [support_toMvPolynomial, Finset.mem_image]
          rw [ExpGenFun.supp_def] at hα
          exact ⟨α, hα, rfl⟩
        have hdeg : (finsuppEquivFin.symm α).degree = r := by
          rw [Finsupp.degree_apply]
          exact (hhom.degree_eq_sum_deg_support hmem).symm
        rw [finsuppEquivFin_degree] at hdeg
        simpa [hMc.isMConvexSet.vecSize_eq_mConvexRank hα] using hdeg
      have hM_mv : IsMConvex ((toMvPolynomial f).support : Set (Fin n →₀ ℕ)) :=
        ((isMConvex_support_toMvPolynomial_iff f).mpr hMc).1
      have hquad : (toMvPolynomial f).HasLorentzianQuadDerivs r := by
        refine MvPolynomial.hasLorentzianQuadDerivs_iff.mpr ⟨hhom, fun m ↦ ?_, fun γ hγ ↦ ?_⟩
        · rw [coeff_toMvPolynomial]
          exact div_nonneg (hnn _) (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
        · have hβ : finsuppEquivFin γ ∈ simplex n (r - 2) := by
            rw [mem_simplex_iff, ← finsuppEquivFin_degree, Finsupp.degree_apply]
            change (γ.sum fun _ k ↦ k) = r - 2
            omega
          have heq : finsuppEquivFin.symm (finsuppEquivFin γ) = γ :=
            finsuppEquivFin.symm_apply_apply γ
          have hH := scalarHessian_iterPDeriv_isHermitian f (finsuppEquivFin γ)
          have hcard := heig (finsuppEquivFin γ) hβ hH
          have hsig := hH.card_pos_eigenvalues_iff_hasLorentzianSignature.mp hcard
          rwa [heq] at hsig
      exact ⟨hMc, hnn, hrank, MvPolynomial.isLorentzian_iff.mpr ⟨hquad, hM_mv⟩⟩
    · exact isLorentzianGenFun_of_le_one (by omega) hf0 hhom hnn

end LorentzianDef

/-! ### 2. Embedded Minors and Section Retractions Preserve Lorentzianity -/

section EmbeddedMinorPreservation

/-- **Theorem 6.2 (1) (Deletion)**: if $f \in L_n^r$ and $\nu$ is effectively coindependent in
$\mathrm{supp}(f)$, then $f \setminus \nu \in L_n^r$. -/
theorem isLorentzianGenFun_gfDelete {n r : ℕ} {f : ExpGenFun n ℝ} (hf : IsLorentzianGenFun r f)
    {ν : Fin n → ℕ} (hν : IsEffCoindep f.supp ν) :
    IsLorentzianGenFun r (gfDelete f ν) := by
  have hMc : IsMConvexGenFun (gfDelete f ν) := isMConvexGenFun_gfDelete hf.isMConvexGenFun hν
  have hnn : ∀ α, 0 ≤ (gfDelete f ν).coeff α := fun α ↦ by
    classical rw [coeff_gfDelete]; split_ifs
    · exact hf.coeff_nonneg α
    · exact le_rfl
  have hrank : mConvexRank (gfDelete f ν).supp = r := by
    obtain ⟨α, hα⟩ := hMc.isMConvexSet.nonempty
    have hα_f : α ∈ f.supp := by
      rw [supp_gfDelete, mem_deleteMConvex_iff] at hα
      exact hα.1
    rw [← hMc.isMConvexSet.vecSize_eq_mConvexRank hα,
      hf.isMConvexSet.vecSize_eq_mConvexRank hα_f, hf.mConvexRank_eq]
  have hlor : (toMvPolynomial (gfDelete f ν)).IsLorentzian r := by
    rw [toMvPolynomial_gfDelete_of_isEffCoindep hν]
    exact hf.isLorentzian.upperTrunc (maxVec f.supp - ν)
  exact ⟨hMc, hnn, hrank, hlor⟩

/-- **Theorem 6.2 (2) (Contraction)**: if $f \in L_n^r$ and $\mu$ is effectively independent in
$\mathrm{supp}(f)$, then $f / \mu \in L_n^{r - |\mu|}$. -/
theorem isLorentzianGenFun_gfContract {n r : ℕ} {f : ExpGenFun n ℝ} (hf : IsLorentzianGenFun r f)
    {μ : Fin n → ℕ} (hμ : IsEffIndep f.supp μ) :
    IsLorentzianGenFun (r - vecSize μ) (gfContract f μ) := by
  have hMc : IsMConvexGenFun (gfContract f μ) := isMConvexGenFun_gfContract hf.isMConvexGenFun hμ
  have hnn : ∀ β, 0 ≤ (gfContract f μ).coeff β := fun β ↦ by
    classical rw [coeff_gfContract]; split_ifs
    · exact hf.coeff_nonneg (β + μ)
    · exact le_rfl
  have hrank : mConvexRank (gfContract f μ).supp = r - vecSize μ := by
    obtain ⟨β, hβ⟩ := hMc.isMConvexSet.nonempty
    rw [← hMc.isMConvexSet.vecSize_eq_mConvexRank hβ]
    rw [supp_gfContract, mem_contractMConvex_iff] at hβ
    obtain ⟨α, hα_f, hμα, rfl⟩ := hβ
    have hle : μ ≤ α := fun i ↦ (Nat.le_add_right _ _).trans (hμα i)
    have hsum : (α - μ) + μ = α := funext fun i ↦ Nat.sub_add_cancel (hle i)
    have hsize := congrArg vecSize hsum
    rw [vecSize_add, hf.isMConvexSet.vecSize_eq_mConvexRank hα_f, hf.mConvexRank_eq] at hsize
    omega
  have hlor : (toMvPolynomial (gfContract f μ)).IsLorentzian (r - vecSize μ) := by
    rw [toMvPolynomial_gfContract]
    have hlt := hf.isLorentzian.lowerTrunc (finsuppEquivFin.symm (minVec f.supp + μ))
    have hpd := hlt.iterPDeriv (finsuppEquivFin.symm μ)
    have hdeg : ((finsuppEquivFin.symm μ).sum fun _ k ↦ k) = vecSize μ := by
      have hd := finsuppEquivFin_degree (finsuppEquivFin.symm μ)
      rw [Finsupp.degree_apply, finsuppEquivFin.apply_symm_apply] at hd
      exact hd
    rwa [hdeg] at hpd
  exact ⟨hMc, hnn, hrank, hlor⟩

/-- **Theorem 6.2 (3) (Translation)**: if $f \in L_n^r$ and $\tau \ge -\delta_{\mathrm{supp}(f)}^-$
is a valid translation, then $T_\tau f \in L_n^{r + \sum_i \tau_i}$. -/
theorem isLorentzianGenFun_gfTranslate {n r : ℕ} {f : ExpGenFun n ℝ}
    (hf : IsLorentzianGenFun r f) {τ : Fin n → ℤ} (hτ : IsValidTrans f.supp τ) :
    IsLorentzianGenFun ((r : ℤ) + ∑ i : Fin n, τ i).toNat (gfTranslate f τ) := by
  have hMc : IsMConvexGenFun (gfTranslate f τ) := isMConvexGenFun_gfTranslate hf.isMConvexGenFun hτ
  have hnn : ∀ β, 0 ≤ (gfTranslate f τ).coeff β := fun β ↦ by
    classical rw [coeff_gfTranslate]; split_ifs
    · exact hf.coeff_nonneg _
    · exact le_rfl
  let τpos : Fin n → ℕ := fun i ↦ (τ i).toNat
  let τneg : Fin n → ℕ := fun i ↦ (-τ i).toNat
  have hsplit : ∀ i : Fin n, τ i = (τpos i : ℤ) - (τneg i : ℤ) := fun i ↦ by
    dsimp [τpos, τneg]
    omega
  have hτ_split : -toIntVec τneg + toIntVec τpos = τ := funext fun i ↦ by
    simp only [Pi.add_apply, Pi.neg_apply, toIntVec_apply]
    have := hsplit i
    omega
  have hneg_le : τneg ≤ minVec f.supp := fun i ↦ by
    have hi := (isValidTrans_def f.supp τ).mp hτ i
    dsimp [τneg]
    omega
  have hval_neg : IsValidTrans f.supp (-toIntVec τneg) := (isValidTrans_def _ _).mpr fun i ↦ by
    simp only [Pi.neg_apply, toIntVec_apply]
    exact Int.neg_le_neg (Int.ofNat_le.mpr (hneg_le i))
  have hgf_eq : gfTranslate f τ = gfTranslate (gfTranslate f (-toIntVec τneg)) (toIntVec τpos) := by
    rw [gfTranslate_gfTranslate hval_neg, hτ_split]
  have hτneg_le_r : vecSize τneg ≤ r := by
    obtain ⟨α, hα⟩ := hf.isMConvexSet.nonempty
    have hle : τneg ≤ α := hneg_le.trans (minVec_le hf.isMConvexSet hα)
    simpa [hf.isMConvexSet.vecSize_eq_mConvexRank hα, hf.mConvexRank_eq] using vecSize_mono hle
  have hsum_τ : (∑ i : Fin n, τ i) = (vecSize τpos : ℤ) - (vecSize τneg : ℤ) := by
    calc ∑ i : Fin n, τ i
        = ∑ i : Fin n, ((τpos i : ℤ) - (τneg i : ℤ)) :=
          Finset.sum_congr rfl fun i _ ↦ hsplit i
      _ = (∑ i : Fin n, (τpos i : ℤ)) - ∑ i : Fin n, (τneg i : ℤ) :=
          Finset.sum_sub_distrib _ _
      _ = (vecSize τpos : ℤ) - (vecSize τneg : ℤ) := by
          simp [vecSize_def]
  have hdeg_eq : (r - vecSize τneg) + vecSize τpos = ((r : ℤ) + ∑ i : Fin n, τ i).toNat := by
    rw [hsum_τ]
    omega
  have hrank : mConvexRank (gfTranslate f τ).supp = ((r : ℤ) + ∑ i : Fin n, τ i).toNat := by
    obtain ⟨α, hα⟩ := hf.isMConvexSet.nonempty
    let β : Fin n → ℕ := fun i ↦ ((α i : ℤ) + τ i).toNat
    have hα_min : minVec f.supp ≤ α := minVec_le hf.isMConvexSet hα
    have hβ_int : ∀ i : Fin n, (β i : ℤ) = (α i : ℤ) + τ i := fun i ↦ by
      have h1 : (minVec f.supp i : ℤ) ≤ (α i : ℤ) := Int.ofNat_le.mpr (hα_min i)
      have h2 := (isValidTrans_def f.supp τ).mp hτ i
      exact Int.toNat_of_nonneg (by omega)
    have hβ_mem : β ∈ (gfTranslate f τ).supp := by
      rw [supp_gfTranslate, mem_translateMConvex_iff]
      exact ⟨α, hα, hβ_int⟩
    rw [← hMc.isMConvexSet.vecSize_eq_mConvexRank hβ_mem]
    have hvec : (vecSize β : ℤ) = (vecSize α : ℤ) + ∑ i : Fin n, τ i := by
      simp only [vecSize_def, Nat.cast_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ hβ_int i
    rw [hf.isMConvexSet.vecSize_eq_mConvexRank hα, hf.mConvexRank_eq] at hvec
    rw [← hvec, Int.toNat_natCast]
  have hlor : (toMvPolynomial (gfTranslate f τ)).IsLorentzian
      ((r : ℤ) + ∑ i : Fin n, τ i).toNat := by
    rw [hgf_eq, toMvPolynomial_gfTranslate_nonneg, toMvPolynomial_gfTranslate_neg]
    have hpd := hf.isLorentzian.iterPDeriv (finsuppEquivFin.symm τneg)
    have hpd_deg : ((finsuppEquivFin.symm τneg).sum fun _ k ↦ k) = vecSize τneg := by
      have hd := finsuppEquivFin_degree (finsuppEquivFin.symm τneg)
      rw [Finsupp.degree_apply, finsuppEquivFin.apply_symm_apply] at hd
      exact hd
    rw [hpd_deg] at hpd
    have hint := hpd.iterInteg (finsuppEquivFin.symm τpos)
    have hpos_deg : (finsuppEquivFin.symm τpos).degree = vecSize τpos := by
      simpa using finsuppEquivFin_degree (finsuppEquivFin.symm τpos)
    rwa [hpos_deg, hdeg_eq] at hint
  exact ⟨hMc, hnn, hrank, hlor⟩

/-- **Corollary 6.3 (Section Retractions Preserve Lorentzianity)**: for $f \in L_n^r$ and any
section vector $\tau$ of $\mathrm{proj}_\kappa \colon \mathrm{supp}(f)^{\max_\kappa} \to
\mathrm{Ret}_\kappa(\mathrm{supp}(f))$, the retraction $\mathrm{Ret}_\kappa^\tau(f)$ is
Lorentzian of degree $\mathrm{rank}(\mathrm{Ret}_\kappa(\mathrm{supp}(f)))$. -/
theorem isLorentzianGenFun_gfRetract {n r : ℕ} {f : ExpGenFun n ℝ} (hf : IsLorentzianGenFun r f)
    {κ τ : Fin n → ℕ} (hτ : IsSectionVector κ f.supp τ) :
    IsLorentzianGenFun (mConvexRank (retract κ f.supp)) (gfRetract κ τ f) := by
  obtain ⟨hco, hval, hdesc⟩ := gfRetract_eq_gfTranslate_gfDelete hf.isMConvexGenFun hτ
  have hdel := isLorentzianGenFun_gfDelete hf hco
  have hval' : IsValidTrans (gfDelete f (maxVec f.supp - (κ ⊓ maxVec f.supp) - τ)).supp
      (-toIntVec τ) := by
    rwa [supp_gfDelete]
  have htr := isLorentzianGenFun_gfTranslate hdel hval'
  rw [← hdesc] at htr
  have hsec : ∀ x ∈ retract κ f.supp, x + τ ∈ f.supp := fun x hx ↦
    kmax_subset κ f.supp (mem_kmax_add_of_isSectionVector hf.isMConvexSet hτ hx).1
  have hsupp : (gfRetract κ τ f).supp = retract κ f.supp := supp_gfRetract hsec
  have hrank : ((r : ℤ) + ∑ i : Fin n, (-toIntVec τ) i).toNat = mConvexRank (retract κ f.supp) := by
    rw [← hsupp, htr.mConvexRank_eq]
  rwa [hrank] at htr

end EmbeddedMinorPreservation

/-! ### 3. Exponential Generating Functions and Examples 6.4 & 6.5 -/

section Examples

/-- The exponential generating function $\sum_{\alpha \in J} \frac{w^\alpha}{\alpha!}$ of an
M-convex set $J$. -/
noncomputable def expGenFunOne {n : ℕ} (J : Set (Fin n → ℕ)) (hJ : IsMConvexSet J) :
    ExpGenFun n ℝ :=
  ExpGenFun.ofSupportMap J hJ.finite (fun _ ↦ (1 : ℝ))

lemma expGenFunOne_def {n : ℕ} (J : Set (Fin n → ℕ)) (hJ : IsMConvexSet J) :
    expGenFunOne J hJ = ExpGenFun.ofSupportMap J hJ.finite (fun _ ↦ (1 : ℝ)) := by rfl

@[simp] theorem coeff_expGenFunOne {n : ℕ} (J : Set (Fin n → ℕ)) (hJ : IsMConvexSet J)
    (α : Fin n → ℕ) [Decidable (α ∈ J)] :
    (expGenFunOne J hJ).coeff α = if α ∈ J then 1 else 0 :=
  ExpGenFun.coeff_ofSupportMap J hJ.finite (fun _ ↦ (1 : ℝ)) α

theorem coeff_expGenFunOne_of_mem {n : ℕ} {J : Set (Fin n → ℕ)} (hJ : IsMConvexSet J)
    {α : Fin n → ℕ} (hα : α ∈ J) : (expGenFunOne J hJ).coeff α = 1 :=
  ExpGenFun.coeff_ofSupportMap_of_mem hJ.finite (fun _ ↦ (1 : ℝ)) hα

theorem coeff_expGenFunOne_of_notMem {n : ℕ} {J : Set (Fin n → ℕ)} (hJ : IsMConvexSet J)
    {α : Fin n → ℕ} (hα : α ∉ J) : (expGenFunOne J hJ).coeff α = 0 :=
  ExpGenFun.coeff_ofSupportMap_of_notMem hJ.finite (fun _ ↦ (1 : ℝ)) hα

@[simp] theorem supp_expGenFunOne {n : ℕ} (J : Set (Fin n → ℕ)) (hJ : IsMConvexSet J) :
    (expGenFunOne J hJ).supp = J :=
  ExpGenFun.supp_ofSupportMap_eq hJ.finite (fun _ ↦ (1 : ℝ)) fun _ _ ↦ one_ne_zero

/-- Polynomial bridge identifying `toMvPolynomial (expGenFunOne J hJ)` with
`MvPolynomial.expGenPoly`. -/
theorem toMvPolynomial_expGenFunOne {n : ℕ} (J : Set (Fin n → ℕ)) (hJ : IsMConvexSet J) :
    toMvPolynomial (expGenFunOne J hJ) =
      MvPolynomial.expGenPoly (K := ℝ) (hJ.finite.toFinset.image finsuppEquivFin.symm) := by
  classical
  ext m
  rw [coeff_toMvPolynomial, MvPolynomial.coeff_expGenPoly, coeff_expGenFunOne]
  have hm_iff : m ∈ hJ.finite.toFinset.image finsuppEquivFin.symm ↔ finsuppEquivFin m ∈ J := by
    simp only [Finset.mem_image, Set.Finite.mem_toFinset]
    exact ⟨fun ⟨α, hα, hαm⟩ ↦ by simpa [← hαm] using hα,
      fun h ↦ ⟨finsuppEquivFin m, h, finsuppEquivFin.symm_apply_apply m⟩⟩
  by_cases hm : finsuppEquivFin m ∈ J
  · have hm' : m ∈ hJ.finite.toFinset.image finsuppEquivFin.symm := hm_iff.mpr hm
    rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot hm).elim,
      ite_eq_left_iff.mpr fun hnot ↦ (hnot hm').elim, one_div, Finsupp.prod]
    congr 1
    exact (Finset.prod_subset (Finset.subset_univ m.support) fun i _ hi ↦ by
      simp [Finsupp.notMem_support_iff.mp hi]).symm
  · have hm' : m ∉ hJ.finite.toFinset.image finsuppEquivFin.symm := fun h ↦ hm (hm_iff.mp h)
    rw [ite_eq_right_iff.mpr fun hpos ↦ (hm hpos).elim,
      ite_eq_right_iff.mpr fun hpos ↦ (hm' hpos).elim, zero_div]

/-- **Example 6.4 (1)**: for any M-convex set $J$, its exponential generating polynomial
$\sum_{\alpha \in J} \frac{w^\alpha}{\alpha!}$ is Lorentzian of rank `mConvexRank J`. -/
theorem isLorentzianGenFun_expGenFun {n : ℕ} {J : Set (Fin n → ℕ)} (hJ : IsMConvexSet J) :
    IsLorentzianGenFun (mConvexRank J) (expGenFunOne J hJ) := by
  have hMc : IsMConvexGenFun (expGenFunOne J hJ) := by
    rw [isMConvexGenFun_iff, supp_expGenFunOne]; exact hJ
  have hnn : ∀ α, 0 ≤ (expGenFunOne J hJ).coeff α := fun α ↦ by
    classical rw [coeff_expGenFunOne]; split_ifs <;> norm_num
  have hrank : mConvexRank (expGenFunOne J hJ).supp = mConvexRank J := by
    rw [supp_expGenFunOne]
  have hlor : (toMvPolynomial (expGenFunOne J hJ)).IsLorentzian (mConvexRank J) := by
    rw [toMvPolynomial_expGenFunOne]
    refine MvPolynomial.isLorentzian_expGenPoly (K := ℝ) ?_ ?_
    · rw [Finset.coe_image, Set.Finite.coe_toFinset]
      have himg : finsuppEquivFin.symm '' J = Finsupp.equivFunOnFinite.symm '' J := by
        rw [finsuppEquivFin_def]; rfl
      rw [himg]
      exact (isMConvexSet_iff_isMConvex.mp hJ).2
    · intro m hm
      rw [Finset.mem_image] at hm
      obtain ⟨α, hα, rfl⟩ := hm
      rw [finsuppEquivFin_degree, finsuppEquivFin.apply_symm_apply]
      exact hJ.vecSize_eq_mConvexRank (hJ.finite.mem_toFinset.mp hα)
  exact ⟨hMc, hnn, hrank, hlor⟩

/-- **Example 6.4 (2)**: every section retraction of `expGenFunOne J hJ` equals
`expGenFunOne (retract κ J) (isMConvexSet_retract hJ κ)`. -/
theorem gfRetract_expGenFunOne {n : ℕ} {J : Set (Fin n → ℕ)} (hJ : IsMConvexSet J)
    (κ : Fin n → ℕ) {τ : Fin n → ℕ} (hτ : IsSectionVector κ J τ) :
    gfRetract κ τ (expGenFunOne J hJ) = expGenFunOne (retract κ J) (isMConvexSet_retract hJ κ) := by
  ext x
  by_cases hx : x ∈ retract κ J
  · have hmem : x + τ ∈ J := kmax_subset κ J (mem_kmax_add_of_isSectionVector hJ hτ hx).1
    rw [coeff_gfRetract_of_mem κ τ (by simpa [supp_expGenFunOne] using hx),
      coeff_expGenFunOne_of_mem hJ hmem,
      coeff_expGenFunOne_of_mem (isMConvexSet_retract hJ κ) hx]
  · rw [coeff_gfRetract_of_notMem κ τ (by simpa [supp_expGenFunOne] using hx),
      coeff_expGenFunOne_of_notMem (isMConvexSet_retract hJ κ) hx]

/-- **Example 6.5**: for
$f(x, y) = \frac{6}{3!} x^3 + \frac{4}{2!1!} x^2 y + \frac{2}{1!2!} x y^2$ and cage
$\kappa = (1, 1)$, we have $f \in L_2^3$, $\mathrm{Ret}_\kappa(\mathrm{supp}(f)) = \{(1, 1)\}$,
section retractions $\mathrm{Ret}_\kappa^{(1,0)}(f) = 4xy$ and
$\mathrm{Ret}_\kappa^{(0,1)}(f) = 2xy$ which are distinct degree-$2$ Lorentzian polynomials,
and yet projectively equivalent. -/
theorem example_lorentzian_sections :
    let J : Set (Fin 2 → ℕ) := {![3, 0], ![2, 1], ![1, 2]}
    let c : (Fin 2 → ℕ) → ℝ := fun α ↦ if α = ![3, 0] then 6 else if α = ![2, 1] then 4 else 2
    let f : ExpGenFun 2 ℝ :=
      ExpGenFun.ofSupportMap J
        (Set.Finite.insert _ (Set.Finite.insert _ (Set.finite_singleton _))) c
    IsLorentzianGenFun 3 f ∧
      retract ![1, 1] f.supp = {![1, 1]} ∧
      toMvPolynomial (gfRetract ![1, 1] ![1, 0] f) = 4 * MvPolynomial.X 0 * MvPolynomial.X 1 ∧
      toMvPolynomial (gfRetract ![1, 1] ![0, 1] f) = 2 * MvPolynomial.X 0 * MvPolynomial.X 1 ∧
      IsLorentzianGenFun 2 (gfRetract ![1, 1] ![1, 0] f) ∧
      IsLorentzianGenFun 2 (gfRetract ![1, 1] ![0, 1] f) ∧
      gfRetract ![1, 1] ![1, 0] f ≠ gfRetract ![1, 1] ![0, 1] f ∧
      ProjEquiv (gfRetract ![1, 1] ![1, 0] f) (gfRetract ![1, 1] ![0, 1] f) := by
  intro J c f
  have hJfin : J.Finite := Set.Finite.insert _ (Set.Finite.insert _ (Set.finite_singleton _))
  have hsupp : f.supp = J := ExpGenFun.supp_ofSupportMap_eq hJfin c fun α hα ↦ by
    rcases hα with rfl | rfl | rfl <;> norm_num [c]
  have hJ : IsMConvexSet J := by
    rw [isMConvexSet_iff_weakExchange]
    refine ⟨⟨![3, 0], by simp [J]⟩, (weakExchangeAxiom_def _).mpr ?_⟩
    rintro α (rfl | rfl | rfl) β (rfl | rfl | rfl) i hi <;> fin_cases i <;> simp at hi
    · exact ⟨0, by decide, Or.inr (Or.inl (funext fun k ↦ by fin_cases k <;> simp))⟩
    · exact ⟨0, by decide, Or.inr (Or.inl (funext fun k ↦ by fin_cases k <;> simp))⟩
    · exact ⟨1, by decide, Or.inl (funext fun k ↦ by fin_cases k <;> simp)⟩
    · exact ⟨0, by decide, Or.inr (Or.inr (funext fun k ↦ by fin_cases k <;> simp))⟩
    · exact ⟨1, by decide, Or.inr (Or.inl (funext fun k ↦ by fin_cases k <;> simp))⟩
    · exact ⟨1, by decide, Or.inr (Or.inl (funext fun k ↦ by fin_cases k <;> simp))⟩
  have hhom : (toMvPolynomial f).IsHomogeneous 3 :=
    isHomogeneous_toMvPolynomial_of_supp_subset_simplex f fun α hα ↦ by
      rw [hsupp] at hα
      rcases hα with rfl | rfl | rfl <;> simp [vecSize_def, Fin.sum_univ_two]
  have hnn : ∀ α, 0 ≤ f.coeff α := fun α ↦ by
    classical rw [ExpGenFun.coeff_ofSupportMap]
    split_ifs
    · dsimp [c]; split_ifs <;> norm_num
    · exact le_rfl
  have hf_lor : IsLorentzianGenFun 3 f := by
    refine isLorentzianGenFun_iff_def.mpr ⟨?_, hhom, hnn, fun _ ↦ ⟨?_, fun β hβ hH ↦ ?_⟩⟩
    · exact ExpGenFun.supp_nonempty_iff.mp (by rw [hsupp]; exact ⟨![3, 0], by simp [J]⟩)
    · exact (isMConvexGenFun_iff).mpr (hsupp ▸ hJ)
    · rw [Matrix.IsHermitian.card_pos_eigenvalues_iff_hasLorentzianSignature]
      have hsum : β 0 + β 1 = 1 := by simpa [vecSize_def, Fin.sum_univ_two] using hβ
      have hc30 : f.coeff ![3, 0] = 6 := by
        rw [ExpGenFun.coeff_ofSupportMap_of_mem hJfin c (by simp [J])]; simp [c]
      have hc21 : f.coeff ![2, 1] = 4 := by
        rw [ExpGenFun.coeff_ofSupportMap_of_mem hJfin c (by simp [J])]
        have hne : ![2, 1] ≠ ![3, 0] := fun h ↦ by have := congrFun h 0; norm_num at this
        simp [c, hne]
      have hc12 : f.coeff ![1, 2] = 2 := by
        rw [ExpGenFun.coeff_ofSupportMap_of_mem hJfin c (by simp [J])]
        have hne1 : ![1, 2] ≠ ![3, 0] := fun h ↦ by have := congrFun h 0; norm_num at this
        have hne2 : ![1, 2] ≠ ![2, 1] := fun h ↦ by have := congrFun h 0; norm_num at this
        simp [c, hne1, hne2]
      have hc03 : f.coeff ![0, 3] = 0 :=
        ExpGenFun.coeff_ofSupportMap_of_notMem hJfin c fun h ↦ by
          rcases h with h0 | h1 | h2 <;> [have := congrFun h0 0; have := congrFun h1 0;
            have := congrFun h2 0] <;> norm_num at this
      have hβ_cases : β = ![1, 0] ∨ β = ![0, 1] := by
        have h01 : (β 0 = 1 ∧ β 1 = 0) ∨ (β 0 = 0 ∧ β 1 = 1) := by omega
        rcases h01 with ⟨h0, h1⟩ | ⟨h0, h1⟩
        · left; ext k; fin_cases k <;> simp [h0, h1]
        · right; ext k; fin_cases k <;> simp [h0, h1]
      rcases hβ_cases with rfl | rfl
      · have hmat : MvPolynomial.scalarHessian (MvPolynomial.iterPDeriv
            (finsuppEquivFin.symm ![1, 0]) (toMvPolynomial f)) =
            Matrix.of ![![(6 : ℝ), 4], ![4, 2]] := by
          ext u v
          rw [scalarHessian_iterPDeriv_toMvPolynomial]
          fin_cases u <;> fin_cases v <;> dsimp
          · rw [show ![1, 0] + Pi.single (0 : Fin 2) 1 + Pi.single (0 : Fin 2) 1 = ![3, 0] from
              funext fun k ↦ by fin_cases k <;> simp [Matrix.vecHead, Matrix.vecTail], hc30]
          · rw [show ![1, 0] + Pi.single (0 : Fin 2) 1 + Pi.single (1 : Fin 2) 1 = ![2, 1] from
              funext fun k ↦ by fin_cases k <;> simp [Matrix.vecHead, Matrix.vecTail], hc21]
          · rw [show ![1, 0] + Pi.single (1 : Fin 2) 1 + Pi.single (0 : Fin 2) 1 = ![2, 1] from
              funext fun k ↦ by fin_cases k <;> simp [Matrix.vecHead, Matrix.vecTail], hc21]
          · rw [show ![1, 0] + Pi.single (1 : Fin 2) 1 + Pi.single (1 : Fin 2) 1 = ![1, 2] from
              funext fun k ↦ by fin_cases k <;> simp [Matrix.vecHead, Matrix.vecTail], hc12]
        rw [hmat]
        exact (Matrix.hasLorentzianSignature_fin2_iff (by norm_num) (by norm_num)).mpr
          (by norm_num)
      · have hmat : MvPolynomial.scalarHessian (MvPolynomial.iterPDeriv
            (finsuppEquivFin.symm ![0, 1]) (toMvPolynomial f)) =
            Matrix.of ![![(4 : ℝ), 2], ![2, 0]] := by
          ext u v
          rw [scalarHessian_iterPDeriv_toMvPolynomial]
          fin_cases u <;> fin_cases v <;> dsimp
          · rw [show ![0, 1] + Pi.single (0 : Fin 2) 1 + Pi.single (0 : Fin 2) 1 = ![2, 1] from
              funext fun k ↦ by fin_cases k <;> simp [Matrix.vecHead, Matrix.vecTail], hc21]
          · rw [show ![0, 1] + Pi.single (0 : Fin 2) 1 + Pi.single (1 : Fin 2) 1 = ![1, 2] from
              funext fun k ↦ by fin_cases k <;> simp [Matrix.vecHead, Matrix.vecTail], hc12]
          · rw [show ![0, 1] + Pi.single (1 : Fin 2) 1 + Pi.single (0 : Fin 2) 1 = ![1, 2] from
              funext fun k ↦ by fin_cases k <;> simp [Matrix.vecHead, Matrix.vecTail], hc12]
          · rw [show ![0, 1] + Pi.single (1 : Fin 2) 1 + Pi.single (1 : Fin 2) 1 = ![0, 3] from
              funext fun k ↦ by fin_cases k <;> simp [Matrix.vecHead, Matrix.vecTail], hc03]
        rw [hmat]
        exact (Matrix.hasLorentzianSignature_fin2_iff (by norm_num) (by norm_num)).mpr
          (by norm_num)
  have hret : retract ![1, 1] J = {![1, 1]} := by
    have hproj : kprojSet ![1, 1] J = {![1, 0], ![1, 1]} := by
      ext x; simp only [mem_kprojSet_iff, J, mem_insert_iff, mem_singleton_iff]
      constructor
      · rintro ⟨α, rfl | rfl | rfl, rfl⟩
        · left; ext k; fin_cases k <;> simp
        · right; ext k; fin_cases k <;> simp
        · right; ext k; fin_cases k <;> simp
      · rintro (rfl | rfl)
        · refine ⟨![3, 0], Or.inl rfl, ?_⟩; ext k; fin_cases k <;> simp
        · refine ⟨![2, 1], Or.inr (Or.inl rfl), ?_⟩; ext k; fin_cases k <;> simp
    ext x; rw [mem_retract_iff, hproj, mem_singleton_iff]
    constructor
    · rintro ⟨(rfl | rfl), hmax⟩
      · have hge := hmax (Or.inr rfl) (fun k ↦ by fin_cases k <;> decide) 1; simp at hge
      · rfl
    · rintro rfl
      refine ⟨Or.inr rfl, ?_⟩
      rintro y (rfl | rfl) hy
      · intro k; fin_cases k <;> decide
      · exact le_rfl
  have hret_f : retract ![1, 1] f.supp = {![1, 1]} := by rw [hsupp, hret]
  have h11 : ![1, 1] ∈ retract ![1, 1] f.supp := by rw [hret_f]; simp
  have hc1 : (gfRetract ![1, 1] ![1, 0] f).coeff ![1, 1] = 4 := by
    rw [coeff_gfRetract_of_mem ![1, 1] ![1, 0] h11,
      show ![1, 1] + ![1, 0] = ![2, 1] from funext fun k ↦ by fin_cases k <;> decide,
      ExpGenFun.coeff_ofSupportMap_of_mem hJfin c (by simp [J])]
    have hneq : ![2, 1] ≠ ![3, 0] := fun h ↦ by have := congrFun h 0; norm_num at this
    simp [c, hneq]
  have hc2 : (gfRetract ![1, 1] ![0, 1] f).coeff ![1, 1] = 2 := by
    rw [coeff_gfRetract_of_mem ![1, 1] ![0, 1] h11,
      show ![1, 1] + ![0, 1] = ![1, 2] from funext fun k ↦ by fin_cases k <;> decide,
      ExpGenFun.coeff_ofSupportMap_of_mem hJfin c (by simp [J])]
    have hneq1 : ![1, 2] ≠ ![3, 0] := fun h ↦ by have := congrFun h 0; norm_num at this
    have hneq2 : ![1, 2] ≠ ![2, 1] := fun h ↦ by have := congrFun h 0; norm_num at this
    simp [c, hneq1, hneq2]
  have hX01 : (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) =
      MvPolynomial.monomial (finsuppEquivFin.symm ![1, 1]) 1 := by
    rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
      show Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1 =
        finsuppEquivFin.symm ![1, 1] from Finsupp.ext fun k ↦ by fin_cases k <;> simp]
  have hmv1 : toMvPolynomial (gfRetract ![1, 1] ![1, 0] f) =
      4 * MvPolynomial.X 0 * MvPolynomial.X 1 := by
    ext m
    rw [coeff_toMvPolynomial, mul_assoc,
      show (4 : MvPolynomial (Fin 2) ℝ) = MvPolynomial.C 4 from by norm_cast,
      MvPolynomial.coeff_C_mul, hX01, MvPolynomial.coeff_monomial]
    by_cases hm : finsuppEquivFin m = ![1, 1]
    · have hm_sym : finsuppEquivFin.symm ![1, 1] = m := by
        rw [← hm, finsuppEquivFin.symm_apply_apply]
      have hfac : (∏ i : Fin 2, ((m i).factorial : ℝ)) = 1 := by
        have hm0 : m 0 = 1 := by simpa using congrFun hm 0
        have hm1 : m 1 = 1 := by simpa using congrFun hm 1
        simp [Fin.prod_univ_two, hm0, hm1]
      rw [hm, hc1, hfac, div_one, ite_eq_left_iff.mpr fun hnot ↦ (hnot hm_sym).elim, mul_one]
    · have hnot : finsuppEquivFin m ∉ retract ![1, 1] f.supp := by
        rw [hret_f, mem_singleton_iff]; exact hm
      have hm_sym : finsuppEquivFin.symm ![1, 1] ≠ m := fun h ↦ hm (by rw [← h]; simp)
      rw [coeff_gfRetract_of_notMem ![1, 1] ![1, 0] hnot, zero_div,
        ite_eq_right_iff.mpr fun hpos ↦ (hm_sym hpos).elim, mul_zero]
  have hmv2 : toMvPolynomial (gfRetract ![1, 1] ![0, 1] f) =
      2 * MvPolynomial.X 0 * MvPolynomial.X 1 := by
    ext m
    rw [coeff_toMvPolynomial, mul_assoc,
      show (2 : MvPolynomial (Fin 2) ℝ) = MvPolynomial.C 2 from by norm_cast,
      MvPolynomial.coeff_C_mul, hX01, MvPolynomial.coeff_monomial]
    by_cases hm : finsuppEquivFin m = ![1, 1]
    · have hm_sym : finsuppEquivFin.symm ![1, 1] = m := by
        rw [← hm, finsuppEquivFin.symm_apply_apply]
      have hfac : (∏ i : Fin 2, ((m i).factorial : ℝ)) = 1 := by
        have hm0 : m 0 = 1 := by simpa using congrFun hm 0
        have hm1 : m 1 = 1 := by simpa using congrFun hm 1
        simp [Fin.prod_univ_two, hm0, hm1]
      rw [hm, hc2, hfac, div_one, ite_eq_left_iff.mpr fun hnot ↦ (hnot hm_sym).elim, mul_one]
    · have hnot : finsuppEquivFin m ∉ retract ![1, 1] f.supp := by
        rw [hret_f, mem_singleton_iff]; exact hm
      have hm_sym : finsuppEquivFin.symm ![1, 1] ≠ m := fun h ↦ hm (by rw [← h]; simp)
      rw [coeff_gfRetract_of_notMem ![1, 1] ![0, 1] hnot, zero_div,
        ite_eq_right_iff.mpr fun hpos ↦ (hm_sym hpos).elim, mul_zero]
  have hsec1 : IsSectionVector ![1, 1] f.supp ![1, 0] := by
    refine (isSectionVector_def _ _ _).mpr ⟨![2, 1], mem_kmax_iff.mpr ⟨?_, ?_⟩, ?_⟩
    · rw [hsupp]; simp [J]
    · rw [show kproj ![1, 1] ![2, 1] = ![1, 1] from
        funext fun k ↦ by fin_cases k <;> simp [kproj_apply]]
      exact mem_retract_iff.mp h11
    · ext k; fin_cases k <;> simp [kproj_apply]
  have hsec2 : IsSectionVector ![1, 1] f.supp ![0, 1] := by
    refine (isSectionVector_def _ _ _).mpr ⟨![1, 2], mem_kmax_iff.mpr ⟨?_, ?_⟩, ?_⟩
    · rw [hsupp]; simp [J]
    · rw [show kproj ![1, 1] ![1, 2] = ![1, 1] from
        funext fun k ↦ by fin_cases k <;> simp [kproj_apply]]
      exact mem_retract_iff.mp h11
    · ext k; fin_cases k <;> simp [kproj_apply]
  have hrank2 : mConvexRank (retract ![1, 1] f.supp) = 2 := by
    rw [hret_f, mConvexRank_def, Set.image_singleton, csSup_singleton]
    simp [vecSize_def, Fin.sum_univ_two]
  have hlor1 : IsLorentzianGenFun 2 (gfRetract ![1, 1] ![1, 0] f) :=
    hrank2 ▸ isLorentzianGenFun_gfRetract hf_lor hsec1
  have hlor2 : IsLorentzianGenFun 2 (gfRetract ![1, 1] ![0, 1] f) :=
    hrank2 ▸ isLorentzianGenFun_gfRetract hf_lor hsec2
  have hne_ret : gfRetract ![1, 1] ![1, 0] f ≠ gfRetract ![1, 1] ![0, 1] f := fun heq ↦ by
    have hcoeff := congrArg (fun g : ExpGenFun 2 ℝ ↦ g.coeff ![1, 1]) heq
    rw [hc1, hc2] at hcoeff
    norm_num at hcoeff
  have hproj : ProjEquiv (gfRetract ![1, 1] ![1, 0] f) (gfRetract ![1, 1] ![0, 1] f) := by
    refine projEquiv_iff_exists_ne_zero.mpr ⟨(2 : ℝ), by norm_num, fun x ↦ ?_⟩
    by_cases hx : x ∈ retract ![1, 1] f.supp
    · have hxeq : x = ![1, 1] := by simpa [hret_f] using hx
      subst hxeq; rw [hc1, hc2]; norm_num
    · rw [coeff_gfRetract_of_notMem ![1, 1] ![1, 0] hx,
        coeff_gfRetract_of_notMem ![1, 1] ![0, 1] hx, mul_zero]
  exact ⟨hf_lor, hret_f, hmv1, hmv2, hlor1, hlor2, hne_ret, hproj⟩

end Examples

end

end Papers.arxiv_2608_17130

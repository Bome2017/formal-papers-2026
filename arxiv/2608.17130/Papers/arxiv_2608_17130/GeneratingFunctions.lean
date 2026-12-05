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

public import PaperLib.Combinatorics.MatroidHodge.LorentzianTruncation
public import Papers.arxiv_2608_17130.RetractionSections
public import Papers.arxiv_2608_17130.TractAndGenFuns

import Mathlib.Data.Fin.VecNotation

/-!
# Polynomial Bridge, Truncation Identities, and Section Retractions

This module formalizes the polynomial bridge, Remark 5.8, and section retraction
$\mathrm{Ret}_\kappa^\tau(f)$ from Section 5.2 of Ari Pomeranz, *Caged Retractions of Polymatroids*
(`arXiv:2608.17130`):

1. **Polynomial normalization bridge**: `toMvPolynomial`, `ofMvPolynomial`, round-trip and
   homogeneity identities, and support preservation.
2. **Truncation identities** (Remark 5.8): equality of `gfDelete`, `gfContract`, and
   `gfTranslate` with `MvPolynomial.upperTrunc`, `MvPolynomial.lowerTrunc`,
   `MvPolynomial.iterPDeriv`, and `MvPolynomial.iterInteg`.
3. **Section retraction on generating functions**: `gfRetract` ($\mathrm{Ret}_\kappa^\tau(f)$),
   its unconditional embedded-minor description $T_{-\tau}(f \setminus \nu)$ via
   `description_of_embedded_minor`, and a concrete non-vacuity witness on $\mathbb{Q}$.

## Main declarations

- `toMvPolynomial`, `ofMvPolynomial`, `coeff_toMvPolynomial`, `coeff_ofMvPolynomial`,
  `toMvPolynomial_ofMvPolynomial`, `ofMvPolynomial_toMvPolynomial`.
- `toMvPolynomial_gfDelete`, `toMvPolynomial_gfContract`, `toMvPolynomial_gfTranslate_nonneg`,
  `toMvPolynomial_gfTranslate_neg`.
- `gfRetract`, `supp_gfRetract`, `gfRetract_eq_gfTranslate_gfDelete_of_delete_eq`,
  `gfRetract_eq_gfTranslate_gfDelete`, `exists_nontrivial_gfRetract_witness`.

## Source correspondence

In `Caged_Retraction.tex` (`arXiv:2608.17130`):
- `\label{remark:deletion_contraction_match_truncation}`: `toMvPolynomial`, `ofMvPolynomial`,
  `toMvPolynomial_gfDelete`, `toMvPolynomial_gfContract`, `toMvPolynomial_gfTranslate_nonneg`,
  `toMvPolynomial_gfTranslate_neg`.
- `\label{def:Ret_polynomial}` & `\label{corollary:description_of_embedded_minor}` bridge:
  `gfRetract`, `supp_gfRetract`, `isMConvexGenFun_gfRetract`, `gfRetract_inf_maxVec`,
  `gfRetract_eq_gfTranslate_gfDelete_of_delete_eq`, `gfRetract_eq_gfTranslate_gfDelete`,
  `exists_nontrivial_gfRetract_witness`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2608_17130

public section

open Set Function
open scoped BigOperators

/-! ### 1. Polynomial Bridge and Truncation Identities -/

section PolynomialBridge

/-- Convert an exponential generating function
$f(w) = \sum_\alpha c_\alpha \frac{w^\alpha}{\alpha!}$ over a semifield $K$ to a multivariate
polynomial in $K[w_0, \dots, w_{n-1}]$. -/
noncomputable def toMvPolynomial {n : ℕ} {K : Type*} [Semifield K] (f : ExpGenFun n K) :
    MvPolynomial (Fin n) K :=
  ∑ α ∈ f.toFinsupp.support,
    MvPolynomial.monomial (finsuppEquivFin.symm α)
      (f.coeff α / (∏ i : Fin n, ((α i).factorial : K)))

lemma toMvPolynomial_def {n : ℕ} {K : Type*} [Semifield K] (f : ExpGenFun n K) :
    toMvPolynomial f =
      ∑ α ∈ f.toFinsupp.support,
        MvPolynomial.monomial (finsuppEquivFin.symm α)
          (f.coeff α / (∏ i : Fin n, ((α i).factorial : K))) := by
  rfl

@[simp] theorem coeff_toMvPolynomial {n : ℕ} {K : Type*} [Semifield K] (f : ExpGenFun n K)
    (m : Fin n →₀ ℕ) :
    (toMvPolynomial f).coeff m =
      f.coeff (finsuppEquivFin m) / (∏ i : Fin n, ((m i).factorial : K)) := by
  classical
  rw [toMvPolynomial_def, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  by_cases hm : finsuppEquivFin m ∈ f.toFinsupp.support
  · rw [Finset.sum_eq_single (finsuppEquivFin m)
      (fun α _ hne ↦ by
        rw [ite_eq_right_iff]; intro heq
        exact (hne (by have := congrArg finsuppEquivFin heq; simpa using this)).elim)
      (fun hnot ↦ absurd hm hnot)]
    simp
  · rw [Finset.sum_eq_zero fun α hα ↦ by
      rw [ite_eq_right_iff]; intro heq
      exact absurd (by have := congrArg finsuppEquivFin heq; simpa [← this] using hα) hm]
    have h0 : f.coeff (finsuppEquivFin m) = 0 :=
      ExpGenFun.coeff_eq_zero_of_notMem_supp (by simpa [ExpGenFun.supp_def] using hm)
    simp [h0]

/-- Convert $p \in K[w_0, \dots, w_{n-1}]$ into an exponential generating function via
$c_\alpha = p_\alpha \cdot \alpha!$. -/
noncomputable def ofMvPolynomial {n : ℕ} {K : Type*} [CommSemiring K]
    (p : MvPolynomial (Fin n) K) : ExpGenFun n K where
  toFinsupp := by
    classical
    exact Finsupp.onFinset (p.support.image finsuppEquivFin)
      (fun α ↦ p.coeff (finsuppEquivFin.symm α) * (∏ i : Fin n, ((α i).factorial : K)))
      fun α hα ↦ Finset.mem_image.mpr
        ⟨finsuppEquivFin.symm α, MvPolynomial.mem_support_iff.mpr fun h0 ↦ by simp [h0] at hα,
          finsuppEquivFin.apply_symm_apply α⟩

@[simp] theorem coeff_ofMvPolynomial {n : ℕ} {K : Type*} [CommSemiring K]
    (p : MvPolynomial (Fin n) K) (α : Fin n → ℕ) :
    (ofMvPolynomial p).coeff α =
      p.coeff (finsuppEquivFin.symm α) * (∏ i : Fin n, ((α i).factorial : K)) := by
  classical unfold ofMvPolynomial; rw [ExpGenFun.coeff_mk, Finsupp.onFinset_apply]

@[simp] theorem toMvPolynomial_zero {n : ℕ} {K : Type*} [Semifield K] :
    toMvPolynomial (0 : ExpGenFun n K) = 0 := by ext m; simp

@[simp] theorem ofMvPolynomial_zero {n : ℕ} {K : Type*} [CommSemiring K] :
    ofMvPolynomial (0 : MvPolynomial (Fin n) K) = 0 := by ext α; simp

@[simp] theorem toMvPolynomial_add {n : ℕ} {K : Type*} [Semifield K] (f g : ExpGenFun n K) :
    toMvPolynomial (f + g) = toMvPolynomial f + toMvPolynomial g := by ext m; simp [add_div]

@[simp] theorem ofMvPolynomial_add {n : ℕ} {K : Type*} [CommSemiring K]
    (p q : MvPolynomial (Fin n) K) :
    ofMvPolynomial (p + q) = ofMvPolynomial p + ofMvPolynomial q := by ext α; simp [add_mul]

@[simp] theorem toMvPolynomial_smul {n : ℕ} {K : Type*} [Semifield K] (c : K)
    (f : ExpGenFun n K) : toMvPolynomial (c • f) = c • toMvPolynomial f := by
  ext m; simp [mul_div_assoc]

@[simp] theorem ofMvPolynomial_smul {n : ℕ} {K : Type*} [CommSemiring K] (c : K)
    (p : MvPolynomial (Fin n) K) : ofMvPolynomial (c • p) = c • ofMvPolynomial p := by
  ext α; simp [mul_assoc]

private lemma prod_factorial_ne_zero {n : ℕ} {K : Type*} [Semifield K] [CharZero K]
    (α : Fin n → ℕ) : (∏ i : Fin n, ((α i).factorial : K)) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (α i))

@[simp] theorem toMvPolynomial_ofMvPolynomial {n : ℕ} {K : Type*} [Semifield K] [CharZero K]
    (p : MvPolynomial (Fin n) K) : toMvPolynomial (ofMvPolynomial p) = p := by
  ext m
  rw [coeff_toMvPolynomial, coeff_ofMvPolynomial, finsuppEquivFin.symm_apply_apply]
  have hfac : (∏ i : Fin n, ((finsuppEquivFin m i).factorial : K)) =
      ∏ i : Fin n, ((m i).factorial : K) := Finset.prod_congr rfl fun i _ ↦ by simp
  rw [hfac, mul_div_cancel_right₀ _ (prod_factorial_ne_zero (fun i ↦ m i))]

@[simp] theorem ofMvPolynomial_toMvPolynomial {n : ℕ} {K : Type*} [Semifield K] [CharZero K]
    (f : ExpGenFun n K) : ofMvPolynomial (toMvPolynomial f) = f := by
  ext α
  rw [coeff_ofMvPolynomial, coeff_toMvPolynomial, finsuppEquivFin.apply_symm_apply]
  have hfac : (∏ i : Fin n, (((finsuppEquivFin.symm α) i).factorial : K)) =
      ∏ i : Fin n, ((α i).factorial : K) := Finset.prod_congr rfl fun i _ ↦ by simp
  rw [hfac, div_mul_cancel₀ _ (prod_factorial_ne_zero α)]

theorem toMvPolynomial_injective {n : ℕ} {K : Type*} [Semifield K] [CharZero K] :
    Function.Injective (@toMvPolynomial n K _) :=
  Function.LeftInverse.injective ofMvPolynomial_toMvPolynomial

theorem ofMvPolynomial_injective {n : ℕ} {K : Type*} [Semifield K] [CharZero K] :
    Function.Injective (@ofMvPolynomial n K _) :=
  Function.LeftInverse.injective toMvPolynomial_ofMvPolynomial

theorem support_toMvPolynomial {n : ℕ} {K : Type*} [Semifield K] [CharZero K]
    (f : ExpGenFun n K) :
    (toMvPolynomial f).support = f.toFinsupp.support.image finsuppEquivFin.symm := by
  ext m
  rw [MvPolynomial.mem_support_iff, coeff_toMvPolynomial, Finset.mem_image]
  constructor
  · intro hm
    have hcoeff : finsuppEquivFin m ∈ f.supp :=
      ExpGenFun.mem_supp_iff.mpr fun h0 ↦ hm (by simp [h0])
    rw [ExpGenFun.supp_def] at hcoeff
    exact ⟨finsuppEquivFin m, hcoeff, finsuppEquivFin.symm_apply_apply m⟩
  · rintro ⟨α, hα, rfl⟩
    have hα' : α ∈ f.supp := by rw [ExpGenFun.supp_def]; exact hα
    rw [finsuppEquivFin.apply_symm_apply, div_ne_zero_iff]
    exact ⟨ExpGenFun.mem_supp_iff.mp hα', prod_factorial_ne_zero _⟩

theorem coe_support_toMvPolynomial {n : ℕ} {K : Type*} [Semifield K] [CharZero K]
    (f : ExpGenFun n K) :
    ((toMvPolynomial f).support : Set (Fin n →₀ ℕ)) = finsuppEquivFin.symm '' f.supp := by
  rw [support_toMvPolynomial, Finset.coe_image, ← ExpGenFun.supp_def]

theorem isMConvex_support_toMvPolynomial_iff {n : ℕ} {K : Type*} [Semifield K] [CharZero K]
    (f : ExpGenFun n K) :
    IsMConvex ((toMvPolynomial f).support : Set (Fin n →₀ ℕ)) ∧ f.supp.Nonempty ↔
      IsMConvexGenFun f := by
  rw [coe_support_toMvPolynomial, isMConvexGenFun_iff, isMConvexSet_iff_isMConvex]
  have himg : Finsupp.equivFunOnFinite.symm '' f.supp = finsuppEquivFin.symm '' f.supp := by
    rw [finsuppEquivFin_def]; rfl
  rw [himg, and_comm]

theorem isHomogeneous_toMvPolynomial_of_supp_subset_simplex {n : ℕ} {K : Type*} [Semifield K]
    (f : ExpGenFun n K) {r : ℕ} (hsub : f.supp ⊆ simplex n r) :
    (toMvPolynomial f).IsHomogeneous r := by
  rw [toMvPolynomial_def, ← MvPolynomial.mem_homogeneousSubmodule]
  refine Submodule.sum_mem _ fun α hα ↦ (MvPolynomial.mem_homogeneousSubmodule r _).mpr ?_
  refine MvPolynomial.isHomogeneous_monomial _ ?_
  rw [finsuppEquivFin_degree, finsuppEquivFin.apply_symm_apply]
  have hα' : α ∈ f.supp := by rw [ExpGenFun.supp_def]; exact hα
  exact mem_simplex_iff.mp (hsub hα')

theorem isHomogeneous_toMvPolynomial_of_isMConvexGenFun {n : ℕ} {K : Type*} [Semifield K]
    {f : ExpGenFun n K} (hf : IsMConvexGenFun f) :
    (toMvPolynomial f).IsHomogeneous (mConvexRank f.supp) :=
  isHomogeneous_toMvPolynomial_of_supp_subset_simplex f fun _ hα ↦
    mem_simplex_iff.mpr (hf.isMConvexSet.vecSize_eq_mConvexRank hα)

theorem projEquiv_iff_exists_units_smul_toMvPolynomial {n : ℕ} {K : Type*} [Semifield K]
    [CharZero K] {f g : ExpGenFun n K} :
    ProjEquiv f g ↔ ∃ u : Kˣ, toMvPolynomial f = (u : K) • toMvPolynomial g := by
  rw [projEquiv_iff_exists_smul]
  refine ⟨fun ⟨u, h⟩ ↦ ⟨u, h ▸ toMvPolynomial_smul (u : K) g⟩, fun ⟨u, hu⟩ ↦ ⟨u, ?_⟩⟩
  exact toMvPolynomial_injective (by rw [hu, ← toMvPolynomial_smul (u : K) g]; rfl)

/-- **Remark 5.8 (Deletion as Upper Truncation)**: when $\nu \le \delta_J^+$, deletion matches
`MvPolynomial.upperTrunc (maxVec f.supp - ν) (toMvPolynomial f)`. -/
theorem toMvPolynomial_gfDelete {n : ℕ} {K : Type*} [Semifield K] {f : ExpGenFun n K}
    {ν : Fin n → ℕ} (hν : ν ≤ maxVec f.supp) :
    toMvPolynomial (gfDelete f ν) =
      MvPolynomial.upperTrunc (maxVec f.supp - ν) (toMvPolynomial f) := by
  ext m
  rw [coeff_toMvPolynomial, MvPolynomial.coeff_upperTrunc, coeff_toMvPolynomial]
  have hiff : finsuppEquivFin m + ν ≤ maxVec f.supp ↔
      ∀ i : Fin n, m i ≤ (maxVec f.supp - ν) i := by
    constructor <;> intro h i <;> have := h i <;> have := hν i <;>
      simp only [finsuppEquivFin_apply, Pi.add_apply, Pi.sub_apply] at * <;> omega
  by_cases hm : finsuppEquivFin m + ν ≤ maxVec f.supp
  · have hm' : ∀ i : Fin n, m i ≤ (maxVec f.supp - ν) i := hiff.mp hm
    rw [coeff_gfDelete_of_le f hm]
    exact (ite_eq_left_iff.mpr fun hnot ↦ (hnot hm').elim).symm
  · have hm' : ¬ ∀ i : Fin n, m i ≤ (maxVec f.supp - ν) i := fun h ↦ hm (hiff.mpr h)
    rw [coeff_gfDelete_of_not_le f hm, zero_div]
    exact (ite_eq_right_iff.mpr fun hpos ↦ (hm' hpos).elim).symm

theorem toMvPolynomial_gfDelete_of_isEffCoindep {n : ℕ} {K : Type*} [Semifield K]
    {f : ExpGenFun n K} {ν : Fin n → ℕ} (hν : IsEffCoindep f.supp ν) :
    toMvPolynomial (gfDelete f ν) =
      MvPolynomial.upperTrunc (maxVec f.supp - ν) (toMvPolynomial f) := by
  refine toMvPolynomial_gfDelete fun i ↦ ?_
  obtain ⟨α, _, hα⟩ := (isEffCoindep_def f.supp ν).mp hν
  exact le_trans (Nat.le_add_left _ _) (hα i)

/-- Negative single-coordinate translation $T_{-e_i} f$ matches partial differentiation
$\partial_{w_i}$. -/
theorem toMvPolynomial_gfTranslate_neg_single {n : ℕ} {K : Type*} [Semifield K] [CharZero K]
    (f : ExpGenFun n K) (i : Fin n) :
    toMvPolynomial (gfTranslate f (-toIntVec (Pi.single i 1))) =
      MvPolynomial.pderiv i (toMvPolynomial f) := by
  classical
  ext m
  rw [coeff_toMvPolynomial, coeff_gfTranslate_neg_toIntVec, MvPolynomial.coeff_pderiv,
    coeff_toMvPolynomial]
  have harg : finsuppEquivFin m + Pi.single i 1 = finsuppEquivFin (m + Finsupp.single i 1) := by
    ext j; simp only [Pi.add_apply, finsuppEquivFin_apply, Finsupp.add_apply, Pi.single_apply,
      Finsupp.single_apply]
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji, Ne.symm hji]
  have hprod : (∏ j : Fin n, (((m + Finsupp.single i (1 : ℕ)) j).factorial : K)) =
      (∏ j : Fin n, ((m j).factorial : K)) * ((m i : K) + 1) := by
    rw [← Finset.mul_prod_erase Finset.univ
        (fun j ↦ (((m + Finsupp.single i (1 : ℕ)) j).factorial : K)) (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun j ↦ ((m j).factorial : K)) (Finset.mem_univ i)]
    have hrest : ∏ j ∈ Finset.univ.erase i, (((m + Finsupp.single i (1 : ℕ)) j).factorial : K) =
        ∏ j ∈ Finset.univ.erase i, ((m j).factorial : K) :=
      Finset.prod_congr rfl fun j hj ↦ by
        simp [Finsupp.single_eq_of_ne (Finset.mem_erase.mp hj).1]
    rw [hrest, Finsupp.add_apply, Finsupp.single_eq_same, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one]
    ring
  have hm1 : (m i : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (m i)
  rw [harg, hprod, div_mul_eq_div_div, div_mul_cancel₀ _ hm1]

private lemma toIntVec_zero {n : ℕ} : toIntVec (0 : Fin n → ℕ) = 0 :=
  funext fun _ ↦ by simp [toIntVec_apply]

/-- Negative translation $T_{-\mu} f$ matches iterated partial differentiation $\partial^\mu$. -/
theorem toMvPolynomial_gfTranslate_neg {n : ℕ} {K : Type*} [Semifield K] [CharZero K]
    (f : ExpGenFun n K) (μ : Fin n → ℕ) :
    toMvPolynomial (gfTranslate f (-toIntVec μ)) =
      MvPolynomial.iterPDeriv (finsuppEquivFin.symm μ) (toMvPolynomial f) := by
  suffices h : ∀ (ℓ : Fin n →₀ ℕ) (g : ExpGenFun n K),
      toMvPolynomial (gfTranslate g (-toIntVec (finsuppEquivFin ℓ))) =
        MvPolynomial.iterPDeriv ℓ (toMvPolynomial g) by
    simpa using h (finsuppEquivFin.symm μ) f
  intro ℓ
  induction ℓ using Finsupp.induction_linear with
  | zero => intro g; simp [toIntVec_zero]
  | add ℓ₁ ℓ₂ ih₁ ih₂ =>
    intro g
    have heq : finsuppEquivFin (ℓ₁ + ℓ₂) = finsuppEquivFin ℓ₂ + finsuppEquivFin ℓ₁ := by
      rw [map_add, add_comm]
    rw [heq, ← gfTranslate_neg_toIntVec_add, ih₁, ih₂, MvPolynomial.iterPDeriv_add,
      mul_apply_eq_comp]
  | single i k =>
    induction k with
    | zero => intro g; simp [toIntVec_zero]
    | succ k ih =>
      intro g
      have hs : finsuppEquivFin (Finsupp.single i (k + 1)) =
          finsuppEquivFin (Finsupp.single i k) + Pi.single i 1 := by
        ext j
        simp only [finsuppEquivFin_apply, Pi.add_apply, Finsupp.single_apply, Pi.single_apply]
        by_cases hji : j = i
        · subst hji; simp
        · simp [hji, Ne.symm hji]
      have hsf : Finsupp.single i (k + 1) = Finsupp.single i 1 + Finsupp.single i k := by
        rw [← Finsupp.single_add, add_comm]
      rw [hs, ← gfTranslate_neg_toIntVec_add, toMvPolynomial_gfTranslate_neg_single, ih, hsf,
        MvPolynomial.iterPDeriv_add, mul_apply_eq_comp]
      change (MvPolynomial.pderiv i) _ =
        (MvPolynomial.iterPDeriv (Finsupp.single i 1))
          ((MvPolynomial.iterPDeriv (Finsupp.single i k)) (toMvPolynomial g))
      simp only [MvPolynomial.iterPDeriv_single, pow_one]; rfl

/-- **Remark 5.8 (Contraction as Lower Truncation and Differentiation)**:
$f / \mu$ corresponds to $\partial^\mu(f_{\ge \delta_J^- + \mu})$. -/
theorem toMvPolynomial_gfContract {n : ℕ} {K : Type*} [Semifield K] [CharZero K]
    (f : ExpGenFun n K) (μ : Fin n → ℕ) :
    toMvPolynomial (gfContract f μ) =
      MvPolynomial.iterPDeriv (finsuppEquivFin.symm μ)
        (MvPolynomial.lowerTrunc (finsuppEquivFin.symm (minVec f.supp + μ))
          (toMvPolynomial f)) := by
  classical
  have hg_supp : ∀ β, (if minVec f.supp + μ ≤ β then f.coeff β else 0) ≠ 0 →
      β ∈ f.toFinsupp.support := fun β hβ ↦ by
    by_contra hnot
    have h0 : f.coeff β = 0 := by
      simpa [ExpGenFun.coeff_def] using Finsupp.notMem_support_iff.mp hnot
    simp [h0] at hβ
  let g : ExpGenFun n K :=
    ⟨Finsupp.onFinset f.toFinsupp.support
      (fun β ↦ if minVec f.supp + μ ≤ β then f.coeff β else 0) hg_supp⟩
  have hg_coeff : ∀ β, g.coeff β = if minVec f.supp + μ ≤ β then f.coeff β else 0 := fun β ↦ by
    rw [ExpGenFun.coeff_mk, Finsupp.onFinset_apply]
  have hg_tr : gfContract f μ = gfTranslate g (-toIntVec μ) := by
    ext β; rw [coeff_gfContract, coeff_gfTranslate_neg_toIntVec, hg_coeff, add_comm μ]
  have hg_lt : toMvPolynomial g =
      MvPolynomial.lowerTrunc (finsuppEquivFin.symm (minVec f.supp + μ)) (toMvPolynomial f) := by
    ext m
    rw [coeff_toMvPolynomial, MvPolynomial.coeff_lowerTrunc, coeff_toMvPolynomial, hg_coeff]
    have hiff : minVec f.supp + μ ≤ finsuppEquivFin m ↔
        finsuppEquivFin.symm (minVec f.supp + μ) ≤ m := by
      constructor <;> intro h i <;> have hi := h i <;> simpa using hi
    by_cases hm : minVec f.supp + μ ≤ finsuppEquivFin m
    · have hm' := hiff.mp hm
      rw [ite_eq_left_iff.mpr (fun hnot ↦ (hnot hm).elim),
        ite_eq_left_iff.mpr (fun hnot ↦ (hnot hm').elim)]
    · have hm' : ¬ (finsuppEquivFin.symm (minVec f.supp + μ) ≤ m) := fun h ↦ hm (hiff.mpr h)
      rw [ite_eq_right_iff.mpr (fun hpos ↦ (hm hpos).elim),
        ite_eq_right_iff.mpr (fun hpos ↦ (hm' hpos).elim), zero_div]
  rw [hg_tr, toMvPolynomial_gfTranslate_neg, hg_lt]

/-- Positive single-coordinate translation $T_{e_i} f$ matches formal integration
`MvPolynomial.integVar i (toMvPolynomial f)`. -/
theorem toMvPolynomial_gfTranslate_single {n : ℕ} {K : Type*} [Field K]
    (f : ExpGenFun n K) (i : Fin n) :
    toMvPolynomial (gfTranslate f (toIntVec (Pi.single i 1))) =
      MvPolynomial.integVar i (toMvPolynomial f) := by
  classical
  ext m
  rw [coeff_toMvPolynomial, MvPolynomial.coeff_integVar]
  by_cases hmi : m i = 0
  · have hnle : ¬ ∀ j : Fin n, toIntVec (Pi.single i 1) j ≤ (finsuppEquivFin m j : ℤ) := fun h ↦ by
      have hi := h i; simp [hmi] at hi
    simp [hmi, coeff_gfTranslate_of_not_le f hnle]
  · simp only [hmi, ↓reduceIte, coeff_toMvPolynomial]
    have hle : ∀ j : Fin n, toIntVec (Pi.single i 1) j ≤ (finsuppEquivFin m j : ℤ) := fun j ↦ by
      by_cases hji : j = i
      · subst hji; simp; omega
      · simp [hji]
    rw [coeff_gfTranslate_of_le f hle]
    have harg : (fun j ↦ ((finsuppEquivFin m j : ℤ) - toIntVec (Pi.single i 1) j).toNat) =
        finsuppEquivFin (m - Finsupp.single i (1 : ℕ)) := by
      ext j
      simp only [finsuppEquivFin_apply, Finsupp.tsub_apply, toIntVec_apply]
      by_cases hji : j = i
      · subst hji; simp only [Pi.single_eq_same, Finsupp.single_eq_same]; omega
      · simp [hji, Finsupp.single_eq_of_ne hji]
    have hprod : (∏ j : Fin n, ((m j).factorial : K)) =
        (∏ j : Fin n, (((m - Finsupp.single i (1 : ℕ)) j).factorial : K)) * (m i : K) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ ((m j).factorial : K)) (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ
          (fun j ↦ (((m - Finsupp.single i (1 : ℕ)) j).factorial : K)) (Finset.mem_univ i)]
      have hrest : ∏ j ∈ Finset.univ.erase i, (((m - Finsupp.single i (1 : ℕ)) j).factorial : K) =
          ∏ j ∈ Finset.univ.erase i, ((m j).factorial : K) :=
        Finset.prod_congr rfl fun j hj ↦ by
          simp [Finsupp.single_eq_of_ne (Finset.mem_erase.mp hj).1]
      have hm_fac : ((m i).factorial : K) = (((m i - 1).factorial : K)) * (m i : K) := by
        have hsucc : m i = (m i - 1) + 1 := by omega
        conv_lhs => rw [hsucc, Nat.factorial_succ, Nat.cast_mul, mul_comm, ← hsucc]
      rw [hrest, Finsupp.tsub_apply, Finsupp.single_eq_same, hm_fac]
      ring
    rw [harg, hprod, div_div]

/-- Nonnegative translation $T_\tau f$ ($\tau \in \mathbb{N}^n$) matches iterated formal
integration `MvPolynomial.iterInteg (finsuppEquivFin.symm τ) (toMvPolynomial f)`. -/
theorem toMvPolynomial_gfTranslate_nonneg {n : ℕ} {K : Type*} [Field K]
    (f : ExpGenFun n K) (τ : Fin n → ℕ) :
    toMvPolynomial (gfTranslate f (toIntVec τ)) =
      MvPolynomial.iterInteg (finsuppEquivFin.symm τ) (toMvPolynomial f) := by
  suffices h : ∀ (ℓ : Fin n →₀ ℕ) (g : ExpGenFun n K),
      toMvPolynomial (gfTranslate g (toIntVec (finsuppEquivFin ℓ))) =
        MvPolynomial.iterInteg ℓ (toMvPolynomial g) by
    simpa using h (finsuppEquivFin.symm τ) f
  intro ℓ
  induction ℓ using Finsupp.induction_linear with
  | zero => intro g; simp [toIntVec_zero]
  | add ℓ₁ ℓ₂ ih₁ ih₂ =>
    intro g
    have heq : finsuppEquivFin (ℓ₁ + ℓ₂) = finsuppEquivFin ℓ₂ + finsuppEquivFin ℓ₁ := by
      rw [map_add, add_comm]
    rw [heq, ← gfTranslate_toIntVec_add, ih₁, ih₂, MvPolynomial.iterInteg_add,
      mul_apply_eq_comp]
  | single i k =>
    induction k with
    | zero => intro g; simp [toIntVec_zero]
    | succ k ih =>
      intro g
      have hs : finsuppEquivFin (Finsupp.single i (k + 1)) =
          finsuppEquivFin (Finsupp.single i k) + Pi.single i 1 := by
        ext j
        simp only [finsuppEquivFin_apply, Pi.add_apply, Finsupp.single_apply, Pi.single_apply]
        by_cases hji : j = i
        · subst hji; simp
        · simp [hji, Ne.symm hji]
      have hsf : Finsupp.single i (k + 1) = Finsupp.single i 1 + Finsupp.single i k := by
        rw [← Finsupp.single_add, add_comm]
      rw [hs, ← gfTranslate_toIntVec_add, toMvPolynomial_gfTranslate_single, ih, hsf,
        MvPolynomial.iterInteg_add, mul_apply_eq_comp]
      change MvPolynomial.integVar i _ =
        (MvPolynomial.iterInteg (Finsupp.single i 1))
          ((MvPolynomial.iterInteg (Finsupp.single i k)) (toMvPolynomial g))
      rw [MvPolynomial.iterInteg_single_one]

end PolynomialBridge

/-! ### 2. Section Retractions of Generating Functions -/

section RetractionGenFun

/-- **Definition 5.9 ($\tau$-Section Retraction)**:
$\mathrm{Ret}_\kappa^\tau(f) = \sum_{x \in \mathrm{Ret}_\kappa(\mathrm{supp}(f))} c_{x+\tau}
\frac{w^x}{x!}$. -/
noncomputable def gfRetract {n : ℕ} {F : Type*} [Zero F] (κ τ : Fin n → ℕ)
    (f : ExpGenFun n F) : ExpGenFun n F where
  toFinsupp := by
    classical
    exact Finsupp.onFinset (f.toFinsupp.support.image (· - τ))
      (fun x ↦ if x ∈ retract κ f.supp then f.coeff (x + τ) else 0)
      fun x hx ↦ by
        split_ifs at hx with hret
        · have hxsupp : x + τ ∈ f.supp := ExpGenFun.mem_supp_iff.mpr hx
          rw [ExpGenFun.supp_def] at hxsupp
          exact Finset.mem_image.mpr ⟨x + τ, hxsupp, funext fun i ↦ by simp⟩
        · exact absurd rfl hx

theorem coeff_gfRetract {n : ℕ} {F : Type*} [Zero F] (κ τ : Fin n → ℕ) (f : ExpGenFun n F)
    (x : Fin n → ℕ) [Decidable (x ∈ retract κ f.supp)] :
    (gfRetract κ τ f).coeff x = if x ∈ retract κ f.supp then f.coeff (x + τ) else 0 := by
  classical unfold gfRetract; rw [ExpGenFun.coeff_mk, Finsupp.onFinset_apply]; congr 1

theorem coeff_gfRetract_of_mem {n : ℕ} {F : Type*} [Zero F] (κ τ : Fin n → ℕ)
    {f : ExpGenFun n F} {x : Fin n → ℕ} (hx : x ∈ retract κ f.supp) :
    (gfRetract κ τ f).coeff x = f.coeff (x + τ) := by
  classical simp [coeff_gfRetract, hx]

theorem coeff_gfRetract_of_notMem {n : ℕ} {F : Type*} [Zero F] (κ τ : Fin n → ℕ)
    {f : ExpGenFun n F} {x : Fin n → ℕ} (hx : x ∉ retract κ f.supp) :
    (gfRetract κ τ f).coeff x = 0 := by
  classical simp [coeff_gfRetract, hx]

theorem supp_gfRetract_subset {n : ℕ} {F : Type*} [Zero F] (κ τ : Fin n → ℕ)
    (f : ExpGenFun n F) : (gfRetract κ τ f).supp ⊆ retract κ f.supp := fun _ hx ↦ by
  by_contra hnot; exact ExpGenFun.mem_supp_iff.mp hx (coeff_gfRetract_of_notMem κ τ hnot)

theorem supp_gfRetract {n : ℕ} {F : Type*} [Zero F] {κ τ : Fin n → ℕ} {f : ExpGenFun n F}
    (hsec : ∀ x ∈ retract κ f.supp, x + τ ∈ f.supp) :
    (gfRetract κ τ f).supp = retract κ f.supp :=
  Subset.antisymm (supp_gfRetract_subset κ τ f) fun x hx ↦ by
    rw [ExpGenFun.mem_supp_iff, coeff_gfRetract_of_mem κ τ hx]
    exact ExpGenFun.mem_supp_iff.mp (hsec x hx)

theorem isMConvexGenFun_gfRetract {n : ℕ} {F : Type*} [Zero F] {κ τ : Fin n → ℕ}
    {f : ExpGenFun n F} (hf : IsMConvexGenFun f)
    (hsec : ∀ x ∈ retract κ f.supp, x + τ ∈ f.supp) :
    IsMConvexGenFun (gfRetract κ τ f) := by
  rw [isMConvexGenFun_iff, supp_gfRetract hsec]; exact isMConvexSet_retract hf.isMConvexSet κ

theorem gfRetract_units_smul {n : ℕ} {F : Type*} [MonoidWithZero F] (κ τ : Fin n → ℕ) (u : Fˣ)
    (f : ExpGenFun n F) : gfRetract κ τ (u • f) = u • gfRetract κ τ f := by
  ext x; classical
  rw [coeff_gfRetract, ExpGenFun.supp_units_smul, ExpGenFun.coeff_units_smul,
    ExpGenFun.coeff_units_smul, coeff_gfRetract]
  split_ifs <;> simp

theorem gfRetract_mapCoeff {n : ℕ} {F₁ F₂ Φ : Type*} [GroupWithZero F₁] [MonoidWithZero F₂]
    [Nontrivial F₂] [FunLike Φ F₁ F₂] [MonoidWithZeroHomClass Φ F₁ F₂]
    (κ τ : Fin n → ℕ) (φ : Φ) (f : ExpGenFun n F₁) :
    gfRetract κ τ (ExpGenFun.mapCoeff φ f) = ExpGenFun.mapCoeff φ (gfRetract κ τ f) := by
  ext x; classical
  rw [coeff_gfRetract, ExpGenFun.supp_mapCoeff, ExpGenFun.coeff_mapCoeff,
    ExpGenFun.coeff_mapCoeff, coeff_gfRetract]
  split_ifs <;> simp [map_zero]

theorem projEquiv_gfRetract {n : ℕ} {F : Type*} [MonoidWithZero F] (κ τ : Fin n → ℕ)
    {f g : ExpGenFun n F} (h : ProjEquiv f g) :
    ProjEquiv (gfRetract κ τ f) (gfRetract κ τ g) := by
  obtain ⟨u, rfl⟩ := projEquiv_iff_exists_smul.mp h
  exact projEquiv_iff_exists_smul.mpr ⟨u, gfRetract_units_smul κ τ u g⟩

/-- Replacing $\kappa$ by $\kappa \wedge \delta_{\mathrm{supp}(f)}^+$ preserves
$\mathrm{Ret}_\kappa^\tau(f)$. -/
theorem gfRetract_inf_maxVec {n : ℕ} {F : Type*} [Zero F] (κ τ : Fin n → ℕ)
    {f : ExpGenFun n F} (hf : IsMConvexGenFun f) :
    gfRetract (κ ⊓ maxVec f.supp) τ f = gfRetract κ τ f := by
  ext x; classical
  rw [coeff_gfRetract, coeff_gfRetract, ← retract_eq_retract_inf_maxVec hf.isMConvexSet κ]

/-- If deleting $\nu$ from $\mathrm{supp}(f)$ equals translating
$\mathrm{Ret}_\kappa(\mathrm{supp}(f))$ by $\tau$, then
$\mathrm{Ret}_\kappa^\tau(f) = T_{-\tau}(f \setminus \nu)$. -/
theorem gfRetract_eq_gfTranslate_gfDelete_of_delete_eq {n : ℕ} {F : Type*} [Zero F]
    {κ τ ν : Fin n → ℕ} {f : ExpGenFun n F}
    (hdel : deleteMConvex f.supp ν = translateMConvex (retract κ f.supp) (toIntVec τ)) :
    gfRetract κ τ f = gfTranslate (gfDelete f ν) (-toIntVec τ) := by
  ext x
  rw [coeff_gfTranslate_neg_toIntVec]
  by_cases hx : x ∈ retract κ f.supp
  · rw [coeff_gfRetract_of_mem κ τ hx]
    have hxτ : x + τ ∈ translateMConvex (retract κ f.supp) (toIntVec τ) :=
      (mem_translateMConvex_iff).mpr ⟨x, hx, fun i ↦ by simp [Pi.add_apply]⟩
    rw [← hdel, mem_deleteMConvex_iff] at hxτ
    exact (coeff_gfDelete_of_le f hxτ.2).symm
  · rw [coeff_gfRetract_of_notMem κ τ hx]
    symm
    by_contra hne
    have hmem : x + τ ∈ (gfDelete f ν).supp := ExpGenFun.mem_supp_iff.mpr hne
    rw [supp_gfDelete, hdel, mem_translateMConvex_iff] at hmem
    obtain ⟨y, hy, hyx⟩ := hmem
    have hxy : x = y := funext fun i ↦ by
      have hi := hyx i; simp only [Pi.add_apply, toIntVec_apply] at hi; omega
    exact hx (hxy ▸ hy)

/-- Unconditional embedded-minor description of section retractions: for any M-convex generating
function $f$ and section vector $\tau \in \mathrm{sectionVectors}\,\kappa\,\mathrm{supp}(f)$,
with $\bar{\kappa} = \kappa \wedge \delta_{\mathrm{supp}(f)}^+$ and
$\nu = \delta_{\mathrm{supp}(f)}^+ - \bar{\kappa} - \tau$, we have
$\mathrm{Ret}_\kappa^\tau(f) = T_{-\tau}(f \setminus \nu)$. -/
theorem gfRetract_eq_gfTranslate_gfDelete {n : ℕ} {F : Type*} [Zero F]
    {κ τ : Fin n → ℕ} {f : ExpGenFun n F} (hf : IsMConvexGenFun f)
    (hτ : IsSectionVector κ f.supp τ) :
    let ν := maxVec f.supp - (κ ⊓ maxVec f.supp) - τ
    IsEffCoindep f.supp ν ∧
      IsValidTrans (deleteMConvex f.supp ν) (-toIntVec τ) ∧
      gfRetract κ τ f = gfTranslate (gfDelete f ν) (-toIntVec τ) := by
  let κ' := κ ⊓ maxVec f.supp
  have hκ' : κ' ≤ maxVec f.supp := inf_le_right
  obtain ⟨α, hαmax, rfl⟩ := (isSectionVector_def κ f.supp τ).mp hτ
  have hkproj_eq : kproj κ' α = kproj κ α :=
    (kproj_eq_kproj_inf_maxVec hf.isMConvexSet κ (mem_kmax_iff.mp hαmax).1).symm
  have hproj_eq : kprojSet κ' f.supp = kprojSet κ f.supp := by
    ext x; simp only [mem_kprojSet_iff]
    constructor <;> rintro ⟨β, hβ, rfl⟩
    · exact ⟨β, hβ, by
        dsimp only [κ']
        exact kproj_eq_kproj_inf_maxVec hf.isMConvexSet κ hβ⟩
    · exact ⟨β, hβ, by
        dsimp only [κ']
        exact (kproj_eq_kproj_inf_maxVec hf.isMConvexSet κ hβ).symm⟩
  have hret_eq : retract κ' f.supp = retract κ f.supp :=
    (retract_eq_retract_inf_maxVec hf.isMConvexSet κ).symm
  have hαmax' : α ∈ kmax κ' f.supp := by
    rw [mem_kmax_iff, hkproj_eq, hproj_eq]
    exact ⟨(mem_kmax_iff.mp hαmax).1, (mem_kmax_iff.mp hαmax).2⟩
  have hdesc := description_of_embedded_minor hf.isMConvexSet hκ' hαmax'
  rw [hkproj_eq, hret_eq] at hdesc
  refine ⟨hdesc.1, hdesc.2.1, ?_⟩
  exact gfRetract_eq_gfTranslate_gfDelete_of_delete_eq hdesc.2.2.2

end RetractionGenFun

/-! ### 3. Concrete Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete non-vacuity witness on $\mathbb{Q}$ verifying `IsMConvexGenFun`, `gfRetract`,
and `ProjEquiv` on distinct section retractions. -/
theorem exists_nontrivial_gfRetract_witness :
    let J : Set (Fin 2 → ℕ) := {![3, 0], ![2, 1], ![1, 2]}
    let c : (Fin 2 → ℕ) → ℚ := fun α ↦ if α = ![3, 0] then 6 else if α = ![2, 1] then 4 else 2
    let f : ExpGenFun 2 ℚ :=
      ExpGenFun.ofSupportMap J
        (Set.Finite.insert _ (Set.Finite.insert _ (Set.finite_singleton _))) c
    IsMConvexGenFun f ∧
      (gfRetract ![1, 1] ![1, 0] f).coeff ![1, 1] = 4 ∧
      (gfRetract ![1, 1] ![0, 1] f).coeff ![1, 1] = 2 ∧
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
  have h11 : ![1, 1] ∈ retract ![1, 1] f.supp := by rw [hsupp, hret]; simp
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
  have hproj : ProjEquiv (gfRetract ![1, 1] ![1, 0] f) (gfRetract ![1, 1] ![0, 1] f) := by
    refine projEquiv_iff_exists_ne_zero.mpr ⟨(2 : ℚ), by norm_num, fun x ↦ ?_⟩
    by_cases hx : x ∈ retract ![1, 1] f.supp
    · have hxeq : x = ![1, 1] := by simpa [hsupp, hret] using hx
      subst hxeq; rw [hc1, hc2]; norm_num
    · rw [coeff_gfRetract_of_notMem ![1, 1] ![1, 0] hx,
        coeff_gfRetract_of_notMem ![1, 1] ![0, 1] hx, mul_zero]
  exact ⟨(isMConvexGenFun_iff).mpr (hsupp ▸ hJ), hc1, hc2, hproj⟩

end Witnesses

end

end Papers.arxiv_2608_17130

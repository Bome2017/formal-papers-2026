module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2611_11550.Defs
public import Papers.arxiv_2611_11550.LowerBoundPoly

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import TauCeti.RingTheory.MvPolynomial.Finrank

/-!
# Commuting Matrix Algebra Lower Bound Construction

This module formalizes the Segre-shift commuting matrix construction and exponential lower bound of
`arXiv:2611.11550v1` (*Linear bound for commuting matrix algebra II* by Caihua Luo, Xu Song, and
Yilin Zeng, CC0 1.0), proved under standard Lean axioms.

## Main Results

* `exists_commuting_matrices_finrank_ge`: for every field `F`, `m ≥ 4`, and
  `d ≥ binomLowerBound m`, there exist pairwise commuting `n × n` matrices `A_0, ..., A_{m-1}`
  with `n = choose (d + m - 1) (m - 1) ≥ 1` whose generated algebra has dimension at least
  `∑ j ∈ Finset.range (binomLowerBound m), choose (d + m - 1 - j) (m - 1)`.
* `exists_commuting_matrices_ratio_gt`: for every field `F`, `m ≥ 4`, and real
  `r < binomLowerBound m`, there exist `n ≥ 1` and pairwise commuting `n × n` matrices over `F`
  with `r < finrank F F[A] / n`.
-/

public section

noncomputable section

namespace Papers.arxiv_2611_11550

open MvPolynomial

/-! ### Left/Right Decomposition and Monomial Pairs -/

section MonomialPairs

private def leftPart {p q : ℕ} (s : Fin p ⊕ Fin q →₀ ℕ) : Fin p →₀ ℕ :=
  s.comapDomain Sum.inl Sum.inl_injective.injOn

private def rightPart {p q : ℕ} (s : Fin p ⊕ Fin q →₀ ℕ) : Fin q →₀ ℕ :=
  s.comapDomain Sum.inr Sum.inr_injective.injOn

private theorem leftPart_zero (p q : ℕ) : leftPart (0 : Fin p ⊕ Fin q →₀ ℕ) = 0 := by
  ext i; simp [leftPart]

private theorem rightPart_zero (p q : ℕ) : rightPart (0 : Fin p ⊕ Fin q →₀ ℕ) = 0 := by
  ext j; simp [rightPart]

private theorem leftPart_add {p q : ℕ} (s t : Fin p ⊕ Fin q →₀ ℕ) :
    leftPart (s + t) = leftPart s + leftPart t := by
  ext i; simp [leftPart]

private theorem rightPart_add {p q : ℕ} (s t : Fin p ⊕ Fin q →₀ ℕ) :
    rightPart (s + t) = rightPart s + rightPart t := by
  ext j; simp [rightPart]

private theorem leftPart_single_inl {p q : ℕ} (i : Fin p) (k : ℕ) :
    leftPart (Finsupp.single (Sum.inl i : Fin p ⊕ Fin q) k) = Finsupp.single i k := by
  ext a; simp only [leftPart, Finsupp.comapDomain_apply, Finsupp.single_apply, Sum.inl.injEq]

private theorem rightPart_single_inl {p q : ℕ} (i : Fin p) (k : ℕ) :
    rightPart (Finsupp.single (Sum.inl i : Fin p ⊕ Fin q) k) = 0 := by
  ext b; simp [rightPart]

private theorem leftPart_single_inr {p q : ℕ} (j : Fin q) (k : ℕ) :
    leftPart (Finsupp.single (Sum.inr j : Fin p ⊕ Fin q) k) = 0 := by
  ext a; simp [leftPart]

private theorem rightPart_single_inr {p q : ℕ} (j : Fin q) (k : ℕ) :
    rightPart (Finsupp.single (Sum.inr j : Fin p ⊕ Fin q) k) = Finsupp.single j k := by
  ext b; simp only [rightPart, Finsupp.comapDomain_apply, Finsupp.single_apply, Sum.inr.injEq]

private theorem eq_of_left_right_eq {p q : ℕ} {s t : Fin p ⊕ Fin q →₀ ℕ}
    (hl : leftPart s = leftPart t) (hr : rightPart s = rightPart t) : s = t := by
  ext x
  cases x with
  | inl i => exact DFunLike.congr_fun hl i
  | inr j => exact DFunLike.congr_fun hr j

private abbrev MonomialPair (p q d : ℕ) : Type :=
  { ab : (Fin p →₀ ℕ) × (Fin q →₀ ℕ) // ab.1.degree + ab.2.degree = d }

private theorem finsupp_apply_le_degree {ι : Type*} (f : ι →₀ ℕ) (i : ι) : f i ≤ f.degree := by
  classical
  by_cases hi : i ∈ f.support
  · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi
  · rw [Finsupp.notMem_support_iff.mp hi]; exact Nat.zero_le _

private noncomputable instance instFintypeMonomialPair (p q d : ℕ) :
    Fintype (MonomialPair p q d) := by
  classical
  let toProd : MonomialPair p q d → (Fin p → Fin (d + 1)) × (Fin q → Fin (d + 1)) :=
    fun ab ↦
      (fun i ↦ ⟨ab.1.1 i, by have := finsupp_apply_le_degree ab.1.1 i; have := ab.2; omega⟩,
       fun j ↦ ⟨ab.1.2 j, by have := finsupp_apply_le_degree ab.1.2 j; have := ab.2; omega⟩)
  refine Fintype.ofInjective toProd fun x y hxy ↦ ?_
  rcases x with ⟨⟨a₁, b₁⟩, hx⟩; rcases y with ⟨⟨a₂, b₂⟩, hy⟩
  apply Subtype.ext; ext i
  · exact congrArg Fin.val (congrFun (congrArg Prod.fst hxy) i)
  · exact congrArg Fin.val (congrFun (congrArg Prod.snd hxy) i)

private def pairEquivFin (p q : ℕ) : (Fin p →₀ ℕ) × (Fin q →₀ ℕ) ≃ (Fin (p + q) →₀ ℕ) :=
  ((Equiv.prodCongr Finsupp.equivFunOnFinite Finsupp.equivFunOnFinite).trans
    (Equiv.sumArrowEquivProdArrow (Fin p) (Fin q) ℕ).symm).trans
    (Finsupp.equivFunOnFinite.symm.trans (Finsupp.equivCongrLeft finSumFinEquiv))

private theorem degree_pairEquivFin (p q : ℕ) (ab : (Fin p →₀ ℕ) × (Fin q →₀ ℕ)) :
    (pairEquivFin p q ab).degree = ab.1.degree + ab.2.degree := by
  classical
  have hdeg : ∀ {ι : Type} [Fintype ι] (f : ι →₀ ℕ), f.degree = ∑ i : ι, f i := fun f ↦ by
    simp [Finsupp.degree_eq_sum]
  rw [hdeg, hdeg, hdeg]
  have h1 : ∀ y : Fin (p + q), (pairEquivFin p q ab) y =
      ((Equiv.sumArrowEquivProdArrow (Fin p) (Fin q) ℕ).symm (ab.1, ab.2))
        (finSumFinEquiv.symm y) := fun y ↦ by
    dsimp only [pairEquivFin, Equiv.trans_apply]
    rw [Finsupp.equivCongrLeft_apply, Finsupp.equivMapDomain_apply]
    rfl
  simp_rw [h1]
  rw [Fintype.sum_equiv finSumFinEquiv.symm _ (fun x ↦
    ((Equiv.sumArrowEquivProdArrow (Fin p) (Fin q) ℕ).symm (ab.1, ab.2)) x) (fun _ ↦ rfl),
    Fintype.sum_sum_type]
  rfl

private theorem card_monomialPair (p q d : ℕ) (hpq : 1 ≤ p + q) :
    Fintype.card (MonomialPair p q d) = Nat.choose (d + (p + q) - 1) (p + q - 1) := by
  classical
  let s : MonomialPair p q d → (Fin (p + q) →₀ ℕ) := fun ab ↦ pairEquivFin p q ab.1
  have hs_inj : Function.Injective s := fun a b hab ↦
    Subtype.ext ((pairEquivFin p q).injective hab)
  have hs_deg : ∀ ab : MonomialPair p q d, (s ab).degree = d := fun ab ↦
    (degree_pairEquivFin p q ab.1).trans ab.2
  have hdeg_w : ∀ t : Fin (p + q) →₀ ℕ, Finsupp.weight (1 : Fin (p + q) → ℕ) t = t.degree := fun t ↦
    by simp [Finsupp.weight_apply, Finsupp.degree_eq_sum, Finsupp.sum_fintype]
  have hs_mem : ∀ ab : MonomialPair p q d,
      (MvPolynomial.monomial (s ab) (1 : ℚ)) ∈
        MvPolynomial.homogeneousSubmodule (Fin (p + q)) ℚ d := fun ab ↦ by
    rw [MvPolynomial.mem_homogeneousSubmodule]
    intro t ht
    rw [MvPolynomial.coeff_monomial] at ht
    split_ifs at ht with hst
    · subst hst; rw [hdeg_w, hs_deg ab]
    · exact absurd rfl ht
  let fwdFun : (MonomialPair p q d → ℚ) → MvPolynomial.homogeneousSubmodule (Fin (p + q)) ℚ d :=
    fun f ↦ ⟨∑ ab : MonomialPair p q d, f ab • MvPolynomial.monomial (s ab) 1,
      Submodule.sum_mem _ fun ab _ ↦ Submodule.smul_mem _ _ (hs_mem ab)⟩
  let fwd : (MonomialPair p q d → ℚ) →ₗ[ℚ]
      MvPolynomial.homogeneousSubmodule (Fin (p + q)) ℚ d :=
    { toFun := fwdFun
      map_add' := fun f g ↦ by ext t; simp [fwdFun, Finset.sum_add_distrib, add_smul]
      map_smul' := fun c f ↦ by ext t; simp [fwdFun, Finset.smul_sum, smul_smul] }
  have hcoeff_sum_eq : ∀ (h : MonomialPair p q d → ℚ) (t : Fin (p + q) →₀ ℕ),
      (fwdFun h).1.coeff t = ∑ ab : MonomialPair p q d, h ab * (if s ab = t then (1 : ℚ) else 0) :=
    fun h t ↦ by
      dsimp only [fwdFun]; rw [MvPolynomial.coeff_sum]
      exact Finset.sum_congr rfl fun ab _ ↦ by
        rw [MvPolynomial.coeff_smul, smul_eq_mul, MvPolynomial.coeff_monomial]
  have hbij : Function.Bijective fwd := by
    constructor
    · intro f g hfg
      ext ab
      have hcoeff : (fwdFun f).1.coeff (s ab) = (fwdFun g).1.coeff (s ab) :=
        congrArg (fun x : MvPolynomial.homogeneousSubmodule (Fin (p + q)) ℚ d ↦
          x.1.coeff (s ab)) hfg
      rw [hcoeff_sum_eq f (s ab), hcoeff_sum_eq g (s ab)] at hcoeff
      have hsum : ∀ (h : MonomialPair p q d → ℚ),
          (∑ x : MonomialPair p q d, h x * if s x = s ab then (1 : ℚ) else 0) = h ab := fun h ↦ by
        rw [Finset.sum_eq_single ab]
        · simp
        · intro x _ hx; simp [hs_inj.ne hx]
        · intro hx; exact (hx (Finset.mem_univ _)).elim
      rwa [hsum f, hsum g] at hcoeff
    · rintro ⟨g, hg⟩
      refine ⟨fun ab ↦ g.coeff (s ab), Subtype.ext ?_⟩
      ext t
      change (fwdFun (fun ab ↦ g.coeff (s ab))).1.coeff t = g.coeff t
      rw [hcoeff_sum_eq]
      by_cases ht : t.degree = d
      · let ab : MonomialPair p q d :=
          ⟨(pairEquivFin p q).symm t, by
            rw [← degree_pairEquivFin, Equiv.apply_symm_apply, ht]⟩
        have hsab : s ab = t := (pairEquivFin p q).apply_symm_apply t
        rw [Finset.sum_eq_single ab]
        · simp [hsab]
        · intro x _ hx; simp [show s x ≠ t from fun h ↦ hx (hs_inj (h.trans hsab.symm))]
        · intro hx; exact (hx (Finset.mem_univ _)).elim
      · have hgt0 : g.coeff t = 0 := by
          rw [MvPolynomial.mem_homogeneousSubmodule] at hg
          exact hg.coeff_eq_zero (hdeg_w t ▸ ht)
        rw [hgt0]
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        simp [show s x ≠ t from fun h ↦ ht (h ▸ hs_deg x)]
  have hfin := (LinearEquiv.ofBijective fwd hbij).finrank_eq
  rw [Module.finrank_fintype_fun_eq_card,
    TauCeti.finrank_homogeneousSubmodule_eq_multichoose (Fin (p + q)) ℚ d,
    Fintype.card_fin, Nat.multichoose_eq] at hfin
  have hsymm := Nat.choose_symm (show p + q - 1 ≤ p + q + d - 1 by omega)
  rw [show p + q + d - 1 - (p + q - 1) = d by omega] at hsymm
  rw [hfin, hsymm]
  congr 1; omega

end MonomialPairs

/-! ### Shift Operators and Segre Polynomial Evaluation -/

section SegreEval

private def shiftOp {p q d : ℕ} {F : Type*} [Field F]
    (γ : Fin p →₀ ℕ) (δ : Fin q →₀ ℕ) (hdeg : γ.degree = δ.degree) :
    (MonomialPair p q d → F) →ₗ[F] (MonomialPair p q d → F) where
  toFun v x :=
    if h : γ ≤ x.1.1 then
      v ⟨(x.1.1 - γ, x.1.2 + δ), by
        change (x.1.1 - γ).degree + (x.1.2 + δ).degree = d
        have hsub : (x.1.1 - γ).degree + γ.degree = x.1.1.degree := by
          rw [← map_add, tsub_add_cancel_of_le h]
        have hx := x.2
        rw [map_add]
        omega⟩
    else 0
  map_add' u v := by funext x; by_cases h : γ ≤ x.1.1 <;> simp [h]
  map_smul' c v := by funext x; by_cases h : γ ≤ x.1.1 <;> simp [h]

private theorem shiftOp_zero {p q d : ℕ} {F : Type*} [Field F] :
    shiftOp (p := p) (q := q) (d := d) (F := F) 0 0 rfl = LinearMap.id := by
  refine LinearMap.ext fun v ↦ funext fun x ↦ ?_
  have h0 : (0 : Fin p →₀ ℕ) ≤ x.1.1 := fun _ ↦ Nat.zero_le _
  simp only [shiftOp, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_coe, id_eq]
  split_ifs
  congr 1; apply Subtype.ext; ext i <;> simp

private theorem shiftOp_comp {p q d : ℕ} {F : Type*} [Field F]
    (γ₁ γ₂ : Fin p →₀ ℕ) (δ₁ δ₂ : Fin q →₀ ℕ)
    (h1 : γ₁.degree = δ₁.degree) (h2 : γ₂.degree = δ₂.degree) :
    (shiftOp (p := p) (q := q) (d := d) (F := F) γ₁ δ₁ h1).comp (shiftOp γ₂ δ₂ h2) =
      shiftOp (γ₁ + γ₂) (δ₁ + δ₂) (by simp [map_add, h1, h2]) := by
  refine LinearMap.ext fun v ↦ funext fun x ↦ ?_
  simp only [LinearMap.comp_apply, shiftOp, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases h12 : γ₁ + γ₂ ≤ x.1.1
  · have h1x : γ₁ ≤ x.1.1 := le_trans le_self_add h12
    have h2x : γ₂ ≤ x.1.1 - γ₁ := fun i ↦ by
      have hi := h12 i
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_tsub, Pi.sub_apply] at hi ⊢
      omega
    split_ifs
    congr 2; apply Prod.ext
    · ext i; simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.coe_add, Pi.add_apply]; omega
    · ext j; simp only [Finsupp.coe_add, Pi.add_apply]; omega
  · split_ifs with h1x h2x
    · exfalso; apply h12; intro i
      have hi1 := h1x i; have hi2 := h2x i
      simp only [Finsupp.coe_tsub, Pi.sub_apply] at hi2
      simp only [Finsupp.coe_add, Pi.add_apply]
      omega
    · rfl
    · rfl

private def segreEvalTerm {p q d : ℕ} {F : Type*} [Field F]
    (s : Fin p ⊕ Fin q →₀ ℕ) (c : F) :
    (MonomialPair p q d → F) →ₗ[F] (MonomialPair p q d → F) :=
  if h : (leftPart s).degree = (rightPart s).degree then
    c • shiftOp (leftPart s) (rightPart s) h
  else 0

private theorem segreEvalTerm_zero {p q d : ℕ} {F : Type*} [Field F]
    (s : Fin p ⊕ Fin q →₀ ℕ) :
    segreEvalTerm (p := p) (q := q) (d := d) (F := F) s 0 = 0 := by
  dsimp only [segreEvalTerm]; split_ifs <;> simp

private def segreEval {p q d : ℕ} {F : Type*} [Field F] :
    MvPolynomial (Fin p ⊕ Fin q) F →ₗ[F]
      ((MonomialPair p q d → F) →ₗ[F] (MonomialPair p q d → F)) where
  toFun f := ∑ s ∈ f.support, segreEvalTerm (d := d) s (f.coeff s)
  map_add' f g := by
    classical
    let U := f.support ∪ g.support
    have hsum : ∀ (h : MvPolynomial (Fin p ⊕ Fin q) F), h.support ⊆ U →
        (∑ s ∈ h.support, segreEvalTerm (d := d) s (h.coeff s)) =
          ∑ s ∈ U, segreEvalTerm (d := d) s (h.coeff s) := fun h hh ↦
      Finset.sum_subset hh fun s _ hs ↦ by
        rw [MvPolynomial.notMem_support_iff.mp hs, segreEvalTerm_zero]
    rw [hsum (f + g) MvPolynomial.support_add, hsum f Finset.subset_union_left,
      hsum g Finset.subset_union_right, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hadd : (f + g).coeff s = f.coeff s + g.coeff s :=
      DFunLike.congr_fun (AddMonoidAlgebra.coeff_add f g) s
    rw [hadd]
    simp only [segreEvalTerm]; split_ifs <;> simp [add_smul]
  map_smul' c f := by
    classical
    have hsub : (c • f).support ⊆ f.support := fun s hs ↦ by
      by_contra hnot
      exact (MvPolynomial.mem_support_iff.mp hs) (by simp [MvPolynomial.notMem_support_iff.mp hnot])
    have hcf : (∑ s ∈ (c • f).support, segreEvalTerm (d := d) s ((c • f).coeff s)) =
        ∑ s ∈ f.support, segreEvalTerm (d := d) s ((c • f).coeff s) :=
      Finset.sum_subset hsub fun s _ hs ↦ by
        rw [MvPolynomial.notMem_support_iff.mp hs, segreEvalTerm_zero]
    rw [hcf, Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [MvPolynomial.coeff_smul, smul_eq_mul, segreEvalTerm]; split_ifs <;> simp [mul_smul]

private theorem segreEval_monomial {p q d : ℕ} {F : Type*} [Field F]
    (s : Fin p ⊕ Fin q →₀ ℕ) (c : F) :
    segreEval (p := p) (q := q) (d := d) (MvPolynomial.monomial s c) =
      segreEvalTerm s c := by
  classical
  dsimp only [segreEval, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hc : c = 0
  · subst hc; simp [segreEvalTerm_zero]
  · rw [MvPolynomial.support_monomial, ite_eq_right_iff.mpr fun h ↦ (hc h).elim,
      Finset.sum_singleton, MvPolynomial.coeff_monomial, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]

private theorem segreEval_C {p q d : ℕ} {F : Type*} [Field F] (c : F) :
    segreEval (p := p) (q := q) (d := d) (MvPolynomial.C c) = c • LinearMap.id := by
  have h0 : (leftPart (0 : Fin p ⊕ Fin q →₀ ℕ)).degree =
      (rightPart (0 : Fin p ⊕ Fin q →₀ ℕ)).degree := by
    simp only [leftPart_zero, rightPart_zero, map_zero]
  rw [MvPolynomial.C_apply, segreEval_monomial]
  dsimp only [segreEvalTerm]
  split_ifs
  congr 1
  refine LinearMap.ext fun v ↦ funext fun x ↦ ?_
  have h0le : (0 : Fin p →₀ ℕ) ≤ x.1.1 := fun _ ↦ Nat.zero_le _
  simp only [shiftOp, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_coe, id_eq,
    leftPart_zero, rightPart_zero]
  split_ifs
  congr 1; apply Subtype.ext; ext i <;> simp

private def IsSegreHomog {p q : ℕ} {F : Type*} [Field F]
    (f : MvPolynomial (Fin p ⊕ Fin q) F) : Prop :=
  ∀ s ∈ f.support, (leftPart s).degree = (rightPart s).degree

private theorem isSegreHomog_C {p q : ℕ} {F : Type*} [Field F] (c : F) :
    IsSegreHomog (p := p) (q := q) (MvPolynomial.C c) := by
  classical
  intro s hs
  rw [MvPolynomial.C_apply, MvPolynomial.support_monomial] at hs
  split_ifs at hs with hc
  · simp at hs
  · rw [Finset.mem_singleton] at hs; subst hs
    simp only [leftPart_zero, rightPart_zero, map_zero]

private theorem isSegreHomog_add {p q : ℕ} {F : Type*} [Field F]
    {f g : MvPolynomial (Fin p ⊕ Fin q) F} (hf : IsSegreHomog f) (hg : IsSegreHomog g) :
    IsSegreHomog (f + g) := fun s hs ↦ by
  rcases Finset.mem_union.mp (MvPolynomial.support_add hs) with h | h
  · exact hf s h
  · exact hg s h

private theorem isSegreHomog_mul {p q : ℕ} {F : Type*} [Field F]
    {f g : MvPolynomial (Fin p ⊕ Fin q) F} (hf : IsSegreHomog f) (hg : IsSegreHomog g) :
    IsSegreHomog (f * g) := fun s hs ↦ by
  rcases Finset.mem_add.mp (MvPolynomial.support_mul f g hs) with ⟨sf, hsf, sg, hsg, rfl⟩
  rw [leftPart_add, rightPart_add, map_add, map_add, hf sf hsf, hg sg hsg]

private theorem isSegreHomog_X_inl_mul_X_inr {p q : ℕ} {F : Type*} [Field F]
    (i : Fin p) (j : Fin q) :
    IsSegreHomog (p := p) (q := q)
      (MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr j) :
        MvPolynomial (Fin p ⊕ Fin q) F) := by
  classical
  intro s hs
  rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one,
    MvPolynomial.support_monomial, ite_eq_right_iff.mpr fun h ↦ (one_ne_zero h).elim,
    Finset.mem_singleton] at hs
  subst hs
  rw [leftPart_add, rightPart_add, leftPart_single_inl, leftPart_single_inr,
    rightPart_single_inl, rightPart_single_inr, add_zero, zero_add]
  simp

private theorem segreEval_mul {p q d : ℕ} {F : Type*} [Field F]
    {f g : MvPolynomial (Fin p ⊕ Fin q) F} (hf : IsSegreHomog f) (hg : IsSegreHomog g) :
    segreEval (p := p) (q := q) (d := d) (f * g) =
      (segreEval f).comp (segreEval g) := by
  classical
  have hL : segreEval (p := p) (q := q) (d := d) (f * g) =
      ∑ sf ∈ f.support, ∑ sg ∈ g.support,
        segreEvalTerm (sf + sg) (f.coeff sf * g.coeff sg) := by
    conv_lhs => rw [MvPolynomial.as_sum f, MvPolynomial.as_sum g, Finset.sum_mul]
    simp_rw [Finset.mul_sum, map_sum, MvPolynomial.monomial_mul_monomial, segreEval_monomial]
  have hR : (segreEval (p := p) (q := q) (d := d) f).comp (segreEval g) =
      ∑ sf ∈ f.support, ∑ sg ∈ g.support,
        (segreEvalTerm sf (f.coeff sf)).comp (segreEvalTerm sg (g.coeff sg)) := by
    conv_lhs => rw [MvPolynomial.as_sum f, MvPolynomial.as_sum g, map_sum, map_sum]
    change (∑ sf ∈ f.support, segreEval (MvPolynomial.monomial sf (f.coeff sf))) *
        (∑ sg ∈ g.support, segreEval (MvPolynomial.monomial sg (g.coeff sg))) = _
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun sf _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun sg _ ↦ ?_
    simp_rw [segreEval_monomial]; rfl
  rw [hL, hR]
  refine Finset.sum_congr rfl fun sf hsf ↦ Finset.sum_congr rfl fun sg hsg ↦ ?_
  have hsf_deg := hf sf hsf
  have hsg_deg := hg sg hsg
  have hst_deg : (leftPart (sf + sg)).degree = (rightPart (sf + sg)).degree := by
    rw [leftPart_add, rightPart_add, map_add, map_add, hsf_deg, hsg_deg]
  dsimp only [segreEvalTerm]
  split_ifs
  rw [LinearMap.smul_comp, LinearMap.comp_smul, smul_smul, shiftOp_comp]
  congr 2
  · exact leftPart_add sf sg
  · exact rightPart_add sf sg

private theorem segreEval_inj {p q d : ℕ} (hp : 1 ≤ p) {F : Type*} [Field F]
    (f : MvPolynomial (Fin p ⊕ Fin q) F) (hf_hom : IsSegreHomog f)
    (hf_deg : ∀ s ∈ f.support, (leftPart s).degree ≤ d)
    (hzero : segreEval (p := p) (q := q) (d := d) f = 0) :
    f = 0 := by
  classical
  by_contra hne
  have hsupp : f.support.Nonempty := by
    rwa [Finset.nonempty_iff_ne_empty, ne_eq, MvPolynomial.support_eq_empty]
  obtain ⟨s₀, hs₀⟩ := hsupp
  let γ₀ := leftPart s₀; let δ₀ := rightPart s₀
  have hdeg0 : γ₀.degree = δ₀.degree := hf_hom s₀ hs₀
  have hk : γ₀.degree ≤ d := hf_deg s₀ hs₀
  let z : Fin p →₀ ℕ := (d - γ₀.degree) • Finsupp.single ⟨0, hp⟩ 1
  have hz_deg : z.degree = d - γ₀.degree := by
    dsimp [z]; rw [Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.degree_single]
  let u : MonomialPair p q d := ⟨(z, δ₀), by
    change z.degree + δ₀.degree = d; rw [hz_deg, ← hdeg0]; omega⟩
  let w : MonomialPair p q d := ⟨(z + γ₀, 0), by
    change (z + γ₀).degree + (0 : Fin q →₀ ℕ).degree = d; rw [map_add, hz_deg, map_zero]; omega⟩
  have heval : (segreEval (p := p) (q := q) (d := d) f (Pi.single u 1)) w = 0 := by
    rw [hzero, LinearMap.zero_apply, Pi.zero_apply]
  dsimp only [segreEval, LinearMap.coe_mk, AddHom.coe_mk] at heval
  rw [LinearMap.sum_apply, Finset.sum_apply] at heval
  have hterm : ∀ s ∈ f.support,
      (segreEvalTerm (p := p) (q := q) (d := d) s (f.coeff s) (Pi.single u 1)) w =
        if s = s₀ then f.coeff s else 0 := by
    intro s hs
    have hdeg_s := hf_hom s hs
    have hst : segreEvalTerm (p := p) (q := q) (d := d) s (f.coeff s) =
        f.coeff s • shiftOp (leftPart s) (rightPart s) hdeg_s := by
      dsimp only [segreEvalTerm]; split_ifs; rfl
    rw [hst, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hle : leftPart s ≤ z + γ₀
    · have hw_shift : (z + γ₀ - leftPart s).degree + (0 + rightPart s).degree = d := by
        have hsub : (z + γ₀ - leftPart s).degree + (leftPart s).degree =
            z.degree + γ₀.degree := by
          rw [← map_add, tsub_add_cancel_of_le hle, map_add]
        have hw : (z + γ₀).degree + (0 : Fin q →₀ ℕ).degree = d := w.2
        rw [map_add, map_zero] at hw
        rw [map_add, map_zero]
        omega
      have hsh : shiftOp (p := p) (q := q) (d := d) (F := F)
          (leftPart s) (rightPart s) hdeg_s (Pi.single u (1 : F)) w =
          (Pi.single u (1 : F) : MonomialPair p q d → F)
            ⟨(z + γ₀ - leftPart s, 0 + rightPart s), hw_shift⟩ := by
        dsimp only [shiftOp, LinearMap.coe_mk, AddHom.coe_mk]
        split_ifs with hle'
        · rfl
        · exact absurd hle hle'
      rw [hsh]
      have hiff : (⟨(z + γ₀ - leftPart s, 0 + rightPart s), hw_shift⟩ : MonomialPair p q d) = u ↔
          s = s₀ := by
        constructor
        · intro heq
          have hp_eq := congrArg Subtype.val heq
          have hL : z + γ₀ - leftPart s = z := congrArg Prod.fst hp_eq
          have hR : 0 + rightPart s = δ₀ := congrArg Prod.snd hp_eq
          have hadd : z + γ₀ = z + leftPart s := by
            calc z + γ₀ = (z + γ₀ - leftPart s) + leftPart s := (tsub_add_cancel_of_le hle).symm
              _ = z + leftPart s := by rw [hL]
          exact eq_of_left_right_eq (add_left_cancel hadd).symm (by simpa using hR)
        · intro hss₀
          subst hss₀; apply Subtype.ext; apply Prod.ext
          · ext a; change (z + γ₀ - γ₀) a = z a; simp
          · ext b; change (0 + δ₀) b = δ₀ b; simp
      by_cases hss₀ : s = s₀
      · rw [ite_eq_left_iff.mpr fun h ↦ (h hss₀).elim, hiff.mpr hss₀, Pi.single_eq_same, mul_one]
      · rw [ite_eq_right_iff.mpr fun h ↦ (hss₀ h).elim,
          Pi.single_eq_of_ne (fun h ↦ hss₀ (hiff.mp h)), mul_zero]
    · have hsh : shiftOp (p := p) (q := q) (d := d) (F := F)
          (leftPart s) (rightPart s) hdeg_s (Pi.single u 1) w = 0 := by
        dsimp only [shiftOp, LinearMap.coe_mk, AddHom.coe_mk]
        split_ifs with hle'
        · exact absurd hle' hle
        · rfl
      have hne0 : s ≠ s₀ := fun h ↦ by subst h; exact hle le_add_self
      rw [hsh, mul_zero, ite_eq_right_iff.mpr fun h ↦ (hne0 h).elim]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq',
    ite_eq_left_iff.mpr fun h ↦ (h hs₀).elim] at heval
  exact (MvPolynomial.mem_support_iff.mp hs₀) heval

end SegreEval

/-! ### Polynomial Degree Bound and Matrix Algebra Lower Bound -/

section MatrixConstruction

private theorem isSegreHomog_llszPolyH (p q : ℕ) (F : Type*) [Field F] (s : Fin (p + q - 1)) :
    IsSegreHomog (llszPolyH p q F s) := by
  rw [llszPolyH_def]
  refine Finset.sum_induction _ _ (fun _ _ ↦ isSegreHomog_add)
    (by simpa using isSegreHomog_C (p := p) (q := q) (0 : F)) fun i _ ↦ ?_
  refine Finset.sum_induction _ _ (fun _ _ ↦ isSegreHomog_add)
    (by simpa using isSegreHomog_C (p := p) (q := q) (0 : F)) fun j _ ↦ ?_
  split_ifs
  · exact isSegreHomog_X_inl_mul_X_inr i j
  · simpa using isSegreHomog_C (p := p) (q := q) (0 : F)

private theorem isSegreHomog_llszPolyB (p q : ℕ) (F : Type*) [Field F] (hp : 2 ≤ p) (hq : 2 ≤ q) :
    IsSegreHomog (llszPolyB p q F hp hq) := by
  rw [llszPolyB_def]; exact isSegreHomog_X_inl_mul_X_inr _ _

private theorem leftPart_deg_le_add {p q a : ℕ} {F : Type*} [Field F]
    {f g : MvPolynomial (Fin p ⊕ Fin q) F}
    (hf : ∀ s ∈ f.support, (leftPart s).degree ≤ a)
    (hg : ∀ s ∈ g.support, (leftPart s).degree ≤ a) :
    ∀ s ∈ (f + g).support, (leftPart s).degree ≤ a := fun s hs ↦ by
  rcases Finset.mem_union.mp (MvPolynomial.support_add hs) with h | h
  · exact hf s h
  · exact hg s h

private theorem leftPart_deg_le_mul {p q a b : ℕ} {F : Type*} [Field F]
    {f g : MvPolynomial (Fin p ⊕ Fin q) F}
    (hf : ∀ s ∈ f.support, (leftPart s).degree ≤ a)
    (hg : ∀ s ∈ g.support, (leftPart s).degree ≤ b) :
    ∀ s ∈ (f * g).support, (leftPart s).degree ≤ a + b := fun s hs ↦ by
  rcases Finset.mem_add.mp (MvPolynomial.support_mul f g hs) with ⟨sf, hsf, sg, hsg, rfl⟩
  rw [leftPart_add, map_add]
  exact add_le_add (hf sf hsf) (hg sg hsg)

private theorem leftPart_deg_le_C {p q : ℕ} {F : Type*} [Field F] (c : F) :
    ∀ s ∈ (MvPolynomial.C c : MvPolynomial (Fin p ⊕ Fin q) F).support, (leftPart s).degree ≤ 0 := by
  classical
  intro s hs
  rw [MvPolynomial.C_apply, MvPolynomial.support_monomial] at hs
  split_ifs at hs
  · simp at hs
  · rw [Finset.mem_singleton] at hs; subst hs; rw [leftPart_zero, map_zero]

private theorem leftPart_deg_le_sum {ι : Type*} {p q a : ℕ} {F : Type*} [Field F]
    (S : Finset ι) (g : ι → MvPolynomial (Fin p ⊕ Fin q) F)
    (hg : ∀ i ∈ S, ∀ s ∈ (g i).support, (leftPart s).degree ≤ a) :
    ∀ s ∈ (∑ i ∈ S, g i).support, (leftPart s).degree ≤ a :=
  Finset.sum_induction g (fun f ↦ ∀ s ∈ f.support, (leftPart s).degree ≤ a)
    (fun _ _ ↦ leftPart_deg_le_add) (fun _ hs ↦ by simp at hs) hg

private theorem leftPart_deg_le_llsz {p q : ℕ} {F : Type*} [Field F]
    (hp : 2 ≤ p) (hq : 2 ≤ q) (k : Fin (p + q)) :
    let val : Fin (p + q) → MvPolynomial (Fin p ⊕ Fin q) F := fun j ↦
      if hj : j.1 < p + q - 1 then llszPolyH p q F ⟨j.1, hj⟩ else llszPolyB p q F hp hq
    ∀ s ∈ (val k).support, (leftPart s).degree ≤ 1 := by
  classical
  intro val s hs
  have hmono : ∀ (i : Fin p) (j : Fin q), ∀ t ∈
      (MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr j) :
        MvPolynomial (Fin p ⊕ Fin q) F).support, (leftPart t).degree ≤ 1 := by
    intro i j t ht
    rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one,
      MvPolynomial.support_monomial, ite_eq_right_iff.mpr fun h ↦ (one_ne_zero h).elim,
      Finset.mem_singleton] at ht
    subst ht
    rw [leftPart_add, leftPart_single_inl, leftPart_single_inr, add_zero, Finsupp.degree_single]
  dsimp only [val] at hs
  split_ifs at hs
  · rw [llszPolyH_def] at hs
    refine leftPart_deg_le_sum Finset.univ _ (fun i _ ↦
      leftPart_deg_le_sum Finset.univ _ fun j _ t ht ↦ ?_) s hs
    split_ifs at ht
    · exact hmono i j t ht
    · simp at ht
  · rw [llszPolyB_def] at hs; exact hmono _ _ s hs

private theorem aeval_llsz_isSegreHomog {p q : ℕ} {F : Type*} [Field F]
    (hp : 2 ≤ p) (hq : 2 ≤ q) (G : MvPolynomial (Fin (p + q)) F) :
    let val : Fin (p + q) → MvPolynomial (Fin p ⊕ Fin q) F := fun k ↦
      if hk : k.1 < p + q - 1 then llszPolyH p q F ⟨k.1, hk⟩ else llszPolyB p q F hp hq
    IsSegreHomog (MvPolynomial.aeval val G) := by
  intro val
  have hval_hom : ∀ k : Fin (p + q), IsSegreHomog (val k) := fun k ↦ by
    dsimp only [val]; split_ifs
    · exact isSegreHomog_llszPolyH p q F _
    · exact isSegreHomog_llszPolyB p q F hp hq
  induction G using MvPolynomial.induction_on with
  | C c => rw [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]; exact isSegreHomog_C c
  | add a b ha hb => rw [map_add]; exact isSegreHomog_add ha hb
  | mul_X a k ha => rw [map_mul, MvPolynomial.aeval_X]; exact isSegreHomog_mul ha (hval_hom k)

private theorem aeval_llsz_deg_le {p q d : ℕ} {F : Type*} [Field F]
    (hp : 2 ≤ p) (hq : 2 ≤ q) (G : MvPolynomial (Fin (p + q)) F)
    (hG : G.totalDegree ≤ d) :
    let val : Fin (p + q) → MvPolynomial (Fin p ⊕ Fin q) F := fun k ↦
      if hk : k.1 < p + q - 1 then llszPolyH p q F ⟨k.1, hk⟩ else llszPolyB p q F hp hq
    ∀ s ∈ (MvPolynomial.aeval val G).support, (leftPart s).degree ≤ d := by
  classical
  intro val
  have hpow : ∀ (k : Fin (p + q)) (e : ℕ),
      ∀ s ∈ (val k ^ e).support, (leftPart s).degree ≤ e := by
    intro k e
    induction e with
    | zero => simpa using leftPart_deg_le_C (p := p) (q := q) (1 : F)
    | succ e ih =>
      rw [pow_succ]; exact leftPart_deg_le_mul ih (leftPart_deg_le_llsz hp hq k)
  have hterm : ∀ (m : Fin (p + q) →₀ ℕ) (c : F), m.degree ≤ d →
      ∀ s ∈ (MvPolynomial.aeval val (MvPolynomial.monomial m c)).support,
        (leftPart s).degree ≤ d := fun m c hm ↦ by
    rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
      Finsupp.prod_of_support_subset m (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]
    have hprod : ∀ (S : Finset (Fin (p + q))),
        ∀ s ∈ (∏ i ∈ S, val i ^ m i).support, (leftPart s).degree ≤ ∑ i ∈ S, m i := fun S ↦ by
      induction S using Finset.induction with
      | empty => simpa using leftPart_deg_le_C (p := p) (q := q) (1 : F)
      | insert a S ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha]
        exact leftPart_deg_le_mul (hpow a (m a)) ih
    have hdeg_eq : ∑ i : Fin (p + q), m i = m.degree := by
      simp [Finsupp.degree_eq_sum]
    intro s hs
    have h1 := leftPart_deg_le_mul (leftPart_deg_le_C c) (hprod Finset.univ) s hs
    rw [zero_add, hdeg_eq] at h1
    exact le_trans h1 hm
  have heq : MvPolynomial.aeval val G =
      ∑ m ∈ G.support, MvPolynomial.aeval val (MvPolynomial.monomial m (G.coeff m)) := by
    conv_lhs => rw [MvPolynomial.as_sum G, map_sum]
  rw [heq]
  exact Finset.sum_induction (fun m ↦ MvPolynomial.aeval val (MvPolynomial.monomial m (G.coeff m)))
    (fun f ↦ ∀ s ∈ f.support, (leftPart s).degree ≤ d)
    (fun _ _ ↦ leftPart_deg_le_add) (fun s hs ↦ by simp at hs)
    (fun m hm ↦ hterm m (G.coeff m) (le_trans (Finset.le_sup hm) hG))

private theorem binomLowerBound_eq_choose_half {m : ℕ} (hm : 4 ≤ m) :
    Nat.choose (m / 2 + (m - m / 2) - 2) (m - m / 2 - 1) = binomLowerBound m := by
  rw [binomLowerBound_apply, show m / 2 + (m - m / 2) - 2 = m - 2 by omega]
  by_cases heven : m % 2 = 0
  · congr 1; omega
  · rw [← Nat.choose_symm (by omega)]; congr 1; omega

private def llszPolySub (m : ℕ) (F : Type*) [Field F] (hm : 4 ≤ m) (d : ℕ) :
    Submodule F (MvPolynomial (Fin m) F) where
  carrier := { G | G.totalDegree ≤ d ∧ G.degreeOf ⟨m - 1, by omega⟩ < binomLowerBound m }
  zero_mem' := by
    refine ⟨by simp, ?_⟩
    rw [MvPolynomial.degreeOf_zero, binomLowerBound_apply]
    exact Nat.choose_pos (by omega)
  add_mem' {f g} hf hg :=
    ⟨(MvPolynomial.totalDegree_add f g).trans (max_le hf.1 hg.1),
      lt_of_le_of_lt (MvPolynomial.degreeOf_add_le _ _ _) (max_lt hf.2 hg.2)⟩
  smul_mem' c {f} hf := by
    refine ⟨(MvPolynomial.totalDegree_smul_le c f).trans hf.1, ?_⟩
    classical
    have hsub : (c • f).support ⊆ f.support := fun s hs ↦ by
      by_contra hnot
      exact (MvPolynomial.mem_support_iff.mp hs) (by simp [MvPolynomial.notMem_support_iff.mp hnot])
    have hdeg : (c • f).degreeOf ⟨m - 1, by omega⟩ ≤ f.degreeOf ⟨m - 1, by omega⟩ := by
      rw [MvPolynomial.degreeOf_eq_sup, MvPolynomial.degreeOf_eq_sup]; exact Finset.sup_mono hsub
    exact lt_of_le_of_lt hdeg hf.2

private theorem finrank_llszPolySub (m : ℕ) (F : Type*) [Field F] (hm : 4 ≤ m) {d : ℕ}
    (hd : binomLowerBound m ≤ d) :
    Module.finrank F (llszPolySub m F hm d) =
      Nat.choose (d + m) m - Nat.choose (d - binomLowerBound m + m) m := by
  classical
  let L := binomLowerBound m
  let i0 : Fin m := ⟨m - 1, by omega⟩
  have hL_pos : 0 < L := by
    rw [show L = binomLowerBound m from rfl, binomLowerBound_apply]; exact Nat.choose_pos (by omega)
  let fwd : (llszPolySub m F hm d × MvPolynomial.restrictTotalDegree (Fin m) F (d - L)) →ₗ[F]
      MvPolynomial.restrictTotalDegree (Fin m) F d :=
    { toFun := fun pq ↦
        ⟨pq.1.1 + MvPolynomial.X i0 ^ L * pq.2.1, by
          rw [MvPolynomial.mem_restrictTotalDegree]
          refine (MvPolynomial.totalDegree_add _ _).trans (max_le pq.1.2.1 ?_)
          have hq := (MvPolynomial.mem_restrictTotalDegree _ _ _).mp pq.2.2
          have hXL : (MvPolynomial.X i0 ^ L : MvPolynomial (Fin m) F).totalDegree ≤ L := by
            rw [MvPolynomial.totalDegree_X_pow]
          calc (MvPolynomial.X i0 ^ L * pq.2.1).totalDegree
              ≤ (MvPolynomial.X i0 ^ L : MvPolynomial (Fin m) F).totalDegree +
                  pq.2.1.totalDegree := MvPolynomial.totalDegree_mul _ _
            _ ≤ L + (d - L) := add_le_add hXL hq
            _ = d := Nat.add_sub_cancel' hd⟩
      map_add' := fun a b ↦ by
        apply Subtype.ext; simp only [Prod.fst_add, Submodule.coe_add, Prod.snd_add, mul_add]; ring
      map_smul' := fun c a ↦ by
        apply Subtype.ext
        simp only [Prod.smul_fst, SetLike.val_smul, Prod.smul_snd, RingHom.id_apply, smul_add,
          Algebra.mul_smul_comm] }
  have hbij : Function.Bijective fwd := by
    constructor
    · intro a b hab
      have hsub : (a.1.1 - b.1.1) + MvPolynomial.X i0 ^ L * (a.2.1 - b.2.1) = 0 := by
        have hv := congrArg Subtype.val hab; dsimp only [fwd, LinearMap.coe_mk, AddHom.coe_mk] at hv
        linear_combination hv
      have hp0 : a.1.1 - b.1.1 = 0 := by
        by_contra hne
        obtain ⟨t, ht⟩ := show (a.1.1 - b.1.1).support.Nonempty by
          rwa [Finset.nonempty_iff_ne_empty, ne_eq, MvPolynomial.support_eq_empty]
        have ht_lt : t i0 < L := by
          have hmem := (llszPolySub m F hm d).sub_mem a.1.2 b.1.2
          have hle : t i0 ≤ (a.1.1 - b.1.1).degreeOf i0 := by
            rw [MvPolynomial.degreeOf_eq_sup]
            exact Finset.le_sup (f := fun s : Fin m →₀ ℕ ↦ s i0) ht
          exact lt_of_le_of_lt hle hmem.2
        have hsupp_eq : (a.1.1 - b.1.1) = -(MvPolynomial.X i0 ^ L * (a.2.1 - b.2.1)) :=
          eq_neg_of_add_eq_zero_left hsub
        rw [hsupp_eq, MvPolynomial.support_neg, MvPolynomial.X_pow_eq_monomial] at ht
        rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ ht) with ⟨s1, hs1, s2, _, hsum⟩
        rw [MvPolynomial.support_monomial, ite_eq_right_iff.mpr fun h ↦ (one_ne_zero h).elim,
          Finset.mem_singleton] at hs1
        subst hs1
        have hval := congrArg (fun f : Fin m →₀ ℕ ↦ f i0) hsum
        simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same] at hval
        omega
      have ha1 : a.1 = b.1 := Subtype.ext (sub_eq_zero.mp hp0)
      rw [hp0, zero_add] at hsub
      have hq0 : a.2.1 - b.2.1 = 0 :=
        (mul_eq_zero.mp hsub).resolve_left (pow_ne_zero L (MvPolynomial.X_ne_zero i0))
      exact Prod.ext ha1 (Subtype.ext (sub_eq_zero.mp hq0))
    · rintro ⟨P, hP⟩
      rw [MvPolynomial.mem_restrictTotalDegree] at hP
      let P1 : MvPolynomial (Fin m) F :=
        ∑ t ∈ P.support.filter (fun t ↦ t i0 < L), MvPolynomial.monomial t (P.coeff t)
      let Q : MvPolynomial (Fin m) F :=
        ∑ t ∈ P.support.filter (fun t ↦ L ≤ t i0),
          MvPolynomial.monomial (t - Finsupp.single i0 L) (P.coeff t)
      have hP1_supp : ∀ t ∈ P1.support, t ∈ P.support ∧ t i0 < L := fun t ht ↦ by
        by_contra hnot
        apply MvPolynomial.mem_support_iff.mp ht
        have hnot' : t ∉ P.support.filter (fun s ↦ s i0 < L) := by rwa [Finset.mem_filter]
        simp [P1, MvPolynomial.coeff_monomial, hnot']
      have hP1_mem : P1 ∈ llszPolySub m F hm d := by
        refine ⟨?_, ?_⟩
        · rw [MvPolynomial.totalDegree]
          exact Finset.sup_le fun t ht ↦ le_trans (Finset.le_sup
            (f := fun s : Fin m →₀ ℕ ↦ s.sum fun _ e ↦ e) (hP1_supp t ht).1) hP
        · rw [MvPolynomial.degreeOf_eq_sup, Finset.sup_lt_iff hL_pos]
          exact fun t ht ↦ (hP1_supp t ht).2
      have hQ_supp : ∀ u ∈ Q.support, ∃ t ∈ P.support, L ≤ t i0 ∧ u = t - Finsupp.single i0 L := by
        intro u hu; by_contra hnot; push Not at hnot
        apply MvPolynomial.mem_support_iff.mp hu
        simp only [Q, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
        refine Finset.sum_eq_zero fun t ht ↦ ?_
        rw [Finset.mem_filter] at ht
        exact ite_eq_right_iff.mpr fun htu ↦ (hnot t ht.1 ht.2 htu.symm).elim
      have hQ_mem : Q ∈ MvPolynomial.restrictTotalDegree (Fin m) F (d - L) := by
        rw [MvPolynomial.mem_restrictTotalDegree, MvPolynomial.totalDegree]
        refine Finset.sup_le fun u hu ↦ ?_
        obtain ⟨t, ht, htL, rfl⟩ := hQ_supp u hu
        have hdeg_add : (t - Finsupp.single i0 L).degree + L = t.degree := by
          have h := congrArg Finsupp.degree (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr htL))
          rw [map_add, Finsupp.degree_single] at h; exact h
        have ht_le : t.degree ≤ d :=
          le_trans (Finset.le_sup (f := fun s : Fin m →₀ ℕ ↦ s.sum fun _ e ↦ e) ht) hP
        change (t - Finsupp.single i0 L).degree ≤ d - L; omega
      refine ⟨(⟨P1, hP1_mem⟩, ⟨Q, hQ_mem⟩), Subtype.ext ?_⟩
      dsimp only [fwd, LinearMap.coe_mk, AddHom.coe_mk]
      rw [MvPolynomial.X_pow_eq_monomial]
      dsimp only [P1, Q]
      rw [Finset.mul_sum]
      have hmul :
          ∑ t ∈ P.support.filter (fun t ↦ L ≤ t i0),
              MvPolynomial.monomial (Finsupp.single i0 L) (1 : F) *
                MvPolynomial.monomial (t - Finsupp.single i0 L) (P.coeff t) =
            ∑ t ∈ P.support.filter (fun t ↦ ¬ t i0 < L), MvPolynomial.monomial t (P.coeff t) := by
        rw [show P.support.filter (fun t ↦ L ≤ t i0) = P.support.filter (fun t ↦ ¬ t i0 < L) by
          ext t; simp only [Finset.mem_filter, not_lt]]
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        rw [Finset.mem_filter, not_lt] at ht
        rw [MvPolynomial.monomial_mul_monomial, one_mul,
          add_tsub_cancel_of_le (Finsupp.single_le_iff.mpr ht.2)]
      rw [hmul, Finset.sum_filter_add_sum_filter_not P.support (fun t ↦ t i0 < L),
        ← MvPolynomial.as_sum P]
  have hfin_d : FiniteDimensional F (MvPolynomial.restrictTotalDegree (Fin m) F d) := by
    have h := TauCeti.finrank_restrictTotalDegree (Fin m) F d; rw [Fintype.card_fin] at h
    exact Module.finite_of_finrank_pos (by rw [h]; exact Nat.choose_pos (by omega))
  have _ : FiniteDimensional F (llszPolySub m F hm d) :=
    Submodule.finiteDimensional_of_le
      fun _ hG ↦ (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr hG.1
  have hfin_dL : FiniteDimensional F (MvPolynomial.restrictTotalDegree (Fin m) F (d - L)) := by
    have h := TauCeti.finrank_restrictTotalDegree (Fin m) F (d - L); rw [Fintype.card_fin] at h
    exact Module.finite_of_finrank_pos (by rw [h]; exact Nat.choose_pos (by omega))
  have hfin := (LinearEquiv.ofBijective fwd hbij).finrank_eq
  rw [Module.finrank_prod, TauCeti.finrank_restrictTotalDegree (Fin m) F d,
    TauCeti.finrank_restrictTotalDegree (Fin m) F (d - L), Fintype.card_fin] at hfin
  dsimp only [L] at hfin
  have hle_ch : Nat.choose (d - binomLowerBound m + m) m ≤ Nat.choose (d + m) m :=
    Nat.choose_le_choose m (by omega)
  omega

private theorem hockey_stick_choose (L d m : ℕ) (hm : 1 ≤ m) (hd : L ≤ d) :
    Nat.choose (d + m) m - Nat.choose (d - L + m) m =
      ∑ j ∈ Finset.range L, Nat.choose (d + m - 1 - j) (m - 1) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, ← ih (by omega)]
    have hpas : Nat.choose (d - L + m) m =
        Nat.choose (d - (L + 1) + m) m + Nat.choose (d + m - 1 - L) (m - 1) := by
      have hpas0 := Nat.choose_succ_succ (d - (L + 1) + m) (m - 1)
      have h1 : (d - (L + 1) + m).succ = d - L + m := by omega
      have h2 : (m - 1).succ = m := by omega
      rw [h1, h2] at hpas0
      rw [show d + m - 1 - L = d - (L + 1) + m by omega, hpas0, add_comm]
    have hle : Nat.choose (d - L + m) m ≤ Nat.choose (d + m) m := Nat.choose_le_choose m (by omega)
    omega

private theorem segreEnd_finrank_ge (F : Type*) [Field F] {m : ℕ} (hm : 4 ≤ m)
    {d : ℕ} (hd : binomLowerBound m ≤ d) :
    let p := m / 2
    let q := m - m / 2
    let hp : 2 ≤ p := by omega
    let hq : 2 ≤ q := by omega
    let hpq : p + q = m := by omega
    let val : Fin (p + q) → MvPolynomial (Fin p ⊕ Fin q) F := fun k ↦
      if hk : k.1 < p + q - 1 then llszPolyH p q F ⟨k.1, hk⟩ else llszPolyB p q F hp hq
    let eIdx : Fin m ≃ Fin (p + q) := (Fin.castOrderIso hpq.symm).toEquiv
    let A0 : Fin m → Module.End F (MonomialPair p q d → F) := fun k ↦ segreEval (val (eIdx k))
    (∀ i j, A0 i * A0 j = A0 j * A0 i) ∧
      ∑ j ∈ Finset.range (binomLowerBound m), Nat.choose (d + m - 1 - j) (m - 1) ≤
        Module.finrank F (Algebra.adjoin F (Set.range A0)) := by
  classical
  intro p q hp hq hpq val eIdx A0
  have hval_hom : ∀ k : Fin (p + q), IsSegreHomog (val k) := fun k ↦ by
    dsimp only [val]; split_ifs
    · exact isSegreHomog_llszPolyH p q F _
    · exact isSegreHomog_llszPolyB p q F hp hq
  have hcomm0 : ∀ i j, A0 i * A0 j = A0 j * A0 i := fun i j ↦ by
    change (segreEval (val (eIdx i))).comp (segreEval (val (eIdx j))) =
      (segreEval (val (eIdx j))).comp (segreEval (val (eIdx i)))
    rw [← segreEval_mul (hval_hom (eIdx i)) (hval_hom (eIdx j)),
      ← segreEval_mul (hval_hom (eIdx j)) (hval_hom (eIdx i)), mul_comm]
  refine ⟨hcomm0, ?_⟩
  let R := Algebra.adjoin F (Set.range A0)
  have hmul_comm : ∀ x ∈ R, ∀ y ∈ R, x * y = y * x := by
    have hgen_comm : ∀ g ∈ Set.range A0, ∀ y ∈ R, g * y = y * g := by
      rintro g ⟨i, rfl⟩ y hy
      refine Algebra.adjoin_induction
        (fun z hz ↦ by obtain ⟨j, rfl⟩ := hz; exact hcomm0 i j)
        (fun c ↦ (Algebra.commutes c (A0 i)).symm)
        (fun a b _ _ ha hb ↦ by rw [mul_add, add_mul, ha, hb])
        (fun a b _ _ ha hb ↦ by rw [← mul_assoc, ha, mul_assoc, hb, ← mul_assoc]) hy
    intro x hx
    refine Algebra.adjoin_induction (fun g hg y hy ↦ hgen_comm g hg y hy)
      (fun c y _ ↦ Algebra.commutes c y)
      (fun a b _ _ ha hb y hy ↦ by rw [add_mul, mul_add, ha y hy, hb y hy])
      (fun a b _ _ ha hb y hy ↦ by rw [mul_assoc, hb y hy, ← mul_assoc, ha y hy, mul_assoc]) hx
  let _ : CommRing R :=
    { (inferInstance : Ring R) with
      mul_comm := fun x y ↦ Subtype.ext (hmul_comm x.1 x.2 y.1 y.2) }
  let ev : MvPolynomial (Fin m) F →ₐ[F] R :=
    MvPolynomial.aeval (fun k ↦ ⟨A0 k, Algebra.subset_adjoin ⟨k, rfl⟩⟩)
  have hev_eq : ∀ G : MvPolynomial (Fin m) F,
      (ev G).1 = segreEval (p := p) (q := q) (d := d)
        (MvPolynomial.aeval val (MvPolynomial.rename eIdx G)) := by
    intro G
    induction G using MvPolynomial.induction_on with
    | C c =>
      rw [MvPolynomial.aeval_C, MvPolynomial.rename_C, MvPolynomial.aeval_C,
        MvPolynomial.algebraMap_eq, segreEval_C]
      change (algebraMap F R c : Module.End F (MonomialPair p q d → F)) = c • LinearMap.id
      rw [Subalgebra.coe_algebraMap, Algebra.algebraMap_eq_smul_one]; rfl
    | add a b ha hb => rw [map_add, Subalgebra.coe_add, map_add, map_add, map_add, ha, hb]
    | mul_X a k ha =>
      rw [map_mul, Subalgebra.coe_mul, ha, MvPolynomial.aeval_X,
        map_mul (MvPolynomial.rename eIdx), MvPolynomial.rename_X, map_mul, MvPolynomial.aeval_X,
        segreEval_mul (aeval_llsz_isSegreHomog hp hq _) (hval_hom (eIdx k))]
      rfl
  let Φ : llszPolySub m F hm d →ₗ[F] R := ev.toLinearMap.comp (llszPolySub m F hm d).subtype
  have hΦ_inj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨G, hG⟩ hker
    rw [LinearMap.mem_ker] at hker
    have h1 : (ev G).1 = 0 := congrArg Subtype.val hker
    rw [hev_eq G] at h1
    let G' := MvPolynomial.rename eIdx G
    have h3 : MvPolynomial.aeval val G' = 0 :=
      segreEval_inj (by omega : 1 ≤ p) (MvPolynomial.aeval val G')
        (aeval_llsz_isSegreHomog hp hq G')
        (aeval_llsz_deg_le hp hq G' (le_trans (MvPolynomial.totalDegree_rename_le _ _) hG.1)) h1
    have hlast_eq : eIdx ⟨m - 1, by omega⟩ = ⟨p + q - 1, by omega⟩ := by
      ext; simp [eIdx, hpq]
    have hG'_last : G'.degreeOf ⟨p + q - 1, by omega⟩ < Nat.choose (p + q - 2) (q - 1) := by
      rw [← hlast_eq, MvPolynomial.degreeOf_rename_of_injective eIdx.injective,
        binomLowerBound_eq_choose_half hm]
      exact hG.2
    have hG'_0 := llsz_poly_linear_indep F hp hq G' hG'_last h3
    exact Subtype.ext
      (MvPolynomial.rename_injective eIdx eIdx.injective (hG'_0.trans (map_zero _).symm))
  have _ : FiniteDimensional F R := Submodule.finiteDimensional_of_le (le_top : R.toSubmodule ≤ ⊤)
  have hfin_le := LinearMap.finrank_le_finrank_of_injective hΦ_inj
  rw [finrank_llszPolySub m F hm hd, hockey_stick_choose (binomLowerBound m) d m (by omega) hd]
    at hfin_le
  exact hfin_le

/-- For any field `F`, `m ≥ 4`, and `d ≥ binomLowerBound m`, there exist pairwise commuting
`n × n` matrices `A_0, ..., A_{m-1}` with `n = choose (d + m - 1) (m - 1) ≥ 1` whose generated
algebra has dimension at least
`∑ j ∈ Finset.range (binomLowerBound m), choose (d + m - 1 - j) (m - 1)`. -/
theorem exists_commuting_matrices_finrank_ge (F : Type*) [Field F] {m : ℕ} (hm : 4 ≤ m)
    {d : ℕ} (hd : binomLowerBound m ≤ d) :
    let n := Nat.choose (d + m - 1) (m - 1)
    1 ≤ n ∧ ∃ A : Fin m → Matrix (Fin n) (Fin n) F,
      (∀ i j, A i * A j = A j * A i) ∧
        ∑ j ∈ Finset.range (binomLowerBound m), Nat.choose (d + m - 1 - j) (m - 1) ≤
          Module.finrank F (Algebra.adjoin F (Set.range A)) := by
  classical
  intro n
  have hn_pos : 1 ≤ n := Nat.choose_pos (by omega)
  let p := m / 2; let q := m - m / 2
  have hp : 2 ≤ p := by omega
  have hq : 2 ≤ q := by omega
  have hpq : p + q = m := by omega
  have hcard : Fintype.card (MonomialPair p q d) = n := by
    rw [card_monomialPair p q d (by omega), hpq]
  let σ : MonomialPair p q d ≃ Fin n := Fintype.equivFinOfCardEq hcard
  let eMat : Module.End F (MonomialPair p q d → F) ≃ₐ[F] Matrix (Fin n) (Fin n) F :=
    (LinearMap.toMatrixAlgEquiv (Pi.basisFun F (MonomialPair p q d))).trans
      (Matrix.reindexAlgEquiv F F σ)
  let val : Fin (p + q) → MvPolynomial (Fin p ⊕ Fin q) F := fun k ↦
    if hk : k.1 < p + q - 1 then llszPolyH p q F ⟨k.1, hk⟩ else llszPolyB p q F hp hq
  let eIdx : Fin m ≃ Fin (p + q) := (Fin.castOrderIso hpq.symm).toEquiv
  let A0 : Fin m → Module.End F (MonomialPair p q d → F) := fun k ↦ segreEval (val (eIdx k))
  obtain ⟨hcomm0, hfin0⟩ := segreEnd_finrank_ge F hm hd
  let A : Fin m → Matrix (Fin n) (Fin n) F := fun k ↦ eMat (A0 k)
  have hcomm : ∀ i j, A i * A j = A j * A i := fun i j ↦ by
    dsimp only [A]; rw [← map_mul eMat, ← map_mul eMat, hcomm0 i j]
  refine ⟨hn_pos, A, hcomm, ?_⟩
  have hrange : Set.range A = eMat.toAlgHom '' Set.range A0 := by
    ext M
    simp only [Set.mem_range, Set.mem_image, A]
    constructor
    · rintro ⟨k, rfl⟩; exact ⟨A0 k, ⟨k, rfl⟩, rfl⟩
    · rintro ⟨T, ⟨k, rfl⟩, rfl⟩; exact ⟨k, rfl⟩
  have hadj : Algebra.adjoin F (Set.range A) =
      (Algebra.adjoin F (Set.range A0)).map eMat.toAlgHom := by
    rw [hrange, AlgHom.map_adjoin]
  have hfin_eq : Module.finrank F (Algebra.adjoin F (Set.range A)) =
      Module.finrank F (Algebra.adjoin F (Set.range A0)) := by
    rw [hadj]
    exact (eMat.subalgebraMap (Algebra.adjoin F (Set.range A0))).toLinearEquiv.finrank_eq.symm
  rw [hfin_eq]; exact hfin0

private theorem factorial_mul_choose_add (n r : ℕ) :
    Nat.factorial r * Nat.choose (n + r) r = ∏ k ∈ Finset.range r, (n + k + 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.prod_range_succ, Nat.factorial_succ]
    have hch : (r + 1) * Nat.choose (n + (r + 1)) (r + 1) =
        (n + r + 1) * Nat.choose (n + r) r := by
      have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left (r + 1) n)
      have h2 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left r n)
      rw [show n + (r + 1) - (r + 1) = n by omega] at h1
      rw [show n + r - r = n by omega] at h2
      rw [Nat.factorial_succ] at h1
      have hpos : 0 < Nat.factorial r * Nat.factorial n :=
        Nat.mul_pos (Nat.factorial_pos r) (Nat.factorial_pos n)
      have h3 : (r + 1) * Nat.choose (n + (r + 1)) (r + 1) * (Nat.factorial r * Nat.factorial n) =
          (n + r + 1) * Nat.choose (n + r) r * (Nat.factorial r * Nat.factorial n) := by
        calc (r + 1) * Nat.choose (n + (r + 1)) (r + 1) * (Nat.factorial r * Nat.factorial n)
            = Nat.choose (n + (r + 1)) (r + 1) * ((r + 1) * Nat.factorial r) *
                Nat.factorial n := by ring
          _ = Nat.factorial (n + (r + 1)) := h1
          _ = (n + r + 1) * Nat.factorial (n + r) := by
                rw [show n + (r + 1) = (n + r) + 1 by omega, Nat.factorial_succ]
          _ = (n + r + 1) * (Nat.choose (n + r) r * Nat.factorial r * Nat.factorial n) := by
                rw [h2]
          _ = (n + r + 1) * Nat.choose (n + r) r * (Nat.factorial r * Nat.factorial n) := by ring
      exact Nat.eq_of_mul_eq_mul_right hpos h3
    calc (r + 1) * Nat.factorial r * Nat.choose (n + (r + 1)) (r + 1)
        = Nat.factorial r * ((r + 1) * Nat.choose (n + (r + 1)) (r + 1)) := by ring
      _ = Nat.factorial r * ((n + r + 1) * Nat.choose (n + r) r) := by rw [hch]
      _ = (Nat.factorial r * Nat.choose (n + r) r) * (n + r + 1) := by ring
      _ = (∏ k ∈ Finset.range r, (n + k + 1)) * (n + r + 1) := by rw [ih]

/-- For any field `F`, `m ≥ 4`, and real `r < binomLowerBound m`, there exist `n ≥ 1` and
pairwise commuting `n × n` matrices `A_0, ..., A_{m-1}` over `F` with `r < finrank F F[A] / n`. -/
theorem exists_commuting_matrices_ratio_gt (F : Type*) [Field F] {m : ℕ} (hm : 4 ≤ m)
    (r : ℝ) (hr : r < (binomLowerBound m : ℝ)) :
    ∃ (n : ℕ) (_ : 1 ≤ n) (A : Fin m → Matrix (Fin n) (Fin n) F),
      (∀ i j, A i * A j = A j * A i) ∧
        r < (Module.finrank F (Algebra.adjoin F (Set.range A)) : ℝ) / (n : ℝ) := by
  let L := binomLowerBound m
  have hL_pos : 0 < L := by
    rw [show L = binomLowerBound m from rfl, binomLowerBound_apply]; exact Nat.choose_pos (by omega)
  have hL_real : (0 : ℝ) < L := Nat.cast_pos.mpr hL_pos
  have hLr : 0 < (L : ℝ) - r := sub_pos.mpr hr
  obtain ⟨D0, hD0⟩ := exists_nat_gt ((L : ℝ) * (L : ℝ) * ((m - 1 : ℕ) : ℝ) / ((L : ℝ) - r))
  let d := max L (D0 + 1)
  have hd_ge_L : L ≤ d := le_max_left L (D0 + 1)
  have hd_gt : (L : ℝ) * (L : ℝ) * ((m - 1 : ℕ) : ℝ) / ((L : ℝ) - r) < (d : ℝ) :=
    lt_trans hD0 (by exact_mod_cast (by omega : D0 < d))
  have hd_pos : (0 : ℝ) < d := lt_of_lt_of_le hL_real (by exact_mod_cast hd_ge_L)
  obtain ⟨hn_pos, A, hcomm, hfin⟩ := exists_commuting_matrices_finrank_ge F hm hd_ge_L
  let n := Nat.choose (d + m - 1) (m - 1)
  refine ⟨n, hn_pos, A, hcomm, ?_⟩
  have hn_posR : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hterm_ge : ∀ j ∈ Finset.range L,
      (1 - (L : ℝ) / (d : ℝ)) ^ (m - 1) ≤
        (Nat.choose (d + m - 1 - j) (m - 1) : ℝ) / (n : ℝ) := by
    intro j hj
    have hj_lt : j < L := Finset.mem_range.mp hj
    have hj_le : j ≤ d := le_trans hj_lt.le hd_ge_L
    have hfac_pos : (0 : ℝ) < Nat.factorial (m - 1) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hnum_id : (Nat.factorial (m - 1) : ℝ) * (Nat.choose (d + m - 1 - j) (m - 1) : ℝ) =
        ∏ k ∈ Finset.range (m - 1), ((d - j : ℕ) + k + 1 : ℝ) := by
      have h := factorial_mul_choose_add (d - j) (m - 1)
      rw [show (d - j) + (m - 1) = d + m - 1 - j by omega] at h; exact_mod_cast h
    have hden_id : (Nat.factorial (m - 1) : ℝ) * (n : ℝ) =
        ∏ k ∈ Finset.range (m - 1), (d + k + 1 : ℝ) := by
      have h := factorial_mul_choose_add d (m - 1)
      rw [show d + (m - 1) = d + m - 1 by omega] at h; exact_mod_cast h
    rw [show (Nat.choose (d + m - 1 - j) (m - 1) : ℝ) / (n : ℝ) =
        ∏ k ∈ Finset.range (m - 1), (((d - j : ℕ) + k + 1 : ℝ) / (d + k + 1 : ℝ)) by
      rw [← mul_div_mul_left _ _ hfac_pos.ne', hnum_id, hden_id, Finset.prod_div_distrib]]
    have hnonneg : 0 ≤ 1 - (L : ℝ) / (d : ℝ) := by
      rw [sub_nonneg, div_le_one hd_pos]; exact_mod_cast hd_ge_L
    calc (1 - (L : ℝ) / (d : ℝ)) ^ (m - 1)
        = ∏ _k ∈ Finset.range (m - 1), (1 - (L : ℝ) / (d : ℝ)) := by simp
      _ ≤ ∏ k ∈ Finset.range (m - 1), (((d - j : ℕ) + k + 1 : ℝ) / (d + k + 1 : ℝ)) := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ hnonneg) fun k _ ↦ ?_
          have hdk_pos : (0 : ℝ) < (d : ℝ) + k + 1 := by positivity
          have hj_real : (j : ℝ) ≤ L := by exact_mod_cast hj_lt.le
          have hsub_cast : ((d - j : ℕ) : ℝ) = (d : ℝ) - (j : ℝ) := Nat.cast_sub hj_le
          rw [hsub_cast, show 1 - (L : ℝ) / (d : ℝ) = ((d : ℝ) - (L : ℝ)) / (d : ℝ) by field_simp,
            div_le_div_iff₀ hd_pos hdk_pos]
          nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hbern : 1 - ((m - 1 : ℕ) : ℝ) * ((L : ℝ) / (d : ℝ)) ≤
      (1 - (L : ℝ) / (d : ℝ)) ^ (m - 1) := by
    have hle1 : -2 ≤ -((L : ℝ) / (d : ℝ)) := by
      have hle0 : (L : ℝ) / (d : ℝ) ≤ 1 := (div_le_one hd_pos).mpr (by exact_mod_cast hd_ge_L)
      linarith
    simpa [sub_eq_add_neg] using one_add_mul_le_pow hle1 (m - 1)
  have hsum_ge : (L : ℝ) * (1 - ((m - 1 : ℕ) : ℝ) * ((L : ℝ) / (d : ℝ))) ≤
      ((∑ j ∈ Finset.range L, Nat.choose (d + m - 1 - j) (m - 1) : ℕ) : ℝ) / (n : ℝ) := by
    push_cast; rw [Finset.sum_div]
    calc (L : ℝ) * (1 - ((m - 1 : ℕ) : ℝ) * ((L : ℝ) / (d : ℝ)))
        = ∑ _j ∈ Finset.range L, (1 - ((m - 1 : ℕ) : ℝ) * ((L : ℝ) / (d : ℝ))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ j ∈ Finset.range L, (Nat.choose (d + m - 1 - j) (m - 1) : ℝ) / (n : ℝ) :=
          Finset.sum_le_sum fun j hj ↦ le_trans hbern (hterm_ge j hj)
  have hr_lt : r < (L : ℝ) * (1 - ((m - 1 : ℕ) : ℝ) * ((L : ℝ) / (d : ℝ))) := by
    have hmul := (div_lt_iff₀ hLr).mp hd_gt
    have hmul2 : (L : ℝ) * (L : ℝ) * ((m - 1 : ℕ) : ℝ) / (d : ℝ) < (L : ℝ) - r :=
      (div_lt_iff₀ hd_pos).mpr (by linarith)
    have hid : (L : ℝ) * (1 - ((m - 1 : ℕ) : ℝ) * ((L : ℝ) / (d : ℝ))) =
        (L : ℝ) - (L : ℝ) * (L : ℝ) * ((m - 1 : ℕ) : ℝ) / (d : ℝ) := by ring
    rw [hid]; linarith
  have hfin_real :
      ((∑ j ∈ Finset.range L, Nat.choose (d + m - 1 - j) (m - 1) : ℕ) : ℝ) / (n : ℝ) ≤
      (Module.finrank F (Algebra.adjoin F (Set.range A)) : ℝ) / (n : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hfin) hn_posR.le
  exact lt_of_lt_of_le hr_lt (le_trans hsum_ge hfin_real)

end MatrixConstruction

end Papers.arxiv_2611_11550

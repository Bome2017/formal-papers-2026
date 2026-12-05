module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonah A. Reeger, Anders R. Johnson, Shelby
   W. Woodrum, "Adaptivity in Local Kernel Based Methods for Approximating Solutions to the
   Poisson Equation", arXiv:2607.14057, https://arxiv.org/abs/2607.14057v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_14057.KernelRegularity
public import PaperLib.NumericalAnalysis.Approximation.PolyharmonicSpline.RbfFd

/-!
# Taylor Remainders, Operator Approximation, and Global Collocation (`arXiv:2607.14057`, Sec. 4)

This module formalizes the multi-index Taylor remainder $R_m[u]$, the interpolation error
identity (`eq:interperror`), the operator collocation theorem (`thm:Lapprox` / `eq:PDExkreduced`),
the global collocation linear system $D_{n,m}\mathbf{u} = \mathbf{f} + \mathbf{r}_{n,m}$ and
forward error formula (`eq:forwarderror`), the link to `RadialBasis.rbfFdGlobalMatrix`, and the
row-wise active differential order $|\boldsymbol{\alpha}_{k,*}|$ and scaling matrix $G_n$ used in
Sections 5–7 of *"Adaptivity in Local Kernel Based Methods for Approximating Solutions to the
Poisson Equation"* (`arXiv:2607.14057`).

## Main declarations

* `Papers.arxiv_2607_14057.taylorRemainderCoeff`, `taylorRemainder`,
  `sub_taylorPolyWithin_eq_taylorRemainder`: integral-form multi-index Taylor remainder $R_m[u]$.
* `Papers.arxiv_2607_14057.partialDeriv_shiftedMonomial_self`:
  $\partial^{\boldsymbol{\alpha}} (\mathbf{x}-\mathbf{x}_k)^{\boldsymbol{\beta}}|_{\mathbf{x}_k}
  = \delta_{\boldsymbol{\alpha}\boldsymbol{\beta}}\,\boldsymbol{\alpha}!$.
* `Papers.arxiv_2607_14057.interpError_eq_taylorRemainder_sub` (`eq:interperror`):
  $s_{k,n,m}[u](\mathbf{x}) - u(\mathbf{x}) =
  s_{k,n,m}[R_m[u]](\mathbf{x}) - R_m[u](\mathbf{x})$.
* `Papers.arxiv_2607_14057.thm_Lapprox` (`thm:Lapprox`, `eq:PDExkreduced`):
  $\sum_{j=1}^n (\mathcal{L}\psi_{k,n,m,j})(\mathbf{x}_k)u(\mathbf{x}_{k,j}) =
  f(\mathbf{x}_k) + (\mathcal{L}s_{k,n,m}[R_m[u]])(\mathbf{x}_k)$.
* `Papers.arxiv_2607_14057.globalCollocMatrix`, `globalTruncationVec`, `globalCollocApprox`,
  `globalCollocMatrix_mulVec_eq`, `forwardError_eq_inv_mulVec`:
  global matrix $D_{n,m}$, residual $\mathbf{r}_{n,m}$, and forward error (`eq:forwarderror`).
* `Papers.arxiv_2607_14057.maxActiveOrder`, `rowScaleMatrix`, `inv_eq_inv_rowScale_mul`:
  active order $|\boldsymbol{\alpha}_{k,*}|$ and diagonal scaling $G_n$.

## Source correspondence

* `main.tex` (`\label{sec:PDESolution}`, L327–383;
  `\label{sec:MatInverse}`, L545–548).
-/

public section

namespace Papers.arxiv_2607_14057

open Set Function Filter Metric Laplacian
open scoped Matrix RealInnerProductSpace Topology ContDiff

/-! ### 1. Combinatorial and Monomial Derivative Identities -/

section MonomialCalculus

/-- Fiber cardinality of coordinate words with multi-index `α`: the number of words
`w : Fin k → Fin d` whose letter counts equal `α` multiplied by `α!` equals `k!`. -/
theorem card_filter_wordMultiIndex_mul_factorial {d k : ℕ}
    (α : RadialBasis.MultiIndex d k) :
    (Finset.univ.filter fun w : Fin k → Fin d ↦ RadialBasis.wordMultiIndex w = α).card *
      multiIndexFactorial α.1 = k.factorial := by
  classical
  let w0 : Fin k → Fin d := RadialBasis.multiIndexWord α
  let S : Set (Fin k → Fin d) := {w | RadialBasis.wordMultiIndex w = α}
  let Φ : Equiv.Perm (Fin k) → S := fun σ ↦
    ⟨w0 ∘ σ, by
      ext i
      rw [RadialBasis.wordMultiIndex_apply, ← RadialBasis.card_filter_multiIndexWord_eq α i]
      refine Finset.card_bij (fun r _ ↦ σ r) ?_ ?_ ?_
      · intro r hr
        simpa [w0] using (Finset.mem_filter.mp hr).2
      · intro r₁ _ r₂ _ h
        exact σ.injective h
      · intro s hs
        refine ⟨σ.symm s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, σ.apply_symm_apply s⟩
        simpa [w0] using (Finset.mem_filter.mp hs).2⟩
  let Fib := ∀ i : Fin d, Equiv.Perm {r : Fin k // w0 r = i}
  let stabEquiv : {σ : Equiv.Perm (Fin k) // w0 ∘ σ = w0} ≃ Fib :=
    { toFun := fun σ i ↦
        { toFun := fun ⟨r, hr⟩ ↦ ⟨σ.1 r, by
            simpa [Function.comp_apply] using (congrFun σ.2 r).trans hr⟩
          invFun := fun ⟨r, hr⟩ ↦ ⟨σ.1.symm r, by
            have h := congrFun σ.2 (σ.1.symm r)
            rw [Function.comp_apply, Equiv.apply_symm_apply] at h
            exact h.symm.trans hr⟩
          left_inv := fun ⟨r, _⟩ ↦ Subtype.ext (σ.1.symm_apply_apply r)
          right_inv := fun ⟨r, _⟩ ↦ Subtype.ext (σ.1.apply_symm_apply r) }
      invFun := fun g ↦
        ⟨(Equiv.sigmaFiberEquiv w0).symm.trans
          ((Equiv.sigmaCongrRight g).trans (Equiv.sigmaFiberEquiv w0)), by
          funext r
          change w0 ((g (w0 r) ⟨r, rfl⟩).1) = w0 r
          exact (g (w0 r) ⟨r, rfl⟩).2⟩
      left_inv := fun σ ↦ by
        ext r
        simp [Equiv.sigmaFiberEquiv]
      right_inv := fun g ↦ by
        ext i ⟨r, hr⟩
        subst hr
        simp [Equiv.sigmaFiberEquiv] }
  have hfib_card : ∀ w : S, Fintype.card {σ : Equiv.Perm (Fin k) // Φ σ = w} =
      multiIndexFactorial α.1 := fun w ↦ by
    obtain ⟨σ₀, hσ₀⟩ := RadialBasis.exists_perm_word_eq_multiIndexWord_comp w.1
    have hw_eq : w.1 = w0 ∘ σ₀ := by
      have hwα : RadialBasis.wordMultiIndex w.1 = α := w.2
      simpa [w0, hwα] using hσ₀
    let eShift : {σ : Equiv.Perm (Fin k) // Φ σ = w} ≃
        {τ : Equiv.Perm (Fin k) // w0 ∘ τ = w0} :=
      { toFun := fun σ ↦ ⟨σ.1 * σ₀⁻¹, by
          funext r
          have h1 : w0 (σ.1 (σ₀⁻¹ r)) = w.1 (σ₀⁻¹ r) :=
            congrFun (congrArg Subtype.val σ.2) (σ₀⁻¹ r)
          have h2 : w.1 (σ₀⁻¹ r) = w0 r := by
            rw [hw_eq, Function.comp_apply, Equiv.Perm.inv_def, σ₀.apply_symm_apply]
          dsimp [Equiv.Perm.mul_apply]
          exact h1.trans h2⟩
        invFun := fun τ ↦ ⟨τ.1 * σ₀, Subtype.ext (by
          funext r
          have h1 : w0 (τ.1 (σ₀ r)) = w0 (σ₀ r) := congrFun τ.2 (σ₀ r)
          dsimp [Φ, Equiv.Perm.mul_apply]
          rw [hw_eq]
          exact h1)⟩
        left_inv := fun σ ↦ Subtype.ext (by ext r; simp)
        right_inv := fun τ ↦ Subtype.ext (by ext r; simp) }
    rw [Fintype.card_congr (eShift.trans stabEquiv), Fintype.card_pi, multiIndexFactorial_def]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Fintype.card_perm, Fintype.card_subtype]
    congr 1
    exact RadialBasis.card_filter_multiIndexWord_eq α i
  have hperm := Fintype.card_congr (Equiv.sigmaFiberEquiv Φ)
  rw [Fintype.card_sigma, Fintype.card_perm, Fintype.card_fin] at hperm
  simp_rw [hfib_card, Finset.sum_const, smul_eq_mul] at hperm
  have hS : (Finset.univ : Finset S).card =
      (Finset.univ.filter fun w : Fin k → Fin d ↦ RadialBasis.wordMultiIndex w = α).card := by
    rw [Finset.card_univ, Fintype.card_subtype]
    rfl
  rw [hS] at hperm
  exact hperm

private lemma fderiv_euclideanMonomial_single {d : ℕ} (β : Fin d → ℕ)
    (z : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    fderiv ℝ (RadialBasis.euclideanMonomial d β) z (EuclideanSpace.single j (1 : ℝ)) =
      (β j : ℝ) * RadialBasis.euclideanMonomial d (Function.update β j (β j - 1)) z := by
  let rest : ℝ := ∏ i ∈ Finset.univ.erase j, (z i) ^ (β i)
  have hline : (fun t : ℝ ↦ RadialBasis.euclideanMonomial d β
      (z + t • EuclideanSpace.single j (1 : ℝ))) =
      fun t : ℝ ↦ (z j + t) ^ (β j) * rest := by
    ext t
    rw [RadialBasis.euclideanMonomial_def,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    congr 1
    · simp
    · refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hij : i ≠ j := (Finset.mem_erase.mp hi).1
      simp [hij]
  have hd : HasDerivAt (fun t : ℝ ↦ (z j + t) ^ (β j) * rest)
      ((β j : ℝ) * (z j) ^ (β j - 1) * rest) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ z j + t) 1 0 := (hasDerivAt_id 0).const_add (z j)
    have h2 : HasDerivAt (fun t : ℝ ↦ (z j + t) ^ (β j))
        ((β j : ℝ) * (z j + 0) ^ (β j - 1) * 1) 0 := h1.pow (β j)
    simpa using h2.mul_const rest
  have hfd : HasDerivAt (fun t : ℝ ↦ RadialBasis.euclideanMonomial d β
      (z + t • EuclideanSpace.single j (1 : ℝ)))
      (fderiv ℝ (RadialBasis.euclideanMonomial d β) z (EuclideanSpace.single j (1 : ℝ))) 0 := by
    have hdiff := (RadialBasis.contDiff_euclideanMonomial d β 1).differentiable (by simp) z
    have hline_deriv : HasDerivAt (fun t : ℝ ↦ z + t • EuclideanSpace.single j (1 : ℝ))
        (EuclideanSpace.single j (1 : ℝ)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single j (1 : ℝ))).const_add z
    have hz0 : z + (0 : ℝ) • EuclideanSpace.single j (1 : ℝ) = z := by simp
    have hfd0 : HasFDerivAt (RadialBasis.euclideanMonomial d β)
        (fderiv ℝ (RadialBasis.euclideanMonomial d β) z)
        (z + (0 : ℝ) • EuclideanSpace.single j (1 : ℝ)) := by
      rw [hz0]
      exact hdiff.hasFDerivAt
    exact hfd0.comp_hasDerivAt 0 hline_deriv
  rw [hline] at hfd
  rw [hfd.unique hd]
  by_cases hbj : β j = 0
  · simp [hbj]
  · rw [mul_assoc]
    congr 1
    rw [RadialBasis.euclideanMonomial_def,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    congr 1
    · simp
    · refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hij : i ≠ j := (Finset.mem_erase.mp hi).1
      simp [Function.update_of_ne hij]

private lemma coordinateDeriv_euclideanMonomial {d : ℕ} :
    ∀ (w : List (Fin d)) (β : Fin d → ℕ) (z : EuclideanSpace ℝ (Fin d)),
      TauCeti.coordinateDeriv w (RadialBasis.euclideanMonomial d β) z =
        (∏ i : Fin d, ((β i).descFactorial (w.count i) : ℝ)) *
          RadialBasis.euclideanMonomial d (fun i ↦ β i - w.count i) z
  | [], β, z => by
    simp [TauCeti.coordinateDeriv_nil]
  | j :: js, β, z => by
    have ihfun : TauCeti.coordinateDeriv js (RadialBasis.euclideanMonomial d β) =
        fun y ↦ (∏ i : Fin d, ((β i).descFactorial (js.count i) : ℝ)) *
          RadialBasis.euclideanMonomial d (fun i ↦ β i - js.count i) y :=
      funext fun y ↦ coordinateDeriv_euclideanMonomial js β y
    rw [TauCeti.coordinateDeriv_cons, ihfun]
    let C : ℝ := ∏ i : Fin d, ((β i).descFactorial (js.count i) : ℝ)
    let γ : Fin d → ℕ := fun i ↦ β i - js.count i
    have hsmul : fderiv ℝ (fun y ↦ C * RadialBasis.euclideanMonomial d γ y) z =
        C • fderiv ℝ (RadialBasis.euclideanMonomial d γ) z := by
      have hd : DifferentiableAt ℝ (RadialBasis.euclideanMonomial d γ) z :=
        (RadialBasis.contDiff_euclideanMonomial d γ 1).differentiable (by simp) z
      exact fderiv_const_mul hd C
    rw [hsmul, smul_apply, smul_eq_mul, fderiv_euclideanMonomial_single]
    have hupd : Function.update γ j (γ j - 1) = fun i ↦ β i - (j :: js).count i := by
      ext i
      by_cases hij : i = j
      · subst hij; simp [γ, List.count_cons_self]; omega
      · simp [γ, hij, List.count_cons_of_ne (Ne.symm hij)]
    rw [hupd, ← mul_assoc]
    congr 1
    have hprod_split :
        (∏ i : Fin d, ((β i).descFactorial ((j :: js).count i) : ℝ)) =
          ((β j).descFactorial (js.count j + 1) : ℝ) *
            ∏ i ∈ Finset.univ.erase j, ((β i).descFactorial (js.count i) : ℝ) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      congr 1
      · simp [List.count_cons_self]
      · refine Finset.prod_congr rfl fun i hi ↦ ?_
        have hij : i ≠ j := (Finset.mem_erase.mp hi).1
        simp [List.count_cons_of_ne (Ne.symm hij)]
    have hprod_C :
        C * (γ j : ℝ) = ((β j).descFactorial (js.count j) * γ j : ℕ) *
          ∏ i ∈ Finset.univ.erase j, ((β i).descFactorial (js.count i) : ℝ) := by
      dsimp [C]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      push_cast
      ring
    rw [hprod_split, hprod_C]
    congr 1
    exact_mod_cast (by
      rw [Nat.descFactorial_succ, mul_comm] :
        (β j).descFactorial (js.count j) * (β j - js.count j) =
          (β j).descFactorial (js.count j + 1))

/-- Exact derivative of a shifted monomial at its center (`main.tex:437`):
$\partial^{\boldsymbol{\alpha}} (\mathbf{x} - \mathbf{x}_k)^{\boldsymbol{\beta}}|_{\mathbf{x}_k}
= \boldsymbol{\alpha}!$ if $\boldsymbol{\alpha} = \boldsymbol{\beta}$ and $0$ otherwise. -/
theorem partialDeriv_shiftedMonomial_self {d : ℕ} (α β : Fin d → ℕ)
    (xCenter : EuclideanSpace ℝ (Fin d)) :
    partialDeriv α (shiftedMonomial xCenter β) xCenter =
      if α = β then (multiIndexFactorial α : ℝ) else 0 := by
  have hfun : shiftedMonomial xCenter β =
      fun z ↦ RadialBasis.euclideanMonomial d β (z + (-xCenter)) := funext fun z ↦ by
    rw [shiftedMonomial_apply, RadialBasis.euclideanMonomial_def]
    simp_rw [sub_eq_add_neg]
    rfl
  rw [partialDeriv_def, hfun, iteratedFDeriv_comp_add_right]
  simp only [add_neg_cancel]
  have hcd := TauCeti.coordinateDeriv_ofFn_eq_iteratedFDeriv
    (RadialBasis.multiIndexWord ⟨α, rfl⟩)
    ((RadialBasis.contDiff_euclideanMonomial d β ⊤).of_le le_top) 0
  rw [← hcd, coordinateDeriv_euclideanMonomial]
  have hcount : ∀ i : Fin d, (List.ofFn (RadialBasis.multiIndexWord ⟨α, rfl⟩)).count i = α i := by
    intro i
    have hcard := RadialBasis.card_filter_multiIndexWord_eq ⟨α, rfl⟩ i
    dsimp only at hcard
    rw [List.count_eq_countP, List.countP_ofFn, ← hcard]
    congr 1
  simp_rw [hcount]
  by_cases hab : α = β
  · subst hab
    simp [multiIndexFactorial_def, Nat.descFactorial_self, RadialBasis.euclideanMonomial_def]
  · have hzero : (∏ i : Fin d, ((β i).descFactorial (α i) : ℝ)) *
        RadialBasis.euclideanMonomial d (fun i ↦ β i - α i) 0 = 0 := by
      have hex : ∃ i : Fin d, α i ≠ β i := by
        by_contra h
        push Not at h
        exact hab (funext h)
      obtain ⟨i₀, hi₀⟩ := hex
      rcases lt_or_gt_of_ne hi₀ with hlt | hgt
      · have hne : β i₀ - α i₀ ≠ 0 := by omega
        have hmon : RadialBasis.euclideanMonomial d (fun i ↦ β i - α i) 0 = 0 := by
          rw [RadialBasis.euclideanMonomial_def]
          exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [zero_pow hne])
        rw [hmon, mul_zero]
      · have hdesc : (β i₀).descFactorial (α i₀) = 0 :=
          Nat.descFactorial_eq_zero_iff_lt.mpr hgt
        have hprod : (∏ i : Fin d, ((β i).descFactorial (α i) : ℝ)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hdesc])
        rw [hprod, zero_mul]
    simpa [hab] using hzero

end MonomialCalculus

/-! ### 2. Taylor Remainder and Operator Approximation (`thm:Lapprox`) -/

section TaylorAndApprox

/-- Integral coefficient $I_{k,\boldsymbol{\alpha}}[u](\mathbf{x}) = \int_0^1
(\partial^{\boldsymbol{\alpha}} u)(\mathbf{x}_k + t(\mathbf{x} - \mathbf{x}_k))
(1 - t)^{|\boldsymbol{\alpha}| - 1}\,dt$ (`main.tex:339`). -/
noncomputable def taylorRemainderCoeff {d : ℕ} (xCenter : EuclideanSpace ℝ (Fin d))
    (α : Fin d → ℕ) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ t in (0 : ℝ)..1,
    partialDeriv α u (xCenter + t • (z - xCenter)) * (1 - t) ^ (multiIndexOrder α - 1)

/-- Definitional formula for `taylorRemainderCoeff`. -/
theorem taylorRemainderCoeff_def {d : ℕ} (xCenter : EuclideanSpace ℝ (Fin d))
    (α : Fin d → ℕ) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    taylorRemainderCoeff xCenter α u z =
      ∫ t in (0 : ℝ)..1,
        partialDeriv α u (xCenter + t • (z - xCenter)) *
          (1 - t) ^ (multiIndexOrder α - 1) := by
  rfl

/-- Multi-index Taylor remainder term $R_m[u](\mathbf{x}) = \sum_{|\boldsymbol{\alpha}| = m + 1}
\frac{m + 1}{\boldsymbol{\alpha}!} I_{k,\boldsymbol{\alpha}}[u](\mathbf{x})
(\mathbf{x} - \mathbf{x}_k)^{\boldsymbol{\alpha}}$ (`main.tex:335`). -/
noncomputable def taylorRemainder {d : ℕ} (m : ℕ) (xCenter : EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ α : RadialBasis.MultiIndex d (m + 1),
    ((m + 1 : ℕ) : ℝ) / (multiIndexFactorial α.1 : ℝ) *
      taylorRemainderCoeff xCenter α.1 u z * shiftedMonomial xCenter α.1 z

/-- Definitional formula for `taylorRemainder`. -/
theorem taylorRemainder_def {d : ℕ} (m : ℕ) (xCenter : EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    taylorRemainder m xCenter u z =
      ∑ α : RadialBasis.MultiIndex d (m + 1),
        ((m + 1 : ℕ) : ℝ) / (multiIndexFactorial α.1 : ℝ) *
          taylorRemainderCoeff xCenter α.1 u z * shiftedMonomial xCenter α.1 z := by
  rfl

private lemma iteratedFDerivWithin_multiIndex_cast {d k n : ℕ} (h : n = k)
    {U : Set (EuclideanSpace ℝ (Fin d))} (α : RadialBasis.MultiIndex d k)
    (β : RadialBasis.MultiIndex d n) (hval : β.1 = α.1) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    iteratedFDerivWithin ℝ n u U y
        (fun r ↦ EuclideanSpace.single (RadialBasis.multiIndexWord β r) 1) =
      iteratedFDerivWithin ℝ k u U y
        (fun r ↦ EuclideanSpace.single (RadialBasis.multiIndexWord α r) 1) := by
  subst h
  have heq : β = α := Subtype.ext hval
  subst heq
  rfl

private lemma partialDeriv_eq_multiDerivWithin {d k : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (α : RadialBasis.MultiIndex d k) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ U) (hu : ContDiffAt ℝ k u y) :
    partialDeriv α.1 u y = RadialBasis.multiDerivWithin U α u y := by
  rw [partialDeriv_def, RadialBasis.multiDerivWithin_def]
  have hord : ∑ j : Fin d, α.1 j = k := α.2
  have hu' : ContDiffAt ℝ ((∑ j : Fin d, α.1 j : ℕ) : WithTop ℕ∞) u y := by
    rw [hord]
    exact hu
  rw [← iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn hu' hy]
  exact iteratedFDerivWithin_multiIndex_cast hord α ⟨α.1, rfl⟩ rfl u y

private lemma prod_sub_eq_shiftedMonomial {d k : ℕ} (xCenter z : EuclideanSpace ℝ (Fin d))
    (w : Fin k → Fin d) :
    (∏ r : Fin k, (z - xCenter) (w r)) =
      shiftedMonomial xCenter (RadialBasis.wordMultiIndex w).1 z := by
  rw [shiftedMonomial_apply]
  have hpart :
      (∏ r : Fin k, (z - xCenter) (w r)) =
        ∏ i : Fin d, ∏ _ ∈ Finset.univ.filter (fun r : Fin k ↦ w r = i), (z - xCenter) i := by
    rw [← Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := w) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun r hr ↦ ?_
    rw [(Finset.mem_filter.mp hr).2]
  rw [hpart]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Finset.prod_const, RadialBasis.wordMultiIndex_apply, PiLp.sub_apply]

private lemma continuousMultilinearMap_apply_const_eq_sum {d k : ℕ}
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin d)) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    L (fun _ ↦ v) = ∑ w : Fin k → Fin d, (∏ r : Fin k, v (w r)) *
      L (fun r ↦ EuclideanSpace.single (w r) 1) := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hv : (fun _ : Fin k ↦ v) =
      fun _ ↦ ∑ j : Fin d, v j • EuclideanSpace.single j (1 : ℝ) := by
    ext r j
    simpa [b] using congrFun (congrArg WithLp.ofLp ((b.sum_repr v).symm)) j
  conv_lhs => rw [hv, L.map_sum]
  simp only [L.map_smul_univ, smul_eq_mul]

/-- Explicit multi-index expansion of `RadialBasis.taylorPolyWithin m U xCenter u` in terms of
`shiftedMonomial` and `partialDeriv`. -/
theorem taylorPolyWithin_eq_sum_shiftedMonomial {d : ℕ} (m : ℕ)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hconv : Convex ℝ U)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiffOn ℝ m u U)
    {xCenter : EuclideanSpace ℝ (Fin d)} (hx : xCenter ∈ U)
    (z : EuclideanSpace ℝ (Fin d)) :
    RadialBasis.taylorPolyWithin m U xCenter u z =
      ∑ β : MvPolynomial.PrincipalLattice d m,
        ((multiIndexFactorial β.1 : ℝ)⁻¹ * partialDeriv β.1 u xCenter) *
          shiftedMonomial xCenter β.1 z := by
  classical
  rw [RadialBasis.taylorPolyWithin_def]
  have hk_sum : ∀ k ∈ Finset.range (m + 1),
      (k.factorial : ℝ)⁻¹ * iteratedFDerivWithin ℝ k u U xCenter (fun _ ↦ z - xCenter) =
        ∑ α : RadialBasis.MultiIndex d k,
          ((multiIndexFactorial α.1 : ℝ)⁻¹ * partialDeriv α.1 u xCenter) *
            shiftedMonomial xCenter α.1 z := fun k hk ↦ by
    have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have huk : ContDiffOn ℝ k u U := hu.of_le (by exact_mod_cast hk_le)
    have hcd_x : ContDiffAt ℝ k u xCenter := huk.contDiffAt (hU.mem_nhds hx)
    rw [continuousMultilinearMap_apply_const_eq_sum]
    have hterm : ∀ w : Fin k → Fin d,
        (∏ r : Fin k, (z - xCenter) (w r)) *
          iteratedFDerivWithin ℝ k u U xCenter (fun r ↦ EuclideanSpace.single (w r) 1) =
          partialDeriv (RadialBasis.wordMultiIndex w).1 u xCenter *
            shiftedMonomial xCenter (RadialBasis.wordMultiIndex w).1 z := fun w ↦ by
      rw [RadialBasis.iteratedFDerivWithin_single_eq_multiDerivWithin hconv
        ⟨xCenter, hU.interior_eq.symm ▸ hx⟩ huk w hx,
        ← partialDeriv_eq_multiDerivWithin hU _ hx hcd_x,
        prod_sub_eq_shiftedMonomial, mul_comm]
    simp_rw [hterm]
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := fun w : Fin k → Fin d ↦ RadialBasis.wordMultiIndex w) (fun _ _ ↦ Finset.mem_univ _),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hconst : (∑ w with RadialBasis.wordMultiIndex w = α,
        partialDeriv (RadialBasis.wordMultiIndex w).1 u xCenter *
          shiftedMonomial xCenter (RadialBasis.wordMultiIndex w).1 z) =
        ∑ _w with RadialBasis.wordMultiIndex _w = α,
          partialDeriv α.1 u xCenter * shiftedMonomial xCenter α.1 z :=
      Finset.sum_congr rfl fun w hw ↦ by rw [(Finset.mem_filter.mp hw).2]
    rw [hconst, Finset.sum_const, nsmul_eq_mul]
    have hcard := congrArg (Nat.cast (R := ℝ)) (card_filter_wordMultiIndex_mul_factorial α)
    push_cast at hcard
    have hkne : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
    have hane : (multiIndexFactorial α.1 : ℝ) ≠ 0 :=
      by exact_mod_cast (multiIndexFactorial_pos α.1).ne'
    have hdiv : (k.factorial : ℝ)⁻¹ *
        ((Finset.univ.filter fun w : Fin k → Fin d ↦ RadialBasis.wordMultiIndex w = α).card : ℝ) =
        (multiIndexFactorial α.1 : ℝ)⁻¹ := by
      field_simp [hkne, hane]
      linarith
    rw [← mul_assoc, hdiv]
    ring
  rw [Finset.sum_congr rfl hk_sum]
  let φ : (Σ k : Fin (m + 1), RadialBasis.MultiIndex d k.1) → MvPolynomial.PrincipalLattice d m :=
    fun ⟨k, α⟩ ↦ ⟨α.1, by rw [α.2]; exact Nat.lt_succ_iff.mp k.isLt⟩
  have hbij : (∑ k ∈ Finset.range (m + 1), ∑ α : RadialBasis.MultiIndex d k,
        ((multiIndexFactorial α.1 : ℝ)⁻¹ * partialDeriv α.1 u xCenter) *
          shiftedMonomial xCenter α.1 z) =
      ∑ p : (Σ k : Fin (m + 1), RadialBasis.MultiIndex d k.1),
        ((multiIndexFactorial p.2.1 : ℝ)⁻¹ * partialDeriv p.2.1 u xCenter) *
          shiftedMonomial xCenter p.2.1 z := by
    rw [← Fin.sum_univ_eq_sum_range, Fintype.sum_sigma]
  rw [hbij]
  refine Finset.sum_bij (fun p _ ↦ φ p) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ (fun _ _ ↦ rfl)
  · rintro ⟨k₁, α₁⟩ _ ⟨k₂, α₂⟩ _ h
    have hval : α₁.1 = α₂.1 := congrArg Subtype.val h
    have hk : k₁ = k₂ := Fin.ext (by rw [← α₁.2, ← α₂.2, hval])
    subst hk
    congr 1
    exact Subtype.ext hval
  · intro β _
    refine ⟨⟨⟨∑ j : Fin d, β.1 j, Nat.lt_succ_iff.mpr β.2⟩, ⟨β.1, rfl⟩⟩,
      Finset.mem_univ _, Subtype.ext rfl⟩

/-- Exact multi-index Taylor remainder identity on an open convex set `U`:
$u(\mathbf{x}) - T_m^U[u; \mathbf{x}_k](\mathbf{x}) = R_m[u](\mathbf{x})$ (`main.tex:335–339`). -/
theorem sub_taylorPolyWithin_eq_taylorRemainder {d : ℕ} (m : ℕ)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hconv : Convex ℝ U)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiffOn ℝ (m + 1) u U)
    {xCenter z : EuclideanSpace ℝ (Fin d)} (hx : xCenter ∈ U) (hz : z ∈ U) :
    u z - RadialBasis.taylorPolyWithin m U xCenter u z = taylorRemainder m xCenter u z := by
  classical
  have hsub := RadialBasis.sub_taylorPolyWithin_eq_integral (d := d) (m := m + 1)
    (Nat.le_add_left 1 m) hconv ⟨xCenter, hU.interior_eq.symm ▸ hx⟩ hu hx hz
  simp only [Nat.add_sub_cancel] at hsub
  rw [hsub]
  have hintegrand : Set.EqOn
      (fun t : ℝ ↦ (1 - t) ^ m *
        iteratedFDerivWithin ℝ (m + 1) u U (xCenter + t • (z - xCenter)) (fun _ ↦ z - xCenter))
      (fun t : ℝ ↦ ∑ w : Fin (m + 1) → Fin d,
        shiftedMonomial xCenter (RadialBasis.wordMultiIndex w).1 z *
          (partialDeriv (RadialBasis.wordMultiIndex w).1 u (xCenter + t • (z - xCenter)) *
            (1 - t) ^ m))
      (Set.uIcc (0 : ℝ) 1) := fun t ht ↦ by
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hxt : xCenter + t • (z - xCenter) ∈ U := hconv.add_smul_sub_mem hx hz ht
    have hcd : ContDiffAt ℝ (m + 1) u (xCenter + t • (z - xCenter)) :=
      hu.contDiffAt (hU.mem_nhds hxt)
    dsimp only
    rw [continuousMultilinearMap_apply_const_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [prod_sub_eq_shiftedMonomial,
      RadialBasis.iteratedFDerivWithin_single_eq_multiDerivWithin hconv
        ⟨xCenter, hU.interior_eq.symm ▸ hx⟩ hu w hxt,
      ← partialDeriv_eq_multiDerivWithin hU _ hxt hcd]
    ring
  have hmaps : Set.MapsTo (fun t : ℝ ↦ xCenter + t • (z - xCenter)) (Set.Icc (0 : ℝ) 1) U :=
    fun _ ht ↦ hconv.add_smul_sub_mem hx hz ht
  have hint_term : ∀ w : Fin (m + 1) → Fin d, IntervalIntegrable
      (fun t : ℝ ↦ shiftedMonomial xCenter (RadialBasis.wordMultiIndex w).1 z *
        (partialDeriv (RadialBasis.wordMultiIndex w).1 u (xCenter + t • (z - xCenter)) *
          (1 - t) ^ m))
      MeasureTheory.volume 0 1 := fun w ↦ by
    have hcd_seg : ContinuousOn
        (fun t : ℝ ↦ partialDeriv (RadialBasis.wordMultiIndex w).1 u (xCenter + t • (z - xCenter)))
        (Set.Icc (0 : ℝ) 1) := by
      let α := RadialBasis.wordMultiIndex w
      have heq_on : Set.EqOn
          (fun t : ℝ ↦ partialDeriv α.1 u (xCenter + t • (z - xCenter)))
          (fun t : ℝ ↦ RadialBasis.multiDerivWithin U α u (xCenter + t • (z - xCenter)))
          (Set.Icc (0 : ℝ) 1) := fun t ht ↦ by
        have hxt := hmaps ht
        exact partialDeriv_eq_multiDerivWithin hU α hxt (hu.contDiffAt (hU.mem_nhds hxt))
      have hcont_within : ContinuousOn (RadialBasis.multiDerivWithin U α u) U := by
        have hu' : ContDiffOn ℝ ((m + 1 : ℕ) : WithTop ℕ∞) u U := by simpa using hu
        have hcd := (hu'.continuousOn_iteratedFDerivWithin le_rfl hU.uniqueDiffOn).eval_const
          (fun r ↦ EuclideanSpace.single (RadialBasis.multiIndexWord α r) (1 : ℝ))
        refine hcd.congr fun x _ ↦ ?_
        rw [RadialBasis.multiDerivWithin_def]
      have hcont_comp : ContinuousOn
          (fun t : ℝ ↦ RadialBasis.multiDerivWithin U α u (xCenter + t • (z - xCenter)))
          (Set.Icc (0 : ℝ) 1) :=
        hcont_within.comp
          (by fun_prop : Continuous fun t : ℝ ↦ xCenter + t • (z - xCenter)).continuousOn
          hmaps
      exact hcont_comp.congr heq_on
    have hcont_all : ContinuousOn
        (fun t : ℝ ↦ shiftedMonomial xCenter (RadialBasis.wordMultiIndex w).1 z *
          (partialDeriv (RadialBasis.wordMultiIndex w).1 u (xCenter + t • (z - xCenter)) *
            (1 - t) ^ m))
        (Set.Icc (0 : ℝ) 1) :=
      continuousOn_const.mul
        (hcd_seg.mul (by fun_prop : Continuous fun t : ℝ ↦ (1 - t) ^ m).continuousOn)
    exact (hcont_all.mono (by simp)).intervalIntegrable
  rw [intervalIntegral.integral_congr hintegrand,
    intervalIntegral.integral_finsetSum fun w _ ↦ hint_term w, Finset.mul_sum]
  simp_rw [intervalIntegral.integral_const_mul]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := fun w : Fin (m + 1) → Fin d ↦ RadialBasis.wordMultiIndex w) (fun _ _ ↦ Finset.mem_univ _),
    taylorRemainder_def]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hconst : (∑ w with RadialBasis.wordMultiIndex w = α, (m.factorial : ℝ)⁻¹ *
      (shiftedMonomial xCenter (RadialBasis.wordMultiIndex w).1 z *
        ∫ t in (0 : ℝ)..1, partialDeriv (RadialBasis.wordMultiIndex w).1 u
          (xCenter + t • (z - xCenter)) * (1 - t) ^ m)) =
      ∑ _w with RadialBasis.wordMultiIndex _w = α, (m.factorial : ℝ)⁻¹ *
        (shiftedMonomial xCenter α.1 z *
          ∫ t in (0 : ℝ)..1, partialDeriv α.1 u (xCenter + t • (z - xCenter)) * (1 - t) ^ m) :=
    Finset.sum_congr rfl fun w hw ↦ by rw [(Finset.mem_filter.mp hw).2]
  rw [hconst, Finset.sum_const, nsmul_eq_mul, taylorRemainderCoeff_def]
  have hord : multiIndexOrder α.1 - 1 = m := by
    rw [multiIndexOrder_def, α.2]
    omega
  rw [hord]
  have hcard := congrArg (Nat.cast (R := ℝ)) (card_filter_wordMultiIndex_mul_factorial α)
  push_cast at hcard
  have hmne : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos m).ne'
  have hane : (multiIndexFactorial α.1 : ℝ) ≠ 0 :=
    by exact_mod_cast (multiIndexFactorial_pos α.1).ne'
  have hcoeff : (m.factorial : ℝ)⁻¹ *
      ((Finset.univ.filter fun w : Fin (m + 1) → Fin d ↦
        RadialBasis.wordMultiIndex w = α).card : ℝ) =
      ((m + 1 : ℕ) : ℝ) / (multiIndexFactorial α.1 : ℝ) := by
    have hfac : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ m
    field_simp [hmne, hane]
    linarith [hcard, hfac]
  calc
    ((Finset.univ.filter fun w ↦ RadialBasis.wordMultiIndex w = α).card : ℝ) *
        ((m.factorial : ℝ)⁻¹ *
          (shiftedMonomial xCenter α.1 z *
            ∫ t in (0 : ℝ)..1,
              partialDeriv α.1 u (xCenter + t • (z - xCenter)) * (1 - t) ^ m))
        = ((m.factorial : ℝ)⁻¹ *
            ((Finset.univ.filter fun w ↦ RadialBasis.wordMultiIndex w = α).card : ℝ)) *
            (∫ t in (0 : ℝ)..1,
              partialDeriv α.1 u (xCenter + t • (z - xCenter)) * (1 - t) ^ m) *
            shiftedMonomial xCenter α.1 z := by ring
    _ = ((m + 1 : ℕ) : ℝ) / (multiIndexFactorial α.1 : ℝ) *
          (∫ t in (0 : ℝ)..1,
            partialDeriv α.1 u (xCenter + t • (z - xCenter)) * (1 - t) ^ m) *
          shiftedMonomial xCenter α.1 z := by rw [hcoeff]

/-- **Pointwise interpolation error identity (`eq:interperror`, `main.tex:331`)**:
$s_{k,n,m}[u](\mathbf{x}) - u(\mathbf{x}) = s_{k,n,m}[R_m[u]](\mathbf{x}) - R_m[u](\mathbf{x})$. -/
theorem interpError_eq_taylorRemainder_sub {d ρ m n : ℕ} (h1 : IsCondition1 ρ m)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hconv : Convex ℝ U)
    {xCenter : EuclideanSpace ℝ (Fin d)} (hx : xCenter ∈ U)
    {xLoc : Fin n → EuclideanSpace ℝ (Fin d)} (hxLoc : ∀ j, xLoc j ∈ U)
    (hinj : Function.Injective xLoc) (huni : RadialBasis.IsPolyUnisolventOn d m xLoc)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiffOn ℝ (m + 1) u U)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ U) :
    localInterp d ρ m xCenter xLoc u z - u z =
      localInterp d ρ m xCenter xLoc (taylorRemainder m xCenter u) z -
        taylorRemainder m xCenter u z := by
  rw [isCondition1_iff] at h1
  have hunit_phs : IsUnit (RadialBasis.phsSaddleMatrix d ρ m (fun j ↦ xLoc j - xCenter)) :=
    (RadialBasis.isUnit_phsSaddleMatrix_iff_isPolyUnisolventOn h1.2.1 h1.2.2
      (fun i j hij ↦ hinj (sub_left_inj.mp hij))).mpr
      ((isPolyUnisolventOn_sub_const xCenter xLoc).mpr huni)
  let T : EuclideanSpace ℝ (Fin d) → ℝ := RadialBasis.taylorPolyWithin m U xCenter u
  have hT_mem : T ∈ RadialBasis.euclideanPolySubspace d m :=
    RadialBasis.taylorPolyWithin_mem_euclideanPolySubspace m U xCenter u
  have hT_interp : localInterp d ρ m xCenter xLoc T z = T z :=
    localInterp_eq_of_mem_euclideanPolySubspace xCenter hunit_phs hT_mem z
  have hdecomp_loc : ∀ j : Fin n, u (xLoc j) = T (xLoc j) + taylorRemainder m xCenter u (xLoc j) :=
    fun j ↦ by linarith [sub_taylorPolyWithin_eq_taylorRemainder m hU hconv hu hx (hxLoc j)]
  have hinterp_eq : localInterp d ρ m xCenter xLoc u z =
      localInterp d ρ m xCenter xLoc T z +
        localInterp d ρ m xCenter xLoc (taylorRemainder m xCenter u) z := by
    rw [localInterp_eq_sum_cardinalBasis, localInterp_eq_sum_cardinalBasis,
      localInterp_eq_sum_cardinalBasis, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hdecomp_loc j]
    ring
  have hdecomp_z : u z = T z + taylorRemainder m xCenter u z := by
    linarith [sub_taylorPolyWithin_eq_taylorRemainder m hU hconv hu hx hz]
  rw [hinterp_eq, hT_interp, hdecomp_z]
  ring

/-- Partial derivatives of the degree-`m` Taylor polynomial at `xCenter` match those of `u` up to
order `m`. -/
theorem partialDeriv_taylorPolyWithin_self {d : ℕ} (m : ℕ)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hconv : Convex ℝ U)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiffOn ℝ m u U)
    {xCenter : EuclideanSpace ℝ (Fin d)} (hx : xCenter ∈ U)
    (α' : MvPolynomial.PrincipalLattice d m) :
    partialDeriv α'.1 (RadialBasis.taylorPolyWithin m U xCenter u) xCenter =
      partialDeriv α'.1 u xCenter := by
  have hexp : RadialBasis.taylorPolyWithin m U xCenter u = fun z ↦
      ∑ β : MvPolynomial.PrincipalLattice d m,
        ((multiIndexFactorial β.1 : ℝ)⁻¹ * partialDeriv β.1 u xCenter) *
          shiftedMonomial xCenter β.1 z :=
    funext fun z ↦ taylorPolyWithin_eq_sum_shiftedMonomial m hU hconv hu hx z
  rw [hexp, partialDeriv_finset_sum α'.1 Finset.univ]
  · have hterm : ∀ β : MvPolynomial.PrincipalLattice d m,
        partialDeriv α'.1 (fun z ↦
          ((multiIndexFactorial β.1 : ℝ)⁻¹ * partialDeriv β.1 u xCenter) *
            shiftedMonomial xCenter β.1 z) xCenter =
          if β = α' then partialDeriv α'.1 u xCenter else 0 := fun β ↦ by
      have hcd : ContDiffAt ℝ (multiIndexOrder α'.1) (shiftedMonomial xCenter β.1) xCenter := by
        have hcm : ContDiff ℝ (multiIndexOrder α'.1) (shiftedMonomial xCenter β.1) := by
          have hfn : shiftedMonomial xCenter β.1 =
              fun z ↦ RadialBasis.euclideanMonomial d β.1 (z - xCenter) :=
            funext fun z ↦ by rw [shiftedMonomial_def, RadialBasis.centeredMonomial_def]
          rw [hfn]
          exact (RadialBasis.contDiff_euclideanMonomial d β.1 _).comp
            (contDiff_id.sub contDiff_const)
        exact hcm.contDiffAt
      rw [partialDeriv_smul α'.1 _ hcd, partialDeriv_shiftedMonomial_self]
      by_cases hba : β = α'
      · subst hba
        have hpos : (multiIndexFactorial β.1 : ℝ) ≠ 0 :=
          by exact_mod_cast (multiIndexFactorial_pos β.1).ne'
        rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), ite_eq_left_of_eq_true _ _ (eq_true rfl)]
        field_simp [hpos]
      · have hne : α'.1 ≠ β.1 := fun h ↦ hba (Subtype.ext h.symm)
        simp [hba, hne]
    simp_rw [hterm]
    simp
  · intro β _
    have hcm : ContDiff ℝ (multiIndexOrder α'.1) (fun z ↦
        ((multiIndexFactorial β.1 : ℝ)⁻¹ * partialDeriv β.1 u xCenter) *
          shiftedMonomial xCenter β.1 z) := by
      have hfn : shiftedMonomial xCenter β.1 =
          fun z ↦ RadialBasis.euclideanMonomial d β.1 (z - xCenter) :=
        funext fun z ↦ by rw [shiftedMonomial_def, RadialBasis.centeredMonomial_def]
      refine contDiff_const.mul ?_
      rw [hfn]
      exact (RadialBasis.contDiff_euclideanMonomial d β.1 _).comp (contDiff_id.sub contDiff_const)
    exact hcm.contDiffAt

/-- Application of `linearDiffOp c m` to `RadialBasis.taylorPolyWithin m U xCenter u` at `xCenter`
equals `linearDiffOp c m u xCenter`. -/
theorem linearDiffOp_taylorPolyWithin_self {d : ℕ}
    (c : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℝ) (m : ℕ)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hconv : Convex ℝ U)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiffOn ℝ m u U)
    {xCenter : EuclideanSpace ℝ (Fin d)} (hx : xCenter ∈ U) :
    linearDiffOp c m (RadialBasis.taylorPolyWithin m U xCenter u) xCenter =
      linearDiffOp c m u xCenter := by
  rw [linearDiffOp_def, linearDiffOp_def]
  refine Finset.sum_congr rfl fun α' _ ↦ ?_
  rw [partialDeriv_taylorPolyWithin_self m hU hconv hu hx α']

/-- Expansion of `linearDiffOp c m (localInterp d ρ m xCenter xLoc v) xCenter` over the cardinal
basis weights under order-wise smoothness at `xCenter`. -/
theorem linearDiffOp_localInterp_eq_sum {d ρ m n : ℕ}
    (c : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (xCenter : EuclideanSpace ℝ (Fin d)) (xLoc : Fin n → EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d) → ℝ)
    (hreg : ∀ α' : MvPolynomial.PrincipalLattice d m, c α'.1 xCenter ≠ 0 →
      ∀ j : Fin n,
        ContDiffAt ℝ (multiIndexOrder α'.1) (cardinalBasis d ρ m xCenter xLoc j) xCenter) :
    linearDiffOp c m (localInterp d ρ m xCenter xLoc v) xCenter =
      ∑ j : Fin n, linearDiffOp c m (cardinalBasis d ρ m xCenter xLoc j) xCenter * v (xLoc j) := by
  have hexp : localInterp d ρ m xCenter xLoc v =
      fun z ↦ ∑ j : Fin n, v (xLoc j) * cardinalBasis d ρ m xCenter xLoc j z := by
    ext z
    rw [localInterp_eq_sum_cardinalBasis]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  rw [hexp, linearDiffOp_finset_sum c m Finset.univ]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [linearDiffOp_def, linearDiffOp_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α' _ ↦ ?_
    by_cases hc : c α'.1 xCenter = 0
    · simp [hc]
    · rw [partialDeriv_smul α'.1 (v (xLoc j)) (hreg α' hc j)]
      ring
  · intro α' hc j _
    exact contDiffAt_const.mul (hreg α' hc j)

/-- **Operator collocation identity (`thm:Lapprox`, `eq:PDExkreduced`, `main.tex:342–347`)**:
under Conditions 1–2, `m + 1` smoothness of `u` on an open convex neighborhood `U` of `xCenter`
containing `xLoc`, `linearDiffOp c m u xCenter = f xCenter`, and kernel smoothness at `xCenter` for
the active orders of `c`,
$$\sum_{j=1}^n (\mathcal{L}\psi_{k,n,m,j})(\mathbf{x}_k)u(\mathbf{x}_{k,j})
  = f(\mathbf{x}_k) + (\mathcal{L} s_{k,n,m}[R_m[u]])(\mathbf{x}_k).$$ -/
theorem thm_Lapprox {d ρ m n : ℕ} (h1 : IsCondition1 ρ m)
    (c : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℝ)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hconv : Convex ℝ U)
    {xCenter : EuclideanSpace ℝ (Fin d)} (hx : xCenter ∈ U)
    {xLoc : Fin n → EuclideanSpace ℝ (Fin d)} (hxLoc : ∀ j, xLoc j ∈ U)
    (hinj : Function.Injective xLoc) (huni : RadialBasis.IsPolyUnisolventOn d m xLoc)
    {u f : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiffOn ℝ (m + 1) u U)
    (hpde : linearDiffOp c m u xCenter = f xCenter)
    (hord : ∀ α' : MvPolynomial.PrincipalLattice d m, c α'.1 xCenter ≠ 0 →
      multiIndexOrder α'.1 < ρ ∨ xCenter ∉ Set.range xLoc) :
    ∑ j : Fin n, linearDiffOp c m (cardinalBasis d ρ m xCenter xLoc j) xCenter * u (xLoc j) =
      f xCenter + linearDiffOp c m (localInterp d ρ m xCenter xLoc (taylorRemainder m xCenter u))
        xCenter := by
  rw [isCondition1_iff] at h1
  have hunit_phs : IsUnit (RadialBasis.phsSaddleMatrix d ρ m (fun j ↦ xLoc j - xCenter)) :=
    (RadialBasis.isUnit_phsSaddleMatrix_iff_isPolyUnisolventOn h1.2.1 h1.2.2
      (fun i j hij ↦ hinj (sub_left_inj.mp hij))).mpr
      ((isPolyUnisolventOn_sub_const xCenter xLoc).mpr huni)
  have hreg : ∀ α' : MvPolynomial.PrincipalLattice d m, c α'.1 xCenter ≠ 0 →
      ∀ j : Fin n,
        ContDiffAt ℝ (multiIndexOrder α'.1) (cardinalBasis d ρ m xCenter xLoc j) xCenter :=
    fun α' hc j ↦ contDiffAt_cardinalBasis_of_lt_or_not_mem h1.1 xCenter j (hord α' hc)
  rw [← linearDiffOp_localInterp_eq_sum c xCenter xLoc u hreg]
  let T : EuclideanSpace ℝ (Fin d) → ℝ := RadialBasis.taylorPolyWithin m U xCenter u
  have hT_mem : T ∈ RadialBasis.euclideanPolySubspace d m :=
    RadialBasis.taylorPolyWithin_mem_euclideanPolySubspace m U xCenter u
  have hT_eq : localInterp d ρ m xCenter xLoc T = T :=
    funext fun z ↦ localInterp_eq_of_mem_euclideanPolySubspace xCenter hunit_phs hT_mem z
  have hdecomp_node : ∀ j : Fin n, u (xLoc j) = T (xLoc j) + taylorRemainder m xCenter u (xLoc j) :=
    fun j ↦ by linarith [sub_taylorPolyWithin_eq_taylorRemainder m hU hconv hu hx (hxLoc j)]
  have hinterp_split : localInterp d ρ m xCenter xLoc u =
      fun z ↦ T z + localInterp d ρ m xCenter xLoc (taylorRemainder m xCenter u) z := by
    ext z
    calc
      localInterp d ρ m xCenter xLoc u z
          = ∑ j : Fin n, cardinalBasis d ρ m xCenter xLoc j z *
              (T (xLoc j) + taylorRemainder m xCenter u (xLoc j)) := by
            rw [localInterp_eq_sum_cardinalBasis]
            exact Finset.sum_congr rfl fun j _ ↦ by rw [hdecomp_node j]
      _ = localInterp d ρ m xCenter xLoc T z +
            localInterp d ρ m xCenter xLoc (taylorRemainder m xCenter u) z := by
            simp_rw [localInterp_eq_sum_cardinalBasis, mul_add, Finset.sum_add_distrib]
      _ = T z + localInterp d ρ m xCenter xLoc (taylorRemainder m xCenter u) z := by
            rw [hT_eq]
  have hT_cd : ∀ α' : MvPolynomial.PrincipalLattice d m,
      c α'.1 xCenter ≠ 0 → ContDiffAt ℝ (multiIndexOrder α'.1) T xCenter := fun α' _ ↦ by
    have hfun : T = fun z ↦ ∑ β : MvPolynomial.PrincipalLattice d m,
        ((multiIndexFactorial β.1 : ℝ)⁻¹ * partialDeriv β.1 u xCenter) *
          shiftedMonomial xCenter β.1 z :=
      funext fun z ↦ taylorPolyWithin_eq_sum_shiftedMonomial m hU hconv
        (hu.of_le (by exact_mod_cast Nat.le_succ m)) hx z
    rw [hfun]
    refine ContDiffAt.sum fun β _ ↦ contDiffAt_const.mul ?_
    have hcm : ContDiff ℝ (multiIndexOrder α'.1) (shiftedMonomial xCenter β.1) := by
      have hfn : shiftedMonomial xCenter β.1 =
          fun z ↦ RadialBasis.euclideanMonomial d β.1 (z - xCenter) :=
        funext fun z ↦ by rw [shiftedMonomial_def, RadialBasis.centeredMonomial_def]
      rw [hfn]
      exact (RadialBasis.contDiff_euclideanMonomial d β.1 _).comp (contDiff_id.sub contDiff_const)
    exact hcm.contDiffAt
  have hrem_cd : ∀ α' : MvPolynomial.PrincipalLattice d m, c α'.1 xCenter ≠ 0 →
      ContDiffAt ℝ (multiIndexOrder α'.1)
        (localInterp d ρ m xCenter xLoc (taylorRemainder m xCenter u)) xCenter := fun α' hc ↦ by
    have hfun : localInterp d ρ m xCenter xLoc (taylorRemainder m xCenter u) =
        fun z ↦ ∑ j : Fin n, cardinalBasis d ρ m xCenter xLoc j z *
          taylorRemainder m xCenter u (xLoc j) :=
      funext fun z ↦ localInterp_eq_sum_cardinalBasis d ρ m xCenter xLoc _ z
    rw [hfun]
    exact ContDiffAt.sum fun j _ ↦ (hreg α' hc j).mul contDiffAt_const
  rw [hinterp_split, linearDiffOp_add c m hT_cd hrem_cd,
    linearDiffOp_taylorPolyWithin_self c m hU hconv (hu.of_le (by exact_mod_cast Nat.le_succ m)) hx,
    hpde]

/-- Specialization of `thm_Lapprox` when `m < ρ`: every multi-index of order `≤ m` automatically
has order `< ρ`, so no kernel-order side condition is needed (`main.tex:342–347`). -/
theorem thm_Lapprox_of_lt {d ρ m n : ℕ} (h1 : IsCondition1 ρ m) (hmρ : m < ρ)
    (c : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℝ)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hconv : Convex ℝ U)
    {xCenter : EuclideanSpace ℝ (Fin d)} (hx : xCenter ∈ U)
    {xLoc : Fin n → EuclideanSpace ℝ (Fin d)} (hxLoc : ∀ j, xLoc j ∈ U)
    (hinj : Function.Injective xLoc) (huni : RadialBasis.IsPolyUnisolventOn d m xLoc)
    {u f : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiffOn ℝ (m + 1) u U)
    (hpde : linearDiffOp c m u xCenter = f xCenter) :
    ∑ j : Fin n, linearDiffOp c m (cardinalBasis d ρ m xCenter xLoc j) xCenter * u (xLoc j) =
      f xCenter + linearDiffOp c m (localInterp d ρ m xCenter xLoc (taylorRemainder m xCenter u))
        xCenter :=
  thm_Lapprox h1 c hU hconv hx hxLoc hinj huni hu hpde fun α' _ ↦
    Or.inl (lt_of_le_of_lt (by simpa [multiIndexOrder_def] using α'.2) hmρ)

/-- For any Poisson-type operator combining interior Laplacian (`laplaceCoeff`), Dirichlet boundary
trace (`dirichletCoeff`), and Neumann directional derivative (`neumannCoeff`) with polyharmonic
order `3 ≤ ρ` (such as `ρ = 3` in Section 8), every active multi-index satisfies
`multiIndexOrder α'.1 < ρ` for all polynomial augmentation degrees `m`. -/
theorem activeOrder_lt_of_poisson {d ρ m : ℕ} (hρ : 3 ≤ ρ)
    (normal : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (isInt isDir : EuclideanSpace ℝ (Fin d) → Prop)
    [DecidablePred isInt] [DecidablePred isDir]
    (x : EuclideanSpace ℝ (Fin d)) (α' : MvPolynomial.PrincipalLattice d m)
    (hc : (if isInt x then laplaceCoeff d α'.1 x
      else if isDir x then dirichletCoeff d α'.1 x
      else neumannCoeff normal α'.1 x) ≠ 0) :
    multiIndexOrder α'.1 < ρ := by
  by_cases hi : isInt x
  · simp only [hi, ↓reduceIte] at hc
    have hex : ∃ j : Fin d, α'.1 = Pi.single j 2 := by
      by_contra hnone
      push Not at hnone
      rw [laplaceCoeff_def] at hc
      exact hc (Finset.sum_eq_zero fun j _ ↦ ite_eq_right_of_eq_false _ _ (eq_false (hnone j)))
    obtain ⟨j, hj⟩ := hex
    simp [hj]; omega
  · simp only [hi, ↓reduceIte] at hc
    by_cases hd : isDir x
    · simp only [hd, ↓reduceIte] at hc
      have h0 : α'.1 = 0 := by
        by_contra hne
        exact hc (by simp [dirichletCoeff_def, hne])
      simp [h0]; omega
    · simp only [hd, ↓reduceIte] at hc
      have hex : ∃ i : Fin d, α'.1 = Pi.single i 1 := by
        by_contra hnone
        push Not at hnone
        rw [neumannCoeff_def] at hc
        exact hc (Finset.sum_eq_zero fun i _ ↦ ite_eq_right_of_eq_false _ _ (eq_false (hnone i)))
      obtain ⟨i, hi'⟩ := hex
      simp [hi']; omega

end TaylorAndApprox

/-! ### 3. Global Collocation System, Forward Error, and Row Scaling -/

section GlobalCollocation

/-- Global collocation differentiation matrix $D_{n,m}$ (`main.tex:378`): entry `(k, i)` equals
$(\mathcal{L}\psi_{k,n,m,j})(\mathbf{x}_k)$ summed over local indices `j` mapping to global node
`i` (`stencilIdx k j = i`). When `stencilIdx k` is injective, `[D_{n,m}]_{k, stencilIdx k j} =
(\mathcal{L}\psi_{k,n,m,j})(\mathbf{x}_k)$ and all other entries in row `k` are `0`. -/
noncomputable def globalCollocMatrix {d ρ m N n : ℕ}
    (c : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (xNodes : Fin N → EuclideanSpace ℝ (Fin d))
    (stencilIdx : Fin N → Fin n → Fin N) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun k i ↦ ∑ j : Fin n, if stencilIdx k j = i then
    linearDiffOp c m (cardinalBasis d ρ m (xNodes k) (fun a ↦ xNodes (stencilIdx k a)) j)
      (xNodes k)
    else 0

/-- Definitional formula for `globalCollocMatrix`. -/
theorem globalCollocMatrix_def {d ρ m N n : ℕ}
    (c : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (xNodes : Fin N → EuclideanSpace ℝ (Fin d))
    (stencilIdx : Fin N → Fin n → Fin N) :
    globalCollocMatrix (ρ := ρ) (m := m) c xNodes stencilIdx =
      Matrix.of fun k i ↦ ∑ j : Fin n, if stencilIdx k j = i then
        linearDiffOp c m (cardinalBasis d ρ m (xNodes k) (fun a ↦ xNodes (stencilIdx k a)) j)
          (xNodes k)
        else 0 := by
  rfl

/-- Explicit entry formula when `stencilIdx k` is injective (`main.tex:378`). -/
theorem globalCollocMatrix_apply_of_injective {d ρ m N n : ℕ}
    (c : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (xNodes : Fin N → EuclideanSpace ℝ (Fin d))
    {stencilIdx : Fin N → Fin n → Fin N} {k : Fin N}
    (hinj : Function.Injective (stencilIdx k)) (j : Fin n) :
    globalCollocMatrix (ρ := ρ) (m := m) c xNodes stencilIdx k (stencilIdx k j) =
      linearDiffOp c m (cardinalBasis d ρ m (xNodes k) (fun a ↦ xNodes (stencilIdx k a)) j)
        (xNodes k) := by
  rw [globalCollocMatrix_def, Matrix.of_apply]
  have hsum : (∑ a : Fin n, if stencilIdx k a = stencilIdx k j then
      linearDiffOp c m (cardinalBasis d ρ m (xNodes k) (fun b ↦ xNodes (stencilIdx k b)) a)
        (xNodes k)
      else 0) =
      ∑ a : Fin n, if a = j then
        linearDiffOp c m (cardinalBasis d ρ m (xNodes k) (fun b ↦ xNodes (stencilIdx k b)) a)
          (xNodes k)
      else 0 := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp [hinj.eq_iff]
  rw [hsum]
  simp

/-- Row action `(D_{n,m} *ᵥ v) k = ∑ j, (L ψ_{k,n,m,j})(x_k) * v (x_{k,j})`. -/
theorem globalCollocMatrix_mulVec {d ρ m N n : ℕ}
    (c : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (xNodes : Fin N → EuclideanSpace ℝ (Fin d))
    (stencilIdx : Fin N → Fin n → Fin N) (v : Fin N → ℝ) (k : Fin N) :
    (globalCollocMatrix (ρ := ρ) (m := m) c xNodes stencilIdx *ᵥ v) k =
      ∑ j : Fin n,
        linearDiffOp c m (cardinalBasis d ρ m (xNodes k) (fun a ↦ xNodes (stencilIdx k a)) j)
          (xNodes k) * v (stencilIdx k j) := by
  rw [Matrix.mulVec, dotProduct]
  simp only [globalCollocMatrix_def, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcond : ∀ i : Fin N,
      (if stencilIdx k j = i then
        linearDiffOp c m (cardinalBasis d ρ m (xNodes k) (fun a ↦ xNodes (stencilIdx k a)) j)
          (xNodes k) else 0) * v i =
      if i = stencilIdx k j then
        linearDiffOp c m (cardinalBasis d ρ m (xNodes k) (fun a ↦ xNodes (stencilIdx k a)) j)
          (xNodes k) * v i else 0 := fun i ↦ by
    by_cases hi : i = stencilIdx k j
    · subst hi; simp
    · simp [hi, Ne.symm hi]
  simp_rw [hcond]
  simp

/-- Truncation residual vector $[\mathbf{r}_{n,m}]_k =
(\mathcal{L} s_{k,n,m}[R_m[u]])(\mathbf{x}_k)$ (`main.tex:376`). -/
noncomputable def globalTruncationVec {d ρ m N n : ℕ}
    (c : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (xNodes : Fin N → EuclideanSpace ℝ (Fin d))
    (stencilIdx : Fin N → Fin n → Fin N) (u : EuclideanSpace ℝ (Fin d) → ℝ) : Fin N → ℝ :=
  fun k ↦ linearDiffOp c m
    (localInterp d ρ m (xNodes k) (fun a ↦ xNodes (stencilIdx k a))
      (taylorRemainder m (xNodes k) u))
    (xNodes k)

/-- Definitional formula for `globalTruncationVec`. -/
theorem globalTruncationVec_def {d ρ m N n : ℕ}
    (c : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (xNodes : Fin N → EuclideanSpace ℝ (Fin d))
    (stencilIdx : Fin N → Fin n → Fin N) (u : EuclideanSpace ℝ (Fin d) → ℝ) (k : Fin N) :
    globalTruncationVec (ρ := ρ) (m := m) c xNodes stencilIdx u k =
      linearDiffOp c m
        (localInterp d ρ m (xNodes k) (fun a ↦ xNodes (stencilIdx k a))
          (taylorRemainder m (xNodes k) u))
        (xNodes k) := by
  rfl

/-- Collocation approximation $\mathbf{u}_{n,m} = D_{n,m}^{-1}\mathbf{f}$ (`main.tex:380`). -/
noncomputable def globalCollocApprox {N : ℕ} (D : Matrix (Fin N) (Fin N) ℝ)
    (fNode : Fin N → ℝ) : Fin N → ℝ :=
  D⁻¹ *ᵥ fNode

/-- Definitional formula for `globalCollocApprox`. -/
theorem globalCollocApprox_def {N : ℕ} (D : Matrix (Fin N) (Fin N) ℝ) (fNode : Fin N → ℝ) :
    globalCollocApprox D fNode = D⁻¹ *ᵥ fNode := by
  rfl

/-- **Global PDE collocation identity (`main.tex:376`)**:
$D_{n,m} \mathbf{u} = \mathbf{f} + \mathbf{r}_{n,m}$. -/
theorem globalCollocMatrix_mulVec_eq {d ρ m N n : ℕ} (h1 : IsCondition1 ρ m)
    (c : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℝ)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hconv : Convex ℝ U)
    {xNodes : Fin N → EuclideanSpace ℝ (Fin d)} (hxNodes : ∀ k, xNodes k ∈ U)
    (hinjNodes : Function.Injective xNodes)
    {stencilIdx : Fin N → Fin n → Fin N}
    (hinjStencil : ∀ k, Function.Injective (stencilIdx k))
    (huni : ∀ k, RadialBasis.IsPolyUnisolventOn d m (fun a ↦ xNodes (stencilIdx k a)))
    {u f : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiffOn ℝ (m + 1) u U)
    (hpde : ∀ k, linearDiffOp c m u (xNodes k) = f (xNodes k))
    (hord : ∀ k, ∀ α' : MvPolynomial.PrincipalLattice d m, c α'.1 (xNodes k) ≠ 0 →
      multiIndexOrder α'.1 < ρ ∨ xNodes k ∉ Set.range (fun a ↦ xNodes (stencilIdx k a))) :
    globalCollocMatrix (ρ := ρ) (m := m) c xNodes stencilIdx *ᵥ (fun k ↦ u (xNodes k)) =
      (fun k ↦ f (xNodes k)) + globalTruncationVec (ρ := ρ) (m := m) c xNodes stencilIdx u := by
  ext k
  rw [globalCollocMatrix_mulVec, Pi.add_apply, globalTruncationVec_def]
  exact thm_Lapprox h1 c hU hconv (hxNodes k) (fun a ↦ hxNodes (stencilIdx k a))
    (hinjNodes.comp (hinjStencil k)) (huni k) hu (hpde k) (hord k)

/-- **Forward error formula (`eq:forwarderror`, `main.tex:382`)**: whenever $D_{n,m}$ is
invertible and $D_{n,m}\mathbf{u} = \mathbf{f} + \mathbf{r}_{n,m}$,
$\mathbf{u} - \mathbf{u}_{n,m} = D_{n,m}^{-1}\mathbf{r}_{n,m}$. -/
theorem forwardError_eq_inv_mulVec {N : ℕ} {D : Matrix (Fin N) (Fin N) ℝ} (hD : IsUnit D)
    {uNode fNode rNode : Fin N → ℝ} (hsys : D *ᵥ uNode = fNode + rNode) :
    uNode - globalCollocApprox D fNode = D⁻¹ *ᵥ rNode := by
  rw [globalCollocApprox_def]
  have hmul : D *ᵥ (uNode - D⁻¹ *ᵥ fNode) = rNode := by
    rw [Matrix.mulVec_sub, hsys, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hD), Matrix.one_mulVec]
    ring
  calc
    uNode - D⁻¹ *ᵥ fNode = (D⁻¹ * D) *ᵥ (uNode - D⁻¹ *ᵥ fNode) := by
      rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hD), Matrix.one_mulVec]
    _ = D⁻¹ *ᵥ rNode := by rw [← Matrix.mulVec_mulVec, hmul]

/-- Identification of `globalCollocMatrix` with `PaperLib`'s `RadialBasis.rbfFdGlobalMatrix`
for a Poisson-Dirichlet splitting (`ρ = 3`, `2 ≤ m`, interior Laplace + boundary identity). -/
theorem globalCollocMatrix_eq_rbfFdGlobalMatrix {d m N n : ℕ} (hm : 2 ≤ m)
    (isInterior : Fin N → Prop) [DecidablePred isInterior]
    {xNodes : Fin N → EuclideanSpace ℝ (Fin d)} (hinjNodes : Function.Injective xNodes)
    (stencilIdx : Fin N → Fin n → Fin N)
    (hunit : ∀ k, IsUnit (RadialBasis.phsSaddleMatrix d 3 m
      (fun a ↦ xNodes (stencilIdx k a) - xNodes k)))
    (hcenter : ∀ k, ¬ isInterior k → ∃ j₀ : Fin n, stencilIdx k j₀ = k) :
    let c : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℝ :=
      fun α x ↦ if ∃ k, isInterior k ∧ xNodes k = x then laplaceCoeff d α x
        else dirichletCoeff d α x
    let W : Fin N → Fin N → ℝ := fun k i ↦ ∑ j : Fin n, if stencilIdx k j = i then
      RadialBasis.phsLaplacianWeights d 3 m (fun a ↦ xNodes (stencilIdx k a)) (xNodes k) j else 0
    globalCollocMatrix (ρ := 3) (m := m) c xNodes stencilIdx =
      RadialBasis.rbfFdGlobalMatrix isInterior W := by
  intro c W
  ext k i
  rw [globalCollocMatrix_def, Matrix.of_apply, RadialBasis.rbfFdGlobalMatrix_def]
  by_cases hk : isInterior k
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hk)]
    dsimp [W]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : stencilIdx k j = i
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hj), ite_eq_left_of_eq_true _ _ (eq_true hj)]
      have hex : ∃ k', isInterior k' ∧ xNodes k' = xNodes k := ⟨k, hk, rfl⟩
      have hcoeff : ∀ α', c α' (xNodes k) = laplaceCoeff d α' (xNodes k) := fun α' ↦ by
        simp [c, hex]
      rw [linearDiffOp_def,
        Finset.sum_congr rfl (fun α' _ ↦ by rw [hcoeff α'.1]), ← linearDiffOp_def,
        linearDiffOp_laplaceCoeff_eq_laplacian hm
          ((contDiff_cardinalBasis_pred (by decide : Odd 3) (xNodes k) _ j).contDiffAt)]
      have hfun : cardinalBasis d 3 m (xNodes k) (fun a ↦ xNodes (stencilIdx k a)) j =
          fun z ↦ RadialBasis.phsCardinalBasis d 3 m
            (fun a ↦ xNodes (stencilIdx k a) - xNodes k) j (z + (-xNodes k)) := by
        ext z
        rw [cardinalBasis_def, sub_eq_add_neg]
      rw [hfun, congrFun (TauCeti.laplacian_comp_add_right _ (-xNodes k)) (xNodes k),
        add_neg_cancel,
        ← RadialBasis.phsLaplacianWeights_eq_laplacian_phsCardinalBasis (hunit k) 0 j]
      have hadd := RadialBasis.phsLaplacianWeights_add (hunit k) (xNodes k) 0 j
      simpa only [sub_add_cancel, zero_add] using hadd.symm
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hj), ite_eq_right_of_eq_false _ _ (eq_false hj)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hk)]
    have hcoeff : ∀ α', c α' (xNodes k) = dirichletCoeff d α' (xNodes k) := fun α' ↦ by
      have hno : ¬ ∃ k', isInterior k' ∧ xNodes k' = xNodes k := by
        rintro ⟨k', hk', heq⟩
        exact hk (hinjNodes heq ▸ hk')
      simp [c, hno]
    have hterm : ∀ j : Fin n,
        (if stencilIdx k j = i then
          linearDiffOp c m
            (cardinalBasis d 3 m (xNodes k) (fun a ↦ xNodes (stencilIdx k a)) j) (xNodes k)
          else 0) =
        if stencilIdx k j = i then
          cardinalBasis d 3 m (xNodes k) (fun a ↦ xNodes (stencilIdx k a)) j (xNodes k)
        else 0 := fun j ↦ by
      by_cases hj : stencilIdx k j = i
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hj), ite_eq_left_of_eq_true _ _ (eq_true hj),
          linearDiffOp_def, Finset.sum_congr rfl (fun α' _ ↦ by rw [hcoeff α'.1]),
          ← linearDiffOp_def, linearDiffOp_dirichletCoeff_eq]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hj), ite_eq_right_of_eq_false _ _ (eq_false hj)]
    simp_rw [hterm]
    obtain ⟨j₀, hj₀⟩ := hcenter k hk
    have hnode : ∀ j : Fin n,
        (if stencilIdx k j = i then
          cardinalBasis d 3 m (xNodes k) (fun a ↦ xNodes (stencilIdx k a)) j (xNodes k)
        else 0) =
        if j = j₀ then (if k = i then (1 : ℝ) else 0) else 0 := fun j ↦ by
      have hx : xNodes k = xNodes (stencilIdx k j₀) := by rw [hj₀]
      have hcb := cardinalBasis_node (d := d) (ρ := 3) (m := m) (xNodes k) (hunit k) j₀ j
      rw [← hx] at hcb
      by_cases hjj : j = j₀
      · subst hjj; simp [hcb, hj₀]
      · simp [hjj, Ne.symm hjj, hcb]
    simp_rw [hnode]
    simp

/-- Maximum active differential order $|\boldsymbol{\alpha}_{k,*}| = \max \{|\boldsymbol{\alpha}'| :
|\boldsymbol{\alpha}'| \le m,\, c_{\boldsymbol{\alpha}'}(\mathbf{x}) \ne 0\}$ (`main.tex:513`). -/
noncomputable def maxActiveOrder {d : ℕ}
    (c : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℝ) (m : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) : ℕ :=
  (Finset.univ.filter fun α' : MvPolynomial.PrincipalLattice d m ↦ c α'.1 x ≠ 0).sup
    fun α' ↦ multiIndexOrder α'.1

/-- Definitional formula for `maxActiveOrder`. -/
theorem maxActiveOrder_def {d : ℕ}
    (c : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℝ) (m : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    maxActiveOrder c m x =
      (Finset.univ.filter fun α' : MvPolynomial.PrincipalLattice d m ↦ c α'.1 x ≠ 0).sup
        fun α' ↦ multiIndexOrder α'.1 := by
  rfl

/-- Every multi-index order is at most `m` when summed in `linearDiffOp c m`, so
`maxActiveOrder c m x ≤ m`. -/
theorem maxActiveOrder_le {d : ℕ}
    (c : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℝ) (m : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    maxActiveOrder c m x ≤ m := by
  rw [maxActiveOrder_def]
  refine Finset.sup_le fun α' _ ↦ ?_
  simpa [multiIndexOrder_def] using α'.2

/-- Any active multi-index satisfies `multiIndexOrder α'.1 ≤ maxActiveOrder c m x`. -/
theorem le_maxActiveOrder_of_ne_zero {d : ℕ}
    {c : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℝ} {m : ℕ}
    {x : EuclideanSpace ℝ (Fin d)} {α' : MvPolynomial.PrincipalLattice d m}
    (hc : c α'.1 x ≠ 0) :
    multiIndexOrder α'.1 ≤ maxActiveOrder c m x := by
  rw [maxActiveOrder_def]
  exact Finset.le_sup (f := fun α' : MvPolynomial.PrincipalLattice d m ↦ multiIndexOrder α'.1)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ α', hc⟩)

/-- For the Dirichlet trace operator, $|\boldsymbol{\alpha}_{k,*}| = 0$. -/
@[simp]
theorem maxActiveOrder_dirichletCoeff (d m : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    maxActiveOrder (dirichletCoeff d) m x = 0 := by
  rw [maxActiveOrder_def]
  refine le_antisymm ?_ (Nat.zero_le _)
  refine Finset.sup_le fun α' hα ↦ ?_
  have hc := (Finset.mem_filter.mp hα).2
  have hzero : α'.1 = 0 := by
    by_contra hne
    exact hc (by simp [dirichletCoeff_def, hne])
  simp [hzero]

/-- For a nonzero normal directional derivative, $|\boldsymbol{\alpha}_{k,*}| = 1$
when $m \ge 1$. -/
theorem maxActiveOrder_neumannCoeff {d m : ℕ} (hm : 1 ≤ m)
    {normal : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hn : normal x ≠ 0) :
    maxActiveOrder (neumannCoeff normal) m x = 1 := by
  refine le_antisymm ?_ ?_
  · rw [maxActiveOrder_def]
    refine Finset.sup_le fun α' hα ↦ ?_
    have hc := (Finset.mem_filter.mp hα).2
    by_contra hgt
    have hex : ∃ i : Fin d, α'.1 = Pi.single i 1 := by
      by_contra hnone
      push Not at hnone
      apply hc
      rw [neumannCoeff_def]
      exact Finset.sum_eq_zero fun i _ ↦ ite_eq_right_of_eq_false _ _ (eq_false (hnone i))
    obtain ⟨i, hi⟩ := hex
    simp [hi] at hgt
  · have hex : ∃ i : Fin d, normal x i ≠ 0 := by
      by_contra h
      push Not at h
      exact hn (PiLp.ext h)
    obtain ⟨i, hi⟩ := hex
    let αi : MvPolynomial.PrincipalLattice d m := ⟨Pi.single i 1, by simp [hm]⟩
    have hc : neumannCoeff normal αi.1 x ≠ 0 := by
      rw [neumannCoeff_def]
      have hterm : ∀ j : Fin d,
          (if αi.1 = Pi.single j 1 then normal x j else 0) = if j = i then normal x i else 0 :=
        fun j ↦ by
          by_cases hij : j = i
          · subst hij; simp [αi]
          · have hne : (Pi.single i 1 : Fin d → ℕ) ≠ Pi.single j 1 := by
              intro heq
              have hval := congrFun heq i
              simp [hij] at hval
            simp [αi, hij, hne]
      simp_rw [hterm]
      simpa using hi
    simpa [αi] using le_maxActiveOrder_of_ne_zero hc

/-- For the Laplacian in dimension `d ≥ 1`, $|\boldsymbol{\alpha}_{k,*}| = 2$ when $m \ge 2$. -/
theorem maxActiveOrder_laplaceCoeff {d m : ℕ} (hd : 0 < d) (hm : 2 ≤ m)
    (x : EuclideanSpace ℝ (Fin d)) :
    maxActiveOrder (laplaceCoeff d) m x = 2 := by
  refine le_antisymm ?_ ?_
  · rw [maxActiveOrder_def]
    refine Finset.sup_le fun α' hα ↦ ?_
    have hc := (Finset.mem_filter.mp hα).2
    have hex : ∃ j : Fin d, α'.1 = Pi.single j 2 := by
      by_contra hnone
      push Not at hnone
      apply hc
      rw [laplaceCoeff_def]
      exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right_of_eq_false _ _ (eq_false (hnone j))
    obtain ⟨j, hj⟩ := hex
    simp [hj]
  · let j₀ : Fin d := ⟨0, hd⟩
    let α0 : MvPolynomial.PrincipalLattice d m := ⟨Pi.single j₀ 2, by simp [hm]⟩
    have hc : laplaceCoeff d α0.1 x ≠ 0 := by
      rw [laplaceCoeff_def]
      have hterm : ∀ j : Fin d,
          (if α0.1 = Pi.single j 2 then (1 : ℝ) else 0) = if j = j₀ then 1 else 0 := fun j ↦ by
        by_cases hjj : j = j₀
        · subst hjj; simp [α0]
        · have hne : (Pi.single j₀ 2 : Fin d → ℕ) ≠ Pi.single j 2 := by
            intro heq
            have hval := congrFun heq j₀
            simp [hjj] at hval
          simp [α0, hjj, hne]
      simp_rw [hterm]
      simp
    simpa [α0] using le_maxActiveOrder_of_ne_zero hc

/-- Row-scaling diagonal matrix $G_n$ with $[G_n]_{kk} = h_{k,n}^{|\boldsymbol{\alpha}_{k,*}|}$
(`main.tex:545`). -/
noncomputable def rowScaleMatrix {d N : ℕ}
    (c : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℝ) (m : ℕ)
    (xNodes : Fin N → EuclideanSpace ℝ (Fin d)) (hVec : Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal fun k ↦ hVec k ^ maxActiveOrder c m (xNodes k)

/-- Definitional formula for `rowScaleMatrix`. -/
theorem rowScaleMatrix_def {d N : ℕ}
    (c : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℝ) (m : ℕ)
    (xNodes : Fin N → EuclideanSpace ℝ (Fin d)) (hVec : Fin N → ℝ) :
    rowScaleMatrix c m xNodes hVec =
      Matrix.diagonal fun k ↦ hVec k ^ maxActiveOrder c m (xNodes k) := by
  rfl

/-- `rowScaleMatrix` is invertible whenever every spacing `hVec k` is nonzero. -/
theorem isUnit_rowScaleMatrix {d N : ℕ}
    (c : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℝ) (m : ℕ)
    (xNodes : Fin N → EuclideanSpace ℝ (Fin d)) {hVec : Fin N → ℝ}
    (hh : ∀ k, hVec k ≠ 0) :
    IsUnit (rowScaleMatrix c m xNodes hVec) := by
  rw [rowScaleMatrix_def, Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, isUnit_iff_ne_zero,
    Finset.prod_ne_zero_iff]
  intro k _
  exact pow_ne_zero _ (hh k)

/-- Preconditioned factorization identity $D_{n,m}^{-1} = (G_n D_{n,m})^{-1} G_n$
(`main.tex:547`). -/
theorem inv_eq_inv_rowScale_mul {N : ℕ} {G D : Matrix (Fin N) (Fin N) ℝ}
    (hG : IsUnit G) (hD : IsUnit D) :
    D⁻¹ = (G * D)⁻¹ * G := by
  have hGD : IsUnit (G * D) := hG.mul hD
  have hmul : (G * D) * (D⁻¹) = G := by
    rw [Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hD), Matrix.mul_one]
  calc
    D⁻¹ = 1 * D⁻¹ := (Matrix.one_mul _).symm
    _ = ((G * D)⁻¹ * (G * D)) * D⁻¹ := by
      rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hGD)]
    _ = (G * D)⁻¹ * ((G * D) * D⁻¹) := Matrix.mul_assoc _ _ _
    _ = (G * D)⁻¹ * G := by rw [hmul]

end GlobalCollocation

end Papers.arxiv_2607_14057

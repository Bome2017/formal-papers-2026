module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ferdinand Kafando, Jean Kaboré, Ibrahim
   Nonkané, "Differential Operators on $G(r,n)$-Invariant Functions", arXiv:2608.18139,
   https://arxiv.org/abs/2608.18139. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.OreLocalization.Basic
public import PaperLib.RingTheory.WeylAlgebra.PolynomialBasis
public import PaperLib.RingTheory.WeylAlgebra.Presentation
public import PaperLib.RingTheory.WeylAlgebra.Simplicity
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.RingTheory.Localization.Away.Basic
public import Papers.arxiv_2608_18139.Discriminant
public import Papers.arxiv_2608_18139.MainTheorem
public import Papers.arxiv_2608_18139.SymmetricSnDualVanishing

import PaperLib.RingTheory.Derivation.Ideal
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Data.Matrix.Mul
import Mathlib.RingTheory.Polynomial.Basic
import TauCeti.Analysis.Analytic.Inverse
import TauCeti.Analysis.MvPolynomial.Jacobian

/-!
# Chain Rule, Ore Localization at $\mathrm{disc}_{G(r, n)}$, and Weyl Subalgebra $\mathcal{W}_n$

Formalizes Section 6.1 (`\label{cor:cor12}`, `\label{cor:weyl}`, and Ore localization
$(W_n)_{\mathrm{disc}_{G(r, n)}}$) of `arXiv:2608.18139` under standard Lean axioms.

## Main declarations

- `dualSymmYMap`, `grnDualCoordMap`, `cor_cor12_chainRule`, `dualSymmYMap_fderiv_bijective`,
  `grnDualCoordMap_fderiv_bijective`, `cor_cor12_exists_local_presentation`: Jacobian
  invertibility, local holomorphic presentation, and chain rule on $\Omega'$.
- `dualSymmY_algEquiv`, `grnDualCoord_algEquiv`, `grnInvariantSubalgebra_eq_adjoin_grnDualCoord`,
  `algebraicIndependent_grnDualCoord`: algebraic independence of $\{U_1, \dots, U_n\}$.
- `discPowSubmonoid`, `instOreSetDiscPowSubmonoid`, `GrnDiscWeylLoc`, `weylToGrnDiscLoc`,
  `grnDiscLocToLocAway`, `weylToGrnDiscLoc_injective`: Ore localization
  $(W_n)_{\mathrm{disc}_{G(r, n)}}$, action on `Localization.Away (discGrn n r ℂ)`, and
  injective embedding of $W_n$.
- `vfFactor`, `vfFactor_dvd_discGrn`, `grnDualCoordLoc`, `vfCoeffLoc`, `grnSymmDiffOpLoc`,
  `evalAway`, `isWeylPair_grnDualCoordLoc_grnSymmDiffOpLoc`, `weylSubalgebraGrn`,
  `cor_weyl_algEquiv`: localized differential operators, Weyl relations, and algebra isomorphism
  $\mathcal{W}_n \simeq_a W_n$.

## Source correspondence

- `manuscript.tex` (`arXiv:2608.18139`, Section 6.1):
  - `\label{cor:cor12}`: `cor_cor12_chainRule`, `cor_cor12_exists_local_presentation`.
  - `\label{cor:weyl}`: `grnDualCoord_algEquiv`, `algebraicIndependent_grnDualCoord`,
    `GrnDiscWeylLoc`, `weylToGrnDiscLoc_injective`, `vfFactor_dvd_discGrn`,
    `isWeylPair_grnDualCoordLoc_grnSymmDiffOpLoc`, `weylSubalgebraGrn`, `cor_weyl_algEquiv`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2608_18139

section ChainRuleAndLocalPresentation

/-- Polynomial map $y \mapsto (u_1(y), \dots, u_n(y))$ on $\mathbb{C}^n$. -/
@[expose] noncomputable def dualSymmYMap (n : ℕ) (y : Fin n → ℂ) : Fin n → ℂ :=
  fun j ↦ MvPolynomial.eval y (dualSymmY n (j.1 + 1) ℂ)

theorem dualSymmYMap_def (n : ℕ) (y : Fin n → ℂ) :
    dualSymmYMap n y = fun j ↦ MvPolynomial.eval y (dualSymmY n (j.1 + 1) ℂ) := rfl

@[simp] theorem dualSymmYMap_apply (n : ℕ) (y : Fin n → ℂ) (j : Fin n) :
    dualSymmYMap n y j = MvPolynomial.eval y (dualSymmY n (j.1 + 1) ℂ) := rfl

/-- Polynomial map $x \mapsto (U_1(x), \dots, U_n(x))$ on $\mathbb{C}^n$. -/
@[expose] noncomputable def grnDualCoordMap (n r : ℕ) (x : Fin n → ℂ) : Fin n → ℂ :=
  fun j ↦ MvPolynomial.eval x (grnDualCoord n (j.1 + 1) r ℂ)

theorem grnDualCoordMap_def (n r : ℕ) (x : Fin n → ℂ) :
    grnDualCoordMap n r x = fun j ↦ MvPolynomial.eval x (grnDualCoord n (j.1 + 1) r ℂ) := rfl

@[simp] theorem grnDualCoordMap_apply (n r : ℕ) (x : Fin n → ℂ) (j : Fin n) :
    grnDualCoordMap n r x j = MvPolynomial.eval x (grnDualCoord n (j.1 + 1) r ℂ) := rfl

@[simp] theorem grnDualCoordMap_eq_dualSymmYMap_powVec (n r : ℕ) (x : Fin n → ℂ) :
    grnDualCoordMap n r x = dualSymmYMap n (powVec r x) :=
  funext fun j ↦ eval_grnDualCoord n (j.1 + 1) r x

private lemma partialDeriv_comp' {n m : ℕ} (i : Fin n) {u : (Fin n → ℂ) → (Fin m → ℂ)}
    {Φ : (Fin m → ℂ) → ℂ} {x₀ : Fin n → ℂ} (hu : ∀ j, DifferentiableAt ℂ (fun x ↦ u x j) x₀)
    (hΦ : DifferentiableAt ℂ Φ (u x₀)) :
    partialDeriv i (fun x ↦ Φ (u x)) x₀ =
      ∑ j : Fin m, partialDeriv j Φ (u x₀) * partialDeriv i (fun x ↦ u x j) x₀ := by
  classical
  have hc := hΦ.hasFDerivAt.comp x₀ (hasFDerivAt_pi.mpr fun j ↦ (hu j).hasFDerivAt)
  have hv : (ContinuousLinearMap.pi fun j ↦ fderiv ℂ (fun x ↦ u x j) x₀) (Pi.single i 1) =
      ∑ j, fderiv ℂ (fun x ↦ u x j) x₀ (Pi.single i 1) • Pi.single j (1 : ℂ) := by
    ext l; simp [Finset.sum_apply, Pi.single_apply]
  change partialDeriv i (Φ ∘ u) x₀ = _
  rw [partialDeriv_eq_fderiv i hc.differentiableAt, hc.fderiv, ContinuousLinearMap.comp_apply,
    hv, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [map_smul, smul_eq_mul, mul_comm, partialDeriv_eq_fderiv j hΦ,
      partialDeriv_eq_fderiv i (hu j)]

/-- Chain rule on $\Omega'$: if $\phi = \Phi(U_1, \dots, U_n)$ near $x_0 \in \Omega'$
($r \ge 1$) with $\Phi$ differentiable at $U(x_0)$, then
$\mathcal{D}_d \phi(x_0) = \partial_{U_d} \Phi(U(x_0))$. -/
theorem cor_cor12_chainRule {n r : ℕ} (hr : 1 ≤ r) (d : Fin n) {φ Φ : (Fin n → ℂ) → ℂ}
    {x₀ : Fin n → ℂ} (hx₀ : x₀ ∈ distinctPowDomain n r)
    (hΦ : DifferentiableAt ℂ Φ (grnDualCoordMap n r x₀))
    (hφ : φ =ᶠ[nhds x₀] fun z ↦ Φ (grnDualCoordMap n r z)) :
    grnSymmDiffOp (d.1 + 1) r φ x₀ = partialDeriv d Φ (grnDualCoordMap n r x₀) := by
  have hu : ∀ j : Fin n, DifferentiableAt ℂ (fun z ↦ grnDualCoordMap n r z j) x₀ :=
    fun j ↦ (MvPolynomial.hasFDerivAt_eval _ x₀).differentiableAt
  rw [grnSymmDiffOp_congr_nhds (d.1 + 1) r hφ, grnSymmDiffOp_eq_sum_vectorField]
  simp_rw [fun i ↦ partialDeriv_comp' i hu hΦ, Finset.mul_sum]; rw [Finset.sum_comm]
  have hterm : ∀ j : Fin n, (∑ i : Fin n, grnVectorFieldCoeff (d.1 + 1) r x₀ i *
      (partialDeriv j Φ (grnDualCoordMap n r x₀) *
        partialDeriv i (fun z ↦ grnDualCoordMap n r z j) x₀)) =
      partialDeriv j Φ (grnDualCoordMap n r x₀) * (if d.1 + 1 = j.1 + 1 then 1 else 0) := fun j ↦ by
    rw [← thm_main_grnSymmDiffOp_direct (Nat.succ_pos j.1) j.isLt (Nat.succ_pos d.1) hr hx₀,
      grnSymmDiffOp_eq_sum_vectorField, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [grnDualCoordMap_apply]; ring
  simp_rw [hterm, Nat.succ_inj, ← Fin.ext_iff]; simp

/-- At any injective $y_0 \in \mathbb{C}^n$, `fderiv ℂ (dualSymmYMap n) y₀` is bijective. -/
theorem dualSymmYMap_fderiv_bijective {n : ℕ} {y₀ : Fin n → ℂ} (hy₀ : Function.Injective y₀) :
    Function.Bijective (fderiv ℂ (dualSymmYMap n) y₀) := by
  classical
  let p : Fin n → MvPolynomial (Fin n) ℂ := fun j ↦ dualSymmY n (j.1 + 1) ℂ
  let C : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i d ↦ ((d.1 + 1).factorial : ℂ) *
    ∑ I ∈ ((Finset.univ : Finset (Fin n)).powersetCard (d.1 + 1)).filter (fun I ↦ i ∈ I),
      (∏ l ∈ I.erase i, (y₀ l - y₀ i))⁻¹
  have hJC : TauCeti.jacobiMatrixAt p y₀ * C = 1 := by
    ext j d; rw [Matrix.mul_apply, Matrix.one_apply]
    have hsum : (∑ i : Fin n, TauCeti.jacobiMatrixAt p y₀ j i * C i d) =
        symmDiffOpY (d.1 + 1) (fun z ↦ MvPolynomial.eval z (p j)) y₀ := by
      rw [symmDiffOpY_def]; simp_rw [diffOpY_def, partialDeriv_eval]
      have hsub : ∀ I : Finset (Fin n),
          (∑ i ∈ I, MvPolynomial.eval y₀ (MvPolynomial.pderiv i (p j)) /
            ∏ l ∈ I.erase i, (y₀ l - y₀ i)) = ∑ i : Fin n, if i ∈ I then
            MvPolynomial.eval y₀ (MvPolynomial.pderiv i (p j)) *
              (∏ l ∈ I.erase i, (y₀ l - y₀ i))⁻¹ else 0 := fun I ↦ by
        simp_rw [← div_eq_mul_inv]; rw [← Finset.sum_filter, Finset.filter_mem_eq_inter]; simp
      simp_rw [hsub]; rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← Finset.sum_filter, ← Finset.mul_sum]
      simp [C, TauCeti.jacobiMatrixAt_apply, mul_left_comm]
    rw [hsum, fact_I_symmDiffOpY_dualSymmY (Nat.succ_pos j.1) j.isLt (Nat.succ_pos d.1) hy₀]
    simp [Fin.ext_iff, eq_comm]
  have hsurj : Function.Surjective (fderiv ℂ (dualSymmYMap n) y₀) := fun w ↦ ⟨Matrix.mulVec C w, by
    change (fderiv ℂ (fun y j ↦ MvPolynomial.eval y (p j)) y₀).toLinearMap (Matrix.mulVec C w) = w
    rw [TauCeti.fderiv_eval_family p y₀, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hJC,
      Matrix.one_mulVec]⟩
  exact ⟨(LinearMap.injective_iff_surjective
    (f := (fderiv ℂ (dualSymmYMap n) y₀).toLinearMap)).mpr hsurj, hsurj⟩

/-- At any $x_0 \in \Omega'$ ($r \ge 1$), `fderiv ℂ (grnDualCoordMap n r) x₀` is bijective. -/
theorem grnDualCoordMap_fderiv_bijective {n r : ℕ} (hr : 1 ≤ r) {x₀ : Fin n → ℂ}
    (hx₀ : x₀ ∈ distinctPowDomain n r) :
    Function.Bijective (fderiv ℂ (grnDualCoordMap n r) x₀) := by
  have hcomp : HasFDerivAt (grnDualCoordMap n r) ((fderiv ℂ (dualSymmYMap n) (powVec r x₀)).comp
      (powVecDerivEquiv r hx₀.1 hr : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ))) x₀ := by
    rw [show grnDualCoordMap n r = dualSymmYMap n ∘ powVec r from
      funext (grnDualCoordMap_eq_dualSymmYMap_powVec n r)]
    exact (TauCeti.analyticOnNhd_eval_family (fun j : Fin n ↦ dualSymmY n (j.1 + 1) ℂ)
      (powVec r x₀) (Set.mem_univ _)).differentiableAt.hasFDerivAt.comp x₀
      (hasFDerivAt_powVec hx₀.1 hr)
  rw [hcomp.fderiv]; exact (dualSymmYMap_fderiv_bijective (injective_of_mem_distinctSnDomain
    (powVec_mem_distinctSnDomain_of_mem_distinctPowDomain hx₀))).comp
    (powVecDerivEquiv r hx₀.1 hr).bijective

/-- Local holomorphic presentation: every $G(r, n)$-invariant holomorphic function $\phi$ on
$\Omega'$ ($r \ge 1$) admits near any $x_0 \in \Omega'$ a presentation
$\phi(x) = \Phi(U_1(x), \dots, U_n(x))$ with $\Phi$ holomorphic near $U(x_0)$ and
$\partial_{U_d} \Phi(U(x_0)) = \mathcal{D}_d \phi(x_0)$. -/
theorem cor_cor12_exists_local_presentation {n r : ℕ} (hr : 1 ≤ r)
    {φ : (Fin n → ℂ) → ℂ} (hφ_diff : DifferentiableOn ℂ φ (distinctPowDomain n r))
    (hφ_inv : IsGrnInvariantOn (distinctPowDomain n r) r φ) {x₀ : Fin n → ℂ}
    (hx₀ : x₀ ∈ distinctPowDomain n r) :
    ∃ (W : Set (Fin n → ℂ)) (Φ : (Fin n → ℂ) → ℂ),
      IsOpen W ∧ grnDualCoordMap n r x₀ ∈ W ∧ AnalyticOnNhd ℂ Φ W ∧
        (φ =ᶠ[nhds x₀] fun z ↦ Φ (grnDualCoordMap n r z)) ∧
        ∀ d : Fin n, partialDeriv d Φ (grnDualCoordMap n r x₀) =
          grnSymmDiffOp (d.1 + 1) r φ x₀ := by
  obtain ⟨hη_diff, _, hφ_eq, _⟩ := holomorphic_descent_distinctPowDomain hr hφ_inv hφ_diff
  let y₀ := powVec r x₀; have hy₀_mem := powVec_mem_distinctSnDomain_of_mem_distinctPowDomain hx₀
  let T := fderiv ℂ (dualSymmYMap n) y₀; let e := LinearEquiv.ofBijective T.toLinearMap
    (dualSymmYMap_fderiv_bijective (injective_of_mem_distinctSnDomain hy₀_mem))
  let L : (Fin n → ℂ) ≃L[ℂ] (Fin n → ℂ) :=
    { e with continuous_toFun := T.continuous
             continuous_invFun := e.symm.toLinearMap.continuous_of_finiteDimensional }
  have han_u : AnalyticAt ℂ (dualSymmYMap n) y₀ :=
    TauCeti.analyticOnNhd_eval_family (fun j : Fin n ↦ dualSymmY n (j.1 + 1) ℂ) y₀ (Set.mem_univ _)
  obtain ⟨Θ, hΘcoe, hy₀_src, hΘsub, _, hΘsymm⟩ := han_u.exists_openPartialHomeomorph
    (show T = L from by ext v; rfl) ((isOpen_distinctSnDomain n).mem_nhds hy₀_mem)
  let Φ : (Fin n → ℂ) → ℂ := descendToSn r φ ∘ Θ.symm
  have hW_mem : grnDualCoordMap n r x₀ ∈ Θ.target := by
    rw [grnDualCoordMap_eq_dualSymmYMap_powVec]; simpa [← hΘcoe, y₀] using Θ.map_source hy₀_src
  have hΦ_an : AnalyticOnNhd ℂ Φ Θ.target := fun w hw ↦ ((hη_diff.analyticOnNhd_of_finiteDimensional
    (isOpen_distinctSnDomain n)) (Θ.symm w) (hΘsub (Θ.map_target hw))).comp (hΘsymm w hw)
  have hnhds_eq : φ =ᶠ[nhds x₀] fun z ↦ Φ (grnDualCoordMap n r z) := by
    refine Filter.eventually_of_mem (((isOpen_distinctPowDomain n r).inter
      (Θ.open_source.preimage (continuous_powVec n r))).mem_nhds ⟨hx₀, hy₀_src⟩) fun z hz ↦ ?_
    dsimp only [Φ, Function.comp_apply]
    rw [grnDualCoordMap_eq_dualSymmYMap_powVec, ← hΘcoe, Θ.left_inv hz.2]; exact hφ_eq z hz.1
  exact ⟨Θ.target, Φ, Θ.open_target, hW_mem, hΦ_an, hnhds_eq, fun d ↦
    (cor_cor12_chainRule hr d hx₀ (hΦ_an _ hW_mem).differentiableAt hnhds_eq).symm⟩

end ChainRuleAndLocalPresentation

section DualCoordAlgebraicIndependence

private noncomputable def dualSymmY_algHom (n : ℕ) :
    MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial.symmetricSubalgebra (Fin n) ℂ :=
  MvPolynomial.aeval fun j ↦ ⟨dualSymmY n (j.1 + 1) ℂ, dualSymmY_isSymmetric n (j.1 + 1) ℂ⟩

private lemma dualSymmY_algHom_bijective (n : ℕ) : Function.Bijective (dualSymmY_algHom n) := by
  let E := MvPolynomial.esymmAlgEquiv (Fin n) ℂ (Fintype.card_fin n)
  let f : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ :=
    E.symm.toAlgHom.comp (dualSymmY_algHom n)
  let c : Fin n → ℂ := fun k ↦ ((n - (k.1 + 1)).factorial : ℂ) / (n.factorial : ℂ)
  have hc_ne : ∀ k : Fin n, c k ≠ 0 := fun _ ↦
    div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  have hE_norm : ∀ k : Fin n,
      c k • (E (MvPolynomial.X k) : MvPolynomial (Fin n) ℂ) = normEsymm n ℂ (k.1 + 1) := fun k ↦ by
    rw [MvPolynomial.esymmAlgEquiv_apply, MvPolynomial.esymmAlgHom_apply, MvPolynomial.aeval_X,
      normEsymm_of_le n ℂ k.isLt]
  have hX_mem : ∀ m : ℕ, ∀ hm : m < n, MvPolynomial.X ⟨m, hm⟩ ∈ f.range := fun m ↦ by
    induction m using Nat.strong_induction_on with | ind m ih =>
    intro hm; let j : Fin n := ⟨m, hm⟩
    obtain ⟨Q, hQ⟩ := (Algebra.adjoin_range_eq_range_aeval ℂ
      (fun l : Fin m ↦ normEsymm n ℂ (l.1 + 1))).le
      (dualSymmY_triangular n (m + 1) ℂ (Nat.succ_pos m))
    let g : Fin m → MvPolynomial (Fin n) ℂ :=
      fun l ↦ c ⟨l.1, l.2.trans hm⟩ • MvPolynomial.X ⟨l.1, l.2.trans hm⟩
    have hE_Q' : (E (MvPolynomial.aeval g Q) : MvPolynomial (Fin n) ℂ) =
        dualSymmY n (m + 1) ℂ - normEsymm n ℂ (m + 1) := by
      rw [← hQ]; change ((Subalgebra.val _).comp (E.toAlgHom.comp (MvPolynomial.aeval g))) Q = _
      congr 1; exact MvPolynomial.algHom_ext fun l ↦ by
        simp [g, map_smul, SetLike.val_smul, hE_norm ⟨l.1, l.2.trans hm⟩]
    have hfx : f (MvPolynomial.X j) = c j • MvPolynomial.X j + MvPolynomial.aeval g Q := by
      rw [AlgHom.coe_comp, Function.comp_apply, dualSymmY_algHom, MvPolynomial.aeval_X]
      apply E.injective; apply Subtype.ext; change (E (E.symm _) : MvPolynomial (Fin n) ℂ) = _
      rw [E.apply_symm_apply, map_add, Subalgebra.coe_add, map_smul, SetLike.val_smul,
        hE_norm j, hE_Q', add_sub_cancel]
    have hQ'_mem : MvPolynomial.aeval g Q ∈ f.range := by
      have hg : ∀ l : Fin m, g l ∈ f.range :=
        fun l ↦ Subalgebra.smul_mem _ (ih l.1 l.2 (l.2.trans hm)) _
      clear hE_Q' hfx hQ; induction Q using MvPolynomial.induction_on with
      | C a => rw [MvPolynomial.aeval_C]; exact Subalgebra.algebraMap_mem _ a
      | add _ _ ha hb => rw [map_add]; exact Subalgebra.add_mem _ ha hb
      | mul_X _ l ha => rw [map_mul, MvPolynomial.aeval_X]; exact Subalgebra.mul_mem _ ha (hg l)
    have hfj : c j • MvPolynomial.X j ∈ f.range := by
      simpa [hfx] using Subalgebra.sub_mem f.range ⟨MvPolynomial.X j, rfl⟩ hQ'_mem
    simpa [smul_smul, inv_mul_cancel₀ (hc_ne j)] using Subalgebra.smul_mem f.range hfj (c j)⁻¹
  have hsurj : Function.Surjective f := fun p ↦ by
    change p ∈ f.range; induction p using MvPolynomial.induction_on with
    | C a => exact Subalgebra.algebraMap_mem f.range a
    | add _ _ ha hb => exact Subalgebra.add_mem _ ha hb
    | mul_X _ j ha => exact Subalgebra.mul_mem _ ha (hX_mem j.1 j.2)
  have hpow_surj : ∀ k : ℕ, Function.Surjective (f ^ k : _ →ₐ[ℂ] _) :=
    Nat.rec Function.surjective_id fun _ ih x ↦
      let ⟨y, hy⟩ := hsurj x; let ⟨z, hz⟩ := ih y; ⟨z, by rw [pow_succ', AlgHom.mul_apply, hz, hy]⟩
  have hinj : Function.Injective f := (injective_iff_map_eq_zero f).mpr fun x hx ↦ by
    let I : ℕ → Ideal (MvPolynomial (Fin n) ℂ) :=
      fun k ↦ RingHom.ker ((f ^ k : _ →ₐ[ℂ] _).toRingHom)
    have hmono : Monotone I := monotone_nat_of_le_succ fun k z (hz : (f ^ k) z = 0) ↦ by
      change (f ^ (k + 1)) z = 0; rw [pow_succ', AlgHom.mul_apply, hz, map_zero]
    obtain ⟨k, hk⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance ⟨I, hmono⟩
    obtain ⟨y, hy⟩ := hpow_surj k x; have hyk1 : y ∈ I (k + 1) := by
      change (f ^ (k + 1)) y = 0; rw [pow_succ', AlgHom.mul_apply, hy, hx]
    have heq : I k = I (k + 1) := hk (k + 1) k.le_succ
    have hyk : y ∈ I k := heq ▸ hyk1; exact hy.symm.trans hyk
  rw [show dualSymmY_algHom n = E ∘ f from funext fun p ↦ by simp [f]]
  exact E.bijective.comp ⟨hinj, hsurj⟩

/-- Algebra isomorphism $\mathbb{C}[x_1, \dots, x_n] \simeq_a \mathbb{C}[y_1, \dots, y_n]^{S_n}$
sending $X_j \mapsto u_{j+1}$. -/
noncomputable def dualSymmY_algEquiv (n : ℕ) :
    MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] MvPolynomial.symmetricSubalgebra (Fin n) ℂ :=
  AlgEquiv.ofBijective (dualSymmY_algHom n) (dualSymmY_algHom_bijective n)

@[simp] theorem coe_dualSymmY_algEquiv_X (n : ℕ) (j : Fin n) :
    (dualSymmY_algEquiv n (MvPolynomial.X j) : MvPolynomial (Fin n) ℂ) =
      dualSymmY n (j.1 + 1) ℂ := by simp [dualSymmY_algEquiv, dualSymmY_algHom]

/-- Algebra isomorphism $\mathbb{C}[X_1, \dots, X_n] \simeq_a \mathbb{C}[x_1, \dots, x_n]^{G(r, n)}$
sending $X_j \mapsto U_{j+1}$. -/
@[expose] noncomputable def grnDualCoord_algEquiv (n r : ℕ) (hr : 1 ≤ r) :
    MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] grnInvariantSubalgebra n r :=
  (dualSymmY_algEquiv n).trans (symmetricSubalgebraToGrnInvariantAlgEquiv n r hr)

theorem grnDualCoord_algEquiv_def (n r : ℕ) (hr : 1 ≤ r) : grnDualCoord_algEquiv n r hr =
    (dualSymmY_algEquiv n).trans (symmetricSubalgebraToGrnInvariantAlgEquiv n r hr) := rfl

@[simp] theorem coe_grnDualCoord_algEquiv_X (n r : ℕ) (hr : 1 ≤ r) (j : Fin n) :
    (grnDualCoord_algEquiv n r hr (MvPolynomial.X j) : MvPolynomial (Fin n) ℂ) =
      grnDualCoord n (j.1 + 1) r ℂ := by
  rw [grnDualCoord_algEquiv_def, AlgEquiv.trans_apply,
    coe_symmetricSubalgebraToGrnInvariantAlgEquiv_apply, coe_dualSymmY_algEquiv_X,
    ← grnDualCoord_eq_powSubst_dualSymmY]

private lemma aeval_grnDualCoord_eq (n r : ℕ) (hr : 1 ≤ r) :
    MvPolynomial.aeval (fun j : Fin n ↦ grnDualCoord n (j.1 + 1) r ℂ) =
      (grnInvariantSubalgebra n r).val.comp (grnDualCoord_algEquiv n r hr).toAlgHom :=
  MvPolynomial.algHom_ext fun j ↦ by simp [coe_grnDualCoord_algEquiv_X]

/-- The $G(r, n)$-invariant polynomial ring equals $\mathbb{C}[U_1, \dots, U_n]$. -/
theorem grnInvariantSubalgebra_eq_adjoin_grnDualCoord (n r : ℕ) (hr : 1 ≤ r) :
    grnInvariantSubalgebra n r =
      Algebra.adjoin ℂ (Set.range fun j : Fin n ↦ grnDualCoord n (j.1 + 1) r ℂ) := by
  refine le_antisymm (fun p hp ↦ ?_) (Algebra.adjoin_le fun _ ⟨j, hj⟩ ↦
    hj ▸ grnDualCoord_isGrnInvariantPoly n (j.1 + 1) r)
  rw [Algebra.adjoin_range_eq_range_aeval, aeval_grnDualCoord_eq n r hr]
  exact ⟨(grnDualCoord_algEquiv n r hr).symm ⟨p, hp⟩, by simp⟩

/-- The dual $G(r, n)$-invariant coordinates $\{U_1, \dots, U_n\}$ are algebraically independent
over $\mathbb{C}$. -/
theorem algebraicIndependent_grnDualCoord (n r : ℕ) (hr : 1 ≤ r) :
    AlgebraicIndependent ℂ (fun j : Fin n ↦ grnDualCoord n (j.1 + 1) r ℂ) := by
  rw [algebraicIndependent_iff_injective_aeval, aeval_grnDualCoord_eq n r hr, AlgHom.coe_comp]
  exact Subtype.val_injective.comp (grnDualCoord_algEquiv n r hr).injective

end DualCoordAlgebraicIndependence

section OreLocalizationWeyl

private noncomputable abbrev wx (n : ℕ) := WeylAlgebra.ofMvPolynomialX ℂ (Fin n)
private noncomputable abbrev wd {n : ℕ} (i : Fin n) := WeylAlgebra.D ℂ i
private noncomputable abbrev locAlg (n r : ℕ) := Localization.Away (discGrn n r ℂ)
private noncomputable abbrev locMap (n r : ℕ) := algebraMap (MvPolynomial (Fin n) ℂ) (locAlg n r)

/-- Submonoid generated by $\mathrm{disc}_{G(r, n)}(X)$ inside `WeylAlgebra ℂ (Fin n)`. -/
@[expose] noncomputable def discPowSubmonoid (n r : ℕ) : Submonoid (WeylAlgebra ℂ (Fin n)) :=
  Submonoid.powers (WeylAlgebra.ofMvPolynomialX ℂ (Fin n) (discGrn n r ℂ))

theorem discPowSubmonoid_def (n r : ℕ) : discPowSubmonoid n r =
    Submonoid.powers (WeylAlgebra.ofMvPolynomialX ℂ (Fin n) (discGrn n r ℂ)) := rfl

@[simp] theorem mem_discPowSubmonoid_iff {n r : ℕ} {w : WeylAlgebra ℂ (Fin n)} :
    w ∈ discPowSubmonoid n r ↔
      ∃ m : ℕ, WeylAlgebra.ofMvPolynomialX ℂ (Fin n) (discGrn n r ℂ) ^ m = w := by
  rw [discPowSubmonoid_def, Submonoid.mem_powers_iff]

private lemma transposeAlgEquiv_ofMvPolynomialX {n : ℕ} (p : MvPolynomial (Fin n) ℂ) :
    WeylAlgebra.transposeAlgEquiv ℂ (Fin n) (wx n p) = MulOpposite.op (wx n p) := by
  induction p using MvPolynomial.induction_on with
  | C _ => simp | add _ _ ha hb => simp [ha, hb]
  | mul_X _ i ha =>
    rw [map_mul, map_mul, WeylAlgebra.ofMvPolynomialX_X, WeylAlgebra.transposeAlgEquiv_X, ha,
      ← MulOpposite.op_mul, ← WeylAlgebra.ofMvPolynomialX_X ℂ i, ← map_mul, ← map_mul, mul_comm]

/-- Any nonzero polynomial $q(X)$ is a two-sided non-zero-divisor in `WeylAlgebra ℂ (Fin n)`. -/
theorem ofMvPolynomialX_mem_nonZeroDivisors {n : ℕ} {q : MvPolynomial (Fin n) ℂ} (hq : q ≠ 0) :
    WeylAlgebra.ofMvPolynomialX ℂ (Fin n) q ∈ nonZeroDivisors (WeylAlgebra ℂ (Fin n)) := by
  have hleft : ∀ a : WeylAlgebra ℂ (Fin n), wx n q * a = 0 → a = 0 := fun a ha ↦ by
    apply WeylAlgebra.toPolynomialEndAlgHom_injective ℂ (Fin n); rw [map_zero]
    refine LinearMap.ext fun p ↦ (mul_eq_zero.mp ?_).resolve_left hq
    simpa [WeylAlgebra.toPolynomialEndAlgHom_ofMvPolynomialX] using
      LinearMap.congr_fun (congrArg (WeylAlgebra.toPolynomialEndAlgHom ℂ (Fin n)) ha) p
  refine mem_nonZeroDivisors_iff.mpr ⟨hleft, fun a ha ↦ ?_⟩
  let τ := WeylAlgebra.transposeAlgEquiv ℂ (Fin n)
  exact τ.injective <| MulOpposite.unop_injective <| by
    simpa using hleft (τ a).unop <| MulOpposite.op_injective <| by
      rw [MulOpposite.op_zero, MulOpposite.op_mul, ← transposeAlgEquiv_ofMvPolynomialX q]
      change MulOpposite.op (τ a).unop * τ (wx n q) = 0
      rw [MulOpposite.op_unop, ← map_mul, ha, map_zero]

/-- When $r \ge 1$, `discPowSubmonoid n r` is a regular submonoid of `WeylAlgebra ℂ (Fin n)`. -/
theorem isRegularSubmonoid_discPowSubmonoid (n r : ℕ) [NeZero r] :
    OreLocalization.IsRegularSubmonoid (discPowSubmonoid n r) := by
  rw [OreLocalization.isRegularSubmonoid_iff, discPowSubmonoid_def]; exact Submonoid.powers_le.mpr
    (ofMvPolynomialX_mem_nonZeroDivisors (discGrn_ne_zero n r NeZero.one_le ℂ))

private lemma pow_ofMvPolynomialX_mul_D {n : ℕ} (q : MvPolynomial (Fin n) ℂ) (i : Fin n) (m : ℕ) :
    wx n q ^ (m + 1) * wd i =
      (wd i * wx n q - (m + 1) • wx n (MvPolynomial.pderiv i q)) * wx n q ^ m := by
  let Q := wx n q; let P := wx n (MvPolynomial.pderiv i q)
  have hcom : Q * P = P * Q := by dsimp [Q, P]; rw [← map_mul, ← map_mul, mul_comm]
  have h1 : Q * wd i = wd i * Q - P :=
    eq_sub_of_add_eq (WeylAlgebra.D_mul_ofMvPolynomialX ℂ i q).symm
  induction m with
  | zero => simpa using h1
  | succ m ih =>
    rw [pow_succ', mul_assoc, ih, show Q * ((wd i * Q - (m + 1) • P) * Q ^ m) =
          ((Q * wd i) * Q - (m + 1) • (Q * P)) * Q ^ m by
        simp only [mul_sub, sub_mul, mul_assoc, mul_smul_comm, smul_mul_assoc], h1, hcom]
    simp only [sub_mul, sub_sub]; rw [← succ_nsmul']
    dsimp only [Q, P]; simp only [pow_succ', ← mul_assoc, smul_mul_assoc]

/-- `Submonoid.powers (ofMvPolynomialX q)` satisfies the left Ore condition. -/
theorem satisfiesLeftOre_powSubmonoid {n : ℕ} (q : MvPolynomial (Fin n) ℂ) :
    OreLocalization.SatisfiesLeftOre
      (Submonoid.powers (WeylAlgebra.ofMvPolynomialX ℂ (Fin n) q)) := by
  let Q := wx n q; have hpow : ∀ a : WeylAlgebra ℂ (Fin n), ∀ m : ℕ,
      ∃ (N : ℕ) (a' : WeylAlgebra ℂ (Fin n)), Q ^ N * a = a' * Q ^ m := fun a ↦ by
    induction a using WeylAlgebra.induction_on with
    | halg c => exact fun m ↦ ⟨m, algebraMap ℂ _ c, (Algebra.commutes c (Q ^ m)).symm⟩
    | hX i => exact fun m ↦ ⟨m, WeylAlgebra.X ℂ i, (show Commute Q (WeylAlgebra.X ℂ i) by
        dsimp [Q]; rw [← WeylAlgebra.ofMvPolynomialX_X ℂ i, Commute, SemiconjBy, ← map_mul,
          ← map_mul, mul_comm]).pow_left m⟩
    | hD i => exact fun m ↦ ⟨m + 1, wd i * Q - (m + 1) • wx n (MvPolynomial.pderiv i q),
        pow_ofMvPolynomialX_mul_D q i m⟩
    | hadd _ _ iha ihb =>
      intro m; obtain ⟨N₁, a', ha'⟩ := iha m; obtain ⟨N₂, b', hb'⟩ := ihb m
      refine ⟨N₂ + N₁, Q ^ N₂ * a' + Q ^ N₁ * b', ?_⟩; rw [mul_add]; nth_rw 2 [add_comm N₂ N₁]
      rw [pow_add, pow_add, mul_assoc, mul_assoc, ha', hb', add_mul, mul_assoc, mul_assoc]
    | hmul _ _ iha ihb =>
      intro m; obtain ⟨N₁, b', hb'⟩ := ihb m; obtain ⟨N₂, a', ha'⟩ := iha N₁
      exact ⟨N₂, a' * b', by rw [← mul_assoc, ha', mul_assoc, hb', ← mul_assoc]⟩
  intro a s; obtain ⟨m, hm⟩ := (Submonoid.mem_powers_iff s.1 _).mp s.2
  obtain ⟨N, a', ha'⟩ := hpow a m; exact ⟨a', ⟨Q ^ N, N, rfl⟩, by simpa [← hm] using ha'⟩

/-- `discPowSubmonoid n r` satisfies the left Ore condition in `WeylAlgebra ℂ (Fin n)`. -/
theorem satisfiesLeftOre_discPowSubmonoid (n r : ℕ) :
    OreLocalization.SatisfiesLeftOre (discPowSubmonoid n r) :=
  satisfiesLeftOre_powSubmonoid (discGrn n r ℂ)

/-- Scoped `OreLocalization.OreSet` instance on `discPowSubmonoid n r` for `NeZero r`. -/
noncomputable scoped instance instOreSetDiscPowSubmonoid (n r : ℕ) [NeZero r] :
    OreLocalization.OreSet (discPowSubmonoid n r) :=
  OreLocalization.oreSetOfRegularAndLeftOre
    (isRegularSubmonoid_discPowSubmonoid n r) (satisfiesLeftOre_discPowSubmonoid n r)

/-- The Ore localization $(W_n)_{\mathrm{disc}_{G(r, n)}}$. -/
abbrev GrnDiscWeylLoc (n r : ℕ) [NeZero r] :=
  OreLocalization (discPowSubmonoid n r) (WeylAlgebra ℂ (Fin n))

/-- Canonical $\mathbb{C}$-algebra embedding $W_n \to (W_n)_{\mathrm{disc}_{G(r, n)}}$. -/
@[expose] noncomputable def weylToGrnDiscLoc (n r : ℕ) [NeZero r] :
    WeylAlgebra ℂ (Fin n) →ₐ[ℂ] GrnDiscWeylLoc n r where
  __ := OreLocalization.numeratorRingHom (S := discPowSubmonoid n r)
  commutes' _ := rfl

theorem weylToGrnDiscLoc_def (n r : ℕ) [NeZero r] :
    (weylToGrnDiscLoc n r : WeylAlgebra ℂ (Fin n) →+* GrnDiscWeylLoc n r) =
      OreLocalization.numeratorRingHom := rfl

@[simp] theorem weylToGrnDiscLoc_apply (n r : ℕ) [NeZero r] (w : WeylAlgebra ℂ (Fin n)) :
    weylToGrnDiscLoc n r w = OreLocalization.numeratorRingHom w := rfl

/-- The localization map `weylToGrnDiscLoc n r` is injective. -/
theorem weylToGrnDiscLoc_injective (n r : ℕ) [NeZero r] :
    Function.Injective (weylToGrnDiscLoc n r) :=
  (OreLocalization.isLeftOreLocalization_numeratorRingHom
    (isRegularSubmonoid_discPowSubmonoid n r).le_nonZeroDivisorsLeft).injective

noncomputable scoped instance instNontrivialGrnDiscWeylLoc (n r : ℕ) [NeZero r] :
    Nontrivial (GrnDiscWeylLoc n r) := (weylToGrnDiscLoc_injective n r).nontrivial

private noncomputable def pderivAwayDer (n r : ℕ) (i : Fin n) :
    Derivation ℂ (locAlg n r) (locAlg n r) :=
  (MvPolynomial.pderiv i : Derivation ℂ (MvPolynomial (Fin n) ℂ) _).localization
    (Submonoid.powers (discGrn n r ℂ)) (locAlg n r)

private lemma isWeylPair_locAway (n r : ℕ) :
    IsWeylPair (fun i : Fin n ↦ LinearMap.mulLeft ℂ (locMap n r (MvPolynomial.X i)))
      (fun i ↦ (pderivAwayDer n r i).toLinearMap) := by
  let D : Fin n → Derivation ℂ (MvPolynomial (Fin n) ℂ) (MvPolynomial (Fin n) ℂ) :=
    fun k ↦ MvPolynomial.pderiv k
  refine ⟨fun i j ↦ by ext x; simp [mul_left_comm], fun i j ↦ ?_,
    fun i j hij ↦ by ext x; simp [mul_apply_eq_comp, pderivAwayDer, Derivation.leibniz,
      Derivation.localization_algebraMap, MvPolynomial.pderiv_X_of_ne hij.symm],
    fun i ↦ by ext x; simp [mul_apply_eq_comp, pderivAwayDer, Derivation.leibniz,
      Derivation.localization_algebraMap, add_comm]⟩
  have hloc := (Derivation.localization_lie (Submonoid.powers (discGrn n r ℂ))
    (locAlg n r) (D i) (D j)).symm
  rw [show ⁅D i, D j⁆ = 0 from Derivation.ext fun a ↦ by
      simp [D, Derivation.commutator_apply, MvPolynomial.pderiv_comm],
    Derivation.localization_zero] at hloc
  ext x; exact sub_eq_zero.mp <| by
    simpa [D, Derivation.commutator_apply, pderivAwayDer] using congrArg (· x) hloc

private noncomputable def weylToLocAwayEnd (n r : ℕ) :
    WeylAlgebra ℂ (Fin n) →ₐ[ℂ] Module.End ℂ (locAlg n r) :=
  WeylAlgebra.lift ℂ ⟨(fun i ↦ LinearMap.mulLeft ℂ (locMap n r (MvPolynomial.X i)),
    fun i ↦ (pderivAwayDer n r i).toLinearMap), isWeylPair_locAway n r⟩

private lemma weylToLocAwayEnd_ofMvPolynomialX (n r : ℕ) (p : MvPolynomial (Fin n) ℂ) :
    weylToLocAwayEnd n r (wx n p) = LinearMap.mulLeft ℂ (locMap n r p) :=
  AlgHom.congr_fun (MvPolynomial.algHom_ext
    (f := (weylToLocAwayEnd n r).comp (WeylAlgebra.ofMvPolynomialX ℂ (Fin n)))
    (g := (Algebra.lmul ℂ (locAlg n r)).comp (IsScalarTower.toAlgHom ℂ (MvPolynomial (Fin n) ℂ) _))
    fun i ↦ by
      change weylToLocAwayEnd n r (wx n (MvPolynomial.X i)) = LinearMap.mulLeft ℂ (locMap n r _)
      rw [weylToLocAwayEnd, WeylAlgebra.ofMvPolynomialX_X, WeylAlgebra.lift_X]) p

/-- Faithful representation of $(W_n)_{\mathrm{disc}_{G(r, n)}}$ as $\mathbb{C}$-linear
endomorphisms of $\mathbb{C}[x][\mathrm{disc}_{G(r, n)}^{-1}]$. -/
noncomputable def grnDiscLocToLocAway (n r : ℕ) [NeZero r] :
    GrnDiscWeylLoc n r →ₐ[ℂ] Module.End ℂ (Localization.Away (discGrn n r ℂ)) :=
  let L := locAlg n r; let f := weylToLocAwayEnd n r
  let U₀ : (Module.End ℂ L)ˣ :=
    Units.map (Algebra.lmul ℂ L).toMonoidHom (IsLocalization.Away.algebraMap_isUnit _).unit
  have hs_eq : ∀ s : discPowSubmonoid n r,
      ((U₀ ^ (mem_discPowSubmonoid_iff.mp s.2).choose : (Module.End ℂ L)ˣ) : Module.End ℂ L) =
        f s.1 := fun s ↦ by
    have hU : (U₀ : Module.End ℂ L) = f (wx n (discGrn n r ℂ)) := by
      rw [weylToLocAwayEnd_ofMvPolynomialX]; ext x; rfl
    rw [Units.val_pow_eq_pow_val, hU, ← map_pow f, (mem_discPowSubmonoid_iff.mp s.2).choose_spec]
  { __ := OreLocalization.universalHom f.toRingHom
      { toFun := fun s ↦ U₀ ^ (mem_discPowSubmonoid_iff.mp s.2).choose
        map_one' := Units.ext <| by rw [hs_eq, Units.val_one, OneMemClass.coe_one, map_one]
        map_mul' := fun s₁ s₂ ↦ Units.ext <| by
          rw [Units.val_mul, hs_eq, hs_eq, hs_eq, Submonoid.coe_mul, map_mul] }
      fun s ↦ (hs_eq s).symm
    commutes' := fun c ↦ by
      change OreLocalization.universalHom f.toRingHom _ _
        (OreLocalization.numeratorHom (algebraMap ℂ (WeylAlgebra ℂ (Fin n)) c)) = _
      rw [OreLocalization.universalHom_commutes]; exact f.commutes c }

private lemma grnDiscLocToLocAway_weylToGrnDiscLoc (n r : ℕ) [NeZero r]
    (w : WeylAlgebra ℂ (Fin n)) :
    grnDiscLocToLocAway n r (weylToGrnDiscLoc n r w) = weylToLocAwayEnd n r w :=
  OreLocalization.universalHom_commutes _ _ _

theorem grnDiscLocToLocAway_ofMvPolynomialX (n r : ℕ) [NeZero r]
    (p : MvPolynomial (Fin n) ℂ) :
    grnDiscLocToLocAway n r (weylToGrnDiscLoc n r (WeylAlgebra.ofMvPolynomialX ℂ (Fin n) p)) =
      LinearMap.mulLeft ℂ (algebraMap _ (Localization.Away (discGrn n r ℂ)) p) := by
  rw [grnDiscLocToLocAway_weylToGrnDiscLoc, weylToLocAwayEnd_ofMvPolynomialX]

theorem grnDiscLocToLocAway_D_algebraMap (n r : ℕ) [NeZero r] (i : Fin n)
    (p : MvPolynomial (Fin n) ℂ) :
    grnDiscLocToLocAway n r (weylToGrnDiscLoc n r (WeylAlgebra.D ℂ i)) (algebraMap _ _ p) =
      algebraMap _ _ (MvPolynomial.pderiv i p) := by
  rw [grnDiscLocToLocAway_weylToGrnDiscLoc, weylToLocAwayEnd, WeylAlgebra.lift_D]
  exact Derivation.localization_algebraMap _ _ _ p

/-- The representation `grnDiscLocToLocAway n r` is injective. -/
theorem grnDiscLocToLocAway_injective (n r : ℕ) [NeZero r] :
    Function.Injective (grnDiscLocToLocAway n r) := by
  have hntL : Nontrivial (locAlg n r) := (IsLocalization.injective (locAlg n r)
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero
      (discGrn_ne_zero n r NeZero.one_le ℂ)))).nontrivial
  have hntE : Nontrivial (Module.End ℂ (locAlg n r)) :=
    ⟨⟨1, 0, fun h ↦ one_ne_zero (LinearMap.congr_fun h 1)⟩⟩
  have hinj := WeylAlgebra.ringHom_injective_of_charZero ℂ (Fin n) _
    (weylToLocAwayEnd n r).toRingHom
  rw [injective_iff_map_eq_zero]; intro z hz
  induction z using OreLocalization.ind with | _ w s
  have h0 := congrArg (grnDiscLocToLocAway n r) (show weylToGrnDiscLoc n r s.1 * (w /ₒ s) =
      weylToGrnDiscLoc n r w by simp [weylToGrnDiscLoc_apply])
  rw [map_mul, hz, mul_zero, grnDiscLocToLocAway_weylToGrnDiscLoc] at h0
  rw [hinj (h0.symm.trans (map_zero _).symm), OreLocalization.zero_oreDiv']

end OreLocalizationWeyl

section WeylSubalgebraGrn

/-- Local denominator $X_i^{r - 1} \prod_{j \in I \setminus \{i\}} (X_j^r - X_i^r)$ in
$\mathcal{D}_I$ and $\mathcal{D}_d$. -/
@[expose] noncomputable def vfFactor (n r : ℕ) (R : Type*) [CommRing R] (I : Finset (Fin n))
    (i : Fin n) : MvPolynomial (Fin n) R :=
  MvPolynomial.X i ^ (r - 1) * ∏ j ∈ I.erase i, (MvPolynomial.X j ^ r - MvPolynomial.X i ^ r)

theorem vfFactor_def (n r : ℕ) (R : Type*) [CommRing R] (I : Finset (Fin n)) (i : Fin n) :
    vfFactor n r R I i = MvPolynomial.X i ^ (r - 1) *
      ∏ j ∈ I.erase i, (MvPolynomial.X j ^ r - MvPolynomial.X i ^ r) := rfl

/-- Every denominator `vfFactor n r R I i` in $\mathcal{D}_I$ divides `discGrn n r R`. -/
theorem vfFactor_dvd_discGrn {n r : ℕ} (R : Type*) [CommRing R] (I : Finset (Fin n)) (i : Fin n) :
    vfFactor n r R I i ∣ discGrn n r R := by
  classical
  rw [vfFactor_def, discGrn_def]
  refine mul_dvd_mul (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) ?_
  let φ : Fin n → Fin n × Fin n := fun j ↦ if j < i then (j, i) else (i, j)
  have hsub : (I.erase i).image φ ⊆ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2) := by
    rintro p hp; rcases Finset.mem_image.mp hp with ⟨j, hj, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, φ]; split_ifs with hlt
    exacts [hlt, lt_of_le_of_ne (not_lt.mp hlt) (Finset.ne_of_mem_erase hj).symm]
  have hinj : Set.InjOn φ (I.erase i : Set (Fin n)) := fun j₁ hj₁ j₂ hj₂ heq ↦ by
    dsimp only [φ] at heq; split_ifs at heq <;> first
      | exact (Prod.ext_iff.mp heq).1 | exact (Prod.ext_iff.mp heq).2
      | exact absurd (Prod.ext_iff.mp heq).1 (Finset.ne_of_mem_erase hj₁)
      | exact absurd (Prod.ext_iff.mp heq).1 (Finset.ne_of_mem_erase hj₂).symm
  refine dvd_trans ?_ (Finset.prod_dvd_prod_of_subset _ _ _ hsub)
  rw [Finset.prod_image hinj]; refine Finset.prod_dvd_prod_of_dvd _ _ fun j _ ↦ ?_
  dsimp only [φ]; split_ifs <;> [exact dvd_refl _; rw [← dvd_neg, neg_sub]]

/-- Localized dual coordinate $U_{j+1}^{\mathrm{loc}} \in (W_n)_{\mathrm{disc}_{G(r, n)}}$. -/
@[expose] noncomputable def grnDualCoordLoc (n r : ℕ) [NeZero r] (j : Fin n) :
    GrnDiscWeylLoc n r :=
  weylToGrnDiscLoc n r (WeylAlgebra.ofMvPolynomialX ℂ (Fin n) (grnDualCoord n (j.1 + 1) r ℂ))

theorem grnDualCoordLoc_def (n r : ℕ) [NeZero r] (j : Fin n) :
    grnDualCoordLoc n r j = weylToGrnDiscLoc n r
      (WeylAlgebra.ofMvPolynomialX ℂ (Fin n) (grnDualCoord n (j.1 + 1) r ℂ)) := rfl

/-- Localized vector-field coefficient $g_{d, i}^{\mathrm{loc}} \in
(W_n)_{\mathrm{disc}_{G(r, n)}}$. -/
@[expose] noncomputable def vfCoeffLoc (n r : ℕ) [NeZero r] (d : ℕ) (i : Fin n) :
    GrnDiscWeylLoc n r :=
  ((d.factorial : ℂ) * (r : ℂ)⁻¹) •
    (∑ I ∈ ((Finset.univ : Finset (Fin n)).powersetCard d).filter (fun I ↦ i ∈ I),
      weylToGrnDiscLoc n r (WeylAlgebra.ofMvPolynomialX ℂ (Fin n)
        (vfFactor_dvd_discGrn (r := r) ℂ I i).choose)) *
      ((OreLocalization.numeratorUnit
        ⟨WeylAlgebra.ofMvPolynomialX ℂ (Fin n) (discGrn n r ℂ), 1, pow_one _⟩)⁻¹ :
          (GrnDiscWeylLoc n r)ˣ)

/-- Localized symmetrized operator $\mathcal{D}_{d+1}^{\mathrm{loc}} \in
(W_n)_{\mathrm{disc}_{G(r, n)}}$. -/
@[expose] noncomputable def grnSymmDiffOpLoc (n r : ℕ) [NeZero r] (d : Fin n) :
    GrnDiscWeylLoc n r :=
  ∑ i : Fin n, vfCoeffLoc n r (d.1 + 1) i * weylToGrnDiscLoc n r (WeylAlgebra.D ℂ i)

theorem grnSymmDiffOpLoc_def (n r : ℕ) [NeZero r] (d : Fin n) :
    grnSymmDiffOpLoc n r d =
      ∑ i : Fin n, vfCoeffLoc n r (d.1 + 1) i * weylToGrnDiscLoc n r (WeylAlgebra.D ℂ i) := rfl

private noncomputable def discGrnUnit (n r : ℕ) [NeZero r] : (GrnDiscWeylLoc n r)ˣ :=
  OreLocalization.numeratorUnit ⟨wx n (discGrn n r ℂ), 1, pow_one _⟩

private lemma coe_discGrnUnit (n r : ℕ) [NeZero r] :
    (discGrnUnit n r : GrnDiscWeylLoc n r) = weylToGrnDiscLoc n r (wx n (discGrn n r ℂ)) := rfl

private noncomputable def clearedCoeff (n r d : ℕ) (i : Fin n) : MvPolynomial (Fin n) ℂ :=
  ((d.factorial : ℂ) * (r : ℂ)⁻¹) • ∑ I ∈ ((Finset.univ : Finset (Fin n)).powersetCard d).filter
    (fun I ↦ i ∈ I), (vfFactor_dvd_discGrn (r := r) ℂ I i).choose

private noncomputable def discGrnLocUnit (n r : ℕ) : (locAlg n r)ˣ :=
  (IsLocalization.Away.algebraMap_isUnit (S := locAlg n r) (discGrn n r ℂ)).unit

private noncomputable def vfCoeffAway (n r d : ℕ) (i : Fin n) : locAlg n r :=
  (((discGrnLocUnit n r)⁻¹ : (locAlg n r)ˣ) : locAlg n r) * locMap n r (clearedCoeff n r d i)

private lemma discGrnUnit_mul_vfCoeffLoc (n r : ℕ) [NeZero r] (d : ℕ) (i : Fin n) :
    (discGrnUnit n r : GrnDiscWeylLoc n r) * vfCoeffLoc n r d i =
      weylToGrnDiscLoc n r (wx n (clearedCoeff n r d i)) := by
  have h : vfCoeffLoc n r d i =
      weylToGrnDiscLoc n r (wx n (clearedCoeff n r d i)) * ((discGrnUnit n r)⁻¹ : _) := by
    simp [vfCoeffLoc, clearedCoeff, discGrnUnit, map_smul, map_sum]
  have hcom : Commute (weylToGrnDiscLoc n r (wx n (clearedCoeff n r d i)))
      (discGrnUnit n r : GrnDiscWeylLoc n r) := by
    rw [coe_discGrnUnit, Commute, SemiconjBy, ← map_mul, ← map_mul, ← map_mul, ← map_mul, mul_comm]
  rw [h, ← mul_assoc, hcom.symm.eq, mul_assoc, Units.mul_inv, mul_one]

private lemma grnDiscLocToLocAway_vfCoeffLoc (n r : ℕ) [NeZero r] (d : ℕ) (i : Fin n) :
    grnDiscLocToLocAway n r (vfCoeffLoc n r d i) = LinearMap.mulLeft ℂ (vfCoeffAway n r d i) := by
  let u : (Module.End ℂ (locAlg n r))ˣ :=
    Units.map (Algebra.lmul ℂ _).toMonoidHom (discGrnLocUnit n r)
  refine u.isUnit.mul_left_cancel ?_
  have hu : (u : Module.End ℂ _) = grnDiscLocToLocAway n r (discGrnUnit n r) := by
    rw [coe_discGrnUnit, grnDiscLocToLocAway_ofMvPolynomialX]; rfl
  ext x; rw [mul_apply_eq_comp, mul_apply_eq_comp]
  change (u : Module.End ℂ (locAlg n r)) (grnDiscLocToLocAway n r (vfCoeffLoc n r d i) x) =
    (u : Module.End ℂ (locAlg n r)) (LinearMap.mulLeft ℂ (vfCoeffAway n r d i) x)
  rw (occs := .pos [1]) [hu]; rw [← mul_apply_eq_comp, ← map_mul, discGrnUnit_mul_vfCoeffLoc,
    grnDiscLocToLocAway_ofMvPolynomialX, LinearMap.mulLeft_apply]
  change _ = (discGrnLocUnit n r : locAlg n r) *
    (((discGrnLocUnit n r)⁻¹ : (locAlg n r)ˣ) * locMap n r (clearedCoeff n r d i) * x)
  rw [← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul]

private noncomputable def grnSymmDiffOpDer (n r : ℕ) (d : Fin n) :
    Derivation ℂ (locAlg n r) (locAlg n r) :=
  ∑ i : Fin n, vfCoeffAway n r (d.1 + 1) i • pderivAwayDer n r i

private lemma grnSymmDiffOpDer_apply (n r : ℕ) (d : Fin n) (x : locAlg n r) :
    grnSymmDiffOpDer n r d x =
      ∑ i : Fin n, vfCoeffAway n r (d.1 + 1) i * pderivAwayDer n r i x := by simp [grnSymmDiffOpDer]

private lemma grnDiscLocToLocAway_grnSymmDiffOpLoc (n r : ℕ) [NeZero r] (d : Fin n) :
    grnDiscLocToLocAway n r (grnSymmDiffOpLoc n r d) = (grnSymmDiffOpDer n r d).toLinearMap := by
  rw [grnSymmDiffOpLoc_def, map_sum]; ext x
  rw [LinearMap.sum_apply, Derivation.coeFn_coe, grnSymmDiffOpDer_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [map_mul, mul_apply_eq_comp]
  change grnDiscLocToLocAway n r (vfCoeffLoc n r (d.1 + 1) i)
    (grnDiscLocToLocAway n r (weylToGrnDiscLoc n r (wd i)) x) = _
  rw [grnDiscLocToLocAway_vfCoeffLoc, grnDiscLocToLocAway_weylToGrnDiscLoc, weylToLocAwayEnd,
    WeylAlgebra.lift_D, LinearMap.mulLeft_apply]; rfl

private lemma eval_clearedCoeff (n r d : ℕ) (i : Fin n) {x : Fin n → ℂ}
    (hx : x ∈ distinctPowDomain n r) :
    MvPolynomial.eval x (clearedCoeff n r d i) =
      MvPolynomial.eval x (discGrn n r ℂ) * grnVectorFieldCoeff d r x i := by
  have hterm : ∀ I ∈ ((Finset.univ : Finset (Fin n)).powersetCard d).filter (fun I ↦ i ∈ I),
      MvPolynomial.eval x (vfFactor_dvd_discGrn (r := r) ℂ I i).choose = MvPolynomial.eval x
        (discGrn n r ℂ) * (x i ^ (r - 1) * ∏ j ∈ I.erase i, (x j ^ r - x i ^ r))⁻¹ := fun I _ ↦ by
    have hvf : MvPolynomial.eval x (vfFactor n r ℂ I i) ≠ 0 := by
      rw [vfFactor_def, map_mul, map_pow, MvPolynomial.eval_X, map_prod]
      exact mul_ne_zero (pow_ne_zero _ (hx.1 i)) (Finset.prod_ne_zero_iff.mpr fun j hj ↦ by
        simpa using sub_ne_zero.mpr (hx.2 j i (Finset.ne_of_mem_erase hj)))
    have hm := congrArg (MvPolynomial.eval x) (vfFactor_dvd_discGrn (r := r) ℂ I i).choose_spec
    rw [map_mul] at hm
    rw [eq_div_of_mul_eq hvf ((mul_comm _ _).trans hm.symm), div_eq_mul_inv]; simp [vfFactor_def]
  rw [clearedCoeff, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, map_sum,
    Finset.sum_congr rfl hterm, ← Finset.mul_sum, grnVectorFieldCoeff_def]
  simp_rw [mul_assoc (r : ℂ), mul_inv, ← Finset.mul_sum]; ring

/-- Evaluation homomorphism at $x \in \Omega'$ on `Localization.Away (discGrn n r ℂ)`. -/
@[expose] noncomputable def evalAway {n r : ℕ} {x : Fin n → ℂ} (hx : x ∈ distinctPowDomain n r) :
    Localization.Away (discGrn n r ℂ) →ₐ[ℂ] ℂ :=
  IsLocalization.Away.liftAlgHom (discGrn n r ℂ) (f := MvPolynomial.aeval x) (IsUnit.mk0 _ (by
    simpa [MvPolynomial.aeval_eq_eval] using eval_discGrn_ne_zero_of_mem_distinctPowDomain hx))

@[simp] theorem evalAway_algebraMap {n r : ℕ} {x : Fin n → ℂ} (hx : x ∈ distinctPowDomain n r)
    (p : MvPolynomial (Fin n) ℂ) :
    evalAway hx (algebraMap _ _ p) = MvPolynomial.eval x p := by simp [evalAway]

/-- On $\Omega'$, `vfCoeffLoc` evaluates via `grnDiscLocToLocAway` to `grnVectorFieldCoeff`. -/
theorem evalAway_grnDiscLocToLocAway_vfCoeffLoc {n r : ℕ} [NeZero r] (d : ℕ) (i : Fin n)
    {x : Fin n → ℂ} (hx : x ∈ distinctPowDomain n r) :
    evalAway hx (grnDiscLocToLocAway n r (vfCoeffLoc n r d i) 1) = grnVectorFieldCoeff d r x i := by
  have hm := congrArg (fun z ↦ evalAway hx (grnDiscLocToLocAway n r z 1))
    (discGrnUnit_mul_vfCoeffLoc n r d i)
  simp only [coe_discGrnUnit, map_mul, mul_apply_eq_comp, grnDiscLocToLocAway_ofMvPolynomialX,
    LinearMap.mulLeft_apply, mul_one, evalAway_algebraMap, eval_clearedCoeff n r d i hx] at hm
  exact mul_left_cancel₀ (eval_discGrn_ne_zero_of_mem_distinctPowDomain hx) hm

/-- On $\Omega'$, `grnSymmDiffOpLoc` agrees with `grnSymmDiffOp (d.1 + 1) r` on polynomials. -/
theorem evalAway_grnDiscLocToLocAway_grnSymmDiffOpLoc {n r : ℕ} [NeZero r] (d : Fin n)
    (p : MvPolynomial (Fin n) ℂ) {x : Fin n → ℂ} (hx : x ∈ distinctPowDomain n r) :
    evalAway hx (grnDiscLocToLocAway n r (grnSymmDiffOpLoc n r d) (algebraMap _ _ p)) =
      grnSymmDiffOp (d.1 + 1) r (fun z ↦ MvPolynomial.eval z p) x := by
  have hvf : ∀ i, evalAway hx (vfCoeffAway n r (d.1 + 1) i) =
      grnVectorFieldCoeff (d.1 + 1) r x i := fun i ↦ by
    simpa [grnDiscLocToLocAway_vfCoeffLoc] using
      evalAway_grnDiscLocToLocAway_vfCoeffLoc (d.1 + 1) i hx
  rw [grnDiscLocToLocAway_grnSymmDiffOpLoc, grnSymmDiffOp_eq_sum_vectorField]
  simp only [Derivation.coeFn_coe, grnSymmDiffOpDer_apply, map_sum, map_mul, pderivAwayDer,
    Derivation.localization_algebraMap, evalAway_algebraMap, hvf, partialDeriv_eval]

private lemma grnSymmDiffOpDer_grnDualCoord (n r : ℕ) [NeZero r] (d k : Fin n) :
    grnSymmDiffOpDer n r d (locMap n r (grnDualCoord n (k.1 + 1) r ℂ)) =
      if d = k then 1 else 0 := by
  have hr : 1 ≤ r := NeZero.one_le; have hpoly : (∑ i : Fin n, clearedCoeff n r (d.1 + 1) i *
        MvPolynomial.pderiv i (grnDualCoord n (k.1 + 1) r ℂ)) =
      if d = k then discGrn n r ℂ else 0 :=
    mvPolynomial_eq_of_eval_distinctPowDomain hr fun x hx ↦ by
      rw [map_sum]; simp_rw [map_mul, eval_clearedCoeff n r (d.1 + 1) _ hx, ← partialDeriv_eval,
        mul_assoc, ← Finset.mul_sum, ← grnSymmDiffOp_eq_sum_vectorField,
        thm_main_grnSymmDiffOp_direct (Nat.succ_pos k.1) k.isLt (Nat.succ_pos d.1) hr hx]
      split_ifs with h1 h2 h2 <;> simp_all [Fin.ext_iff]
  refine (IsLocalization.Away.algebraMap_isUnit
    (S := locAlg n r) (discGrn n r ℂ)).mul_left_cancel ?_
  have hunit_mul : locMap n r (discGrn n r ℂ) *
      (((discGrnLocUnit n r)⁻¹ : (locAlg n r)ˣ) : locAlg n r) = 1 := by
    rw [← (IsLocalization.Away.algebraMap_isUnit (S := locAlg n r) (discGrn n r ℂ)).unit_spec]
    exact Units.mul_inv (discGrnLocUnit n r)
  have hmul : locMap n r (discGrn n r ℂ) *
      grnSymmDiffOpDer n r d (locMap n r (grnDualCoord n (k.1 + 1) r ℂ)) =
      locMap n r (∑ i : Fin n, clearedCoeff n r (d.1 + 1) i *
        MvPolynomial.pderiv i (grnDualCoord n (k.1 + 1) r ℂ)) := by
    rw [grnSymmDiffOpDer_apply, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [pderivAwayDer, Derivation.localization_algebraMap, vfCoeffAway, map_mul,
      ← mul_assoc, ← mul_assoc, hunit_mul, one_mul]
  rw [hmul, hpoly]; split_ifs <;> simp

private lemma derivation_algebraMap_mvPolynomial {n r : ℕ}
    (E : Derivation ℂ (locAlg n r) (locAlg n r)) (p : MvPolynomial (Fin n) ℂ) :
    E (locMap n r p) =
      ∑ i : Fin n, locMap n r (MvPolynomial.pderiv i p) * E (locMap n r (MvPolynomial.X i)) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp_rw [MvPolynomial.pderiv_C]; rw [← MvPolynomial.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply ℂ (MvPolynomial (Fin n) ℂ) (locAlg n r),
      E.map_algebraMap]; simp
  | add _ _ ha hb => simp [map_add, ha, hb, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    rw [map_mul, E.leibniz, hp, smul_eq_mul, smul_eq_mul, Finset.mul_sum]
    simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, Pi.single_apply, map_add, map_mul,
      add_mul, Finset.sum_add_distrib, mul_left_comm (locMap n r (.X i))]
    conv_lhs => rw [add_comm]
    congr 1
    · exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_assoc]
    · have hsingle : (∑ j : Fin n, locMap n r p *
          locMap n r (if i = j then 1 else 0) * E (locMap n r (MvPolynomial.X j))) =
          locMap n r p * E (locMap n r (MvPolynomial.X i)) := by
        rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji.symm])
          fun hi ↦ (hi (Finset.mem_univ i)).elim]
        simp
      exact hsingle.symm

/-- The localized $\{U_k^{\mathrm{loc}}\}$ and $\{\mathcal{D}_d^{\mathrm{loc}}\}$ form a Weyl
pair in $(W_n)_{\mathrm{disc}_{G(r, n)}}$. -/
theorem isWeylPair_grnDualCoordLoc_grnSymmDiffOpLoc (n r : ℕ) [NeZero r] :
    IsWeylPair (grnDualCoordLoc n r) (grnSymmDiffOpLoc n r) := by
  have hder_comm : ∀ (E : Derivation ℂ (locAlg n r) (locAlg n r)) (a : locAlg n r),
      E.toLinearMap * LinearMap.mulLeft ℂ a - LinearMap.mulLeft ℂ a * E.toLinearMap =
        LinearMap.mulLeft ℂ (E a) := fun E a ↦ by
    ext x; simp [mul_apply_eq_comp, Derivation.leibniz]; ring
  have hD : ∀ d k, grnSymmDiffOpLoc n r d * grnDualCoordLoc n r k =
      grnDualCoordLoc n r k * grnSymmDiffOpLoc n r d + (if d = k then 1 else 0) := fun d k ↦
    eq_add_of_sub_eq' <| (grnDiscLocToLocAway_injective n r) <| by
      rw [map_sub, map_mul, map_mul, grnDiscLocToLocAway_grnSymmDiffOpLoc, grnDualCoordLoc_def,
        grnDiscLocToLocAway_ofMvPolynomialX, hder_comm, grnSymmDiffOpDer_grnDualCoord]
      split_ifs <;> simp [Module.End.one_eq_id]
  refine ⟨fun j k ↦ by simp only [grnDualCoordLoc_def, ← map_mul, mul_comm], fun d d' ↦ ?_,
    fun d k hdk ↦ by simp [hD, hdk], fun d ↦ by simp [hD]⟩
  apply grnDiscLocToLocAway_injective n r
  rw [map_mul, map_mul, grnDiscLocToLocAway_grnSymmDiffOpLoc, grnDiscLocToLocAway_grnSymmDiffOpLoc]
  suffices hE0 : ⁅grnSymmDiffOpDer n r d, grnSymmDiffOpDer n r d'⁆ = 0 from sub_eq_zero.mp <| by
    ext x; exact congrArg (· x) hE0
  have hE_U : ∀ k : Fin n, ⁅grnSymmDiffOpDer n r d, grnSymmDiffOpDer n r d'⁆
      (locMap n r (grnDualCoord n (k.1 + 1) r ℂ)) = 0 := fun k ↦ by
    rw [Derivation.commutator_apply, grnSymmDiffOpDer_grnDualCoord, grnSymmDiffOpDer_grnDualCoord]
    split_ifs <;> simp
  generalize hE_def : ⁅grnSymmDiffOpDer n r d, grnSymmDiffOpDer n r d'⁆ = E at hE_U ⊢
  have hE_X : ∀ i : Fin n, E (locMap n r (MvPolynomial.X i)) = 0 := fun i ↦ by
    obtain ⟨⟨q, s⟩, hqs⟩ := IsLocalization.surj (Submonoid.powers (discGrn n r ℂ))
      (E (locMap n r (MvPolynomial.X i)))
    have hq0 : q = 0 := mvPolynomial_eq_of_eval_distinctPowDomain (NeZero.one_le (n := r))
      fun x hx ↦ by
        have hev := congrArg (evalAway hx) hqs
        let u : Fin n → MvPolynomial (Fin n) ℂ := fun k ↦ grnDualCoord n (k.1 + 1) r ℂ
        have hJx : (TauCeti.jacobiMatrixAt u x).mulVec
            (fun l ↦ evalAway hx (E (locMap n r (MvPolynomial.X l)))) = 0 := by
          ext k; have hk := congrArg (evalAway hx) (hE_U k)
          rw [derivation_algebraMap_mvPolynomial, map_sum, map_zero] at hk
          simpa [u, Matrix.mulVec, dotProduct, TauCeti.jacobiMatrixAt_apply] using hk
        generalize hv : (fun l ↦ evalAway hx (E (locMap n r (MvPolynomial.X l)))) = v at hev hJx
        have hv0 : v = 0 := (grnDualCoordMap_fderiv_bijective (NeZero.one_le (n := r)) hx).1 (by
          have hT := TauCeti.fderiv_eval_family u x
          have hmap : grnDualCoordMap n r = fun y k ↦ MvPolynomial.eval y (u k) := rfl
          rw [hmap]; change (fderiv ℂ (fun y k ↦ MvPolynomial.eval y (u k)) x).toLinearMap v =
            (fderiv ℂ (fun y k ↦ MvPolynomial.eval y (u k)) x).toLinearMap 0
          rw [hT, Matrix.mulVecLin_apply, hJx, map_zero])
        rw [map_mul, evalAway_algebraMap, evalAway_algebraMap, congrFun hv i, hv0] at hev
        simpa using hev.symm
    rw [hq0, map_zero] at hqs; exact (IsLocalization.map_units _ s).mul_left_eq_zero.mp hqs
  rw [← Derivation.localization_zero (Submonoid.powers (discGrn n r ℂ)) (locAlg n r)]
  exact Derivation.localization_unique _ _ (0 : Derivation ℂ (MvPolynomial (Fin n) ℂ) _)
    fun (p : MvPolynomial (Fin n) ℂ) ↦ by simp [derivation_algebraMap_mvPolynomial, hE_X]

/-- Subalgebra $\mathcal{W}_n \subseteq (W_n)_{\mathrm{disc}_{G(r, n)}}$ generated by
$\{U_k\}$ and $\{\mathcal{D}_d\}$. -/
@[expose] noncomputable def weylSubalgebraGrn (n r : ℕ) [NeZero r] :
    Subalgebra ℂ (GrnDiscWeylLoc n r) :=
  Algebra.adjoin ℂ (Set.range (grnDualCoordLoc n r) ∪ Set.range (grnSymmDiffOpLoc n r))

theorem weylSubalgebraGrn_def (n r : ℕ) [NeZero r] :
    weylSubalgebraGrn n r =
      Algebra.adjoin ℂ (Set.range (grnDualCoordLoc n r) ∪ Set.range (grnSymmDiffOpLoc n r)) := rfl

theorem grnDualCoordLoc_mem_weylSubalgebraGrn (n r : ℕ) [NeZero r] (j : Fin n) :
    grnDualCoordLoc n r j ∈ weylSubalgebraGrn n r :=
  Algebra.subset_adjoin (Set.mem_union_left _ ⟨j, rfl⟩)

theorem grnSymmDiffOpLoc_mem_weylSubalgebraGrn (n r : ℕ) [NeZero r] (d : Fin n) :
    grnSymmDiffOpLoc n r d ∈ weylSubalgebraGrn n r :=
  Algebra.subset_adjoin (Set.mem_union_right _ ⟨d, rfl⟩)

/-- Algebra isomorphism identifying $\mathcal{W}_n$ with the Weyl algebra $W_n$. -/
noncomputable def cor_weyl_algEquiv (n r : ℕ) [NeZero r] :
    WeylAlgebra ℂ (Fin n) ≃ₐ[ℂ] weylSubalgebraGrn n r :=
  let xSub : Fin n → weylSubalgebraGrn n r :=
    fun j ↦ ⟨grnDualCoordLoc n r j, grnDualCoordLoc_mem_weylSubalgebraGrn n r j⟩
  let dSub : Fin n → weylSubalgebraGrn n r :=
    fun d ↦ ⟨grnSymmDiffOpLoc n r d, grnSymmDiffOpLoc_mem_weylSubalgebraGrn n r d⟩
  let f : WeylAlgebra ℂ (Fin n) →ₐ[ℂ] weylSubalgebraGrn n r := WeylAlgebra.lift ℂ ⟨(xSub, dSub),
    (IsWeylPair.map_iff (f := (weylSubalgebraGrn n r).val.toRingHom) Subtype.val_injective).mp
      (isWeylPair_grnDualCoordLoc_grnSymmDiffOpLoc n r)⟩
  have hsurj : Function.Surjective f := fun ⟨_, hw⟩ ↦ by
    have hadj : weylSubalgebraGrn n r ≤ Subalgebra.map (weylSubalgebraGrn n r).val f.range := by
      conv_lhs => rw [weylSubalgebraGrn_def]
      rw [Algebra.adjoin_le_iff]; rintro _ (⟨j, rfl⟩ | ⟨d, rfl⟩)
      exacts [⟨xSub j, ⟨WeylAlgebra.X ℂ j, WeylAlgebra.lift_X _ j⟩, rfl⟩,
        ⟨dSub d, ⟨WeylAlgebra.D ℂ d, WeylAlgebra.lift_D _ d⟩, rfl⟩]
    rcases Subalgebra.mem_map.mp (hadj hw) with ⟨_, ⟨a, rfl⟩, hy⟩; exact ⟨a, Subtype.ext hy⟩
  AlgEquiv.ofBijective f
    ⟨WeylAlgebra.ringHom_injective_of_charZero ℂ (Fin n) _ f.toRingHom, hsurj⟩

@[simp] theorem coe_cor_weyl_algEquiv_X (n r : ℕ) [NeZero r] (j : Fin n) :
    (cor_weyl_algEquiv n r (WeylAlgebra.X ℂ j) : GrnDiscWeylLoc n r) = grnDualCoordLoc n r j :=
  congrArg Subtype.val (WeylAlgebra.lift_X _ j)

@[simp] theorem coe_cor_weyl_algEquiv_D (n r : ℕ) [NeZero r] (d : Fin n) :
    (cor_weyl_algEquiv n r (WeylAlgebra.D ℂ d) : GrnDiscWeylLoc n r) = grnSymmDiffOpLoc n r d :=
  congrArg Subtype.val (WeylAlgebra.lift_D _ d)

end WeylSubalgebraGrn

end Papers.arxiv_2608_18139

end

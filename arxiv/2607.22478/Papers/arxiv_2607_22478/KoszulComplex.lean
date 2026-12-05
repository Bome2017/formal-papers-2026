module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaibo Hu, Jindong Wang, Jinchao Xu,
   "ReLU$^k$ Neural de Rham Complexes", arXiv:2607.22478, https://arxiv.org/abs/2607.22478.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.DifferentialForm.AltAlgebra
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Normed.Module.Alternating.TopDegree

import Mathlib.Algebra.Category.ModuleCat.Abelian
import TauCeti.Analysis.Normed.Module.Alternating.Wedge.Uncurry

/-!
# Algebraic Koszul Homotopy and Koszul Cochain Complex

This module formalizes the finite-dimensional algebraic Koszul complex and contracting homotopy
underlying exactness of $\mathrm{ReLU}^k$ neural de Rham complexes (`arXiv:2607.22478`):

1. **Covector exterior multiplication and Koszul homotopy**: left exterior multiplication
   $\alpha \mapsto \eta \wedge \alpha$ on continuous alternating $p$-forms (`covectorWedge`,
   `covectorWedgeLinear`, `covectorWedgeCLM`), its identification with the alternatization of
   the scalar-multiplication-valued covector product
   (`alternatizeUncurryFin_smulRight_eq_covectorWedge`), the interior-product antiderivation rules
   (`curryLeft_covectorWedge_zero`, `curryLeft_covectorWedge_succ`), and the algebraic Koszul
   homotopy identity $\iota_v(\eta \wedge \alpha) + \eta \wedge \iota_v \alpha = \alpha$ for
   $\eta(v) = 1$ (`koszul_homotopy_zero`, `koszul_homotopy_succ`), together with
   $\eta \wedge (\eta \wedge \alpha) = 0$ (`covectorWedge_covectorWedge`).
2. **Koszul cochain complex and exactness**: the $\mathbb{N}$-graded cochain complex
   `koszulCochainComplex` in `ModuleCat ℝ` with differential `covectorWedgeLinear η p`, the
   contracting homotopy `koszulContractingHomotopy` for $\eta(v) = 1$, exactness and acyclicity
   (`koszulCochainComplex_exactAt`, `koszulCochainComplex_acyclic`), and explicit linear-map
   kernel/range identities (`ker_covectorWedgeLinear_zero`, `injective_covectorWedge_zero`,
   `range_covectorWedgeLinear_eq_ker`, `surjective_covectorWedgeLinear_pred`,
   `range_covectorWedgeLinear_pred_eq_top`).

## Main declarations

* `Papers.arxiv_2607_22478.covectorWedge`, `Papers.arxiv_2607_22478.covectorWedgeLinear`,
  `Papers.arxiv_2607_22478.covectorWedgeCLM`: exterior multiplication by a continuous $1$-form.
* `Papers.arxiv_2607_22478.alternatizeUncurryFin_smulRight_eq_covectorWedge`: identification of
  `alternatizeUncurryFin (L.smulRight α)` with `covectorWedge`.
* `Papers.arxiv_2607_22478.koszul_homotopy_zero`,
  `Papers.arxiv_2607_22478.koszul_homotopy_succ`,
  `Papers.arxiv_2607_22478.covectorWedge_covectorWedge`: Koszul homotopy and nilpotency
  identities.
* `Papers.arxiv_2607_22478.koszulCochainComplex`,
  `Papers.arxiv_2607_22478.koszulContractingHomotopy`,
  `Papers.arxiv_2607_22478.koszulCochainComplex_exactAt`,
  `Papers.arxiv_2607_22478.koszulCochainComplex_acyclic`: the algebraic Koszul cochain complex
  and its contracting homotopy and acyclicity.
* `Papers.arxiv_2607_22478.ker_covectorWedgeLinear_zero`,
  `Papers.arxiv_2607_22478.range_covectorWedgeLinear_eq_ker`,
  `Papers.arxiv_2607_22478.surjective_covectorWedgeLinear_pred`: degreewise exactness of
  `covectorWedgeLinear`.

## Source correspondence

Corresponds to Section 6 (Lemma 6.1, eq. (6.1)) of `arXiv:2607.22478`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2607_22478

open CategoryTheory ContinuousAlternatingMap

/-! ### Covector exterior multiplication and Koszul homotopy -/

section CovectorWedge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Left exterior multiplication by a continuous $1$-form `η`, mapping a continuous $p$-form `α`
to the continuous $(p + 1)$-form `η ∧ α` with arguments reindexed from `Fin (1 + p)` to
`Fin (p + 1)`. -/
def covectorWedge (η : E [⋀^Fin 1]→L[ℝ] ℝ) (p : ℕ)
    (α : E [⋀^Fin p]→L[ℝ] ℝ) : E [⋀^Fin (p + 1)]→L[ℝ] ℝ :=
  (η.wedge α).domDomCongr (finCongr (Nat.add_comm 1 p))

/-- Definitional unfolding of `covectorWedge`. -/
theorem covectorWedge_def (η : E [⋀^Fin 1]→L[ℝ] ℝ) (p : ℕ)
    (α : E [⋀^Fin p]→L[ℝ] ℝ) :
    covectorWedge η p α = (η.wedge α).domDomCongr (finCongr (Nat.add_comm 1 p)) := rfl

@[simp, grind =]
theorem covectorWedge_apply (η : E [⋀^Fin 1]→L[ℝ] ℝ) (p : ℕ)
    (α : E [⋀^Fin p]→L[ℝ] ℝ) (v : Fin (p + 1) → E) :
    covectorWedge η p α v = (η.wedge α) (v ∘ Fin.cast (Nat.add_comm 1 p)) := rfl

@[simp, grind =]
theorem covectorWedge_zero_left (p : ℕ) (α : E [⋀^Fin p]→L[ℝ] ℝ) :
    covectorWedge (0 : E [⋀^Fin 1]→L[ℝ] ℝ) p α = 0 := by
  rw [covectorWedge_def, wedge_def, pairedWedge_zero_left, domDomCongr_zero]

@[simp, grind =]
theorem covectorWedge_zero_right (η : E [⋀^Fin 1]→L[ℝ] ℝ) (p : ℕ) :
    covectorWedge η p (0 : E [⋀^Fin p]→L[ℝ] ℝ) = 0 := by
  rw [covectorWedge_def, wedge_def, pairedWedge_zero_right, domDomCongr_zero]

@[simp, grind =]
theorem covectorWedge_add_left (η₁ η₂ : E [⋀^Fin 1]→L[ℝ] ℝ) (p : ℕ)
    (α : E [⋀^Fin p]→L[ℝ] ℝ) :
    covectorWedge (η₁ + η₂) p α = covectorWedge η₁ p α + covectorWedge η₂ p α := by
  rw [covectorWedge_def, wedge_add_left, domDomCongr_add]; rfl

@[simp, grind =]
theorem covectorWedge_add_right (η : E [⋀^Fin 1]→L[ℝ] ℝ) (p : ℕ)
    (α₁ α₂ : E [⋀^Fin p]→L[ℝ] ℝ) :
    covectorWedge η p (α₁ + α₂) = covectorWedge η p α₁ + covectorWedge η p α₂ := by
  rw [covectorWedge_def, wedge_add_right, domDomCongr_add]; rfl

@[simp, grind =]
theorem covectorWedge_smul_left (c : ℝ) (η : E [⋀^Fin 1]→L[ℝ] ℝ) (p : ℕ)
    (α : E [⋀^Fin p]→L[ℝ] ℝ) :
    covectorWedge (c • η) p α = c • covectorWedge η p α := by
  rw [covectorWedge_def, wedge_smul_left, domDomCongr_smul]; rfl

@[simp, grind =]
theorem covectorWedge_smul_right (η : E [⋀^Fin 1]→L[ℝ] ℝ) (p : ℕ) (c : ℝ)
    (α : E [⋀^Fin p]→L[ℝ] ℝ) :
    covectorWedge η p (c • α) = c • covectorWedge η p α := by
  rw [covectorWedge_def, wedge_smul_right, domDomCongr_smul]; rfl

@[simp, grind =]
theorem covectorWedge_neg_left (η : E [⋀^Fin 1]→L[ℝ] ℝ) (p : ℕ)
    (α : E [⋀^Fin p]→L[ℝ] ℝ) :
    covectorWedge (-η) p α = -covectorWedge η p α := by
  rw [← neg_one_smul ℝ η, covectorWedge_smul_left]
  exact neg_one_smul ℝ (covectorWedge η p α)

@[simp, grind =]
theorem covectorWedge_neg_right (η : E [⋀^Fin 1]→L[ℝ] ℝ) (p : ℕ)
    (α : E [⋀^Fin p]→L[ℝ] ℝ) :
    covectorWedge η p (-α) = -covectorWedge η p α := by
  rw [← neg_one_smul ℝ α, covectorWedge_smul_right]
  exact neg_one_smul ℝ (covectorWedge η p α)

@[simp, grind =]
theorem covectorWedge_sub_left (η₁ η₂ : E [⋀^Fin 1]→L[ℝ] ℝ) (p : ℕ)
    (α : E [⋀^Fin p]→L[ℝ] ℝ) :
    covectorWedge (η₁ - η₂) p α = covectorWedge η₁ p α - covectorWedge η₂ p α := by
  rw [sub_eq_add_neg, covectorWedge_add_left, covectorWedge_neg_left, ← sub_eq_add_neg]

@[simp, grind =]
theorem covectorWedge_sub_right (η : E [⋀^Fin 1]→L[ℝ] ℝ) (p : ℕ)
    (α₁ α₂ : E [⋀^Fin p]→L[ℝ] ℝ) :
    covectorWedge η p (α₁ - α₂) = covectorWedge η p α₁ - covectorWedge η p α₂ := by
  rw [sub_eq_add_neg, covectorWedge_add_right, covectorWedge_neg_right, ← sub_eq_add_neg]

/-- Operator-norm bound for exterior multiplication by a continuous $1$-form. -/
theorem norm_covectorWedge_le (η : E [⋀^Fin 1]→L[ℝ] ℝ) (p : ℕ)
    (α : E [⋀^Fin p]→L[ℝ] ℝ) :
    ‖covectorWedge η p α‖ ≤ ((p + 1 : ℕ) : ℝ) * ‖η‖ * ‖α‖ := by
  refine opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [covectorWedge_apply]
  refine (le_opNorm (η.wedge α) _).trans ?_
  have hprod : (∏ i : Fin (1 + p), ‖(v ∘ Fin.cast (Nat.add_comm 1 p)) i‖) =
      ∏ i : Fin (p + 1), ‖v i‖ :=
    Fintype.prod_equiv (finCongr (Nat.add_comm 1 p)) _ _ fun _ ↦ rfl
  rw [hprod]
  have hnorm : ‖η.wedge α‖ ≤ ((p + 1 : ℕ) : ℝ) * ‖η‖ * ‖α‖ := by
    simpa [Nat.add_comm 1 p, Nat.choose_one_right] using norm_wedge_le η α
  gcongr

/-- Left exterior multiplication by a fixed continuous $1$-form `η`, bundled as an `ℝ`-linear
map from continuous $p$-forms to continuous $(p + 1)$-forms. -/
def covectorWedgeLinear (η : E [⋀^Fin 1]→L[ℝ] ℝ) (p : ℕ) :
    (E [⋀^Fin p]→L[ℝ] ℝ) →ₗ[ℝ] (E [⋀^Fin (p + 1)]→L[ℝ] ℝ) where
  toFun := covectorWedge η p
  map_add' := covectorWedge_add_right η p
  map_smul' c α := covectorWedge_smul_right η p c α

/-- Definitional unfolding of `covectorWedgeLinear`. -/
theorem covectorWedgeLinear_def (η : E [⋀^Fin 1]→L[ℝ] ℝ) (p : ℕ) :
    covectorWedgeLinear η p =
      { toFun := covectorWedge η p
        map_add' := covectorWedge_add_right η p
        map_smul' := fun c α ↦ covectorWedge_smul_right η p c α } := rfl

@[simp, grind =]
theorem covectorWedgeLinear_apply (η : E [⋀^Fin 1]→L[ℝ] ℝ) (p : ℕ)
    (α : E [⋀^Fin p]→L[ℝ] ℝ) :
    covectorWedgeLinear η p α = covectorWedge η p α := rfl

/-- Left exterior multiplication by a fixed continuous $1$-form `η`, bundled as a continuous
`ℝ`-linear map from continuous $p$-forms to continuous $(p + 1)$-forms. -/
def covectorWedgeCLM (η : E [⋀^Fin 1]→L[ℝ] ℝ) (p : ℕ) :
    (E [⋀^Fin p]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin (p + 1)]→L[ℝ] ℝ) :=
  (covectorWedgeLinear η p).mkContinuous (((p + 1 : ℕ) : ℝ) * ‖η‖)
    (norm_covectorWedge_le η p)

/-- Definitional unfolding of `covectorWedgeCLM`. -/
theorem covectorWedgeCLM_def (η : E [⋀^Fin 1]→L[ℝ] ℝ) (p : ℕ) :
    covectorWedgeCLM η p =
      (covectorWedgeLinear η p).mkContinuous (((p + 1 : ℕ) : ℝ) * ‖η‖)
        (norm_covectorWedge_le η p) := rfl

@[simp, grind =]
theorem covectorWedgeCLM_apply (η : E [⋀^Fin 1]→L[ℝ] ℝ) (p : ℕ)
    (α : E [⋀^Fin p]→L[ℝ] ℝ) :
    covectorWedgeCLM η p α = covectorWedge η p α := rfl

/-- The underlying linear map of `covectorWedgeCLM` equals `covectorWedgeLinear`. -/
theorem covectorWedgeCLM_toLinearMap (η : E [⋀^Fin 1]→L[ℝ] ℝ) (p : ℕ) :
    (covectorWedgeCLM η p : (E [⋀^Fin p]→L[ℝ] ℝ) →ₗ[ℝ] (E [⋀^Fin (p + 1)]→L[ℝ] ℝ)) =
      covectorWedgeLinear η p := by
  ext α v
  simp

/-- Alternatizing the linear family `v ↦ L v • α` for a continuous linear functional `L : E →L[ℝ] ℝ`
equals left exterior multiplication `covectorWedge` by `L` regarded as a continuous $1$-form. -/
theorem alternatizeUncurryFin_smulRight_eq_covectorWedge (L : E →L[ℝ] ℝ) (p : ℕ)
    (α : E [⋀^Fin p]→L[ℝ] ℝ) :
    alternatizeUncurryFin (L.smulRight α) =
      covectorWedge (ofSubsingleton ℝ E ℝ 0 L) p α := by
  ext v
  rw [alternatizeUncurryFin_smulRight_apply, covectorWedge_apply, wedge_def]
  have hlsmul : ContinuousLinearMap.lsmul ℝ ℝ = ContinuousLinearMap.mul ℝ ℝ := by
    apply ContinuousLinearMap.ext
    intro a
    apply ContinuousLinearMap.ext
    intro b
    simp
  simp_rw [hlsmul]

/-- Interior product with `v` of `η ∧ α` for a $0$-form `α`: `ι_v (η ∧ α) = η(v) • α`. -/
@[simp]
theorem curryLeft_covectorWedge_zero (η : E [⋀^Fin 1]→L[ℝ] ℝ)
    (α : E [⋀^Fin 0]→L[ℝ] ℝ) (v : E) :
    (covectorWedge η 0 α).curryLeft v = η ![v] • α := by
  ext w
  rw [curryLeft_apply_apply, covectorWedge_apply, wedge_def, pairedWedge_apply_zero_right,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul, ContinuousLinearMap.mul_apply']
  have hcast : (Matrix.vecCons v w ∘ Fin.cast (Nat.add_comm 1 0)) = ![v] := by
    ext i
    fin_cases i
    rfl
  have hw : (0 : Fin 0 → E) = w := Subsingleton.elim _ _
  rw [hcast, hw]

/-- Interior-product antiderivation rule for left exterior multiplication by a $1$-form `η` on a
$(p + 1)$-form `α`: `ι_v (η ∧ α) = η(v) • α - η ∧ ι_v α`. -/
theorem curryLeft_covectorWedge_succ (η : E [⋀^Fin 1]→L[ℝ] ℝ) (p : ℕ)
    (α : E [⋀^Fin (p + 1)]→L[ℝ] ℝ) (v : E) :
    (covectorWedge η (p + 1) α).curryLeft v =
      η ![v] • α - covectorWedge η p (α.curryLeft v) := by
  ext w
  rw [curryLeft_apply_apply, covectorWedge_apply, wedge_def]
  have hvec : (Matrix.vecCons v w ∘ Fin.cast (Nat.add_comm 1 (p + 1))) =
      Matrix.vecCons v (w ∘ Fin.cast (Nat.add_comm 1 p)) := by
    ext i
    refine Fin.cases rfl (fun _ ↦ rfl) i
  rw [hvec]
  change (pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
      (ContinuousLinearMap.mul ℝ ℝ).continuous₂ η α).curryLeft v
      (w ∘ Fin.cast (Nat.add_comm 1 p)) = _
  rw [curryLeft_pairedWedge (k := 0) (l := p) (ContinuousLinearMap.mul ℝ ℝ) η α v,
    pairedWedge_apply_zero_left]
  have hη : η.curryLeft v 0 = η ![v] := by
    rw [curryLeft_apply_apply]
    congr 1
    ext i
    fin_cases i
    rfl
  have hw : (((w ∘ Fin.cast (Nat.add_comm 1 p)) ∘
      Fin.cast (show 0 + (p + 1) = 0 + 1 + p by omega)) ∘
      Fin.cast (Nat.zero_add (p + 1)).symm) = w := rfl
  rw [hη, hw, ContinuousLinearMap.mul_apply']
  simp only [zero_add, pow_one, smul_eq_mul, ContinuousAlternatingMap.sub_apply,
    ContinuousAlternatingMap.smul_apply, covectorWedge_apply, wedge_def]
  ring

/-- Base-degree Koszul homotopy identity: if `η(v) = 1`, then `ι_v (η ∧ α) = α` for every
$0$-form `α`. -/
theorem koszul_homotopy_zero {η : E [⋀^Fin 1]→L[ℝ] ℝ} {v : E} (hv : η ![v] = 1)
    (α : E [⋀^Fin 0]→L[ℝ] ℝ) :
    (covectorWedge η 0 α).curryLeft v = α := by
  rw [curryLeft_covectorWedge_zero, hv, one_smul]

/-- Higher-degree Koszul homotopy identity: if `η(v) = 1`, then
`ι_v (η ∧ α) + η ∧ ι_v α = α` for every $(p + 1)$-form `α`. -/
theorem koszul_homotopy_succ {η : E [⋀^Fin 1]→L[ℝ] ℝ} {v : E} (hv : η ![v] = 1)
    (p : ℕ) (α : E [⋀^Fin (p + 1)]→L[ℝ] ℝ) :
    (covectorWedge η (p + 1) α).curryLeft v + covectorWedge η p (α.curryLeft v) = α := by
  rw [curryLeft_covectorWedge_succ, hv, one_smul, sub_add_cancel]

/-- Every nonzero continuous $1$-form attains the value `1` on some vector. -/
theorem exists_eval_eq_one_of_ne_zero {η : E [⋀^Fin 1]→L[ℝ] ℝ} (hη : η ≠ 0) :
    ∃ v : E, η ![v] = 1 := by
  by_contra! h
  apply hη
  ext w
  have hw : w = ![w 0] := by
    ext i
    fin_cases i
    rfl
  rw [hw, ContinuousAlternatingMap.coe_zero, Pi.zero_apply]
  by_contra hw0
  let L : E →L[ℝ] ℝ := (ofSubsingleton ℝ E ℝ 0).symm η
  have hL : ∀ x : E, L x = η ![x] := by
    intro x
    change η (Function.const (Fin 1) x) = η ![x]
    congr 1
    ext i
    fin_cases i
    rfl
  have hev : η ![(η ![w 0])⁻¹ • w 0] = 1 := by
    rw [← hL, map_smul, hL, smul_eq_mul, inv_mul_cancel₀ hw0]
  exact h _ hev

private lemma wedge_self_one (η : E [⋀^Fin 1]→L[ℝ] ℝ) : η.wedge η = 0 := by
  ext v
  have hv : v = ![v 0, v 1] := by
    ext i
    fin_cases i <;> rfl
  rw [hv, wedge_apply_one_one, ContinuousAlternatingMap.coe_zero, Pi.zero_apply]
  ring

/-- Wedging twice with the same $1$-form gives zero: `η ∧ (η ∧ α) = 0`. -/
@[simp]
theorem covectorWedge_covectorWedge (η : E [⋀^Fin 1]→L[ℝ] ℝ) (p : ℕ)
    (α : E [⋀^Fin p]→L[ℝ] ℝ) :
    covectorWedge η (p + 1) (covectorWedge η p α) = 0 := by
  apply AltAlgebra.of_injective (p + 1 + 1)
  rw [_root_.map_zero, covectorWedge_def, AltAlgebra.of_domDomCongr (Nat.add_comm 1 (p + 1)),
    ← AltAlgebra.of_mul_of, covectorWedge_def,
    AltAlgebra.of_domDomCongr (Nat.add_comm 1 p), ← AltAlgebra.of_mul_of,
    ← mul_assoc, AltAlgebra.of_mul_of, wedge_self_one, _root_.map_zero, zero_mul]

end CovectorWedge

/-! ### Algebraic Koszul cochain complex and exactness -/

section KoszulComplex

/-- The $\mathbb{N}$-graded algebraic Koszul cochain complex on $\mathbb{R}^d$ associated with a
continuous $1$-form `η`, with degree-$p$ term `EuclideanSpace ℝ (Fin d) [⋀^Fin p]→L[ℝ] ℝ` and
differential `covectorWedgeLinear η p`. -/
def koszulCochainComplex (d : ℕ)
    (η : EuclideanSpace ℝ (Fin d) [⋀^Fin 1]→L[ℝ] ℝ) :
    CochainComplex (ModuleCat ℝ) ℕ :=
  CochainComplex.of
    (fun p ↦ ModuleCat.of ℝ (EuclideanSpace ℝ (Fin d) [⋀^Fin p]→L[ℝ] ℝ))
    (fun p ↦ ModuleCat.ofHom (covectorWedgeLinear η p))
    (fun p ↦ by
      ext α
      simp)

/-- Definitional unfolding of `koszulCochainComplex`. -/
theorem koszulCochainComplex_def (d : ℕ)
    (η : EuclideanSpace ℝ (Fin d) [⋀^Fin 1]→L[ℝ] ℝ) :
    koszulCochainComplex d η =
      CochainComplex.of
        (fun p ↦ ModuleCat.of ℝ (EuclideanSpace ℝ (Fin d) [⋀^Fin p]→L[ℝ] ℝ))
        (fun p ↦ ModuleCat.ofHom (covectorWedgeLinear η p))
        (fun p ↦ by
          ext α
          simp) := rfl

@[simp]
theorem koszulCochainComplex_X (d : ℕ)
    (η : EuclideanSpace ℝ (Fin d) [⋀^Fin 1]→L[ℝ] ℝ) (p : ℕ) :
    (koszulCochainComplex d η).X p =
      ModuleCat.of ℝ (EuclideanSpace ℝ (Fin d) [⋀^Fin p]→L[ℝ] ℝ) := rfl

@[simp]
theorem koszulCochainComplex_d (d : ℕ)
    (η : EuclideanSpace ℝ (Fin d) [⋀^Fin 1]→L[ℝ] ℝ) (p : ℕ) :
    (koszulCochainComplex d η).d p (p + 1) = ModuleCat.ofHom (covectorWedgeLinear η p) := by
  dsimp [koszulCochainComplex]
  exact CochainComplex.of_d _ _ p

/-- Contracting homotopy `Homotopy (𝟙 (koszulCochainComplex d η)) 0` induced by interior
multiplication with a vector `v` satisfying `η(v) = 1`. -/
def koszulContractingHomotopy (d : ℕ)
    {η : EuclideanSpace ℝ (Fin d) [⋀^Fin 1]→L[ℝ] ℝ}
    {v : EuclideanSpace ℝ (Fin d)} (hv : η ![v] = 1) :
    Homotopy (𝟙 (koszulCochainComplex d η)) 0 where
  hom i j :=
    if h : j + 1 = i then
      eqToHom (by subst h; rfl) ≫
        ModuleCat.ofHom
          ({ toFun := fun α ↦ α.curryLeft v
             map_add' := fun α β ↦ ContinuousAlternatingMap.ext fun w ↦ by simp
             map_smul' := fun c α ↦ ContinuousAlternatingMap.ext fun w ↦ by simp } :
            (EuclideanSpace ℝ (Fin d) [⋀^Fin (j + 1)]→L[ℝ] ℝ) →ₗ[ℝ]
              (EuclideanSpace ℝ (Fin d) [⋀^Fin j]→L[ℝ] ℝ)) ≫
        eqToHom rfl
    else 0
  zero i j hij := by
    simp only [ComplexShape.up_Rel] at hij
    split_ifs with h
    · exact absurd h hij
    · rfl
  comm i := by
    cases i with
    | zero =>
      rw [dNext_eq _ (show (ComplexShape.up ℕ).Rel 0 1 from rfl),
        prevD_eq_zero _ 0 (by simp), add_zero, HomologicalComplex.zero_f_apply, add_zero]
      apply ModuleCat.hom_ext
      ext α
      dsimp only [koszulCochainComplex]
      simp only [HomologicalComplex.id_f, ModuleCat.hom_id, ↓reduceDIte, eqToHom_refl,
        Category.comp_id, ModuleCat.hom_comp, ModuleCat.hom_ofHom]
      exact (koszul_homotopy_zero hv α).symm
    | succ p =>
      rw [dNext_eq _ (show (ComplexShape.up ℕ).Rel (p + 1) (p + 1 + 1) from rfl),
        prevD_eq _ (show (ComplexShape.up ℕ).Rel p (p + 1) from rfl),
        HomologicalComplex.zero_f_apply, add_zero]
      apply ModuleCat.hom_ext
      ext α
      dsimp only [koszulCochainComplex]
      simp only [HomologicalComplex.id_f, ModuleCat.hom_id, CochainComplex.of_d, ↓reduceDIte,
        eqToHom_refl, Category.comp_id]
      exact (koszul_homotopy_succ hv p α).symm

theorem koszulContractingHomotopy_hom_succ (d : ℕ)
    {η : EuclideanSpace ℝ (Fin d) [⋀^Fin 1]→L[ℝ] ℝ}
    {v : EuclideanSpace ℝ (Fin d)} (hv : η ![v] = 1) (p : ℕ)
    (α : EuclideanSpace ℝ (Fin d) [⋀^Fin (p + 1)]→L[ℝ] ℝ) :
    (koszulContractingHomotopy d hv).hom (p + 1) p α = α.curryLeft v := by
  dsimp only [koszulContractingHomotopy, koszulCochainComplex]
  simp only [↓reduceDIte, eqToHom_refl, Category.comp_id]
  rfl

/-- The algebraic Koszul cochain complex of any nonzero $1$-form is exact at every degree `p`. -/
theorem koszulCochainComplex_exactAt {d : ℕ}
    {η : EuclideanSpace ℝ (Fin d) [⋀^Fin 1]→L[ℝ] ℝ} (hη : η ≠ 0) (p : ℕ) :
    (koszulCochainComplex d η).ExactAt p := by
  obtain ⟨v, hv⟩ := exists_eval_eq_one_of_ne_zero hη
  have hH := (koszulContractingHomotopy d hv).homologyMap_eq p
  rw [HomologicalComplex.homologyMap_id, HomologicalComplex.homologyMap_zero] at hH
  exact (HomologicalComplex.exactAt_iff_isZero_homology _ _).mpr
    ((Limits.IsZero.iff_id_eq_zero _).mpr hH)

/-- The algebraic Koszul cochain complex of any nonzero $1$-form is acyclic. -/
theorem koszulCochainComplex_acyclic {d : ℕ}
    {η : EuclideanSpace ℝ (Fin d) [⋀^Fin 1]→L[ℝ] ℝ} (hη : η ≠ 0) :
    (koszulCochainComplex d η).Acyclic :=
  fun p ↦ koszulCochainComplex_exactAt hη p

/-- For a nonzero continuous $1$-form `η`, exterior multiplication `covectorWedgeLinear η 0` has
trivial kernel. -/
theorem ker_covectorWedgeLinear_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {η : E [⋀^Fin 1]→L[ℝ] ℝ} (hη : η ≠ 0) :
    LinearMap.ker (covectorWedgeLinear η 0) = ⊥ := by
  obtain ⟨v, hv⟩ := exists_eval_eq_one_of_ne_zero hη
  rw [eq_bot_iff]
  intro α hα
  rw [LinearMap.mem_ker, covectorWedgeLinear_apply] at hα
  rw [Submodule.mem_bot, ← koszul_homotopy_zero hv α, hα, curryLeft_zero, _root_.zero_apply]

/-- For a nonzero continuous $1$-form `η`, exterior multiplication `covectorWedge η 0` is
injective. -/
theorem injective_covectorWedge_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {η : E [⋀^Fin 1]→L[ℝ] ℝ} (hη : η ≠ 0) :
    Function.Injective (covectorWedge η 0) :=
  LinearMap.ker_eq_bot.mp (ker_covectorWedgeLinear_zero hη)

/-- Middle-degree exactness of the Koszul complex as a linear-map identity:
`range (covectorWedgeLinear η p) = ker (covectorWedgeLinear η (p + 1))` whenever `η ≠ 0`. -/
theorem range_covectorWedgeLinear_eq_ker {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {η : E [⋀^Fin 1]→L[ℝ] ℝ} (hη : η ≠ 0) (p : ℕ) :
    LinearMap.range (covectorWedgeLinear η p) =
      LinearMap.ker (covectorWedgeLinear η (p + 1)) := by
  ext α
  simp only [LinearMap.mem_range, LinearMap.mem_ker, covectorWedgeLinear_apply]
  constructor
  · rintro ⟨β, rfl⟩
    exact covectorWedge_covectorWedge η p β
  · intro hα
    obtain ⟨v, hv⟩ := exists_eval_eq_one_of_ne_zero hη
    refine ⟨α.curryLeft v, ?_⟩
    have hh := koszul_homotopy_succ hv p α
    rw [hα, curryLeft_zero, _root_.zero_apply, zero_add] at hh
    exact hh

/-- Top-degree surjectivity of the Koszul complex on $\mathbb{R}^d$ ($d \ge 1$):
`covectorWedgeLinear η (d - 1)` is surjective onto top-degree $d$-forms whenever `η ≠ 0`. -/
theorem surjective_covectorWedgeLinear_pred {d : ℕ} (hd : 1 ≤ d)
    {η : EuclideanSpace ℝ (Fin d) [⋀^Fin 1]→L[ℝ] ℝ} (hη : η ≠ 0) :
    Function.Surjective (covectorWedgeLinear η (d - 1)) := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  intro α
  change ∃ β, covectorWedgeLinear η p β = α
  rw [← LinearMap.mem_range, range_covectorWedgeLinear_eq_ker hη p, LinearMap.mem_ker,
    covectorWedgeLinear_apply]
  exact eq_zero_of_finrank_lt _ (by simp)

/-- Top-degree range identity of the Koszul complex on $\mathbb{R}^d$ ($d \ge 1$):
`range (covectorWedgeLinear η (d - 1)) = ⊤` whenever `η ≠ 0`. -/
theorem range_covectorWedgeLinear_pred_eq_top {d : ℕ} (hd : 1 ≤ d)
    {η : EuclideanSpace ℝ (Fin d) [⋀^Fin 1]→L[ℝ] ℝ} (hη : η ≠ 0) :
    LinearMap.range (covectorWedgeLinear η (d - 1)) = ⊤ :=
  LinearMap.range_eq_top.mpr (surjective_covectorWedgeLinear_pred hd hη)

end KoszulComplex

end Papers.arxiv_2607_22478

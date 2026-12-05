module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boxiao Chen, Jiashuo Jiang, Stefanus Jasin,
   "Decentralized Multi-product Pricing: Diagonal Dominance, Nash Equilibrium, and Price of
   Anarchy", arXiv:2601.18117 (v2), https://arxiv.org/abs/2601.18117. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_18117.NonlinearPoA
public import Papers.arxiv_2601_18117.NonlinearUniqueness

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Nonlinear Demand Examples (`ex:nl-own` and `ex:nl-cross`)

Formalizes Section 6.3 (`ex:nl-own` and `ex:nl-cross`, `lines 2413–2455`) and Appendix F.5
(`lines 3870–3947`) of `paper.tex` (`arXiv:2601.18117v2`,
Chen–Jiang–Jasin), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
- `ex:nl-own`: `nlOwnQuadDemand`, `C^2` smoothness, Jacobian, concave Hessian, nonnegativity on
  `priceBox pBar`, Jacobian dominance, marginal-revenue dominance (`κ = μ / 2`), uniqueness,
  geometric convergence, `poaBoundFun μ ≤ PoA`, and a `2 × 2` asymmetric witness.
- `ex:nl-cross`: `nlCrossQuadDemand`, `C^2` smoothness, Jacobian, rank-one Hessian
  `-2 γ_i w wᵀ ≤ 0`, `ex_nl_cross_poa_of_assump`, Appendix F.5 verification including `R* > 0`
  in `ex_nl_cross_poa`, and a `2 × 2` asymmetric witness.

## Formalization Notes

None.
-/

public section

open scoped Matrix MatrixOrder Topology

namespace Papers.arxiv_2601_18117

section Helpers

private noncomputable def linRowCLM {ι : Type*} [Fintype ι] (c : ι → ℝ) : (ι → ℝ) →L[ℝ] ℝ :=
  ∑ k, c k • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) k

private lemma linRowCLM_apply {ι : Type*} [Fintype ι] (c v : ι → ℝ) :
    linRowCLM c v = ∑ k, c k * v k := by simp [linRowCLM, smul_eq_mul]

private lemma linRowCLM_contDiff {ι : Type*} [Fintype ι] (c : ι → ℝ) :
    ContDiff ℝ 2 (fun p : ι → ℝ ↦ ∑ k, c k * p k) := by
  simpa only [← linRowCLM_apply] using (linRowCLM c).contDiff

private lemma linRowCLM_hasFDerivAt {ι : Type*} [Fintype ι] (c p : ι → ℝ) :
    HasFDerivAt (fun q : ι → ℝ ↦ ∑ k, c k * q k) (linRowCLM c) p := by
  simpa only [← linRowCLM_apply] using (linRowCLM c).hasFDerivAt

private lemma contDiff_affSubMulSq {ι : Type*} [Fintype ι] (a₀ : ℝ) (b : ι → ℝ) (c : ℝ)
    {g : (ι → ℝ) → ℝ} (hg : ContDiff ℝ 2 g) :
    ContDiff ℝ 2 (fun p : ι → ℝ ↦ a₀ + ∑ j, b j * p j - c * (g p) ^ 2) :=
  (contDiff_const.add (linRowCLM_contDiff b)).sub (contDiff_const.mul (hg.pow 2))

private lemma hasFDerivAt_affSubMulSq {ι : Type*} [Fintype ι] (a₀ : ℝ) (b : ι → ℝ) (c : ℝ)
    {g : (ι → ℝ) → ℝ} {g' : (ι → ℝ) →L[ℝ] ℝ} {p : ι → ℝ} (hg : HasFDerivAt g g' p) :
    HasFDerivAt (fun q : ι → ℝ ↦ a₀ + ∑ j, b j * q j - c * (g q) ^ 2)
      (linRowCLM b - (2 * c * g p) • g') p := by
  have h1 : HasFDerivAt (fun q : ι → ℝ ↦ a₀ + ∑ j, b j * q j) (linRowCLM b) p := by
    simpa using (hasFDerivAt_const a₀ p).fun_add (linRowCLM_hasFDerivAt b p)
  have hsq : HasFDerivAt (fun q : ι → ℝ ↦ (g q) ^ 2) ((2 * g p) • g') p := by
    simpa only [sq] using (hg.fun_mul hg).congr_fderiv (by ext v; simp; ring)
  have h2 : HasFDerivAt (fun q : ι → ℝ ↦ c * (g q) ^ 2) ((2 * c * g p) • g') p := by
    simpa [smul_smul, mul_assoc, mul_left_comm, mul_comm] using hsq.const_mul c
  exact h1.fun_sub h2

private lemma fderiv_coord_const_sub_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ℝ) (c p : ι → ℝ) (k : ι) :
    fderiv ℝ (fun q : ι → ℝ ↦ a - b * ∑ l, c l * q l) p (Pi.single k 1) = -(b * c k) := by
  have hd : HasFDerivAt (fun q : ι → ℝ ↦ a - b * ∑ l, c l * q l) (-(b • linRowCLM c)) p := by
    simpa using (hasFDerivAt_const a p).fun_sub ((linRowCLM_hasFDerivAt c p).const_mul b)
  rw [hd.fderiv]; simp only [neg_apply, smul_apply, linRowCLM_apply, smul_eq_mul]
  rw [Finset.sum_eq_single k (fun l _ hlk ↦ by simp [hlk]) (by simp)]; simp

private lemma affineDemand_ge_neg_lower {ι : Type*} [Fintype ι] [DecidableEq ι]
    {pBar p : ι → ℝ} (hp : p ∈ priceBox pBar) (B : Matrix ι ι ℝ) {i : ι} (hB_neg : B i i < 0) :
    -((-B i i) * pBar i +
      ∑ j ∈ Finset.univ.erase i, (if B i j < 0 then |B i j| * pBar j else 0)) ≤
      ∑ j, B i j * p j := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hpi := mem_priceBox_iff.mp hp i
  have hdiag : -((-B i i) * pBar i) ≤ B i i * p i := by nlinarith [hpi.1, hpi.2]
  have hoff : -(∑ j ∈ Finset.univ.erase i, if B i j < 0 then |B i j| * pBar j else 0) ≤
      ∑ j ∈ Finset.univ.erase i, B i j * p j := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_le_sum fun j _ ↦ ?_
    have hpj := mem_priceBox_iff.mp hp j; split_ifs with hneg
    · rw [abs_of_neg hneg]; nlinarith [hpj.1, hpj.2]
    · have hnn : 0 ≤ B i j := not_lt.mp hneg; rw [neg_zero]; exact mul_nonneg hnn hpj.1
  linarith

private lemma dot_mem_priceBox_bounds {ι : Type*} [Fintype ι] {pBar p w : ι → ℝ}
    (hw : ∀ j, 0 ≤ w j) (hp : p ∈ priceBox pBar) : 0 ≤ w ⬝ᵥ p ∧ w ⬝ᵥ p ≤ w ⬝ᵥ pBar :=
  ⟨Finset.sum_nonneg fun j _ ↦ mul_nonneg (hw j) (mem_priceBox_iff.mp hp j).1,
   Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (mem_priceBox_iff.mp hp j).2 (hw j)⟩

private lemma exists_pos_revenue_of_single_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {pBar : ι → ℝ} (hpBar : ∀ i, 0 < pBar i) {F : ι → (ι → ℝ) → ℝ} (i : ι) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t ≤ pBar i) (hFt : 0 < F i (t • Pi.single i (1 : ℝ))) :
    t ∈ Set.Ioc 0 (pBar i) ∧ t • Pi.single i (1 : ℝ) ∈ priceBox pBar ∧
      0 < nlRevenue F (t • Pi.single i (1 : ℝ)) := by
  have hmem : t • Pi.single i (1 : ℝ) ∈ priceBox pBar := mem_priceBox_iff.mpr fun j ↦ by
    by_cases hj : j = i
    · subst hj; simpa using ⟨ht0.le, ht1⟩
    · simp [hj, (hpBar j).le]
  have hrev : nlRevenue F (t • Pi.single i (1 : ℝ)) = t * F i (t • Pi.single i (1 : ℝ)) := by
    rw [nlRevenue_def, Finset.sum_eq_single i] <;> simp +contextual
  exact ⟨⟨ht0, ht1⟩, hmem, hrev ▸ mul_pos ht0 hFt⟩

end Helpers

/-! ### Example `ex:nl-own`: Nonlinear Own-Price Effects with Directed Interactions -/

section NonlinearOwnQuad

variable {ι : Type*}

/-- Nonlinear own-price quadratic demand `F_i(p) = a_i + ∑_j b_{ij} p_j - γ_i p_i^2`
(`ex:nl-own`, `paper.tex:2417`). -/
noncomputable def nlOwnQuadDemand [Fintype ι] (a : ι → ℝ) (B : Matrix ι ι ℝ) (γ : ι → ℝ)
    (i : ι) (p : ι → ℝ) : ℝ :=
  a i + ∑ j, B i j * p j - γ i * (p i) ^ 2

theorem nlOwnQuadDemand_def [Fintype ι] (a : ι → ℝ) (B : Matrix ι ι ℝ) (γ : ι → ℝ) (i : ι) :
    nlOwnQuadDemand a B γ i = fun p ↦ a i + ∑ j, B i j * p j - γ i * (p i) ^ 2 := by rfl

@[simp] theorem nlOwnQuadDemand_apply [Fintype ι] (a : ι → ℝ) (B : Matrix ι ι ℝ) (γ : ι → ℝ)
    (i : ι) (p : ι → ℝ) :
    nlOwnQuadDemand a B γ i p = a i + ∑ j, B i j * p j - γ i * (p i) ^ 2 := by rfl

section OwnCalculus

variable [Fintype ι]

/-- Smoothness (`ContDiff ℝ 2`) of `nlOwnQuadDemand a B γ i`. -/
theorem contDiff_nlOwnQuadDemand (a : ι → ℝ) (B : Matrix ι ι ℝ) (γ : ι → ℝ) (i : ι) :
    ContDiff ℝ 2 (nlOwnQuadDemand a B γ i) := by
  rw [nlOwnQuadDemand_def]
  exact contDiff_affSubMulSq (a i) (fun j ↦ B i j) (γ i)
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).contDiff

/-- Smoothness (`ContDiffOn ℝ 2 _ Set.univ`) of `nlOwnQuadDemand a B γ i`. -/
theorem contDiffOn_nlOwnQuadDemand (a : ι → ℝ) (B : Matrix ι ι ℝ) (γ : ι → ℝ) (i : ι) :
    ContDiffOn ℝ 2 (nlOwnQuadDemand a B γ i) Set.univ :=
  (contDiff_nlOwnQuadDemand a B γ i).contDiffOn

private lemma hasFDerivAt_nlOwnQuadDemand (a : ι → ℝ) (B : Matrix ι ι ℝ) (γ : ι → ℝ) (i : ι)
    (p : ι → ℝ) :
    HasFDerivAt (nlOwnQuadDemand a B γ i)
      (linRowCLM (fun k ↦ B i k) -
        (2 * γ i * p i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i) p := by
  rw [nlOwnQuadDemand_def]
  exact hasFDerivAt_affSubMulSq (a i) (fun k ↦ B i k) (γ i)
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).hasFDerivAt)

/-- Jacobian formula for `nlOwnQuadDemand`: `b_{ii}(p) = b_{ii} - 2 γ_i p_i` and
`b_{ij}(p) = b_{ij}` for `j ≠ i` (`ex:nl-own`, `paper.tex:2421-2422`). -/
theorem nlJacobian_nlOwnQuadDemand [DecidableEq ι] (a : ι → ℝ) (B : Matrix ι ι ℝ) (γ : ι → ℝ)
    (p : ι → ℝ) (i j : ι) :
    nlJacobian (nlOwnQuadDemand a B γ) p i j =
      if i = j then B i i - 2 * γ i * p i else B i j := by
  rw [nlJacobian_apply, (hasFDerivAt_nlOwnQuadDemand a B γ i p).fderiv]
  simp only [sub_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, linRowCLM_apply]
  rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hkj]) (by simp)]
  simp only [Pi.single_eq_same, mul_one]; by_cases hij : i = j <;> simp [hij]

/-- Exact coordinate Hessian of `nlOwnQuadDemand a B γ i`: `diag(-2 γ_i e_i)`. -/
theorem coordHessian_nlOwnQuadDemand [DecidableEq ι] (a : ι → ℝ) (B : Matrix ι ι ℝ) (γ : ι → ℝ)
    (i : ι) (p : ι → ℝ) :
    ConvexAnalysis.coordHessian (nlOwnQuadDemand a B γ i) p =
      Matrix.diagonal (Pi.single i (-(2 * γ i))) := by
  ext k l; rw [ConvexAnalysis.coordHessian_apply, Matrix.diagonal_apply]
  have hf_eq : (fun y : ι → ℝ ↦ fderiv ℝ (nlOwnQuadDemand a B γ i) y (Pi.single l 1)) =
      fun y ↦ if i = l then B i i - 2 * γ i * y i else B i l := by
    ext y; have h := nlJacobian_nlOwnQuadDemand a B γ y i l; rwa [nlJacobian_apply] at h
  rw [hf_eq]; by_cases hil : i = l
  · subst hil; simp only [↓reduceIte]
    rw [show (fun y : ι → ℝ ↦ B i i - 2 * γ i * y i) =
        fun y ↦ B i i - (2 * γ i) * ∑ m, Pi.single i (1 : ℝ) m * y m from funext fun y ↦ by
      rw [Finset.sum_eq_single i] <;> simp +contextual [mul_assoc], fderiv_coord_const_sub_mul]
    by_cases hki : k = i <;> simp [hki]
  · simp only [hil, ↓reduceIte, (hasFDerivAt_const (B i l) p).fderiv, zero_apply]
    split_ifs with hkl
    · subst hkl; simp [Ne.symm hil]
    · rfl

/-- Joint demand concavity `coordHessian ≤ 0` for `nlOwnQuadDemand` whenever `0 ≤ γ i`
(`ex:nl-own`, `paper.tex:2423`). -/
theorem coordHessian_nlOwnQuadDemand_nonpos [DecidableEq ι] (a : ι → ℝ) (B : Matrix ι ι ℝ)
    (γ : ι → ℝ) {i : ι} (hγ : 0 ≤ γ i) (p : ι → ℝ) :
    ConvexAnalysis.coordHessian (nlOwnQuadDemand a B γ i) p ≤ 0 := by
  have hmat : -Matrix.diagonal (Pi.single i (-(2 * γ i))) =
      Matrix.diagonal (Pi.single i (2 * γ i)) := by
    ext k l; simp only [Matrix.neg_apply, Matrix.diagonal_apply]
    by_cases hkl : k = l
    · subst hkl; by_cases hki : k = i <;> simp [hki]
    · simp [hkl]
  rw [Matrix.le_iff, zero_sub, coordHessian_nlOwnQuadDemand, hmat, Matrix.posSemidef_diagonal_iff]
  intro k; by_cases hki : k = i
  · subst hki; simp [mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hγ]
  · simp [hki]

/-- Demand nonnegativity on `priceBox pBar` for `nlOwnQuadDemand` (`ex:nl-own`,
`paper.tex:2425-2428`). -/
theorem nlOwnQuadDemand_nonneg [DecidableEq ι] {pBar a : ι → ℝ} {B : Matrix ι ι ℝ} {γ : ι → ℝ}
    {i : ι} (hγ : 0 ≤ γ i) (hB_neg : B i i < 0)
    (ha : (-B i i) * pBar i + γ i * (pBar i) ^ 2 +
      ∑ j ∈ Finset.univ.erase i, (if B i j < 0 then |B i j| * pBar j else 0) ≤ a i)
    {p : ι → ℝ} (hp : p ∈ priceBox pBar) : 0 ≤ nlOwnQuadDemand a B γ i p := by
  rw [nlOwnQuadDemand_apply]; have hpi := mem_priceBox_iff.mp hp i
  have hsq : (p i) ^ 2 ≤ (pBar i) ^ 2 := by nlinarith [hpi.1, hpi.2]
  have hquad : -(γ i * (pBar i) ^ 2) ≤ -(γ i * (p i) ^ 2) := by nlinarith
  linarith [affineDemand_ge_neg_lower hp B hB_neg]

/-- Preservation of own-price negativity and two-sided Jacobian dominance on `priceBox pBar` for
`nlOwnQuadDemand` (`ex:nl-own`, `paper.tex:2421-2422`). -/
theorem nlOwnQuadDemand_diagDom [DecidableEq ι] {pBar a : ι → ℝ} {B : Matrix ι ι ℝ} {γ : ι → ℝ}
    {μ : ℝ} (hB_neg : ∀ i, B i i < 0)
    (hB_dom : ∀ i, max (∑ j ∈ Finset.univ.erase i, |B i j|)
      (∑ j ∈ Finset.univ.erase i, |B j i|) ≤ μ * |B i i|)
    (hγ : ∀ i, 0 ≤ γ i) {p : ι → ℝ} (hp : p ∈ priceBox pBar) :
    (∀ i, nlJacobian (nlOwnQuadDemand a B γ) p i i < 0) ∧
      (∀ i, max (∑ j ∈ Finset.univ.erase i, |nlJacobian (nlOwnQuadDemand a B γ) p i j|)
        (∑ j ∈ Finset.univ.erase i, |nlJacobian (nlOwnQuadDemand a B γ) p j i|) ≤
        μ * |nlJacobian (nlOwnQuadDemand a B γ) p i i|) := by
  have hdiag : ∀ i, nlJacobian (nlOwnQuadDemand a B γ) p i i < 0 := fun i ↦ by
    rw [nlJacobian_nlOwnQuadDemand, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    nlinarith [hB_neg i, hγ i, (mem_priceBox_iff.mp hp i).1]
  refine ⟨hdiag, fun i ↦ ?_⟩; let _ : Nonempty ι := ⟨i⟩
  have hμ0 : 0 ≤ μ := nonneg_of_twoSided_diagDom hB_neg hB_dom
  have hrow : ∑ j ∈ Finset.univ.erase i, |nlJacobian (nlOwnQuadDemand a B γ) p i j| =
      ∑ j ∈ Finset.univ.erase i, |B i j| := Finset.sum_congr rfl fun j hj ↦ by
    rw [nlJacobian_nlOwnQuadDemand, ite_eq_right_iff.mpr fun h ↦
      absurd h (Finset.ne_of_mem_erase hj).symm]
  have hcol : ∑ j ∈ Finset.univ.erase i, |nlJacobian (nlOwnQuadDemand a B γ) p j i| =
      ∑ j ∈ Finset.univ.erase i, |B j i| := Finset.sum_congr rfl fun j hj ↦ by
    rw [nlJacobian_nlOwnQuadDemand, ite_eq_right_iff.mpr fun h ↦
      absurd h (Finset.ne_of_mem_erase hj)]
  have hle_diag : |B i i| ≤ |nlJacobian (nlOwnQuadDemand a B γ) p i i| := by
    rw [abs_of_neg (hdiag i), abs_of_neg (hB_neg i), nlJacobian_nlOwnQuadDemand,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h]; nlinarith [hγ i, (mem_priceBox_iff.mp hp i).1]
  rw [hrow, hcol]; exact (hB_dom i).trans (mul_le_mul_of_nonneg_left hle_diag hμ0)

/-- Marginal-revenue dominance (`eq:nl-marginal-dominance`) holds for `nlOwnQuadDemand` with
`κ = μ / 2` (`ex:nl-own`, `paper.tex:2429-2432`). -/
theorem nlOwnQuadDemand_marginalDom [DecidableEq ι] {pBar a : ι → ℝ} {B : Matrix ι ι ℝ}
    {γ : ι → ℝ} {μ : ℝ} (hB_neg : ∀ i, B i i < 0)
    (hB_dom : ∀ i, max (∑ j ∈ Finset.univ.erase i, |B i j|)
      (∑ j ∈ Finset.univ.erase i, |B j i|) ≤ μ * |B i i|)
    (hγ : ∀ i, 0 ≤ γ i) {p : ι → ℝ} (hp : p ∈ priceBox pBar) (i : ι) :
    ∑ j ∈ Finset.univ.erase i, |nlJacobian (nlOwnQuadDemand a B γ) p i j +
      p i * fderiv ℝ (fun q ↦ nlJacobian (nlOwnQuadDemand a B γ) q i j) p (Pi.single i 1)| ≤
      (μ / 2) * (-2 * nlJacobian (nlOwnQuadDemand a B γ) p i i -
        p i * fderiv ℝ (fun q ↦ nlJacobian (nlOwnQuadDemand a B γ) q i i) p (Pi.single i 1)) := by
  let _ : Nonempty ι := ⟨i⟩; have hμ0 : 0 ≤ μ := nonneg_of_twoSided_diagDom hB_neg hB_dom
  have hlhs : ∑ j ∈ Finset.univ.erase i, |nlJacobian (nlOwnQuadDemand a B γ) p i j +
      p i * fderiv ℝ (fun q ↦ nlJacobian (nlOwnQuadDemand a B γ) q i j) p (Pi.single i 1)| =
      ∑ j ∈ Finset.univ.erase i, |B i j| := Finset.sum_congr rfl fun j hj ↦ by
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    have hfun : (fun q ↦ nlJacobian (nlOwnQuadDemand a B γ) q i j) = fun _ ↦ B i j :=
      funext fun q ↦ by rw [nlJacobian_nlOwnQuadDemand, ite_eq_right_iff.mpr fun h ↦ absurd h hij]
    rw [nlJacobian_nlOwnQuadDemand, ite_eq_right_iff.mpr fun h ↦ absurd h hij, hfun,
      (hasFDerivAt_const (B i j) p).fderiv, zero_apply, mul_zero, add_zero]
  have hd_diag : fderiv ℝ (fun q ↦ nlJacobian (nlOwnQuadDemand a B γ) q i i) p (Pi.single i 1) =
      -(2 * γ i) := by
    have hfun : (fun q ↦ nlJacobian (nlOwnQuadDemand a B γ) q i i) =
        fun q ↦ B i i - (2 * γ i) * ∑ m, Pi.single i (1 : ℝ) m * q m := funext fun q ↦ by
      rw [nlJacobian_nlOwnQuadDemand, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        Finset.sum_eq_single i] <;> simp +contextual [mul_assoc]
    rw [hfun, fderiv_coord_const_sub_mul]; simp
  have hbr : 2 * (-B i i) ≤ -2 * nlJacobian (nlOwnQuadDemand a B γ) p i i -
      p i * fderiv ℝ (fun q ↦ nlJacobian (nlOwnQuadDemand a B γ) q i i) p (Pi.single i 1) := by
    rw [nlJacobian_nlOwnQuadDemand, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hd_diag]
    nlinarith [hγ i, (mem_priceBox_iff.mp hp i).1]
  have hrow : ∑ j ∈ Finset.univ.erase i, |B i j| ≤ (μ / 2) * (2 * (-B i i)) := by
    have h := (le_max_left _ _).trans (hB_dom i); rw [abs_of_neg (hB_neg i)] at h; linarith
  rw [hlhs]; exact hrow.trans (mul_le_mul_of_nonneg_left hbr (by linarith))

/-- **Main theorem for `ex:nl-own`** (`paper.tex:2413-2436`): `R* > 0`, unique Nash
equilibrium, geometric convergence (`κ = μ / 2`), and `poaBoundFun μ ≤ nlPriceOfAnarchy`. -/
theorem ex_nl_own_uniqueness_and_poa [DecidableEq ι] [Nonempty ι] {pBar a : ι → ℝ}
    (hpBar : ∀ i, 0 < pBar i) {B : Matrix ι ι ℝ} {γ : ι → ℝ} {μ : ℝ}
    (hB_neg : ∀ i, B i i < 0) (hμ1 : μ < 1)
    (hB_dom : ∀ i, max (∑ j ∈ Finset.univ.erase i, |B i j|)
      (∑ j ∈ Finset.univ.erase i, |B j i|) ≤ μ * |B i i|)
    (hγ : ∀ i, 0 ≤ γ i)
    (ha : ∀ i, (-B i i) * pBar i + γ i * (pBar i) ^ 2 +
      ∑ j ∈ Finset.univ.erase i, (if B i j < 0 then |B i j| * pBar j else 0) ≤ a i) :
    (∃ p ∈ priceBox pBar, 0 < nlRevenue (nlOwnQuadDemand a B γ) p) ∧
      0 < nlCentralOptimalRevenue pBar (nlOwnQuadDemand a B γ) ∧
      (∃! x : ι → ℝ, IsNLPricingNashEquilibrium pBar (nlOwnQuadDemand a B γ) x) ∧
      (∀ x : ι → ℝ, IsNLPricingNashEquilibrium pBar (nlOwnQuadDemand a B γ) x →
        0 < nlRevenue (nlOwnQuadDemand a B γ) x ∧
        ∀ p₀ ∈ priceBox pBar,
          Filter.Tendsto (fun t : ℕ ↦ (nlBestResponse pBar (nlOwnQuadDemand a B γ))^[t] p₀)
            Filter.atTop (𝓝 x) ∧
          ∀ t : ℕ, ‖(nlBestResponse pBar (nlOwnQuadDemand a B γ))^[t] p₀ - x‖ ≤
            (μ / 2) ^ t * ‖p₀ - x‖) ∧
      poaBoundFun μ ≤ nlPriceOfAnarchy pBar (nlOwnQuadDemand a B γ) := by
  have hμ0 : 0 ≤ μ := nonneg_of_twoSided_diagDom hB_neg hB_dom
  have hF_smooth := contDiffOn_nlOwnQuadDemand a B γ
  have hF_nonneg : ∀ p ∈ priceBox pBar, ∀ i, 0 ≤ nlOwnQuadDemand a B γ i p :=
    fun p hp i ↦ nlOwnQuadDemand_nonneg (hγ i) (hB_neg i) (ha i) hp
  have hB_neg_p : ∀ p ∈ priceBox pBar, ∀ i, nlJacobian (nlOwnQuadDemand a B γ) p i i < 0 :=
    fun p hp ↦ (nlOwnQuadDemand_diagDom hB_neg hB_dom hγ hp).1
  have hDom_p : ∀ p ∈ priceBox pBar, ∀ i,
      max (∑ j ∈ Finset.univ.erase i, |nlJacobian (nlOwnQuadDemand a B γ) p i j|)
        (∑ j ∈ Finset.univ.erase i, |nlJacobian (nlOwnQuadDemand a B γ) p j i|) ≤
      μ * |nlJacobian (nlOwnQuadDemand a B γ) p i i| :=
    fun p hp ↦ (nlOwnQuadDemand_diagDom hB_neg hB_dom hγ hp).2
  have hHess : ∀ p ∈ priceBox pBar, ∀ i, ConvexAnalysis.coordHessian (nlOwnQuadDemand a B γ i) p ≤ 0
    := fun p _ i ↦ coordHessian_nlOwnQuadDemand_nonpos a B γ (hγ i) p
  have hex_rev : ∃ p ∈ priceBox pBar, 0 < nlRevenue (nlOwnQuadDemand a B γ) p := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have hoff_nn : 0 ≤ ∑ j ∈ Finset.univ.erase i₀, (if B i₀ j < 0 then |B i₀ j| * pBar j else 0)
      := Finset.sum_nonneg fun j _ ↦ by
        split_ifs
        · exact mul_nonneg (abs_nonneg _) (hpBar j).le
        · rfl
    have hFt : 0 < nlOwnQuadDemand a B γ i₀ ((pBar i₀ / 2) • Pi.single i₀ (1 : ℝ)) := by
      rw [nlOwnQuadDemand_apply, Finset.sum_eq_single i₀ (fun j _ hji ↦ by simp [hji]) (by simp)]
      simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
      nlinarith [ha i₀, hB_neg i₀, hγ i₀, hpBar i₀]
    exact ⟨_, (exists_pos_revenue_of_single_pos hpBar i₀ (half_pos (hpBar i₀))
      (by linarith [hpBar i₀]) hFt).2⟩
  obtain ⟨huniq, hconv⟩ := prop_nl_uniqueness (fun i ↦ (hpBar i).le) isOpen_univ
    (Set.subset_univ _) hF_smooth hB_neg_p hHess (by linarith) (by linarith)
    fun p hp i ↦ nlOwnQuadDemand_marginalDom hB_neg hB_dom hγ hp i
  refine ⟨hex_rev, nlCentralOptimalRevenue_pos hpBar isOpen_univ (Set.subset_univ _)
      (fun i ↦ (hF_smooth i).differentiableOn two_ne_zero) hF_nonneg hB_neg_p,
    huniq, fun x hx ↦ ⟨(thm_nl_poa hpBar isOpen_univ (Set.subset_univ _) hF_smooth hF_nonneg
      hB_neg_p hμ1 hDom_p hHess hx).1, hconv x hx⟩,
    nl_poa_ge_poaBoundFun hpBar isOpen_univ (Set.subset_univ _) hF_smooth hF_nonneg
      hB_neg_p hμ1 hDom_p hHess⟩

/-- Concrete non-degenerate `2 × 2` witness for `ex:nl-own` (`γ = ![1, 1]`, asymmetric `B`,
`pBar = ![1, 1]`, `μ = 1 / 2`, `κ = 1 / 4`). -/
theorem ex_nl_own_witness :
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-1, 1 / 2], ![-1 / 4, -1]]
    let γ : Fin 2 → ℝ := ![1, 1]; let pBar : Fin 2 → ℝ := ![1, 1]
    let a : Fin 2 → ℝ := ![3, 3]; let μ : ℝ := 1 / 2; let κ : ℝ := μ / 2
    ¬ B.IsSymm ∧ (0 < B 0 1 ∧ B 1 0 < 0) ∧ (∀ i, 0 < γ i) ∧ (∀ i, 0 < pBar i) ∧
      (0 ≤ κ ∧ κ < 1 ∧ κ = 1 / 4) ∧
      0 < nlCentralOptimalRevenue pBar (nlOwnQuadDemand a B γ) ∧
      (∃! x : Fin 2 → ℝ, IsNLPricingNashEquilibrium pBar (nlOwnQuadDemand a B γ) x) ∧
      (∀ x : Fin 2 → ℝ, IsNLPricingNashEquilibrium pBar (nlOwnQuadDemand a B γ) x →
        ∀ p₀ ∈ priceBox pBar,
          Filter.Tendsto (fun t : ℕ ↦ (nlBestResponse pBar (nlOwnQuadDemand a B γ))^[t] p₀)
            Filter.atTop (𝓝 x) ∧
          ∀ t : ℕ, ‖(nlBestResponse pBar (nlOwnQuadDemand a B γ))^[t] p₀ - x‖ ≤
            (1 / 4 : ℝ) ^ t * ‖p₀ - x‖) ∧
      (8 / 9 : ℝ) ≤ nlPriceOfAnarchy pBar (nlOwnQuadDemand a B γ) := by
  dsimp only
  set B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-1, 1 / 2], ![-1 / 4, -1]]
  set γ : Fin 2 → ℝ := ![1, 1]; set pBar : Fin 2 → ℝ := ![1, 1]
  set a : Fin 2 → ℝ := ![3, 3]; set μ : ℝ := 1 / 2
  have hpBar : ∀ i, 0 < pBar i := fun i ↦ by fin_cases i <;> norm_num [pBar]
  have hB_neg : ∀ i, B i i < 0 := fun i ↦ by fin_cases i <;> norm_num [B]
  have hB_dom : ∀ i, max (∑ j ∈ Finset.univ.erase i, |B i j|)
      (∑ j ∈ Finset.univ.erase i, |B j i|) ≤ μ * |B i i| := fun i ↦ by
    fin_cases i <;> norm_num [Finset.sum_erase_eq_sub, Fin.sum_univ_two, B, μ]
  have ha : ∀ i, (-B i i) * pBar i + γ i * (pBar i) ^ 2 +
      ∑ j ∈ Finset.univ.erase i, (if B i j < 0 then |B i j| * pBar j else 0) ≤ a i := fun i ↦ by
    fin_cases i <;> norm_num [Finset.sum_erase_eq_sub, Fin.sum_univ_two, B, γ, pBar, a]
  obtain ⟨_, hRstar, huniq, hconv, hpoa⟩ := ex_nl_own_uniqueness_and_poa hpBar hB_neg
    (by norm_num [μ]) hB_dom (fun i ↦ by fin_cases i <;> norm_num [γ]) ha
  rw [show poaBoundFun μ = 8 / 9 by rw [show μ = 1 / 2 from rfl, poaBoundFun_half]] at hpoa
  refine ⟨fun h ↦ by have h01 := h.apply 0 1; norm_num [B] at h01,
    ⟨by norm_num [B], by norm_num [B]⟩, fun i ↦ by fin_cases i <;> norm_num [γ], hpBar,
    ⟨by norm_num [μ], by norm_num [μ], by norm_num [μ]⟩, hRstar, huniq, fun x hx p₀ hp₀ ↦ ?_, hpoa⟩
  simpa only [show μ / 2 = 1 / 4 by norm_num [μ]] using (hconv x hx).2 p₀ hp₀

end OwnCalculus

end NonlinearOwnQuad

/-! ### Example `ex:nl-cross`: Nonlinear and Asymmetric Cross-Price Effects -/

section NonlinearCrossQuad

variable {ι : Type*}

/-- Nonlinear cross-price quadratic demand `F_i(p) = a_i + ∑_j b_{ij} p_j - γ_i (wᵀ p)^2`
(`ex:nl-cross`, `paper.tex:2444`). -/
noncomputable def nlCrossQuadDemand [Fintype ι] (a : ι → ℝ) (B : Matrix ι ι ℝ)
    (γ w : ι → ℝ) (i : ι) (p : ι → ℝ) : ℝ :=
  a i + ∑ j, B i j * p j - γ i * (w ⬝ᵥ p) ^ 2

theorem nlCrossQuadDemand_def [Fintype ι] (a : ι → ℝ) (B : Matrix ι ι ℝ) (γ w : ι → ℝ)
    (i : ι) :
    nlCrossQuadDemand a B γ w i = fun p ↦ a i + ∑ j, B i j * p j - γ i * (w ⬝ᵥ p) ^ 2 := by rfl

@[simp] theorem nlCrossQuadDemand_apply [Fintype ι] (a : ι → ℝ) (B : Matrix ι ι ℝ) (γ w : ι → ℝ)
    (i : ι) (p : ι → ℝ) :
    nlCrossQuadDemand a B γ w i p = a i + ∑ j, B i j * p j - γ i * (w ⬝ᵥ p) ^ 2 := by rfl

section CrossCalculus

variable [Fintype ι]

/-- Smoothness (`ContDiff ℝ 2`) of `nlCrossQuadDemand a B γ w i`. -/
theorem contDiff_nlCrossQuadDemand (a : ι → ℝ) (B : Matrix ι ι ℝ) (γ w : ι → ℝ) (i : ι) :
    ContDiff ℝ 2 (nlCrossQuadDemand a B γ w i) := by
  rw [nlCrossQuadDemand_def]
  exact contDiff_affSubMulSq (a i) (fun j ↦ B i j) (γ i) (linRowCLM_contDiff w)

/-- Smoothness (`ContDiffOn ℝ 2 _ Set.univ`) of `nlCrossQuadDemand a B γ w i`. -/
theorem contDiffOn_nlCrossQuadDemand (a : ι → ℝ) (B : Matrix ι ι ℝ) (γ w : ι → ℝ) (i : ι) :
    ContDiffOn ℝ 2 (nlCrossQuadDemand a B γ w i) Set.univ :=
  (contDiff_nlCrossQuadDemand a B γ w i).contDiffOn

private lemma hasFDerivAt_nlCrossQuadDemand (a : ι → ℝ) (B : Matrix ι ι ℝ) (γ w : ι → ℝ)
    (i : ι) (p : ι → ℝ) :
    HasFDerivAt (nlCrossQuadDemand a B γ w i)
      (linRowCLM (fun k ↦ B i k) - (2 * γ i * (w ⬝ᵥ p)) • linRowCLM w) p := by
  rw [nlCrossQuadDemand_def]
  exact hasFDerivAt_affSubMulSq (a i) (fun k ↦ B i k) (γ i) (linRowCLM_hasFDerivAt w p)

/-- Jacobian formula `b_{ij}(p) = b_{ij} - 2 γ_i w_j (wᵀ p)` for `nlCrossQuadDemand`
(`ex:nl-cross`, `paper.tex:2449`). -/
theorem nlJacobian_nlCrossQuadDemand [DecidableEq ι] (a : ι → ℝ) (B : Matrix ι ι ℝ)
    (γ w : ι → ℝ) (p : ι → ℝ) (i j : ι) :
    nlJacobian (nlCrossQuadDemand a B γ w) p i j = B i j - 2 * γ i * w j * (w ⬝ᵥ p) := by
  rw [nlJacobian_apply, (hasFDerivAt_nlCrossQuadDemand a B γ w i p).fderiv]
  simp only [sub_apply, smul_apply, smul_eq_mul, linRowCLM_apply]
  rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hkj]) (by simp),
    Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hkj]) (by simp)]
  simp only [Pi.single_eq_same, mul_one]; ring

/-- Exact coordinate Hessian `∇²F_i(p) = -2 γ_i w wᵀ` for `nlCrossQuadDemand`
(`ex:nl-cross`, `paper.tex:2451`). -/
theorem coordHessian_nlCrossQuadDemand [DecidableEq ι] (a : ι → ℝ) (B : Matrix ι ι ℝ)
    (γ w : ι → ℝ) (i : ι) (p : ι → ℝ) (k l : ι) :
    ConvexAnalysis.coordHessian (nlCrossQuadDemand a B γ w i) p k l = -(2 * γ i * w k * w l) := by
  rw [ConvexAnalysis.coordHessian_apply]
  have hf_eq : (fun y : ι → ℝ ↦ fderiv ℝ (nlCrossQuadDemand a B γ w i) y (Pi.single l 1)) =
      fun y ↦ B i l - (2 * γ i * w l) * ∑ m, w m * y m := by
    ext y; have h := nlJacobian_nlCrossQuadDemand a B γ w y i l; rw [nlJacobian_apply] at h
    rw [h]; change B i l - 2 * γ i * w l * ∑ m, w m * y m = _; ring
  rw [hf_eq, fderiv_coord_const_sub_mul]; ring

/-- Joint demand concavity `-2 γ_i w wᵀ ≤ 0` (`coordHessian ≤ 0`) for `nlCrossQuadDemand` when
`0 ≤ γ i` (`ex:nl-cross`, `paper.tex:2451`, `3905`). -/
theorem coordHessian_nlCrossQuadDemand_nonpos [DecidableEq ι] (a : ι → ℝ) (B : Matrix ι ι ℝ)
    (γ w : ι → ℝ) {i : ι} (hγ : 0 ≤ γ i) (p : ι → ℝ) :
    ConvexAnalysis.coordHessian (nlCrossQuadDemand a B γ w i) p ≤ 0 := by
  rw [Matrix.le_iff, zero_sub, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr (by
    ext k l; simp only [Matrix.transpose_apply, Matrix.neg_apply, coordHessian_nlCrossQuadDemand]
    ring), fun v ↦ ?_⟩
  simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.neg_apply,
    coordHessian_nlCrossQuadDemand, neg_neg]
  have hsum : (∑ k, v k * ∑ l, (2 * γ i * w k * w l) * v l) =
      2 * γ i * (∑ k, w k * v k) ^ 2 := by
    rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hsum]; exact mul_nonneg (mul_nonneg (by norm_num) hγ) (sq_nonneg _)

/-- Demand nonnegativity on `priceBox pBar` under `eq:nl-cross-nonnegative` (Appendix F.5,
`paper.tex:3890-3896`). -/
theorem nlCrossQuadDemand_nonneg [DecidableEq ι] {pBar a : ι → ℝ} {B : Matrix ι ι ℝ}
    {γ w : ι → ℝ} {i : ι} (hw : ∀ j, 0 ≤ w j) (hγ : 0 ≤ γ i) (hB_neg : B i i < 0)
    (ha : (-B i i) * pBar i +
      (∑ j ∈ Finset.univ.erase i, if B i j < 0 then |B i j| * pBar j else 0) +
      γ i * (w ⬝ᵥ pBar) ^ 2 ≤ a i)
    {p : ι → ℝ} (hp : p ∈ priceBox pBar) : 0 ≤ nlCrossQuadDemand a B γ w i p := by
  rw [nlCrossQuadDemand_apply]; obtain ⟨hwp_nn, hwp_le⟩ := dot_mem_priceBox_bounds hw hp
  have hsq : (w ⬝ᵥ p) ^ 2 ≤ (w ⬝ᵥ pBar) ^ 2 := by nlinarith
  have hquad : -(γ i * (w ⬝ᵥ pBar) ^ 2) ≤ -(γ i * (w ⬝ᵥ p) ^ 2) := by nlinarith
  linarith [affineDemand_ge_neg_lower hp B hB_neg]

/-- Negative own-price Jacobian bound `-b_{ii}(p) ≥ -b_{ii} > 0` for `nlCrossQuadDemand` on
`priceBox pBar` (Appendix F.5, `paper.tex:3907-3909`). -/
theorem nlCrossQuadDemand_diag_neg [DecidableEq ι] {pBar a : ι → ℝ} {B : Matrix ι ι ℝ}
    {γ w : ι → ℝ} {i : ι} (hw : ∀ j, 0 ≤ w j) (hγ : 0 ≤ γ i) (hB_neg : B i i < 0)
    {p : ι → ℝ} (hp : p ∈ priceBox pBar) :
    nlJacobian (nlCrossQuadDemand a B γ w) p i i < 0 ∧
      -B i i ≤ -nlJacobian (nlCrossQuadDemand a B γ w) p i i := by
  have hwp_nn := (dot_mem_priceBox_bounds hw hp).1; rw [nlJacobian_nlCrossQuadDemand]
  have hprod : 0 ≤ 2 * γ i * w i * (w ⬝ᵥ p) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hγ) (hw i)) hwp_nn
  exact ⟨by linarith, by linarith⟩

/-- Two-sided Jacobian dominance on `priceBox pBar` for `nlCrossQuadDemand` under the sufficient
parameter conditions of Appendix F.5 (`paper.tex:3920-3939`). -/
theorem nlCrossQuadDemand_diagDom [DecidableEq ι] {pBar a : ι → ℝ} {B : Matrix ι ι ℝ}
    {γ w : ι → ℝ} {μ : ℝ} (hw : ∀ i, 0 ≤ w i) (hγ : ∀ i, 0 ≤ γ i) (hB_neg : ∀ i, B i i < 0)
    (hRow : ∀ i, ∑ j ∈ Finset.univ.erase i, |B i j| +
      2 * γ i * (w ⬝ᵥ pBar) * ∑ j ∈ Finset.univ.erase i, w j ≤ μ * (-B i i))
    (hCol : ∀ i, ∑ j ∈ Finset.univ.erase i, |B j i| +
      2 * w i * (w ⬝ᵥ pBar) * ∑ j ∈ Finset.univ.erase i, γ j ≤ μ * (-B i i))
    {p : ι → ℝ} (hp : p ∈ priceBox pBar) (i : ι) :
    max (∑ j ∈ Finset.univ.erase i, |nlJacobian (nlCrossQuadDemand a B γ w) p i j|)
        (∑ j ∈ Finset.univ.erase i, |nlJacobian (nlCrossQuadDemand a B γ w) p j i|) ≤
      μ * |nlJacobian (nlCrossQuadDemand a B γ w) p i i| := by
  obtain ⟨hwp_nn, hwp_le⟩ := dot_mem_priceBox_bounds hw hp
  have hμ0 : 0 ≤ μ := by
    have hnn : 0 ≤ ∑ j ∈ Finset.univ.erase i, |B i j| +
        2 * γ i * (w ⬝ᵥ pBar) * ∑ j ∈ Finset.univ.erase i, w j :=
      add_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (mul_nonneg (mul_nonneg
        (mul_nonneg (by norm_num) (hγ i)) (hwp_nn.trans hwp_le))
        (Finset.sum_nonneg fun j _ ↦ hw j))
    nlinarith [hRow i, neg_pos.mpr (hB_neg i)]
  obtain ⟨hdiag_neg, hdiag_ge⟩ := nlCrossQuadDemand_diag_neg (a := a) hw (hγ i) (hB_neg i) hp
  have hdiag_mul : μ * (-B i i) ≤ μ * |nlJacobian (nlCrossQuadDemand a B γ w) p i i| := by
    rw [abs_of_neg hdiag_neg]; exact mul_le_mul_of_nonneg_left hdiag_ge hμ0
  refine max_le ?_ ?_
  · calc ∑ j ∈ Finset.univ.erase i, |nlJacobian (nlCrossQuadDemand a B γ w) p i j|
        ≤ ∑ j ∈ Finset.univ.erase i, (|B i j| + 2 * γ i * (w ⬝ᵥ pBar) * w j) :=
            Finset.sum_le_sum fun j _ ↦ by
              rw [nlJacobian_nlCrossQuadDemand]
              have hc : 0 ≤ 2 * γ i * w j := mul_nonneg (mul_nonneg (by norm_num) (hγ i)) (hw j)
              have h1 := mul_le_mul_of_nonneg_left hwp_le hc
              exact (abs_sub _ _).trans (by rw [abs_of_nonneg (mul_nonneg hc hwp_nn)]; linarith)
      _ = ∑ j ∈ Finset.univ.erase i, |B i j| +
            2 * γ i * (w ⬝ᵥ pBar) * ∑ j ∈ Finset.univ.erase i, w j := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ μ * |nlJacobian (nlCrossQuadDemand a B γ w) p i i| := (hRow i).trans hdiag_mul
  · calc ∑ j ∈ Finset.univ.erase i, |nlJacobian (nlCrossQuadDemand a B γ w) p j i|
        ≤ ∑ j ∈ Finset.univ.erase i, (|B j i| + 2 * w i * (w ⬝ᵥ pBar) * γ j) :=
            Finset.sum_le_sum fun j _ ↦ by
              rw [nlJacobian_nlCrossQuadDemand]
              have hc : 0 ≤ 2 * γ j * w i := mul_nonneg (mul_nonneg (by norm_num) (hγ j)) (hw i)
              have h1 := mul_le_mul_of_nonneg_left hwp_le hc
              exact (abs_sub _ _).trans (by rw [abs_of_nonneg (mul_nonneg hc hwp_nn)]; linarith)
      _ = ∑ j ∈ Finset.univ.erase i, |B j i| +
            2 * w i * (w ⬝ᵥ pBar) * ∑ j ∈ Finset.univ.erase i, γ j := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ μ * |nlJacobian (nlCrossQuadDemand a B γ w) p i i| := (hCol i).trans hdiag_mul

/-- Positive revenue at `t • Pi.single i 1 ∈ priceBox pBar` under `eq:nl-cross-nonnegative`
(Appendix F.5, `paper.tex:3943-3947`). -/
theorem nlCrossQuadDemand_exists_pos_revenue_single [DecidableEq ι] {pBar a : ι → ℝ}
    (hpBar : ∀ j, 0 < pBar j) {B : Matrix ι ι ℝ} {γ w : ι → ℝ} (hw : ∀ j, 0 ≤ w j)
    {i : ι} (hγ : 0 ≤ γ i) (hB_neg : B i i < 0)
    (ha : (-B i i) * pBar i +
      (∑ j ∈ Finset.univ.erase i, if B i j < 0 then |B i j| * pBar j else 0) +
      γ i * (w ⬝ᵥ pBar) ^ 2 ≤ a i) :
    ∃ t ∈ Set.Ioc 0 (pBar i), t • Pi.single i (1 : ℝ) ∈ priceBox pBar ∧
      0 < nlRevenue (nlCrossQuadDemand a B γ w) (t • Pi.single i (1 : ℝ)) := by
  have hoff_nn : 0 ≤ ∑ j ∈ Finset.univ.erase i, (if B i j < 0 then |B i j| * pBar j else 0) :=
    Finset.sum_nonneg fun j _ ↦ by
      split_ifs
      · exact mul_nonneg (abs_nonneg _) (hpBar j).le
      · rfl
  have hwi_le : w i * pBar i ≤ w ⬝ᵥ pBar := by
    rw [dotProduct]
    exact Finset.single_le_sum (fun j _ ↦ mul_nonneg (hw j) (hpBar j).le) (Finset.mem_univ i)
  have hFt : 0 < nlCrossQuadDemand a B γ w i ((pBar i / 2) • Pi.single i (1 : ℝ)) := by
    rw [nlCrossQuadDemand_apply, Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji]) (by simp)]
    have hdot : w ⬝ᵥ ((pBar i / 2) • Pi.single i (1 : ℝ)) = w i * (pBar i / 2) := by
      rw [dotProduct, Finset.sum_eq_single i] <;> simp +contextual
    have h1 : 0 ≤ w i * (pBar i / 2) := mul_nonneg (hw i) (half_pos (hpBar i)).le
    have h2 : w i * (pBar i / 2) ≤ w ⬝ᵥ pBar := by nlinarith [hw i, hpBar i, hwi_le]
    have hsq : (w i * (pBar i / 2)) ^ 2 ≤ (w ⬝ᵥ pBar) ^ 2 := by nlinarith
    rw [hdot]; simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    nlinarith [hpBar i, hB_neg, hγ]
  exact ⟨_, exists_pos_revenue_of_single_pos hpBar i (half_pos (hpBar i))
    (by linarith [hpBar i]) hFt⟩

/-- **Price of Anarchy for `ex:nl-cross` under direct nonnegativity and Jacobian dominance**
(`paper.tex:2453-2454`). -/
theorem ex_nl_cross_poa_of_assump [DecidableEq ι] [Nonempty ι] {pBar a : ι → ℝ}
    (hpBar : ∀ i, 0 < pBar i) {B : Matrix ι ι ℝ} {γ w : ι → ℝ} {μ : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hγ : ∀ i, 0 ≤ γ i) (hB_neg : ∀ i, B i i < 0)
    (hF_nonneg : ∀ p ∈ priceBox pBar, ∀ i, 0 ≤ nlCrossQuadDemand a B γ w i p) (hμ1 : μ < 1)
    (hDom : ∀ p ∈ priceBox pBar, ∀ i,
      max (∑ j ∈ Finset.univ.erase i, |nlJacobian (nlCrossQuadDemand a B γ w) p i j|)
        (∑ j ∈ Finset.univ.erase i, |nlJacobian (nlCrossQuadDemand a B γ w) p j i|) ≤
        μ * |nlJacobian (nlCrossQuadDemand a B γ w) p i i|) :
    (∃ p ∈ priceBox pBar, 0 < nlRevenue (nlCrossQuadDemand a B γ w) p) ∧
      0 < nlCentralOptimalRevenue pBar (nlCrossQuadDemand a B γ w) ∧
      (∃ x ∈ priceBox pBar, IsNLPricingNashEquilibrium pBar (nlCrossQuadDemand a B γ w) x) ∧
      (∀ x : ι → ℝ, IsNLPricingNashEquilibrium pBar (nlCrossQuadDemand a B γ w) x →
        0 < nlRevenue (nlCrossQuadDemand a B γ w) x) ∧
      poaBoundFun μ ≤ nlPriceOfAnarchy pBar (nlCrossQuadDemand a B γ w) := by
  have hF_smooth := contDiffOn_nlCrossQuadDemand a B γ w
  have hB_neg_p : ∀ p ∈ priceBox pBar, ∀ i, nlJacobian (nlCrossQuadDemand a B γ w) p i i < 0 :=
    fun p hp i ↦ (nlCrossQuadDemand_diag_neg (a := a) hw (hγ i) (hB_neg i) hp).1
  have hHess : ∀ p ∈ priceBox pBar, ∀ i,
      ConvexAnalysis.coordHessian (nlCrossQuadDemand a B γ w i) p ≤ 0 :=
    fun p _ i ↦ coordHessian_nlCrossQuadDemand_nonpos a B γ w (hγ i) p
  have hRstar_pos := nlCentralOptimalRevenue_pos hpBar isOpen_univ (Set.subset_univ _)
    (fun i ↦ (hF_smooth i).differentiableOn two_ne_zero) hF_nonneg hB_neg_p
  have hex_rev : ∃ p ∈ priceBox pBar, 0 < nlRevenue (nlCrossQuadDemand a B γ w) p := by
    by_contra hnone; push Not at hnone
    have hle : nlCentralOptimalRevenue pBar (nlCrossQuadDemand a B γ w) ≤ 0 := by
      rw [nlCentralOptimalRevenue_def]
      exact csSup_le (Set.Nonempty.image _ (nonempty_priceBox fun i ↦ (hpBar i).le))
        (by rintro _ ⟨p, hp, rfl⟩; exact hnone p hp)
    linarith
  exact ⟨hex_rev, hRstar_pos, exists_isNLPricingNashEquilibrium (fun i ↦ (hpBar i).le) isOpen_univ
      (Set.subset_univ _) hF_smooth hB_neg_p hHess,
    fun x hx ↦ (thm_nl_poa hpBar isOpen_univ (Set.subset_univ _) hF_smooth hF_nonneg hB_neg_p hμ1
      hDom hHess hx).1,
    nl_poa_ge_poaBoundFun hpBar isOpen_univ (Set.subset_univ _) hF_smooth hF_nonneg
      hB_neg_p hμ1 hDom hHess⟩

/-- **Main theorem for `ex:nl-cross` under the sufficient parameter conditions of Appendix F.5**
(`paper.tex:3870-3947`): verifies all `thm:nl-poa` hypotheses (`0 ≤ F`, `b_{ii}(p) < 0`, joint
concavity, Jacobian dominance, `R* > 0` at `t • single i 1`) and `poaBoundFun μ ≤ PoA`. -/
theorem ex_nl_cross_poa [DecidableEq ι] [Nonempty ι] {pBar a : ι → ℝ}
    (hpBar : ∀ i, 0 < pBar i) {B : Matrix ι ι ℝ} {γ w : ι → ℝ} {μ : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hγ : ∀ i, 0 ≤ γ i) (hB_neg : ∀ i, B i i < 0) (hμ1 : μ < 1)
    (ha : ∀ i, (-B i i) * pBar i +
      (∑ j ∈ Finset.univ.erase i, if B i j < 0 then |B i j| * pBar j else 0) +
      γ i * (w ⬝ᵥ pBar) ^ 2 ≤ a i)
    (hRow : ∀ i, ∑ j ∈ Finset.univ.erase i, |B i j| +
      2 * γ i * (w ⬝ᵥ pBar) * ∑ j ∈ Finset.univ.erase i, w j ≤ μ * (-B i i))
    (hCol : ∀ i, ∑ j ∈ Finset.univ.erase i, |B j i| +
      2 * w i * (w ⬝ᵥ pBar) * ∑ j ∈ Finset.univ.erase i, γ j ≤ μ * (-B i i)) :
    (∀ p ∈ priceBox pBar, ∀ i, 0 ≤ nlCrossQuadDemand a B γ w i p) ∧
      (∀ p ∈ priceBox pBar, ∀ i, nlJacobian (nlCrossQuadDemand a B γ w) p i i < 0) ∧
      (∀ p ∈ priceBox pBar, ∀ i,
        ConvexAnalysis.coordHessian (nlCrossQuadDemand a B γ w i) p ≤ 0) ∧
      (∀ p ∈ priceBox pBar, ∀ i,
        max (∑ j ∈ Finset.univ.erase i, |nlJacobian (nlCrossQuadDemand a B γ w) p i j|)
          (∑ j ∈ Finset.univ.erase i, |nlJacobian (nlCrossQuadDemand a B γ w) p j i|) ≤
          μ * |nlJacobian (nlCrossQuadDemand a B γ w) p i i|) ∧
      (∀ i, ∃ t ∈ Set.Ioc 0 (pBar i), t • Pi.single i (1 : ℝ) ∈ priceBox pBar ∧
        0 < nlRevenue (nlCrossQuadDemand a B γ w) (t • Pi.single i (1 : ℝ))) ∧
      0 < nlCentralOptimalRevenue pBar (nlCrossQuadDemand a B γ w) ∧
      (∃ x ∈ priceBox pBar, IsNLPricingNashEquilibrium pBar (nlCrossQuadDemand a B γ w) x) ∧
      (∀ x : ι → ℝ, IsNLPricingNashEquilibrium pBar (nlCrossQuadDemand a B γ w) x →
        0 < nlRevenue (nlCrossQuadDemand a B γ w) x) ∧
      poaBoundFun μ ≤ nlPriceOfAnarchy pBar (nlCrossQuadDemand a B γ w) := by
  have hF_nonneg : ∀ p ∈ priceBox pBar, ∀ i, 0 ≤ nlCrossQuadDemand a B γ w i p :=
    fun p hp i ↦ nlCrossQuadDemand_nonneg hw (hγ i) (hB_neg i) (ha i) hp
  have hDom : ∀ p ∈ priceBox pBar, ∀ i,
      max (∑ j ∈ Finset.univ.erase i, |nlJacobian (nlCrossQuadDemand a B γ w) p i j|)
        (∑ j ∈ Finset.univ.erase i, |nlJacobian (nlCrossQuadDemand a B γ w) p j i|) ≤
        μ * |nlJacobian (nlCrossQuadDemand a B γ w) p i i| :=
    fun p hp i ↦ nlCrossQuadDemand_diagDom hw hγ hB_neg hRow hCol hp i
  obtain ⟨_, hRstar_pos, hex_eq, hrev_eq, hpoa⟩ :=
    ex_nl_cross_poa_of_assump hpBar hw hγ hB_neg hF_nonneg hμ1 hDom
  exact ⟨hF_nonneg, fun p hp i ↦ (nlCrossQuadDemand_diag_neg (a := a) hw (hγ i) (hB_neg i) hp).1,
    fun p _ i ↦ coordHessian_nlCrossQuadDemand_nonpos a B γ w (hγ i) p, hDom,
    fun i ↦ nlCrossQuadDemand_exists_pos_revenue_single hpBar hw (hγ i) (hB_neg i) (ha i),
    hRstar_pos, hex_eq, hrev_eq, hpoa⟩

/-- Concrete non-degenerate `2 × 2` witness for `ex:nl-cross` (asymmetric mixed-sign `B`,
distinct positive `γ`, positive `w`, `pBar = ![1, 1]`, `μ = 1 / 2`). -/
theorem ex_nl_cross_witness :
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-1, 1 / 4], ![-1 / 8, -1]]
    let γ : Fin 2 → ℝ := ![1 / 8, 1 / 4]; let w : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let pBar : Fin 2 → ℝ := ![1, 1]; let a : Fin 2 → ℝ := ![2, 2]; let μ : ℝ := 1 / 2
    ¬ B.IsSymm ∧ (0 < B 0 1 ∧ B 1 0 < 0) ∧ (∀ i, 0 < γ i) ∧ (∀ i, 0 < w i) ∧
      (∀ i, 0 < pBar i) ∧ (0 ≤ μ ∧ μ < 1) ∧
      0 < nlCentralOptimalRevenue pBar (nlCrossQuadDemand a B γ w) ∧
      (∃ x ∈ priceBox pBar, IsNLPricingNashEquilibrium pBar (nlCrossQuadDemand a B γ w) x) ∧
      (8 / 9 : ℝ) ≤ nlPriceOfAnarchy pBar (nlCrossQuadDemand a B γ w) := by
  dsimp only
  set B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-1, 1 / 4], ![-1 / 8, -1]]
  set γ : Fin 2 → ℝ := ![1 / 8, 1 / 4]; set w : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  set pBar : Fin 2 → ℝ := ![1, 1]; set a : Fin 2 → ℝ := ![2, 2]; set μ : ℝ := 1 / 2
  have hw : ∀ i, 0 < w i := fun i ↦ by fin_cases i <;> norm_num [w]
  have hγ : ∀ i, 0 < γ i := fun i ↦ by fin_cases i <;> norm_num [γ]
  have hpBar : ∀ i, 0 < pBar i := fun i ↦ by fin_cases i <;> norm_num [pBar]
  have hB_neg : ∀ i, B i i < 0 := fun i ↦ by fin_cases i <;> norm_num [B]
  have hW : w ⬝ᵥ pBar = 1 := by simp [dotProduct, Fin.sum_univ_two, w, pBar]; norm_num
  have ha : ∀ i, (-B i i) * pBar i +
      (∑ j ∈ Finset.univ.erase i, if B i j < 0 then |B i j| * pBar j else 0) +
      γ i * (w ⬝ᵥ pBar) ^ 2 ≤ a i := fun i ↦ by
    rw [hW]; fin_cases i <;> norm_num [Finset.sum_erase_eq_sub, Fin.sum_univ_two, B, γ, pBar, a]
  have hRow : ∀ i, ∑ j ∈ Finset.univ.erase i, |B i j| +
      2 * γ i * (w ⬝ᵥ pBar) * ∑ j ∈ Finset.univ.erase i, w j ≤ μ * (-B i i) := fun i ↦ by
    rw [hW]; fin_cases i <;> norm_num [Finset.sum_erase_eq_sub, Fin.sum_univ_two, B, γ, w, μ]
  have hCol : ∀ i, ∑ j ∈ Finset.univ.erase i, |B j i| +
      2 * w i * (w ⬝ᵥ pBar) * ∑ j ∈ Finset.univ.erase i, γ j ≤ μ * (-B i i) := fun i ↦ by
    rw [hW]; fin_cases i <;> norm_num [Finset.sum_erase_eq_sub, Fin.sum_univ_two, B, γ, w, μ]
  obtain ⟨_, _, _, _, _, hRstar, hex_eq, _, hpoa⟩ := ex_nl_cross_poa hpBar (fun i ↦ (hw i).le)
    (fun i ↦ (hγ i).le) hB_neg (by norm_num [μ]) ha hRow hCol
  rw [show poaBoundFun μ = 8 / 9 by rw [show μ = 1 / 2 from rfl, poaBoundFun_half]] at hpoa
  exact ⟨fun h ↦ by have h01 := h.apply 0 1; norm_num [B] at h01,
    ⟨by norm_num [B], by norm_num [B]⟩, hγ, hw, hpBar, ⟨by norm_num [μ], by norm_num [μ]⟩,
    hRstar, hex_eq, hpoa⟩

end CrossCalculus

end NonlinearCrossQuad

end Papers.arxiv_2601_18117

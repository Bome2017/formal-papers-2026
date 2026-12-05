module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Tang, Jun Dong, "Accelerated
   Convergence of a Second-Order Dynamical System and its Application to Splitting Algorithms
   for Comonotone Inclusions", arXiv:2609.02479, https://arxiv.org/abs/2609.02479. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.MonotoneOperator.Cohypomonotone
public import PaperLib.Optimization.QuasiFejer.Averaged

import Mathlib.Topology.Order.Compact

/-!
# Comonotone Operators, Averaged Resolvents, and Forward-Backward Splitting Sensitivity

This module formalizes under standard Lean axioms the operator-theoretic preliminaries and
parameter-sensitivity bounds for `arXiv:2609.02479` on a real inner product or Hilbert space `H`:

- Set-valued $\rho$-monotonicity, maximal $\rho$-monotonicity, $\rho$-comonotonicity, and maximal
  $\rho$-comonotonicity, inverse/shift characterizations, and the planar witness
  `MonotoneOperator.planarSpiralOp`.
- Subset and global cocoercivity and $\alpha$-averagedness characterizations, the forward-step
  equivalence for $\mathrm{Id} - \gamma B$, and Ogura–Yamada averaged composition.
- Resolvent single-valuedness and Minty surjectivity for $\rho$-comonotone operators, Yosida
  cocoercivity, resolvent averagedness, and a real counterexample without maximality.
- Cocoercivity of $T_{\lambda, \gamma}$, uniform positivity of $\Omega(\gamma(t))$, and sharp
  state and step-size sensitivity bounds for $\lambda T_{\lambda, \gamma}$.

## Main declarations

- `Papers.«arxiv-2609.02479».IsRhoMonotone`, `Papers.«arxiv-2609.02479».IsMaximalRhoMonotone`,
  `Papers.«arxiv-2609.02479».IsRhoComonotone`, `Papers.«arxiv-2609.02479».IsMaximalRhoComonotone`,
  `Papers.«arxiv-2609.02479».isMaximalRhoComonotone_planarSpiralOp`
- `Papers.«arxiv-2609.02479».IsCocoerciveOn`, `Papers.«arxiv-2609.02479».averagedCompCoeff`,
  `Papers.«arxiv-2609.02479».isCocoerciveOn_iff_isAveragedOn_id_sub`,
  `Papers.«arxiv-2609.02479».isAveragedOn_comp`, `Papers.«arxiv-2609.02479».tfae_isAveragedOn`
- `Papers.«arxiv-2609.02479».isAtMostSingleValued_setResolvent_of_isRhoComonotone`,
  `Papers.«arxiv-2609.02479».effectiveDomain_setResolvent_eq_univ_iff_isMaximalRhoComonotone`,
  `Papers.«arxiv-2609.02479».hasSingleValuedResolvent_of_isMaximalRhoComonotone`,
  `Papers.«arxiv-2609.02479».isMaximalRhoComonotone_iff_isCocoercive_yosidaApprox`,
  `Papers.«arxiv-2609.02479».isAveraged_resolvent_of_isMaximalRhoComonotone`,
  `Papers.«arxiv-2609.02479».exists_isRhoComonotone_not_surjective_resolvent`
- `Papers.«arxiv-2609.02479».splittingOp`, `Papers.«arxiv-2609.02479».fbResidualOp`,
  `Papers.«arxiv-2609.02479».omegaConst`, `Papers.«arxiv-2609.02479».cocoercivityConst`,
  `Papers.«arxiv-2609.02479».isCocoercive_splittingOp`,
  `Papers.«arxiv-2609.02479».exists_pos_le_omegaConst_of_mapsTo_Icc`,
  `Papers.«arxiv-2609.02479».norm_resolvent_sub_resolvent_le`,
  `Papers.«arxiv-2609.02479».norm_smul_splittingOp_sub_le`

## Source correspondence

Anchored to `main.tex`:
- Definition 2.1 (`\label{def_1}`, lines 173–195): `IsRhoMonotone`, `isRhoMonotone_def`,
  `isRhoMonotone_iff`, `isRhoMonotone_iff_isSetStronglyMonotone`, `IsMaximalRhoMonotone`,
  `isMaximalRhoMonotone_def`, `isMaximalRhoMonotone_iff`, `IsMaximalRhoMonotone.isRhoMonotone`,
  `isMaximalRhoMonotone_iff_forall_inner`, `isMaximalRhoMonotone_iff_isMaximalMonotone_sub`,
  `IsRhoComonotone`, `isRhoComonotone_def`, `isRhoComonotone_iff`,
  `isRhoComonotone_iff_isSetCohypomonotone_neg`, `isRhoComonotone_iff_isRhoMonotone_opInv`,
  `IsMaximalRhoComonotone`, `isMaximalRhoComonotone_def`, `isMaximalRhoComonotone_iff`,
  `IsMaximalRhoComonotone.isRhoComonotone`, `isMaximalRhoComonotone_iff_isMaximalRhoMonotone_opInv`,
  `isMaximalRhoComonotone_iff_forall_inner`,
  `isMaximalRhoComonotone_iff_isMaximalMonotone_opInv_sub`.
- Remark 2.1 (`\label{rem:comonotone}`, lines 197–207): `isRhoMonotone_zero_iff`,
  `isRhoComonotone_zero_iff`, `isMaximalRhoMonotone_zero_iff`, `isMaximalRhoComonotone_zero_iff`,
  `isRhoMonotone_of_neg_iff_isSetHypomonotone`, `isRhoComonotone_of_neg_iff_isSetCohypomonotone`,
  `isRhoMonotone_ofFun_iff`, `isRhoComonotone_ofFun_iff_isCocoercive`,
  `isMaximalRhoComonotone_planarSpiralOp`, `isMaximalRhoComonotone_planarSpiralOp_witness`,
  `exists_neg_isMaximalRhoComonotone_not_isSetMonotone`.
- Definition 2.2 & Propositions 2.1–2.3 (lines 209–252): `IsCocoerciveOn`, `isCocoerciveOn_def`,
  `isCocoerciveOn_iff`, `isCocoerciveOn_univ_iff`, `lipschitzWith_of_isCocoercive`,
  `norm_sub_le_of_isCocoercive`, `isMonotoneOperator_of_isCocoercive`,
  `lipschitzWith_one_of_isAveraged`, `isCocoerciveOn_iff_isAveragedOn_id_sub`,
  `isCocoercive_iff_isAveraged_id_sub`, `averagedCompCoeff`, `averagedCompCoeff_def`,
  `averagedCompCoeff_mem_Ioo`, `isAveragedOn_comp`, `isAveraged_comp`, `tfae_isAveragedOn`,
  `tfae_isAveraged`, `isAveragedOn_iff_isCocoerciveOn_id_sub`,
  `isAveraged_iff_isCocoercive_id_sub`.
- Propositions 2.4 & 2.5 (lines 268–282): `isAtMostSingleValued_setResolvent_of_isRhoComonotone`,
  `effectiveDomain_setResolvent_eq_univ_iff_isMaximalRhoComonotone`,
  `hasSingleValuedResolvent_of_isMaximalRhoComonotone`,
  `isCocoerciveOn_yosidaApprox_of_isRhoComonotone`, `isAveragedOn_resolvent_of_isRhoComonotone`,
  `isNonexpansiveOn_resolvent_of_isRhoComonotone`,
  `isMaximalRhoComonotone_iff_isCocoercive_yosidaApprox`,
  `isMaximalRhoComonotone_iff_hasSingleValuedResolvent_and_isCocoercive`,
  `isCocoercive_yosidaApprox_of_isMaximalRhoComonotone`,
  `lipschitzWith_yosidaApprox_of_isMaximalRhoComonotone`,
  `norm_yosidaApprox_sub_le_of_isMaximalRhoComonotone`,
  `isAveraged_resolvent_of_isMaximalRhoComonotone`,
  `lipschitzWith_one_resolvent_of_isMaximalRhoComonotone`,
  `exists_isRhoComonotone_not_surjective_resolvent`.
- Lemma 2.1, Lemma 4.1, & Lemma 4.2(i)–(ii) (lines 284–293, 553–652): `splittingOp`,
  `splittingOp_def`, `splittingOp_apply`, `fbResidualOp`, `fbResidualOp_def`, `fbResidualOp_apply`,
  `lam_smul_splittingOp`, `splittingOp_one`, `omegaConst`, `omegaConst_def`, `cocoercivityConst`,
  `cocoercivityConst_def`, `nu_add_rho_pos_of_mem_Ioo`, `omegaConst_pos`, `cocoercivityConst_pos`,
  `fbResidualOp_eq_zero_iff_mem_zeroSet`, `splittingOp_eq_zero_iff_mem_zeroSet`,
  `yosidaApprox_backward_add_eq_splittingOp`, `isCocoercive_fbResidualOp`,
  `isCocoercive_splittingOp`, `lipschitzWith_splittingOp`, `norm_splittingOp_sub_le`,
  `norm_fbResidualOp_sub_le`, `norm_fbResidualOp_le_two_mul_norm_sub`,
  `exists_pos_le_omegaConst_of_mapsTo_Icc`, `sInf_image_omegaConst_pos`, `sInf_image_omegaConst_le`,
  `resolvent_eq_resolvent_combo`, `norm_resolvent_sub_resolvent_le`,
  `norm_smul_splittingOp_sub_le`.

## Formalization notes

In Proposition 2.5(2) and Lemma 2.1 of `arXiv:2609.02479`, $A$ is stated merely as
$\rho$-comonotone rather than maximally $\rho$-comonotone (whereas maximality is characterized in
Proposition 2.4(2) and assumed in Assumption (H1) and Lemma 4.2). Without maximality,
$\mathrm{dom}(J_{\gamma A})$ can be a proper subset of $\mathcal{H}$, so no total single-valued
resolvent exists; see `exists_isRhoComonotone_not_surjective_resolvent`, together with the
domain-restricted results on `MonotoneOperator.effectiveDomain (MonotoneOperator.setResolvent A γ)`
and global results under `IsMaximalRhoComonotone ρ A`.
-/

@[expose] public section

open Set
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2609_02479

section RhoMonotoneAndComonotone

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A set-valued operator $A : H \to \mathcal{P}(H)$ is *$\rho$-monotone* if
$\rho \|x - y\|^2 \le \langle x - y, u - v \rangle$ for all $(x, u), (y, v) \in \mathrm{gra}(A)$. -/
def IsRhoMonotone (ρ : ℝ) (A : H → Set H) : Prop :=
  ∀ ⦃x y u v : H⦄, u ∈ A x → v ∈ A y → ρ * ‖x - y‖ ^ 2 ≤ ⟪x - y, u - v⟫_ℝ

/-- Definitional unfolding of `IsRhoMonotone`. -/
theorem isRhoMonotone_def (ρ : ℝ) (A : H → Set H) :
    IsRhoMonotone ρ A ↔
      ∀ ⦃x y u v : H⦄, u ∈ A x → v ∈ A y → ρ * ‖x - y‖ ^ 2 ≤ ⟪x - y, u - v⟫_ℝ := Iff.rfl

/-- Pointwise inner-product characterization of `IsRhoMonotone`. -/
@[simp, grind =] theorem isRhoMonotone_iff {ρ : ℝ} {A : H → Set H} :
    IsRhoMonotone ρ A ↔
      ∀ ⦃x y u v : H⦄, u ∈ A x → v ∈ A y → ρ * ‖x - y‖ ^ 2 ≤ ⟪x - y, u - v⟫_ℝ := Iff.rfl

/-- Bridge identifying `IsRhoMonotone` with `MonotoneOperator.IsSetStronglyMonotone`. -/
theorem isRhoMonotone_iff_isSetStronglyMonotone {ρ : ℝ} {A : H → Set H} :
    IsRhoMonotone ρ A ↔ MonotoneOperator.IsSetStronglyMonotone ρ A := Iff.rfl

/-- A set-valued operator $A : H \to \mathcal{P}(H)$ is *maximally $\rho$-monotone* if it is
$\rho$-monotone and admits no proper $\rho$-monotone graph extension. -/
def IsMaximalRhoMonotone (ρ : ℝ) (A : H → Set H) : Prop :=
  IsRhoMonotone ρ A ∧ ∀ ⦃V : H → Set H⦄, IsRhoMonotone ρ V →
    MonotoneOperator.graph A ⊆ MonotoneOperator.graph V →
    MonotoneOperator.graph V = MonotoneOperator.graph A

/-- Definitional unfolding of `IsMaximalRhoMonotone`. -/
theorem isMaximalRhoMonotone_def (ρ : ℝ) (A : H → Set H) :
    IsMaximalRhoMonotone ρ A ↔ IsRhoMonotone ρ A ∧ ∀ ⦃V : H → Set H⦄, IsRhoMonotone ρ V →
      MonotoneOperator.graph A ⊆ MonotoneOperator.graph V →
      MonotoneOperator.graph V = MonotoneOperator.graph A := Iff.rfl

/-- Unfolding characterization of `IsMaximalRhoMonotone`. -/
@[simp, grind =] theorem isMaximalRhoMonotone_iff {ρ : ℝ} {A : H → Set H} :
    IsMaximalRhoMonotone ρ A ↔ IsRhoMonotone ρ A ∧ ∀ ⦃V : H → Set H⦄, IsRhoMonotone ρ V →
      MonotoneOperator.graph A ⊆ MonotoneOperator.graph V →
      MonotoneOperator.graph V = MonotoneOperator.graph A := Iff.rfl

/-- Every maximally $\rho$-monotone operator is $\rho$-monotone. -/
theorem IsMaximalRhoMonotone.isRhoMonotone {ρ : ℝ} {A : H → Set H}
    (hA : IsMaximalRhoMonotone ρ A) : IsRhoMonotone ρ A := hA.1

/-- Graph-membership characterization of maximal $\rho$-monotonicity. -/
theorem isMaximalRhoMonotone_iff_forall_inner {ρ : ℝ} {A : H → Set H} :
    IsMaximalRhoMonotone ρ A ↔ IsRhoMonotone ρ A ∧
      ∀ x u : H, u ∈ A x ↔ ∀ ⦃y v : H⦄, v ∈ A y → ρ * ‖x - y‖ ^ 2 ≤ ⟪x - y, u - v⟫_ℝ := by
  refine ⟨fun ⟨hA, hmax⟩ ↦ ⟨hA, fun x₀ u₀ ↦ ⟨fun hu₀ _ _ hv ↦ hA hu₀ hv, fun hrel ↦ ?_⟩⟩,
    fun ⟨hA, hchar⟩ ↦ ⟨hA, fun V hV hsub ↦ Set.Subset.antisymm (fun ⟨x, u⟩ hu ↦
      (hchar x u).mpr fun y v hv ↦ hV hu (@hsub (y, v) hv)) hsub⟩⟩
  let V : H → Set H := fun z ↦ A z ∪ {w | z = x₀ ∧ w = u₀}
  have hV : IsRhoMonotone ρ V := by
    rintro x y u v (hu | ⟨rfl, rfl⟩) (hv | ⟨rfl, rfl⟩)
    · exact hA hu hv
    · rw [norm_sub_rev x y, show x - y = -(y - x) by abel, show u - v = -(v - u) by abel,
        inner_neg_left, inner_neg_right, neg_neg]
      exact hrel hu
    · exact hrel hv
    · simp
  have heq := hmax hV fun _ hp ↦ Or.inl hp
  have hmem : (x₀, u₀) ∈ MonotoneOperator.graph V := Or.inr ⟨rfl, rfl⟩
  rwa [heq] at hmem

private lemma mem_opAdd_neg_smul_iff {ρ : ℝ} {A : H → Set H} {x w : H} :
    w ∈ MonotoneOperator.opAdd A (MonotoneOperator.ofFun fun z ↦ -(ρ • z)) x ↔
      w + ρ • x ∈ A x := by
  simp only [MonotoneOperator.mem_opAdd_iff, MonotoneOperator.mem_ofFun_iff]
  exact ⟨fun ⟨u, hu, _, h1, h2⟩ ↦ by rwa [← h2, h1, neg_add_cancel_right],
    fun h ↦ ⟨w + ρ • x, h, -(ρ • x), rfl, add_neg_cancel_right w (ρ • x)⟩⟩

/-- Scalar-shift characterization: $A$ is maximally $\rho$-monotone iff $A - \rho I$ is maximally
monotone. -/
theorem isMaximalRhoMonotone_iff_isMaximalMonotone_sub {ρ : ℝ} {A : H → Set H} :
    IsMaximalRhoMonotone ρ A ↔ MonotoneOperator.IsMaximalMonotone
      (MonotoneOperator.opAdd A (MonotoneOperator.ofFun fun x ↦ -(ρ • x))) := by
  rw [isMaximalRhoMonotone_iff_forall_inner, MonotoneOperator.isMaximalMonotone_iff,
    isRhoMonotone_iff_isSetStronglyMonotone, MonotoneOperator.isSetStronglyMonotone_iff_sub_smul_id]
  refine and_congr_right fun hmono ↦ ?_
  have hin : ∀ x y u v : H,
      ⟪x - y, (u - ρ • x) - (v - ρ • y)⟫_ℝ = ⟪x - y, u - v⟫_ℝ - ρ * ‖x - y‖ ^ 2 := fun x y u v ↦ by
    rw [show (u - ρ • x) - (v - ρ • y) = (u - v) - ρ • (x - y) by rw [smul_sub]; abel,
      inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  refine ⟨fun hchar x w hw ↦ mem_opAdd_neg_smul_iff.mpr <|
    (hchar x (w + ρ • x)).mpr fun y v hv ↦ ?_, fun hmax x u ↦ ⟨fun hu y v hv ↦ ?_, fun hrel ↦ ?_⟩⟩
  · have hv' : v - ρ • y ∈
        MonotoneOperator.opAdd A (MonotoneOperator.ofFun fun z ↦ -(ρ • z)) y := by
      rw [mem_opAdd_neg_smul_iff, sub_add_cancel]; exact hv
    have hrew := hin x y (w + ρ • x) v; rw [add_sub_cancel_right] at hrew
    linarith [hw hv']
  · have hu' : u - ρ • x ∈
        MonotoneOperator.opAdd A (MonotoneOperator.ofFun fun z ↦ -(ρ • z)) x := by
      rw [mem_opAdd_neg_smul_iff, sub_add_cancel]; exact hu
    have hv' : v - ρ • y ∈
        MonotoneOperator.opAdd A (MonotoneOperator.ofFun fun z ↦ -(ρ • z)) y := by
      rw [mem_opAdd_neg_smul_iff, sub_add_cancel]; exact hv
    linarith [hmono hu' hv', hin x y u v]
  · refine (sub_add_cancel u (ρ • x)) ▸
      mem_opAdd_neg_smul_iff.mp (hmax x (u - ρ • x) fun y w hw ↦ ?_)
    have hrew := hin x y u (w + ρ • y); rw [add_sub_cancel_right] at hrew
    linarith [hrel (mem_opAdd_neg_smul_iff.mp hw)]

/-- A set-valued operator $A : H \to \mathcal{P}(H)$ is *$\rho$-comonotone* if
$\rho \|u - v\|^2 \le \langle x - y, u - v \rangle$ for all $(x, u), (y, v) \in \mathrm{gra}(A)$. -/
def IsRhoComonotone (ρ : ℝ) (A : H → Set H) : Prop :=
  ∀ ⦃x y u v : H⦄, u ∈ A x → v ∈ A y → ρ * ‖u - v‖ ^ 2 ≤ ⟪x - y, u - v⟫_ℝ

/-- Definitional unfolding of `IsRhoComonotone`. -/
theorem isRhoComonotone_def (ρ : ℝ) (A : H → Set H) :
    IsRhoComonotone ρ A ↔
      ∀ ⦃x y u v : H⦄, u ∈ A x → v ∈ A y → ρ * ‖u - v‖ ^ 2 ≤ ⟪x - y, u - v⟫_ℝ := Iff.rfl

/-- Pointwise inner-product characterization of `IsRhoComonotone`. -/
@[simp, grind =] theorem isRhoComonotone_iff {ρ : ℝ} {A : H → Set H} :
    IsRhoComonotone ρ A ↔
      ∀ ⦃x y u v : H⦄, u ∈ A x → v ∈ A y → ρ * ‖u - v‖ ^ 2 ≤ ⟪x - y, u - v⟫_ℝ := Iff.rfl

/-- Bridge identifying `IsRhoComonotone ρ A` with `MonotoneOperator.IsSetCohypomonotone (-ρ) A`. -/
theorem isRhoComonotone_iff_isSetCohypomonotone_neg {ρ : ℝ} {A : H → Set H} :
    IsRhoComonotone ρ A ↔ MonotoneOperator.IsSetCohypomonotone (-ρ) A := by
  simp only [isRhoComonotone_iff, MonotoneOperator.isSetCohypomonotone_iff, neg_neg]
  exact ⟨fun h _ _ _ _ hu hv ↦ by rw [real_inner_comm]; exact h hu hv,
    fun h _ _ _ _ hu hv ↦ by rw [real_inner_comm]; exact h hu hv⟩

/-- Relational-inverse duality: $A$ is $\rho$-comonotone iff $A^{-1}$ is $\rho$-monotone. -/
theorem isRhoComonotone_iff_isRhoMonotone_opInv {ρ : ℝ} {A : H → Set H} :
    IsRhoComonotone ρ A ↔ IsRhoMonotone ρ (MonotoneOperator.opInv A) := by
  simp only [isRhoComonotone_iff, isRhoMonotone_iff, MonotoneOperator.mem_opInv_iff]
  exact ⟨fun h _ _ _ _ hx hy ↦ by rw [real_inner_comm]; exact h hx hy,
    fun h _ _ _ _ hu hv ↦ by rw [real_inner_comm]; exact h hu hv⟩

/-- A set-valued operator $A : H \to \mathcal{P}(H)$ is *maximally $\rho$-comonotone* if it is
$\rho$-comonotone and admits no proper $\rho$-comonotone graph extension. -/
def IsMaximalRhoComonotone (ρ : ℝ) (A : H → Set H) : Prop :=
  IsRhoComonotone ρ A ∧ ∀ ⦃V : H → Set H⦄, IsRhoComonotone ρ V →
    MonotoneOperator.graph A ⊆ MonotoneOperator.graph V →
    MonotoneOperator.graph V = MonotoneOperator.graph A

/-- Definitional unfolding of `IsMaximalRhoComonotone`. -/
theorem isMaximalRhoComonotone_def (ρ : ℝ) (A : H → Set H) :
    IsMaximalRhoComonotone ρ A ↔ IsRhoComonotone ρ A ∧ ∀ ⦃V : H → Set H⦄, IsRhoComonotone ρ V →
      MonotoneOperator.graph A ⊆ MonotoneOperator.graph V →
      MonotoneOperator.graph V = MonotoneOperator.graph A := Iff.rfl

/-- Unfolding characterization of `IsMaximalRhoComonotone`. -/
@[simp, grind =] theorem isMaximalRhoComonotone_iff {ρ : ℝ} {A : H → Set H} :
    IsMaximalRhoComonotone ρ A ↔ IsRhoComonotone ρ A ∧ ∀ ⦃V : H → Set H⦄, IsRhoComonotone ρ V →
      MonotoneOperator.graph A ⊆ MonotoneOperator.graph V →
      MonotoneOperator.graph V = MonotoneOperator.graph A := Iff.rfl

/-- Every maximally $\rho$-comonotone operator is $\rho$-comonotone. -/
theorem IsMaximalRhoComonotone.isRhoComonotone {ρ : ℝ} {A : H → Set H}
    (hA : IsMaximalRhoComonotone ρ A) : IsRhoComonotone ρ A := hA.1

/-- Relational-inverse duality: $A$ is maximally $\rho$-comonotone iff $A^{-1}$ is maximally
$\rho$-monotone. -/
theorem isMaximalRhoComonotone_iff_isMaximalRhoMonotone_opInv {ρ : ℝ} {A : H → Set H} :
    IsMaximalRhoComonotone ρ A ↔ IsMaximalRhoMonotone ρ (MonotoneOperator.opInv A) := by
  rw [isMaximalRhoComonotone_def, isMaximalRhoMonotone_def,
    isRhoComonotone_iff_isRhoMonotone_opInv]
  refine and_congr_right fun _ ↦ ⟨fun hmax W hW hsub ↦ ?_, fun hmax V hV hsub ↦ ?_⟩
  · have hV : IsRhoComonotone ρ (MonotoneOperator.opInv W) := by
      rwa [isRhoComonotone_iff_isRhoMonotone_opInv, MonotoneOperator.opInv_opInv]
    ext ⟨u, x⟩; exact Set.ext_iff.mp (hmax hV fun ⟨a, b⟩ h ↦ @hsub (b, a) h) (x, u)
  · have hW : IsRhoMonotone ρ (MonotoneOperator.opInv V) :=
      isRhoComonotone_iff_isRhoMonotone_opInv.mp hV
    ext ⟨x, u⟩; exact Set.ext_iff.mp (hmax hW fun ⟨a, b⟩ h ↦ @hsub (b, a) h) (u, x)

/-- Graph-membership characterization of maximal $\rho$-comonotonicity. -/
theorem isMaximalRhoComonotone_iff_forall_inner {ρ : ℝ} {A : H → Set H} :
    IsMaximalRhoComonotone ρ A ↔ IsRhoComonotone ρ A ∧
      ∀ x u : H, u ∈ A x ↔ ∀ ⦃y v : H⦄, v ∈ A y → ρ * ‖u - v‖ ^ 2 ≤ ⟪x - y, u - v⟫_ℝ := by
  rw [isMaximalRhoComonotone_iff_isMaximalRhoMonotone_opInv,
    isMaximalRhoMonotone_iff_forall_inner, ← isRhoComonotone_iff_isRhoMonotone_opInv]
  refine and_congr_right fun _ ↦ ⟨fun h x u ↦ ?_, fun h u x ↦ ?_⟩
  · rw [← MonotoneOperator.mem_opInv_iff, h u x]
    exact ⟨fun h1 y v hv ↦ by rw [real_inner_comm]; exact h1 hv,
      fun h1 v y hv ↦ by rw [real_inner_comm]; exact h1 hv⟩
  · rw [MonotoneOperator.mem_opInv_iff, h x u]
    exact ⟨fun h1 v y hv ↦ by rw [real_inner_comm]; exact h1 hv,
      fun h1 y v hv ↦ by rw [real_inner_comm]; exact h1 hv⟩

/-- Inverse-shift characterization: $A$ is maximally $\rho$-comonotone iff $A^{-1} - \rho I$ is
maximally monotone. -/
theorem isMaximalRhoComonotone_iff_isMaximalMonotone_opInv_sub {ρ : ℝ} {A : H → Set H} :
    IsMaximalRhoComonotone ρ A ↔ MonotoneOperator.IsMaximalMonotone
      (MonotoneOperator.opAdd (MonotoneOperator.opInv A)
        (MonotoneOperator.ofFun fun u ↦ -(ρ • u))) :=
  isMaximalRhoComonotone_iff_isMaximalRhoMonotone_opInv.trans
    isMaximalRhoMonotone_iff_isMaximalMonotone_sub

/-- At $\rho = 0$, $\rho$-monotonicity reduces to set-valued monotonicity. -/
theorem isRhoMonotone_zero_iff {A : H → Set H} :
    IsRhoMonotone 0 A ↔ MonotoneOperator.IsSetMonotone A := by
  simp [isRhoMonotone_iff, MonotoneOperator.isSetMonotone_iff]

/-- At $\rho = 0$, $\rho$-comonotonicity reduces to set-valued monotonicity. -/
theorem isRhoComonotone_zero_iff {A : H → Set H} :
    IsRhoComonotone 0 A ↔ MonotoneOperator.IsSetMonotone A := by
  simp [isRhoComonotone_iff, MonotoneOperator.isSetMonotone_iff]

/-- At $\rho = 0$, maximal $\rho$-monotonicity reduces to maximal monotonicity. -/
theorem isMaximalRhoMonotone_zero_iff {A : H → Set H} :
    IsMaximalRhoMonotone 0 A ↔ MonotoneOperator.IsMaximalMonotone A := by
  rw [isMaximalRhoMonotone_iff_isMaximalMonotone_sub]
  have heq : MonotoneOperator.opAdd A (MonotoneOperator.ofFun fun x : H ↦ -((0 : ℝ) • x)) = A := by
    funext x; ext u; simp
  rw [heq]

/-- At $\rho = 0$, maximal $\rho$-comonotonicity reduces to maximal monotonicity. -/
theorem isMaximalRhoComonotone_zero_iff {A : H → Set H} :
    IsMaximalRhoComonotone 0 A ↔ MonotoneOperator.IsMaximalMonotone A := by
  rw [isMaximalRhoComonotone_iff_isMaximalRhoMonotone_opInv, isMaximalRhoMonotone_zero_iff]
  exact ⟨fun h ↦ MonotoneOperator.opInv_opInv A ▸ h.opInv, MonotoneOperator.IsMaximalMonotone.opInv⟩

/-- For $\rho < 0$, $\rho$-monotonicity coincides with $|\rho|$-hypomonotonicity. -/
theorem isRhoMonotone_of_neg_iff_isSetHypomonotone {ρ : ℝ} (hρ : ρ < 0) {A : H → Set H} :
    IsRhoMonotone ρ A ↔ MonotoneOperator.IsSetHypomonotone |ρ| A := by
  rw [abs_of_neg hρ, MonotoneOperator.isSetHypomonotone_iff_isSetStronglyMonotone, neg_neg,
    isRhoMonotone_iff_isSetStronglyMonotone]

/-- For $\rho < 0$, $\rho$-comonotonicity coincides with $|\rho|$-co-hypomonotonicity. -/
theorem isRhoComonotone_of_neg_iff_isSetCohypomonotone {ρ : ℝ} (hρ : ρ < 0) {A : H → Set H} :
    IsRhoComonotone ρ A ↔ MonotoneOperator.IsSetCohypomonotone |ρ| A := by
  rw [abs_of_neg hρ, isRhoComonotone_iff_isSetCohypomonotone_neg]

/-- Single-valued bridge: `ofFun B` is $\rho$-monotone iff `B` is $\rho$-strongly monotone. -/
theorem isRhoMonotone_ofFun_iff {ρ : ℝ} {B : H → H} :
    IsRhoMonotone ρ (MonotoneOperator.ofFun B) ↔ IsStronglyMonotoneOperator ρ B :=
  MonotoneOperator.isSetStronglyMonotone_ofFun_iff

/-- Single-valued bridge: `ofFun B` is $\rho$-comonotone iff `B` is $\rho$-cocoercive. -/
theorem isRhoComonotone_ofFun_iff_isCocoercive {ρ : ℝ} {B : H → H} :
    IsRhoComonotone ρ (MonotoneOperator.ofFun B) ↔ IsCocoercive ρ B := by
  rw [isRhoComonotone_iff_isSetCohypomonotone_neg,
    MonotoneOperator.isSetCohypomonotone_neg_ofFun_iff]

end RhoMonotoneAndComonotone

section PlanarSpiralComonotone

private lemma planarSpiralOp_comp_inv {a b : ℝ} (hab : 0 < a ^ 2 + b ^ 2)
    (x : EuclideanSpace ℝ (Fin 2)) :
    MonotoneOperator.planarSpiralOp (a / (a ^ 2 + b ^ 2)) (-b / (a ^ 2 + b ^ 2))
        (MonotoneOperator.planarSpiralOp a b x) = x ∧
      MonotoneOperator.planarSpiralOp a b
        (MonotoneOperator.planarSpiralOp (a / (a ^ 2 + b ^ 2)) (-b / (a ^ 2 + b ^ 2)) x) = x := by
  have hd : a ^ 2 + b ^ 2 ≠ 0 := hab.ne'
  refine ⟨?_, ?_⟩ <;> (ext i; fin_cases i)
  · change a / (a ^ 2 + b ^ 2) * (a * x 0 - b * x 1) -
      -b / (a ^ 2 + b ^ 2) * (b * x 0 + a * x 1) = x 0; field_simp [hd]; ring
  · change -b / (a ^ 2 + b ^ 2) * (a * x 0 - b * x 1) +
      a / (a ^ 2 + b ^ 2) * (b * x 0 + a * x 1) = x 1; field_simp [hd]; ring
  · change a * (a / (a ^ 2 + b ^ 2) * x 0 - -b / (a ^ 2 + b ^ 2) * x 1) -
      b * (-b / (a ^ 2 + b ^ 2) * x 0 + a / (a ^ 2 + b ^ 2) * x 1) = x 0; field_simp [hd]; ring
  · change b * (a / (a ^ 2 + b ^ 2) * x 0 - -b / (a ^ 2 + b ^ 2) * x 1) +
      a * (-b / (a ^ 2 + b ^ 2) * x 0 + a / (a ^ 2 + b ^ 2) * x 1) = x 1; field_simp [hd]; ring

/-- For $a^2 + b^2 > 0$, `MonotoneOperator.ofFun (MonotoneOperator.planarSpiralOp a b)` on
`EuclideanSpace ℝ (Fin 2)` is maximally $\frac{a}{a^2 + b^2}$-comonotone. -/
theorem isMaximalRhoComonotone_planarSpiralOp {a b : ℝ} (hab : 0 < a ^ 2 + b ^ 2) :
    IsMaximalRhoComonotone (a / (a ^ 2 + b ^ 2))
      (MonotoneOperator.ofFun (MonotoneOperator.planarSpiralOp a b)) := by
  rw [isMaximalRhoComonotone_iff_isMaximalMonotone_opInv_sub]
  let ρ : ℝ := a / (a ^ 2 + b ^ 2)
  let σ : ℝ := -b / (a ^ 2 + b ^ 2)
  have hopInv : MonotoneOperator.opInv
      (MonotoneOperator.ofFun (MonotoneOperator.planarSpiralOp a b)) =
      MonotoneOperator.ofFun (MonotoneOperator.planarSpiralOp ρ σ) := by
    funext u; ext x
    simp only [MonotoneOperator.mem_opInv_iff, MonotoneOperator.mem_ofFun_iff]
    refine ⟨fun hxu ↦ by rw [hxu]; exact (planarSpiralOp_comp_inv hab x).1.symm,
      fun hux ↦ by rw [hux]; exact (planarSpiralOp_comp_inv hab u).2.symm⟩
  have hshift : MonotoneOperator.opAdd
      (MonotoneOperator.ofFun (MonotoneOperator.planarSpiralOp ρ σ))
      (MonotoneOperator.ofFun fun u ↦ -(ρ • u)) =
      MonotoneOperator.ofFun (MonotoneOperator.planarSpiralOp 0 σ) := by
    rw [MonotoneOperator.opAdd_ofFun]; congr 1; funext u; ext i; fin_cases i <;> simp; ring
  change MonotoneOperator.IsMaximalMonotone
    (MonotoneOperator.opAdd
      (MonotoneOperator.opInv (MonotoneOperator.ofFun (MonotoneOperator.planarSpiralOp a b)))
      (MonotoneOperator.ofFun fun u ↦ -(ρ • u)))
  rw [hopInv, hshift]
  refine MonotoneOperator.isMaximalMonotone_ofFun_of_continuous (fun x y ↦ ?_)
    (MonotoneOperator.lipschitzWith_planarSpiralOp 0 σ).continuous
  rw [← MonotoneOperator.planarSpiralOp_sub, MonotoneOperator.inner_planarSpiralOp_self, zero_mul]

/-- Explicit planar witness: `MonotoneOperator.ofFun (MonotoneOperator.planarSpiralOp (-1) 2)` is
maximally $(-1 / 5)$-comonotone yet not monotone. -/
theorem isMaximalRhoComonotone_planarSpiralOp_witness :
    IsMaximalRhoComonotone (-1 / 5)
        (MonotoneOperator.ofFun (MonotoneOperator.planarSpiralOp (-1) 2)) ∧
      ¬ MonotoneOperator.IsSetMonotone
        (MonotoneOperator.ofFun (MonotoneOperator.planarSpiralOp (-1) 2)) := by
  refine ⟨?_, MonotoneOperator.not_isSetMonotone_planarSpiralOp (b := 2) (by norm_num)⟩
  have h := isMaximalRhoComonotone_planarSpiralOp (a := -1) (b := 2) (by norm_num)
  rwa [show (-1 : ℝ) / ((-1 : ℝ) ^ 2 + 2 ^ 2) = -1 / 5 by norm_num] at h

/-- Maximal $\rho$-comonotonicity with $\rho < 0$ is strictly weaker than set-valued monotonicity.
-/
theorem exists_neg_isMaximalRhoComonotone_not_isSetMonotone :
    ∃ (ρ : ℝ) (A : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2))),
      ρ < 0 ∧ IsMaximalRhoComonotone ρ A ∧ ¬ MonotoneOperator.IsSetMonotone A :=
  ⟨-1 / 5, MonotoneOperator.ofFun (MonotoneOperator.planarSpiralOp (-1) 2), by norm_num,
    isMaximalRhoComonotone_planarSpiralOp_witness.1,
    isMaximalRhoComonotone_planarSpiralOp_witness.2⟩

end PlanarSpiralComonotone

section CocoerciveAndAveraged

private lemma norm_le_of_sq_le_sq {G : Type*} [SeminormedAddCommGroup G] {u v : G}
    (h : ‖u‖ ^ 2 ≤ ‖v‖ ^ 2) : ‖u‖ ≤ ‖v‖ := by
  have habs := sq_le_sq.mp h
  rwa [abs_of_nonneg (norm_nonneg u), abs_of_nonneg (norm_nonneg v)] at habs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- An operator $B : H \to H$ is *$\nu$-cocoercive on $D \subseteq H$* if
$\nu \|B x - B y\|^2 \le \langle B x - B y, x - y \rangle$ for all $x, y \in D$. -/
def IsCocoerciveOn (ν : ℝ) (D : Set H) (B : H → H) : Prop :=
  ∀ ⦃x⦄, x ∈ D → ∀ ⦃y⦄, y ∈ D → ν * ‖B x - B y‖ ^ 2 ≤ ⟪B x - B y, x - y⟫_ℝ

/-- Definitional unfolding of `IsCocoerciveOn`. -/
theorem isCocoerciveOn_def (ν : ℝ) (D : Set H) (B : H → H) :
    IsCocoerciveOn ν D B ↔
      ∀ ⦃x⦄, x ∈ D → ∀ ⦃y⦄, y ∈ D → ν * ‖B x - B y‖ ^ 2 ≤ ⟪B x - B y, x - y⟫_ℝ := Iff.rfl

/-- Pointwise inner-product characterization of `IsCocoerciveOn`. -/
@[simp, grind =] theorem isCocoerciveOn_iff {ν : ℝ} {D : Set H} {B : H → H} :
    IsCocoerciveOn ν D B ↔
      ∀ ⦃x⦄, x ∈ D → ∀ ⦃y⦄, y ∈ D → ν * ‖B x - B y‖ ^ 2 ≤ ⟪B x - B y, x - y⟫_ℝ := Iff.rfl

/-- On `Set.univ`, `IsCocoerciveOn` coincides with `IsCocoercive`. -/
theorem isCocoerciveOn_univ_iff {ν : ℝ} {B : H → H} :
    IsCocoerciveOn ν Set.univ B ↔ IsCocoercive ν B := by
  simp [isCocoerciveOn_iff, isCocoercive_iff]

/-- Every $\nu$-cocoercive operator with $\nu > 0$ is $\nu^{-1}$-Lipschitz continuous. -/
theorem lipschitzWith_of_isCocoercive {ν : ℝ} {B : H → H}
    (hν : 0 < ν) (hB : IsCocoercive ν B) : LipschitzWith (Real.toNNReal ν⁻¹) B :=
  hB.lipschitzWith hν

/-- Pointwise $\nu^{-1}$-Lipschitz bound for a $\nu$-cocoercive operator with $\nu > 0$. -/
theorem norm_sub_le_of_isCocoercive {ν : ℝ} {B : H → H}
    (hν : 0 < ν) (hB : IsCocoercive ν B) (x y : H) : ‖B x - B y‖ ≤ ν⁻¹ * ‖x - y‖ :=
  hB.norm_sub_le hν x y

/-- Every $\nu$-cocoercive operator with $\nu \ge 0$ is monotone. -/
theorem isMonotoneOperator_of_isCocoercive {ν : ℝ} {B : H → H}
    (hν : 0 ≤ ν) (hB : IsCocoercive ν B) : IsMonotoneOperator B := hB.isMonotoneOperator hν

/-- Every $\alpha$-averaged operator is $1$-Lipschitz continuous (nonexpansive). -/
theorem lipschitzWith_one_of_isAveraged {α : ℝ} {T : H → H} (hT : IsAveraged α T) :
    LipschitzWith 1 T := hT.lipschitzWith_one

private lemma isAveragedOn_iff_reflected {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {D : Set H} {T : H → H} :
    Optimization.IsAveragedOn α D T ↔
      IsNonexpansiveOn D (fun x ↦ (1 - 1 / α) • x + (1 / α) • T x) := by
  have hα0 : α ≠ 0 := hα.1.ne'
  let R : H → H := fun z ↦ (1 - 1 / α) • z + (1 / α) • T z
  rw [Optimization.isAveragedOn_iff]
  refine ⟨fun ⟨_, S, hS, hTS⟩ x hx y hy ↦ ?_,
    fun hR ↦ ⟨⟨hα.1, hα.2.le⟩, R, hR, fun x _ ↦ ?_⟩⟩
  · have hRS : ∀ z ∈ D, R z = S z := fun z hz ↦ by
      dsimp only [R]
      rw [hTS hz, smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul,
        show (1 - 1 / α) + 1 / α * (1 - α) = 0 by field_simp [hα0]; ring,
        one_div_mul_cancel hα0, zero_smul, one_smul, zero_add]
    change ‖R x - R y‖ ≤ ‖x - y‖
    rw [hRS x hx, hRS y hy]; exact hS hx hy
  · dsimp only [R]
    rw [smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul,
      show (1 - α) + α * (1 - 1 / α) = 0 by field_simp [hα0]; ring,
      mul_one_div_cancel hα0, zero_smul, one_smul, zero_add]

private lemma averaged_quadratic_identities {α : ℝ} (hα0 : α ≠ 0) (T : H → H) (x y : H) :
    let R : H → H := fun z ↦ (1 - 1 / α) • z + (1 / α) • T z
    let w : H := (x - T x) - (y - T y)
    α * (‖R x - R y‖ ^ 2 - ‖x - y‖ ^ 2) =
        ‖T x - T y‖ ^ 2 - ‖x - y‖ ^ 2 + (1 - α) / α * ‖w‖ ^ 2 ∧
      ‖T x - T y‖ ^ 2 - ‖x - y‖ ^ 2 + (1 - α) / α * ‖w‖ ^ 2 =
        2 * ((1 / (2 * α)) * ‖w‖ ^ 2 - ⟪w, x - y⟫_ℝ) := by
  intro R w; set u : H := x - y
  have hT_sub : T x - T y = u - w := by dsimp only [u, w]; abel
  have hR_sub : R x - R y = u - (1 / α) • w := by
    dsimp only [R]
    rw [show ((1 - 1 / α) • x + (1 / α) • T x) - ((1 - 1 / α) • y + (1 / α) • T y) =
      (1 - 1 / α) • (x - y) + (1 / α) • (T x - T y) by rw [smul_sub, smul_sub]; abel, hT_sub]
    module
  have hT_sq : ‖T x - T y‖ ^ 2 = ‖u‖ ^ 2 - 2 * ⟪w, u⟫_ℝ + ‖w‖ ^ 2 := by
    rw [hT_sub, norm_sub_sq_real, real_inner_comm u w]
  have hR_sq : ‖R x - R y‖ ^ 2 = ‖u‖ ^ 2 - (2 / α) * ⟪w, u⟫_ℝ + (1 / α ^ 2) * ‖w‖ ^ 2 := by
    rw [hR_sub, norm_sub_sq_real, real_inner_smul_right, real_inner_comm u w, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs]
    field_simp [hα0]
  exact ⟨by rw [hR_sq, hT_sq]; field_simp [hα0]; ring, by rw [hT_sq]; field_simp [hα0]; ring⟩

private lemma isAveragedOn_iff_quad_aux {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {D : Set H} {T : H → H} :
    Optimization.IsAveragedOn α D T ↔ ∀ x ∈ D, ∀ y ∈ D,
      ‖T x - T y‖ ^ 2 ≤ ‖x - y‖ ^ 2 - (1 - α) / α * ‖(x - T x) - (y - T y)‖ ^ 2 := by
  rw [isAveragedOn_iff_reflected hα, isNonexpansiveOn_iff]
  refine forall₂_congr fun x _ ↦ forall₂_congr fun y _ ↦ ?_
  obtain ⟨hid1, -⟩ := averaged_quadratic_identities hα.1.ne' T x y
  dsimp only at hid1
  rw [show ‖((1 - 1 / α) • x + (1 / α) • T x) - ((1 - 1 / α) • y + (1 / α) • T y)‖ ≤ ‖x - y‖ ↔
      ‖((1 - 1 / α) • x + (1 / α) • T x) - ((1 - 1 / α) • y + (1 / α) • T y)‖ ^ 2 ≤ ‖x - y‖ ^ 2
    from ⟨fun h ↦ pow_le_pow_left₀ (norm_nonneg _) h 2, norm_le_of_sq_le_sq⟩]
  exact ⟨fun hle ↦ by linarith [mul_nonpos_of_nonneg_of_nonpos hα.1.le (sub_nonpos.mpr hle)],
    fun hq ↦ by linarith [nonpos_of_mul_nonpos_right (by linarith :
      α * (‖((1 - 1 / α) • x + (1 / α) • T x) - ((1 - 1 / α) • y + (1 / α) • T y)‖ ^ 2 -
        ‖x - y‖ ^ 2) ≤ 0) hα.1]⟩

/-- For $\alpha \in (0, 1)$, $T$ is $\alpha$-averaged on $D$ iff $\mathrm{Id} - T$ is
$\frac{1}{2\alpha}$-cocoercive on $D$. -/
theorem isAveragedOn_iff_isCocoerciveOn_id_sub {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {D : Set H} {T : H → H} :
    Optimization.IsAveragedOn α D T ↔ IsCocoerciveOn (1 / (2 * α)) D (fun x ↦ x - T x) := by
  rw [isAveragedOn_iff_quad_aux hα, isCocoerciveOn_iff]
  refine forall₂_congr fun x _ ↦ forall₂_congr fun y _ ↦ ?_
  obtain ⟨-, hid2⟩ := averaged_quadratic_identities hα.1.ne' T x y
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- For $\alpha \in (0, 1)$, $T$ is $\alpha$-averaged on $H$ iff $\mathrm{Id} - T$ is
$\frac{1}{2\alpha}$-cocoercive on $H$. -/
theorem isAveraged_iff_isCocoercive_id_sub {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {T : H → H} :
    IsAveraged α T ↔ IsCocoercive (1 / (2 * α)) (fun x ↦ x - T x) := by
  rw [← Optimization.isAveragedOn_univ_iff_isAveraged hα.2,
    isAveragedOn_iff_isCocoerciveOn_id_sub hα, isCocoerciveOn_univ_iff]

/-- Subset forward-step equivalence: for $\nu > 0$ and $\gamma \in (0, 2\nu)$, $B$ is
$\nu$-cocoercive on $D$ iff $\mathrm{Id} - \gamma B$ is $\frac{\gamma}{2\nu}$-averaged on $D$. -/
theorem isCocoerciveOn_iff_isAveragedOn_id_sub {ν γ : ℝ} {D : Set H} {B : H → H}
    (hν : 0 < ν) (hγ : γ ∈ Set.Ioo 0 (2 * ν)) :
    IsCocoerciveOn ν D B ↔
      Optimization.IsAveragedOn (γ / (2 * ν)) D (fun x ↦ x - γ • B x) := by
  have h2ν : 0 < 2 * ν := mul_pos zero_lt_two hν
  rw [isAveragedOn_iff_isCocoerciveOn_id_sub ⟨div_pos hγ.1 h2ν, (div_lt_one h2ν).mpr hγ.2⟩,
    isCocoerciveOn_iff, isCocoerciveOn_iff]
  refine forall₂_congr fun x _ ↦ forall₂_congr fun y _ ↦ ?_
  rw [sub_sub_cancel x (γ • B x), sub_sub_cancel y (γ • B y), ← smul_sub, norm_smul,
    Real.norm_of_nonneg hγ.1.le, mul_pow, real_inner_smul_left,
    show 1 / (2 * (γ / (2 * ν))) * (γ ^ 2 * ‖B x - B y‖ ^ 2) = γ * (ν * ‖B x - B y‖ ^ 2) by
      field_simp [hγ.1.ne', hν.ne']]
  exact ⟨fun h ↦ mul_le_mul_of_nonneg_left h hγ.1.le, fun h ↦ le_of_mul_le_mul_left h hγ.1⟩

/-- Global forward-step equivalence: for $\nu > 0$ and $\gamma \in (0, 2\nu)$, $B$ is
$\nu$-cocoercive iff $\mathrm{Id} - \gamma B$ is $\frac{\gamma}{2\nu}$-averaged. -/
theorem isCocoercive_iff_isAveraged_id_sub {ν γ : ℝ} {B : H → H}
    (hν : 0 < ν) (hγ : γ ∈ Set.Ioo 0 (2 * ν)) :
    IsCocoercive ν B ↔ IsAveraged (γ / (2 * ν)) (fun x ↦ x - γ • B x) := by
  have h2ν : 0 < 2 * ν := mul_pos zero_lt_two hν
  rw [← isCocoerciveOn_univ_iff, isCocoerciveOn_iff_isAveragedOn_id_sub hν hγ,
    Optimization.isAveragedOn_univ_iff_isAveraged ((div_lt_one h2ν).mpr hγ.2)]

/-- Ogura–Yamada averagedness modulus $\frac{\alpha_1 + \alpha_2 - 2\alpha_1 \alpha_2}{1 - \alpha_1
\alpha_2}$. -/
noncomputable def averagedCompCoeff (α₁ α₂ : ℝ) : ℝ :=
  (α₁ + α₂ - 2 * α₁ * α₂) / (1 - α₁ * α₂)

/-- Definitional unfolding of `averagedCompCoeff`. -/
theorem averagedCompCoeff_def (α₁ α₂ : ℝ) :
    averagedCompCoeff α₁ α₂ = (α₁ + α₂ - 2 * α₁ * α₂) / (1 - α₁ * α₂) := rfl

/-- For $\alpha_1, \alpha_2 \in (0, 1)$, `averagedCompCoeff α₁ α₂` lies strictly in $(0, 1)$. -/
theorem averagedCompCoeff_mem_Ioo {α₁ α₂ : ℝ}
    (hα₁ : α₁ ∈ Set.Ioo 0 1) (hα₂ : α₂ ∈ Set.Ioo 0 1) :
    averagedCompCoeff α₁ α₂ ∈ Set.Ioo 0 1 := by
  rw [averagedCompCoeff_def]
  have hden : 0 < 1 - α₁ * α₂ := by nlinarith [hα₁.1, hα₁.2, hα₂.1, hα₂.2]
  have hnum : 0 < α₁ + α₂ - 2 * α₁ * α₂ := by nlinarith [hα₁.1, hα₁.2, hα₂.1, hα₂.2]
  exact ⟨div_pos hnum hden, (div_lt_one hden).mpr (by nlinarith [hα₁.1, hα₁.2, hα₂.1, hα₂.2])⟩

/-- Three-way equivalence for $\alpha$-averaged operators on a subset $D \subseteq H$ when
$\alpha \in (0, 1)$. -/
theorem tfae_isAveragedOn {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (D : Set H) (T : H → H) :
    List.TFAE [
      Optimization.IsAveragedOn α D T,
      IsNonexpansiveOn D (fun x ↦ (1 - 1 / α) • x + (1 / α) • T x),
      ∀ x ∈ D, ∀ y ∈ D,
        ‖T x - T y‖ ^ 2 ≤ ‖x - y‖ ^ 2 - (1 - α) / α * ‖(x - T x) - (y - T y)‖ ^ 2] := by
  refine List.tfae_of_forall (b := Optimization.IsAveragedOn α D T) fun p hp ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact Iff.rfl
  · exact (isAveragedOn_iff_reflected hα).symm
  · exact (isAveragedOn_iff_quad_aux hα).symm

/-- Global three-way equivalence for $\alpha$-averaged operators on $H$ when $\alpha \in (0, 1)$.
-/
theorem tfae_isAveraged {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (T : H → H) :
    List.TFAE [
      IsAveraged α T,
      LipschitzWith 1 (fun x ↦ (1 - 1 / α) • x + (1 / α) • T x),
      ∀ x y : H,
        ‖T x - T y‖ ^ 2 ≤ ‖x - y‖ ^ 2 - (1 - α) / α * ‖(x - T x) - (y - T y)‖ ^ 2] := by
  have h1 : IsAveraged α T ↔ Optimization.IsAveragedOn α Set.univ T :=
    (Optimization.isAveragedOn_univ_iff_isAveraged hα.2).symm
  have h2 : LipschitzWith 1 (fun x ↦ (1 - 1 / α) • x + (1 / α) • T x) ↔
      IsNonexpansiveOn Set.univ (fun x ↦ (1 - 1 / α) • x + (1 / α) • T x) := by
    rw [lipschitzWith_iff_dist_le_mul, isNonexpansiveOn_iff]; simp [dist_eq_norm]
  have h3 : (∀ x y : H,
        ‖T x - T y‖ ^ 2 ≤ ‖x - y‖ ^ 2 - (1 - α) / α * ‖(x - T x) - (y - T y)‖ ^ 2) ↔
      ∀ x ∈ (Set.univ : Set H), ∀ y ∈ (Set.univ : Set H),
        ‖T x - T y‖ ^ 2 ≤ ‖x - y‖ ^ 2 - (1 - α) / α * ‖(x - T x) - (y - T y)‖ ^ 2 := by simp
  refine List.tfae_of_forall (b := Optimization.IsAveragedOn α Set.univ T) fun p hp ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact h1
  · exact h2.trans (isAveragedOn_iff_reflected hα).symm
  · exact h3.trans (isAveragedOn_iff_quad_aux hα).symm

/-- Ogura–Yamada composition theorem on subsets: if $T_2(D) \subseteq D$, $T_1$ is
$\alpha_1$-averaged on $D$, and $T_2$ is $\alpha_2$-averaged on $D$ with
$\alpha_1, \alpha_2 \in (0, 1)$, then $T_1 \circ T_2$ is `averagedCompCoeff α₁ α₂`-averaged on $D$.
-/
theorem isAveragedOn_comp {α₁ α₂ : ℝ} {D : Set H} {T₁ T₂ : H → H}
    (hα₁ : α₁ ∈ Set.Ioo 0 1) (hα₂ : α₂ ∈ Set.Ioo 0 1) (hmaps : Set.MapsTo T₂ D D)
    (hT₁ : Optimization.IsAveragedOn α₁ D T₁) (hT₂ : Optimization.IsAveragedOn α₂ D T₂) :
    Optimization.IsAveragedOn (averagedCompCoeff α₁ α₂) D (T₁ ∘ T₂) := by
  set α := averagedCompCoeff α₁ α₂
  rw [isAveragedOn_iff_quad_aux (averagedCompCoeff_mem_Ioo hα₁ hα₂)]
  have hq₁ := (isAveragedOn_iff_quad_aux hα₁).mp hT₁
  have hq₂ := (isAveragedOn_iff_quad_aux hα₂).mp hT₂
  let c₁ : ℝ := (1 - α₁) / α₁; let c₂ : ℝ := (1 - α₂) / α₂
  have hc₁ : 0 < c₁ := div_pos (sub_pos.mpr hα₁.2) hα₁.1
  have hc₂ : 0 < c₂ := div_pos (sub_pos.mpr hα₂.2) hα₂.1
  have hc_sum : 0 < c₁ + c₂ := add_pos hc₁ hc₂
  have hden : 0 < 1 - α₁ * α₂ := by nlinarith [hα₁.1, hα₁.2, hα₂.1, hα₂.2]
  have hnum : 0 < α₁ + α₂ - 2 * α₁ * α₂ := by nlinarith [hα₁.1, hα₁.2, hα₂.1, hα₂.2]
  have hcoef : (1 - α) / α = c₁ * c₂ / (c₁ + c₂) := by
    dsimp only [α, averagedCompCoeff, c₁, c₂]
    field_simp [hα₁.1.ne', hα₂.1.ne', hden.ne', hnum.ne', hc_sum.ne']; ring
  intro x hx y hy
  set w₁ : H := (T₂ x - T₁ (T₂ x)) - (T₂ y - T₁ (T₂ y))
  set w₂ : H := (x - T₂ x) - (y - T₂ y)
  have hw_add : (x - (T₁ ∘ T₂) x) - (y - (T₁ ∘ T₂) y) = w₁ + w₂ := by
    dsimp only [Function.comp_apply, w₁, w₂]; abel
  have hyoung : c₁ * c₂ / (c₁ + c₂) * ‖w₁ + w₂‖ ^ 2 ≤ c₁ * ‖w₁‖ ^ 2 + c₂ * ‖w₂‖ ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hc_sum]
    have hsq_nn : 0 ≤ ‖c₁ • w₁ - c₂ • w₂‖ ^ 2 := sq_nonneg _
    rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg hc₁.le,
      Real.norm_of_nonneg hc₂.le, mul_pow, mul_pow, real_inner_smul_left,
      real_inner_smul_right] at hsq_nn
    have hadd_sq := norm_add_sq_real w₁ w₂
    have hid : (c₁ * ‖w₁‖ ^ 2 + c₂ * ‖w₂‖ ^ 2) * (c₁ + c₂) -
        c₁ * c₂ * (‖w₁‖ ^ 2 + 2 * ⟪w₁, w₂⟫_ℝ + ‖w₂‖ ^ 2) =
        c₁ ^ 2 * ‖w₁‖ ^ 2 - 2 * (c₁ * (c₂ * ⟪w₁, w₂⟫_ℝ)) + c₂ ^ 2 * ‖w₂‖ ^ 2 := by ring
    rw [hadd_sq]; linarith
  change ‖T₁ (T₂ x) - T₁ (T₂ y)‖ ^ 2 ≤ _
  rw [hw_add, hcoef]; linarith [hq₁ (T₂ x) (hmaps hx) (T₂ y) (hmaps hy), hq₂ x hx y hy]

/-- Global Ogura–Yamada composition theorem: if $T_1$ is $\alpha_1$-averaged and $T_2$ is
$\alpha_2$-averaged on $H$, then $T_1 \circ T_2$ is `averagedCompCoeff α₁ α₂`-averaged on $H$. -/
theorem isAveraged_comp {α₁ α₂ : ℝ} {T₁ T₂ : H → H}
    (hT₁ : IsAveraged α₁ T₁) (hT₂ : IsAveraged α₂ T₂) :
    IsAveraged (averagedCompCoeff α₁ α₂) (T₁ ∘ T₂) := by
  rw [← Optimization.isAveragedOn_univ_iff_isAveraged (averagedCompCoeff_mem_Ioo hT₁.1 hT₂.1).2]
  exact isAveragedOn_comp hT₁.1 hT₂.1 (mapsTo_univ T₂ _)
    (Optimization.isAveragedOn_univ_of_isAveraged hT₁)
    (Optimization.isAveragedOn_univ_of_isAveraged hT₂)

end CocoerciveAndAveraged

section ResolventAndYosidaComonotone

section InnerProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- If $A$ is $\rho$-comonotone and $\gamma + \rho > 0$, then $J_{\gamma A}$ is at most
single-valued. -/
theorem isAtMostSingleValued_setResolvent_of_isRhoComonotone {ρ γ : ℝ} {A : H → Set H}
    (hA : IsRhoComonotone ρ A) (hγρ : 0 < γ + ρ) :
    MonotoneOperator.IsAtMostSingleValued (MonotoneOperator.setResolvent A γ) := by
  rw [MonotoneOperator.isAtMostSingleValued_iff]
  intro z p₁ hp₁ p₂ hp₂
  obtain ⟨u₁, hu₁, heq₁⟩ := MonotoneOperator.mem_setResolvent_iff.mp hp₁
  obtain ⟨u₂, hu₂, heq₂⟩ := MonotoneOperator.mem_setResolvent_iff.mp hp₂
  have hp_diff : p₁ - p₂ = -(γ • (u₁ - u₂)) := by
    have hsum : p₁ + γ • u₁ = p₂ + γ • u₂ := heq₁.trans heq₂.symm
    calc p₁ - p₂ = (p₁ + γ • u₁) - p₂ - γ • u₁ := by abel
      _ = (p₂ + γ • u₂) - p₂ - γ • u₁ := by rw [hsum]
      _ = -(γ • (u₁ - u₂)) := by rw [smul_sub]; abel
  have hcomono := hA hu₁ hu₂
  rw [hp_diff, inner_neg_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at hcomono
  have hu_eq : u₁ = u₂ := sub_eq_zero.mp (norm_eq_zero.mp
    (by nlinarith [nonpos_of_mul_nonpos_right (by linarith : (γ + ρ) * ‖u₁ - u₂‖ ^ 2 ≤ 0) hγρ,
      norm_nonneg (u₁ - u₂)]))
  exact sub_eq_zero.mp (by rw [hp_diff, hu_eq, sub_self, smul_zero, neg_zero])

/-- Domain-restricted cocoercivity of $A_\gamma$ on $\mathrm{dom}(J_{\gamma A})$. -/
theorem isCocoerciveOn_yosidaApprox_of_isRhoComonotone {ρ γ : ℝ} {A : H → Set H}
    (hA : IsRhoComonotone ρ A) (hγ : 0 < γ) :
    IsCocoerciveOn (ρ + γ)
      (MonotoneOperator.effectiveDomain (MonotoneOperator.setResolvent A γ))
      (MonotoneOperator.yosidaApprox A γ) := by
  rw [isCocoerciveOn_iff]; intro x hx y hy
  obtain ⟨ux, hux_mem, hux_eq⟩ := MonotoneOperator.resolvent_spec_of_exists (A := A)
    (let ⟨p, hp⟩ := hx; ⟨p, MonotoneOperator.mem_setResolvent_iff.mp hp⟩)
  obtain ⟨uy, huy_mem, huy_eq⟩ := MonotoneOperator.resolvent_spec_of_exists (A := A)
    (let ⟨p, hp⟩ := hy; ⟨p, MonotoneOperator.mem_setResolvent_iff.mp hp⟩)
  have hux : MonotoneOperator.yosidaApprox A γ x = ux := by
    rw [MonotoneOperator.yosidaApprox_apply, (eq_sub_iff_add_eq'.mpr hux_eq).symm,
      inv_smul_smul₀ hγ.ne']
  have huy : MonotoneOperator.yosidaApprox A γ y = uy := by
    rw [MonotoneOperator.yosidaApprox_apply, (eq_sub_iff_add_eq'.mpr huy_eq).symm,
      inv_smul_smul₀ hγ.ne']
  have hxy : x - y =
      (MonotoneOperator.resolvent A γ x - MonotoneOperator.resolvent A γ y) + γ • (ux - uy) := by
    calc x - y = (MonotoneOperator.resolvent A γ x + γ • ux) -
          (MonotoneOperator.resolvent A γ y + γ • uy) := by rw [hux_eq, huy_eq]
      _ = (MonotoneOperator.resolvent A γ x - MonotoneOperator.resolvent A γ y) +
          γ • (ux - uy) := by rw [smul_sub]; abel
  have hcomono := hA hux_mem huy_mem
  rw [real_inner_comm] at hcomono
  rw [hux, huy, hxy, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  linarith

/-- Domain-restricted averagedness of $J_{\gamma A}$ on $\mathrm{dom}(J_{\gamma A})$ for
$\gamma > \max(0, -2\rho)$. -/
theorem isAveragedOn_resolvent_of_isRhoComonotone {ρ γ : ℝ} {A : H → Set H}
    (hA : IsRhoComonotone ρ A) (hγ : max 0 (-2 * ρ) < γ) :
    Optimization.IsAveragedOn (γ / (2 * (ρ + γ)))
      (MonotoneOperator.effectiveDomain (MonotoneOperator.setResolvent A γ))
      (MonotoneOperator.resolvent A γ) := by
  obtain ⟨hγ0, h2ρ⟩ := max_lt_iff.mp hγ
  have hργ : 0 < ρ + γ := by linarith
  have havg := (isCocoerciveOn_iff_isAveragedOn_id_sub hργ ⟨hγ0, by linarith⟩).mp
    (isCocoerciveOn_yosidaApprox_of_isRhoComonotone hA hγ0)
  have heq : (fun x : H ↦ x - γ • MonotoneOperator.yosidaApprox A γ x) =
      MonotoneOperator.resolvent A γ := by
    funext x; rw [MonotoneOperator.yosidaApprox_apply, smul_inv_smul₀ hγ0.ne', sub_sub_cancel]
  rwa [heq] at havg

/-- Domain-restricted nonexpansiveness of $J_{\gamma A}$ for $\gamma > \max(0, -2\rho)$. -/
theorem isNonexpansiveOn_resolvent_of_isRhoComonotone {ρ γ : ℝ} {A : H → Set H}
    (hA : IsRhoComonotone ρ A) (hγ : max 0 (-2 * ρ) < γ) :
    IsNonexpansiveOn (MonotoneOperator.effectiveDomain (MonotoneOperator.setResolvent A γ))
      (MonotoneOperator.resolvent A γ) :=
  (isAveragedOn_resolvent_of_isRhoComonotone hA hγ).isNonexpansiveOn

end InnerProduct

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Minty surjectivity characterization for $\rho$-comonotone operators on a real Hilbert space:
when $A$ is $\rho$-comonotone and $\gamma + \rho > 0$, $\mathrm{dom}(J_{\gamma A}) = H$ iff $A$ is
maximally $\rho$-comonotone. -/
theorem effectiveDomain_setResolvent_eq_univ_iff_isMaximalRhoComonotone {ρ γ : ℝ}
    {A : H → Set H} (hA : IsRhoComonotone ρ A) (hγρ : 0 < γ + ρ) :
    MonotoneOperator.effectiveDomain (MonotoneOperator.setResolvent A γ) = Set.univ ↔
      IsMaximalRhoComonotone ρ A := by
  let M : H → Set H := MonotoneOperator.opAdd (MonotoneOperator.opInv A)
    (MonotoneOperator.ofFun fun u ↦ -(ρ • u))
  have hM_mono : MonotoneOperator.IsSetMonotone M := by
    rw [← MonotoneOperator.isSetStronglyMonotone_iff_sub_smul_id,
      ← isRhoMonotone_iff_isSetStronglyMonotone, ← isRhoComonotone_iff_isRhoMonotone_opInv]
    exact hA
  let η : ℝ := (γ + ρ)⁻¹
  have hη : 0 < η := inv_pos.mpr hγρ
  have hmax_iff : IsMaximalRhoComonotone ρ A ↔
      MonotoneOperator.IsMaximalMonotone (MonotoneOperator.opSmul η M) := by
    rw [isMaximalRhoComonotone_iff_isMaximalMonotone_opInv_sub]
    refine ⟨fun hM ↦ hM.opSmul hη, fun hηM ↦ ?_⟩
    have hrec := hηM.opSmul hγρ
    rwa [MonotoneOperator.opSmul_smul, mul_inv_cancel₀ hγρ.ne', MonotoneOperator.opSmul_one]
      at hrec
  rw [hmax_iff, MonotoneOperator.isMaximalMonotone_iff_surjective_id_add]
  refine ⟨fun hdom ↦ ⟨MonotoneOperator.isSetMonotone_opSmul hη.le hM_mono, fun w ↦ ?_⟩,
    fun ⟨_, hsurj⟩ ↦ ?_⟩
  · have hmem : (γ + ρ) • w ∈
        MonotoneOperator.effectiveDomain (MonotoneOperator.setResolvent A γ) := by
      rw [hdom]; trivial
    obtain ⟨p, hp⟩ := hmem
    obtain ⟨u, hu, heq⟩ := MonotoneOperator.mem_setResolvent_iff.mp hp
    refine ⟨u, p - ρ • u, ⟨p, hu, -(ρ • u), rfl, (sub_eq_add_neg p (ρ • u)).symm⟩, ?_⟩
    have hmul : (γ + ρ) • (w - u) = p - ρ • u := by
      rw [smul_sub, ← heq, add_smul]; abel
    dsimp only [η]; rw [← hmul, inv_smul_smul₀ hγρ.ne']
  · ext z; simp only [MonotoneOperator.mem_effectiveDomain_iff, Set.mem_univ, iff_true]
    obtain ⟨u, _, ⟨p, hp, _, hneg, hq⟩, hwu⟩ := hsurj (η • z)
    rw [MonotoneOperator.mem_ofFun_iff] at hneg; rw [MonotoneOperator.mem_opInv_iff] at hp
    refine ⟨p, MonotoneOperator.mem_setResolvent_iff.mpr ⟨u, hp, ?_⟩⟩
    have hmul := congrArg ((γ + ρ) • ·) hwu
    dsimp only [η] at hmul
    rw [smul_inv_smul₀ hγρ.ne', smul_sub, smul_inv_smul₀ hγρ.ne', ← hq, hneg, add_smul] at hmul
    calc p + γ • u = (p + -(ρ • u)) + (γ • u + ρ • u) := by abel
      _ = (z - (γ • u + ρ • u)) + (γ • u + ρ • u) := by rw [hmul]
      _ = z := sub_add_cancel _ _

/-- Every maximally $\rho$-comonotone operator on a real Hilbert space has global single-valued
resolvent `MonotoneOperator.resolvent A γ` whenever $\gamma + \rho > 0$. -/
theorem hasSingleValuedResolvent_of_isMaximalRhoComonotone {ρ γ : ℝ} {A : H → Set H}
    (hA : IsMaximalRhoComonotone ρ A) (hγρ : 0 < γ + ρ) :
    MonotoneOperator.HasSingleValuedResolvent A γ (MonotoneOperator.resolvent A γ) := by
  have hdom := (effectiveDomain_setResolvent_eq_univ_iff_isMaximalRhoComonotone
    hA.isRhoComonotone hγρ).mpr hA
  have hsingle := isAtMostSingleValued_setResolvent_of_isRhoComonotone hA.isRhoComonotone hγρ
  intro z
  have hz : (MonotoneOperator.setResolvent A γ z).Nonempty := by
    change z ∈ MonotoneOperator.effectiveDomain (MonotoneOperator.setResolvent A γ)
    rw [hdom]; trivial
  have hres_mem : MonotoneOperator.resolvent A γ z ∈ MonotoneOperator.setResolvent A γ z :=
    MonotoneOperator.mem_setResolvent_iff.mpr (MonotoneOperator.resolvent_spec_of_exists (A := A)
      (let ⟨x, hx⟩ := hz; ⟨x, MonotoneOperator.mem_setResolvent_iff.mp hx⟩))
  ext x; exact ⟨fun hx ↦ hsingle z hx hres_mem, fun hx ↦ hx.symm ▸ hres_mem⟩

/-- For maximally $\rho$-comonotone $A$ and $\gamma > \max(0, -2\rho)$, $A_\gamma$ is
$(\rho + \gamma)$-cocoercive. -/
theorem isCocoercive_yosidaApprox_of_isMaximalRhoComonotone {ρ γ : ℝ} {A : H → Set H}
    (hA : IsMaximalRhoComonotone ρ A) (hγ : max 0 (-2 * ρ) < γ) :
    IsCocoercive (ρ + γ) (MonotoneOperator.yosidaApprox A γ) := by
  obtain ⟨hγ0, h2ρ⟩ := max_lt_iff.mp hγ
  have hdom := (effectiveDomain_setResolvent_eq_univ_iff_isMaximalRhoComonotone (γ := γ)
    hA.isRhoComonotone (by linarith)).mpr hA
  have hcoc := isCocoerciveOn_yosidaApprox_of_isRhoComonotone hA.isRhoComonotone hγ0
  rwa [hdom, isCocoerciveOn_univ_iff] at hcoc

/-- For maximally $\rho$-comonotone $A$ and $\gamma > \max(0, -2\rho)$, $A_\gamma$ is
$(\rho + \gamma)^{-1}$-Lipschitz continuous. -/
theorem lipschitzWith_yosidaApprox_of_isMaximalRhoComonotone {ρ γ : ℝ} {A : H → Set H}
    (hA : IsMaximalRhoComonotone ρ A) (hγ : max 0 (-2 * ρ) < γ) :
    LipschitzWith (Real.toNNReal (ρ + γ)⁻¹) (MonotoneOperator.yosidaApprox A γ) :=
  (isCocoercive_yosidaApprox_of_isMaximalRhoComonotone hA hγ).lipschitzWith
    (by linarith [(max_lt_iff.mp hγ).1, (max_lt_iff.mp hγ).2])

/-- Pointwise $(\rho + \gamma)^{-1}$-Lipschitz bound for `MonotoneOperator.yosidaApprox A γ`. -/
theorem norm_yosidaApprox_sub_le_of_isMaximalRhoComonotone {ρ γ : ℝ} {A : H → Set H}
    (hA : IsMaximalRhoComonotone ρ A) (hγ : max 0 (-2 * ρ) < γ) (x y : H) :
    ‖MonotoneOperator.yosidaApprox A γ x - MonotoneOperator.yosidaApprox A γ y‖ ≤
      (ρ + γ)⁻¹ * ‖x - y‖ :=
  (isCocoercive_yosidaApprox_of_isMaximalRhoComonotone hA hγ).norm_sub_le
    (by linarith [(max_lt_iff.mp hγ).1, (max_lt_iff.mp hγ).2]) x y

/-- For maximally $\rho$-comonotone $A$ and $\gamma > \max(0, -2\rho)$, $J_{\gamma A}$ is
$\frac{\gamma}{2(\rho + \gamma)}$-averaged. -/
theorem isAveraged_resolvent_of_isMaximalRhoComonotone {ρ γ : ℝ} {A : H → Set H}
    (hA : IsMaximalRhoComonotone ρ A) (hγ : max 0 (-2 * ρ) < γ) :
    IsAveraged (γ / (2 * (ρ + γ))) (MonotoneOperator.resolvent A γ) := by
  obtain ⟨hγ0, h2ρ⟩ := max_lt_iff.mp hγ
  have hγρ : 0 < γ + ρ := by linarith
  have hdom := (effectiveDomain_setResolvent_eq_univ_iff_isMaximalRhoComonotone
    hA.isRhoComonotone hγρ).mpr hA
  have havg := isAveragedOn_resolvent_of_isRhoComonotone hA.isRhoComonotone hγ
  have hlt1 : γ / (2 * (ρ + γ)) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  rwa [hdom, Optimization.isAveragedOn_univ_iff_isAveraged hlt1] at havg

/-- For maximally $\rho$-comonotone $A$ and $\gamma > \max(0, -2\rho)$, $J_{\gamma A}$ is
$1$-Lipschitz continuous. -/
theorem lipschitzWith_one_resolvent_of_isMaximalRhoComonotone {ρ γ : ℝ} {A : H → Set H}
    (hA : IsMaximalRhoComonotone ρ A) (hγ : max 0 (-2 * ρ) < γ) :
    LipschitzWith 1 (MonotoneOperator.resolvent A γ) :=
  (isAveraged_resolvent_of_isMaximalRhoComonotone hA hγ).lipschitzWith_one

/-- Yosida characterization of maximal $\rho$-comonotonicity for a $\rho$-comonotone operator $A$
and $\gamma > \max(0, -2\rho)$. -/
theorem isMaximalRhoComonotone_iff_isCocoercive_yosidaApprox {ρ γ : ℝ} {A : H → Set H}
    (hA : IsRhoComonotone ρ A) (hγ : max 0 (-2 * ρ) < γ) :
    IsMaximalRhoComonotone ρ A ↔
      MonotoneOperator.effectiveDomain (MonotoneOperator.setResolvent A γ) = Set.univ ∧
        IsCocoercive (ρ + γ) (MonotoneOperator.yosidaApprox A γ) := by
  obtain ⟨hγ0, h2ρ⟩ := max_lt_iff.mp hγ
  have hγρ : 0 < γ + ρ := by linarith
  exact ⟨fun hmax ↦ ⟨(effectiveDomain_setResolvent_eq_univ_iff_isMaximalRhoComonotone
      hA hγρ).mpr hmax, isCocoercive_yosidaApprox_of_isMaximalRhoComonotone hmax hγ⟩,
    fun ⟨hdom, _⟩ ↦ (effectiveDomain_setResolvent_eq_univ_iff_isMaximalRhoComonotone
      hA hγρ).mp hdom⟩

/-- Unconditional Yosida characterization: for $\gamma > \max(0, -2\rho)$, an arbitrary set-valued
operator $A$ on a real Hilbert space is maximally $\rho$-comonotone iff `MonotoneOperator.resolvent
A γ` is a single-valued resolvent of $A$ on $H$ and $A_\gamma$ is $(\rho + \gamma)$-cocoercive. -/
theorem isMaximalRhoComonotone_iff_hasSingleValuedResolvent_and_isCocoercive {ρ γ : ℝ}
    {A : H → Set H} (hγ : max 0 (-2 * ρ) < γ) :
    IsMaximalRhoComonotone ρ A ↔
      MonotoneOperator.HasSingleValuedResolvent A γ (MonotoneOperator.resolvent A γ) ∧
        IsCocoercive (ρ + γ) (MonotoneOperator.yosidaApprox A γ) := by
  obtain ⟨hγ0, h2ρ⟩ := max_lt_iff.mp hγ
  have hγρ : 0 < γ + ρ := by linarith
  refine ⟨fun hmax ↦ ⟨hasSingleValuedResolvent_of_isMaximalRhoComonotone hmax hγρ,
      isCocoercive_yosidaApprox_of_isMaximalRhoComonotone hmax hγ⟩,
    fun ⟨hJ, hcoc⟩ ↦ ?_⟩
  have hcomono : IsRhoComonotone ρ A := fun x y u v hu hv ↦ by
    have hux : MonotoneOperator.yosidaApprox A γ (x + γ • u) = u := by
      rw [MonotoneOperator.yosidaApprox_apply, hJ.eq_iff.mpr ⟨u, hu, rfl⟩, add_sub_cancel_left,
        inv_smul_smul₀ hγ0.ne']
    have huy : MonotoneOperator.yosidaApprox A γ (y + γ • v) = v := by
      rw [MonotoneOperator.yosidaApprox_apply, hJ.eq_iff.mpr ⟨v, hv, rfl⟩, add_sub_cancel_left,
        inv_smul_smul₀ hγ0.ne']
    have hineq := hcoc (x + γ • u) (y + γ • v)
    rw [hux, huy, show (x + γ • u) - (y + γ • v) = (x - y) + γ • (u - v) by rw [smul_sub]; abel,
      inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      real_inner_comm (x - y) (u - v)] at hineq
    linarith
  refine (effectiveDomain_setResolvent_eq_univ_iff_isMaximalRhoComonotone hcomono hγρ).mp ?_
  ext z; simp only [MonotoneOperator.mem_effectiveDomain_iff, Set.mem_univ, iff_true]
  exact ⟨MonotoneOperator.resolvent A γ z, hJ.mem_setResolvent z⟩

end Hilbert

/-- Counterexample on $\mathbb{R}$ showing that $\rho$-comonotonicity without maximality (even with
nonempty domain, $1$-cocoercive $B = \mathrm{id}$, and $0 \in \mathrm{zer}(A + B)$) does not yield
a total single-valued resolvent on $\mathbb{R}$. -/
theorem exists_isRhoComonotone_not_surjective_resolvent :
    let A : ℝ → Set ℝ := fun x ↦ if x = 0 then ({0} : Set ℝ) else ∅
    let B : ℝ → ℝ := id
    IsRhoComonotone 0 A ∧
      (MonotoneOperator.effectiveDomain A).Nonempty ∧
      (0 : ℝ) ∈ MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun B)) ∧
      IsCocoercive 1 B ∧
      (1 : ℝ) ∉ MonotoneOperator.effectiveDomain (MonotoneOperator.setResolvent A 1) ∧
      ¬ ∃ J : ℝ → ℝ, ∀ z p : ℝ, p = J z ↔ ∃ u ∈ A p, p + (1 : ℝ) • u = z := by
  intro A B
  refine ⟨?_, ⟨0, 0, by simp [A]⟩, ⟨0, by simp [A], 0, rfl, by norm_num⟩,
    fun x y ↦ by simp [B], ?_, ?_⟩
  · intro x y u v hu hv; by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp_all [A]
  · rintro ⟨p, hp⟩
    obtain ⟨u, hu, heq⟩ := MonotoneOperator.mem_setResolvent_iff.mp hp
    by_cases hp0 : p = 0 <;> simp_all [A]
  · rintro ⟨J, hJ⟩
    obtain ⟨u, hu, heq⟩ := (hJ 1 (J 1)).mp rfl
    by_cases hp0 : J 1 = 0 <;> simp_all [A]

end ResolventAndYosidaComonotone

section SplittingAndSensitivity

section Definitions

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The scaled forward-backward splitting operator
$T_{\lambda, \gamma}(x) = \lambda^{-1}(x - J_{\gamma A}(x - \gamma B(x)))$. -/
noncomputable def splittingOp (A : H → Set H) (B : H → H) (lam γ : ℝ) (x : H) : H :=
  lam⁻¹ • (x - MonotoneOperator.resolvent A γ (x - γ • B x))

/-- Definitional unfolding of `splittingOp`. -/
theorem splittingOp_def (A : H → Set H) (B : H → H) (lam γ : ℝ) :
    splittingOp A B lam γ =
      fun x ↦ lam⁻¹ • (x - MonotoneOperator.resolvent A γ (x - γ • B x)) := rfl

/-- Pointwise evaluation formula for `splittingOp`. -/
@[simp, grind =] theorem splittingOp_apply (A : H → Set H) (B : H → H) (lam γ : ℝ) (x : H) :
    splittingOp A B lam γ x = lam⁻¹ • (x - MonotoneOperator.resolvent A γ (x - γ • B x)) := rfl

/-- The unscaled forward-backward residual operator
$R_\gamma(x) = x - J_{\gamma A}(x - \gamma B(x))$. -/
noncomputable def fbResidualOp (A : H → Set H) (B : H → H) (γ : ℝ) (x : H) : H :=
  x - MonotoneOperator.resolvent A γ (x - γ • B x)

/-- Definitional unfolding of `fbResidualOp`. -/
theorem fbResidualOp_def (A : H → Set H) (B : H → H) (γ : ℝ) :
    fbResidualOp A B γ = fun x ↦ x - MonotoneOperator.resolvent A γ (x - γ • B x) := rfl

/-- Pointwise evaluation formula for `fbResidualOp`. -/
@[simp, grind =] theorem fbResidualOp_apply (A : H → Set H) (B : H → H) (γ : ℝ) (x : H) :
    fbResidualOp A B γ x = x - MonotoneOperator.resolvent A γ (x - γ • B x) := rfl

/-- For $\lambda \ne 0$, $\lambda T_{\lambda, \gamma}(x)$ equals `fbResidualOp A B γ x`. -/
theorem lam_smul_splittingOp {A : H → Set H} {B : H → H} {lam γ : ℝ} (hlam : lam ≠ 0) (x : H) :
    lam • splittingOp A B lam γ x = fbResidualOp A B γ x := by
  rw [splittingOp_apply, fbResidualOp_apply, smul_inv_smul₀ hlam]

/-- At $\lambda = 1$, `splittingOp A B 1 γ` coincides with `fbResidualOp A B γ`. -/
theorem splittingOp_one (A : H → Set H) (B : H → H) (γ : ℝ) (x : H) :
    splittingOp A B 1 γ x = fbResidualOp A B γ x := by simp

/-- The unscaled cocoercivity factor
$\Omega(\rho, \nu, \gamma) = \frac{4\nu(\rho + \gamma) - \gamma^2}{4\gamma(\nu + \rho)}$. -/
noncomputable def omegaConst (ρ ν γ : ℝ) : ℝ :=
  (4 * ν * (ρ + γ) - γ ^ 2) / (4 * γ * (ν + ρ))

/-- Definitional unfolding of `omegaConst`. -/
theorem omegaConst_def (ρ ν γ : ℝ) :
    omegaConst ρ ν γ = (4 * ν * (ρ + γ) - γ ^ 2) / (4 * γ * (ν + ρ)) := rfl

/-- The cocoercivity modulus $\Lambda(\rho, \nu, \lambda, \gamma) = \lambda \Omega(\rho, \nu,
\gamma)$ of `splittingOp A B lam γ`. -/
noncomputable def cocoercivityConst (ρ ν lam γ : ℝ) : ℝ :=
  lam * omegaConst ρ ν γ

/-- Definitional unfolding of `cocoercivityConst`. -/
theorem cocoercivityConst_def (ρ ν lam γ : ℝ) :
    cocoercivityConst ρ ν lam γ = lam * omegaConst ρ ν γ := rfl

/-- Whenever $\gamma \in (\max(0, -2\rho), 2\nu)$, the sum $\nu + \rho$ is strictly positive. -/
theorem nu_add_rho_pos_of_mem_Ioo {ρ ν γ : ℝ} (hγ : γ ∈ Set.Ioo (max 0 (-2 * ρ)) (2 * ν)) :
    0 < ν + ρ := by
  linarith [(max_lt_iff.mp hγ.1).2, hγ.2]

/-- Positivity of $\Omega(\rho, \nu, \gamma)$ for $\nu > 0$ and
$\gamma \in (\max(0, -2\rho), 2\nu)$. -/
theorem omegaConst_pos {ρ ν γ : ℝ} (hν : 0 < ν)
    (hγ : γ ∈ Set.Ioo (max 0 (-2 * ρ)) (2 * ν)) :
    0 < omegaConst ρ ν γ := by
  rw [omegaConst_def]
  obtain ⟨hγ0, h2ρ⟩ := max_lt_iff.mp hγ.1
  have h2ργ : γ < 2 * (ρ + γ) := by linarith
  have hsq : γ * γ < (2 * ν) * (2 * (ρ + γ)) :=
    mul_lt_mul hγ.2 h2ργ.le hγ0 (mul_nonneg zero_le_two hν.le)
  exact div_pos (by linarith) (mul_pos (mul_pos (by norm_num) hγ0) (nu_add_rho_pos_of_mem_Ioo hγ))

/-- Positivity of $\Lambda(\rho, \nu, \lambda, \gamma)$ for $\nu > 0$, $\lambda > 0$, and
$\gamma \in (\max(0, -2\rho), 2\nu)$. -/
theorem cocoercivityConst_pos {ρ ν lam γ : ℝ} (hν : 0 < ν) (hlam : 0 < lam)
    (hγ : γ ∈ Set.Ioo (max 0 (-2 * ρ)) (2 * ν)) :
    0 < cocoercivityConst ρ ν lam γ := mul_pos hlam (omegaConst_pos hν hγ)

/-- Algebraic bridge $A_\gamma(x - \gamma B(x)) + B(x) = \frac{\lambda}{\gamma} T_{\lambda,
\gamma}(x)$ for $\lambda \ne 0$ and $\gamma \ne 0$. -/
theorem yosidaApprox_backward_add_eq_splittingOp {A : H → Set H} {B : H → H} {lam γ : ℝ}
    (hlam : lam ≠ 0) (hγ : γ ≠ 0) (x : H) :
    MonotoneOperator.yosidaApprox A γ (x - γ • B x) + B x =
      (lam / γ) • splittingOp A B lam γ x := by
  rw [MonotoneOperator.yosidaApprox_apply, splittingOp_apply, smul_smul,
    show lam / γ * lam⁻¹ = γ⁻¹ by field_simp [hlam, hγ],
    show (x - γ • B x) - MonotoneOperator.resolvent A γ (x - γ • B x) =
      (x - MonotoneOperator.resolvent A γ (x - γ • B x)) - γ • B x by abel,
    smul_sub, inv_smul_smul₀ hγ, sub_add_cancel]

/-- Uniform positivity of $\Omega(\rho, \nu, \gamma(t))$ on $[t_0, +\infty)$ whenever $\gamma(t)$
remains in a compact subinterval $[\underline{\gamma}, \bar{\gamma}] \subset
(\max(0, -2\rho), 2\nu)$. -/
theorem exists_pos_le_omegaConst_of_mapsTo_Icc {ρ ν γMin γMax t₀ : ℝ} {γ : ℝ → ℝ}
    (hν : 0 < ν) (hγMin : max 0 (-2 * ρ) < γMin) (hγMax : γMax < 2 * ν)
    (hγ : ∀ t ∈ Set.Ici t₀, γ t ∈ Set.Icc γMin γMax) :
    ∃ ΩLow : ℝ, 0 < ΩLow ∧ ∀ t ∈ Set.Ici t₀, ΩLow ≤ omegaConst ρ ν (γ t) := by
  have hmem_Ioo : ∀ u ∈ Set.Icc γMin γMax, u ∈ Set.Ioo (max 0 (-2 * ρ)) (2 * ν) :=
    fun u hu ↦ ⟨lt_of_lt_of_le hγMin hu.1, lt_of_le_of_lt hu.2 hγMax⟩
  have hcont : ContinuousOn (omegaConst ρ ν) (Set.Icc γMin γMax) := by
    rw [show omegaConst ρ ν = fun u ↦ (4 * ν * (ρ + u) - u ^ 2) / (4 * u * (ν + ρ)) from rfl]
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun u hu ↦ ?_
    have hu_Ioo := hmem_Ioo u hu
    exact (mul_pos (mul_pos (by norm_num) (lt_of_le_of_lt (le_max_left _ _) hu_Ioo.1))
      (nu_add_rho_pos_of_mem_Ioo hu_Ioo)).ne'
  obtain ⟨γStar, hγStar_mem, hγStar_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨γ t₀, hγ t₀ le_rfl⟩ hcont
  exact ⟨omegaConst ρ ν γStar, omegaConst_pos hν (hmem_Ioo γStar hγStar_mem),
    fun t ht ↦ hγStar_min (hγ t ht)⟩

/-- Positivity of $\inf_{t \ge t_0} \Omega(\rho, \nu, \gamma(t))$ when $\gamma$ maps
$[t_0, +\infty)$ into $[\underline{\gamma}, \bar{\gamma}] \subset (\max(0, -2\rho), 2\nu)$. -/
theorem sInf_image_omegaConst_pos {ρ ν γMin γMax t₀ : ℝ} {γ : ℝ → ℝ}
    (hν : 0 < ν) (hγMin : max 0 (-2 * ρ) < γMin) (hγMax : γMax < 2 * ν)
    (hγ : ∀ t ∈ Set.Ici t₀, γ t ∈ Set.Icc γMin γMax) :
    0 < sInf ((fun t ↦ omegaConst ρ ν (γ t)) '' Set.Ici t₀) := by
  obtain ⟨ΩLow, hΩ_pos, hΩ_le⟩ := exists_pos_le_omegaConst_of_mapsTo_Icc hν hγMin hγMax hγ
  exact lt_of_lt_of_le hΩ_pos (le_csInf ⟨omegaConst ρ ν (γ t₀), t₀, le_rfl, rfl⟩
    fun _ ⟨t, ht, hEq⟩ ↦ hEq ▸ hΩ_le t ht)

/-- Pointwise lower bound by $\inf_{t \ge t_0} \Omega(\rho, \nu, \gamma(t))$ for all $t \ge t_0$.
-/
theorem sInf_image_omegaConst_le {ρ ν γMin γMax t₀ : ℝ} {γ : ℝ → ℝ}
    (hν : 0 < ν) (hγMin : max 0 (-2 * ρ) < γMin) (hγMax : γMax < 2 * ν)
    (hγ : ∀ t ∈ Set.Ici t₀, γ t ∈ Set.Icc γMin γMax) {t : ℝ} (ht : t ∈ Set.Ici t₀) :
    sInf ((fun s ↦ omegaConst ρ ν (γ s)) '' Set.Ici t₀) ≤ omegaConst ρ ν (γ t) := by
  obtain ⟨ΩLow, -, hΩ_le⟩ := exists_pos_le_omegaConst_of_mapsTo_Icc hν hγMin hγMax hγ
  exact csInf_le ⟨ΩLow, fun _ ⟨s, hs, hEq⟩ ↦ hEq ▸ hΩ_le s hs⟩ ⟨t, ht, rfl⟩

end Definitions

section HilbertSplitting

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Zero characterization of `fbResidualOp`: for maximally $\rho$-comonotone $A$, $\gamma > 0$, and
$\gamma + \rho > 0$, `fbResidualOp A B γ x = 0` iff $x \in \mathrm{zer}(A + B)$. -/
theorem fbResidualOp_eq_zero_iff_mem_zeroSet {ρ γ : ℝ} {A : H → Set H} {B : H → H}
    (hA : IsMaximalRhoComonotone ρ A) (hγ : 0 < γ) (hγρ : 0 < γ + ρ) (x : H) :
    fbResidualOp A B γ x = 0 ↔
      x ∈ MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun B)) := by
  have hfb := MonotoneOperator.fbResidual_eq_zero_iff_mem_zeroSet hγ.ne'
    (hasSingleValuedResolvent_of_isMaximalRhoComonotone hA hγρ) x (F := B)
  rwa [MonotoneOperator.fbResidual_apply, smul_eq_zero, or_iff_right (inv_ne_zero hγ.ne'),
    MonotoneOperator.opAdd_comm] at hfb

/-- Zero characterization of `splittingOp`: for maximally $\rho$-comonotone $A$, $\lambda \ne 0$,
$\gamma > 0$, and $\gamma + \rho > 0$, `splittingOp A B lam γ x = 0` iff
$x \in \mathrm{zer}(A + B)$. -/
theorem splittingOp_eq_zero_iff_mem_zeroSet {ρ lam γ : ℝ} {A : H → Set H} {B : H → H}
    (hA : IsMaximalRhoComonotone ρ A) (hlam : lam ≠ 0) (hγ : 0 < γ) (hγρ : 0 < γ + ρ) (x : H) :
    splittingOp A B lam γ x = 0 ↔
      x ∈ MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun B)) := by
  rw [splittingOp_apply, smul_eq_zero, or_iff_right (inv_ne_zero hlam),
    ← fbResidualOp_apply, fbResidualOp_eq_zero_iff_mem_zeroSet hA hγ hγρ]

/-- Cocoercivity of `fbResidualOp A B γ` with modulus `omegaConst ρ ν γ`. -/
theorem isCocoercive_fbResidualOp {ρ ν γ : ℝ} {A : H → Set H} {B : H → H}
    (hA : IsMaximalRhoComonotone ρ A) (hν : 0 < ν) (hB : IsCocoercive ν B)
    (hγ : γ ∈ Set.Ioo (max 0 (-2 * ρ)) (2 * ν)) :
    IsCocoercive (omegaConst ρ ν γ) (fbResidualOp A B γ) := by
  obtain ⟨hγ0, h2ρ⟩ := max_lt_iff.mp hγ.1
  have hργ : 0 < ρ + γ := by linarith
  have hνρ : 0 < ν + ρ := nu_add_rho_pos_of_mem_Ioo hγ
  have hJ_avg := isAveraged_resolvent_of_isMaximalRhoComonotone hA hγ.1
  have hB_avg := (isCocoercive_iff_isAveraged_id_sub hν ⟨hγ0, hγ.2⟩).mp hB
  have hcoc := (isAveraged_iff_isCocoercive_id_sub
    (averagedCompCoeff_mem_Ioo hJ_avg.1 hB_avg.1)).mp (isAveraged_comp hJ_avg hB_avg)
  have hnum_pos : 0 < 4 * ν * (ρ + γ) - γ ^ 2 :=
    (div_pos_iff_of_pos_right (mul_pos (mul_pos (by norm_num) hγ0) hνρ)).mp (omegaConst_pos hν hγ)
  have hcomp_eq : averagedCompCoeff (γ / (2 * (ρ + γ))) (γ / (2 * ν)) =
      2 * γ * (ν + ρ) / (4 * ν * (ρ + γ) - γ ^ 2) := by
    rw [averagedCompCoeff_def,
      show 1 - γ / (2 * (ρ + γ)) * (γ / (2 * ν)) =
        (4 * ν * (ρ + γ) - γ ^ 2) / (4 * ν * (ρ + γ)) by field_simp [hργ.ne', hν.ne']; ring,
      show γ / (2 * (ρ + γ)) + γ / (2 * ν) - 2 * (γ / (2 * (ρ + γ))) * (γ / (2 * ν)) =
        2 * γ * (ν + ρ) / (4 * ν * (ρ + γ)) by field_simp [hργ.ne', hν.ne']; ring]
    field_simp [hργ.ne', hν.ne', hnum_pos.ne']
  rwa [show 1 / (2 * averagedCompCoeff (γ / (2 * (ρ + γ))) (γ / (2 * ν))) = omegaConst ρ ν γ by
    rw [hcomp_eq, omegaConst_def]; field_simp [hγ0.ne', hνρ.ne', hnum_pos.ne']; ring] at hcoc

/-- Cocoercivity of `splittingOp A B lam γ` with modulus `cocoercivityConst ρ ν lam γ > 0`. -/
theorem isCocoercive_splittingOp {ρ ν lam γ : ℝ} {A : H → Set H} {B : H → H}
    (hA : IsMaximalRhoComonotone ρ A) (hν : 0 < ν) (hB : IsCocoercive ν B)
    (hlam : 0 < lam) (hγ : γ ∈ Set.Ioo (max 0 (-2 * ρ)) (2 * ν)) :
    0 < cocoercivityConst ρ ν lam γ ∧
      IsCocoercive (cocoercivityConst ρ ν lam γ) (splittingOp A B lam γ) := by
  refine ⟨cocoercivityConst_pos hν hlam hγ, fun x y ↦ ?_⟩
  rw [splittingOp_apply, splittingOp_apply, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hlam.le), mul_pow, real_inner_smul_left,
    cocoercivityConst_def, ← fbResidualOp_apply, ← fbResidualOp_apply,
    show lam * omegaConst ρ ν γ * ((lam⁻¹) ^ 2 * ‖fbResidualOp A B γ x -
      fbResidualOp A B γ y‖ ^ 2) =
      lam⁻¹ * (omegaConst ρ ν γ * ‖fbResidualOp A B γ x - fbResidualOp A B γ y‖ ^ 2) by
      field_simp [hlam.ne']]
  exact mul_le_mul_of_nonneg_left (isCocoercive_fbResidualOp hA hν hB hγ x y)
    (inv_nonneg.mpr hlam.le)

/-- Lipschitz continuity of `splittingOp A B lam γ` with modulus
`(cocoercivityConst ρ ν lam γ)⁻¹`. -/
theorem lipschitzWith_splittingOp {ρ ν lam γ : ℝ} {A : H → Set H} {B : H → H}
    (hA : IsMaximalRhoComonotone ρ A) (hν : 0 < ν) (hB : IsCocoercive ν B)
    (hlam : 0 < lam) (hγ : γ ∈ Set.Ioo (max 0 (-2 * ρ)) (2 * ν)) :
    LipschitzWith (Real.toNNReal (cocoercivityConst ρ ν lam γ)⁻¹) (splittingOp A B lam γ) :=
  let ⟨hΛ, hcoc⟩ := isCocoercive_splittingOp hA hν hB hlam hγ; hcoc.lipschitzWith hΛ

/-- Pointwise Lipschitz bound for `splittingOp A B lam γ`. -/
theorem norm_splittingOp_sub_le {ρ ν lam γ : ℝ} {A : H → Set H} {B : H → H}
    (hA : IsMaximalRhoComonotone ρ A) (hν : 0 < ν) (hB : IsCocoercive ν B)
    (hlam : 0 < lam) (hγ : γ ∈ Set.Ioo (max 0 (-2 * ρ)) (2 * ν)) (x y : H) :
    ‖splittingOp A B lam γ x - splittingOp A B lam γ y‖ ≤
      (cocoercivityConst ρ ν lam γ)⁻¹ * ‖x - y‖ :=
  let ⟨hΛ, hcoc⟩ := isCocoercive_splittingOp hA hν hB hlam hγ; hcoc.norm_sub_le hΛ x y

/-- Pointwise Lipschitz bound for $\lambda T_{\lambda, \gamma}(x) = \mathrm{fbResidualOp}(x)$. -/
theorem norm_fbResidualOp_sub_le {ρ ν lam γ : ℝ} {A : H → Set H} {B : H → H}
    (hA : IsMaximalRhoComonotone ρ A) (hν : 0 < ν) (hB : IsCocoercive ν B)
    (hlam : 0 < lam) (hγ : γ ∈ Set.Ioo (max 0 (-2 * ρ)) (2 * ν)) (x y : H) :
    ‖fbResidualOp A B γ x - fbResidualOp A B γ y‖ ≤
      (lam / cocoercivityConst ρ ν lam γ) * ‖x - y‖ := by
  rw [← lam_smul_splittingOp hlam.ne' x (B := B), ← lam_smul_splittingOp hlam.ne' y (B := B),
    ← smul_sub, norm_smul, Real.norm_of_nonneg hlam.le, div_eq_mul_inv, mul_assoc]
  exact mul_le_mul_of_nonneg_left (norm_splittingOp_sub_le hA hν hB hlam hγ x y) hlam.le

/-- Anchor residual bound: $\|x - J_{\gamma A}(x - \gamma B x)\| \le 2 \|x - \bar{x}\|$ for
$\bar{x} \in \mathrm{zer}(A + B)$. -/
theorem norm_fbResidualOp_le_two_mul_norm_sub {ρ ν γ : ℝ} {A : H → Set H} {B : H → H}
    (hA : IsMaximalRhoComonotone ρ A) (hν : 0 < ν) (hB : IsCocoercive ν B)
    (hγ : γ ∈ Set.Ioo (max 0 (-2 * ρ)) (2 * ν)) {xBar : H}
    (hxBar : xBar ∈ MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun B)))
    (x : H) : ‖fbResidualOp A B γ x‖ ≤ 2 * ‖x - xBar‖ := by
  obtain ⟨hγ0, h2ρ⟩ := max_lt_iff.mp hγ.1
  have hzero : fbResidualOp A B γ xBar = 0 :=
    (fbResidualOp_eq_zero_iff_mem_zeroSet hA hγ0 (by linarith) xBar).mpr hxBar
  have hJ_lip := lipschitzWith_one_resolvent_of_isMaximalRhoComonotone hA hγ.1
  have hB_lip := ((isCocoercive_iff_isAveraged_id_sub hν ⟨hγ0, hγ.2⟩).mp hB).lipschitzWith_one
  have h1 : ‖MonotoneOperator.resolvent A γ (x - γ • B x) -
      MonotoneOperator.resolvent A γ (xBar - γ • B xBar)‖ ≤
      ‖(x - γ • B x) - (xBar - γ • B xBar)‖ := by
    simpa [dist_eq_norm] using hJ_lip.dist_le_mul (x - γ • B x) (xBar - γ • B xBar)
  have h2 : ‖(x - γ • B x) - (xBar - γ • B xBar)‖ ≤ ‖x - xBar‖ := by
    simpa [dist_eq_norm] using hB_lip.dist_le_mul x xBar
  have hG_lip := h1.trans h2
  have hdecomp : fbResidualOp A B γ x =
      (x - xBar) - (MonotoneOperator.resolvent A γ (x - γ • B x) -
        MonotoneOperator.resolvent A γ (xBar - γ • B xBar)) := by
    calc fbResidualOp A B γ x = fbResidualOp A B γ x - fbResidualOp A B γ xBar := by
          rw [hzero, sub_zero]
      _ = _ := by simp only [fbResidualOp_apply]; abel
  rw [hdecomp]
  linarith [norm_sub_le (x - xBar) (MonotoneOperator.resolvent A γ (x - γ • B x) -
    MonotoneOperator.resolvent A γ (xBar - γ • B xBar))]

/-- Two-parameter resolvent identity:
$J_{\gamma_1 A}(z) = J_{\gamma_2 A}\bigl(\frac{\gamma_2}{\gamma_1} z + \bigl(1 -
\frac{\gamma_2}{\gamma_1}\bigr) J_{\gamma_1 A}(z)\bigr)$. -/
theorem resolvent_eq_resolvent_combo {ρ γ₁ γ₂ : ℝ} {A : H → Set H}
    (hA : IsMaximalRhoComonotone ρ A) (hγ₁ : γ₁ ≠ 0) (hγ₁ρ : 0 < γ₁ + ρ)
    (hγ₂ : γ₂ ≠ 0) (hγ₂ρ : 0 < γ₂ + ρ) (z : H) :
    MonotoneOperator.resolvent A γ₁ z =
      MonotoneOperator.resolvent A γ₂
        ((γ₂ / γ₁) • z + (1 - γ₂ / γ₁) • MonotoneOperator.resolvent A γ₁ z) := by
  have hJ₁ := hasSingleValuedResolvent_of_isMaximalRhoComonotone hA hγ₁ρ
  have hJ₂ := hasSingleValuedResolvent_of_isMaximalRhoComonotone hA hγ₂ρ
  set p := MonotoneOperator.resolvent A γ₁ z
  have hp_mem : γ₁⁻¹ • (z - p) ∈ A p := (hJ₁.eq_iff_mem hγ₁).mp rfl
  symm; rw [hJ₂.eq_iff_mem hγ₂,
    show ((γ₂ / γ₁) • z + (1 - γ₂ / γ₁) • p) - p = (γ₂ / γ₁) • (z - p) by module,
    smul_smul, show γ₂⁻¹ * (γ₂ / γ₁) = γ₁⁻¹ by field_simp [hγ₁, hγ₂]]
  exact hp_mem

/-- Parameter sensitivity of the resolvent:
$\|J_{\gamma_1 A} z - J_{\gamma_2 A} z\| \le \frac{|\gamma_1 - \gamma_2|}{\gamma_1} \|z -
J_{\gamma_1 A} z\|$ for $\gamma_1, \gamma_2 > \max(0, -2\rho)$. -/
theorem norm_resolvent_sub_resolvent_le {ρ γ₁ γ₂ : ℝ} {A : H → Set H}
    (hA : IsMaximalRhoComonotone ρ A) (hγ₁ : max 0 (-2 * ρ) < γ₁)
    (hγ₂ : max 0 (-2 * ρ) < γ₂) (z : H) :
    ‖MonotoneOperator.resolvent A γ₁ z - MonotoneOperator.resolvent A γ₂ z‖ ≤
      |γ₁ - γ₂| / γ₁ * ‖z - MonotoneOperator.resolvent A γ₁ z‖ := by
  obtain ⟨hγ₁0, h2ρ₁⟩ := max_lt_iff.mp hγ₁
  obtain ⟨hγ₂0, h2ρ₂⟩ := max_lt_iff.mp hγ₂
  have hlip₂ := lipschitzWith_one_resolvent_of_isMaximalRhoComonotone hA hγ₂
  set p := MonotoneOperator.resolvent A γ₁ z
  set w := (γ₂ / γ₁) • z + (1 - γ₂ / γ₁) • p
  have hid : p = MonotoneOperator.resolvent A γ₂ w := resolvent_eq_resolvent_combo hA hγ₁0.ne'
    (by linarith) hγ₂0.ne' (by linarith) z
  have hwz : w - z = -((γ₁ - γ₂) / γ₁) • (z - p) := by
    have hmod : ((γ₂ / γ₁) • z + (1 - γ₂ / γ₁) • p) - z = (γ₂ / γ₁ - 1) • (z - p) := by module
    dsimp only [w]; rw [hmod, show γ₂ / γ₁ - 1 = -((γ₁ - γ₂) / γ₁) by field_simp [hγ₁0.ne']; ring]
  calc ‖p - MonotoneOperator.resolvent A γ₂ z‖
      = ‖MonotoneOperator.resolvent A γ₂ w - MonotoneOperator.resolvent A γ₂ z‖ := by rw [← hid]
    _ ≤ ‖w - z‖ := by simpa [dist_eq_norm] using hlip₂.dist_le_mul w z
    _ = |γ₁ - γ₂| / γ₁ * ‖z - p‖ := by
        rw [hwz, norm_smul, Real.norm_eq_abs, abs_neg, abs_div, abs_of_pos hγ₁0]

/-- Joint state and step-size sensitivity bound for $\lambda T_{\lambda, \gamma}$. -/
theorem norm_smul_splittingOp_sub_le {ρ ν lam₁ lam₂ γ₁ γ₂ : ℝ} {A : H → Set H} {B : H → H}
    (hA : IsMaximalRhoComonotone ρ A) (hν : 0 < ν) (hB : IsCocoercive ν B)
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (hγ₁ : γ₁ ∈ Set.Ioo (max 0 (-2 * ρ)) (2 * ν))
    (hγ₂ : γ₂ ∈ Set.Ioo (max 0 (-2 * ρ)) (2 * ν)) {xBar : H}
    (hxBar : xBar ∈ MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun B)))
    (x y : H) :
    ‖lam₁ • splittingOp A B lam₁ γ₁ x - lam₂ • splittingOp A B lam₂ γ₂ y‖ ≤
      4 * (lam₁ / cocoercivityConst ρ ν lam₁ γ₁ + 4) * (ν / γ₁) * ‖x - y‖ +
        2 * |γ₁ - γ₂| / γ₁ * ‖x - xBar‖ +
        8 * ν * |γ₁ - γ₂| / γ₁ * ‖B x‖ := by
  rw [lam_smul_splittingOp hlam₁.ne' x, lam_smul_splittingOp hlam₂.ne' y]
  have hγ₁0 : 0 < γ₁ := (max_lt_iff.mp hγ₁.1).1
  have hγ₂0 : 0 < γ₂ := (max_lt_iff.mp hγ₂.1).1
  set L₁ : ℝ := lam₁ / cocoercivityConst ρ ν lam₁ γ₁
  have hL₁_pos : 0 < L₁ := div_pos hlam₁ (cocoercivityConst_pos hν hlam₁ hγ₁)
  set d : ℝ := |γ₁ - γ₂|
  have hd_nn : 0 ≤ d := abs_nonneg _
  have hd_lt : d < 2 * ν := abs_lt.mpr ⟨by linarith [hγ₁0, hγ₂.2], by linarith [hγ₂0, hγ₁.2]⟩
  have hlip_xy := norm_fbResidualOp_sub_le hA hν hB hlam₁ hγ₁ x y
  have hR₁y : ‖fbResidualOp A B γ₁ y‖ ≤ 2 * ‖x - xBar‖ + L₁ * ‖x - y‖ := by
    have htri := norm_le_norm_sub_add (fbResidualOp A B γ₁ y) (fbResidualOp A B γ₁ x)
    rw [norm_sub_rev] at htri
    linarith [norm_fbResidualOp_le_two_mul_norm_sub hA hν hB hγ₁ hxBar x, hlip_xy]
  have hBy : ‖B y‖ ≤ ‖B x‖ + ν⁻¹ * ‖x - y‖ := by
    have htri := norm_le_norm_sub_add (B y) (B x); rw [norm_sub_rev] at htri
    linarith [hB.norm_sub_le hν x y]
  set z₁ : H := y - γ₁ • B y; set z₂ : H := y - γ₂ • B y
  have hz_diff : ‖z₁ - z₂‖ = d * ‖B y‖ := by
    rw [show z₁ - z₂ = -((γ₁ - γ₂) • B y) by dsimp only [z₁, z₂]; rw [sub_smul]; abel,
      norm_neg, norm_smul, Real.norm_eq_abs]
  have hJ₁_z : ‖MonotoneOperator.resolvent A γ₁ z₂ - MonotoneOperator.resolvent A γ₁ z₁‖ ≤
      ‖z₁ - z₂‖ := by
    rw [norm_sub_rev z₁ z₂]
    simpa [dist_eq_norm] using
      (lipschitzWith_one_resolvent_of_isMaximalRhoComonotone hA hγ₁.1).dist_le_mul z₂ z₁
  have hz₂_res : ‖z₂ - MonotoneOperator.resolvent A γ₁ z₂‖ ≤
      ‖fbResidualOp A B γ₁ y‖ + (γ₁ + 2 * d) * ‖B y‖ := by
    have hdecomp : z₂ - MonotoneOperator.resolvent A γ₁ z₂ =
        fbResidualOp A B γ₁ y - γ₁ • B y + (z₂ - z₁) +
          (MonotoneOperator.resolvent A γ₁ z₁ - MonotoneOperator.resolvent A γ₁ z₂) := by
      dsimp only [fbResidualOp, z₁, z₂]; abel
    have htri1 := norm_add_le (fbResidualOp A B γ₁ y - γ₁ • B y + (z₂ - z₁))
      (MonotoneOperator.resolvent A γ₁ z₁ - MonotoneOperator.resolvent A γ₁ z₂)
    have htri2 := norm_add_le (fbResidualOp A B γ₁ y - γ₁ • B y) (z₂ - z₁)
    have htri3 := norm_sub_le (fbResidualOp A B γ₁ y) (γ₁ • B y)
    rw [norm_smul, Real.norm_of_nonneg hγ₁0.le] at htri3
    rw [norm_sub_rev z₂ z₁] at htri2
    rw [norm_sub_rev (MonotoneOperator.resolvent A γ₁ z₁)
      (MonotoneOperator.resolvent A γ₁ z₂)] at htri1
    rw [hdecomp]; linarith [hz_diff, hJ₁_z]
  have hstep_y : ‖fbResidualOp A B γ₁ y - fbResidualOp A B γ₂ y‖ ≤
      d / γ₁ * ‖fbResidualOp A B γ₁ y‖ + (2 + 2 * d / γ₁) * d * ‖B y‖ := by
    have hdiff_eq : fbResidualOp A B γ₁ y - fbResidualOp A B γ₂ y =
        (MonotoneOperator.resolvent A γ₁ z₂ - MonotoneOperator.resolvent A γ₁ z₁) -
          (MonotoneOperator.resolvent A γ₁ z₂ - MonotoneOperator.resolvent A γ₂ z₂) := by
      dsimp only [fbResidualOp, z₁, z₂]; abel
    have htri := norm_sub_le
      (MonotoneOperator.resolvent A γ₁ z₂ - MonotoneOperator.resolvent A γ₁ z₁)
      (MonotoneOperator.resolvent A γ₁ z₂ - MonotoneOperator.resolvent A γ₂ z₂)
    have hmul := mul_le_mul_of_nonneg_left hz₂_res (div_nonneg hd_nn hγ₁0.le)
    have halg : d * ‖B y‖ + d / γ₁ * (‖fbResidualOp A B γ₁ y‖ + (γ₁ + 2 * d) * ‖B y‖) =
        d / γ₁ * ‖fbResidualOp A B γ₁ y‖ + (2 + 2 * d / γ₁) * d * ‖B y‖ := by
      field_simp [hγ₁0.ne']; ring
    rw [hdiff_eq]; linarith [hJ₁_z, norm_resolvent_sub_resolvent_le hA hγ₁.1 hγ₂.1 z₂]
  have hcomb_y : ‖fbResidualOp A B γ₁ y - fbResidualOp A B γ₂ y‖ ≤
      (L₁ * (d / γ₁) + (2 + 2 * d / γ₁) * d * ν⁻¹) * ‖x - y‖ +
        2 * d / γ₁ * ‖x - xBar‖ + (2 + 2 * d / γ₁) * d * ‖B x‖ := by
    have hm1 := mul_le_mul_of_nonneg_left hR₁y (div_nonneg hd_nn hγ₁0.le)
    have hm2 := mul_le_mul_of_nonneg_left hBy
      (mul_nonneg (by positivity : 0 ≤ 2 + 2 * d / γ₁) hd_nn)
    have hexp : d / γ₁ * (2 * ‖x - xBar‖ + L₁ * ‖x - y‖) +
        (2 + 2 * d / γ₁) * d * (‖B x‖ + ν⁻¹ * ‖x - y‖) =
        (L₁ * (d / γ₁) + (2 + 2 * d / γ₁) * d * ν⁻¹) * ‖x - y‖ +
          2 * d / γ₁ * ‖x - xBar‖ + (2 + 2 * d / γ₁) * d * ‖B x‖ := by ring
    linarith [hstep_y]
  have hCB : (2 + 2 * d / γ₁) * d ≤ 8 * ν * d / γ₁ := by
    have hrew : (2 + 2 * d / γ₁) * d = (2 * γ₁ + 2 * d) * d / γ₁ := by
      field_simp [hγ₁0.ne']
    rw [hrew]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith [hγ₁.2, hd_lt]) hd_nn) hγ₁0.le
  have hCx : L₁ + (L₁ * (d / γ₁) + (2 + 2 * d / γ₁) * d * ν⁻¹) ≤
      4 * (L₁ + 4) * (ν / γ₁) := by
    have hterm1 : L₁ + L₁ * (d / γ₁) ≤ 4 * L₁ * (ν / γ₁) := by
      have hrew1 : L₁ + L₁ * (d / γ₁) = L₁ * ((γ₁ + d) / γ₁) := by field_simp [hγ₁0.ne']
      have hrew2 : 4 * L₁ * (ν / γ₁) = L₁ * ((4 * ν) / γ₁) := by ring
      rw [hrew1, hrew2]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (by linarith [hγ₁.2, hd_lt]) hγ₁0.le) hL₁_pos.le
    have hterm2 : (2 + 2 * d / γ₁) * d * ν⁻¹ ≤ 16 * (ν / γ₁) := by
      have hrew1 : (2 + 2 * d / γ₁) * d * ν⁻¹ = (2 * d * (γ₁ + d)) / (γ₁ * ν) := by
        field_simp [hγ₁0.ne', hν.ne']
      have hrew2 : 16 * (ν / γ₁) = (16 * ν ^ 2) / (γ₁ * ν) := by
        field_simp [hγ₁0.ne', hν.ne']
      rw [hrew1, hrew2]
      refine div_le_div_of_nonneg_right ?_ (mul_pos hγ₁0 hν).le
      nlinarith [mul_le_mul (by linarith [hd_lt] : 2 * d ≤ 4 * ν)
        (by linarith [hγ₁.2, hd_lt] : γ₁ + d ≤ 4 * ν) (by linarith [hγ₁0, hd_nn]) (by positivity)]
    linarith
  have hsplit_tri := norm_sub_le_norm_sub_add_norm_sub
    (fbResidualOp A B γ₁ x) (fbResidualOp A B γ₁ y) (fbResidualOp A B γ₂ y)
  linarith [mul_le_mul_of_nonneg_right hCx (norm_nonneg (x - y)),
    mul_le_mul_of_nonneg_right hCB (norm_nonneg (B x))]

end HilbertSplitting

end SplittingAndSensitivity

end Papers.arxiv_2609_02479

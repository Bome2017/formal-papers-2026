module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Aleotti, Davide Bianchi, Florian
   Bossmann, Marco Donatelli, Pietro Maurino, "Iterated graph Laplacian for image restoration
   problems", arXiv:2607.17313, https://arxiv.org/abs/2607.17313. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_17313.GraphEstimates

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Standing Hypotheses and Graph-Minimizing Solutions (`arXiv:2607.17313v1`, Section 3)

Solution set $\mathcal{S}(y)$, consistency hypothesis (Hypothesis 3.1), uniform joint coercivity
(Hypothesis 3.2) and its squared $q = 2$ equivalence, $\mathcal{R}_z^q$-minimizing solutions
(Definition 3.3), and the set of graph-minimizing solutions $\mathcal{S}_{\mathrm{gm}}(y)$
(Definition 3.4 and Remark 3.5).

## Main declarations

- **Solution set & hypotheses**: `Papers.arxiv_2607_17313.solSet`,
  `Papers.arxiv_2607_17313.isClosed_solSet`, `Papers.arxiv_2607_17313.IsConsistent`,
  `Papers.arxiv_2607_17313.solSet_nonempty_of_isConsistent`,
  `Papers.arxiv_2607_17313.exists_solSet_normQ_le_of_isConsistent`,
  `Papers.arxiv_2607_17313.JointCoercivity`, `Papers.arxiv_2607_17313.JointCoercivity.pos_CJ`,
  `Papers.arxiv_2607_17313.JointCoercivity.pos_MK`,
  `Papers.arxiv_2607_17313.JointCoercivity.op_le`,
  `Papers.arxiv_2607_17313.JointCoercivity.coercive`,
  `Papers.arxiv_2607_17313.JointCoercivity.ker_inf_ker_gaussianLaplacian_eq_bot`,
  `Papers.arxiv_2607_17313.sq_le_of_jointCoercivity_two`,
  `Papers.arxiv_2607_17313.jointCoercivity_two_of_sq`,
  `Papers.arxiv_2607_17313.jointCoercivity_two_iff_exists_sq`.
- **Graph-minimizing solutions**: `Papers.arxiv_2607_17313.IsRegMinSolution`,
  `Papers.arxiv_2607_17313.isRegMinSolution_iff_sInf`,
  `Papers.arxiv_2607_17313.graphMinSolutions`,
  `Papers.arxiv_2607_17313.graphMinSolutions_subset_solSet`,
  `Papers.arxiv_2607_17313.graphMinSolutions_nonempty`,
  `Papers.arxiv_2607_17313.graphMinSolutions_eq_singleton_of_injective`,
  `Papers.arxiv_2607_17313.exists_isMinOn_of_sublevel_bounded`.

## Source correspondence

Corresponds to `iterated_graph_Laplacian.tex` Section 3: Hypothesis 3.1,
Hypothesis 3.2,
Definition 3.3, Definition 3.4, and Remark 3.5.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_17313

/-! ### 1. Solution Set and Standing Hypotheses -/

section SolutionSet

variable {P Y : Type*}

/-- Solution set $\mathcal{S}(y) = \{x \in \mathbb{R}^P : K x = y\}$ of the forward equation. -/
def solSet [AddCommMonoid Y] [Module ℝ Y] (K : (P → ℝ) →ₗ[ℝ] Y) (y : Y) : Set (P → ℝ) :=
  {x | K x = y}

/-- Definitional expansion of `solSet`. -/
lemma solSet_def [AddCommMonoid Y] [Module ℝ Y] (K : (P → ℝ) →ₗ[ℝ] Y) (y : Y) :
    solSet K y = {x | K x = y} := rfl

@[simp, grind =]
lemma mem_solSet_iff [AddCommMonoid Y] [Module ℝ Y] (K : (P → ℝ) →ₗ[ℝ] Y) (y : Y)
    (x : P → ℝ) : x ∈ solSet K y ↔ K x = y := Iff.rfl

/-- Closedness of the affine solution set $\mathcal{S}(y)$ in $\mathbb{R}^P$. -/
lemma isClosed_solSet [Finite P] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (K : (P → ℝ) →ₗ[ℝ] Y) (y : Y) : IsClosed (solSet K y) := by
  change IsClosed (K ⁻¹' {y})
  exact isClosed_singleton.preimage K.continuous_of_finiteDimensional

/-- Consistency hypothesis: there exists $M_{\mathrm{gt}} > 0$ and
a ground truth $x_{\mathrm{gt}} \in \mathcal{S}(y)$ with
$\|x_{\mathrm{gt}}\|_2 \le M_{\mathrm{gt}}$. -/
def IsConsistent [Fintype P] [AddCommMonoid Y] [Module ℝ Y] (K : (P → ℝ) →ₗ[ℝ] Y)
    (y : Y) (Mgt : ℝ) : Prop :=
  0 < Mgt ∧ ∃ xgt ∈ solSet K y, normQ 2 xgt ≤ Mgt

/-- Definitional expansion of `IsConsistent`. -/
lemma isConsistent_def [Fintype P] [AddCommMonoid Y] [Module ℝ Y] (K : (P → ℝ) →ₗ[ℝ] Y)
    (y : Y) (Mgt : ℝ) :
    IsConsistent K y Mgt = (0 < Mgt ∧ ∃ xgt ∈ solSet K y, normQ 2 xgt ≤ Mgt) := rfl

@[simp, grind =]
lemma isConsistent_iff [Fintype P] [AddCommMonoid Y] [Module ℝ Y] (K : (P → ℝ) →ₗ[ℝ] Y)
    (y : Y) (Mgt : ℝ) :
    IsConsistent K y Mgt ↔ 0 < Mgt ∧ ∃ xgt ∈ solSet K y, normQ 2 xgt ≤ Mgt := Iff.rfl

/-- Consistency ensures the solution set $\mathcal{S}(y)$ is nonempty. -/
lemma solSet_nonempty_of_isConsistent [Fintype P] [AddCommMonoid Y] [Module ℝ Y]
    {K : (P → ℝ) →ₗ[ℝ] Y} {y : Y} {Mgt : ℝ} (hcon : IsConsistent K y Mgt) :
    (solSet K y).Nonempty :=
  let ⟨_, xgt, hxgt, _⟩ := hcon
  ⟨xgt, hxgt⟩

/-- Consistency provides an exact solution bounded by $M_{\mathrm{gt}}$ in $\|\cdot\|_q$ for
every $0 < q \le 2$. -/
theorem exists_solSet_normQ_le_of_isConsistent [Fintype P] [Nonempty P]
    [AddCommMonoid Y] [Module ℝ Y] {K : (P → ℝ) →ₗ[ℝ] Y} {y : Y} {Mgt : ℝ}
    (hcon : IsConsistent K y Mgt) {q : ℝ} (hq0 : 0 < q) (hq2 : q ≤ 2) :
    ∃ xgt ∈ solSet K y, normQ q xgt ≤ Mgt := by
  obtain ⟨_, xgt, hxgt, hnorm⟩ := hcon
  exact ⟨xgt, hxgt, (normQ_le_normQ hq0 hq2 xgt).trans hnorm⟩

end SolutionSet

section JointCoercivity

variable {P Y : Type*} [Fintype P] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Uniform joint coercivity hypothesis: $K$ is bounded by $M_K > 0$ from $\|\cdot\|_2$ to
$\|\cdot\|_Y$
and $\|u\|_2 \le C_J (\|K u\|_Y + \|\Delta_z u\|_q)$ uniformly in $u, z \in \mathbb{R}^P$. -/
def JointCoercivity (G : SimpleGraph P) (Bc σ q : ℝ) (K : (P → ℝ) →ₗ[ℝ] Y)
    (CJ MK : ℝ) : Prop :=
  0 < CJ ∧ 0 < MK ∧ (∀ u : P → ℝ, ‖K u‖ ≤ MK * normQ 2 u) ∧
    (∀ u z : P → ℝ, normQ 2 u ≤ CJ * (‖K u‖ + normQ q (gaussianLaplacian G Bc σ z u)))

/-- Definitional expansion of `JointCoercivity`. -/
lemma jointCoercivity_def (G : SimpleGraph P) (Bc σ q : ℝ) (K : (P → ℝ) →ₗ[ℝ] Y)
    (CJ MK : ℝ) :
    JointCoercivity G Bc σ q K CJ MK =
      (0 < CJ ∧ 0 < MK ∧ (∀ u : P → ℝ, ‖K u‖ ≤ MK * normQ 2 u) ∧
        (∀ u z : P → ℝ, normQ 2 u ≤ CJ * (‖K u‖ + normQ q (gaussianLaplacian G Bc σ z u)))) :=
  rfl

@[simp, grind =]
lemma jointCoercivity_iff (G : SimpleGraph P) (Bc σ q : ℝ) (K : (P → ℝ) →ₗ[ℝ] Y)
    (CJ MK : ℝ) :
    JointCoercivity G Bc σ q K CJ MK ↔
      0 < CJ ∧ 0 < MK ∧ (∀ u : P → ℝ, ‖K u‖ ≤ MK * normQ 2 u) ∧
        (∀ u z : P → ℝ, normQ 2 u ≤ CJ * (‖K u‖ + normQ q (gaussianLaplacian G Bc σ z u))) :=
  Iff.rfl

/-- Positivity of the joint coercivity constant $C_J$. -/
lemma JointCoercivity.pos_CJ {G : SimpleGraph P} {Bc σ q : ℝ} {K : (P → ℝ) →ₗ[ℝ] Y}
    {CJ MK : ℝ} (hJ : JointCoercivity G Bc σ q K CJ MK) : 0 < CJ :=
  hJ.1

/-- Positivity of the operator bound constant $M_K$. -/
lemma JointCoercivity.pos_MK {G : SimpleGraph P} {Bc σ q : ℝ} {K : (P → ℝ) →ₗ[ℝ] Y}
    {CJ MK : ℝ} (hJ : JointCoercivity G Bc σ q K CJ MK) : 0 < MK :=
  hJ.2.1

/-- Uniform operator bound $\|K u\|_Y \le M_K \|u\|_2$. -/
lemma JointCoercivity.op_le {G : SimpleGraph P} {Bc σ q : ℝ} {K : (P → ℝ) →ₗ[ℝ] Y}
    {CJ MK : ℝ} (hJ : JointCoercivity G Bc σ q K CJ MK) (u : P → ℝ) :
    ‖K u‖ ≤ MK * normQ 2 u :=
  hJ.2.2.1 u

/-- Uniform joint coercivity bound $\|u\|_2 \le C_J (\|K u\|_Y + \|\Delta_z u\|_q)$. -/
lemma JointCoercivity.coercive {G : SimpleGraph P} {Bc σ q : ℝ} {K : (P → ℝ) →ₗ[ℝ] Y}
    {CJ MK : ℝ} (hJ : JointCoercivity G Bc σ q K CJ MK) (u z : P → ℝ) :
    normQ 2 u ≤ CJ * (‖K u‖ + normQ q (gaussianLaplacian G Bc σ z u)) :=
  hJ.2.2.2 u z

/-- Joint coercivity implies trivial kernel intersection $\ker K \cap \ker \Delta_z = \{0\}$ for
every reference image $z \in \mathbb{R}^P$ when $0 < q$. -/
theorem JointCoercivity.ker_inf_ker_gaussianLaplacian_eq_bot [Nonempty P]
    {G : SimpleGraph P} {Bc σ q : ℝ} {K : (P → ℝ) →ₗ[ℝ] Y} {CJ MK : ℝ}
    (hJ : JointCoercivity G Bc σ q K CJ MK) (hq : 0 < q) (z : P → ℝ) :
    LinearMap.ker K ⊓ LinearMap.ker (gaussianLaplacian G Bc σ z) = ⊥ := by
  rw [eq_bot_iff]; intro u hu
  rw [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_ker] at hu
  have hle := hJ.coercive u z
  rw [hu.1, norm_zero, hu.2, normQ_zero hq, add_zero, mul_zero] at hle
  have h0 : normQ 2 u = 0 := le_antisymm hle (normQ_nonneg 2 u)
  exact (normQ_eq_zero_iff (by norm_num : (0 : ℝ) < 2)).mp h0

/-- Passage from `JointCoercivity` at $q = 2$ to the squared coercivity inequality with constant
$\gamma = (2 C_J^2)^{-1}$. -/
theorem sq_le_of_jointCoercivity_two {G : SimpleGraph P} {Bc σ : ℝ} {K : (P → ℝ) →ₗ[ℝ] Y}
    {CJ MK : ℝ} (hJ : JointCoercivity G Bc σ 2 K CJ MK) (u z : P → ℝ) :
    (2 * CJ ^ 2)⁻¹ * (normQ 2 u) ^ 2 ≤
      ‖K u‖ ^ 2 + (normQ 2 (gaussianLaplacian G Bc σ z u)) ^ 2 := by
  have hCJ : 0 < CJ := hJ.pos_CJ
  have hlin := hJ.coercive u z
  have hsq : (normQ 2 u) ^ 2 ≤
      (CJ * (‖K u‖ + normQ 2 (gaussianLaplacian G Bc σ z u))) ^ 2 :=
    pow_le_pow_left₀ (normQ_nonneg 2 u) hlin 2
  have h2ab : (‖K u‖ + normQ 2 (gaussianLaplacian G Bc σ z u)) ^ 2 ≤
      2 * (‖K u‖ ^ 2 + (normQ 2 (gaussianLaplacian G Bc σ z u)) ^ 2) := by
    nlinarith [sq_nonneg (‖K u‖ - normQ 2 (gaussianLaplacian G Bc σ z u))]
  have hmul : (normQ 2 u) ^ 2 ≤
      (2 * CJ ^ 2) * (‖K u‖ ^ 2 + (normQ 2 (gaussianLaplacian G Bc σ z u)) ^ 2) := by
    calc (normQ 2 u) ^ 2
        ≤ CJ ^ 2 * (‖K u‖ + normQ 2 (gaussianLaplacian G Bc σ z u)) ^ 2 := by
          simpa only [mul_pow] using hsq
      _ ≤ CJ ^ 2 * (2 * (‖K u‖ ^ 2 + (normQ 2 (gaussianLaplacian G Bc σ z u)) ^ 2)) :=
          mul_le_mul_of_nonneg_left h2ab (sq_nonneg CJ)
      _ = (2 * CJ ^ 2) * (‖K u‖ ^ 2 + (normQ 2 (gaussianLaplacian G Bc σ z u)) ^ 2) := by ring
  have hpos : 0 < 2 * CJ ^ 2 := by positivity
  calc (2 * CJ ^ 2)⁻¹ * (normQ 2 u) ^ 2
      ≤ (2 * CJ ^ 2)⁻¹ *
          ((2 * CJ ^ 2) * (‖K u‖ ^ 2 + (normQ 2 (gaussianLaplacian G Bc σ z u)) ^ 2)) :=
        mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hpos.le)
    _ = ‖K u‖ ^ 2 + (normQ 2 (gaussianLaplacian G Bc σ z u)) ^ 2 := by
        rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]

/-- Passage from the squared coercivity inequality at $q = 2$ with constant $\gamma > 0$ to
`JointCoercivity` with $C_J = \gamma^{-1/2}$. -/
theorem jointCoercivity_two_of_sq (G : SimpleGraph P) (Bc σ : ℝ) (K : (P → ℝ) →ₗ[ℝ] Y)
    {MK γ : ℝ} (hMK : 0 < MK) (hop : ∀ u : P → ℝ, ‖K u‖ ≤ MK * normQ 2 u) (hγ : 0 < γ)
    (hsq : ∀ u z : P → ℝ,
      γ * (normQ 2 u) ^ 2 ≤ ‖K u‖ ^ 2 + (normQ 2 (gaussianLaplacian G Bc σ z u)) ^ 2) :
    JointCoercivity G Bc σ 2 K (γ ^ (-(1 / 2 : ℝ))) MK := by
  refine ⟨Real.rpow_pos_of_pos hγ _, hMK, hop, fun u z ↦ ?_⟩
  set b : ℝ := normQ 2 (gaussianLaplacian G Bc σ z u)
  have hb_nn : 0 ≤ b := normQ_nonneg 2 _
  have hsum_sq : γ * (normQ 2 u) ^ 2 ≤ (‖K u‖ + b) ^ 2 := by
    calc γ * (normQ 2 u) ^ 2
        ≤ ‖K u‖ ^ 2 + b ^ 2 := hsq u z
      _ ≤ (‖K u‖ + b) ^ 2 := by nlinarith [norm_nonneg (K u), hb_nn]
  have hpow_inv : (γ ^ (-(1 / 2 : ℝ))) ^ 2 = γ⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hγ.le]
    norm_num [Real.rpow_neg_one]
  have hsq_le : (normQ 2 u) ^ 2 ≤ (γ ^ (-(1 / 2 : ℝ)) * (‖K u‖ + b)) ^ 2 := by
    rw [mul_pow, hpow_inv]
    calc (normQ 2 u) ^ 2 = γ⁻¹ * (γ * (normQ 2 u) ^ 2) := by
          rw [← mul_assoc, inv_mul_cancel₀ hγ.ne', one_mul]
      _ ≤ γ⁻¹ * (‖K u‖ + b) ^ 2 := mul_le_mul_of_nonneg_left hsum_sq (inv_nonneg.mpr hγ.le)
  exact le_of_pow_le_pow_left₀ (by norm_num)
    (mul_nonneg (Real.rpow_nonneg hγ.le _) (add_nonneg (norm_nonneg _) hb_nn)) hsq_le

/-- Equivalence between `JointCoercivity` at $q = 2$ and existence of a squared coercivity
constant $\gamma > 0$. -/
theorem jointCoercivity_two_iff_exists_sq (G : SimpleGraph P) (Bc σ : ℝ)
    (K : (P → ℝ) →ₗ[ℝ] Y) {MK : ℝ} (hMK : 0 < MK)
    (hop : ∀ u : P → ℝ, ‖K u‖ ≤ MK * normQ 2 u) :
    (∃ CJ : ℝ, JointCoercivity G Bc σ 2 K CJ MK) ↔
      ∃ γ : ℝ, 0 < γ ∧ ∀ u z : P → ℝ,
        γ * (normQ 2 u) ^ 2 ≤ ‖K u‖ ^ 2 + (normQ 2 (gaussianLaplacian G Bc σ z u)) ^ 2 := by
  constructor
  · rintro ⟨CJ, hJ⟩
    exact ⟨(2 * CJ ^ 2)⁻¹, inv_pos.mpr (by positivity [hJ.pos_CJ]),
      sq_le_of_jointCoercivity_two hJ⟩
  · rintro ⟨γ, hγ, hsq⟩
    exact ⟨γ ^ (-(1 / 2 : ℝ)), jointCoercivity_two_of_sq G Bc σ K hMK hop hγ hsq⟩

end JointCoercivity

/-! ### 2. Regularizing and Graph-Minimizing Solutions -/

section SublevelCompactness

/-- Attainment of a continuous functional with bounded sublevel sets on a closed subset of
$P \to \mathbb{R}$. -/
theorem exists_isMinOn_of_sublevel_bounded {P : Type*} [Fintype P] [Nonempty P]
    {S : Set (P → ℝ)} (hS : IsClosed S) {f : (P → ℝ) → ℝ} (hf : Continuous f)
    {x₀ : P → ℝ} (hx₀ : x₀ ∈ S) {R : ℝ} (hR : ∀ x ∈ S, f x ≤ f x₀ → normQ 2 x ≤ R) :
    ∃ u ∈ S, IsMinOn f S u := by
  let C : Set (P → ℝ) := S ∩ {x | f x ≤ f x₀}
  have hC_closed : IsClosed C := hS.inter (isClosed_le hf continuous_const)
  have hC_sub : C ⊆ Metric.closedBall (0 : P → ℝ) ((Fintype.card P : ℝ) ^ (1 / 2 : ℝ) * R) := by
    intro x hx
    rw [mem_closedBall_zero_iff, ← normInfty_eq_norm]
    exact (normInfty_le_card_rpow_mul_normQ (by norm_num : (0 : ℝ) < 2) x).trans
      (mul_le_mul_of_nonneg_left (hR x hx.1 hx.2) (by positivity))
  have hC_cpt : IsCompact C := (isCompact_closedBall _ _).of_isClosed_subset hC_closed hC_sub
  obtain ⟨u, huC, hu_min⟩ := hC_cpt.exists_isMinOn ⟨x₀, hx₀, show f x₀ ≤ f x₀ from le_rfl⟩
    hf.continuousOn
  refine ⟨u, huC.1, fun s hs ↦ ?_⟩
  by_cases hsC : f s ≤ f x₀
  · exact hu_min ⟨hs, hsC⟩
  · exact huC.2.trans (lt_of_not_ge hsC).le

end SublevelCompactness

section GraphMinSolutions

variable {P Y : Type*} [Fintype P]

/-- Predicate that $x^\star \in \mathcal{S}(y)$ is an $\mathcal{R}_z^q$-minimizing solution. -/
def IsRegMinSolution [AddCommMonoid Y] [Module ℝ Y] (G : SimpleGraph P) (Bc σ q : ℝ)
    (K : (P → ℝ) →ₗ[ℝ] Y) (y : Y) (z xStar : P → ℝ) : Prop :=
  xStar ∈ solSet K y ∧ IsMinOn (graphReg G Bc σ q z) (solSet K y) xStar

/-- Definitional expansion of `IsRegMinSolution`. -/
lemma isRegMinSolution_def [AddCommMonoid Y] [Module ℝ Y] (G : SimpleGraph P) (Bc σ q : ℝ)
    (K : (P → ℝ) →ₗ[ℝ] Y) (y : Y) (z xStar : P → ℝ) :
    IsRegMinSolution G Bc σ q K y z xStar =
      (xStar ∈ solSet K y ∧ IsMinOn (graphReg G Bc σ q z) (solSet K y) xStar) := rfl

@[simp, grind =]
lemma isRegMinSolution_iff [AddCommMonoid Y] [Module ℝ Y] (G : SimpleGraph P) (Bc σ q : ℝ)
    (K : (P → ℝ) →ₗ[ℝ] Y) (y : Y) (z xStar : P → ℝ) :
    IsRegMinSolution G Bc σ q K y z xStar ↔
      xStar ∈ solSet K y ∧ ∀ s ∈ solSet K y, graphReg G Bc σ q z xStar ≤ graphReg G Bc σ q z s :=
  Iff.rfl

/-- Characterization of $\mathcal{R}_z^q$-minimizing solutions via `sInf` when $0 \le q$. -/
theorem isRegMinSolution_iff_sInf [AddCommMonoid Y] [Module ℝ Y]
    (G : SimpleGraph P) (Bc σ : ℝ) {q : ℝ} (hq : 0 ≤ q) (K : (P → ℝ) →ₗ[ℝ] Y)
    (y : Y) (z xStar : P → ℝ) :
    IsRegMinSolution G Bc σ q K y z xStar ↔
      xStar ∈ solSet K y ∧
        graphReg G Bc σ q z xStar = sInf (graphReg G Bc σ q z '' solSet K y) := by
  have hbdd : BddBelow (graphReg G Bc σ q z '' solSet K y) :=
    ⟨0, by rintro _ ⟨s, _, rfl⟩; exact graphReg_nonneg G Bc σ hq z s⟩
  constructor
  · rintro ⟨hx, hmin⟩
    refine ⟨hx, le_antisymm ?_ (csInf_le hbdd ⟨xStar, hx, rfl⟩)⟩
    refine le_csInf ⟨graphReg G Bc σ q z xStar, xStar, hx, rfl⟩ ?_
    rintro _ ⟨s, hs, rfl⟩
    exact hmin hs
  · rintro ⟨hx, heq⟩
    exact ⟨hx, fun s hs ↦ heq ▸ csInf_le hbdd ⟨s, hs, rfl⟩⟩

/-- Set of graph-minimizing solutions:
$\mathcal{S}_{\mathrm{gm}}(y) =
\bigcup_{z \in \mathcal{S}(y)} \mathrm{argmin}_{s \in \mathcal{S}(y)} \mathcal{R}_z^q(s)$. -/
def graphMinSolutions [AddCommMonoid Y] [Module ℝ Y] (G : SimpleGraph P) (Bc σ q : ℝ)
    (K : (P → ℝ) →ₗ[ℝ] Y) (y : Y) : Set (P → ℝ) :=
  {u | ∃ z ∈ solSet K y, IsRegMinSolution G Bc σ q K y z u}

/-- Definitional expansion of `graphMinSolutions`. -/
lemma graphMinSolutions_def [AddCommMonoid Y] [Module ℝ Y] (G : SimpleGraph P) (Bc σ q : ℝ)
    (K : (P → ℝ) →ₗ[ℝ] Y) (y : Y) :
    graphMinSolutions G Bc σ q K y =
      {u | ∃ z ∈ solSet K y, IsRegMinSolution G Bc σ q K y z u} := rfl

@[simp, grind =]
lemma mem_graphMinSolutions_iff [AddCommMonoid Y] [Module ℝ Y] (G : SimpleGraph P) (Bc σ q : ℝ)
    (K : (P → ℝ) →ₗ[ℝ] Y) (y : Y) (u : P → ℝ) :
    u ∈ graphMinSolutions G Bc σ q K y ↔
      ∃ z ∈ solSet K y, IsRegMinSolution G Bc σ q K y z u := Iff.rfl

/-- Inclusion $\mathcal{S}_{\mathrm{gm}}(y) \subseteq \mathcal{S}(y)$. -/
lemma graphMinSolutions_subset_solSet [AddCommMonoid Y] [Module ℝ Y]
    (G : SimpleGraph P) (Bc σ q : ℝ) (K : (P → ℝ) →ₗ[ℝ] Y) (y : Y) :
    graphMinSolutions G Bc σ q K y ⊆ solSet K y := by
  rintro u ⟨_, _, hu, _⟩
  exact hu

/-- Nonemptiness of $\mathcal{S}_{\mathrm{gm}}(y)$ under consistency and joint coercivity. -/
theorem graphMinSolutions_nonempty [Nonempty P] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {G : SimpleGraph P} {Bc σ q : ℝ} {K : (P → ℝ) →ₗ[ℝ] Y} {y : Y} {Mgt CJ MK : ℝ}
    (hcon : IsConsistent K y Mgt) (hJ : JointCoercivity G Bc σ q K CJ MK) (hq : 0 < q) :
    (graphMinSolutions G Bc σ q K y).Nonempty := by
  obtain ⟨z, hz⟩ := solSet_nonempty_of_isConsistent hcon
  let M : ℝ := graphReg G Bc σ q z z
  have hR : ∀ u ∈ solSet K y, graphReg G Bc σ q z u ≤ M →
      normQ 2 u ≤ CJ * (‖y‖ + (q * M) ^ (1 / q)) := by
    intro u hu hle
    have hpow : (normQ q (gaussianLaplacian G Bc σ z u)) ^ q ≤ q * M := by
      rw [graphReg_apply] at hle
      calc (normQ q (gaussianLaplacian G Bc σ z u)) ^ q
          = q * ((1 / q) * (normQ q (gaussianLaplacian G Bc σ z u)) ^ q) := by
            field_simp [hq.ne']
        _ ≤ q * M := mul_le_mul_of_nonneg_left hle hq.le
    have hnormLap : normQ q (gaussianLaplacian G Bc σ z u) ≤ (q * M) ^ (1 / q) := by
      have hnn := normQ_nonneg q (gaussianLaplacian G Bc σ z u)
      calc normQ q (gaussianLaplacian G Bc σ z u)
          = ((normQ q (gaussianLaplacian G Bc σ z u)) ^ q) ^ (1 / q) := by
            rw [← Real.rpow_mul hnn, mul_one_div_cancel hq.ne', Real.rpow_one]
        _ ≤ (q * M) ^ (1 / q) := Real.rpow_le_rpow (Real.rpow_nonneg hnn q) hpow (by positivity)
    have hKu : ‖K u‖ = ‖y‖ := by rw [(mem_solSet_iff K y u).mp hu]
    calc normQ 2 u
        ≤ CJ * (‖K u‖ + normQ q (gaussianLaplacian G Bc σ z u)) := hJ.coercive u z
      _ ≤ CJ * (‖y‖ + (q * M) ^ (1 / q)) := by
          rw [hKu]
          exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hnormLap) hJ.pos_CJ.le
  obtain ⟨u, hu_sol, hu_min⟩ := exists_isMinOn_of_sublevel_bounded
    (isClosed_solSet K y) (continuous_graphReg G Bc σ hq z) hz hR
  exact ⟨u, z, hz, hu_sol, hu_min⟩

/-- When $K$ is injective and $x_{\mathrm{gt}} \in \mathcal{S}(y)$, the graph-minimizing
solution set reduces to the singleton $\{x_{\mathrm{gt}}\}$. -/
theorem graphMinSolutions_eq_singleton_of_injective [AddCommMonoid Y] [Module ℝ Y]
    (G : SimpleGraph P) (Bc σ q : ℝ) {K : (P → ℝ) →ₗ[ℝ] Y} {y : Y}
    (hinj : Function.Injective K) {xgt : P → ℝ} (hxgt : xgt ∈ solSet K y) :
    graphMinSolutions G Bc σ q K y = {xgt} := by
  ext u
  rw [mem_graphMinSolutions_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, _, hu, _⟩
    exact hinj ((mem_solSet_iff K y u).mp hu |>.trans ((mem_solSet_iff K y xgt).mp hxgt).symm)
  · intro h; subst h
    refine ⟨u, hxgt, (isRegMinSolution_iff G Bc σ q K y u u).mpr ⟨hxgt, fun s hs ↦ ?_⟩⟩
    have hseq : s = u :=
      hinj ((mem_solSet_iff K y s).mp hs |>.trans ((mem_solSet_iff K y u).mp hxgt).symm)
    rw [hseq]

end GraphMinSolutions

end Papers.arxiv_2607_17313

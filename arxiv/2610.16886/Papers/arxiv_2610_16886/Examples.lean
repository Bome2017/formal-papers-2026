module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ezra Greenberg, Nicolas Loizou,
   "Extragradient and Past Extragradient Methods for $(L_0,L_1)$-Lipschitz Variational
   Inequalities", arXiv:2610.16886, https://arxiv.org/abs/2610.16886v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2610_16886.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Concrete Variational Inequality Models and Benchmark Instantiations

Concrete monotone and strongly monotone $\alpha$-symmetric $(L_0, L_1)$-Lipschitz variational
inequality models and benchmark problem instances under standard Lean axioms:

1. **Traffic equilibrium & BPR congestion model**: feasible path-arc flow polytopes
   `trafficFlowSet`, general Bureau of Public Roads operators `bprOperator` on `nonnegOrthant`,
   and the 8-edge, 5-path directed network from Figure 5 (`fig5TrafficSet`, `fig5BprOperator`).
2. **Strongly monotone planar disk problem**: coordinatewise quadratic map `quadOperator` on
   `quadDiskSet c r` with closed-form boundary equilibrium `quadDiskSol c r` and $(1/2, 1/4)$
   instantiation.
3. **Quartic min-max saddle-point problem**: coupled cubic-bilinear operator `quarticMinMaxOp B`
   and skew-symmetric block `skewBlockOp B` on the $L^2$ product space in dimension $d$, plus
   all-ones ball benchmarks in dimension $d = 50$ at radii $r = \sqrt{50}$ and $r = 3$.

## Main declarations

- **Traffic equilibrium & BPR model**: `nonnegOrthant`, `trafficFlowSet`, `convex_trafficFlowSet`,
  `trafficFlowSet_subset_nonnegOrthant`, `isCompact_trafficFlowSet`, `bprOperator`, `bprL1`,
  `isMonotoneOperatorOn_bprOperator`, `bprOperator_ne_zero`, `isL0L1LipschitzOn_bprOperator`,
  `lipschitzOnWith_bprOperator_box`, `fig5Incidence`, `fig5PathDemand`, `fig5Demand`,
  `fig5FreeTime`, `fig5Capacity`, `fig5TrafficSet`, `fig5BprOperator`, `nonempty_fig5TrafficSet`,
  `isCompact_fig5TrafficSet`, `convex_fig5TrafficSet`, `isMonotoneOperatorOn_fig5BprOperator`,
  `isL0L1LipschitzOn_fig5BprOperator`, `lipschitzOnWith_fig5BprOperator`,
  `fig5BprOperator_ne_zero`, `exists_isVariationalInequalitySol_fig5`.
- **Planar quadratic disk problem**: `quadDiskSet`, `quadOperator`, `quadDiskSol`,
  `nonempty_quadDiskSet`, `isComplete_quadDiskSet`, `convex_quadDiskSet`,
  `isStronglyMonotoneOperatorOn_quadOperator`, `lipschitzOnWith_quadOperator`,
  `not_lipschitzWith_quadOperator`, `isL0L1LipschitzOn_univ_quadOperator`,
  `isL0L1LipschitzOn_quadOperator`, `isVariationalInequalitySol_quadDisk_iff`,
  `isStronglyMonotoneOperatorOn_quadOperator_benchmark`,
  `lipschitzOnWith_quadOperator_benchmark`, `isVariationalInequalitySol_quadDisk_benchmark_iff`.
- **Quartic min-max problem**: `skewBlockOp`, `norm_skewBlockOp`, `quarticMinMaxOp`,
  `isL0L1LipschitzOn_univ_quarticMinMaxOp`, `isL0L1LipschitzOn_quarticMinMaxOp`,
  `isStronglyMonotoneOperatorOn_quarticMinMaxOp`, `isMonotoneOperatorOn_univ_quarticMinMaxOp`,
  `onesVec`, `quarticBallProd`, `zero_mem_quarticBallProd_fifty`,
  `isMonotoneOperatorOn_quarticBallProd_fifty`,
  `not_isStronglyMonotoneOperatorOn_quarticBallProd_fifty`,
  `isStronglyMonotoneOperatorOn_quarticBallProd_fifty_three`,
  `isStronglyMonotoneOperatorOn_quarticBallProd_fifty_three_numeric`,
  `existsUnique_isVariationalInequalitySol_quarticBallProd_fifty_three`.

## Source correspondence

Formalizes `arXiv:2610.16886v1` (`main.tex`):
- Section 4 (`\label{sec: Numerical Experiments}`, `main.tex:688`) and Appendix E.2
  (`\label{app:traffic}`, `\eqref{eqn: bpr app}`, Figure 5 `\label{fig:traffic_network_1}`,
  `main.tex:1925-2012`).
- Section 4 (`main.tex:693`) and Appendix E.3 (`main.tex:2014-2033`, Figure 6
  `\label{fig: solution_geo}`).
- Section 4 (`\eqref{eq:min_max_cubic_Rd}`, `main.tex:697-705`) and Appendix E.4
  (`\label{app:minimax}`, `main.tex:2035-2065`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_16886

open GameTheory MonotoneOperator Finset Set
open scoped Matrix NNReal RealInnerProductSpace Topology

private lemma le_of_sq_le_sq {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b :=
  nonneg_le_nonneg_of_sq_le_sq hb (by nlinarith)

private lemma bddAbove_rpow_segment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} (hF : Continuous F) {α : ℝ} (hα : 0 ≤ α) (x y : E) :
    BddAbove ((fun u ↦ ‖F u‖ ^ α) '' segment ℝ x y) := by
  have hseg : IsCompact (segment ℝ x y) := by
    rw [segment_eq_image]; exact isCompact_Icc.image (by fun_prop)
  exact (hseg.image (hF.norm.rpow_const fun _ ↦ Or.inr hα)).bddAbove

/-! ### 1. Traffic Equilibrium Problem and BPR Cost Operator -/

section TrafficEquilibrium

/-- The nonnegative orthant $\{x \in \mathbb{R}^m : \forall i, x_i \ge 0\}$ in
`EuclideanSpace ℝ (Fin m)`. -/
def nonnegOrthant (m : ℕ) : Set (EuclideanSpace ℝ (Fin m)) :=
  {x : EuclideanSpace ℝ (Fin m) | ∀ i, 0 ≤ x i}

theorem nonnegOrthant_def (m : ℕ) :
    nonnegOrthant m = {x : EuclideanSpace ℝ (Fin m) | ∀ i, 0 ≤ x i} := by rfl

@[simp, grind =]
theorem mem_nonnegOrthant_iff {m : ℕ} {x : EuclideanSpace ℝ (Fin m)} :
    x ∈ nonnegOrthant m ↔ ∀ i, 0 ≤ x i := by rfl

/-- Convexity of `nonnegOrthant m`. -/
theorem convex_nonnegOrthant (m : ℕ) : Convex ℝ (nonnegOrthant m) := fun _ hx _ hy _ _ ha hb _ i ↦
  add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))

/-- Edge-load feasible set $\{x \in \mathbb{R}^m : \exists f \ge 0,\; P^\top f = d \wedge x = A f\}$
of a traffic equilibrium network with arc-chain incidence matrix `A`, path-demand matrix `P`, and
origin-destination demand vector `d`. -/
def trafficFlowSet {m p n : ℕ} (A : Matrix (Fin m) (Fin p) ℝ)
    (P : Matrix (Fin p) (Fin n) ℝ) (d : Fin n → ℝ) : Set (EuclideanSpace ℝ (Fin m)) :=
  {x | ∃ f : Fin p → ℝ, (∀ j, 0 ≤ f j) ∧ Pᵀ.mulVec f = d ∧ ∀ i, x i = (A.mulVec f) i}

theorem trafficFlowSet_def {m p n : ℕ} (A : Matrix (Fin m) (Fin p) ℝ)
    (P : Matrix (Fin p) (Fin n) ℝ) (d : Fin n → ℝ) :
    trafficFlowSet A P d = {x | ∃ f : Fin p → ℝ,
      (∀ j, 0 ≤ f j) ∧ Pᵀ.mulVec f = d ∧ ∀ i, x i = (A.mulVec f) i} := by rfl

@[simp, grind =]
theorem mem_trafficFlowSet_iff {m p n : ℕ} {A : Matrix (Fin m) (Fin p) ℝ}
    {P : Matrix (Fin p) (Fin n) ℝ} {d : Fin n → ℝ} {x : EuclideanSpace ℝ (Fin m)} :
    x ∈ trafficFlowSet A P d ↔
      ∃ f : Fin p → ℝ, (∀ j, 0 ≤ f j) ∧ Pᵀ.mulVec f = d ∧ ∀ i, x i = (A.mulVec f) i := by rfl

/-- Convexity of the feasible edge-load set `trafficFlowSet A P d`. -/
theorem convex_trafficFlowSet {m p n : ℕ} (A : Matrix (Fin m) (Fin p) ℝ)
    (P : Matrix (Fin p) (Fin n) ℝ) (d : Fin n → ℝ) : Convex ℝ (trafficFlowSet A P d) := by
  rintro x ⟨fx, hfx, hPx, hAx⟩ y ⟨fy, hfy, hPy, hAy⟩ a b ha hb hab
  refine ⟨a • fx + b • fy, fun j ↦ add_nonneg (mul_nonneg ha (hfx j)) (mul_nonneg hb (hfy j)),
    ?_, fun i ↦ by simp [Matrix.mulVec_add, Matrix.mulVec_smul, hAx i, hAy i]⟩
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hPx, hPy, ← add_smul, hab,
    one_smul]

/-- Nonnegative arc-chain incidence entries ensure `trafficFlowSet A P d ⊆ nonnegOrthant m`. -/
theorem trafficFlowSet_subset_nonnegOrthant {m p n : ℕ} {A : Matrix (Fin m) (Fin p) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (P : Matrix (Fin p) (Fin n) ℝ) (d : Fin n → ℝ) :
    trafficFlowSet A P d ⊆ nonnegOrthant m := by
  rintro x ⟨f, hf, -, hAx⟩ i
  rw [hAx i, Matrix.mulVec, dotProduct]
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hA i j) (hf j)

private lemma continuous_mulVec_matrix {q r : ℕ} (M : Matrix (Fin q) (Fin r) ℝ) :
    Continuous fun f : Fin r → ℝ ↦ M.mulVec f :=
  continuous_pi fun i ↦ by simp only [Matrix.mulVec, dotProduct]; fun_prop

/-- Compactness of `trafficFlowSet A P d` whenever `P` has nonnegative entries and every path
serves at least one origin-destination pair with strictly positive incidence. -/
theorem isCompact_trafficFlowSet {m p n : ℕ} (A : Matrix (Fin m) (Fin p) ℝ)
    {P : Matrix (Fin p) (Fin n) ℝ} (hP_nn : ∀ j k, 0 ≤ P j k)
    (hP_pos : ∀ j, ∃ k, 0 < P j k) (d : Fin n → ℝ) :
    IsCompact (trafficFlowSet A P d) := by
  classical
  let kOf : Fin p → Fin n := fun j ↦ (hP_pos j).choose
  have hkOf : ∀ j, 0 < P j (kOf j) := fun j ↦ (hP_pos j).choose_spec
  let S : Set (Fin p → ℝ) := {f | (∀ j, 0 ≤ f j) ∧ Pᵀ.mulVec f = d}
  have hS_closed : IsClosed S := by
    have h1 : IsClosed {f : Fin p → ℝ | ∀ j, 0 ≤ f j} := by
      rw [show {f : Fin p → ℝ | ∀ j, 0 ≤ f j} = ⋂ j, {f | 0 ≤ f j} by ext; simp]
      exact isClosed_iInter fun j ↦ isClosed_le continuous_const (continuous_apply j)
    exact h1.inter (isClosed_eq (continuous_mulVec_matrix Pᵀ) continuous_const)
  have hS_sub : S ⊆ Set.pi Set.univ fun j ↦ Set.Icc 0 (max 0 (d (kOf j) / P j (kOf j))) := by
    rintro f ⟨hf_nn, hPf⟩ j -
    refine ⟨hf_nn j, (le_div_iff₀ (hkOf j)).mpr ?_ |>.trans (le_max_right _ _)⟩
    rw [mul_comm, ← congrFun hPf (kOf j)]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    exact Finset.single_le_sum (fun j' _ ↦ mul_nonneg (hP_nn j' (kOf j)) (hf_nn j')) (mem_univ j)
  let φ : (Fin p → ℝ) → EuclideanSpace ℝ (Fin m) :=
    fun f ↦ (EuclideanSpace.equiv (Fin m) ℝ).symm (A.mulVec f)
  have himg : φ '' S = trafficFlowSet A P d := by
    ext x; simp only [Set.mem_image, S, Set.mem_ofPred_eq, mem_trafficFlowSet_iff, φ]
    exact ⟨fun ⟨f, ⟨hf1, hf2⟩, hfx⟩ ↦ ⟨f, hf1, hf2, fun i ↦ by rw [← hfx]; rfl⟩,
      fun ⟨f, hf1, hf2, hfx⟩ ↦ ⟨f, ⟨hf1, hf2⟩, by ext i; exact (hfx i).symm⟩⟩
  rw [← himg]
  exact ((isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hS_closed hS_sub).image
    ((EuclideanSpace.equiv (Fin m) ℝ).symm.continuous.comp (continuous_mulVec_matrix A))

/-- Bureau of Public Roads (BPR) edge-congestion cost operator
$F_i(x) = t_i (1 + a (x_i / c_i)^\beta)$ on `EuclideanSpace ℝ (Fin m)`. -/
noncomputable def bprOperator {m : ℕ} (t c : Fin m → ℝ) (a β : ℝ)
    (x : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i ↦ t i * (1 + a * (x i / c i) ^ β)

theorem bprOperator_def {m : ℕ} (t c : Fin m → ℝ) (a β : ℝ) :
    bprOperator t c a β =
      fun x ↦ WithLp.toLp 2 fun i ↦ t i * (1 + a * (x i / c i) ^ β) := by rfl

@[simp, grind =]
theorem bprOperator_apply {m : ℕ} (t c : Fin m → ℝ) (a β : ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    bprOperator t c a β x i = t i * (1 + a * (x i / c i) ^ β) := by rfl

/-- Theoretical $L_1$ constant $\beta a^{1/\beta} \max_i (t_i^{1/\beta} / c_i)$ for the BPR
operator on a nonempty edge set `Fin m`. -/
noncomputable def bprL1 {m : ℕ} [NeZero m] (t c : Fin m → ℝ) (a β : ℝ) : ℝ :=
  β * a ^ (1 / β) * Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (t i) ^ (1 / β) / c i)

theorem bprL1_def {m : ℕ} [NeZero m] (t c : Fin m → ℝ) (a β : ℝ) :
    bprL1 t c a β =
      β * a ^ (1 / β) *
        Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (t i) ^ (1 / β) / c i) := by rfl

private lemma bprL1_nonneg {m : ℕ} [NeZero m] {t c : Fin m → ℝ} {a β : ℝ}
    (ht : ∀ i, 0 < t i) (hc : ∀ i, 0 < c i) (ha : 0 < a) (hβ : 0 < β) :
    0 ≤ bprL1 t c a β := by
  rw [bprL1_def]
  have hi0 : 0 ≤ (t (0 : Fin m)) ^ (1 / β) / c (0 : Fin m) :=
    div_nonneg (Real.rpow_nonneg (ht 0).le _) (hc 0).le
  exact mul_nonneg (mul_nonneg hβ.le (Real.rpow_nonneg ha.le _))
    (hi0.trans (Finset.le_sup' (fun j ↦ (t j) ^ (1 / β) / c j) (mem_univ (0 : Fin m))))

private lemma continuous_bprOperator {m : ℕ} (t c : Fin m → ℝ) (a : ℝ) {β : ℝ} (hβ : 0 ≤ β) :
    Continuous (bprOperator t c a β) := by
  refine (EuclideanSpace.equiv (Fin m) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
  have hci : Continuous fun x : EuclideanSpace ℝ (Fin m) ↦ x i / c i :=
    (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i).div_const (c i)
  exact continuous_const.mul (continuous_const.add
    (continuous_const.mul (hci.rpow_const fun _ ↦ Or.inr hβ)))

/-- Monotonicity of `bprOperator` on `nonnegOrthant m` for positive parameters and $\beta > 1$. -/
theorem isMonotoneOperatorOn_bprOperator {m : ℕ} {t c : Fin m → ℝ} {a β : ℝ}
    (ht : ∀ i, 0 < t i) (hc : ∀ i, 0 < c i) (ha : 0 < a) (hβ : 1 < β) :
    IsMonotoneOperatorOn (nonnegOrthant m) (bprOperator t c a β) := by
  rw [isMonotoneOperatorOn_iff]
  intro x hx y hy
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, PiLp.sub_apply,
    bprOperator_apply]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have hmono : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v →
      t i * (1 + a * (u / c i) ^ β) ≤ t i * (1 + a * (v / c i) ^ β) := fun {u v} hu huv ↦
    mul_le_mul_of_nonneg_left (by
      have hp := Real.rpow_le_rpow (div_nonneg hu (hc i).le)
        (div_le_div_of_nonneg_right huv (hc i).le) (by linarith : 0 ≤ β)
      nlinarith) (ht i).le
  rcases le_total (x i) (y i) with hxy | hyx
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hxy) (sub_nonpos.mpr (hmono (hx i) hxy))
  · exact mul_nonneg (sub_nonneg.mpr hyx) (sub_nonneg.mpr (hmono (hy i) hyx))

/-- Strict nonvanishing `bprOperator t c a β x ≠ 0` on `nonnegOrthant m` when `m > 0`. -/
theorem bprOperator_ne_zero {m : ℕ} [NeZero m] {t c : Fin m → ℝ} {a β : ℝ}
    (ht : ∀ i, 0 < t i) (hc : ∀ i, 0 < c i) (ha : 0 < a) :
    ∀ x ∈ nonnegOrthant m, bprOperator t c a β x ≠ 0 := by
  intro x hx hzero
  have h0 : bprOperator t c a β x 0 = 0 := by rw [hzero]; rfl
  rw [bprOperator_apply] at h0
  have hpow : 0 ≤ (x 0 / c 0) ^ β := Real.rpow_nonneg (div_nonneg (hx 0) (hc 0).le) β
  linarith [mul_pos (ht 0) (show 0 < 1 + a * (x 0 / c 0) ^ β by nlinarith)]

private lemma bpr_coord_deriv_bound {m : ℕ} [NeZero m] {t c : Fin m → ℝ} {a β : ℝ}
    (ht : ∀ i, 0 < t i) (hc : ∀ i, 0 < c i) (ha : 0 < a) (hβ : 1 < β)
    {z : EuclideanSpace ℝ (Fin m)} (hz : z ∈ nonnegOrthant m) (i : Fin m) :
    t i * (a * (β * (z i / c i) ^ (β - 1) * (1 / c i))) ≤
      bprL1 t c a β * ‖bprOperator t c a β z‖ ^ ((β - 1) / β) := by
  let α := (β - 1) / β
  have hβ_pos : 0 < β := by linarith
  have hα_pos : 0 < α := div_pos (by linarith) hβ_pos
  have h1α : 1 / β + α = 1 := by simp only [α]; field_simp [hβ_pos.ne']; ring
  let w := z i / c i
  have hw : 0 ≤ w := div_nonneg (hz i) (hc i).le
  have ha_s : a = a ^ (1 / β) * a ^ α := by rw [← Real.rpow_add ha, h1α, Real.rpow_one]
  have ht_s : t i = (t i) ^ (1 / β) * (t i) ^ α := by
    rw [← Real.rpow_add (ht i), h1α, Real.rpow_one]
  have hw_p : (w ^ β) ^ α = w ^ (β - 1) := by
    rw [← Real.rpow_mul hw, show β * α = β - 1 by simp only [α]; field_simp [hβ_pos.ne']]
  have hlhs : t i * (a * (β * w ^ (β - 1) * (1 / c i))) =
      (β * a ^ (1 / β) * ((t i) ^ (1 / β) / c i)) * (t i * (a * w ^ β)) ^ α := by
    rw [Real.mul_rpow (ht i).le (mul_nonneg ha.le (Real.rpow_nonneg hw β)),
      Real.mul_rpow ha.le (Real.rpow_nonneg hw β), hw_p]
    conv_lhs => rw [ht_s, ha_s]
    ring
  have hFi : t i * (a * w ^ β) ≤ ‖bprOperator t c a β z‖ := by
    have hsq : ‖bprOperator t c a β z i‖ ^ 2 ≤ ‖bprOperator t c a β z‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      exact single_le_sum (fun j _ ↦ sq_nonneg ‖bprOperator t c a β z j‖) (mem_univ i)
    have hle : t i * (a * w ^ β) ≤ bprOperator t c a β z i := by
      rw [bprOperator_apply]; linarith [ht i]
    exact hle.trans ((le_abs_self _).trans (le_of_sq_le_sq (norm_nonneg _) hsq))
  have hpow := Real.rpow_le_rpow (mul_nonneg (ht i).le (mul_nonneg ha.le (Real.rpow_nonneg hw β)))
    hFi hα_pos.le
  have hcoef : β * a ^ (1 / β) * ((t i) ^ (1 / β) / c i) ≤ bprL1 t c a β := by
    rw [bprL1_def]
    exact mul_le_mul_of_nonneg_left
      (Finset.le_sup' (fun j ↦ (t j) ^ (1 / β) / c j) (mem_univ i)) (by positivity)
  rw [hlhs]
  exact mul_le_mul hcoef hpow
    (Real.rpow_nonneg (mul_nonneg (ht i).le (mul_nonneg ha.le (Real.rpow_nonneg hw β))) α)
    (bprL1_nonneg ht hc ha hβ_pos)

private lemma bpr_coord_sub_le_of_deriv_bound {m : ℕ} {t c : Fin m → ℝ} {a β : ℝ}
    (ht : ∀ i, 0 < t i) (hc : ∀ i, 0 < c i) (ha : 0 < a) (hβ : 1 < β)
    {x y : EuclideanSpace ℝ (Fin m)} {K : ℝ} (hK : 0 ≤ K)
    (hbd : ∀ z ∈ segment ℝ x y, ∀ i : Fin m,
      t i * (a * (β * (z i / c i) ^ (β - 1) * (1 / c i))) ≤ K)
    (hseg_nn : ∀ z ∈ segment ℝ x y, z ∈ nonnegOrthant m) :
    ‖bprOperator t c a β x - bprOperator t c a β y‖ ≤ K * ‖x - y‖ := by
  have hcoord : ∀ i : Fin m,
      ‖bprOperator t c a β x i - bprOperator t c a β y i‖ ≤ K * ‖x i - y i‖ := by
    intro i
    let γ : ℝ → EuclideanSpace ℝ (Fin m) := fun s ↦ (1 - s) • y + s • x
    have hγ_seg : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ s ∈ segment ℝ x y := fun s hs ↦ by
      rw [segment_symm ℝ x y, segment_eq_image]; exact ⟨s, hs, rfl⟩
    let φ : ℝ → ℝ := fun s ↦ bprOperator t c a β (γ s) i
    have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt φ
        (t i * (a * (β * ((γ s) i / c i) ^ (β - 1) * (1 / c i))) * (x i - y i))
        (Set.Icc 0 1) s := by
      intro s _
      have hd_aff : HasDerivAt (fun r : ℝ ↦ (1 - r) * y i + r * x i) (x i - y i) s := by
        convert (((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).mul_const (y i)).add
            ((hasDerivAt_id s).mul_const (x i)) using 1
        · ext r; simp
        · ring
      have hd_div : HasDerivAt (fun u : ℝ ↦ u / c i) (1 / c i) ((γ s) i) := by
        simpa [one_div] using (hasDerivAt_id ((γ s) i)).div_const (c i)
      have hd_pow := (Real.hasDerivAt_rpow_const (p := β) (Or.inr hβ.le)).comp ((γ s) i) hd_div
      have hd_out : HasDerivAt (fun u : ℝ ↦ t i * (1 + a * (u / c i) ^ β))
          (t i * (a * (β * ((γ s) i / c i) ^ (β - 1) * (1 / c i)))) ((γ s) i) := by
        simpa using ((hasDerivAt_const ((γ s) i) (1 : ℝ)).add (hd_pow.const_mul a)).const_mul (t i)
      have hφ_eq : φ = (fun u : ℝ ↦ t i * (1 + a * (u / c i) ^ β)) ∘
          (fun r : ℝ ↦ (1 - r) * y i + r * x i) := by ext r; simp [φ, γ]
      rw [hφ_eq]; exact (hd_out.comp s hd_aff).hasDerivWithinAt
    have hnorm_bd : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        ‖t i * (a * (β * ((γ s) i / c i) ^ (β - 1) * (1 / c i))) * (x i - y i)‖ ≤
          K * ‖x i - y i‖ := fun s hs ↦ by
      have hpos_d : 0 ≤ t i * (a * (β * ((γ s) i / c i) ^ (β - 1) * (1 / c i))) :=
        mul_nonneg (ht i).le (mul_nonneg ha.le (mul_nonneg (mul_nonneg (by linarith)
          (Real.rpow_nonneg (div_nonneg (hseg_nn _ (hγ_seg s hs) i) (hc i).le) _))
          (one_div_nonneg.mpr (hc i).le)))
      rw [norm_mul, Real.norm_of_nonneg hpos_d]
      exact mul_le_mul_of_nonneg_right (hbd (γ s) (hγ_seg s hs) i) (norm_nonneg _)
    have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv
      hnorm_bd (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    have h0 : φ 0 = bprOperator t c a β y i := by simp [φ, γ]
    have h1 : φ 1 = bprOperator t c a β x i := by simp [φ, γ]
    rw [h1, h0] at hmvt; simpa using hmvt
  refine le_of_sq_le_sq (mul_nonneg hK (norm_nonneg _)) ?_
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ by
    simpa [PiLp.sub_apply, mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (hcoord i) 2

/-- Generalized $((\beta - 1)/\beta)$-symmetric $(0, L_1)$-Lipschitz continuity of the BPR cost
operator on `nonnegOrthant m`, with $L_1 = \beta a^{1/\beta} \max_i (t_i^{1/\beta} / c_i)$. -/
theorem isL0L1LipschitzOn_bprOperator {m : ℕ} [NeZero m] {t c : Fin m → ℝ} {a β : ℝ}
    (ht : ∀ i, 0 < t i) (hc : ∀ i, 0 < c i) (ha : 0 < a) (hβ : 1 < β) :
    IsL0L1LipschitzOn (nonnegOrthant m) ((β - 1) / β) 0 (bprL1 t c a β)
      (bprOperator t c a β) := by
  let α := (β - 1) / β
  have hβ_pos : 0 < β := by linarith
  have hα_pos : 0 < α := div_pos (by linarith) hβ_pos
  have hL₁_nn : 0 ≤ bprL1 t c a β := bprL1_nonneg ht hc ha hβ_pos
  have hcont := continuous_bprOperator t c a hβ_pos.le
  rw [isL0L1LipschitzOn_iff]
  refine ⟨hα_pos, div_le_one_of_le₀ (by linarith) hβ_pos.le, le_rfl, hL₁_nn, hcont.continuousOn,
    fun x hx y hy ↦ ?_⟩
  have hbdd := bddAbove_rpow_segment hcont hα_pos.le x y
  have hsup_nn : 0 ≤ sSup ((fun u ↦ ‖bprOperator t c a β u‖ ^ α) '' segment ℝ x y) :=
    le_csSup_of_le hbdd ⟨x, left_mem_segment ℝ x y, rfl⟩ (by positivity)
  have hseg_nn : ∀ z ∈ segment ℝ x y, z ∈ nonnegOrthant m :=
    fun z hz ↦ (convex_nonnegOrthant m).segment_subset hx hy hz
  rw [zero_add]
  exact bpr_coord_sub_le_of_deriv_bound ht hc ha hβ (mul_nonneg hL₁_nn hsup_nn)
    (fun z hz i ↦ (bpr_coord_deriv_bound ht hc ha hβ (hseg_nn z hz) i).trans
      (mul_le_mul_of_nonneg_left (le_csSup hbdd ⟨z, hz, rfl⟩) hL₁_nn)) hseg_nn

/-- Classical $L$-Lipschitz continuity of `bprOperator` on any subset $U$ bounded coordinatewise
by $0 \le x_i \le B$, whenever $\frac{t_i a \beta}{c_i} (B / c_i)^{\beta - 1} \le L$ for all
$i$. -/
theorem lipschitzOnWith_bprOperator_box {m : ℕ} {t c : Fin m → ℝ} {a β B : ℝ} {L : ℝ≥0}
    (ht : ∀ i, 0 < t i) (hc : ∀ i, 0 < c i) (ha : 0 < a) (hβ : 1 < β)
    {U : Set (EuclideanSpace ℝ (Fin m))} (hU : ∀ x ∈ U, ∀ i, 0 ≤ x i ∧ x i ≤ B)
    (hL : ∀ i, t i * a * β / c i * (B / c i) ^ (β - 1) ≤ (L : ℝ)) :
    LipschitzOnWith L (bprOperator t c a β) U := by
  rw [lipschitzOnWith_iff_norm_sub_le]
  intro x hx y hy
  have hseg_box : ∀ z ∈ segment ℝ x y, ∀ i, 0 ≤ z i ∧ z i ≤ B := by
    rintro _ ⟨u, v, hu, hv, huv, rfl⟩ i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact ⟨add_nonneg (mul_nonneg hu (hU x hx i).1) (mul_nonneg hv (hU y hy i).1),
      (add_le_add (mul_le_mul_of_nonneg_left (hU x hx i).2 hu)
        (mul_le_mul_of_nonneg_left (hU y hy i).2 hv)).trans_eq (by rw [← add_mul, huv, one_mul])⟩
  exact bpr_coord_sub_le_of_deriv_bound ht hc ha hβ L.coe_nonneg
    (fun z hz i ↦ by
      have hpow := Real.rpow_le_rpow (div_nonneg (hseg_box z hz i).1 (hc i).le)
        (div_le_div_of_nonneg_right (hseg_box z hz i).2 (hc i).le) (by linarith : 0 ≤ β - 1)
      rw [show t i * (a * (β * (z i / c i) ^ (β - 1) * (1 / c i))) =
          t i * a * β / c i * (z i / c i) ^ (β - 1) by ring]
      exact (mul_le_mul_of_nonneg_left hpow
        (div_nonneg (mul_nonneg (mul_nonneg (ht i).le ha.le) (by linarith)) (hc i).le)).trans
        (hL i))
    (fun z hz i ↦ (hseg_box z hz i).1)

/-- Arc-chain incidence matrix $A \in \mathbb{R}^{8 \times 5}$ of the 8-edge, 5-path directed
network from Figure 5 (`1-4-5`, `1-3-4-5`, `1-3-5`, `1-3-2-5`, `1-2-5`). -/
def fig5Incidence : Matrix (Fin 8) (Fin 5) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 | 5, 0 => 1
    | 1, 1 | 3, 1 | 5, 1 => 1
    | 1, 2 | 6, 2 => 1
    | 1, 3 | 4, 3 | 7, 3 => 1
    | 2, 4 | 7, 4 => 1
    | _, _ => 0

/-- Path-demand incidence matrix $P \in \mathbb{R}^{5 \times 1}$ for Figure 5. -/
def fig5PathDemand : Matrix (Fin 5) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1

/-- Origin-destination travel demand vector $d = (1000) \in \mathbb{R}^1$ for Figure 5. -/
def fig5Demand : Fin 1 → ℝ := fun _ ↦ 1000

/-- Free-flow edge travel times $t = (100, 120, 80, 150, 70, 140, 150, 160)$ for Figure 5. -/
def fig5FreeTime : Fin 8 → ℝ := ![100, 120, 80, 150, 70, 140, 150, 160]

/-- Road capacities $c = (100, 120, 80, 150, 70, 210, 150, 250)$ for Figure 5. -/
def fig5Capacity : Fin 8 → ℝ := ![100, 120, 80, 150, 70, 210, 150, 250]

/-- Feasible edge-load polytope of the Figure 5 traffic equilibrium benchmark. -/
def fig5TrafficSet : Set (EuclideanSpace ℝ (Fin 8)) :=
  trafficFlowSet fig5Incidence fig5PathDemand fig5Demand

theorem fig5TrafficSet_def :
    fig5TrafficSet = trafficFlowSet fig5Incidence fig5PathDemand fig5Demand := by rfl

/-- BPR congestion operator for Figure 5 with $a = 3 / 20$ ($0.15$) and $\beta = 4$. -/
noncomputable def fig5BprOperator : EuclideanSpace ℝ (Fin 8) → EuclideanSpace ℝ (Fin 8) :=
  bprOperator fig5FreeTime fig5Capacity (3 / 20) 4

theorem fig5BprOperator_def :
    fig5BprOperator = bprOperator fig5FreeTime fig5Capacity (3 / 20) 4 := by rfl

private lemma fig5FreeTime_pos (i : Fin 8) : 0 < fig5FreeTime i := by
  fin_cases i <;> norm_num [fig5FreeTime]

private lemma fig5Capacity_pos (i : Fin 8) : 0 < fig5Capacity i := by
  fin_cases i <;> norm_num [fig5Capacity]

private lemma fig5Incidence_bounds (i : Fin 8) (j : Fin 5) :
    0 ≤ fig5Incidence i j ∧ fig5Incidence i j ≤ 1 := by
  fin_cases i <;> fin_cases j <;> norm_num [fig5Incidence]

/-- Nonemptiness of `fig5TrafficSet`, witnessed by routing demand `1000` along path `1 → 4 → 5`. -/
theorem nonempty_fig5TrafficSet : fig5TrafficSet.Nonempty := by
  let f : Fin 5 → ℝ := ![1000, 0, 0, 0, 0]
  refine ⟨WithLp.toLp 2 (fig5Incidence.mulVec f), f, fun j ↦ by fin_cases j <;> norm_num [f], ?_,
    fun _ ↦ rfl⟩
  ext k; fin_cases k
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, fig5PathDemand, fig5Demand, f]

/-- Compactness of `fig5TrafficSet` (hence closedness and completeness). -/
theorem isCompact_fig5TrafficSet : IsCompact fig5TrafficSet :=
  isCompact_trafficFlowSet fig5Incidence (fun _ _ ↦ by norm_num [fig5PathDemand])
    (fun _ ↦ ⟨0, by norm_num [fig5PathDemand]⟩) fig5Demand

/-- Convexity of `fig5TrafficSet`. -/
theorem convex_fig5TrafficSet : Convex ℝ fig5TrafficSet :=
  convex_trafficFlowSet fig5Incidence fig5PathDemand fig5Demand

/-- Monotonicity of `fig5BprOperator` on `fig5TrafficSet`. -/
theorem isMonotoneOperatorOn_fig5BprOperator :
    IsMonotoneOperatorOn fig5TrafficSet fig5BprOperator := by
  have hsub := trafficFlowSet_subset_nonnegOrthant (fun i j ↦ (fig5Incidence_bounds i j).1)
    fig5PathDemand fig5Demand
  have hmono := isMonotoneOperatorOn_bprOperator fig5FreeTime_pos fig5Capacity_pos
    (by norm_num : (0 : ℝ) < 3 / 20) (by norm_num : (1 : ℝ) < 4)
  exact fun x hx y hy ↦ hmono x (hsub hx) y (hsub hy)

/-- The Figure 5 BPR operator is $(3 / 4)$-symmetric $(0, 103 / 1000)$-Lipschitz on
`fig5TrafficSet`. -/
theorem isL0L1LipschitzOn_fig5BprOperator :
    IsL0L1LipschitzOn fig5TrafficSet (3 / 4) 0 (103 / 1000) fig5BprOperator := by
  have hsub := trafficFlowSet_subset_nonnegOrthant (fun i j ↦ (fig5Incidence_bounds i j).1)
    fig5PathDemand fig5Demand
  have hgen := (isL0L1LipschitzOn_bprOperator fig5FreeTime_pos fig5Capacity_pos
    (by norm_num : (0 : ℝ) < 3 / 20) (by norm_num : (1 : ℝ) < 4)).subset hsub
  rw [show ((4 : ℝ) - 1) / 4 = 3 / 4 by norm_num] at hgen
  refine hgen.mono le_rfl ?_
  rw [bprL1_def]
  have hr4 : ∀ {u : ℝ}, 0 ≤ u → (u ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = u := fun {u} hu ↦ by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu]; norm_num
  have hsup : Finset.univ.sup' Finset.univ_nonempty
      (fun i ↦ (fig5FreeTime i) ^ (1 / 4 : ℝ) / fig5Capacity i) ≤
      (70 : ℝ) ^ (1 / 4 : ℝ) / 70 := by
    refine Finset.sup'_le _ _ fun i _ ↦
      le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by positivity) ?_
    rw [div_pow, div_pow, hr4 (fig5FreeTime_pos i).le, hr4 (by norm_num)]
    fin_cases i <;> norm_num [fig5FreeTime, fig5Capacity]
  refine (mul_le_mul_of_nonneg_left hsup (by positivity)).trans
    (le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by norm_num) ?_)
  rw [mul_pow, mul_pow, div_pow, hr4 (by norm_num), hr4 (by norm_num)]; norm_num

/-- Classical `1750`-Lipschitz continuity of `fig5BprOperator` on `fig5TrafficSet`. -/
theorem lipschitzOnWith_fig5BprOperator :
    LipschitzOnWith 1750 fig5BprOperator fig5TrafficSet := by
  refine lipschitzOnWith_bprOperator_box fig5FreeTime_pos fig5Capacity_pos
    (by norm_num : (0 : ℝ) < 3 / 20) (by norm_num : (1 : ℝ) < 4) (B := 1000) ?_ ?_
  · rintro x ⟨f, hf_nn, hPf, hAx⟩ i
    have hsum : ∑ j : Fin 5, f j = 1000 := by
      simpa [Matrix.mulVec, dotProduct, fig5PathDemand, fig5Demand] using congrFun hPf 0
    rw [hAx i, Matrix.mulVec, dotProduct]
    exact ⟨Finset.sum_nonneg fun j _ ↦ mul_nonneg (fig5Incidence_bounds i j).1 (hf_nn j),
      (Finset.sum_le_sum fun j _ ↦ by nlinarith [(fig5Incidence_bounds i j).2, hf_nn j]).trans_eq
        hsum⟩
  · intro i
    rw [show ((4 : ℝ) - 1) = (3 : ℕ) by norm_num, Real.rpow_natCast]
    fin_cases i <;> norm_num [fig5FreeTime, fig5Capacity]

/-- Existence of a traffic equilibrium variational inequality solution on `fig5TrafficSet`. -/
theorem exists_isVariationalInequalitySol_fig5 :
    ∃ xStar, IsVariationalInequalitySol fig5TrafficSet fig5BprOperator xStar :=
  exists_isVariationalInequalitySol_of_compact_convex nonempty_fig5TrafficSet
    isCompact_fig5TrafficSet convex_fig5TrafficSet isL0L1LipschitzOn_fig5BprOperator.continuousOn

/-- Nonvanishing `fig5BprOperator x ≠ 0` at every feasible traffic load `x ∈ fig5TrafficSet`. -/
theorem fig5BprOperator_ne_zero {x : EuclideanSpace ℝ (Fin 8)} (hx : x ∈ fig5TrafficSet) :
    fig5BprOperator x ≠ 0 := by
  rw [fig5BprOperator_def]
  exact bprOperator_ne_zero fig5FreeTime_pos fig5Capacity_pos (by norm_num) x
    (trafficFlowSet_subset_nonnegOrthant (fun i j ↦ (fig5Incidence_bounds i j).1)
      fig5PathDemand fig5Demand hx)

end TrafficEquilibrium

/-! ### 2. Strongly Monotone Planar Disk Problem -/

section PlanarDisk

/-- Closed Euclidean disk $\{x \in \mathbb{R}^2 : \|x - (c, c)\| \le r\}$ centered at $(c, c)$
with radius $r$. -/
noncomputable def quadDiskSet (c r : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.closedBall (WithLp.toLp 2 ![c, c]) r

theorem quadDiskSet_def (c r : ℝ) :
    quadDiskSet c r = Metric.closedBall (WithLp.toLp 2 ![c, c]) r := by rfl

@[simp, grind =]
theorem mem_quadDiskSet_iff {c r : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ quadDiskSet c r ↔ ‖x - WithLp.toLp 2 ![c, c]‖ ≤ r := by
  simp [quadDiskSet_def, Metric.mem_closedBall, dist_eq_norm]

/-- Coordinatewise quadratic operator $F(x) = (x_0^2, x_1^2)$ on `EuclideanSpace ℝ (Fin 2)`. -/
def quadOperator (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x 0 ^ 2, x 1 ^ 2]

theorem quadOperator_def (x : EuclideanSpace ℝ (Fin 2)) :
    quadOperator x = WithLp.toLp 2 ![x 0 ^ 2, x 1 ^ 2] := by rfl

@[simp, grind =]
theorem quadOperator_apply_zero (x : EuclideanSpace ℝ (Fin 2)) : quadOperator x 0 = x 0 ^ 2 := by
  rfl

@[simp, grind =]
theorem quadOperator_apply_one (x : EuclideanSpace ℝ (Fin 2)) : quadOperator x 1 = x 1 ^ 2 := by
  rfl

/-- Exact closed-form variational inequality solution
$x^* = (c - r\sqrt{2}/2,\; c - r\sqrt{2}/2)$ on `quadDiskSet c r`. -/
noncomputable def quadDiskSol (c r : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![c - r * Real.sqrt 2 / 2, c - r * Real.sqrt 2 / 2]

theorem quadDiskSol_def (c r : ℝ) :
    quadDiskSol c r = WithLp.toLp 2 ![c - r * Real.sqrt 2 / 2, c - r * Real.sqrt 2 / 2] := by rfl

@[simp, grind =]
theorem quadDiskSol_apply_zero (c r : ℝ) : quadDiskSol c r 0 = c - r * Real.sqrt 2 / 2 := by rfl

@[simp, grind =]
theorem quadDiskSol_apply_one (c r : ℝ) : quadDiskSol c r 1 = c - r * Real.sqrt 2 / 2 := by rfl

/-- Nonemptiness of `quadDiskSet c r` for $r \ge 0$. -/
theorem nonempty_quadDiskSet (c : ℝ) {r : ℝ} (hr : 0 ≤ r) : (quadDiskSet c r).Nonempty :=
  Metric.nonempty_closedBall.mpr hr

/-- Completeness of `quadDiskSet c r`. -/
theorem isComplete_quadDiskSet (c r : ℝ) : IsComplete (quadDiskSet c r) :=
  Metric.isClosed_closedBall.isComplete

/-- Convexity of `quadDiskSet c r`. -/
theorem convex_quadDiskSet (c r : ℝ) : Convex ℝ (quadDiskSet c r) := convex_closedBall _ _

private lemma coord_bounds_of_mem_quadDiskSet {c r : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ quadDiskSet c r) :
    0 ≤ r ∧ (c - r ≤ x 0 ∧ x 0 ≤ c + r) ∧ (c - r ≤ x 1 ∧ x 1 ≤ c + r) := by
  rw [mem_quadDiskSet_iff] at hx
  have hr : 0 ≤ r := (norm_nonneg _).trans hx
  have hsq : (x 0 - c) ^ 2 + (x 1 - c) ^ 2 ≤ r ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hx 2
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two] at h1; simpa [PiLp.sub_apply] using h1
  have h0 : |x 0 - c| ≤ r := le_of_sq_le_sq hr (by rw [sq_abs]; nlinarith [sq_nonneg (x 1 - c)])
  have h1 : |x 1 - c| ≤ r := le_of_sq_le_sq hr (by rw [sq_abs]; nlinarith [sq_nonneg (x 0 - c)])
  rw [abs_le] at h0 h1
  exact ⟨hr, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Strong monotonicity of `quadOperator` with modulus $2(c - r)$ on `quadDiskSet c r`. -/
theorem isStronglyMonotoneOperatorOn_quadOperator (c r : ℝ) :
    IsStronglyMonotoneOperatorOn (quadDiskSet c r) (2 * (c - r)) quadOperator := by
  rw [isStronglyMonotoneOperatorOn_iff]
  intro x hx y hy
  obtain ⟨-, ⟨hx0, -⟩, ⟨hx1, -⟩⟩ := coord_bounds_of_mem_quadDiskSet hx
  obtain ⟨-, ⟨hy0, -⟩, ⟨hy1, -⟩⟩ := coord_bounds_of_mem_quadDiskSet hy
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
    Fin.isValue, PiLp.sub_apply, quadOperator_apply_zero, quadOperator_apply_one, Real.norm_eq_abs,
    sq_abs]
  nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1)]

/-- Classical $2(c + r)$-Lipschitz continuity of `quadOperator` on `quadDiskSet c r` when
$0 < r < c$. -/
theorem lipschitzOnWith_quadOperator {c r : ℝ} (hr : 0 < r) (hrc : r < c) :
    LipschitzOnWith (Real.toNNReal (2 * (c + r))) quadOperator (quadDiskSet c r) := by
  rw [lipschitzOnWith_iff_norm_sub_le, Real.coe_toNNReal _ (by linarith)]
  intro x hx y hy
  obtain ⟨-, ⟨hx0_lo, hx0_hi⟩, ⟨hx1_lo, hx1_hi⟩⟩ := coord_bounds_of_mem_quadDiskSet hx
  obtain ⟨-, ⟨hy0_lo, hy0_hi⟩, ⟨hy1_lo, hy1_hi⟩⟩ := coord_bounds_of_mem_quadDiskSet hy
  refine le_of_sq_le_sq (mul_nonneg (by linarith) (norm_nonneg _)) ?_
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, mul_pow, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp only [Fin.isValue, PiLp.sub_apply, quadOperator_apply_zero, quadOperator_apply_one,
    Real.norm_eq_abs, sq_abs]
  have h0 : (x 0 + y 0) ^ 2 ≤ (2 * (c + r)) ^ 2 := by nlinarith
  have h1 : (x 1 + y 1) ^ 2 ≤ (2 * (c + r)) ^ 2 := by nlinarith
  rw [show (x 0 ^ 2 - y 0 ^ 2) ^ 2 = (x 0 + y 0) ^ 2 * (x 0 - y 0) ^ 2 by ring,
    show (x 1 ^ 2 - y 1 ^ 2) ^ 2 = (x 1 + y 1) ^ 2 * (x 1 - y 1) ^ 2 by ring]
  nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1)]

/-- Failure of global $K$-Lipschitz continuity for `quadOperator` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem not_lipschitzWith_quadOperator (K : ℝ≥0) : ¬ LipschitzWith K quadOperator := by
  intro hK
  let s : ℝ := (K : ℝ) + 1
  have hs : 0 < s := by positivity
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![s, 0]
  have h := hK.dist_le_mul x 0
  simp only [dist_eq_norm, sub_zero] at h
  have hx : ‖x‖ = s := by
    rw [← Real.sqrt_sq (norm_nonneg x), PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp [x, Real.sqrt_sq hs.le]
  have hFx0 : quadOperator 0 = 0 := by
    ext i; fin_cases i <;> simp [quadOperator_apply_zero, quadOperator_apply_one]
  have hFx : ‖quadOperator x - quadOperator 0‖ = s ^ 2 := by
    rw [hFx0, sub_zero, ← Real.sqrt_sq (norm_nonneg _), PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp [x, Real.sqrt_sq (sq_nonneg s)]
  rw [hFx, hx] at h; nlinarith

/-- Global $(1 / 2)$-symmetric $(0, 2)$-Lipschitz continuity of `quadOperator` on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem isL0L1LipschitzOn_univ_quadOperator :
    IsL0L1LipschitzOn Set.univ (1 / 2) 0 2 quadOperator := by
  have hcont : Continuous quadOperator := by
    rw [show quadOperator = fun x ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x 0 ^ 2, x 1 ^ 2] by
      ext x i; fin_cases i <;> rfl]
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
    fin_cases i <;> exact (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) _).pow 2
  rw [isL0L1LipschitzOn_iff]
  refine ⟨by norm_num, by norm_num, le_rfl, by norm_num, hcont.continuousOn, fun x _ y _ ↦ ?_⟩
  let S := (fun u ↦ ‖quadOperator u‖ ^ (1 / 2 : ℝ)) '' segment ℝ x y
  have hbdd : BddAbove S := bddAbove_rpow_segment hcont (by norm_num) x y
  have hM_nn : 0 ≤ sSup S :=
    le_csSup_of_le hbdd ⟨x, left_mem_segment ℝ x y, rfl⟩ (by positivity)
  have hcoord : ∀ {z}, z ∈ segment ℝ x y → ∀ i : Fin 2, |z i| ≤ sSup S := fun {z} hz i ↦ by
    have h1 : (z i ^ 2) ^ 2 ≤ ‖quadOperator z‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, quadOperator_apply_zero,
          quadOperator_apply_one, norm_pow, Real.norm_eq_abs, sq_abs] <;>
        nlinarith [sq_nonneg (z 0 ^ 2), sq_nonneg (z 1 ^ 2)]
    have h3 : |z i| ≤ ‖quadOperator z‖ ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (le_of_sq_le_sq (norm_nonneg _) h1)
    exact h3.trans (le_csSup hbdd ⟨z, hz, rfl⟩)
  have hsum : ∀ i : Fin 2, (x i + y i) ^ 2 ≤ (2 * sSup S) ^ 2 := fun i ↦ by
    have habs : |x i + y i| ≤ 2 * sSup S := (abs_add_le _ _).trans
      (by linarith [hcoord (left_mem_segment ℝ x y) i, hcoord (right_mem_segment ℝ x y) i])
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
  refine le_of_sq_le_sq (mul_nonneg (by positivity) (norm_nonneg _)) ?_
  rw [zero_add, mul_pow, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, PiLp.norm_sq_eq_of_L2,
    Fin.sum_univ_two]
  simp only [Fin.isValue, PiLp.sub_apply, quadOperator_apply_zero, quadOperator_apply_one,
    Real.norm_eq_abs, sq_abs]
  rw [show (x 0 ^ 2 - y 0 ^ 2) ^ 2 = (x 0 + y 0) ^ 2 * (x 0 - y 0) ^ 2 by ring,
    show (x 1 ^ 2 - y 1 ^ 2) ^ 2 = (x 1 + y 1) ^ 2 * (x 1 - y 1) ^ 2 by ring]
  nlinarith [hsum 0, hsum 1, sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1)]

/-- $(1 / 2)$-symmetric $(0, 2)$-Lipschitz continuity of `quadOperator` on `quadDiskSet c r`. -/
theorem isL0L1LipschitzOn_quadOperator (c r : ℝ) :
    IsL0L1LipschitzOn (quadDiskSet c r) (1 / 2) 0 2 quadOperator :=
  isL0L1LipschitzOn_univ_quadOperator.subset (Set.subset_univ _)

/-- Exact characterization of the unique variational inequality solution on `quadDiskSet c r` for
$0 < r < c$: $y$ solves $\mathrm{VI}(\mathrm{quadDiskSet}(c, r), \mathrm{quadOperator})$ if and
only if $y = \mathrm{quadDiskSol}(c, r)$. -/
theorem isVariationalInequalitySol_quadDisk_iff {c r : ℝ} (hr : 0 < r) (hrc : r < c)
    {y : EuclideanSpace ℝ (Fin 2)} :
    IsVariationalInequalitySol (quadDiskSet c r) quadOperator y ↔ y = quadDiskSol c r := by
  have hsol : IsVariationalInequalitySol (quadDiskSet c r) quadOperator (quadDiskSol c r) := by
    rw [isVariationalInequalitySol_iff]
    refine ⟨?_, fun z hz ↦ ?_⟩
    · rw [mem_quadDiskSet_iff]
      refine le_of_sq_le_sq hr.le ?_
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      simp only [Fin.isValue, PiLp.sub_apply, quadDiskSol_apply_zero, quadDiskSol_apply_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
      exact (by linear_combination r ^ 2 * h2 / 2 : _ = r ^ 2).le
    · rw [mem_quadDiskSet_iff] at hz
      have hz_sq : (z 0 - c) ^ 2 + (z 1 - c) ^ 2 ≤ r ^ 2 := by
        have h1 := pow_le_pow_left₀ (norm_nonneg _) hz 2
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two] at h1; simpa [PiLp.sub_apply] using h1
      have hsum_le : (c - z 0) + (c - z 1) ≤ r * Real.sqrt 2 :=
        le_of_sq_le_sq (by positivity) (by
          rw [mul_pow, Real.sq_sqrt zero_le_two]; nlinarith [sq_nonneg ((c - z 0) - (c - z 1))])
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
        Fin.sum_univ_two, Fin.isValue, PiLp.sub_apply, quadOperator_apply_zero,
        quadOperator_apply_one, quadDiskSol_apply_zero, quadDiskSol_apply_one]
      rw [show (z 0 - (c - r * Real.sqrt 2 / 2)) * (c - r * Real.sqrt 2 / 2) ^ 2 +
          (z 1 - (c - r * Real.sqrt 2 / 2)) * (c - r * Real.sqrt 2 / 2) ^ 2 =
          (c - r * Real.sqrt 2 / 2) ^ 2 * (r * Real.sqrt 2 - ((c - z 0) + (c - z 1))) by ring]
      exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hsum_le)
  refine ⟨fun hy ↦ ?_, fun hy ↦ hy ▸ hsol⟩
  exact eq_of_isVariationalInequalitySol_of_isStrictlyMonotoneOperatorOn
    ((isStronglyMonotoneOperatorOn_quadOperator c r).isStrictlyMonotoneOperatorOn (by linarith))
    hy hsol

/-- Benchmark $(c, r) = (1 / 2, 1 / 4)$ instantiation: `quadOperator` is $(1 / 2)$-strongly
monotone on `quadDiskSet (1 / 2) (1 / 4)`. -/
theorem isStronglyMonotoneOperatorOn_quadOperator_benchmark :
    IsStronglyMonotoneOperatorOn (quadDiskSet (1 / 2) (1 / 4)) (1 / 2) quadOperator := by
  have h := isStronglyMonotoneOperatorOn_quadOperator (1 / 2) (1 / 4)
  rwa [show (2 : ℝ) * (1 / 2 - 1 / 4) = 1 / 2 by norm_num] at h

/-- Benchmark $(c, r) = (1 / 2, 1 / 4)$ instantiation: `quadOperator` is $(3 / 2)$-Lipschitz on
`quadDiskSet (1 / 2) (1 / 4)`. -/
theorem lipschitzOnWith_quadOperator_benchmark :
    LipschitzOnWith (3 / 2) quadOperator (quadDiskSet (1 / 2) (1 / 4)) := by
  have h := lipschitzOnWith_quadOperator (c := 1 / 2) (r := 1 / 4) (by norm_num) (by norm_num)
  have hc : Real.toNNReal (2 * (1 / 2 + 1 / 4)) = (3 / 2 : ℝ≥0) := by
    ext; rw [Real.coe_toNNReal _ (by norm_num)]; norm_num
  rwa [hc] at h

/-- Benchmark $(c, r) = (1 / 2, 1 / 4)$ unique solution characterization on
`quadDiskSet (1 / 2) (1 / 4)`. -/
theorem isVariationalInequalitySol_quadDisk_benchmark_iff {y : EuclideanSpace ℝ (Fin 2)} :
    IsVariationalInequalitySol (quadDiskSet (1 / 2) (1 / 4)) quadOperator y ↔
      y = quadDiskSol (1 / 2) (1 / 4) :=
  isVariationalInequalitySol_quadDisk_iff (by norm_num) (by norm_num)

end PlanarDisk

/-! ### 3. Quartic Min-Max Saddle-Point Problem -/

section QuarticMinMax

private lemma withLp2_prod_ext {α β : Type*} {x y : WithLp 2 (α × β)}
    (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y :=
  (WithLp.equiv 2 (α × β)).injective (Prod.ext h1 h2)

/-- Skew-symmetric linear block operator $M(v_1, v_2) = (B v_2, -B^\dagger v_1)$ on the $L^2$
product Hilbert space `WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))`. -/
noncomputable def skewBlockOp {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →L[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ
    (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))
  let p1 := (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin d))
    (EuclideanSpace ℝ (Fin d))).comp e.toContinuousLinearMap
  let p2 := (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d))
    (EuclideanSpace ℝ (Fin d))).comp e.toContinuousLinearMap
  e.symm.toContinuousLinearMap.comp ((B.comp p2).prod (-B.adjoint.comp p1))

@[simp, grind =]
theorem skewBlockOp_apply_fst {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (v : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    (skewBlockOp B v).fst = B v.snd := by rfl

@[simp, grind =]
theorem skewBlockOp_apply_snd {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (v : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    (skewBlockOp B v).snd = -B.adjoint v.fst := by rfl

/-- The operator norm of `skewBlockOp B` on the $L^2$ product space equals `‖B‖`. -/
theorem norm_skewBlockOp {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    ‖skewBlockOp B‖ = ‖B‖ := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg B) fun v ↦ ?_)
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (skewBlockOp B)) fun u ↦ ?_)
  · refine le_of_sq_le_sq (mul_nonneg (norm_nonneg B) (norm_nonneg v)) ?_
    rw [WithLp.prod_norm_sq_eq_of_L2, mul_pow, WithLp.prod_norm_sq_eq_of_L2,
      skewBlockOp_apply_fst, skewBlockOp_apply_snd, norm_neg]
    have h1 : ‖B v.snd‖ ^ 2 ≤ ‖B‖ ^ 2 * ‖v.snd‖ ^ 2 := by
      simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (B.le_opNorm v.snd) 2
    have h2 : ‖B.adjoint v.fst‖ ^ 2 ≤ ‖B‖ ^ 2 * ‖v.fst‖ ^ 2 := by
      have hb := B.adjoint.le_opNorm v.fst
      rw [ContinuousLinearMap.adjoint.norm_map B] at hb
      simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hb 2
    linarith
  · let v : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
      WithLp.toLp 2 (0, u)
    have hv : ‖v‖ = ‖u‖ := by
      rw [← Real.sqrt_sq (norm_nonneg v), WithLp.prod_norm_sq_eq_of_L2]
      simp [v, Real.sqrt_sq (norm_nonneg u)]
    have hMv : ‖B u‖ ≤ ‖skewBlockOp B v‖ := le_of_sq_le_sq (norm_nonneg _)
      (by rw [WithLp.prod_norm_sq_eq_of_L2]; simp [v])
    exact hMv.trans ((skewBlockOp B).le_opNorm v |>.trans_eq (by rw [hv]))

/-- Saddle-point operator $F(w_1, w_2) = (\|w_1\|^2 w_1 + B w_2,\; \|w_2\|^2 w_2 - B^\dagger w_1)$
associated with $\min_{w_1 \in U_1} \max_{w_2 \in U_2} \frac{1}{4}\|w_1\|^4 + \langle w_1, B w_2
\rangle - \frac{1}{4}\|w_2\|^4$. -/
noncomputable def quarticMinMaxOp {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (w : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
  WithLp.toLp 2 (‖w.fst‖ ^ 2 • w.fst + B w.snd, ‖w.snd‖ ^ 2 • w.snd - B.adjoint w.fst)

theorem quarticMinMaxOp_def {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (w : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    quarticMinMaxOp B w =
      WithLp.toLp 2 (‖w.fst‖ ^ 2 • w.fst + B w.snd,
        ‖w.snd‖ ^ 2 • w.snd - B.adjoint w.fst) := by rfl

@[simp, grind =]
theorem quarticMinMaxOp_apply_fst {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (w : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    (quarticMinMaxOp B w).fst = ‖w.fst‖ ^ 2 • w.fst + B w.snd := by rfl

@[simp, grind =]
theorem quarticMinMaxOp_apply_snd {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (w : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    (quarticMinMaxOp B w).snd = ‖w.snd‖ ^ 2 • w.snd - B.adjoint w.fst := by rfl

private lemma inner_skewBlockOp_self {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (v : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    ⟪skewBlockOp B v, v⟫ = 0 := by
  rw [WithLp.prod_inner_apply]
  change ⟪(skewBlockOp B v).fst, v.fst⟫ + ⟪(skewBlockOp B v).snd, v.snd⟫ = 0
  rw [skewBlockOp_apply_fst, skewBlockOp_apply_snd, inner_neg_left,
    ContinuousLinearMap.adjoint_inner_left, real_inner_comm]
  ring

private lemma inner_quarticMinMaxOp_self {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (w : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    ⟪quarticMinMaxOp B w, w⟫ = ‖w.fst‖ ^ 4 + ‖w.snd‖ ^ 4 := by
  rw [WithLp.prod_inner_apply]
  change ⟪(quarticMinMaxOp B w).fst, w.fst⟫ + ⟪(quarticMinMaxOp B w).snd, w.snd⟫ =
    ‖w.fst‖ ^ 4 + ‖w.snd‖ ^ 4
  rw [quarticMinMaxOp_apply_fst, quarticMinMaxOp_apply_snd, inner_add_left, inner_sub_left,
    real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, ContinuousLinearMap.adjoint_inner_left, real_inner_comm]
  ring

private lemma norm_cubic_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (u v : E) :
    ‖‖u‖ ^ 2 • u - ‖v‖ ^ 2 • v‖ ≤ (‖u‖ ^ 2 + ‖u‖ * ‖v‖ + ‖v‖ ^ 2) * ‖u - v‖ := by
  have hsplit : ‖u‖ ^ 2 • u - ‖v‖ ^ 2 • v =
      ‖u‖ ^ 2 • (u - v) + ((‖u‖ + ‖v‖) * (‖u‖ - ‖v‖)) • v := by
    rw [show (‖u‖ + ‖v‖) * (‖u‖ - ‖v‖) = ‖u‖ ^ 2 - ‖v‖ ^ 2 by ring, sub_smul, smul_sub]; abel
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (by positivity)]
  have habs := abs_norm_sub_norm_le u v
  have hmul : (‖u‖ + ‖v‖) * |‖u‖ - ‖v‖| * ‖v‖ ≤ (‖u‖ + ‖v‖) * ‖u - v‖ * ‖v‖ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left habs (by positivity)) (norm_nonneg v)
  linarith [show ‖u‖ ^ 2 * ‖u - v‖ + (‖u‖ + ‖v‖) * ‖u - v‖ * ‖v‖ =
    (‖u‖ ^ 2 + ‖u‖ * ‖v‖ + ‖v‖ ^ 2) * ‖u - v‖ by ring]

private lemma three_mul_norm_sq_le_quartic {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (w : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    {τ₁ : ℝ} (hτ₁ : 0 < τ₁) :
    3 * ‖w‖ ^ 2 ≤ 2 * (4 / τ₁ ^ 2) + (2 : ℝ) ^ ((17 : ℝ) / 9) * τ₁ * ‖quarticMinMaxOp B w‖ := by
  let s := ‖quarticMinMaxOp B w‖
  have hs : 0 ≤ s := norm_nonneg _
  have hw4 : ‖w‖ ^ 4 ≤ 2 * s * ‖w‖ := by
    have h1 : ‖w‖ ^ 4 ≤ 2 * (‖w.fst‖ ^ 4 + ‖w.snd‖ ^ 4) := by
      have hsq := WithLp.prod_norm_sq_eq_of_L2 w; nlinarith [sq_nonneg (‖w.fst‖ ^ 2 - ‖w.snd‖ ^ 2)]
    rw [← inner_quarticMinMaxOp_self B w] at h1
    linarith [real_inner_le_norm (quarticMinMaxOp B w) w]
  have hw3 : ‖w‖ ^ 3 ≤ 2 * s := by
    rcases eq_or_lt_of_le (norm_nonneg w) with hw0 | hw_pos
    · rw [← hw0]; simpa using mul_nonneg zero_le_two hs
    · exact le_of_mul_le_mul_right (by simpa [pow_succ] using hw4) hw_pos
  have hw2 : ‖w‖ ^ 2 ≤ (2 : ℝ) ^ (2 / 3 : ℝ) * s ^ (2 / 3 : ℝ) := by
    have hpow := Real.rpow_le_rpow (pow_nonneg (norm_nonneg w) 3) hw3
      (by norm_num : (0 : ℝ) ≤ 2 / 3)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg w),
      show (3 : ℕ) * (2 / 3 : ℝ) = 2 by norm_num, Real.rpow_two, Real.mul_rpow zero_le_two hs]
      at hpow
  let x := 2 * τ₁ ^ (-(2 / 3 : ℝ))
  let y := (2 : ℝ) ^ (8 / 27 : ℝ) * τ₁ ^ (1 / 3 : ℝ) * s ^ (1 / 3 : ℝ)
  have hx_nn : 0 ≤ x := by positivity
  have hy_nn : 0 ≤ y := by positivity
  have hx3 : x ^ 3 = 2 * (4 / τ₁ ^ 2) := by
    dsimp only [x]; rw [mul_pow, ← Real.rpow_natCast (τ₁ ^ _), ← Real.rpow_mul hτ₁.le]
    norm_num; ring
  have hy3 : 2 * y ^ 3 = (2 : ℝ) ^ ((17 : ℝ) / 9) * τ₁ * s := by
    dsimp only [y]
    rw [mul_pow, mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul zero_le_two,
      ← Real.rpow_natCast (τ₁ ^ _), ← Real.rpow_mul hτ₁.le, ← Real.rpow_natCast (s ^ _),
      ← Real.rpow_mul hs, show (8 : ℝ) / 27 * (3 : ℕ) = 8 / 9 by norm_num,
      show (1 : ℝ) / 3 * (3 : ℕ) = 1 by norm_num, Real.rpow_one, Real.rpow_one]
    have h2p : (2 : ℝ) * (2 : ℝ) ^ ((8 : ℝ) / 9) = (2 : ℝ) ^ ((17 : ℝ) / 9) := by
      rw [show (2 : ℝ) * (2 : ℝ) ^ ((8 : ℝ) / 9) =
        (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ ((8 : ℝ) / 9) by rw [Real.rpow_one],
        ← Real.rpow_add two_pos]
      norm_num
    linear_combination τ₁ * s * h2p
  have hxy : 3 * x * y ^ 2 = 3 * (2 : ℝ) ^ (43 / 27 : ℝ) * s ^ (2 / 3 : ℝ) := by
    dsimp only [x, y]
    have h2 : (2 : ℝ) * ((2 : ℝ) ^ (8 / 27 : ℝ)) ^ 2 = (2 : ℝ) ^ (43 / 27 : ℝ) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul zero_le_two,
        show (2 : ℝ) * (2 : ℝ) ^ ((8 : ℝ) / 27 * (2 : ℕ)) =
          (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ ((8 : ℝ) / 27 * (2 : ℕ)) by rw [Real.rpow_one],
        ← Real.rpow_add two_pos]; norm_num
    have hτ : τ₁ ^ (-(2 / 3 : ℝ)) * (τ₁ ^ (1 / 3 : ℝ)) ^ 2 = 1 := by
      rw [← Real.rpow_natCast (τ₁ ^ (1 / 3 : ℝ)), ← Real.rpow_mul hτ₁.le, ← Real.rpow_add hτ₁]
      norm_num
    have hs2 : (s ^ (1 / 3 : ℝ)) ^ 2 = s ^ (2 / 3 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hs]; norm_num
    calc
      3 * (2 * τ₁ ^ (-(2 / 3 : ℝ))) *
          ((2 : ℝ) ^ (8 / 27 : ℝ) * τ₁ ^ (1 / 3 : ℝ) * s ^ (1 / 3 : ℝ)) ^ 2
        = 3 * ((2 : ℝ) * ((2 : ℝ) ^ (8 / 27 : ℝ)) ^ 2) *
            (τ₁ ^ (-(2 / 3 : ℝ)) * (τ₁ ^ (1 / 3 : ℝ)) ^ 2) * (s ^ (1 / 3 : ℝ)) ^ 2 := by ring
      _ = 3 * (2 : ℝ) ^ (43 / 27 : ℝ) * s ^ (2 / 3 : ℝ) := by rw [h2, hτ, hs2, mul_one]
  have hexp_le : (2 : ℝ) ^ (2 / 3 : ℝ) ≤ (2 : ℝ) ^ (43 / 27 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
  have hs_nn : 0 ≤ s ^ (2 / 3 : ℝ) := Real.rpow_nonneg hs _
  nlinarith [sq_nonneg (x - y)]

private lemma continuous_quarticMinMaxOp {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    Continuous (quarticMinMaxOp B) := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ
    (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))
  have hp1 : Continuous fun w ↦ (e w).1 := continuous_fst.comp e.continuous
  have hp2 : Continuous fun w ↦ (e w).2 := continuous_snd.comp e.continuous
  exact e.symm.continuous.comp (Continuous.prodMk
    (((hp1.norm.pow 2).smul hp1).add (B.continuous.comp hp2))
    (((hp2.norm.pow 2).smul hp2).sub (B.adjoint.continuous.comp hp1)))

/-- Global $1$-symmetric $(2(4/\tau_1^2) + \|M\|,\; 2^{17/9}\tau_1)$-Lipschitz continuity of
`quarticMinMaxOp B` on the entire $L^2$ product space for any $\tau_1 > 0$. -/
theorem isL0L1LipschitzOn_univ_quarticMinMaxOp {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) {τ₁ : ℝ} (hτ₁ : 0 < τ₁) :
    IsL0L1LipschitzOn Set.univ 1 (2 * (4 / τ₁ ^ 2) + ‖skewBlockOp B‖)
      ((2 : ℝ) ^ ((17 : ℝ) / 9) * τ₁) (quarticMinMaxOp B) := by
  have hcont := continuous_quarticMinMaxOp B
  rw [isL0L1LipschitzOn_iff]
  refine ⟨zero_lt_one, le_rfl, by positivity, by positivity, hcont.continuousOn, fun x _ y _ ↦ ?_⟩
  let S := (fun w ↦ ‖quarticMinMaxOp B w‖ ^ (1 : ℝ)) '' segment ℝ x y
  have hbdd : BddAbove S := bddAbove_rpow_segment hcont zero_le_one x y
  obtain ⟨u, hu_seg, hu_max⟩ : ∃ u ∈ segment ℝ x y, ‖x‖ ≤ ‖u‖ ∧ ‖y‖ ≤ ‖u‖ := by
    rcases le_total ‖x‖ ‖y‖ with hxy | hyx
    · exact ⟨y, right_mem_segment ℝ x y, hxy, le_rfl⟩
    · exact ⟨x, left_mem_segment ℝ x y, le_rfl, hyx⟩
  let cDiff : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    WithLp.toLp 2 (‖x.fst‖ ^ 2 • x.fst - ‖y.fst‖ ^ 2 • y.fst,
      ‖x.snd‖ ^ 2 • x.snd - ‖y.snd‖ ^ 2 • y.snd)
  have hfst : ∀ w : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)),
      ‖w.fst‖ ≤ ‖w‖ := fun w ↦ le_of_sq_le_sq (norm_nonneg w)
    (by rw [WithLp.prod_norm_sq_eq_of_L2]; linarith [sq_nonneg ‖w.snd‖])
  have hsnd : ∀ w : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)),
      ‖w.snd‖ ≤ ‖w‖ := fun w ↦ le_of_sq_le_sq (norm_nonneg w)
    (by rw [WithLp.prod_norm_sq_eq_of_L2]; linarith [sq_nonneg ‖w.fst‖])
  have hcub_norm : ‖cDiff‖ ≤ 3 * ‖u‖ ^ 2 * ‖x - y‖ := by
    have hc1 : ‖cDiff.fst‖ ≤ 3 * ‖u‖ ^ 2 * ‖(x - y).fst‖ :=
      (norm_cubic_sub_le x.fst y.fst).trans (mul_le_mul_of_nonneg_right (by
        nlinarith [(hfst x).trans hu_max.1, (hfst y).trans hu_max.2,
          norm_nonneg x.fst, norm_nonneg y.fst]) (norm_nonneg _))
    have hc2 : ‖cDiff.snd‖ ≤ 3 * ‖u‖ ^ 2 * ‖(x - y).snd‖ :=
      (norm_cubic_sub_le x.snd y.snd).trans (mul_le_mul_of_nonneg_right (by
        nlinarith [(hsnd x).trans hu_max.1, (hsnd y).trans hu_max.2,
          norm_nonneg x.snd, norm_nonneg y.snd]) (norm_nonneg _))
    refine le_of_sq_le_sq (by positivity) ?_
    rw [WithLp.prod_norm_sq_eq_of_L2 cDiff, mul_pow, WithLp.prod_norm_sq_eq_of_L2 (x - y)]
    have hsq1 := pow_le_pow_left₀ (norm_nonneg _) hc1 2
    have hsq2 := pow_le_pow_left₀ (norm_nonneg _) hc2 2
    linarith [show (3 * ‖u‖ ^ 2 * ‖(x - y).fst‖) ^ 2 =
        (3 * ‖u‖ ^ 2) ^ 2 * ‖(x - y).fst‖ ^ 2 by ring,
      show (3 * ‖u‖ ^ 2 * ‖(x - y).snd‖) ^ 2 = (3 * ‖u‖ ^ 2) ^ 2 * ‖(x - y).snd‖ ^ 2 by ring]
  have hdecomp : quarticMinMaxOp B x - quarticMinMaxOp B y = cDiff + skewBlockOp B (x - y) := by
    refine withLp2_prod_ext ?_ ?_
    · change (quarticMinMaxOp B x).fst - (quarticMinMaxOp B y).fst =
        (‖x.fst‖ ^ 2 • x.fst - ‖y.fst‖ ^ 2 • y.fst) + (skewBlockOp B (x - y)).fst
      rw [quarticMinMaxOp_apply_fst, quarticMinMaxOp_apply_fst, skewBlockOp_apply_fst,
        show (x - y).snd = x.snd - y.snd from rfl, map_sub]; abel
    · change (quarticMinMaxOp B x).snd - (quarticMinMaxOp B y).snd =
        (‖x.snd‖ ^ 2 • x.snd - ‖y.snd‖ ^ 2 • y.snd) + (skewBlockOp B (x - y)).snd
      rw [quarticMinMaxOp_apply_snd, quarticMinMaxOp_apply_snd, skewBlockOp_apply_snd,
        show (x - y).fst = x.fst - y.fst from rfl, map_sub]; abel
  have hu_sup : ‖quarticMinMaxOp B u‖ ≤ sSup S := by
    simpa [Real.rpow_one] using le_csSup hbdd ⟨u, hu_seg, rfl⟩
  have h3u := three_mul_norm_sq_le_quartic B u hτ₁
  calc
    ‖quarticMinMaxOp B x - quarticMinMaxOp B y‖
      ≤ ‖cDiff‖ + ‖skewBlockOp B (x - y)‖ := by rw [hdecomp]; exact norm_add_le _ _
    _ ≤ 3 * ‖u‖ ^ 2 * ‖x - y‖ + ‖skewBlockOp B‖ * ‖x - y‖ :=
      add_le_add hcub_norm ((skewBlockOp B).le_opNorm (x - y))
    _ = (3 * ‖u‖ ^ 2 + ‖skewBlockOp B‖) * ‖x - y‖ := by ring
    _ ≤ (2 * (4 / τ₁ ^ 2) + ‖skewBlockOp B‖ +
          (2 : ℝ) ^ ((17 : ℝ) / 9) * τ₁ * sSup S) * ‖x - y‖ :=
      mul_le_mul_of_nonneg_right (by
        have : 0 ≤ (2 : ℝ) ^ ((17 : ℝ) / 9) * τ₁ := by positivity
        nlinarith) (norm_nonneg _)

/-- Restriction of the $1$-symmetric $(2(4/\tau_1^2) + \|M\|,\; 2^{17/9}\tau_1)$-Lipschitz property
of `quarticMinMaxOp B` to any subset $U$ of the $L^2$ product space. -/
theorem isL0L1LipschitzOn_quarticMinMaxOp {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (U : Set (WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))))
    {τ₁ : ℝ} (hτ₁ : 0 < τ₁) :
    IsL0L1LipschitzOn U 1 (2 * (4 / τ₁ ^ 2) + ‖skewBlockOp B‖)
      ((2 : ℝ) ^ ((17 : ℝ) / 9) * τ₁) (quarticMinMaxOp B) :=
  (isL0L1LipschitzOn_univ_quarticMinMaxOp B hτ₁).subset (Set.subset_univ _)

private lemma inner_cubic_sub_ge {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : ℝ} {x y : E} (hx : μ ≤ ‖x‖ ^ 2) (hy : μ ≤ ‖y‖ ^ 2) :
    μ * ‖x - y‖ ^ 2 ≤ ⟪‖x‖ ^ 2 • x - ‖y‖ ^ 2 • y, x - y⟫ := by
  have hcs : ⟪x, y⟫ ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
  have hexp : ⟪‖x‖ ^ 2 • x - ‖y‖ ^ 2 • y, x - y⟫ - μ * ‖x - y‖ ^ 2 =
      (‖x‖ - ‖y‖) ^ 2 * (‖x‖ ^ 2 + ‖x‖ * ‖y‖ + ‖y‖ ^ 2 - μ) +
        (‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * μ) * (‖x‖ * ‖y‖ - ⟪x, y⟫) := by
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_self_eq_norm_sq,
      real_inner_comm y x, norm_sub_sq_real]; ring
  linarith [mul_nonneg (sq_nonneg (‖x‖ - ‖y‖))
    (show 0 ≤ ‖x‖ ^ 2 + ‖x‖ * ‖y‖ + ‖y‖ ^ 2 - μ by
      nlinarith [norm_nonneg x, norm_nonneg y, sq_nonneg ‖y‖]),
    mul_nonneg (show 0 ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * μ by linarith) (sub_nonneg.mpr hcs)]

/-- Strong monotonicity of `quarticMinMaxOp B` with parameter $\mu$ on any product constraint set
where $\|w_1\|^2 \ge \mu$ on $U_1$ and $\|w_2\|^2 \ge \mu$ on $U_2$. -/
theorem isStronglyMonotoneOperatorOn_quarticMinMaxOp {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    {U₁ U₂ : Set (EuclideanSpace ℝ (Fin d))} {μ : ℝ}
    (hU₁ : ∀ w₁ ∈ U₁, μ ≤ ‖w₁‖ ^ 2) (hU₂ : ∀ w₂ ∈ U₂, μ ≤ ‖w₂‖ ^ 2) :
    IsStronglyMonotoneOperatorOn
      {w : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) |
        w.fst ∈ U₁ ∧ w.snd ∈ U₂} μ (quarticMinMaxOp B) := by
  rw [isStronglyMonotoneOperatorOn_iff]
  rintro x ⟨hx1, hx2⟩ y ⟨hy1, hy2⟩
  have h1 := inner_cubic_sub_ge (hU₁ x.fst hx1) (hU₁ y.fst hy1)
  have h2 := inner_cubic_sub_ge (hU₂ x.snd hx2) (hU₂ y.snd hy2)
  have hskew := inner_skewBlockOp_self B (x - y)
  rw [WithLp.prod_inner_apply] at hskew
  change ⟪B (x.snd - y.snd), x.fst - y.fst⟫ + ⟪-B.adjoint (x.fst - y.fst), x.snd - y.snd⟫ = 0
    at hskew
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_inner_apply]
  change μ * (‖x.fst - y.fst‖ ^ 2 + ‖x.snd - y.snd‖ ^ 2) ≤
    ⟪(quarticMinMaxOp B x).fst - (quarticMinMaxOp B y).fst, x.fst - y.fst⟫ +
      ⟪(quarticMinMaxOp B x).snd - (quarticMinMaxOp B y).snd, x.snd - y.snd⟫
  rw [show (quarticMinMaxOp B x).fst - (quarticMinMaxOp B y).fst =
      (‖x.fst‖ ^ 2 • x.fst - ‖y.fst‖ ^ 2 • y.fst) + B (x.snd - y.snd) by
        rw [quarticMinMaxOp_apply_fst, quarticMinMaxOp_apply_fst, map_sub]; abel,
    show (quarticMinMaxOp B x).snd - (quarticMinMaxOp B y).snd =
      (‖x.snd‖ ^ 2 • x.snd - ‖y.snd‖ ^ 2 • y.snd) + -B.adjoint (x.fst - y.fst) by
        rw [quarticMinMaxOp_apply_snd, quarticMinMaxOp_apply_snd, map_sub]; abel,
    inner_add_left, inner_add_left]
  linarith

/-- Global monotonicity of `quarticMinMaxOp B` on the entire $L^2$ product space. -/
theorem isMonotoneOperatorOn_univ_quarticMinMaxOp {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    IsMonotoneOperatorOn Set.univ (quarticMinMaxOp B) := by
  have hsm := isStronglyMonotoneOperatorOn_quarticMinMaxOp B (U₁ := Set.univ) (U₂ := Set.univ)
    (μ := 0) (fun w _ ↦ sq_nonneg ‖w‖) (fun w _ ↦ sq_nonneg ‖w‖)
  rw [show {w : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) |
    w.fst ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin d))) ∧
      w.snd ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin d)))} = Set.univ by ext; simp] at hsm
  exact hsm.isMonotoneOperatorOn le_rfl

/-- All-ones vector $(1, \dots, 1) \in \mathbb{R}^d$ in `EuclideanSpace ℝ (Fin d)`. -/
def onesVec (d : ℕ) : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun _ ↦ 1

theorem onesVec_def (d : ℕ) : onesVec d = WithLp.toLp 2 fun _ ↦ 1 := by rfl

@[simp, grind =]
theorem onesVec_apply (d : ℕ) (i : Fin d) : onesVec d i = 1 := by rfl

/-- Euclidean norm $\| \mathbf{1}_d \| = \sqrt{d}$ of the all-ones vector in dimension $d$. -/
theorem norm_onesVec (d : ℕ) : ‖onesVec d‖ = Real.sqrt (d : ℝ) := by
  have hsq : ‖onesVec d‖ ^ 2 = (d : ℝ) := by rw [PiLp.norm_sq_eq_of_L2]; simp
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- Product of closed balls $B(\mathbf{1}_d, r) \times B(\mathbf{1}_d, r)$ in the $L^2$ product
space `WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))`. -/
noncomputable def quarticBallProd (d : ℕ) (r : ℝ) :
    Set (WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :=
  {w | w.fst ∈ Metric.closedBall (onesVec d) r ∧ w.snd ∈ Metric.closedBall (onesVec d) r}

theorem quarticBallProd_def (d : ℕ) (r : ℝ) :
    quarticBallProd d r =
      {w | w.fst ∈ Metric.closedBall (onesVec d) r ∧
        w.snd ∈ Metric.closedBall (onesVec d) r} := by rfl

@[simp, grind =]
theorem mem_quarticBallProd_iff {d : ℕ} {r : ℝ}
    {w : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} :
    w ∈ quarticBallProd d r ↔ ‖w.fst - onesVec d‖ ≤ r ∧ ‖w.snd - onesVec d‖ ≤ r := by
  simp [quarticBallProd_def, Metric.mem_closedBall, dist_eq_norm]

/-- Nonemptiness of `quarticBallProd d r` for $r \ge 0$. -/
theorem nonempty_quarticBallProd (d : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (quarticBallProd d r).Nonempty :=
  ⟨WithLp.toLp 2 (onesVec d, onesVec d), by simp [mem_quarticBallProd_iff, hr]⟩

/-- Compactness of `quarticBallProd d r`. -/
theorem isCompact_quarticBallProd (d : ℕ) (r : ℝ) : IsCompact (quarticBallProd d r) := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ
    (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))
  have himg : e.symm '' (Metric.closedBall (onesVec d) r ×ˢ Metric.closedBall (onesVec d) r) =
      quarticBallProd d r := by
    ext w; simp only [Set.mem_image, Set.mem_prod, quarticBallProd_def, Set.mem_ofPred_eq]
    exact ⟨fun ⟨p, hp, hpw⟩ ↦ by subst hpw; exact hp, fun hw ↦ ⟨(w.fst, w.snd), hw, rfl⟩⟩
  rw [← himg]
  exact ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).image e.symm.continuous

/-- Convexity of `quarticBallProd d r`. -/
theorem convex_quarticBallProd (d : ℕ) (r : ℝ) : Convex ℝ (quarticBallProd d r) :=
  fun _ hx _ hy _ _ ha hb hab ↦ ⟨convex_closedBall (onesVec d) r hx.1 hy.1 ha hb hab,
    convex_closedBall (onesVec d) r hx.2 hy.2 ha hb hab⟩

private lemma norm_onesVec_fifty : ‖onesVec 50‖ = Real.sqrt 50 := by simpa using norm_onesVec 50

/-- In dimension $d = 50$ at radius $r = \sqrt{50}$, $(0, 0) \in \mathrm{quarticBallProd}(50,
\sqrt{50})$. -/
theorem zero_mem_quarticBallProd_fifty :
    (0 : WithLp 2 (EuclideanSpace ℝ (Fin 50) × EuclideanSpace ℝ (Fin 50))) ∈
      quarticBallProd 50 (Real.sqrt 50) := by
  simp [mem_quarticBallProd_iff, norm_onesVec_fifty]

/-- Monotonicity of `quarticMinMaxOp B` on `quarticBallProd 50 (Real.sqrt 50)`. -/
theorem isMonotoneOperatorOn_quarticBallProd_fifty
    (B : EuclideanSpace ℝ (Fin 50) →L[ℝ] EuclideanSpace ℝ (Fin 50)) :
    IsMonotoneOperatorOn (quarticBallProd 50 (Real.sqrt 50)) (quarticMinMaxOp B) :=
  fun x _ y _ ↦ isMonotoneOperatorOn_univ_quarticMinMaxOp B x (Set.mem_univ _) y (Set.mem_univ _)

/-- Sharpness of $\mu = 0$ at radius $r = \sqrt{50}$ in dimension $d = 50$: `quarticMinMaxOp B` is
not $\mu$-strongly monotone on `quarticBallProd 50 (Real.sqrt 50)` for any $\mu > 0$. -/
theorem not_isStronglyMonotoneOperatorOn_quarticBallProd_fifty
    (B : EuclideanSpace ℝ (Fin 50) →L[ℝ] EuclideanSpace ℝ (Fin 50)) {μ : ℝ} (hμ : 0 < μ) :
    ¬ IsStronglyMonotoneOperatorOn (quarticBallProd 50 (Real.sqrt 50)) μ (quarticMinMaxOp B) := by
  intro hsm
  let t : ℝ := min 1 (Real.sqrt (μ / 100))
  have ht_pos : 0 < t := lt_min zero_lt_one (Real.sqrt_pos.mpr (by positivity))
  have ht_le1 : t ≤ 1 := min_le_left _ _
  let x : WithLp 2 (EuclideanSpace ℝ (Fin 50) × EuclideanSpace ℝ (Fin 50)) :=
    WithLp.toLp 2 (t • onesVec 50, 0)
  have hx_mem : x ∈ quarticBallProd 50 (Real.sqrt 50) := by
    rw [mem_quarticBallProd_iff]
    refine ⟨?_, by simp [x, norm_onesVec_fifty]⟩
    change ‖t • onesVec 50 - onesVec 50‖ ≤ Real.sqrt 50
    rw [show t • onesVec 50 - onesVec 50 = (t - 1) • onesVec 50 by rw [sub_smul, one_smul],
      norm_smul, norm_onesVec_fifty, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    nlinarith [Real.sqrt_nonneg 50]
  have hstep := isStronglyMonotoneOperatorOn_iff.mp hsm x hx_mem 0 zero_mem_quarticBallProd_fifty
  have hF0 : quarticMinMaxOp B 0 = 0 := by
    refine withLp2_prod_ext ?_ ?_ <;> simp [quarticMinMaxOp_apply_fst, quarticMinMaxOp_apply_snd]
  rw [hF0, sub_zero, sub_zero, inner_quarticMinMaxOp_self] at hstep
  have ht1_sq : ‖t • onesVec 50‖ ^ 2 = 50 * t ^ 2 := by
    rw [norm_smul, norm_onesVec_fifty, Real.norm_of_nonneg ht_pos.le, mul_pow,
      Real.sq_sqrt (by norm_num)]; ring
  have hx_norm : ‖x‖ ^ 2 = 50 * t ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖t • onesVec 50‖ ^ 2 + ‖(0 : EuclideanSpace ℝ (Fin 50))‖ ^ 2 = 50 * t ^ 2
    rw [ht1_sq, norm_zero]; ring
  have hx1_norm : ‖x.fst‖ ^ 4 + ‖x.snd‖ ^ 4 = 2500 * t ^ 4 := by
    change ‖t • onesVec 50‖ ^ 4 + ‖(0 : EuclideanSpace ℝ (Fin 50))‖ ^ 4 = 2500 * t ^ 4
    rw [norm_zero, show ‖t • onesVec 50‖ ^ 4 + (0 : ℝ) ^ 4 = (‖t • onesVec 50‖ ^ 2) ^ 2 by ring,
      ht1_sq]; ring
  rw [hx_norm, hx1_norm] at hstep
  have ht_sq : t ^ 2 ≤ μ / 100 :=
    (pow_le_pow_left₀ ht_pos.le (min_le_right 1 _) 2).trans_eq (Real.sq_sqrt (by positivity))
  nlinarith [sq_pos_of_pos ht_pos]

/-- At radius $r = 3$ in dimension $d = 50$, `quarticMinMaxOp B` is $(\sqrt{50} - 3)^2$-strongly
monotone on `quarticBallProd 50 3`. -/
theorem isStronglyMonotoneOperatorOn_quarticBallProd_fifty_three
    (B : EuclideanSpace ℝ (Fin 50) →L[ℝ] EuclideanSpace ℝ (Fin 50)) :
    IsStronglyMonotoneOperatorOn (quarticBallProd 50 3) ((Real.sqrt 50 - 3) ^ 2)
      (quarticMinMaxOp B) := by
  have hball : ∀ u ∈ Metric.closedBall (onesVec 50) 3, (Real.sqrt 50 - 3) ^ 2 ≤ ‖u‖ ^ 2 := by
    intro u hu
    rw [Metric.mem_closedBall, dist_eq_norm] at hu
    have hsqrt_gt : (3 : ℝ) < Real.sqrt 50 := lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _)
      (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
    have htri : ‖onesVec 50‖ ≤ ‖u‖ + ‖u - onesVec 50‖ := by
      simpa using norm_sub_le u (u - onesVec 50)
    rw [norm_onesVec_fifty] at htri
    exact pow_le_pow_left₀ (by linarith) (by linarith) 2
  exact isStronglyMonotoneOperatorOn_quarticMinMaxOp B hball hball

/-- Numerical strong monotonicity bound $\mu = 1657 / 100 = 16.57 \le (\sqrt{50} - 3)^2$ on
`quarticBallProd 50 3`. -/
theorem isStronglyMonotoneOperatorOn_quarticBallProd_fifty_three_numeric
    (B : EuclideanSpace ℝ (Fin 50) →L[ℝ] EuclideanSpace ℝ (Fin 50)) :
    IsStronglyMonotoneOperatorOn (quarticBallProd 50 3) (1657 / 100) (quarticMinMaxOp B) := by
  have hsm := isStronglyMonotoneOperatorOn_quarticBallProd_fifty_three B
  have h6sqrt : 6 * Real.sqrt 50 ≤ 4243 / 100 := le_of_sq_le_sq (by norm_num)
    (by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num)
  have h1657 : (1657 / 100 : ℝ) ≤ (Real.sqrt 50 - 3) ^ 2 := by
    have h50 : Real.sqrt 50 ^ 2 = 50 := Real.sq_sqrt (by norm_num)
    linarith [show (Real.sqrt 50 - 3) ^ 2 = 59 - 6 * Real.sqrt 50 by linear_combination h50]
  rw [isStronglyMonotoneOperatorOn_iff] at hsm ⊢
  exact fun x hx y hy ↦ (mul_le_mul_of_nonneg_right h1657 (sq_nonneg _)).trans (hsm x hx y hy)

/-- Unique existence of the saddle-point variational inequality solution on `quarticBallProd 50 3`
for any continuous linear coupling `B`. -/
theorem existsUnique_isVariationalInequalitySol_quarticBallProd_fifty_three
    (B : EuclideanSpace ℝ (Fin 50) →L[ℝ] EuclideanSpace ℝ (Fin 50)) :
    ∃! wStar, IsVariationalInequalitySol (quarticBallProd 50 3) (quarticMinMaxOp B) wStar := by
  obtain ⟨wStar, hwStar⟩ := exists_isVariationalInequalitySol_of_compact_convex
    (nonempty_quarticBallProd 50 (by norm_num)) (isCompact_quarticBallProd 50 3)
    (convex_quarticBallProd 50 3) (continuous_quarticMinMaxOp B).continuousOn
  have hstrict := (isStronglyMonotoneOperatorOn_quarticBallProd_fifty_three_numeric B
    ).isStrictlyMonotoneOperatorOn (by norm_num)
  exact ⟨wStar, hwStar, fun y hy ↦
    eq_of_isVariationalInequalitySol_of_isStrictlyMonotoneOperatorOn hstrict hy hwStar⟩

end QuarticMinMax

end Papers.arxiv_2610_16886

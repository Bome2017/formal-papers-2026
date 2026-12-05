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

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2607_17313.ErrorMixedSchemes

import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Joint Coercivity: Connected Graphs and Full-Angle CT (`arXiv:2607.17313v1`, Appendix A)

Lower edge-weight bound $\omega_* = \exp(-B_{\mathrm{c}}^2 / \sigma^2)$, Dirichlet-form comparison,
finite-dimensional joint coercivity on connected graphs (Remark A.1), continuous Radon
polar-coordinate Plancherel identity, and dimension-free joint coercivity for full-angle
computed
tomography (Proposition A.3).

## Main declarations

- **Lower weight bound & Dirichlet form comparison**:
  `Papers.arxiv_2607_17313.minEdgeWeight`,
  `Papers.arxiv_2607_17313.minEdgeWeight_pos`,
  `Papers.arxiv_2607_17313.minEdgeWeight_le_one`,
  `Papers.arxiv_2607_17313.minEdgeWeight_le_gaussianWeight`,
  `Papers.arxiv_2607_17313.dirichletForm_ge_minEdgeWeight`.
- **Remark A.1**:
  `Papers.arxiv_2607_17313.ker_gaussianLaplacian_eq_span_ones`,
  `Papers.arxiv_2607_17313.ker_inf_ker_gaussianLaplacian_eq_bot_of_connected`,
  `Papers.arxiv_2607_17313.exists_jointCoercivity_of_connected`.
- **Subsection A.2 & Proposition A.3**:
  `Papers.arxiv_2607_17313.integral_Ioc_pi_mul_abs_eq_integral_prod`,
  `Papers.arxiv_2607_17313.radon_plancherel_polar_identity`,
  `Papers.arxiv_2607_17313.jointCoercivity_of_radon_lower_bound`.

## Source correspondence

Corresponds to `iterated_graph_Laplacian.tex` Appendix A: Remark A.1,
Subsection A.2, and
Proposition A.3.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Set

namespace Papers.arxiv_2607_17313

/-! ### 1. Lower Edge-Weight Bound and Dirichlet-Form Comparison -/

section LowerWeight

/-- Uniform lower bound $\omega_* = \exp(-B_{\mathrm{c}}^2 / \sigma^2)$ on edge weights in
Appendix A. -/
noncomputable def minEdgeWeight (Bc σ : ℝ) : ℝ :=
  Real.exp (-(Bc ^ 2 / σ ^ 2))

/-- Definitional expansion of `minEdgeWeight`. -/
lemma minEdgeWeight_def (Bc σ : ℝ) :
    minEdgeWeight Bc σ = Real.exp (-(Bc ^ 2 / σ ^ 2)) := rfl

/-- Strict positivity $0 < \omega_*$ for all $B_{\mathrm{c}}, \sigma \in \mathbb{R}$. -/
lemma minEdgeWeight_pos (Bc σ : ℝ) : 0 < minEdgeWeight Bc σ :=
  Real.exp_pos _

/-- Upper bound $\omega_* \le 1$. -/
lemma minEdgeWeight_le_one (Bc σ : ℝ) : minEdgeWeight Bc σ ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (sq_nonneg Bc) (sq_nonneg σ)))

/-- Uniform lower bound $\omega_* \le \omega_z(i, j)$ on every edge $i \sim j$ and every reference
image $z \in \mathbb{R}^P$ when $0 \le B_{\mathrm{c}}$. -/
theorem minEdgeWeight_le_gaussianWeight {P : Type*} {G : SimpleGraph P} {Bc : ℝ}
    (hBc : 0 ≤ Bc) (σ : ℝ) (z : P → ℝ) {i j : P} (hadj : G.Adj i j) :
    minEdgeWeight Bc σ ≤ gaussianWeight G Bc σ z i j := by
  rw [minEdgeWeight_def, gaussianWeight_of_adj Bc σ z hadj]
  have hsq : contrastCap Bc (z i) (z j) ^ 2 ≤ Bc ^ 2 := by
    have hcap := contrastCap_le_Bc Bc (z i) (z j)
    have hnn := contrastCap_nonneg hBc (z i) (z j)
    calc contrastCap Bc (z i) (z j) ^ 2
        = contrastCap Bc (z i) (z j) * contrastCap Bc (z i) (z j) := sq _
      _ ≤ Bc * Bc := mul_self_le_mul_self hnn hcap
      _ = Bc ^ 2 := (sq Bc).symm
  have hdiv : -(Bc ^ 2 / σ ^ 2) ≤ -(contrastCap Bc (z i) (z j) ^ 2 / σ ^ 2) :=
    neg_le_neg (div_le_div_of_nonneg_right hsq (sq_nonneg σ))
  rw [neg_div]
  exact Real.exp_le_exp.mpr hdiv

/-- Unweighted graph adjacency weight $\mathbf{1}_{i \sim j}$. -/
def unitGraphWeight {P : Type*} (G : SimpleGraph P) [DecidableRel G.Adj] (i j : P) : ℝ :=
  if G.Adj i j then 1 else 0

/-- Definitional expansion of `unitGraphWeight`. -/
lemma unitGraphWeight_def {P : Type*} (G : SimpleGraph P) [DecidableRel G.Adj] (i j : P) :
    unitGraphWeight G i j = if G.Adj i j then 1 else 0 := rfl

/-- Dirichlet-form comparison $\omega_* \langle L_G u, u \rangle \le \langle \Delta_z u, u \rangle$
for every $z, u \in \mathbb{R}^P$. -/
theorem dirichletForm_ge_minEdgeWeight {P : Type*} [Fintype P] (G : SimpleGraph P)
    [DecidableRel G.Adj] {Bc : ℝ} (hBc : 0 ≤ Bc) (σ : ℝ) (z u : P → ℝ) :
    minEdgeWeight Bc σ * normInner (graphLaplacian (unitGraphWeight G) u) u ≤
      normInner (gaussianLaplacian G Bc σ z u) u := by
  have hunweighted_symm : ∀ i j : P, unitGraphWeight G i j = unitGraphWeight G j i := by
    intro i j
    simp only [unitGraphWeight, G.adj_comm]
  rw [gaussianLaplacian_def, normInner_graphLaplacian_self hunweighted_symm,
    normInner_graphLaplacian_self (gaussianWeight_symm G Bc σ z)]
  have hpref_nn : 0 ≤ (1 : ℝ) / (2 * (Fintype.card P : ℝ)) := by positivity
  calc minEdgeWeight Bc σ *
        ((∑ i : P, ∑ j : P, unitGraphWeight G i j * (u i - u j) ^ 2) /
          (2 * (Fintype.card P : ℝ)))
      = (1 / (2 * (Fintype.card P : ℝ))) *
          ∑ i : P, ∑ j : P, (minEdgeWeight Bc σ * unitGraphWeight G i j) * (u i - u j) ^ 2 := by
        rw [one_div, div_eq_mul_inv, mul_comm (∑ i : P, _),
          mul_left_comm (minEdgeWeight Bc σ) (2 * (Fintype.card P : ℝ))⁻¹]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ ≤ (1 / (2 * (Fintype.card P : ℝ))) *
          ∑ i : P, ∑ j : P, gaussianWeight G Bc σ z i j * (u i - u j) ^ 2 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) hpref_nn
        refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        by_cases hadj : G.Adj i j
        · simp only [unitGraphWeight, hadj, ↓reduceIte, mul_one]
          exact minEdgeWeight_le_gaussianWeight hBc σ z hadj
        · simp only [unitGraphWeight, hadj, ↓reduceIte, mul_zero]
          exact gaussianWeight_nonneg G Bc σ z i j
    _ = (∑ i : P, ∑ j : P, gaussianWeight G Bc σ z i j * (u i - u j) ^ 2) /
          (2 * (Fintype.card P : ℝ)) := by ring

end LowerWeight

/-! ### 2. Finite-Dimensional Coercivity on Connected Graphs (Remark A.1) -/

section ConnectedCoercivity

private lemma walk_const_of_adj {P : Type*} {G : SimpleGraph P} {u : P → ℝ}
    (hadj_eq : ∀ a b : P, G.Adj a b → u a = u b) {i j : P} (p : G.Walk i j) :
    u i = u j := by
  induction p with
  | nil => rfl
  | cons h _ ih => exact (hadj_eq _ _ h).trans ih

/-- On a connected graph $G$, $\ker(\Delta_z) = \mathrm{span}\{\mathbf{1}\}$ for every
reference image $z \in \mathbb{R}^P$ (Remark A.1). -/
theorem ker_gaussianLaplacian_eq_span_ones {P : Type*} [Fintype P] [Nonempty P]
    {G : SimpleGraph P} (hconn : G.Connected) {Bc : ℝ} (hBc : 0 ≤ Bc) (σ : ℝ) (z : P → ℝ) :
    LinearMap.ker (gaussianLaplacian G Bc σ z) =
      Submodule.span ℝ ({fun _ : P ↦ (1 : ℝ)} : Set (P → ℝ)) := by
  apply le_antisymm
  · intro u hu
    rw [LinearMap.mem_ker] at hu
    have hdir : normInner (gaussianLaplacian G Bc σ z u) u = 0 := by
      rw [hu, normInner_apply]
      simp
    rw [gaussianLaplacian_def, normInner_graphLaplacian_self (gaussianWeight_symm G Bc σ z)] at hdir
    have hcard_pos : (0 : ℝ) < 2 * (Fintype.card P : ℝ) := by
      have : 0 < Fintype.card P := Fintype.card_pos
      positivity
    have hsum_zero : ∑ i : P, ∑ j : P, gaussianWeight G Bc σ z i j * (u i - u j) ^ 2 = 0 :=
      (div_eq_zero_iff.mp hdir).resolve_right hcard_pos.ne'
    have hterm_nn : ∀ i j : P, 0 ≤ gaussianWeight G Bc σ z i j * (u i - u j) ^ 2 :=
      fun i j ↦ mul_nonneg (gaussianWeight_nonneg G Bc σ z i j) (sq_nonneg _)
    have hadj_eq : ∀ i j : P, G.Adj i j → u i = u j := by
      intro i j hadj
      have hi_zero := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
        Finset.sum_nonneg fun b _ ↦ hterm_nn a b).mp hsum_zero i (Finset.mem_univ i)
      have hij_zero := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ hterm_nn i b).mp hi_zero
        j (Finset.mem_univ j)
      rcases mul_eq_zero.mp hij_zero with hw | hsq
      · exfalso
        exact (minEdgeWeight_pos Bc σ).ne'
          (le_antisymm (hw ▸ minEdgeWeight_le_gaussianWeight hBc σ z hadj)
            (minEdgeWeight_pos Bc σ).le)
      · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    obtain ⟨i₀⟩ := ‹Nonempty P›
    have hall : u = (u i₀) • (fun _ : P ↦ (1 : ℝ)) := by
      ext i
      obtain ⟨p⟩ := hconn i i₀
      simp only [Pi.smul_apply, smul_eq_mul, mul_one]
      exact walk_const_of_adj hadj_eq p
    rw [hall]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
    ext i
    simp only [gaussianLaplacian_apply, sub_self, mul_zero, Finset.sum_const_zero, Pi.zero_apply]

/-- If $G$ is connected and $K \mathbf{1} \ne 0$, then
$\ker K \cap \ker \Delta_z = \{\mathbf{0}\}$ for every $z \in \mathbb{R}^P$
(Remark A.1). -/
theorem ker_inf_ker_gaussianLaplacian_eq_bot_of_connected {P Y : Type*} [Fintype P] [Nonempty P]
    [AddCommMonoid Y] [Module ℝ Y] {G : SimpleGraph P} (hconn : G.Connected)
    {Bc : ℝ} (hBc : 0 ≤ Bc) (σ : ℝ) (K : (P → ℝ) →ₗ[ℝ] Y)
    (hK1 : K (fun _ : P ↦ (1 : ℝ)) ≠ 0) (z : P → ℝ) :
    LinearMap.ker K ⊓ LinearMap.ker (gaussianLaplacian G Bc σ z) = ⊥ := by
  rw [eq_bot_iff]
  intro u hu
  rcases hu with ⟨huK, huL⟩
  change u ∈ LinearMap.ker K at huK
  change u ∈ LinearMap.ker (gaussianLaplacian G Bc σ z) at huL
  rw [ker_gaussianLaplacian_eq_span_ones hconn hBc σ z, Submodule.mem_span_singleton] at huL
  obtain ⟨c, rfl⟩ := huL
  rw [LinearMap.mem_ker, map_smul, smul_eq_zero] at huK
  rcases huK with rfl | h0
  · simp
  · exact absurd h0 hK1

/-- Existence of a $z$-uniform joint coercivity constant $C_{J, N} > 0$ at any fixed finite
discretization level when $G$ is connected and $K \mathbf{1} \ne 0$
(Remark A.1). -/
theorem exists_jointCoercivity_of_connected {P Y : Type*} [Fintype P] [Nonempty P]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {G : SimpleGraph P} (hconn : G.Connected)
    {Bc : ℝ} (hBc : 0 ≤ Bc) (σ : ℝ) {q : ℝ} (hq : 1 ≤ q)
    (K : (P → ℝ) →ₗ[ℝ] Y) (hK1 : K (fun _ : P ↦ (1 : ℝ)) ≠ 0) :
    ∃ CJ MK : ℝ, JointCoercivity G Bc σ q K CJ MK := by
  classical
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  let R : ℝ := (Fintype.card P : ℝ) ^ (1 / 2 : ℝ)
  let S : Set (P → ℝ) := Metric.closedBall (0 : P → ℝ) R ∩ {u | normQ 2 u = 1}
  have hS_compact : IsCompact S :=
    (isCompact_closedBall (0 : P → ℝ) R).inter_right
      (isClosed_eq (continuous_normQ (by norm_num : (0 : ℝ) < 2)) continuous_const)
  have hmem_S_of_normQ : ∀ u : P → ℝ, normQ 2 u = 1 → u ∈ S := by
    intro u hu
    refine ⟨?_, hu⟩
    rw [mem_closedBall_zero_iff, ← normInfty_eq_norm]
    have hle := normInfty_le_card_rpow_mul_normQ (by norm_num : (0 : ℝ) < 2) u
    rw [hu, mul_one] at hle
    exact hle
  have hones_norm : normQ 2 (fun _ : P ↦ (1 : ℝ)) = 1 := by
    have hcard : (0 : ℝ) < Fintype.card P := Nat.cast_pos.mpr Fintype.card_pos
    have hsum : (∑ _ : P, (1 : ℝ) ^ 2) / (Fintype.card P : ℝ) = 1 := by
      simp [hcard.ne']
    have hsq : normQ 2 (fun _ : P ↦ (1 : ℝ)) ^ 2 = 1 ^ 2 := by
      rw [normQ_two_sq_eq, hsum, one_pow]
    exact (sq_eq_sq₀ (normQ_nonneg 2 _) zero_le_one).mp hsq
  have hS_ne : S.Nonempty := ⟨_, hmem_S_of_normQ _ hones_norm⟩
  obtain ⟨u_max, _, hu_max⟩ := hS_compact.exists_isMaxOn hS_ne
    ((K.continuous_of_finiteDimensional).norm.continuousOn)
  let MK : ℝ := max ‖K u_max‖ 1
  have hMK_pos : 0 < MK := zero_lt_one.trans_le (le_max_right _ _)
  let f : (P → ℝ) → ℝ := fun u ↦
    ‖K u‖ + minEdgeWeight Bc σ * normInner (graphLaplacian (unitGraphWeight G) u) u
  have hf_cont : Continuous f := by
    refine (K.continuous_of_finiteDimensional.norm).add (continuous_const.mul ?_)
    have hL_cont : Continuous (graphLaplacian (unitGraphWeight G)) :=
      (graphLaplacian (unitGraphWeight G)).continuous_of_finiteDimensional
    simp_rw [normInner_apply]
    exact (continuous_finsetSum Finset.univ fun i _ ↦
      ((continuous_apply i).comp hL_cont).mul (continuous_apply i)).div_const _
  obtain ⟨u_min, hu_min_mem, hu_min⟩ := hS_compact.exists_isMinOn hS_ne hf_cont.continuousOn
  have hf_pos : 0 < f u_min := by
    have h1 : 0 ≤ ‖K u_min‖ := norm_nonneg _
    have hunw_symm : ∀ i j : P, unitGraphWeight G i j = unitGraphWeight G j i :=
      fun i j ↦ by simp only [unitGraphWeight, G.adj_comm]
    have hdir_nn : 0 ≤ normInner (graphLaplacian (unitGraphWeight G) u_min) u_min := by
      rw [normInner_graphLaplacian_self hunw_symm]
      refine div_nonneg (Finset.sum_nonneg fun i _ ↦
        Finset.sum_nonneg fun j _ ↦ mul_nonneg ?_ (sq_nonneg _)) (by positivity)
      by_cases hadj : G.Adj i j <;> simp [unitGraphWeight, hadj]
    have hf_nn : 0 ≤ f u_min := add_nonneg h1 (mul_nonneg (minEdgeWeight_pos Bc σ).le hdir_nn)
    refine lt_of_le_of_ne hf_nn (fun hzero ↦ ?_)
    have hzero' : f u_min = 0 := hzero.symm
    have hKu : K u_min = 0 := by
      have : ‖K u_min‖ ≤ 0 := by
        have := mul_nonneg (minEdgeWeight_pos Bc σ).le hdir_nn
        dsimp only [f] at hzero'
        linarith
      exact norm_le_zero_iff.mp this
    have hdir0 : normInner (graphLaplacian (unitGraphWeight G) u_min) u_min = 0 := by
      dsimp only [f] at hzero'
      rw [hKu, norm_zero, zero_add] at hzero'
      exact (mul_eq_zero.mp hzero').resolve_left (minEdgeWeight_pos Bc σ).ne'
    have hLu : gaussianLaplacian G Bc σ 0 u_min = 0 := by
      rw [normInner_graphLaplacian_self hunw_symm] at hdir0
      have hcard_pos : (0 : ℝ) < 2 * (Fintype.card P : ℝ) := by
        have : 0 < Fintype.card P := Fintype.card_pos
        positivity
      have hsum0 : ∑ i : P, ∑ j : P, unitGraphWeight G i j * (u_min i - u_min j) ^ 2 = 0 :=
        (div_eq_zero_iff.mp hdir0).resolve_right hcard_pos.ne'
      ext i
      simp only [gaussianLaplacian_apply, Pi.zero_apply]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hadj : G.Adj i j
      · have hterm_nn : ∀ a b : P, 0 ≤ unitGraphWeight G a b * (u_min a - u_min b) ^ 2 :=
          fun a b ↦ mul_nonneg
            (by by_cases h : G.Adj a b <;> simp [unitGraphWeight, h]) (sq_nonneg _)
        have hi0 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
          Finset.sum_nonneg fun b _ ↦ hterm_nn a b).mp hsum0 i (Finset.mem_univ i)
        have hij0 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ hterm_nn i b).mp hi0
          j (Finset.mem_univ j)
        simp only [unitGraphWeight, hadj, ↓reduceIte, one_mul, sq_eq_zero_iff, sub_eq_zero] at hij0
        rw [hij0, sub_self, mul_zero]
      · rw [gaussianWeight_of_not_adj Bc σ 0 hadj, zero_mul]
    have hbot := ker_inf_ker_gaussianLaplacian_eq_bot_of_connected hconn hBc σ K hK1 0
    have hu0 : u_min = 0 := by
      have hmem : u_min ∈ LinearMap.ker K ⊓ LinearMap.ker (gaussianLaplacian G Bc σ 0) :=
        ⟨LinearMap.mem_ker.mpr hKu, LinearMap.mem_ker.mpr hLu⟩
      rw [hbot] at hmem
      exact (Submodule.mem_bot ℝ).mp hmem
    have hnorm1 : normQ 2 u_min = 1 := hu_min_mem.2
    rw [hu0, normQ_zero (by norm_num : (0 : ℝ) < 2)] at hnorm1
    exact zero_ne_one hnorm1
  let Ccard : ℝ := (Fintype.card P : ℝ)
  let CJ : ℝ := max 1 Ccard / f u_min
  have hCJ_pos : 0 < CJ := div_pos (zero_lt_one.trans_le (le_max_left _ _)) hf_pos
  refine ⟨CJ, MK, hCJ_pos, hMK_pos, ?_, ?_⟩
  · intro u
    by_cases hu : u = 0
    · rw [hu, map_zero, norm_zero, normQ_zero (by norm_num : (0 : ℝ) < 2), mul_zero]
    · have hnu_pos : 0 < normQ 2 u := (normQ_pos_iff (by norm_num : (0 : ℝ) < 2)).mpr hu
      let v : P → ℝ := (normQ 2 u)⁻¹ • u
      have hv_norm : normQ 2 v = 1 := by
        rw [normQ_smul (by norm_num : (0 : ℝ) < 2), abs_of_nonneg (inv_nonneg.mpr hnu_pos.le),
          inv_mul_cancel₀ hnu_pos.ne']
      have hKv : ‖K v‖ ≤ MK := (hu_max (hmem_S_of_normQ v hv_norm)).trans (le_max_left _ _)
      have hu_eq : u = normQ 2 u • v := by
        simp only [v, smul_smul, mul_inv_cancel₀ hnu_pos.ne', one_smul]
      calc ‖K u‖ = ‖K (normQ 2 u • v)‖ := by rw [← hu_eq]
        _ = normQ 2 u * ‖K v‖ := by
            rw [map_smul, norm_smul, Real.norm_of_nonneg hnu_pos.le]
        _ ≤ normQ 2 u * MK := mul_le_mul_of_nonneg_left hKv hnu_pos.le
        _ = MK * normQ 2 u := mul_comm _ _
  · intro u z
    by_cases hu : u = 0
    · rw [hu, map_zero, norm_zero, map_zero, normQ_zero hq0, normQ_zero (by norm_num : (0 : ℝ) < 2),
        add_zero, mul_zero]
    · have hnu_pos : 0 < normQ 2 u := (normQ_pos_iff (by norm_num : (0 : ℝ) < 2)).mpr hu
      let v : P → ℝ := (normQ 2 u)⁻¹ • u
      have hv_norm : normQ 2 v = 1 := by
        rw [normQ_smul (by norm_num : (0 : ℝ) < 2), abs_of_nonneg (inv_nonneg.mpr hnu_pos.le),
          inv_mul_cancel₀ hnu_pos.ne']
      have hv_min : f u_min ≤ f v := hu_min (hmem_S_of_normQ v hv_norm)
      have hLv_two_le : normQ 2 (gaussianLaplacian G Bc σ z v) ≤
          Ccard * normQ q (gaussianLaplacian G Bc σ z v) := by
        have h1 := normQ_le_normInfty (by norm_num : (0 : ℝ) < 2) (gaussianLaplacian G Bc σ z v)
        have h2 := normInfty_le_card_rpow_mul_normQ zero_lt_one (gaussianLaplacian G Bc σ z v)
        rw [div_self one_ne_zero, Real.rpow_one] at h2
        exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left
          (normQ_le_normQ zero_lt_one hq _) (Nat.cast_nonneg _)))
      have hdir_le : minEdgeWeight Bc σ * normInner (graphLaplacian (unitGraphWeight G) v) v ≤
          Ccard * normQ q (gaussianLaplacian G Bc σ z v) := by
        calc minEdgeWeight Bc σ * normInner (graphLaplacian (unitGraphWeight G) v) v
            ≤ normInner (gaussianLaplacian G Bc σ z v) v :=
              dirichletForm_ge_minEdgeWeight G hBc σ z v
          _ ≤ |normInner (gaussianLaplacian G Bc σ z v) v| := le_abs_self _
          _ ≤ normQ 2 (gaussianLaplacian G Bc σ z v) * normQ 2 v := abs_normInner_le _ _
          _ = normQ 2 (gaussianLaplacian G Bc σ z v) := by rw [hv_norm, mul_one]
          _ ≤ Ccard * normQ q (gaussianLaplacian G Bc σ z v) := hLv_two_le
      have hfv_le : f v ≤ max 1 Ccard * (‖K v‖ + normQ q (gaussianLaplacian G Bc σ z v)) := by
        dsimp only [f]
        have h1 : ‖K v‖ ≤ max 1 Ccard * ‖K v‖ :=
          le_mul_of_one_le_left (norm_nonneg _) (le_max_left 1 Ccard)
        have h2 : Ccard * normQ q (gaussianLaplacian G Bc σ z v) ≤
            max 1 Ccard * normQ q (gaussianLaplacian G Bc σ z v) :=
          mul_le_mul_of_nonneg_right (le_max_right 1 Ccard) (normQ_nonneg q _)
        linarith
      have hv_bound : 1 ≤ CJ * (‖K v‖ + normQ q (gaussianLaplacian G Bc σ z v)) := by
        dsimp only [CJ]
        rw [div_mul_eq_mul_div, one_le_div hf_pos]
        exact hv_min.trans hfv_le
      have hu_eq : u = normQ 2 u • v := by
        simp only [v, smul_smul, mul_inv_cancel₀ hnu_pos.ne', one_smul]
      have hKv_eq : ‖K u‖ = normQ 2 u * ‖K v‖ := by
        conv_lhs => rw [hu_eq]
        rw [map_smul, norm_smul, Real.norm_of_nonneg hnu_pos.le]
      have hLv_eq : normQ q (gaussianLaplacian G Bc σ z u) =
          normQ 2 u * normQ q (gaussianLaplacian G Bc σ z v) := by
        conv_lhs => rw [hu_eq]
        rw [map_smul, normQ_smul hq0, abs_of_nonneg hnu_pos.le]
      rw [hKv_eq, hLv_eq]
      calc normQ 2 u = normQ 2 u * 1 := (mul_one _).symm
        _ ≤ normQ 2 u * (CJ * (‖K v‖ + normQ q (gaussianLaplacian G Bc σ z v))) :=
            mul_le_mul_of_nonneg_left hv_bound hnu_pos.le
        _ = CJ * (normQ 2 u * ‖K v‖ + normQ 2 u * normQ q (gaussianLaplacian G Bc σ z v)) := by
            ring

end ConnectedCoercivity

/-! ### 3. Full-Angle Radon Plancherel Identity and Proposition A.3 -/

section FullAngleCT

/-- Polar-coordinate change of variables over half-angles $(0, \pi]$ and signed radii
$\rho \in \mathbb{R}$ (Subsection A.2):
$$\int_0^\pi \int_{-\infty}^\infty |\rho|\,F(\rho \cos\theta, \rho \sin\theta)\,d\rho\,d\theta
  = \int_{\mathbb{R}^2} F(\xi)\,d\xi.$$ -/
theorem integral_Ioc_pi_mul_abs_eq_integral_prod {F : ℝ × ℝ → ℝ} (hF : Integrable F) :
    (∫ θ in Ioc (0 : ℝ) Real.pi, ∫ ρ : ℝ, |ρ| * F (ρ * Real.cos θ, ρ * Real.sin θ)) =
      ∫ ξ : ℝ × ℝ, F ξ := by
  let U : Set (ℝ × ℝ) := ({(0 : ℝ)}ᶜ) ×ˢ Ioo (0 : ℝ) Real.pi
  have hU_meas : MeasurableSet U :=
    (measurableSet_singleton (0 : ℝ)).compl.prod measurableSet_Ioo
  have hψ_inj : Set.InjOn polarCoord.symm U := by
    rintro ⟨ρ₁, θ₁⟩ ⟨hρ₁, hθ₁⟩ ⟨ρ₂, θ₂⟩ ⟨hρ₂, hθ₂⟩ heq
    simp only [mem_compl_iff, mem_singleton_iff] at hρ₁ hρ₂
    simp only [polarCoord_symm_apply, Prod.mk.injEq] at heq
    have hsin₁ : 0 < Real.sin θ₁ := Real.sin_pos_of_mem_Ioo hθ₁
    have hsin₂ : 0 < Real.sin θ₂ := Real.sin_pos_of_mem_Ioo hθ₂
    have hsq_eq : ρ₁ ^ 2 = ρ₂ ^ 2 := by
      calc ρ₁ ^ 2 = (ρ₁ * Real.cos θ₁) ^ 2 + (ρ₁ * Real.sin θ₁) ^ 2 := by
            rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]
        _ = (ρ₂ * Real.cos θ₂) ^ 2 + (ρ₂ * Real.sin θ₂) ^ 2 := by rw [heq.1, heq.2]
        _ = ρ₂ ^ 2 := by
            rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]
    have hsign : (0 < ρ₁ ↔ 0 < ρ₂) := by
      constructor
      · intro hp₁
        have hpos : 0 < ρ₂ * Real.sin θ₂ := heq.2 ▸ mul_pos hp₁ hsin₁
        exact pos_of_mul_pos_left hpos hsin₂.le
      · intro hp₂
        have hpos : 0 < ρ₁ * Real.sin θ₁ := heq.2.symm ▸ mul_pos hp₂ hsin₂
        exact pos_of_mul_pos_left hpos hsin₁.le
    have hρ_eq : ρ₁ = ρ₂ := by
      rcases lt_or_gt_of_ne hρ₁ with hn₁ | hp₁
      · have hn₂ : ρ₂ < 0 := lt_of_le_of_ne (le_of_not_gt (hsign.not.mp (not_lt.mpr hn₁.le))) hρ₂
        have hpos_eq : (-ρ₁) ^ 2 = (-ρ₂) ^ 2 := by simpa only [neg_sq] using hsq_eq
        have hneg_eq : -ρ₁ = -ρ₂ :=
          (sq_eq_sq₀ (neg_nonneg.mpr hn₁.le) (neg_nonneg.mpr hn₂.le)).mp hpos_eq
        linarith
      · have hp₂ : 0 < ρ₂ := hsign.mp hp₁
        exact (sq_eq_sq₀ hp₁.le hp₂.le).mp hsq_eq
    have hcos_eq : Real.cos θ₁ = Real.cos θ₂ :=
      mul_left_cancel₀ hρ₁ (heq.1.trans (by rw [hρ_eq]))
    exact Prod.ext hρ_eq (Real.injOn_cos ⟨hθ₁.1.le, hθ₁.2.le⟩ ⟨hθ₂.1.le, hθ₂.2.le⟩ hcos_eq)
  have hψ_img : polarCoord.symm '' U = {ξ : ℝ × ℝ | ξ.2 ≠ 0} := by
    ext ⟨x, y⟩
    simp only [mem_image, U, mem_prod, polarCoord_symm_apply, Prod.mk.injEq, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨ρ, θ⟩, ⟨hρ, hθ⟩, _, rfl⟩
      rw [mem_compl_iff, mem_singleton_iff] at hρ
      exact mul_ne_zero hρ (Real.sin_pos_of_mem_Ioo hθ).ne'
    · intro hy
      let r : ℝ := Real.sqrt (x ^ 2 + y ^ 2)
      have hr_pos : 0 < r :=
        Real.sqrt_pos.mpr (by linarith [sq_nonneg x, sq_pos_of_ne_zero hy])
      have hlt : |x| < r := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_lt_sqrt (sq_nonneg x) (by linarith [sq_pos_of_ne_zero hy])
      rw [abs_lt] at hlt
      rcases lt_or_gt_of_ne hy with hyn | hyp
      · have hdiv_mem : (-x) / r ∈ Ioo (-1 : ℝ) 1 := by
          refine ⟨(lt_div_iff₀ hr_pos).mpr (by linarith [hlt.2]),
            (div_lt_iff₀ hr_pos).mpr (by linarith [hlt.1])⟩
        let θ : ℝ := Real.arccos ((-x) / r)
        have hθ_mem : θ ∈ Ioo (0 : ℝ) Real.pi :=
          ⟨Real.arccos_pos.mpr hdiv_mem.2, Real.arccos_lt_pi.mpr hdiv_mem.1⟩
        have hcos_θ : Real.cos θ = (-x) / r :=
          Real.cos_arccos hdiv_mem.1.le hdiv_mem.2.le
        have hsin_θ : Real.sin θ = (-y) / r := by
          rw [Real.sin_arccos]
          have h1 : 1 - ((-x) / r) ^ 2 = (-y) ^ 2 / r ^ 2 := by
            rw [div_pow, one_sub_div (by positivity)]
            have hr_sq : r ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
            rw [hr_sq]
            ring
          rw [h1, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (neg_nonneg.mpr hyn.le),
            Real.sqrt_sq hr_pos.le]
        refine ⟨⟨-r, θ⟩, ⟨?_, hθ_mem⟩, ?_, ?_⟩
        · rw [mem_compl_iff, mem_singleton_iff]
          exact neg_ne_zero.mpr hr_pos.ne'
        · rw [hcos_θ]; field_simp [hr_pos.ne']
        · rw [hsin_θ]; field_simp [hr_pos.ne']
      · have hdiv_mem : x / r ∈ Ioo (-1 : ℝ) 1 := by
          refine ⟨(lt_div_iff₀ hr_pos).mpr (by linarith [hlt.1]),
            (div_lt_iff₀ hr_pos).mpr (by linarith [hlt.2])⟩
        let θ : ℝ := Real.arccos (x / r)
        have hθ_mem : θ ∈ Ioo (0 : ℝ) Real.pi :=
          ⟨Real.arccos_pos.mpr hdiv_mem.2, Real.arccos_lt_pi.mpr hdiv_mem.1⟩
        have hcos_θ : Real.cos θ = x / r :=
          Real.cos_arccos hdiv_mem.1.le hdiv_mem.2.le
        have hsin_θ : Real.sin θ = y / r := by
          rw [Real.sin_arccos]
          have h1 : 1 - (x / r) ^ 2 = y ^ 2 / r ^ 2 := by
            rw [div_pow, one_sub_div (by positivity)]
            have hr_sq : r ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
            rw [hr_sq]
            ring
          rw [h1, Real.sqrt_div (sq_nonneg y), Real.sqrt_sq hyp.le, Real.sqrt_sq hr_pos.le]
        refine ⟨⟨r, θ⟩, ⟨?_, hθ_mem⟩, ?_, ?_⟩
        · rw [mem_compl_iff, mem_singleton_iff]
          exact hr_pos.ne'
        · rw [hcos_θ]; field_simp [hr_pos.ne']
        · rw [hsin_θ]; field_simp [hr_pos.ne']
  have himg_ae : polarCoord.symm '' U =ᵐ[volume] univ := by
    rw [hψ_img]
    have hsub : ({ξ : ℝ × ℝ | ξ.2 ≠ 0})ᶜ ⊆ LinearMap.ker (LinearMap.snd ℝ ℝ ℝ) := by
      intro ξ hξ
      simp only [mem_compl_iff, mem_ofPred_eq, not_not] at hξ
      exact hξ
    have hker0 : volume (LinearMap.ker (LinearMap.snd ℝ ℝ ℝ) : Set (ℝ × ℝ)) = 0 := by
      apply Measure.addHaar_submodule
      rw [Ne, LinearMap.ker_eq_top]
      intro h
      have : (LinearMap.snd ℝ ℝ ℝ) (0, 1) = (0 : ℝ × ℝ →ₗ[ℝ] ℝ) (0, 1) := by rw [h]
      simp at this
    rw [ae_eq_univ]
    exact le_antisymm ((measure_mono hsub).trans (le_of_eq hker0)) bot_le
  have hjac : (∫ ξ : ℝ × ℝ, F ξ) =
      ∫ p in U, |p.1| * F (p.1 * Real.cos p.2, p.1 * Real.sin p.2) := by
    rw [← setIntegral_univ, ← setIntegral_congr_set himg_ae,
      integral_image_eq_integral_abs_det_fderiv_smul volume hU_meas
        (fun p _ ↦ (hasFDerivAt_polarCoord_symm p).hasFDerivWithinAt) hψ_inj]
    simp_rw [det_fderivPolarCoordSymm, smul_eq_mul, polarCoord_symm_apply]
  have hint_U : IntegrableOn (fun p : ℝ × ℝ ↦ |p.1| * F (p.1 * Real.cos p.2, p.1 * Real.sin p.2))
      U := by
    have h1 : IntegrableOn F (polarCoord.symm '' U) := hF.integrableOn
    rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hU_meas
      (fun p _ ↦ (hasFDerivAt_polarCoord_symm p).hasFDerivWithinAt) hψ_inj] at h1
    simpa only [det_fderivPolarCoordSymm, smul_eq_mul, polarCoord_symm_apply] using h1
  have hU_ae : U =ᵐ[volume] univ ×ˢ Ioc (0 : ℝ) Real.pi := by
    rw [Measure.volume_eq_prod]
    exact Measure.set_prod_ae_eq
      (ae_eq_univ.mpr (by rw [compl_compl]; exact measure_singleton (0 : ℝ))) Ioo_ae_eq_Ioc
  have hint_strip : IntegrableOn
      (fun p : ℝ × ℝ ↦ |p.1| * F (p.1 * Real.cos p.2, p.1 * Real.sin p.2))
      (univ ×ˢ Ioc (0 : ℝ) Real.pi) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact hint_U.congr_set_ae hU_ae.symm
  have hint_swap : IntegrableOn
      (fun q : ℝ × ℝ ↦ |q.2| * F (q.2 * Real.cos q.1, q.2 * Real.sin q.1))
      (Ioc (0 : ℝ) Real.pi ×ˢ univ) (volume.prod volume) := by
    have hmp := (Measure.measurePreserving_swap (μ := volume) (ν := volume))
      |>.integrableOn_comp_preimage (ε := ℝ) (s := univ ×ˢ Ioc (0 : ℝ) Real.pi)
        (f := fun p : ℝ × ℝ ↦ |p.1| * F (p.1 * Real.cos p.2, p.1 * Real.sin p.2))
        (MeasurableEquiv.prodComm (α := ℝ) (β := ℝ)).measurableEmbedding
    have hpre : (Prod.swap : ℝ × ℝ → ℝ × ℝ) ⁻¹' ((univ : Set ℝ) ×ˢ Ioc (0 : ℝ) Real.pi) =
        Ioc (0 : ℝ) Real.pi ×ˢ (univ : Set ℝ) := by
      ext ⟨θ, ρ⟩
      simp [and_comm]
    rw [hpre] at hmp
    exact hmp.mpr hint_strip
  rw [hjac, setIntegral_congr_set hU_ae, Measure.volume_eq_prod,
    ← setIntegral_prod_swap (univ : Set ℝ) (Ioc (0 : ℝ) Real.pi)
      (fun p : ℝ × ℝ ↦ |p.1| * F (p.1 * Real.cos p.2, p.1 * Real.sin p.2)),
    setIntegral_prod
      (fun z : ℝ × ℝ ↦ |z.swap.1| * F (z.swap.1 * Real.cos z.swap.2, z.swap.1 * Real.sin z.swap.2))
      hint_swap]
  simp only [Prod.swap_prod_mk, setIntegral_univ]

/-- Continuous Radon Plancherel identity: if
$(\mathcal{F}_s g)(\theta, \rho) = \widehat{f}(\rho \cos\theta, \rho \sin\theta)$, then
$$c_{\mathcal{F}} \int_{\mathbb{R}^2} \|\widehat{f}(\xi)\|^2\,d\xi
  = c_{\mathcal{F}} \int_0^\pi \int_{-\infty}^\infty |\rho|\,\|(\mathcal{F}_s g)(\theta, \rho)\|^2
    \,d\rho\,d\theta.$$ -/
theorem radon_plancherel_polar_identity {f : ℝ × ℝ → ℂ} {Fs_g : ℝ → ℝ → ℂ} (cF : ℝ)
    (hf : Integrable fun ξ : ℝ × ℝ ↦ Complex.normSq (f ξ))
    (hslice : ∀ θ ρ : ℝ, Fs_g θ ρ = f (ρ * Real.cos θ, ρ * Real.sin θ)) :
    cF * (∫ ξ : ℝ × ℝ, Complex.normSq (f ξ)) =
      cF * (∫ θ in Ioc (0 : ℝ) Real.pi, ∫ ρ : ℝ, |ρ| * Complex.normSq (Fs_g θ ρ)) := by
  congr 1
  simp only [hslice]
  exact (integral_Ioc_pi_mul_abs_eq_integral_prod hf).symm

/-- Dimension-free joint coercivity for full-angle CT discretizations satisfying the filtered
lower bound $\|u\|_2 \le C_R \|K_N u\|_Y$ (Proposition A.3). -/
theorem jointCoercivity_of_radon_lower_bound {P Y : Type*} [Fintype P] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (G : SimpleGraph P) (Bc σ : ℝ) {q : ℝ} (_hq : 0 ≤ q)
    {K : (P → ℝ) →ₗ[ℝ] Y} {CR MK : ℝ} (hCR : 0 < CR) (hMK : 0 < MK)
    (hlow : ∀ u : P → ℝ, normQ 2 u ≤ CR * ‖K u‖)
    (hup : ∀ u : P → ℝ, ‖K u‖ ≤ MK * normQ 2 u) :
    JointCoercivity G Bc σ q K CR MK := by
  refine ⟨hCR, hMK, hup, fun u z ↦ ?_⟩
  have hreg_nn : 0 ≤ normQ q (gaussianLaplacian G Bc σ z u) := normQ_nonneg q _
  calc normQ 2 u ≤ CR * ‖K u‖ := hlow u
    _ ≤ CR * (‖K u‖ + normQ q (gaussianLaplacian G Bc σ z u)) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hreg_nn) hCR.le

end FullAngleCT

end Papers.arxiv_2607_17313

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Hu, Chao Sun, Chen Bo, Jianzheng Wang,
   Zheming Wang, "Random Reshuffling-Based Distributed Nash Equilibrium Seeking",
   arXiv:2604.02858 (v2), https://arxiv.org/abs/2604.02858v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticApproximation.StepSize
public import Papers.arxiv_2604_02858.ConstantStepConvergence
public import Papers.arxiv_2604_02858.DiminishingStepConvergence
public import Papers.arxiv_2604_02858.NetworkDisagreement
public import Papers.arxiv_2604_02858.NetworkMatrix
public import Papers.arxiv_2604_02858.NumericalGames
public import Papers.arxiv_2604_02858.PartialInfoEpochBound
public import Papers.arxiv_2604_02858.ProbabilisticFiltration
public import Papers.arxiv_2604_02858.ProblemSetup

/-!
# Simultaneous Intended-Domain Instantiation Witness

Constructs a non-degenerate $2$-player, $2$-sample coupled EV charging game (`evCharging1DCost`)
on $[-2, 2]^2$ over the connected symmetric $2$-node graph (`A i j = if i = j then 0 else 1`) with
$\mathbf{x}_0 \ne \mathbf{x}_\star$, $\bar{\mathbf{y}}_0 \ne 0$, nontrivial cross-player coupling
and scenario variation, and explicit constant and polynomial stepsizes, jointly instantiating:
- Nash equilibrium existence and uniqueness (`existsUnique_nashEquilibrium_evCharging1DGame`);
- Lemma 1 (`partialInfo_inner_boundedness`) for both constant and diminishing stepsizes;
- Lemma 2 (`partialInfo_canon_disagreement_recursion`) for the diminishing stepsize schedule;
- Theorem 1 (`partialInfo_constant_convergence`) for the constant stepsize schedule;
- Theorem 2 (`partialInfo_diminishing_convergence`) for the diminishing stepsize schedule.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2604_02858

section JointInstantiation

private lemma evWitness_dotProduct_eq (v : Fin 2 × Fin 2 → ℝ) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then (0 : ℝ) else 1
    dotProduct v (networkMatrix A *ᵥ v) =
      (v (0, 0) - v (1, 0)) ^ 2 + (v (0, 1) - v (1, 1)) ^ 2 +
        v (0, 1) ^ 2 + v (1, 0) ^ 2 := by
  intro A
  have hA_symm : Aᵀ = A := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  rw [dotProduct_networkMatrix_mulVec hA_symm v]
  simp only [Fin.sum_univ_two, A, Matrix.of_apply]
  norm_num; ring

private lemma evWitness_spectral_bounds :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then (0 : ℝ) else 1
    let hA_symm : Aᵀ = A := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A]
    let hH := isHermitian_networkMatrix hA_symm
    1 / 3 ≤ hH.minEigenvalue ∧ hH.maxEigenvalue ≤ 3 := by
  intro A hA_symm hH
  have hquad_bounds : ∀ v : EuclideanSpace ℝ (Fin 2 × Fin 2),
      1 / 3 * ‖v‖ ^ 2 ≤ inner ℝ v (WithLp.toLp 2 (networkMatrix A *ᵥ WithLp.ofLp v)) ∧
        inner ℝ v (WithLp.toLp 2 (networkMatrix A *ᵥ WithLp.ofLp v)) ≤ 3 * ‖v‖ ^ 2 := by
    intro v
    have hinner : inner ℝ v (WithLp.toLp 2 (networkMatrix A *ᵥ WithLp.ofLp v)) =
        dotProduct (WithLp.ofLp v) (networkMatrix A *ᵥ WithLp.ofLp v) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; simp [star_trivial]
    have hnorm : ‖v‖ ^ 2 =
        v (0, 0) ^ 2 + v (0, 1) ^ 2 + v (1, 0) ^ 2 + v (1, 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fintype.sum_prod_type, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]; ring
    rw [hinner, evWitness_dotProduct_eq (WithLp.ofLp v), hnorm]
    have ha : 0 ≤ (2 * v (0, 0) - 3 * v (1, 0)) ^ 2 := sq_nonneg _
    have hb : 0 ≤ (2 * v (1, 1) - 3 * v (0, 1)) ^ 2 := sq_nonneg _
    have hc : 0 ≤ (v (0, 0) + v (1, 0)) ^ 2 := sq_nonneg _
    have hd : 0 ≤ (v (0, 1) + v (1, 1)) ^ 2 := sq_nonneg _
    constructor <;> linarith [sq_nonneg (v (0, 0)), sq_nonneg (v (0, 1)),
      sq_nonneg (v (1, 0)), sq_nonneg (v (1, 1))]
  have heig_bounds : ∀ k : Fin 2 × Fin 2, 1 / 3 ≤ hH.eigenvalues k ∧ hH.eigenvalues k ≤ 3 := by
    intro k
    let v := hH.eigenvectorBasis k
    have hv_norm : ‖v‖ = 1 := hH.eigenvectorBasis.orthonormal.norm_eq_one k
    have hv_inner :
        inner ℝ v (WithLp.toLp 2 (networkMatrix A *ᵥ WithLp.ofLp v)) = hH.eigenvalues k := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, hH.mulVec_eigenvectorBasis k,
        WithLp.ofLp_toLp, smul_dotProduct, smul_eq_mul]
      have hvv : WithLp.ofLp v ⬝ᵥ star (WithLp.ofLp v) = 1 := by
        have h1 : inner ℝ v v = 1 := by
          rw [real_inner_self_eq_norm_sq, hv_norm, one_pow]
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h1
        rw [star_trivial]; exact h1
      rw [hvv, mul_one]
    simpa [hv_inner, hv_norm] using hquad_bounds v
  refine ⟨?_, ?_⟩
  · obtain ⟨k, hk⟩ := hH.isLeast_range_eigenvalues_minEigenvalue.1
    exact hk ▸ (heig_bounds k).1
  · obtain ⟨k, hk⟩ := hH.isGreatest_range_eigenvalues_maxEigenvalue.1
    exact hk ▸ (heig_bounds k).2

/-- Joint intended-domain instantiation theorem: there exists a genuinely coupled $2$-player,
$2$-sample EV charging game on $[-2, 2]^2$ over a connected symmetric graph with $\mathbf{x}_0 \ne
\mathbf{x}_\star$ and $\bar{\mathbf{y}}_0 \ne 0$ on which unique Nash equilibrium existence,
inner-loop boundedness (Lemma 1), epoch consensus disagreement recursion (Lemma 2), constant-step
neighborhood convergence (Theorem 1), and diminishing-step mean-square convergence (Theorem 2)
hold simultaneously. -/
theorem exists_nontrivial_theorem_instantiation :
    ∃ (Ω : Fin 2 → Set ℝ) (hne : ∀ i, (Ω i).Nonempty) (hcomp : ∀ i, IsCompact (Ω i))
      (hconv : ∀ i, Convex ℝ (Ω i)) (f : Fin 2 → Fin 2 → (Fin 2 → ℝ) → ℝ)
      (A : Matrix (Fin 2) (Fin 2) ℝ)
      (xStar x₀ : EuclideanSpace ℝ (Fin 2)) (y₀ : EuclideanSpace ℝ (Fin 2 × Fin 2))
      (R Y μ L_x L_y G_R q w_c α_c : ℝ) (α_d w_d : ℕ → ℝ),
      Aᵀ = A ∧ A.supportDigraph.toSimpleGraphInclusive.Connected ∧ (networkMatrix A).PosDef ∧
      x₀ ∈ jointActionSet Ω ∧ xStar ∈ jointActionSet Ω ∧
      GameTheory.IsNashEquilibriumOn Ω (fun i y ↦ -avgCost f i y) (WithLp.ofLp xStar) ∧
      (∀ y : EuclideanSpace ℝ (Fin 2),
        GameTheory.IsNashEquilibriumOn Ω (fun i z ↦ -avgCost f i z) (WithLp.ofLp y) → y = xStar) ∧
      x₀ ≠ xStar ∧ disagreement y₀ x₀ ≠ 0 ∧ ‖disagreement y₀ x₀‖ ≤ Y ∧
      partialGrad f 0 0 (WithLp.toLp 2 (fun j : Fin 2 ↦ if j = 0 then (0 : ℝ) else 1)) ≠
        partialGrad f 0 0 xStar ∧
      partialGrad f 0 0 xStar ≠ partialGrad f 0 1 xStar ∧
      (0 < R ∧ 0 < Y ∧ 0 < μ ∧ 0 < L_x ∧ 0 < L_y ∧ 0 < G_R ∧ 0 < q ∧ q < 1 ∧
        0 < α_c ∧ 0 < w_c) ∧
      (∀ k, 0 < α_d k ∧ 0 < w_d k) ∧
      (∀ v : EuclideanSpace ℝ (Fin 2 × Fin 2),
        ‖v - w_c • WithLp.toLp 2 (networkMatrix A *ᵥ WithLp.ofLp v)‖ ≤ q * ‖v‖) ∧
      (∀ j, ∀ v : EuclideanSpace ℝ (Fin 2 × Fin 2),
        ‖v - w_d j • WithLp.toLp 2 (networkMatrix A *ᵥ WithLp.ofLp v)‖ ≤ q * ‖v‖) ∧
      ¬ Summable α_d ∧ Summable (fun k ↦ α_d k ^ 2) ∧
      (∀ ξ : ℕ → Fin 2 → Equiv.Perm (Fin 2),
        let M_Y := G_R + max L_x L_y * Y
        let iter := partialInfoIterates A Ω hne hcomp hconv (partialGrad f) ξ
          (fun _ ↦ α_c) (fun _ ↦ w_c) (x₀, y₀)
        ∀ k : ℕ, (iter k).1 ∈ jointActionSet Ω ∧ ‖disagreement (iter k).2 (iter k).1‖ ≤ Y ∧
          ∀ ℓ ≤ 2,
            let st := partialInfoInnerFold A (partialGrad f) (ξ k) α_c w_c (iter k) ℓ
            st.1 ∈ localActionSet Ω R ∧ ‖disagreement st.2 st.1‖ ≤ Y ∧
            ‖st.1 - (iter k).1‖ ≤ α_c * (ℓ : ℝ) * M_Y) ∧
      (∀ ξ : ℕ → Fin 2 → Equiv.Perm (Fin 2),
        let M_Y := G_R + max L_x L_y * Y
        let iter := partialInfoIterates A Ω hne hcomp hconv (partialGrad f) ξ α_d w_d (x₀, y₀)
        ∀ k : ℕ, (iter k).1 ∈ jointActionSet Ω ∧ ‖disagreement (iter k).2 (iter k).1‖ ≤ Y ∧
          ∀ ℓ ≤ 2,
            let st := partialInfoInnerFold A (partialGrad f) (ξ k) (α_d k) (w_d k) (iter k) ℓ
            st.1 ∈ localActionSet Ω R ∧ ‖disagreement st.2 st.1‖ ≤ Y ∧
            ‖st.1 - (iter k).1‖ ≤ α_d k * (ℓ : ℝ) * M_Y) ∧
      (∀ k : ℕ,
        let M_Y := G_R + max L_x L_y * Y
        let s := consensusS q
        let c_Y := consensusCY 2 q M_Y
        let r_Y := consensusRY 2 s
        let D_Y := consensusDY 2 2 s c_Y M_Y
        let iter := fun j (ω : CanonProbSpace 2 2) ↦ partialInfoIterates A Ω hne hcomp hconv
          (partialGrad f) (fun i ↦ canonEpochPerm 2 2 i ω) α_d w_d (x₀, y₀) j
        let B := fun j ↦
          ∫ ω, ‖disagreement (iter j ω).2 (iter j ω).1‖ ^ 2 ∂canonProbMeasure 2 2
        B (k + 1) ≤ r_Y * B k + D_Y * α_d k ^ 2) ∧
      (∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
        let ρ_X := constRhoX 2 μ α_c
        let r_Y := consensusRY 2 (consensusS q)
        let ρ_bar := max ρ_X r_Y
        let c_Y := consensusCY 2 q (G_R + max L_x L_y * Y)
        let D_Y := consensusDY 2 2 (consensusS q) c_Y (G_R + max L_x L_y * Y)
        let iter := fun j (ω : CanonProbSpace 2 2) ↦ partialInfoIterates A Ω hne hcomp hconv
          (partialGrad f) (fun i ↦ canonEpochPerm 2 2 i ω) (fun _ ↦ α_c) (fun _ ↦ w_c) (x₀, y₀) j
        (0 < ρ_X ∧ ρ_X < 1) ∧
        (0 < ρ_bar ∧ ρ_bar < 1) ∧
        (∀ K : ℕ,
          ∫ ω, ‖(iter K ω).1 - xStar‖ ^ 2 ∂canonProbMeasure 2 2 ≤
            ρ_X ^ K * ‖x₀ - xStar‖ ^ 2 + C₁ * α_c ^ 2 + C₂ * α_c * (K : ℝ) * ρ_bar ^ (K - 1)) ∧
        Filter.limsup (fun K : ℕ ↦
          ∫ ω, ‖(iter K ω).1 - xStar‖ ^ 2 ∂canonProbMeasure 2 2) Filter.atTop ≤ C₁ * α_c ^ 2 ∧
        (∀ K : ℕ,
          ∫ ω, ‖disagreement (iter K ω).2 (iter K ω).1‖ ^ 2 ∂canonProbMeasure 2 2 ≤
            r_Y ^ K * ‖disagreement y₀ x₀‖ ^ 2 + (D_Y / (1 - r_Y)) * α_c ^ 2)) ∧
      (let iter := fun j (ω : CanonProbSpace 2 2) ↦ partialInfoIterates A Ω hne hcomp hconv
        (partialGrad f) (fun i ↦ canonEpochPerm 2 2 i ω) α_d w_d (x₀, y₀) j
      Filter.Tendsto (fun k ↦ ∫ ω, ‖(iter k ω).1 - xStar‖ ^ 2 ∂canonProbMeasure 2 2)
        Filter.atTop (nhds 0) ∧
      Filter.Tendsto
        (fun k ↦ ∫ ω, ‖disagreement (iter k ω).2 (iter k ω).1‖ ^ 2 ∂canonProbMeasure 2 2)
        Filter.atTop (nhds 0)) := by
  let Ω : Fin 2 → Set ℝ := fun _ ↦ Icc (-2 : ℝ) 2
  let a : Fin 2 → ℝ := fun _ ↦ 2
  let lam : Fin 2 → ℝ := fun ℓ ↦ if ℓ = 0 then (1 : ℝ) else -1
  let rho : Fin 2 → ℝ := fun _ ↦ 1
  let f : Fin 2 → Fin 2 → (Fin 2 → ℝ) → ℝ := evCharging1DCost a 0 0 lam 0 0 rho
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then (0 : ℝ) else 1
  let xStar : EuclideanSpace ℝ (Fin 2) := 0
  let x₀ : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else -1)
  let y₀ : EuclideanSpace ℝ (Fin 2 × Fin 2) := 0
  let R : ℝ := 1
  let Y : ℝ := 2
  let μ : ℝ := 2
  let L_x : ℝ := 4
  let L_y : ℝ := 4
  let G_R : ℝ := 20
  let q : ℝ := 11 / 12
  let w_c : ℝ := 1 / 4
  let α_c : ℝ := 1 / 2048
  let α_d : ℕ → ℝ := ProbabilityTheory.polyStepSize (1 / 2048) 1 1
  let w_d : ℕ → ℝ := fun k ↦ 1 / 4 + 1 / (8 * (k + 1 : ℝ))
  have hne : ∀ i, (Ω i).Nonempty := fun _ ↦ ⟨0, by norm_num [Ω]⟩
  have hcomp : ∀ i, IsCompact (Ω i) := fun _ ↦ isCompact_Icc
  have hconv : ∀ i, Convex ℝ (Ω i) := fun _ ↦ convex_Icc (-2) 2
  have hA_symm : Aᵀ = A := by ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hA_nonneg : ∀ i j, 0 ≤ A i j := fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [A]
  have hA_pin : ∀ j, ∃ s, 0 < A j s := fun j ↦ by
    fin_cases j <;> [exact ⟨1, by norm_num [A]⟩; exact ⟨0, by norm_num [A]⟩]
  have hA_conn : A.supportDigraph.toSimpleGraphInclusive.Connected := ⟨fun u v ↦ by
    fin_cases u <;> fin_cases v <;> first
      | exact SimpleGraph.Reachable.refl _
      | exact SimpleGraph.Adj.reachable
          (by simp [supportDigraph_toSimpleGraphInclusive_adj hA_symm, A])⟩
  have hH_pos : (networkMatrix A).PosDef := posDef_networkMatrix hA_symm hA_nonneg hA_pin hA_conn
  have hxStar : xStar ∈ jointActionSet Ω := by
    rw [mem_jointActionSet_iff]; intro i; simp [xStar, Ω]
  have hx₀ : x₀ ∈ jointActionSet Ω := by
    rw [mem_jointActionSet_iff]; intro i; fin_cases i <;> norm_num [x₀, Ω]
  have hx₀_ne : x₀ ≠ xStar := by
    intro h; have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h
    norm_num [x₀, xStar] at h0
  have hdis_ne : disagreement y₀ x₀ ≠ 0 := by
    intro h; have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2 × Fin 2) ↦ z (0, 0)) h
    simp only [disagreement_apply, PiLp.zero_apply, y₀, x₀] at h0; norm_num at h0
  have hy₀ : ‖disagreement y₀ x₀‖ ≤ Y := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by norm_num [Y]) ?_
    rw [disagreement_def, show y₀ = 0 from rfl, zero_sub, norm_neg, norm_onesKron_sq,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    norm_num [x₀, Y]
  have hpg := partialGrad_evCharging1DCost a 0 0 lam 0 0 rho
  have hdiff : ∀ i ℓ, DifferentiableAt ℝ (unilateralCost f i ℓ (WithLp.ofLp xStar)) (xStar i) :=
    fun i ℓ ↦ differentiableAt_unilateralCost_evCharging1DCost a 0 0 lam 0 0 rho i ℓ xStar
  have hconv_cost : ∀ i ℓ, ConvexOn ℝ (Ω i) (unilateralCost f i ℓ (WithLp.ofLp xStar)) :=
    fun i ℓ ↦ (strongConvexOn_unilateralCost_evCharging1DCost a 0 0 lam 0 0 rho (hconv i) i ℓ
      (μ := 2) (by norm_num [a, rho]) xStar).convexOn (fun _ ↦ by positivity)
  have hgrad0 : pseudoGrad f xStar = 0 := by
    ext i; rw [PiLp.zero_apply, pseudoGrad_apply, Fin.sum_univ_two]; dsimp only [f, xStar]
    rw [hpg, hpg]; fin_cases i <;> norm_num [a, lam, rho]
  have hnash :
      GameTheory.IsNashEquilibriumOn Ω (fun i y ↦ -avgCost f i y) (WithLp.ofLp xStar) := by
    rw [isNashEquilibriumOn_neg_avgCost_iff_vi hconv (fun i ℓ _ ↦ hdiff i ℓ)
        (fun i ℓ _ ↦ hconv_cost i ℓ),
      GameTheory.isVariationalInequalitySol_iff]
    exact ⟨hxStar, fun y _ ↦ by rw [hgrad0, inner_zero_left]⟩
  have hnash_uniq : ∀ y : EuclideanSpace ℝ (Fin 2),
      GameTheory.IsNashEquilibriumOn Ω (fun i z ↦ -avgCost f i z) (WithLp.ofLp y) →
        y = xStar := by
    have hu := existsUnique_nashEquilibrium_evCharging1DGame a 0 0 lam 0 0 rho hne hcomp hconv
      (by decide) (by norm_num : (0 : ℝ) < μ) (fun _ ↦ by norm_num [a, μ])
      (fun _ ↦ by norm_num [rho])
    exact fun y hy ↦ hu.unique hy hnash
  have hcoupled :
      partialGrad f 0 0 (WithLp.toLp 2 (fun j : Fin 2 ↦ if j = 0 then (0 : ℝ) else 1)) ≠
        partialGrad f 0 0 xStar := by
    dsimp only [f, xStar]; rw [hpg, hpg]; simp only [Fin.sum_univ_two, PiLp.zero_apply]
    norm_num [a, lam, rho]
  have hscen : partialGrad f 0 0 xStar ≠ partialGrad f 0 1 xStar := by
    dsimp only [f, xStar]; rw [hpg, hpg]; norm_num [a, lam, rho]
  have hstrong : GameTheory.IsStronglyMonotoneOperatorOn (jointActionSet Ω) μ (pseudoGrad f) :=
    stronglyMonotoneOn_pseudoGrad_evCharging1DCost a 0 0 lam 0 0 rho (jointActionSet Ω)
      (by decide) (fun _ ↦ by norm_num [a, μ]) (fun _ ↦ by norm_num [rho])
  have hlip_x : ∀ s : Fin 2 → Fin 2, ∀ x ∈ localActionSet Ω R, ∀ z ∈ localActionSet Ω R,
      ‖compPseudoGrad f s x - compPseudoGrad f s z‖ ≤ L_x * ‖x - z‖ := fun s x _ z _ ↦ by
    have h := lipschitz_compPseudoGrad_evCharging1DCost (A := 2) (R := 1) a 0 0 lam 0 0 rho
      (fun _ ↦ by norm_num [a]) (fun _ ↦ by norm_num [rho]) s x z
    exact h.trans_eq (by dsimp only [L_x]; norm_num)
  have hlip_y : ∀ s : Fin 2 → Fin 2, ∀ y₁ ∈ localEstSet Ω R Y, ∀ y₂ ∈ localEstSet Ω R Y,
      ‖estPseudoGrad (partialGrad f) s y₁ - estPseudoGrad (partialGrad f) s y₂‖ ≤
        L_y * ‖y₁ - y₂‖ := fun s y₁ _ y₂ _ ↦ by
    have h := lipschitz_estPseudoGrad_evCharging1DCost (A := 2) (R := 1) a 0 0 lam 0 0 rho
      (fun _ ↦ by norm_num [a]) (fun _ ↦ by norm_num [rho]) s y₁ y₂
    have heq (y : EuclideanSpace ℝ (Fin 2 × Fin 2)) : estPseudoGrad (partialGrad f) s y =
        WithLp.toLp 2 fun i : Fin 2 ↦
          partialGrad f i (s i) (WithLp.toLp 2 fun j : Fin 2 ↦ y (i, j)) := by
      ext i; rw [estPseudoGrad_apply]; congr 1; ext j; simp [estSlice_apply]
    rw [heq y₁, heq y₂]
    exact h.trans_eq (by dsimp only [L_y]; norm_num)
  have hG : ∀ s : Fin 2 → Fin 2, ∀ x ∈ localActionSet Ω R, ‖compPseudoGrad f s x‖ ≤ G_R := by
    intro s x hx
    rw [mem_localActionSet_iff] at hx
    obtain ⟨z, hz, hdist⟩ := (isCompact_jointActionSet hcomp).exists_infDist_eq_dist
      (nonempty_jointActionSet hne) x
    have hxz : ‖x - z‖ ≤ 1 := by rw [← dist_eq_norm, ← hdist]; exact hx
    have hcoord : ∀ j : Fin 2, |x j| ≤ 3 := fun j ↦ by
      have hzj : |z j| ≤ 2 := abs_le.mpr (by simpa [Ω] using (mem_jointActionSet_iff.mp hz) j)
      have hdiff_j : |x j - z j| ≤ 1 :=
        le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - z) j) hxz
      linarith [abs_sub_abs_le_abs_sub (x j) (z j)]
    have hpg_le : ∀ i : Fin 2, |partialGrad f i (s i) x| ≤ 13 := fun i ↦ by
      dsimp only [f]; rw [hpg, Fin.sum_univ_two]
      have hlam : |lam (s i)| ≤ 1 := by dsimp only [lam]; split_ifs <;> norm_num
      have hi := abs_le.mp (hcoord i); have h0 := abs_le.mp (hcoord 0)
      have h1 := abs_le.mp (hcoord 1); have hl := abs_le.mp hlam
      simp only [a, Pi.zero_apply, sub_zero, rho, add_zero, zero_mul, one_mul]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    refine le_of_pow_le_pow_left₀ two_ne_zero (by norm_num [G_R]) ?_
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [compPseudoGrad_apply]
    have h0 := abs_le.mp (hpg_le 0); have h1 := abs_le.mp (hpg_le 1)
    dsimp only [G_R]; nlinarith
  have hspec := evWitness_spectral_bounds
  dsimp only at hspec
  have hcontr_Icc : ∀ w ∈ Set.Icc (1 / 4 : ℝ) (3 / 8),
      ∀ v : EuclideanSpace ℝ (Fin 2 × Fin 2),
        ‖v - w • WithLp.toLp 2 (networkMatrix A *ᵥ WithLp.ofLp v)‖ ≤ q * ‖v‖ := by
    intro w hw v
    have hw_nn : 0 ≤ w := le_trans (by norm_num) hw.1
    have hle := norm_sub_smul_mat_le_of_eig (isHermitian_networkMatrix hA_symm) hw_nn v
    have hminmax := (isHermitian_networkMatrix hA_symm).minEigenvalue_le_maxEigenvalue
    have hmin_ge : 1 / 12 ≤ w * (isHermitian_networkMatrix hA_symm).minEigenvalue := by
      nlinarith [hw.1, hspec.1]
    have hmax_le : w * (isHermitian_networkMatrix hA_symm).maxEigenvalue ≤ 9 / 8 := by
      nlinarith [hw.2, hspec.2]
    have hmin_le : w * (isHermitian_networkMatrix hA_symm).minEigenvalue ≤ 9 / 8 := by nlinarith
    have hmax_ge : 1 / 12 ≤ w * (isHermitian_networkMatrix hA_symm).maxEigenvalue := by nlinarith
    have hfac : max |1 - w * (isHermitian_networkMatrix hA_symm).minEigenvalue|
        |1 - w * (isHermitian_networkMatrix hA_symm).maxEigenvalue| ≤ q :=
      max_le (abs_le.mpr ⟨by dsimp only [q]; linarith, by dsimp only [q]; linarith⟩)
        (abs_le.mpr ⟨by dsimp only [q]; linarith, by dsimp only [q]; linarith⟩)
    exact hle.trans (mul_le_mul_of_nonneg_right hfac (norm_nonneg v))
  have hwc_contr : ∀ v : EuclideanSpace ℝ (Fin 2 × Fin 2),
      ‖v - w_c • WithLp.toLp 2 (networkMatrix A *ᵥ WithLp.ofLp v)‖ ≤ q * ‖v‖ :=
    hcontr_Icc w_c ⟨by norm_num [w_c], by norm_num [w_c]⟩
  have hwd_mem : ∀ k, w_d k ∈ Set.Icc (1 / 4 : ℝ) (3 / 8) := fun k ↦ by
    have hk : (1 : ℝ) ≤ (k + 1 : ℝ) := by linarith [show (0 : ℝ) ≤ (k : ℝ) from Nat.cast_nonneg k]
    have hdiv_pos : (0 : ℝ) < 1 / (8 * (k + 1 : ℝ)) := by positivity
    have hdiv_le : 1 / (8 * (k + 1 : ℝ)) ≤ 1 / 8 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    exact ⟨by dsimp only [w_d]; linarith, by dsimp only [w_d]; linarith⟩
  have hwd_contr : ∀ j, ∀ v : EuclideanSpace ℝ (Fin 2 × Fin 2),
      ‖v - w_d j • WithLp.toLp 2 (networkMatrix A *ᵥ WithLp.ofLp v)‖ ≤ q * ‖v‖ :=
    fun j ↦ hcontr_Icc (w_d j) (hwd_mem j)
  have hwd_pos : ∀ k, 0 < w_d k := fun k ↦ lt_of_lt_of_le (by norm_num) (hwd_mem k).1
  have hαd_pos : ∀ k, 0 < α_d k := fun k ↦
    ProbabilityTheory.polyStepSize_pos (by norm_num) (by norm_num) k
  have hαd_le_c : ∀ k, α_d k ≤ α_c := fun k ↦ by
    have hanti := ProbabilityTheory.polyStepSize_antitone (c := (1 / 2048 : ℝ)) (γ := 1) (p := 1)
      (by norm_num) (by norm_num) (by norm_num) (Nat.zero_le k)
    have h0 : α_d 0 = α_c := by
      dsimp only [α_d, α_c]; rw [ProbabilityTheory.polyStepSize_apply]; norm_num
    exact hanti.trans_eq h0
  have hαd_rm : ProbabilityTheory.IsRobbinsMonroStepSize α_d :=
    ProbabilityTheory.isRobbinsMonroStepSize_polyStepSize_one (by norm_num) (by norm_num)
  have hα_barY : α_c ≤ alphaBarY R Y 2 2 q (G_R + max L_x L_y * Y) := by
    have hsqrt_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hsqrt_le : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    rw [alphaBarY_def]
    refine le_min (by norm_num [α_c, R, G_R, L_x, L_y, Y]) (le_min ?_ ?_)
    · rw [le_div_iff₀ (by dsimp only [G_R, L_x, L_y, Y]; positivity)]
      dsimp only [α_c, q, Y, G_R, L_x, L_y]; norm_num; linarith
    · rw [le_div_iff₀ (by dsimp only [q, G_R, L_x, L_y, Y]; norm_num)]
      dsimp only [α_c, q, Y, G_R, L_x, L_y]; norm_num; linarith
  have hαc_barP : α_c ≤ alphaBarP R Y 2 2 q (G_R + max L_x L_y * Y) μ (max L_x L_y) := by
    rw [alphaBarP_apply]
    exact le_min hα_barY (le_min (by norm_num [α_c, μ, L_x, L_y]) (by norm_num [α_c, μ]))
  have hαd_barD : ∀ k, α_d k ≤ alphaBarD R Y 2 2 q (G_R + max L_x L_y * Y) μ (max L_x L_y) := by
    intro k
    have hc_barD : α_c ≤ alphaBarD R Y 2 2 q (G_R + max L_x L_y * Y) μ (max L_x L_y) := by
      rw [alphaBarD_apply]
      exact le_min hα_barY (le_min (by norm_num [α_c, μ, L_x, L_y]) (by norm_num [α_c, μ]))
    exact (hαd_le_c k).trans hc_barD
  refine ⟨Ω, hne, hcomp, hconv, f, A, xStar, x₀, y₀, R, Y, μ, L_x, L_y, G_R, q, w_c, α_c, α_d,
    w_d, hA_symm, hA_conn, hH_pos, hx₀, hxStar, hnash, hnash_uniq, hx₀_ne, hdis_ne, hy₀,
    hcoupled, hscen, by norm_num [R, Y, μ, L_x, L_y, G_R, q, α_c, w_c],
    fun k ↦ ⟨hαd_pos k, hwd_pos k⟩,
    hwc_contr, hwd_contr, hαd_rm.not_summable, hαd_rm.summable_sq, ?_, ?_, ?_, ?_, ?_⟩
  · intro ξ
    exact partialInfo_inner_boundedness hne hcomp hconv (by norm_num [R]) (by norm_num [G_R])
      (by norm_num [L_y]) hG hlip_y ξ (fun _ ↦ α_c) (fun _ ↦ w_c) q (by norm_num [q])
      (by norm_num [q]) (fun _ ↦ by norm_num [α_c]) (fun _ ↦ hα_barY) (fun _ ↦ hwc_contr)
      x₀ y₀ hx₀ hy₀
  · intro ξ
    exact partialInfo_inner_boundedness hne hcomp hconv (by norm_num [R]) (by norm_num [G_R])
      (by norm_num [L_y]) hG hlip_y ξ α_d w_d q (by norm_num [q]) (by norm_num [q])
      (fun k ↦ (hαd_pos k).le) (fun k ↦ (hαd_le_c k).trans hα_barY) hwd_contr x₀ y₀ hx₀ hy₀
  · intro k
    exact partialInfo_canon_disagreement_recursion (by decide : 1 ≤ 2) hne hcomp hconv
      (by norm_num [R]) (by norm_num [G_R]) (by norm_num [L_y]) hG hlip_y (by norm_num [q])
      (by norm_num [q]) α_d w_d (fun j ↦ (hαd_pos j).le) (fun j ↦ (hαd_le_c j).trans hα_barY)
      hwd_contr hx₀ hy₀ k
  · obtain ⟨C₁, C₂, hC₁, hC₂, hT1⟩ := partialInfo_constant_convergence (by decide : 1 ≤ 2) hne
      hcomp hconv hxStar hnash hdiff hconv_cost (by norm_num [R]) (by norm_num [L_x])
      (by norm_num [L_y]) (by norm_num [G_R]) (by norm_num [μ]) hstrong hlip_x hlip_y hG
      (by norm_num [q]) (by norm_num [q]) (fun _ ↦ w_c) (fun _ ↦ hwc_contr) hx₀ hy₀
    exact ⟨C₁, C₂, hC₁, hC₂, hT1 (by norm_num [α_c]) hαc_barP⟩
  · exact partialInfo_diminishing_convergence (by decide : 1 ≤ 2) hne hcomp hconv hxStar hnash
      hdiff hconv_cost (by norm_num [R]) (by norm_num [L_x]) (by norm_num [L_y])
      (by norm_num [G_R]) (by norm_num [μ]) hstrong hlip_x hlip_y hG (by norm_num [q])
      (by norm_num [q]) α_d w_d hwd_contr hαd_pos hαd_barD hαd_rm.not_summable
      hαd_rm.summable_sq hx₀ hy₀

end JointInstantiation

end Papers.arxiv_2604_02858

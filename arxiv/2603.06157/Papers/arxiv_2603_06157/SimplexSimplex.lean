module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sören von der Gracht, Alexander Lohse,
   "Design of Hierarchical Excitable Networks", arXiv:2603.06157 (v2),
   https://arxiv.org/abs/2603.06157v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_06157.SimplexSimplexBase

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Forward Excitable Connections for Hierarchical Simplex--Simplex Networks

Formalizes the forward excitable connection step of Theorem `thm:simplex_simplex` and Section 3.5
(`subsec:modification`) of *Design of Hierarchical Excitable Networks* (`arXiv:2603.06157v2`).
Given a global forward trajectory `X` of `Φ • simplexVF a` starting near `basisVec j` and
converging to `basisVec k` (`j ≠ k`), `simplexSimplexAdaptedVF_excitableConn_of_super` lifts `X` to
a trajectory of the full coupled system `simplexSimplexAdaptedVF a α ε Φ Ψ Ω` in
`{X_l = 0, x^l = 0 | l ≠ j, k}` converging to `sliceEmbed k (basisVec m₀) ∈ subNetwork ... k`.
Combining this with the 2D connecting curve from `SimplexMethodProp1` gives `[N_j → N_k]_δ` for
every amplitude `δ > 0`, bump width `0 < ε < 2`, and positive time-scale parameters `Φ, Ψ, Ω > 0`.

Non-connection in the 2-plane `{X_l = 0 | l ≠ j, k}`, backward-time coordinate blowup
(`α(γ) = ∅`), and the full realization theorems `simplexSimplexAdaptedVF_realizes_hierarchical` and
`simplexSimplexVF_realizes_hierarchical` are completed in `SimplexSimplexTail`.

## Main declarations

* `simplexSimplexAdaptedVF_excitableConn_of_super_traj`: lifts any forward superstructure
  solution `X(t) → basisVec k` starting within `δ / 2` of `basisVec j` to a maximal integral
  curve `γ` realizing `[subNetwork ... j → subNetwork ... k]_δ` with `superProj (γ 0) = X 0`.
* `simplexSimplexAdaptedVF_excitableConn_of_super`: lifts any forward superstructure solution
  `X(t) → basisVec k` starting within `δ / 2` of `basisVec j` to an excitable connection
  `[subNetwork ... j → subNetwork ... k]_δ`.
* `simplexSimplexAdaptedVF_excitableConn`: forward excitable connection `[Nset j → Nset k]_δ`
  for all `δ > 0` when `a j j = a k k = 0`, `a j k > 0`, `a k j < 0`, `0 < ε < 2`, and
  `0 < Φ, Ψ, Ω`.

## Source correspondence

* `paper1_revision.tex:300-360` (`thm:simplex_simplex`, forward excitable connection
  `[N_j → N_k]_δ`, 2-plane non-connection, and non-heteroclinic `α(X) = ∅`).
* `paper1_revision.tex:389-405` (`\eqref{eq:simplex_simplex_adapted}`, time-scale parameters
  `Φ, Ψ, Ω > 0`).

## Formalization notes

* In `paper1_revision.tex:282, 321`, disjointness of supports of `b^j_ε` and `b^k_ε` requires
  `ε ≤ 1 / 2` under the squared-norm formula `‖X - Ξ^j‖^2`, though the realization theorem
  itself holds for all `0 < ε < 2` (and in particular `0 < ε < √2 / 2`).
-/

@[expose] public section

namespace Papers.arxiv_2603_06157

open Filter Metric Set Topology

section ForwardConnection

/-- Uniqueness of superstructure projection: along any forward solution `γ` on `[0, T)` of
`simplexSimplexAdaptedVF`, `superProj (γ t)` coincides on `[0, T)` with the given integral curve
`X : ℝ → EuclideanSpace ℝ (Fin N)` of `fun v ↦ Φ • simplexVF a v` whenever
`superProj (γ 0) = X 0`. -/
private lemma superProj_eqOn_Ico {N : ℕ} {n : Fin N → ℕ}
    {a : Matrix (Fin N) (Fin N) ℝ} (α : ∀ l : Fin N, Matrix (Fin (n l)) (Fin (n l)) ℝ)
    {ε : ℝ} (Φ Ψ Ω : ℝ) {T : ℝ} (hT : 0 < T) {γ : ℝ → HierSpace N n}
    {X : ℝ → EuclideanSpace ℝ (Fin N)}
    (hγ_deriv : ∀ t ∈ Ico 0 T,
      HasDerivWithinAt γ (simplexSimplexAdaptedVF a α ε Φ Ψ Ω (γ t)) (Ici 0) t)
    (hX_deriv : ∀ t ≥ 0, HasDerivAt X (Φ • simplexVF a (X t)) t)
    (h0 : superProj (γ 0) = X 0) :
    EqOn (fun t ↦ superProj (γ t)) X (Ico 0 T) := by
  let P : HierSpace N n →L[ℝ] EuclideanSpace ℝ (Fin N) :=
    LinearMap.toContinuousLinearMap
      { toFun := superProj
        map_add' := fun x y ↦ by ext l; simp
        map_smul' := fun r x ↦ by ext l; simp }
  have hsuper_deriv : ∀ t ∈ Ico 0 T,
      HasDerivWithinAt (fun r ↦ superProj (γ r)) (Φ • simplexVF a (superProj (γ t)))
        (Ici 0) t := fun t ht ↦ by
    have hvf : P (simplexSimplexAdaptedVF a α ε Φ Ψ Ω (γ t)) =
        Φ • simplexVF a (superProj (γ t)) := by
      ext l
      change simplexSimplexAdaptedVF a α ε Φ Ψ Ω (γ t) (Sum.inl l) =
        Φ * simplexVF a (superProj (γ t)) l
      simp [simplexSimplexAdaptedVF_inl]
    exact (P.hasFDerivAt.comp_hasDerivWithinAt t (hγ_deriv t ht)).congr_deriv hvf
  have hvf_cont : ContDiff ℝ 1 (fun v : EuclideanSpace ℝ (Fin N) ↦ Φ • simplexVF a v) :=
    (contDiff_const (c := Φ)).smul (simplexVF_contDiff a)
  obtain ⟨_, _, -, -, -, -, -, -, huniq_Ico, -⟩ :=
    exists_maximalSolution_univ hvf_cont (X 0)
  have h1 := (huniq_Ico T (fun t ↦ superProj (γ t)) hT h0 hsuper_deriv).2
  have h2 := (huniq_Ico T X hT rfl fun t ht ↦ (hX_deriv t ht.1).hasDerivWithinAt).2
  exact h1.trans h2.symm

/-- Any forward solution `γ` of `simplexSimplexAdaptedVF` on `[0, T)` (`T > 0`, `0 < ε`,
`0 < Ψ, Ω`, `α l i i = 0`) initialized with `x^j_{i₀}(0) ∈ (0, 1]`, `x^k_{m₀}(0) ∈ (0, 1]`, and
all other substructure coordinates zero keeps all other substructure coordinates zero and keeps
both `x^j_{i₀}(t), x^k_{m₀}(t) ∈ (0, 1]` for all `t ∈ [0, T)`. -/
private lemma twoBlock_invariance_Ico {N : ℕ} {n : Fin N → ℕ}
    {a : Matrix (Fin N) (Fin N) ℝ} {α : ∀ l : Fin N, Matrix (Fin (n l)) (Fin (n l)) ℝ}
    (hα_diag : ∀ l i, α l i i = 0) {ε Φ Ψ Ω : ℝ} (hε : 0 < ε) (hΨ : 0 < Ψ) (hΩ : 0 < Ω)
    {j k : Fin N} (hjk : j ≠ k) {i₀ : Fin (n j)} {m₀ : Fin (n k)}
    {T : ℝ} (hT : 0 < T) {γ : ℝ → HierSpace N n}
    (hγ_cont : ContinuousOn γ (Ico 0 T))
    (hγ_deriv : ∀ t ∈ Ico 0 T,
      HasDerivWithinAt γ (simplexSimplexAdaptedVF a α ε Φ Ψ Ω (γ t)) (Ici 0) t)
    (hγ0_j : 0 < γ 0 (Sum.inr ⟨j, i₀⟩)) (hγ0_j_le : γ 0 (Sum.inr ⟨j, i₀⟩) ≤ 1)
    (hγ0_k : 0 < γ 0 (Sum.inr ⟨k, m₀⟩)) (hγ0_k_le : γ 0 (Sum.inr ⟨k, m₀⟩) ≤ 1)
    (hzero_sub : ∀ (l : Fin N) (m : Fin (n l)),
      (⟨l, m⟩ : Σ p, Fin (n p)) ≠ ⟨j, i₀⟩ →
      (⟨l, m⟩ : Σ p, Fin (n p)) ≠ ⟨k, m₀⟩ →
      γ 0 (Sum.inr ⟨l, m⟩) = 0) :
    ∀ t ∈ Ico 0 T,
      0 < γ t (Sum.inr ⟨j, i₀⟩) ∧ γ t (Sum.inr ⟨j, i₀⟩) ≤ 1 ∧
      0 < γ t (Sum.inr ⟨k, m₀⟩) ∧ γ t (Sum.inr ⟨k, m₀⟩) ≤ 1 ∧
      (∀ (l : Fin N) (m : Fin (n l)),
        (⟨l, m⟩ : Σ p, Fin (n p)) ≠ ⟨j, i₀⟩ →
        (⟨l, m⟩ : Σ p, Fin (n p)) ≠ ⟨k, m₀⟩ →
        γ t (Sum.inr ⟨l, m⟩) = 0) := by
  classical
  have hvf_cont : ContDiff ℝ 1 (simplexSimplexAdaptedVF a α ε Φ Ψ Ω) :=
    simplexSimplexAdaptedVF_contDiff a α hε Φ Ψ Ω
  obtain ⟨J, δ, hJ_open, hJ_ord, h0J, hδ0, hδ_sol, -, huniq_Ico, -⟩ :=
    exists_maximalSolution_univ hvf_cont (γ 0)
  obtain ⟨hIco_sub, hEq⟩ := huniq_Ico T γ hT rfl hγ_deriv
  have hδ_ic : IsIntegralCurve (simplexSimplexAdaptedVF a α ε Φ Ψ Ω) J δ :=
    ⟨hJ_open, hJ_ord, h0J, hδ_sol⟩
  have hzero_δ : ∀ (l : Fin N) (m : Fin (n l)),
      (⟨l, m⟩ : Σ p, Fin (n p)) ≠ ⟨j, i₀⟩ →
      (⟨l, m⟩ : Σ p, Fin (n p)) ≠ ⟨k, m₀⟩ →
      ∀ t ∈ J, δ t (Sum.inr ⟨l, m⟩) = 0 := fun l m h1 h2 t ht ↦
    simplexSimplexAdaptedVF_sub_coord_zero hε Φ Ψ Ω hδ_ic
      (by simpa [hδ0] using hzero_sub l m h1 h2) t ht
  have hpos_j_δ : ∀ t ∈ J, 0 < δ t (Sum.inr ⟨j, i₀⟩) :=
    simplexSimplexAdaptedVF_sub_coord_pos hε Φ Ψ Ω hδ_ic (by simpa [hδ0] using hγ0_j)
  have hpos_k_δ : ∀ t ∈ J, 0 < δ t (Sum.inr ⟨k, m₀⟩) :=
    simplexSimplexAdaptedVF_sub_coord_pos hε Φ Ψ Ω hδ_ic (by simpa [hδ0] using hγ0_k)
  have hzero_γ : ∀ t ∈ Ico 0 T, ∀ (l : Fin N) (m : Fin (n l)),
      (⟨l, m⟩ : Σ p, Fin (n p)) ≠ ⟨j, i₀⟩ →
      (⟨l, m⟩ : Σ p, Fin (n p)) ≠ ⟨k, m₀⟩ →
      γ t (Sum.inr ⟨l, m⟩) = 0 := fun t ht l m h1 h2 ↦ by
    rw [hEq ht]
    exact hzero_δ l m h1 h2 t (hIco_sub ht)
  have hpos_j : ∀ t ∈ Ico 0 T, 0 < γ t (Sum.inr ⟨j, i₀⟩) := fun t ht ↦ by
    rw [hEq ht]
    exact hpos_j_δ t (hIco_sub ht)
  have hpos_k : ∀ t ∈ Ico 0 T, 0 < γ t (Sum.inr ⟨k, m₀⟩) := fun t ht ↦ by
    rw [hEq ht]
    exact hpos_k_δ t (hIco_sub ht)
  have hcoord_deriv : ∀ (p : Fin N) (q : Fin (n p)) (t : ℝ), t ∈ Ico 0 T →
      HasDerivWithinAt (fun r ↦ γ r (Sum.inr ⟨p, q⟩))
        (simplexSimplexAdaptedVF a α ε Φ Ψ Ω (γ t) (Sum.inr ⟨p, q⟩)) (Ici t) t := by
    intro p q t ht
    let proj := EuclideanSpace.proj (𝕜 := ℝ) (ι := HierIdx N n)
      (Sum.inr (⟨p, q⟩ : Σ l : Fin N, Fin (n l)))
    have hsub : Ici t ⊆ Ici (0 : ℝ) := Ici_subset_Ici.mpr ht.1
    exact proj.hasFDerivAt.comp_hasDerivWithinAt t ((hγ_deriv t ht).mono hsub)
  have hle_j : ∀ t ∈ Ico 0 T, γ t (Sum.inr ⟨j, i₀⟩) ≤ 1 := by
    refine le_of_hasDerivWithinAt_nonpos_of_gt
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := HierIdx N n)
        (Sum.inr (⟨j, i₀⟩ : Σ l : Fin N, Fin (n l)))).continuous.comp_continuousOn hγ_cont)
      (fun t ht ↦ hcoord_deriv j i₀ t ht) hγ0_j_le (fun t ht hgt ↦ ?_)
    have hnorm : ‖subProj (γ t) j‖ ^ 2 = (γ t (Sum.inr ⟨j, i₀⟩)) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single i₀]
      · simp
      · intro m _ hmi
        have hm0 := hzero_γ t ht j m (fun h ↦ hmi (eq_of_heq (Sigma.ext_iff.mp h).2))
          (fun h ↦ hjk (Sigma.ext_iff.mp h).1)
        simp [hm0]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    have hsum : ∑ m : Fin (n j), α j m i₀ * (subProj (γ t) j m) ^ 2 = 0 := by
      rw [Finset.sum_eq_single i₀]
      · simp [hα_diag j i₀]
      · intro m _ hmi
        have hm0 := hzero_γ t ht j m (fun h ↦ hmi (eq_of_heq (Sigma.ext_iff.mp h).2))
          (fun h ↦ hjk (Sigma.ext_iff.mp h).1)
        simp [hm0]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    have hbump := subBumpFn_mem_Icc hε j (superProj (γ t))
    have h1_minus_sq : 1 - (γ t (Sum.inr ⟨j, i₀⟩)) ^ 2 ≤ 0 := by nlinarith
    have hterm1 : Ψ * (1 - (γ t (Sum.inr ⟨j, i₀⟩)) ^ 2) *
        subBumpFn ε j (superProj (γ t)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hΨ.le h1_minus_sq) hbump.1
    have hterm2 : 0 ≤ Ω * (1 - subBumpFn ε j (superProj (γ t))) :=
      mul_nonneg hΩ.le (sub_nonneg.mpr hbump.2)
    have hfactor : Ψ * simplexVF (α j) (subProj (γ t) j) i₀ * subBumpFn ε j (superProj (γ t)) -
        Ω * (1 - subBumpFn ε j (superProj (γ t))) * γ t (Sum.inr ⟨j, i₀⟩) ≤ 0 := by
      rw [simplexVF_apply, hnorm, hsum, add_zero, subProj_apply]
      nlinarith
    simpa [simplexSimplexAdaptedVF_inr] using hfactor
  have hle_k : ∀ t ∈ Ico 0 T, γ t (Sum.inr ⟨k, m₀⟩) ≤ 1 := by
    refine le_of_hasDerivWithinAt_nonpos_of_gt
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := HierIdx N n)
        (Sum.inr (⟨k, m₀⟩ : Σ l : Fin N, Fin (n l)))).continuous.comp_continuousOn hγ_cont)
      (fun t ht ↦ hcoord_deriv k m₀ t ht) hγ0_k_le (fun t ht hgt ↦ ?_)
    have hnorm : ‖subProj (γ t) k‖ ^ 2 = (γ t (Sum.inr ⟨k, m₀⟩)) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single m₀]
      · simp
      · intro m _ hmk
        have hm0 := hzero_γ t ht k m (fun h ↦ hjk (Sigma.ext_iff.mp h).1.symm)
          (fun h ↦ hmk (eq_of_heq (Sigma.ext_iff.mp h).2))
        simp [hm0]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    have hsum : ∑ m : Fin (n k), α k m m₀ * (subProj (γ t) k m) ^ 2 = 0 := by
      rw [Finset.sum_eq_single m₀]
      · simp [hα_diag k m₀]
      · intro m _ hmk
        have hm0 := hzero_γ t ht k m (fun h ↦ hjk (Sigma.ext_iff.mp h).1.symm)
          (fun h ↦ hmk (eq_of_heq (Sigma.ext_iff.mp h).2))
        simp [hm0]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    have hbump := subBumpFn_mem_Icc hε k (superProj (γ t))
    have h1_minus_sq : 1 - (γ t (Sum.inr ⟨k, m₀⟩)) ^ 2 ≤ 0 := by nlinarith
    have hterm1 : Ψ * (1 - (γ t (Sum.inr ⟨k, m₀⟩)) ^ 2) *
        subBumpFn ε k (superProj (γ t)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hΨ.le h1_minus_sq) hbump.1
    have hterm2 : 0 ≤ Ω * (1 - subBumpFn ε k (superProj (γ t))) :=
      mul_nonneg hΩ.le (sub_nonneg.mpr hbump.2)
    have hfactor : Ψ * simplexVF (α k) (subProj (γ t) k) m₀ * subBumpFn ε k (superProj (γ t)) -
        Ω * (1 - subBumpFn ε k (superProj (γ t))) * γ t (Sum.inr ⟨k, m₀⟩) ≤ 0 := by
      rw [simplexVF_apply, hnorm, hsum, add_zero, subProj_apply]
      nlinarith
    simpa [simplexSimplexAdaptedVF_inr] using hfactor
  exact fun t ht ↦ ⟨hpos_j t ht, hle_j t ht, hpos_k t ht, hle_k t ht, hzero_γ t ht⟩

/-- Scalar convergence to `1`: if `u'(t) = u(t) * (Ψ * (1 - u(t)^2) * b(t) - Ω * (1 - b(t)))`
for all `t ≥ 0` with `0 < u(t) ≤ 1`, `Ψ, Ω > 0`, and `b(t) → 1` as `t → ∞`, then
`Tendsto u atTop (𝓝 1)`. -/
private lemma tendsto_one_of_sub_logistic {u b : ℝ → ℝ} {Ψ Ω : ℝ}
    (hΨ : 0 < Ψ) (hΩ : 0 < Ω) (hb_lim : Tendsto b atTop (𝓝 1)) (hu_pos : ∀ t ≥ 0, 0 < u t)
    (hu_le : ∀ t ≥ 0, u t ≤ 1)
    (hu_deriv : ∀ t ≥ 0, HasDerivAt u
      (u t * (Ψ * (1 - u t ^ 2) * b t - Ω * (1 - b t))) t) :
    Tendsto u atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let η : ℝ := min (ε / 2) (1 / 2)
  have hη : 0 < η := lt_min (half_pos hε) (by norm_num)
  have hη_le : η ≤ 1 / 2 := min_le_right _ _
  let c : ℝ := 1 - η
  have hc_pos : 0 < c := by linarith
  have hc_lt1 : c < 1 := by linarith
  have hc2 : 0 < 1 - c ^ 2 := by nlinarith
  let σ : ℝ := Ψ * (1 - c ^ 2) / 4
  have hσ_pos : 0 < σ := by positivity
  let ρ : ℝ := σ / (Ω + Ψ)
  have hρ_pos : 0 < ρ := by positivity
  let b₀ : ℝ := max (1 / 2) (1 - ρ)
  have hb₀_lt1 : b₀ < 1 := max_lt (by norm_num) (by linarith)
  have hb_ev := hb_lim.eventually (Ioi_mem_nhds hb₀_lt1)
  rw [eventually_atTop] at hb_ev
  obtain ⟨T₀, hT₀⟩ := hb_ev
  let T : ℝ := max T₀ 0
  have hT_nn : 0 ≤ T := le_max_right _ _
  have hb_ge : ∀ t ≥ T, b₀ < b t := fun t ht ↦ hT₀ t ((le_max_left _ _).trans ht)
  have hrate : ∀ t ≥ T, u t ≤ c → σ ≤ Ψ * (1 - u t ^ 2) * b t - Ω * (1 - b t) := by
    intro t ht huc
    have hbt := hb_ge t ht
    have hb_half : 1 / 2 < b t := lt_of_le_of_lt (le_max_left _ _) hbt
    have hb_rho : 1 - ρ < b t := lt_of_le_of_lt (le_max_right _ _) hbt
    have hu_nn : 0 ≤ u t := (hu_pos t (hT_nn.trans ht)).le
    have h1u : 1 - c ^ 2 ≤ 1 - u t ^ 2 := by nlinarith
    have hmain1 : 2 * σ ≤ Ψ * (1 - u t ^ 2) * b t := by
      have h1u_nn : 0 ≤ 1 - u t ^ 2 := by
        nlinarith [hu_pos t (hT_nn.trans ht), hu_le t (hT_nn.trans ht)]
      have hmul : Ψ * (1 - c ^ 2) * (1 / 2) ≤ Ψ * (1 - u t ^ 2) * b t :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1u hΨ.le) hb_half.le (by norm_num)
          (mul_nonneg hΨ.le h1u_nn)
      dsimp only [σ]
      linarith
    have hmain2 : Ω * (1 - b t) ≤ σ := by
      have h1_b : 1 - b t ≤ ρ := by linarith
      have hΩ_ρ : Ω * ρ ≤ (Ω + Ψ) * ρ := mul_le_mul_of_nonneg_right (by linarith) hρ_pos.le
      have hsum_ρ : (Ω + Ψ) * ρ = σ := by
        dsimp only [ρ]
        field_simp [(by positivity : Ω + Ψ ≠ 0)]
      exact (mul_le_mul_of_nonneg_left h1_b hΩ.le).trans (hΩ_ρ.trans_eq hsum_ρ)
    linarith
  have htrap : ∀ s ≥ T, c ≤ u s → ∀ t ≥ s, c ≤ u t := by
    intro s hs hus t hts
    by_contra hlt
    push Not at hlt
    let v : ℝ → ℝ := fun r ↦ -u (s + r)
    have hv_deriv : ∀ r ∈ Ico 0 (t - s + 1),
        HasDerivWithinAt v (-(u (s + r) * (Ψ * (1 - u (s + r) ^ 2) * b (s + r) -
          Ω * (1 - b (s + r))))) (Ici r) r := by
      intro r hr
      have hd : HasDerivAt (fun x : ℝ ↦ s + x) 1 r := (hasDerivAt_id' r).const_add s
      have hc := (hu_deriv (s + r) (by linarith [hT_nn, hs, hr.1])).comp r hd
      have hc' : HasDerivAt (fun x : ℝ ↦ u (s + x))
          (u (s + r) * (Ψ * (1 - u (s + r) ^ 2) * b (s + r) - Ω * (1 - b (s + r)))) r := by
        simpa [Function.comp_def, mul_one] using hc
      exact hc'.neg.hasDerivWithinAt
    have hv_cont : ContinuousOn v (Ico 0 (t - s + 1)) := by
      intro r hr
      exact (hu_deriv (s + r) (by linarith [hT_nn, hs, hr.1])).continuousAt.comp_continuousWithinAt
        (continuous_const.add continuous_id).continuousWithinAt |>.neg
    have hv_le : ∀ r ∈ Ico 0 (t - s + 1), -c < v r →
        -(u (s + r) * (Ψ * (1 - u (s + r) ^ 2) * b (s + r) - Ω * (1 - b (s + r)))) ≤ 0 := by
      intro r hr hgt
      have hur : u (s + r) ≤ c := by dsimp only [v] at hgt; linarith
      have hsr : T ≤ s + r := by linarith [hs, hr.1]
      have hur_pos : 0 < u (s + r) := hu_pos (s + r) (hT_nn.trans hsr)
      have hrt := hrate (s + r) hsr hur
      have hmul : σ * u (s + r) ≤ u (s + r) * (Ψ * (1 - u (s + r) ^ 2) * b (s + r) -
          Ω * (1 - b (s + r))) := by
        simpa [mul_comm] using mul_le_mul_of_nonneg_left hrt hur_pos.le
      nlinarith [mul_pos hσ_pos hur_pos]
    have hstay := le_of_hasDerivWithinAt_nonpos_of_gt hv_cont hv_deriv
      (by simp only [v, add_zero]; linarith) hv_le (t - s) ⟨sub_nonneg.mpr hts, by linarith⟩
    have hv_eq : v (t - s) = -u t := by
      simp only [v, add_sub_cancel]
    rw [hv_eq] at hstay
    linarith
  have h_exists : ∃ s ≥ T, c ≤ u s := by
    by_contra hnone
    push Not at hnone
    have hlt_all : ∀ t ≥ T, u t < c := hnone
    let w : ℝ → ℝ := fun r ↦ u (T + r)
    have hw_exp : ∀ r ≥ 0, u T * Real.exp (σ * r) ≤ w r := by
      intro r hr
      let y : ℝ → ℝ := fun x ↦ -Real.log (w x)
      have hy_deriv : ∀ x ∈ Icc 0 r,
          HasDerivWithinAt y (-(Ψ * (1 - w x ^ 2) * b (T + x) - Ω * (1 - b (T + x))))
            (Icc 0 r) x := by
        intro x hx
        have hTx : 0 ≤ T + x := by linarith [hT_nn, hx.1]
        have hw_pos : 0 < w x := hu_pos (T + x) hTx
        have hd : HasDerivAt (fun z : ℝ ↦ T + z) 1 x := (hasDerivAt_id' x).const_add T
        have hs' := (hu_deriv (T + x) hTx).comp x hd
        have hcomp : HasDerivAt w
            (w x * (Ψ * (1 - w x ^ 2) * b (T + x) - Ω * (1 - b (T + x)))) x := by
          simpa [w, Function.comp_def, mul_one] using hs'
        have hlog := (Real.hasDerivAt_log hw_pos.ne').comp x hcomp
        refine hlog.neg.hasDerivWithinAt.congr_deriv ?_
        rw [inv_mul_eq_div, mul_div_cancel_left₀ _ hw_pos.ne']
      have hy_cont : ContinuousOn y (Icc 0 r) := fun x hx ↦
        (hy_deriv x hx).continuousWithinAt
      rcases eq_or_lt_of_le hr with rfl | hr_pos
      · simp [w]
      · obtain ⟨ξ, hξ, hmv⟩ := exists_hasDerivAt_eq_slope y
            (fun x ↦ -(Ψ * (1 - w x ^ 2) * b (T + x) - Ω * (1 - b (T + x))))
            hr_pos hy_cont fun x hx ↦
          (hy_deriv x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
        have hTξ : T ≤ T + ξ := by linarith [hξ.1]
        have hw_lt : w ξ ≤ c := (hlt_all (T + ξ) hTξ).le
        have hrate_ξ := hrate (T + ξ) hTξ hw_lt
        have hslope_le : (y r - y 0) / r ≤ -σ := by
          have : (y r - y 0) / (r - 0) = (y r - y 0) / r := by rw [sub_zero]
          rw [← this, ← hmv]
          linarith
        have hy_diff_le : y r - y 0 ≤ -σ * r := (div_le_iff₀ hr_pos).mp hslope_le
        have hlog_ge : Real.log (u T) + σ * r ≤ Real.log (w r) := by
          dsimp only [y, w] at hy_diff_le
          have hw0 : T + 0 = T := add_zero T
          rw [hw0] at hy_diff_le
          linarith
        have huT_pos : 0 < u T := hu_pos T hT_nn
        have hwr_pos : 0 < w r := hu_pos (T + r) (by linarith [hT_nn, hr])
        rw [← Real.exp_le_exp, Real.exp_log hwr_pos] at hlog_ge
        rw [Real.exp_add, Real.exp_log huT_pos] at hlog_ge
        exact hlog_ge
    have huT_pos : 0 < u T := hu_pos T hT_nn
    have htend : Tendsto (fun r : ℝ ↦ u T * Real.exp (σ * r)) atTop atTop :=
      (Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atTop hσ_pos tendsto_id)).const_mul_atTop
        huT_pos
    obtain ⟨r, hr_big, hr_ge⟩ := ((htend.eventually (eventually_gt_atTop 1)).and
      (eventually_ge_atTop (0 : ℝ))).exists
    have hle1 : u (T + r) ≤ 1 := hu_le (T + r) (by linarith [hT_nn, hr_ge])
    have hge_big : 1 < u (T + r) := hr_big.trans_le (hw_exp r hr_ge)
    linarith
  obtain ⟨s, hs, hus⟩ := h_exists
  rw [eventually_atTop]
  refine ⟨s, fun t ht ↦ ?_⟩
  have hlo : c ≤ u t := htrap s hs hus t ht
  have hhi : u t ≤ 1 := hu_le t (hT_nn.trans (hs.trans ht))
  rw [Real.dist_eq, abs_lt]
  constructor
  · dsimp only [c, η] at hlo
    linarith [min_le_left (ε / 2) (1 / 2)]
  · linarith

/-- Scalar exponential decay to `0`: if `u'(t) = u(t) * (Ψ * (1 - u(t)^2) * b(t) - Ω * (1 - b(t)))`
for all `t ≥ 0` with `0 ≤ u(t) ≤ 1`, `Ω > 0`, and `b(t) → 0` as `t → ∞`, then
`Tendsto u atTop (𝓝 0)`. -/
private lemma tendsto_zero_of_sub_decay {u b : ℝ → ℝ} {Ψ Ω : ℝ}
    (hΩ : 0 < Ω) (hb_lim : Tendsto b atTop (𝓝 0)) (hu_nn : ∀ t ≥ 0, 0 ≤ u t)
    (hu_le : ∀ t ≥ 0, u t ≤ 1)
    (hu_deriv : ∀ t ≥ 0, HasDerivAt u
      (u t * (Ψ * (1 - u t ^ 2) * b t - Ω * (1 - b t))) t) :
    Tendsto u atTop (𝓝 0) := by
  let M : ℝ := |Ψ| + Ω
  have hM : 0 < M := by positivity
  let ρ : ℝ := (Ω / 2) / M
  have hρ : 0 < ρ := by positivity
  have hb_ev := Metric.tendsto_nhds.mp hb_lim ρ hρ
  rw [eventually_atTop] at hb_ev
  obtain ⟨T₀, hT₀⟩ := hb_ev
  let T : ℝ := max T₀ 0
  have hT_nn : 0 ≤ T := le_max_right _ _
  have hdec : ∀ s ∈ Ici T,
      u s * (Ψ * (1 - u s ^ 2) * b s - Ω * (1 - b s)) ≤ -(Ω / 2) * u s := by
    intro s hs
    have hs0 : 0 ≤ s := hT_nn.trans hs
    have hus := hu_nn s hs0
    have hus1 := hu_le s hs0
    have hbs : |b s| < ρ := by
      have hd := hT₀ s ((le_max_left _ _).trans hs)
      rwa [Real.dist_eq, sub_zero] at hd
    have h1u2 : |1 - u s ^ 2| ≤ 1 := by
      rw [abs_of_nonneg (by nlinarith)]
      nlinarith
    have hterm1 : |Ψ * (1 - u s ^ 2) * b s| ≤ |Ψ| * ρ := by
      rw [abs_mul, abs_mul]
      calc |Ψ| * |1 - u s ^ 2| * |b s| ≤ |Ψ| * 1 * ρ :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1u2 (abs_nonneg _)) hbs.le (abs_nonneg _)
              (by positivity)
        _ = |Ψ| * ρ := by ring
    have hterm2 : |Ω * b s| ≤ Ω * ρ := by
      rw [abs_mul, abs_of_pos hΩ]
      exact mul_le_mul_of_nonneg_left hbs.le hΩ.le
    have hsum_le : M * ρ ≤ Ω / 2 := by
      dsimp only [ρ]
      field_simp [hM.ne']
      rfl
    have hcoef : Ψ * (1 - u s ^ 2) * b s - Ω * (1 - b s) ≤ -(Ω / 2) := by
      have h1 : Ψ * (1 - u s ^ 2) * b s ≤ |Ψ| * ρ := (le_abs_self _).trans hterm1
      have h2 : Ω * b s ≤ Ω * ρ := (le_abs_self _).trans hterm2
      dsimp only [M] at hsum_le
      linarith
    have := mul_le_mul_of_nonneg_left hcoef hus
    linarith
  have hbound : ∀ t ≥ T, u t ≤ u T * Real.exp (-(Ω / 2) * (t - T)) := fun t ht ↦
    ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul
      (fun s hs ↦ (hu_deriv s (hT_nn.trans hs)).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hu_deriv s (hT_nn.trans hs)).hasDerivWithinAt) hdec ht
  have hlim_zero : Tendsto (fun t : ℝ ↦ u T * Real.exp (-(Ω / 2) * (t - T))) atTop (𝓝 0) := by
    have hlin : Tendsto (fun t : ℝ ↦ -(Ω / 2) * (t - T)) atTop atBot := by
      have hsub : Tendsto (fun t : ℝ ↦ t - T) atTop atTop := by
        simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-T) tendsto_id
      exact Tendsto.const_mul_atTop_of_neg (by linarith : -(Ω / 2) < 0) hsub
    have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-(Ω / 2) * (t - T))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hlin
    simpa using hexp.const_mul (u T)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_zero ?_ ?_
  · filter_upwards [eventually_ge_atTop T] with t ht
    exact hu_nn t (hT_nn.trans ht)
  · filter_upwards [eventually_ge_atTop T] with t ht
    exact hbound t ht

/-- **Trajectory lift of a forward superstructure connection**: given any global forward
solution `X` of `Φ • simplexVF a` starting within `δ / 2` of `basisVec j` and converging to
`basisVec k` (`j ≠ k`), constructs a maximal integral curve `γ` of
`simplexSimplexAdaptedVF a α ε Φ Ψ Ω` witnessing `[subNetwork ... j → subNetwork ... k]_δ` with
`superProj (γ 0) = X 0`. -/
theorem simplexSimplexAdaptedVF_excitableConn_of_super_traj {N : ℕ} {n : Fin N → ℕ}
    {a : Matrix (Fin N) (Fin N) ℝ}
    {α : ∀ l : Fin N, Matrix (Fin (n l)) (Fin (n l)) ℝ} (hα_diag : ∀ l i, α l i i = 0)
    {ε Φ Ψ Ω : ℝ} (hε0 : 0 < ε) (hε2 : ε < 2) (hΨ : 0 < Ψ) (hΩ : 0 < Ω)
    {j k : Fin N} (hjk : j ≠ k) (i₀ : Fin (n j)) (m₀ : Fin (n k)) {δ : ℝ} (hδ : 0 < δ)
    {X : ℝ → EuclideanSpace ℝ (Fin N)}
    (hX_deriv : ∀ t ≥ 0, HasDerivAt X (Φ • simplexVF a (X t)) t)
    (hX_top : Tendsto X atTop (𝓝 (basisVec k)))
    (hX0_dist : dist (X 0) (basisVec j) < δ / 2) :
    ∃ J γ, IsMaximalIntegralCurve (simplexSimplexAdaptedVF a α ε Φ Ψ Ω) J γ ∧
      γ 0 ∈ Metric.thickening δ (subNetwork a α ε Φ Ψ Ω j) ∧
      (trajOmegaLimit J γ).Nonempty ∧
      trajOmegaLimit J γ ⊆ subNetwork a α ε Φ Ψ Ω k ∧
      superProj (γ 0) = X 0 := by
  classical
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hX_top 1 one_pos)
  let T₁ : ℝ := max T₀ 0
  have hX_cont : ContinuousOn X (Icc 0 T₁) := fun t ht ↦
    (hX_deriv t ht.1).continuousAt.continuousWithinAt
  have hK_img : IsCompact ((fun t ↦ ‖X t‖) '' Icc 0 T₁) :=
    isCompact_Icc.image_of_continuousOn hX_cont.norm
  obtain ⟨M₀, hM₀⟩ := hK_img.bddAbove
  let RX : ℝ := max (max M₀ (‖basisVec k‖ + 1)) 1
  have hRX_pos : 0 < RX := by positivity
  have hX_norm_le : ∀ t ≥ 0, ‖X t‖ ≤ RX := by
    intro t ht
    by_cases ht1 : t ≤ T₁
    · exact (hM₀ ⟨t, ⟨ht, ht1⟩, rfl⟩).trans ((le_max_left _ _).trans (le_max_left _ _))
    · have hgt : T₀ ≤ t := (le_max_left T₀ 0).trans (le_of_not_ge ht1)
      have hd : dist (X t) (basisVec k) < 1 := hT₀ t hgt
      have hnorm : ‖X t‖ ≤ ‖basisVec k‖ + 1 := by
        calc ‖X t‖ = ‖(X t - basisVec k) + basisVec k‖ := by abel_nf
          _ ≤ ‖X t - basisVec k‖ + ‖basisVec k‖ := norm_add_le _ _
          _ ≤ 1 + ‖basisVec k‖ := by rw [← dist_eq_norm]; linarith
          _ = ‖basisVec k‖ + 1 := add_comm _ _
      exact hnorm.trans ((le_max_right _ _).trans (le_max_left _ _))
  let η : ℝ := min (δ / 4) (1 / 2)
  have hη_pos : 0 < η := lt_min (by positivity) (by norm_num)
  have hη_le1 : η ≤ 1 := (min_le_right _ _).trans (by norm_num)
  let x₀ : HierSpace N n := WithLp.toLp 2 fun idx ↦
    match idx with
    | Sum.inl l => X 0 l
    | Sum.inr ⟨l, m⟩ =>
        if (⟨l, m⟩ : Σ p, Fin (n p)) = ⟨j, i₀⟩ then 1
        else if (⟨l, m⟩ : Σ p, Fin (n p)) = ⟨k, m₀⟩ then η
        else 0
  have hjk_sig : (⟨j, i₀⟩ : Σ p, Fin (n p)) ≠ ⟨k, m₀⟩ := fun h ↦
    hjk (Sigma.ext_iff.mp h).1
  have hx₀_j : x₀ (Sum.inr ⟨j, i₀⟩) = 1 := by simp [x₀]
  have hx₀_k : x₀ (Sum.inr ⟨k, m₀⟩) = η := by simp [x₀, hjk_sig.symm]
  have hx₀_zero : ∀ (l : Fin N) (m : Fin (n l)),
      (⟨l, m⟩ : Σ p, Fin (n p)) ≠ ⟨j, i₀⟩ →
      (⟨l, m⟩ : Σ p, Fin (n p)) ≠ ⟨k, m₀⟩ →
      x₀ (Sum.inr ⟨l, m⟩) = 0 := fun l m h1 h2 ↦ by
    simp [x₀, h1, h2]
  have hx₀_super : superProj x₀ = X 0 := by ext l; simp [x₀]
  have hx₀_dist : dist x₀ (sliceEmbed j (basisVec i₀)) < δ := by
    have hdist_sq : dist x₀ (sliceEmbed j (basisVec i₀)) ^ 2 =
        dist (X 0) (basisVec j) ^ 2 + η ^ 2 := by
      rw [dist_eq_norm, dist_eq_norm, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      rw [Fintype.sum_sum_type, Fintype.sum_sigma]
      have hinl : (∑ l : Fin N, ‖(x₀ - sliceEmbed j (basisVec i₀)) (Sum.inl l)‖ ^ 2) =
          ∑ l : Fin N, ‖(X 0 - basisVec j) l‖ ^ 2 := by
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        simp [x₀]
      have hinr : (∑ l : Fin N, ∑ m : Fin (n l),
          ‖(x₀ - sliceEmbed j (basisVec i₀)) (Sum.inr ⟨l, m⟩)‖ ^ 2) = η ^ 2 := by
        rw [Finset.sum_eq_single k]
        · rw [Finset.sum_eq_single m₀]
          · simp [hx₀_k, hjk.symm, Real.norm_eq_abs, sq_abs]
          · intro m _ hmm
            have hneq_j : (⟨k, m⟩ : Σ p, Fin (n p)) ≠ ⟨j, i₀⟩ := fun h ↦
              hjk (Sigma.ext_iff.mp h).1.symm
            have hneq_k : (⟨k, m⟩ : Σ p, Fin (n p)) ≠ ⟨k, m₀⟩ := fun h ↦
              hmm (eq_of_heq (Sigma.ext_iff.mp h).2)
            simp [hx₀_zero k m hneq_j hneq_k, hjk.symm]
          · intro hm; exact False.elim (hm (Finset.mem_univ _))
        · intro l _ hlk
          rw [Finset.sum_eq_zero]
          intro m _
          by_cases hlj : l = j
          · subst hlj
            by_cases hmi : m = i₀
            · subst hmi; simp [hx₀_j]
            · have hneq_j : (⟨l, m⟩ : Σ p, Fin (n p)) ≠ ⟨l, i₀⟩ := fun h ↦
                hmi (eq_of_heq (Sigma.ext_iff.mp h).2)
              have hneq_k : (⟨l, m⟩ : Σ p, Fin (n p)) ≠ ⟨k, m₀⟩ := fun h ↦
                hlk (Sigma.ext_iff.mp h).1
              simp [hx₀_zero l m hneq_j hneq_k, hmi]
          · have hneq_j : (⟨l, m⟩ : Σ p, Fin (n p)) ≠ ⟨j, i₀⟩ := fun h ↦
              hlj (Sigma.ext_iff.mp h).1
            have hneq_k : (⟨l, m⟩ : Σ p, Fin (n p)) ≠ ⟨k, m₀⟩ := fun h ↦
              hlk (Sigma.ext_iff.mp h).1
            simp [hx₀_zero l m hneq_j hneq_k, hlj]
        · intro hk; exact False.elim (hk (Finset.mem_univ _))
      rw [hinl, hinr]
    have hsq_lt : dist x₀ (sliceEmbed j (basisVec i₀)) ^ 2 < δ ^ 2 := by
      have hX_sq : dist (X 0) (basisVec j) ^ 2 < (δ / 2) ^ 2 :=
        sq_lt_sq' (by linarith [dist_nonneg (x := X 0) (y := basisVec j)]) hX0_dist
      have hη_sq : η ^ 2 ≤ (δ / 4) ^ 2 :=
        sq_le_sq' (by linarith) (min_le_left _ _)
      rw [hdist_sq]
      nlinarith [sq_pos_of_pos hδ]
    exact lt_of_pow_lt_pow_left₀ 2 hδ.le hsq_lt
  let R : ℝ := Real.sqrt (RX ^ 2 + 2)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  let K : Set (HierSpace N n) := closedBall 0 R
  have hK_compact : IsCompact K := isCompact_closedBall 0 R
  have hvf_cont : ContDiff ℝ 1 (simplexSimplexAdaptedVF a α ε Φ Ψ Ω) :=
    simplexSimplexAdaptedVF_contDiff a α hε0 Φ Ψ Ω
  have htrap : ∀ (T : ℝ) (γ : ℝ → HierSpace N n), 0 < T → γ 0 = x₀ →
      (∀ t ∈ Ico 0 T,
        HasDerivWithinAt γ (simplexSimplexAdaptedVF a α ε Φ Ψ Ω (γ t)) (Ici 0) t) →
      ∀ t ∈ Ico 0 T, γ t ∈ K := by
    intro T γ hT hγ0 hγ_ic t ht
    have hγ_cont : ContinuousOn γ (Ico 0 T) := fun r hr ↦
      (hγ_ic r hr).continuousWithinAt.mono Ico_subset_Ici_self
    have hsuper_eq := superProj_eqOn_Ico α Φ Ψ Ω hT hγ_ic hX_deriv
      (by rw [hγ0, hx₀_super]) ht
    have hsub_inv := twoBlock_invariance_Ico hα_diag hε0 hΨ hΩ hjk hT hγ_cont
      hγ_ic (by rw [hγ0, hx₀_j]; norm_num) (by rw [hγ0, hx₀_j])
      (by rw [hγ0, hx₀_k]; exact hη_pos) (by rw [hγ0, hx₀_k]; exact hη_le1)
      (fun l m h1 h2 ↦ by rw [hγ0]; exact hx₀_zero l m h1 h2) t ht
    rw [mem_closedBall_zero_iff]
    have hnorm_sq : ‖γ t‖ ^ 2 ≤ RX ^ 2 + 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, Fintype.sum_sigma]
      have hsup : (∑ l : Fin N, ‖γ t (Sum.inl l)‖ ^ 2) ≤ RX ^ 2 := by
        have heq : (∑ l : Fin N, ‖γ t (Sum.inl l)‖ ^ 2) = ‖superProj (γ t)‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          rfl
        have hsuper_val : superProj (γ t) = X t := hsuper_eq
        rw [heq, hsuper_val]
        exact sq_le_sq' (by linarith [norm_nonneg (X t)]) (hX_norm_le t ht.1)
      have hsub : (∑ l : Fin N, ∑ m : Fin (n l), ‖γ t (Sum.inr ⟨l, m⟩)‖ ^ 2) ≤ 2 := by
        have hterm : ∀ l : Fin N, (∑ m : Fin (n l), ‖γ t (Sum.inr ⟨l, m⟩)‖ ^ 2) =
            (if l = j then (γ t (Sum.inr ⟨j, i₀⟩)) ^ 2 else 0) +
              (if l = k then (γ t (Sum.inr ⟨k, m₀⟩)) ^ 2 else 0) := by
          intro l
          by_cases hlj : l = j
          · subst hlj
            rw [Finset.sum_eq_single i₀]
            · simp [hjk, Real.norm_eq_abs, sq_abs]
            · intro m _ hmi
              have hm0 := hsub_inv.2.2.2.2 l m (fun h ↦ hmi (eq_of_heq (Sigma.ext_iff.mp h).2))
                (fun h ↦ hjk (Sigma.ext_iff.mp h).1)
              simp [hm0]
            · intro hi; exact False.elim (hi (Finset.mem_univ _))
          · by_cases hlk : l = k
            · subst hlk
              rw [Finset.sum_eq_single m₀]
              · simp [hlj, Real.norm_eq_abs, sq_abs]
              · intro m _ hmk
                have hm0 := hsub_inv.2.2.2.2 l m (fun h ↦ hlj (Sigma.ext_iff.mp h).1)
                  (fun h ↦ hmk (eq_of_heq (Sigma.ext_iff.mp h).2))
                simp [hm0]
              · intro hm; exact False.elim (hm (Finset.mem_univ _))
            · rw [Finset.sum_eq_zero]
              · simp [hlj, hlk]
              · intro m _
                have hm0 := hsub_inv.2.2.2.2 l m (fun h ↦ hlj (Sigma.ext_iff.mp h).1)
                  (fun h ↦ hlk (Sigma.ext_iff.mp h).1)
                simp [hm0]
        rw [Finset.sum_congr rfl fun l _ ↦ hterm l, Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have hj_sq : (γ t (Sum.inr ⟨j, i₀⟩)) ^ 2 ≤ 1 := by
          nlinarith [hsub_inv.1, hsub_inv.2.1]
        have hk_sq : (γ t (Sum.inr ⟨k, m₀⟩)) ^ 2 ≤ 1 := by
          nlinarith [hsub_inv.2.2.1, hsub_inv.2.2.2.1]
        linarith
      linarith
    exact le_of_sq_le_sq (by simpa [R, Real.sq_sqrt (by positivity : 0 ≤ RX ^ 2 + 2)] using
      hnorm_sq) hR_pos.le
  obtain ⟨γ_fwd, hγfwd_0, hγfwd_sol, -⟩ :=
    existsUnique_globalForward_of_compactTrapping hvf_cont hK_compact htrap
  obtain ⟨J, γ, hJ_open, hJ_ord, h0J, hγ0, hγ_sol, huniq_open, huniq_Ico, -⟩ :=
    exists_maximalSolution_univ hvf_cont x₀
  have hγ_max : IsMaximalIntegralCurve (simplexSimplexAdaptedVF a α ε Φ Ψ Ω) J γ :=
    ⟨⟨hJ_open, hJ_ord, h0J, hγ_sol⟩,
      fun J' δ hδ hδ0 ↦ (huniq_open J' δ hδ.1 hδ.2.1 hδ.2.2.1 (hδ0.trans hγ0) hδ.2.2.2).1⟩
  have hIci_sub : Ici (0 : ℝ) ⊆ J := fun t ht ↦ by
    have hsub := (huniq_Ico (t + 1) γ_fwd (by linarith [show 0 ≤ t from ht]) hγfwd_0
      (fun r hr ↦ (hγfwd_sol r hr.1).2.hasDerivWithinAt)).1
    exact hsub ⟨ht, by linarith⟩
  have hγ_eq_fwd : EqOn γ γ_fwd (Ici 0) := fun t ht ↦ by
    have heq := (huniq_Ico (t + 1) γ_fwd (by linarith [show 0 ≤ t from ht]) hγfwd_0
      (fun r hr ↦ (hγfwd_sol r hr.1).2.hasDerivWithinAt)).2 ⟨ht, by linarith⟩
    exact heq.symm
  have hsuper_Ici : ∀ t ≥ 0, superProj (γ t) = X t := fun t ht ↦ by
    have hT : 0 < t + 1 := by linarith
    have heq := superProj_eqOn_Ico α Φ Ψ Ω hT
      (fun r hr ↦ (hγfwd_sol r hr.1).2.hasDerivWithinAt) hX_deriv (by rw [hγfwd_0, hx₀_super])
      ⟨ht, by linarith⟩
    rw [hγ_eq_fwd ht]
    exact heq
  have hinv_Ici : ∀ t ≥ 0,
      0 < γ t (Sum.inr ⟨j, i₀⟩) ∧ γ t (Sum.inr ⟨j, i₀⟩) ≤ 1 ∧
      0 < γ t (Sum.inr ⟨k, m₀⟩) ∧ γ t (Sum.inr ⟨k, m₀⟩) ≤ 1 ∧
      (∀ (l : Fin N) (m : Fin (n l)),
        (⟨l, m⟩ : Σ p, Fin (n p)) ≠ ⟨j, i₀⟩ →
        (⟨l, m⟩ : Σ p, Fin (n p)) ≠ ⟨k, m₀⟩ →
        γ t (Sum.inr ⟨l, m⟩) = 0) := fun t ht ↦ by
    have h := twoBlock_invariance_Ico hα_diag hε0 hΨ hΩ hjk (T := t + 1) (by linarith)
      (fun r hr ↦ (hγfwd_sol r hr.1).2.continuousAt.continuousWithinAt)
      (fun r hr ↦ (hγfwd_sol r hr.1).2.hasDerivWithinAt)
      (by rw [hγfwd_0, hx₀_j]; norm_num) (by rw [hγfwd_0, hx₀_j])
      (by rw [hγfwd_0, hx₀_k]; exact hη_pos) (by rw [hγfwd_0, hx₀_k]; exact hη_le1)
      (fun l m h1 h2 ↦ by rw [hγfwd_0]; exact hx₀_zero l m h1 h2) t ⟨ht, by linarith⟩
    simpa [hγ_eq_fwd ht] using h
  have hbj_lim : Tendsto (fun t ↦ subBumpFn ε j (X t)) atTop (𝓝 0) := by
    have hdist_lim : Tendsto (fun t ↦ ‖X t - basisVec j‖ ^ 2) atTop
        (𝓝 (‖basisVec k - basisVec j‖ ^ 2)) :=
      ((continuous_norm.pow 2).comp (continuous_id.sub continuous_const)).continuousAt.tendsto.comp
        hX_top
    rw [norm_sub_rev, norm_sq_basisVec_sub_basisVec hjk] at hdist_lim
    have hev : ∀ᶠ t in atTop, ε < ‖X t - basisVec j‖ ^ 2 :=
      hdist_lim.eventually (Ioi_mem_nhds hε2)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev] with t ht
    exact (subBumpFn_eq_zero_of_le_sq_norm hε0 j ht.le).symm
  have hbk_lim : Tendsto (fun t ↦ subBumpFn ε k (X t)) atTop (𝓝 1) := by
    have hcont : Continuous (subBumpFn (N := N) ε k) :=
      (subBumpFn_contDiff (m := 1) hε0 k).continuous
    simpa [Function.comp_def, subBumpFn_basisVec_self] using hcont.continuousAt.tendsto.comp hX_top
  let uj : ℝ → ℝ := fun t ↦ γ t (Sum.inr ⟨j, i₀⟩)
  let uk : ℝ → ℝ := fun t ↦ γ t (Sum.inr ⟨k, m₀⟩)
  have huj_deriv : ∀ t ≥ 0, HasDerivAt uj
      (uj t * (Ψ * (1 - uj t ^ 2) * subBumpFn ε j (X t) -
        Ω * (1 - subBumpFn ε j (X t)))) t := by
    intro t ht
    have hd := (EuclideanSpace.proj (𝕜 := ℝ) (ι := HierIdx N n)
      (Sum.inr (⟨j, i₀⟩ : Σ p, Fin (n p)))).hasFDerivAt.comp_hasDerivAt t
      (hγ_sol t (hIci_sub ht))
    have hnorm : ‖subProj (γ t) j‖ ^ 2 = (uj t) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single i₀]
      · simp [uj]
      · intro m _ hmi
        have hm0 := (hinv_Ici t ht).2.2.2.2 j m
          (fun h ↦ hmi (eq_of_heq (Sigma.ext_iff.mp h).2))
          (fun h ↦ hjk (Sigma.ext_iff.mp h).1)
        simp [hm0]
      · intro hi; exact False.elim (hi (Finset.mem_univ _))
    have hsum : ∑ m : Fin (n j), α j m i₀ * (subProj (γ t) j m) ^ 2 = 0 := by
      rw [Finset.sum_eq_single i₀]
      · simp [hα_diag j i₀]
      · intro m _ hmi
        have hm0 := (hinv_Ici t ht).2.2.2.2 j m
          (fun h ↦ hmi (eq_of_heq (Sigma.ext_iff.mp h).2))
          (fun h ↦ hjk (Sigma.ext_iff.mp h).1)
        simp [hm0]
      · intro hi; exact False.elim (hi (Finset.mem_univ _))
    refine hd.congr_deriv ?_
    change simplexSimplexAdaptedVF a α ε Φ Ψ Ω (γ t) (Sum.inr ⟨j, i₀⟩) =
      uj t * (Ψ * (1 - uj t ^ 2) * subBumpFn ε j (X t) - Ω * (1 - subBumpFn ε j (X t)))
    rw [simplexSimplexAdaptedVF_inr, simplexVF_apply, subProj_apply, hsuper_Ici t ht,
      hnorm, hsum, add_zero]
    dsimp only [uj]
    ring
  have huk_deriv : ∀ t ≥ 0, HasDerivAt uk
      (uk t * (Ψ * (1 - uk t ^ 2) * subBumpFn ε k (X t) -
        Ω * (1 - subBumpFn ε k (X t)))) t := by
    intro t ht
    have hd := (EuclideanSpace.proj (𝕜 := ℝ) (ι := HierIdx N n)
      (Sum.inr (⟨k, m₀⟩ : Σ p, Fin (n p)))).hasFDerivAt.comp_hasDerivAt t
      (hγ_sol t (hIci_sub ht))
    have hnorm : ‖subProj (γ t) k‖ ^ 2 = (uk t) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single m₀]
      · simp [uk]
      · intro m _ hmk
        have hm0 := (hinv_Ici t ht).2.2.2.2 k m (fun h ↦ hjk (Sigma.ext_iff.mp h).1.symm)
          (fun h ↦ hmk (eq_of_heq (Sigma.ext_iff.mp h).2))
        simp [hm0]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    have hsum : ∑ m : Fin (n k), α k m m₀ * (subProj (γ t) k m) ^ 2 = 0 := by
      rw [Finset.sum_eq_single m₀]
      · simp [hα_diag k m₀]
      · intro m _ hmk
        have hm0 := (hinv_Ici t ht).2.2.2.2 k m (fun h ↦ hjk (Sigma.ext_iff.mp h).1.symm)
          (fun h ↦ hmk (eq_of_heq (Sigma.ext_iff.mp h).2))
        simp [hm0]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    refine hd.congr_deriv ?_
    change simplexSimplexAdaptedVF a α ε Φ Ψ Ω (γ t) (Sum.inr ⟨k, m₀⟩) =
      uk t * (Ψ * (1 - uk t ^ 2) * subBumpFn ε k (X t) - Ω * (1 - subBumpFn ε k (X t)))
    rw [simplexSimplexAdaptedVF_inr, simplexVF_apply, subProj_apply, hsuper_Ici t ht,
      hnorm, hsum, add_zero]
    dsimp only [uk]
    ring
  have huj_lim : Tendsto uj atTop (𝓝 0) :=
    tendsto_zero_of_sub_decay hΩ hbj_lim (fun t ht ↦ (hinv_Ici t ht).1.le)
      (fun t ht ↦ (hinv_Ici t ht).2.1) huj_deriv
  have huk_lim : Tendsto uk atTop (𝓝 1) :=
    tendsto_one_of_sub_logistic hΨ hΩ hbk_lim (fun t ht ↦ (hinv_Ici t ht).2.2.1)
      (fun t ht ↦ (hinv_Ici t ht).2.2.2.1) huk_deriv
  have hγ_top : Tendsto γ atTop (𝓝 (sliceEmbed k (basisVec m₀))) := by
    have hpi : Tendsto (fun t idx ↦ γ t idx) atTop
        (𝓝 (fun idx ↦ sliceEmbed k (basisVec m₀) idx)) := by
      rw [tendsto_pi_nhds]
      rintro (l | ⟨l, m⟩)
      · have hev : ∀ᶠ t in atTop, γ t (Sum.inl l) = X t l := by
          filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
          have := congrArg (fun v : EuclideanSpace ℝ (Fin N) ↦ v l) (hsuper_Ici t ht)
          simpa [superProj_apply] using this
        have hX_l : Tendsto (fun t ↦ X t l) atTop (𝓝 (basisVec k l)) :=
          ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin N) l).continuous.continuousAt.tendsto).comp
            hX_top
        simpa using hX_l.congr' (EventuallyEq.symm hev)
      · by_cases hlj : l = j
        · subst hlj
          by_cases hmi : m = i₀
          · subst hmi
            simpa [uj, hjk] using huj_lim
          · have hev : ∀ᶠ t in atTop, γ t (Sum.inr ⟨l, m⟩) = 0 := by
              filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
              exact (hinv_Ici t ht).2.2.2.2 l m
                (fun h ↦ hmi (eq_of_heq (Sigma.ext_iff.mp h).2))
                (fun h ↦ hjk (Sigma.ext_iff.mp h).1)
            simpa [hjk] using tendsto_const_nhds.congr' (EventuallyEq.symm hev)
        · by_cases hlk : l = k
          · subst hlk
            by_cases hmk : m = m₀
            · subst hmk
              simpa [uk] using huk_lim
            · have hev : ∀ᶠ t in atTop, γ t (Sum.inr ⟨l, m⟩) = 0 := by
                filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
                exact (hinv_Ici t ht).2.2.2.2 l m (fun h ↦ hlj (Sigma.ext_iff.mp h).1)
                  (fun h ↦ hmk (eq_of_heq (Sigma.ext_iff.mp h).2))
              simpa [hmk] using tendsto_const_nhds.congr' (EventuallyEq.symm hev)
          · have hev : ∀ᶠ t in atTop, γ t (Sum.inr ⟨l, m⟩) = 0 := by
              filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
              exact (hinv_Ici t ht).2.2.2.2 l m (fun h ↦ hlj (Sigma.ext_iff.mp h).1)
                (fun h ↦ hlk (Sigma.ext_iff.mp h).1)
            simpa [hlk] using tendsto_const_nhds.congr' (EventuallyEq.symm hev)
    exact (@PiLp.continuous_toLp 2 (HierIdx N n) (fun _ ↦ ℝ) _).continuousAt.tendsto.comp hpi
  let target := sliceEmbed (N := N) (n := n) k (basisVec m₀)
  refine ⟨J, γ, hγ_max, ?_, ⟨target, ?_⟩, ?_, ?_⟩
  · rw [Metric.mem_thickening_iff]
    exact ⟨sliceEmbed j (basisVec i₀),
      sliceEmbed_basisVec_mem_subNetwork a α ε Φ Ψ Ω j i₀,
      by rwa [hγ0]⟩
  · rw [trajOmegaLimit_of_Ici_subset hIci_sub, mem_omegaLimit_singleton_iff_mapClusterPt]
    exact hγ_top.mapClusterPt
  · rw [trajOmegaLimit_of_Ici_subset hIci_sub]
    intro z hz
    rw [mem_omegaLimit_singleton_iff_mapClusterPt] at hz
    have hzeq : z = target := by
      by_contra hne
      obtain ⟨U, V, hUo, hVo, hzU, htV, hdisj⟩ := t2_separation hne
      have hfreq := (mapClusterPt_iff_frequently.mp hz) U (hUo.mem_nhds hzU)
      have hev := hγ_top.eventually (hVo.mem_nhds htV)
      obtain ⟨t, htV', htU'⟩ := (hev.and_frequently hfreq).exists
      exact hdisj.notMem_of_mem_left htU' htV'
    subst hzeq
    exact sliceEmbed_basisVec_mem_subNetwork a α ε Φ Ψ Ω k m₀
  · rw [hγ0, hx₀_super]

/-- **Lift of a forward superstructure connection**: given any global forward solution `X` of
`Φ • simplexVF a` starting within `δ / 2` of `basisVec j` and converging to `basisVec k`
(`j ≠ k`), the coupled system `simplexSimplexAdaptedVF a α ε Φ Ψ Ω` exhibits an excitable
connection `[subNetwork ... j → subNetwork ... k]_δ`. -/
theorem simplexSimplexAdaptedVF_excitableConn_of_super {N : ℕ} {n : Fin N → ℕ}
    {a : Matrix (Fin N) (Fin N) ℝ}
    {α : ∀ l : Fin N, Matrix (Fin (n l)) (Fin (n l)) ℝ} (hα_diag : ∀ l i, α l i i = 0)
    {ε Φ Ψ Ω : ℝ} (hε0 : 0 < ε) (hε2 : ε < 2) (hΨ : 0 < Ψ) (hΩ : 0 < Ω)
    {j k : Fin N} (hjk : j ≠ k) (i₀ : Fin (n j)) (m₀ : Fin (n k)) {δ : ℝ} (hδ : 0 < δ)
    {X : ℝ → EuclideanSpace ℝ (Fin N)}
    (hX_deriv : ∀ t ≥ 0, HasDerivAt X (Φ • simplexVF a (X t)) t)
    (hX_top : Tendsto X atTop (𝓝 (basisVec k)))
    (hX0_dist : dist (X 0) (basisVec j) < δ / 2) :
    HasExcitableConn (simplexSimplexAdaptedVF a α ε Φ Ψ Ω) δ
      (subNetwork a α ε Φ Ψ Ω j) (subNetwork a α ε Φ Ψ Ω k) := by
  obtain ⟨J, γ, hγ, h0, hne, hsub, -⟩ := simplexSimplexAdaptedVF_excitableConn_of_super_traj
    hα_diag hε0 hε2 hΨ hΩ hjk i₀ m₀ hδ hX_deriv hX_top hX0_dist
  exact ⟨J, γ, hγ, h0, hne, hsub⟩

/-- **Forward excitable connection between subnetworks (`thm:simplex_simplex`)**:
for any `j ≠ k` with `a j j = 0`, `a k k = 0`, `a j k > 0`, `a k j < 0`, `α l i i = 0`,
`0 < ε < 2`, `0 < Φ, Ψ, Ω`, `i₀ : Fin (n j)`, and `m₀ : Fin (n k)`, there is an excitable
connection `[subNetwork a α ε Φ Ψ Ω j → subNetwork a α ε Φ Ψ Ω k]_δ` for every `δ > 0`,
witnessed by a trajectory in `{X_l = 0, x^l = 0 | l ≠ j, k}` starting within `δ` of
`sliceEmbed j (basisVec i₀)` and converging to `sliceEmbed k (basisVec m₀)`. -/
theorem simplexSimplexAdaptedVF_excitableConn {N : ℕ} {n : Fin N → ℕ}
    {a : Matrix (Fin N) (Fin N) ℝ} (ha_diag : ∀ l, a l l = 0)
    {α : ∀ l : Fin N, Matrix (Fin (n l)) (Fin (n l)) ℝ} (hα_diag : ∀ l i, α l i i = 0)
    {ε Φ Ψ Ω : ℝ} (hε0 : 0 < ε) (hε2 : ε < 2) (hΦ : 0 < Φ) (hΨ : 0 < Ψ) (hΩ : 0 < Ω)
    {j k : Fin N} (hjk : j ≠ k) (hpos : 0 < a j k) (hneg : a k j < 0)
    (i₀ : Fin (n j)) (m₀ : Fin (n k)) {δ : ℝ} (hδ : 0 < δ) :
    HasExcitableConn (simplexSimplexAdaptedVF a α ε Φ Ψ Ω) δ
      (subNetwork a α ε Φ Ψ Ω j) (subNetwork a α ε Φ Ψ Ω k) := by
  obtain ⟨X₀, hX₀_max, hX₀_bot, hX₀_top, _⟩ :=
    simplexVF_twoDim_exists hjk (ha_diag j) (ha_diag k) hpos hneg
  have hX₀_ev := Metric.tendsto_nhds.mp hX₀_bot (δ / 2) (half_pos hδ)
  rw [eventually_atBot] at hX₀_ev
  obtain ⟨s, hs⟩ := hX₀_ev
  let X : ℝ → EuclideanSpace ℝ (Fin N) := fun t ↦ X₀ (s + Φ * t)
  have hX_deriv : ∀ t : ℝ, HasDerivAt X (Φ • simplexVF a (X t)) t := fun t ↦ by
    have hd : HasDerivAt (fun r : ℝ ↦ s + Φ * r) Φ t := by
      simpa using ((hasDerivAt_id' t).const_mul Φ).const_add s
    exact (hX₀_max.1.2.2.2 (s + Φ * t) (mem_univ _)).scomp t hd
  have hX_top : Tendsto X atTop (𝓝 (basisVec k)) := by
    have hlin : Tendsto (fun t : ℝ ↦ s + Φ * t) atTop atTop :=
      tendsto_atTop_add_const_left atTop s (Tendsto.const_mul_atTop hΦ tendsto_id)
    exact hX₀_top.comp hlin
  have hX0_dist : dist (X 0) (basisVec j) < δ / 2 := by
    simpa [X] using hs s le_rfl
  exact simplexSimplexAdaptedVF_excitableConn_of_super hα_diag hε0 hε2 hΨ hΩ hjk i₀ m₀ hδ
    (fun t _ ↦ hX_deriv t) hX_top hX0_dist

end ForwardConnection

end Papers.arxiv_2603_06157

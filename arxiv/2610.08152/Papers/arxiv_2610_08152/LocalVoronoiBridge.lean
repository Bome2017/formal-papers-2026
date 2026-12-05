module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isabella Yin, Laura P. Schaposnik,
   "Movement Stability of D-Optimal Sensor Placement Under Projector Perturbations",
   arXiv:2610.08152, https://arxiv.org/abs/2610.08152. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_08152.MainStability
public import Papers.arxiv_2610_08152.DavisKahanLaplacian
public import Papers.arxiv_2610_08152.SturmImpossibility

import TauCeti.Analysis.Matrix.EntrywiseOpNorm

/-!
# Losslessness of P-Hop and Strict Voronoi Restrictions (Section 6)

Formalizes Section 6 (`\label{sec:bridge}`, L817–975) of `ArXivPaper1_Final.tex`, bridging the
stability and impossibility analyses to constrained local sensor placement restrictions, with a
concrete non-vacuity witness for the standing stability hypotheses:

1. Constrained maximizers `argmaxConstrained` and the `P`-hop matching ball `pHopBall`, together
   with Theorem 6.1 (`\label{thm:bridge}`, `pHopBridge`) showing that `M_t(P) > B_t` makes
   `P`-hop restriction lossless in both optimal value and `argmax` set.
2. Proposition 6.2 (`\label{prop:bridge_sharp}`, `pHopBridge_sharp_no_separation`): sharpness on a
   weighted path showing that when `M_t(P) = 0`, `P`-hop restriction can strictly lose the global
   optimum even under arbitrarily small perturbations satisfying both smallness conditions of
   Theorem 3.4.
3. Section 6.1 (`\label{cor:voronoi}`, `\label{prop:separation}`, `\label{cor:voronoi_sep}`):
   strict Voronoi cells `strictVoronoiCell`, pairwise disjointness, the local feasible family
   `voronoiLocalFamily`, losslessness under compatibility (`voronoi_lossless_of_compatible`), the
   `2P` separation criterion (`mem_strictVoronoiCell_of_separation`, `compatible_of_separation`),
   and losslessness under `m = 1` or `2P` separation (`voronoi_lossless_of_separation`).
4. Concrete non-vacuity witness `nonvacuous_standing_hypotheses_witness` on
   `SimpleGraph.pathGraph 4` (`K = 2`, `m = 1`, `P = 1`, `Proj_t ≠ Proj_next`, `r > 0`) jointly
   satisfying all standing hypotheses of Theorem 3.4 and Theorem 6.1.

## Source correspondence

`ArXivPaper1_Final.tex`, Section 6 (`\label{sec:bridge}`,
L817–975):
- Theorem 6.1 (`\label{thm:bridge}`): `pHopBridge`.
- Proposition 6.2 (`\label{prop:bridge_sharp}`): `pHopBridge_sharp_no_separation`.
- Section 6.1 Voronoi definitions: `strictVoronoiCell`, `strictVoronoiCell_pairwise_disjoint`,
  `voronoiLocalFamily`, `voronoiLocalFamily_card_eq`.
- Corollary 6.3 (`\label{cor:voronoi}`): `voronoi_lossless_of_compatible`.
- Proposition 6.4 (`\label{prop:separation}`): `mem_strictVoronoiCell_of_separation`,
  `compatible_of_separation`.
- Corollary 6.5 (`\label{cor:voronoi_sep}`): `voronoi_lossless_of_separation`.
-/

public section

noncomputable section

open scoped BigOperators Matrix MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace

namespace Papers.arxiv_2610_08152

/-! ### 1. P-Hop Constrained Optimization and Theorem 6.1 (`pHopBridge`) -/

section PHopBridge

variable {V : Type*}

/-- Constrained `argmax` of `f : Finset V → EReal` over a feasible family `ℱ : Set (Finset V)`. -/
def argmaxConstrained (f : Finset V → EReal) (ℱ : Set (Finset V)) : Set (Finset V) :=
  {S ∈ ℱ | ∀ S' ∈ ℱ, f S' ≤ f S}

theorem argmaxConstrained_def (f : Finset V → EReal) (ℱ : Set (Finset V)) :
    argmaxConstrained f ℱ = {S ∈ ℱ | ∀ S' ∈ ℱ, f S' ≤ f S} := by
  unfold argmaxConstrained; rfl

@[simp]
theorem mem_argmaxConstrained_iff {f : Finset V → EReal} {ℱ : Set (Finset V)} {S : Finset V} :
    S ∈ argmaxConstrained f ℱ ↔ S ∈ ℱ ∧ ∀ S' ∈ ℱ, f S' ≤ f S := by
  rw [argmaxConstrained_def]; rfl

/-- The `P`-hop bottleneck-matching ball around `S_star` on `G_mv` among `m`-subsets. -/
def pHopBall [DecidableEq V] (G_mv : SimpleGraph V) (m : ℕ) (S_star : Finset V) (P : ℕ) :
    Set (Finset V) :=
  {S : Finset V | S.card = m ∧ bottleneckDist G_mv S S_star ≤ P}

theorem pHopBall_def [DecidableEq V] (G_mv : SimpleGraph V) (m : ℕ) (S_star : Finset V) (P : ℕ) :
    pHopBall G_mv m S_star P = {S : Finset V | S.card = m ∧ bottleneckDist G_mv S S_star ≤ P} := by
  unfold pHopBall; rfl

@[simp]
theorem mem_pHopBall_iff [DecidableEq V] {G_mv : SimpleGraph V} {m : ℕ} {S_star : Finset V}
    {P : ℕ} {S : Finset V} :
    S ∈ pHopBall G_mv m S_star P ↔ S.card = m ∧ bottleneckDist G_mv S S_star ≤ P := by
  rw [pHopBall_def]; rfl

private lemma iSup_mem_eq_iSup_of_exists_argmax {f : Finset V → EReal} {ℱ : Set (Finset V)}
    {m : ℕ} (hsub : ∀ S ∈ ℱ, S.card = m) {S : Finset V} (hS : S ∈ argmaxConfig f m)
    (hSℱ : S ∈ ℱ) :
    (⨆ (S' : Finset V) (_ : S' ∈ ℱ), f S') = ⨆ (S' : Finset V) (_ : S'.card = m), f S' := by
  refine le_antisymm ?_ ?_
  · exact iSup_le fun S' ↦ iSup_le fun hS' ↦
      le_iSup_of_le S' (le_iSup_of_le (hsub S' hS') le_rfl)
  · exact iSup_le fun S' ↦ iSup_le fun hS' ↦
      (hS.2 S' hS').trans (le_iSup_of_le S (le_iSup_of_le hSℱ le_rfl))

private lemma argmaxConstrained_eq_argmaxConfig {f : Finset V → EReal} {ℱ : Set (Finset V)}
    {m : ℕ} (hsub : ∀ S ∈ ℱ, S.card = m) (hall : argmaxConfig f m ⊆ ℱ)
    (hne : (argmaxConfig f m).Nonempty) :
    argmaxConstrained f ℱ = argmaxConfig f m := by
  ext T
  simp only [mem_argmaxConstrained_iff, mem_argmaxConfig_iff]
  constructor
  · rintro ⟨hTℱ, hTmax⟩
    refine ⟨hsub T hTℱ, fun S' hS' ↦ ?_⟩
    obtain ⟨S₀, hS₀⟩ := hne
    exact (hS₀.2 S' hS').trans (hTmax S₀ (hall hS₀))
  · intro hT
    exact ⟨hall hT, fun S' hS' ↦ hT.2 S' (hsub S' hS')⟩

private lemma iSup_mem_pHopBall [DecidableEq V] (G_mv : SimpleGraph V) (f : Finset V → EReal)
    (m : ℕ) (S_star : Finset V) (P : ℕ) :
    (⨆ (S : Finset V) (_ : S ∈ pHopBall G_mv m S_star P), f S) =
      ⨆ (S : Finset V) (_ : S.card = m) (_ : bottleneckDist G_mv S S_star ≤ P), f S := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun S ↦ iSup_le fun hS ↦ ?_
    rcases mem_pHopBall_iff.mp hS with ⟨h1, h2⟩
    exact le_iSup_of_le S (le_iSup_of_le h1 (le_iSup_of_le h2 le_rfl))
  · refine iSup_le fun S ↦ iSup_le fun h1 ↦ iSup_le fun h2 ↦ ?_
    exact le_iSup_of_le S (le_iSup_of_le (mem_pHopBall_iff.mpr ⟨h1, h2⟩) le_rfl)

/-- Theorem 6.1 (`\label{thm:bridge}`, `P`-hop bridge): under the hypotheses of Theorem 3.4 and
`M_t(P) > B_t`, every global maximizer at time `t + 1` satisfies `d_match(S_star, S) ≤ P`, the
`P`-hop constrained supremum agrees with the global supremum, the `P`-hop constrained `argmax`
equals the global `argmax`, and unique global maximizers agree with the constrained maximizer. -/
theorem pHopBridge [Fintype V] [DecidableEq V]
    {G_mv : SimpleGraph V} {Proj_t Proj_next : Matrix V V ℝ}
    {K m : ℕ} (hm : 1 ≤ m) (hmk : m ≤ K)
    (hProj_t : IsRankKOrthProj Proj_t K) (hProj_next : IsRankKOrthProj Proj_next K)
    {S_star : Finset V} (hS_star : S_star ∈ argmaxConfig (undersampledObj Proj_t) m)
    {r : ℝ} (hr_norm : ‖Proj_t - Proj_next‖ ≤ r)
    (hsmall1 : r ≤
      have : Nonempty S_star := (Finset.card_pos.mp (hS_star.1 ▸ hm)).coe_sort
      (Matrix.isHermitian_iff_isSymm.mpr
        (compressedProj_isSymm hProj_t.1 S_star)).minEigenvalue / 2)
    (hsmall2 :
      have : Nonempty S_star := (Finset.card_pos.mp (hS_star.1 ▸ hm)).coe_sort
      let lamStar := (Matrix.isHermitian_iff_isSymm.mpr
        (compressedProj_isSymm hProj_t.1 S_star)).minEigenvalue
      let dStar := (compressedProj Proj_t S_star).det
      r ≤ dStar * Real.exp (-perturbationTermOne m r lamStar) / 2)
    {P : ℕ}
    (hmargin :
      have : Nonempty S_star := (Finset.card_pos.mp (hS_star.1 ▸ hm)).coe_sort
      let lamStar := (Matrix.isHermitian_iff_isSymm.mpr
        (compressedProj_isSymm hProj_t.1 S_star)).minEigenvalue
      let dStar := (compressedProj Proj_t S_star).det
      (perturbationBudget m r lamStar dStar : EReal) <
        distanceMargin G_mv (undersampledObj Proj_t) m S_star P) :
    (∀ S ∈ argmaxConfig (undersampledObj Proj_next) m,
      bottleneckDist G_mv S_star S ≤ P) ∧
    (⨆ (S : Finset V) (_ : S.card = m) (_ : bottleneckDist G_mv S S_star ≤ P),
        undersampledObj Proj_next S) =
      (⨆ (S : Finset V) (_ : S.card = m), undersampledObj Proj_next S) ∧
    argmaxConstrained (undersampledObj Proj_next) (pHopBall G_mv m S_star P) =
      argmaxConfig (undersampledObj Proj_next) m ∧
    (∀ S_uniq : Finset V,
      argmaxConfig (undersampledObj Proj_next) m = {S_uniq} →
      argmaxConstrained (undersampledObj Proj_next) (pHopBall G_mv m S_star P) = {S_uniq}) := by
  obtain ⟨_, hmov⟩ := distance_margin_stability (G_mv := G_mv) hm hmk hProj_t hProj_next hS_star
    hr_norm hsmall1 hsmall2
  have hbd : ∀ S ∈ argmaxConfig (undersampledObj Proj_next) m, bottleneckDist G_mv S_star S ≤ P :=
    hmov P hmargin
  have hne_next : (argmaxConfig (undersampledObj Proj_next) m).Nonempty :=
    argmaxConfig_nonempty _ (hS_star.1 ▸ S_star.card_le_univ)
  have hall : argmaxConfig (undersampledObj Proj_next) m ⊆ pHopBall G_mv m S_star P := by
    intro S hS
    exact mem_pHopBall_iff.mpr ⟨hS.1, (bottleneckDist_comm G_mv S_star S) ▸ hbd S hS⟩
  have hsub : ∀ S ∈ pHopBall G_mv m S_star P, S.card = m := fun _ hS ↦ (mem_pHopBall_iff.mp hS).1
  have ⟨S₀, hS₀⟩ := hne_next
  have hsup : (⨆ (S : Finset V) (_ : S.card = m) (_ : bottleneckDist G_mv S S_star ≤ P),
      undersampledObj Proj_next S) =
      ⨆ (S : Finset V) (_ : S.card = m), undersampledObj Proj_next S := by
    rw [← iSup_mem_pHopBall]
    exact iSup_mem_eq_iSup_of_exists_argmax hsub hS₀ (hall hS₀)
  have harg : argmaxConstrained (undersampledObj Proj_next) (pHopBall G_mv m S_star P) =
      argmaxConfig (undersampledObj Proj_next) m :=
    argmaxConstrained_eq_argmaxConfig hsub hall hne_next
  exact ⟨hbd, hsup, harg, fun S_uniq huniq ↦ harg.trans huniq⟩

end PHopBridge

/-! ### 2. Sharpness Without Separation (Proposition 6.2) -/

section Sharpness

private lemma isLowFreqSpectralProj_congr {V : Type*} [Fintype V] [DecidableEq V]
    {L₁ L₂ : Matrix V V ℝ} (hEq : L₁ = L₂) (hL₁ : L₁.IsHermitian) (hL₂ : L₂.IsHermitian)
    {K : ℕ} {Proj : Matrix V V ℝ} (hP : IsLowFreqSpectralProj hL₁ K Proj) :
    IsLowFreqSpectralProj hL₂ K Proj := by
  subst hEq; exact hP

/-- Proposition 6.2 (`\label{prop:bridge_sharp}`, local restrictions can lose the optimum without
separation): for every `P : ℕ` and `ε₀ > 0`, taking `n := max 4 (P + 2)` yields positively
weighted path Laplacians `L_t, L_{t+1}` on `SimpleGraph.pathGraph n` with `K = 2, m = 1` and a
reference maximizer `S_star` such that `‖L_{t+1} - L_t‖ < ε₀`, `IsLaplacianPerturbation` holds,
`distanceMargin = 0`, the `P`-hop constrained maximum is strictly smaller than the global maximum,
and both smallness conditions of Theorem 3.4 hold (for `r = ‖Proj_t - Proj_next‖` and for
`r = 4 * ‖L_{t+1} - L_t‖ / δ_t`). -/
theorem pHopBridge_sharp_no_separation (P : ℕ) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    let n := max 4 (P + 2)
    ∃ (w_t w_next : Fin (n - 1) → ℝ)
      (hLt : (pathLaplacian w_t).IsHermitian)
      (hLn : (pathLaplacian w_next).IsHermitian)
      (Proj_t Proj_next : Matrix (Fin n) (Fin n) ℝ)
      (S_star : Finset (Fin n)) (hne : S_star.Nonempty)
      (hCherm : (compressedProj Proj_t S_star).IsHermitian),
      (∀ i, 0 < w_t i) ∧
      (∀ i, 0 < w_next i) ∧
      IsLowFreqSpectralProj hLt 2 Proj_t ∧
      IsLowFreqSpectralProj hLn 2 Proj_next ∧
      S_star ∈ argmaxConfig (undersampledObj Proj_t) 1 ∧
      ‖pathLaplacian w_next - pathLaplacian w_t‖ < ε₀ ∧
      IsLaplacianPerturbation (SimpleGraph.pathGraph n)
        (pathAdjWeight w_t) (pathAdjWeight w_next) 2 ∧
      distanceMargin (SimpleGraph.pathGraph n) (undersampledObj Proj_t) 1 S_star P = 0 ∧
      (⨆ (S : Finset (Fin n)) (_ : S.card = 1)
          (_ : bottleneckDist (SimpleGraph.pathGraph n) S S_star ≤ P),
        undersampledObj Proj_next S) <
        (⨆ (S : Finset (Fin n)) (_ : S.card = 1), undersampledObj Proj_next S) ∧
      (have : Nonempty S_star := hne.coe_sort
       let lamStar := hCherm.minEigenvalue
       let dStar := (compressedProj Proj_t S_star).det
       let r := ‖Proj_t - Proj_next‖
       let r_dk := 4 * ‖pathLaplacian w_next - pathLaplacian w_t‖ /
         spectralEigengap (pathLaplacian w_t) 2
       (r ≤ lamStar / 2 ∧
         r ≤ dStar * Real.exp (-perturbationTermOne 1 r lamStar) / 2) ∧
       (‖Proj_t - Proj_next‖ ≤ r_dk ∧ r_dk ≤ lamStar / 2 ∧
         r_dk ≤ dStar * Real.exp (-perturbationTermOne 1 r_dk lamStar) / 2)) := by
  intro n
  have hn4 : 4 ≤ n := le_max_left 4 (P + 2)
  have hn1 : 1 ≤ n := by omega
  have hPn : P < n - 1 := by omega
  have hrad0 : |(0 : ℝ)| < impossibilityRadius n := by simpa using impossibilityRadius_pos hn4
  let w_t : Fin (n - 1) → ℝ := impossibilityWeights 0
  have hw_t_pos : ∀ i, 0 < w_t i := impossibilityWeights_pos hn4 hrad0
  have hL0 : (impossibilityLaplacian n 0).IsHermitian := impossibilityLaplacian_isHermitian n 0
  have hLt : (pathLaplacian w_t).IsHermitian := by rw [← impossibilityLaplacian_def n 0]; exact hL0
  let Proj_t : Matrix (Fin n) (Fin n) ℝ := impossibilityProj n 0
  have hProj_t : IsLowFreqSpectralProj hLt 2 Proj_t :=
    isLowFreqSpectralProj_congr (impossibilityLaplacian_def n 0) hL0 hLt
      (isLowFreqSpectralProj_impossibilityProj hn4 hrad0 hL0)
  have hProj_t_rank : IsRankKOrthProj Proj_t 2 := isRankKOrthProj_impossibilityProj hn4 0
  let S_star : Finset (Fin n) := {⟨0, hn1⟩}
  have hne_star : S_star.Nonempty := Finset.singleton_nonempty _
  have : Nonempty S_star := hne_star.coe_sort
  have hS_star : S_star ∈ argmaxConfig (undersampledObj Proj_t) 1 :=
    (impossibility_argmax_zero hn4).1
  let dStar : ℝ := (compressedProj Proj_t S_star).det
  have hdStar_pos : 0 < dStar :=
    (nondegenerate_undersampled hProj_t_rank (by decide : 1 ≤ 2)).2 S_star hS_star |>.1
  let δ_t : ℝ := spectralEigengap (pathLaplacian w_t) 2
  have hδ_t_eq : δ_t =
      hL0.eigenvaluesInc ⟨2, by simp only [Fintype.card_fin]; omega⟩ -
        hL0.eigenvaluesInc ⟨1, by simp only [Fintype.card_fin]; omega⟩ := by
    dsimp [δ_t]; rw [← impossibilityLaplacian_def n 0]
    exact spectralEigengap_of_isHermitian hL0 (by decide : 1 ≤ 2)
      (by simp only [Fintype.card_fin]; omega)
  have heig_t := impossibilityLaplacian_eig_two hn4 hrad0 hL0
  have hδ_t_pos : 0 < δ_t := by rw [hδ_t_eq, heig_t.1]; exact heig_t.2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let ε₁ : ℝ := min (min ε₀ (δ_t / 4)) (min (δ_t * dStar / 16) (δ_t * dStar * Real.log 2 / 8))
  have hε₁_pos : 0 < ε₁ :=
    lt_min (lt_min hε₀ (by positivity)) (lt_min (by positivity) (by positivity))
  obtain ⟨η, hη_pos, hball⟩ := Metric.eventually_nhds_iff.mp
    (Metric.tendsto_nhds.mp (tendsto_impossibilityLaplacian_zero n) ε₁ hε₁_pos)
  let θ : ℝ := -(min η (impossibilityRadius n) / 2)
  have hθ_neg : θ < 0 := by dsimp [θ]; linarith [lt_min hη_pos (impossibilityRadius_pos hn4)]
  have hθ_abs : |θ| < impossibilityRadius n := by
    dsimp [θ]; rw [abs_neg, abs_of_pos (half_pos (lt_min hη_pos (impossibilityRadius_pos hn4)))]
    linarith [min_le_right η (impossibilityRadius n), impossibilityRadius_pos hn4]
  have hθ_rad : -impossibilityRadius n < θ := by rw [abs_of_neg hθ_neg] at hθ_abs; linarith
  have hθ_η : dist θ 0 < η := by
    rw [Real.dist_eq, sub_zero, abs_of_neg hθ_neg]; dsimp [θ]
    linarith [min_le_left η (impossibilityRadius n), hη_pos]
  have hε_lt : ‖impossibilityLaplacian n θ - impossibilityLaplacian n 0‖ < ε₁ := by
    have hb := hball hθ_η; rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hb
  let w_next : Fin (n - 1) → ℝ := impossibilityWeights θ
  have hw_next_pos : ∀ i, 0 < w_next i := impossibilityWeights_pos hn4 hθ_abs
  have hLθ : (impossibilityLaplacian n θ).IsHermitian := impossibilityLaplacian_isHermitian n θ
  have hLn : (pathLaplacian w_next).IsHermitian := by
    rw [← impossibilityLaplacian_def n θ]; exact hLθ
  let Proj_next : Matrix (Fin n) (Fin n) ℝ := impossibilityProj n θ
  have hProj_next : IsLowFreqSpectralProj hLn 2 Proj_next :=
    isLowFreqSpectralProj_congr (impossibilityLaplacian_def n θ) hLθ hLn
      (isLowFreqSpectralProj_impossibilityProj hn4 hθ_abs hLθ)
  have hProj_next_rank : IsRankKOrthProj Proj_next 2 := isRankKOrthProj_impossibilityProj hn4 θ
  have hnorm_lt_ε₁ : ‖pathLaplacian w_next - pathLaplacian w_t‖ < ε₁ := by
    rw [← impossibilityLaplacian_def n θ, ← impossibilityLaplacian_def n 0]; exact hε_lt
  have hnorm_ε₀ : ‖pathLaplacian w_next - pathLaplacian w_t‖ < ε₀ :=
    hnorm_lt_ε₁.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hLt_eq : SimpleGraph.weightedLapMatrix (SimpleGraph.pathGraph n) (pathAdjWeight w_t) =
      pathLaplacian w_t := weightedLapMatrix_pathGraph_eq_pathLaplacian w_t
  have hLn_eq : SimpleGraph.weightedLapMatrix (SimpleGraph.pathGraph n) (pathAdjWeight w_next) =
      pathLaplacian w_next := weightedLapMatrix_pathGraph_eq_pathLaplacian w_next
  have hconn : (SimpleGraph.pathGraph n).Connected :=
    SimpleGraph.connected_pathGraph.mpr (by omega)
  have hnorm_δ :
      ‖SimpleGraph.weightedLapMatrix (SimpleGraph.pathGraph n) (pathAdjWeight w_t) -
        SimpleGraph.weightedLapMatrix (SimpleGraph.pathGraph n) (pathAdjWeight w_next)‖ <
        spectralEigengap
          (SimpleGraph.weightedLapMatrix (SimpleGraph.pathGraph n) (pathAdjWeight w_t)) 2 / 4 := by
    rw [hLt_eq, hLn_eq, norm_sub_rev]
    exact hnorm_lt_ε₁.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hPert : IsLaplacianPerturbation (SimpleGraph.pathGraph n)
      (pathAdjWeight w_t) (pathAdjWeight w_next) 2 := by
    rw [isLaplacianPerturbation_def]
    refine ⟨hconn, by decide, by simp only [Fintype.card_fin]; omega,
      pathAdjWeight_symm w_t, fun _ _ hij ↦ pathAdjWeight_pos hw_t_pos hij,
      pathAdjWeight_symm w_next, fun _ _ hij ↦ pathAdjWeight_pos hw_next_pos hij, ?_, hnorm_δ⟩
    rw [hLt_eq]; exact hδ_t_pos
  let T : Finset (Fin n) := {⟨n - 1, by omega⟩}
  have hdist_T : bottleneckDist (SimpleGraph.pathGraph n) T S_star = n - 1 := by
    dsimp [T, S_star]; rw [bottleneckDist_singleton, (SimpleGraph.pathGraph n).dist_comm]
    exact pathGraph_dist_zero_last hn1
  have hmargin0 :
      distanceMargin (SimpleGraph.pathGraph n) (undersampledObj Proj_t) 1 S_star P = 0 := by
    have hT_argmax : T ∈ argmaxConfig (undersampledObj Proj_t) 1 :=
      (impossibility_argmax_zero hn4).2.1
    have hobj_eq : undersampledObj Proj_t S_star = undersampledObj Proj_t T :=
      le_antisymm (hT_argmax.2 S_star hS_star.1) (hS_star.2 T hT_argmax.1)
    have hobj_star : undersampledObj Proj_t S_star = (Real.log dStar : EReal) :=
      (nondegenerate_undersampled hProj_t_rank (by decide : 1 ≤ 2)).2 S_star hS_star |>.2
    have hle0 :
        distanceMargin (SimpleGraph.pathGraph n) (undersampledObj Proj_t) 1 S_star P ≤ 0 := by
      have hle := distanceMargin_le_of_far (G_mv := SimpleGraph.pathGraph n)
        (undersampledObj Proj_t) S_star (Finset.card_singleton _) (hdist_T ▸ hPn)
      rwa [← hobj_eq, hobj_star, ← EReal.coe_sub, sub_self, EReal.coe_zero] at hle
    have hge0 :
        0 ≤ distanceMargin (SimpleGraph.pathGraph n) (undersampledObj Proj_t) 1 S_star P := by
      rw [le_distanceMargin_iff]
      intro S hScard _
      have hle := hS_star.2 S hScard; rw [hobj_star] at hle ⊢
      cases hfs : undersampledObj Proj_t S with
      | bot => simp
      | top => rw [hfs] at hle; exact absurd hle (not_le_of_gt (EReal.coe_lt_top _))
      | coe y => rw [hfs] at hle; norm_cast at hle ⊢; linarith
    exact le_antisymm hle0 hge0
  have hstrict_iSup :
      (⨆ (S : Finset (Fin n)) (_ : S.card = 1)
          (_ : bottleneckDist (SimpleGraph.pathGraph n) S S_star ≤ P),
        undersampledObj Proj_next S) <
        (⨆ (S : Finset (Fin n)) (_ : S.card = 1), undersampledObj Proj_next S) := by
    have hargmax_next : argmaxConfig (undersampledObj Proj_next) 1 = {T} :=
      impossibility_argmax_neg hn4 hθ_rad hθ_neg
    have hT_argmax : T ∈ argmaxConfig (undersampledObj Proj_next) 1 := by rw [hargmax_next]; rfl
    have hrhs : (⨆ (S : Finset (Fin n)) (_ : S.card = 1), undersampledObj Proj_next S) =
        undersampledObj Proj_next T := le_antisymm
      (iSup_le fun S ↦ iSup_le fun hS ↦ hT_argmax.2 S hS)
      (le_iSup_of_le T (le_iSup_of_le hT_argmax.1 le_rfl))
    rw [hrhs]
    let ℱ : Finset (Finset (Fin n)) := Finset.univ.filter fun S ↦
      S.card = 1 ∧ bottleneckDist (SimpleGraph.pathGraph n) S S_star ≤ P
    obtain ⟨S₀, hS₀mem, hS₀max⟩ := Finset.exists_max_image ℱ (undersampledObj Proj_next)
      ⟨S_star, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS_star.1, by simp [S_star]⟩⟩
    rcases (Finset.mem_filter.mp hS₀mem).2 with ⟨hS₀card, hS₀dist⟩
    have hlhs : (⨆ (S : Finset (Fin n)) (_ : S.card = 1)
        (_ : bottleneckDist (SimpleGraph.pathGraph n) S S_star ≤ P),
        undersampledObj Proj_next S) ≤ undersampledObj Proj_next S₀ :=
      iSup_le fun S ↦ iSup_le fun hScard ↦ iSup_le fun hdist ↦
        hS₀max S (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hScard, hdist⟩)
    have hS₀_ne : S₀ ≠ T := fun heq ↦ by subst heq; omega
    have hS₀_lt : undersampledObj Proj_next S₀ < undersampledObj Proj_next T := by
      refine lt_of_le_of_ne (hT_argmax.2 S₀ hS₀card) fun heq ↦ hS₀_ne ?_
      have hS₀_arg : S₀ ∈ argmaxConfig (undersampledObj Proj_next) 1 :=
        ⟨hS₀card, fun S' hS' ↦ by rw [heq]; exact hT_argmax.2 S' hS'⟩
      rwa [hargmax_next] at hS₀_arg
    exact lt_of_le_of_lt hlhs hS₀_lt
  let ε : ℝ := ‖pathLaplacian w_next - pathLaplacian w_t‖
  let r_dk : ℝ := 4 * ε / δ_t
  obtain ⟨_, hdk⟩ := davis_kahan_proj_drift hPert
  obtain ⟨hdk1, hdk2, hdk3⟩ := hdk
    (isLowFreqSpectralProj_congr hLt_eq.symm hLt hPert.isHermitian_t hProj_t)
    (isLowFreqSpectralProj_congr hLn_eq.symm hLn hPert.isHermitian_next hProj_next)
  have hr_dk_norm : ‖Proj_t - Proj_next‖ ≤ r_dk := by
    simpa only [r_dk, ε, hLt_eq, hLn_eq, norm_sub_rev] using hdk1.trans (hdk2.trans hdk3)
  have hr_dk_det1 : r_dk ≤ dStar / 4 := by
    dsimp [r_dk]; rw [div_le_iff₀ hδ_t_pos]
    linarith [hnorm_lt_ε₁.le.trans ((min_le_right _ _).trans (min_le_left _ _))]
  have hr_dk_det2 : 2 * ((1 : ℕ) : ℝ) * r_dk / dStar ≤ Real.log 2 := by
    dsimp [r_dk]
    rw [show 2 * ((1 : ℕ) : ℝ) * (4 * ε / δ_t) / dStar = 8 * ε / (δ_t * dStar) by norm_num; ring,
      div_le_iff₀ (mul_pos hδ_t_pos hdStar_pos)]
    linarith [hnorm_lt_ε₁.le.trans ((min_le_right _ _).trans (min_le_right _ _))]
  have hr_det1 : ‖Proj_t - Proj_next‖ ≤ dStar / 4 := hr_dk_norm.trans hr_dk_det1
  have hr_det2 : 2 * ((1 : ℕ) : ℝ) * ‖Proj_t - Proj_next‖ / dStar ≤ Real.log 2 :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hr_dk_norm (by positivity))
      hdStar_pos.le).trans hr_dk_det2
  obtain ⟨hr1, hr2, _, _⟩ := determinant_movement_bound (G_mv := SimpleGraph.pathGraph n)
    le_rfl (by decide : 1 ≤ 2) hProj_t_rank hProj_next_rank hS_star le_rfl hr_det1 hr_det2
  obtain ⟨hdk_s1, hdk_s2, _, _⟩ := determinant_movement_bound (G_mv := SimpleGraph.pathGraph n)
    le_rfl (by decide : 1 ≤ 2) hProj_t_rank hProj_next_rank hS_star hr_dk_norm hr_dk_det1 hr_dk_det2
  exact ⟨w_t, w_next, hLt, hLn, Proj_t, Proj_next, S_star, hne_star,
    Matrix.isHermitian_iff_isSymm.mpr (compressedProj_isSymm hProj_t_rank.1 S_star),
    hw_t_pos, hw_next_pos, hProj_t, hProj_next, hS_star, hnorm_ε₀, hPert, hmargin0, hstrict_iSup,
    ⟨⟨hr1, hr2⟩, hr_dk_norm, hdk_s1, hdk_s2⟩⟩

end Sharpness

/-! ### 3. Strict Voronoi Cells and Local Feasible Family (Section 6.1) -/

section Voronoi

variable {V : Type*}

/-- Strict Voronoi cell `W_i^<` of site `q i` on the movement graph `G_mv` (Section 6.1). -/
def strictVoronoiCell (G_mv : SimpleGraph V) {m : ℕ} (q : Fin m → V) (i : Fin m) : Set V :=
  {x : V | ∀ j : Fin m, j ≠ i → G_mv.dist x (q i) < G_mv.dist x (q j)}

theorem strictVoronoiCell_def (G_mv : SimpleGraph V) {m : ℕ} (q : Fin m → V) (i : Fin m) :
    strictVoronoiCell G_mv q i =
      {x : V | ∀ j : Fin m, j ≠ i → G_mv.dist x (q i) < G_mv.dist x (q j)} := by
  unfold strictVoronoiCell; rfl

@[simp]
theorem mem_strictVoronoiCell_iff {G_mv : SimpleGraph V} {m : ℕ} {q : Fin m → V} {i : Fin m}
    {x : V} :
    x ∈ strictVoronoiCell G_mv q i ↔
      ∀ j : Fin m, j ≠ i → G_mv.dist x (q i) < G_mv.dist x (q j) := by
  rw [strictVoronoiCell_def]; rfl

/-- Distinct strict Voronoi cells are pairwise disjoint. -/
theorem strictVoronoiCell_pairwise_disjoint (G_mv : SimpleGraph V) {m : ℕ} (q : Fin m → V)
    {i j : Fin m} (hij : i ≠ j) :
    Disjoint (strictVoronoiCell G_mv q i) (strictVoronoiCell G_mv q j) := by
  rw [Set.disjoint_left]
  intro x hxi hxj
  have h1 : G_mv.dist x (q i) < G_mv.dist x (q j) := (mem_strictVoronoiCell_iff.mp hxi) j hij.symm
  have h2 : G_mv.dist x (q j) < G_mv.dist x (q i) := (mem_strictVoronoiCell_iff.mp hxj) i hij
  exact lt_asymm h1 h2

/-- Local feasible Voronoi family `V_P` (Section 6.1): `m`-element sets `{x_1, ..., x_m}` with
`x_i ∈ W_i^<` and `d(x_i, q_i) ≤ P` for every `i`. -/
def voronoiLocalFamily [DecidableEq V] (G_mv : SimpleGraph V) {m : ℕ} (q : Fin m → V) (P : ℕ) :
    Set (Finset V) :=
  {S : Finset V | ∃ x : Fin m → V,
    (∀ i, x i ∈ strictVoronoiCell G_mv q i ∧ G_mv.dist (x i) (q i) ≤ P) ∧
    S = Finset.univ.image x}

theorem voronoiLocalFamily_def [DecidableEq V] (G_mv : SimpleGraph V) {m : ℕ} (q : Fin m → V)
    (P : ℕ) :
    voronoiLocalFamily G_mv q P =
      {S : Finset V | ∃ x : Fin m → V,
        (∀ i, x i ∈ strictVoronoiCell G_mv q i ∧ G_mv.dist (x i) (q i) ≤ P) ∧
        S = Finset.univ.image x} := by
  unfold voronoiLocalFamily; rfl

@[simp]
theorem mem_voronoiLocalFamily_iff [DecidableEq V] {G_mv : SimpleGraph V} {m : ℕ}
    {q : Fin m → V} {P : ℕ} {S : Finset V} :
    S ∈ voronoiLocalFamily G_mv q P ↔
      ∃ x : Fin m → V,
        (∀ i, x i ∈ strictVoronoiCell G_mv q i ∧ G_mv.dist (x i) (q i) ≤ P) ∧
        S = Finset.univ.image x := by
  rw [voronoiLocalFamily_def]; rfl

/-- Every set in `voronoiLocalFamily G_mv q P` has cardinality `m` because the strict Voronoi cells
are pairwise disjoint. -/
theorem voronoiLocalFamily_card_eq [DecidableEq V] {G_mv : SimpleGraph V} {m : ℕ}
    {q : Fin m → V} {P : ℕ} {S : Finset V} (hS : S ∈ voronoiLocalFamily G_mv q P) :
    S.card = m := by
  rcases mem_voronoiLocalFamily_iff.mp hS with ⟨x, hx, rfl⟩
  have hx_inj : Function.Injective x := by
    intro i j hij_eq
    by_contra hij
    have hdisj := strictVoronoiCell_pairwise_disjoint G_mv q hij
    exact Set.disjoint_left.mp hdisj (hx i).1 (hij_eq ▸ (hx j).1)
  rw [Finset.card_image_of_injective Finset.univ hx_inj, Finset.card_fin]

private lemma voronoi_lossless_of_compatible_core [DecidableEq V] {G_mv : SimpleGraph V}
    {m P : ℕ} {f : Finset V → EReal} {S_star S : Finset V} (q : Fin m ≃ S_star)
    (hS : S ∈ argmaxConfig f m) (r : Fin m ≃ S) (π : Equiv.Perm (Fin m))
    (hcomp : ∀ i, (r (π i)).1 ∈ strictVoronoiCell G_mv (fun j ↦ (q j).1) i ∧
      G_mv.dist (q i).1 (r (π i)).1 ≤ P) :
    S ∈ voronoiLocalFamily G_mv (fun j ↦ (q j).1) P ∧
    S ∈ argmaxConstrained f (voronoiLocalFamily G_mv (fun j ↦ (q j).1) P) ∧
    (⨆ (S' : Finset V) (_ : S' ∈ voronoiLocalFamily G_mv (fun j ↦ (q j).1) P), f S') =
      ⨆ (S' : Finset V) (_ : S'.card = m), f S' := by
  let x : Fin m → V := fun i ↦ (r (π i)).1
  have hS_eq : S = Finset.univ.image x := by
    ext v
    simp only [Finset.mem_image, Finset.mem_univ, true_and, x]
    constructor
    · intro hv
      refine ⟨π.symm (r.symm ⟨v, hv⟩), ?_⟩
      simp
    · rintro ⟨i, rfl⟩
      exact (r (π i)).2
  have hS_mem : S ∈ voronoiLocalFamily G_mv (fun j ↦ (q j).1) P := by
    refine mem_voronoiLocalFamily_iff.mpr ⟨x, fun i ↦ ?_, hS_eq⟩
    refine ⟨(hcomp i).1, ?_⟩
    rw [G_mv.dist_comm]
    exact (hcomp i).2
  have hS_con : S ∈ argmaxConstrained f (voronoiLocalFamily G_mv (fun j ↦ (q j).1) P) :=
    mem_argmaxConstrained_iff.mpr ⟨hS_mem, fun S' hS' ↦ hS.2 S' (voronoiLocalFamily_card_eq hS')⟩
  have hsup :
      (⨆ (S' : Finset V) (_ : S' ∈ voronoiLocalFamily G_mv (fun j ↦ (q j).1) P), f S') =
        ⨆ (S' : Finset V) (_ : S'.card = m), f S' :=
    iSup_mem_eq_iSup_of_exists_argmax (fun _ ↦ voronoiLocalFamily_card_eq) hS hS_mem
  exact ⟨hS_mem, hS_con, hsup⟩

/-- Corollary 6.3 (`\label{cor:voronoi}`, losslessness under an assignment consistent with the
strict Voronoi cells): if `S ∈ argmax F_{t+1}` admits a bijection `π` into the strict Voronoi
cells within radius `P`, then `S ∈ V_P`, `S` maximizes `F_{t+1}` over `V_P`, and the maximum over
`V_P` equals the global maximum. Generalizes Corollary 6.3 by omitting the Theorem 6.1 perturbation
hypotheses, which are not needed once `S ∈ argmax F_{t+1}` and compatibility are given. -/
theorem voronoi_lossless_of_compatible [DecidableEq V]
    {G_mv : SimpleGraph V} {Proj_next : Matrix V V ℝ}
    {m P : ℕ} {S_star : Finset V} (q : Fin m ≃ S_star)
    {S : Finset V} (hS : S ∈ argmaxConfig (undersampledObj Proj_next) m)
    (r : Fin m ≃ S) (π : Equiv.Perm (Fin m))
    (hcomp : ∀ i, (r (π i)).1 ∈ strictVoronoiCell G_mv (fun j ↦ (q j).1) i ∧
      G_mv.dist (q i).1 (r (π i)).1 ≤ P) :
    S ∈ voronoiLocalFamily G_mv (fun j ↦ (q j).1) P ∧
    S ∈ argmaxConstrained (undersampledObj Proj_next)
      (voronoiLocalFamily G_mv (fun j ↦ (q j).1) P) ∧
    (⨆ (S' : Finset V) (_ : S' ∈ voronoiLocalFamily G_mv (fun j ↦ (q j).1) P),
        undersampledObj Proj_next S') =
      ⨆ (S' : Finset V) (_ : S'.card = m), undersampledObj Proj_next S' :=
  voronoi_lossless_of_compatible_core q hS r π hcomp

/-- Proposition 6.4 (`\label{prop:separation}`, point containment): on a connected graph `G_mv`,
if `min_{i ≠ j} d(q_i, q_j) > 2 P`, then every vertex `x` with `d(x, q_i) ≤ P` belongs to
`strictVoronoiCell G_mv q i` (generalizes Proposition 6.4 by omitting `2 ≤ m`). -/
theorem mem_strictVoronoiCell_of_separation {G_mv : SimpleGraph V} (hconn : G_mv.Connected)
    {m P : ℕ} {q : Fin m → V}
    (hsep : ∀ i j : Fin m, i ≠ j → 2 * P < G_mv.dist (q i) (q j))
    {i : Fin m} {x : V} (hx : G_mv.dist x (q i) ≤ P) :
    x ∈ strictVoronoiCell G_mv q i := by
  rw [mem_strictVoronoiCell_iff]
  intro j hji
  have htri : G_mv.dist (q i) (q j) ≤ G_mv.dist (q i) x + G_mv.dist x (q j) :=
    hconn.dist_triangle
  have hcomm : G_mv.dist (q i) x = G_mv.dist x (q i) := G_mv.dist_comm
  rw [hcomm] at htri
  have hlt := hsep i j hji.symm
  omega

/-- Proposition 6.4 (`\label{prop:separation}`, bijection compatibility): under the `2 P`
separation condition on a connected graph `G_mv`, every permutation `π` matching `q i` to
`r (π i)` within graph distance `P` satisfies strict Voronoi compatibility (generalizes
Proposition 6.4 by omitting `2 ≤ m`). -/
theorem compatible_of_separation {G_mv : SimpleGraph V} (hconn : G_mv.Connected)
    {m P : ℕ} {q r : Fin m → V}
    (hsep : ∀ i j : Fin m, i ≠ j → 2 * P < G_mv.dist (q i) (q j))
    (π : Equiv.Perm (Fin m)) (hdist : ∀ i, G_mv.dist (q i) (r (π i)) ≤ P) :
    ∀ i, r (π i) ∈ strictVoronoiCell G_mv q i ∧ G_mv.dist (q i) (r (π i)) ≤ P := fun i ↦
  ⟨mem_strictVoronoiCell_of_separation hconn hsep (by rw [G_mv.dist_comm]; exact hdist i), hdist i⟩

/-- Corollary 6.5 (`\label{cor:voronoi_sep}`, Voronoi restriction losslessness under enough
spacing): under the hypotheses of Theorem 6.1 and `G_mv.Connected`, if `m = 1` or if `m ≥ 2` and
`min_{i ≠ j} d(q_i, q_j) > 2 P`, then `V_P` contains every `S ∈ argmax F_{t+1}`, preserves the
optimal value, and agrees with `argmax F_{t+1}`. -/
theorem voronoi_lossless_of_separation [Fintype V] [DecidableEq V]
    {G_mv : SimpleGraph V} (hconn : G_mv.Connected) {Proj_t Proj_next : Matrix V V ℝ}
    {K m : ℕ} (hm : 1 ≤ m) (hmk : m ≤ K)
    (hProj_t : IsRankKOrthProj Proj_t K) (hProj_next : IsRankKOrthProj Proj_next K)
    {S_star : Finset V} (hS_star : S_star ∈ argmaxConfig (undersampledObj Proj_t) m)
    {r_bound : ℝ} (hr_norm : ‖Proj_t - Proj_next‖ ≤ r_bound)
    (hsmall1 : r_bound ≤
      have : Nonempty S_star := (Finset.card_pos.mp (hS_star.1 ▸ hm)).coe_sort
      (Matrix.isHermitian_iff_isSymm.mpr
        (compressedProj_isSymm hProj_t.1 S_star)).minEigenvalue / 2)
    (hsmall2 :
      have : Nonempty S_star := (Finset.card_pos.mp (hS_star.1 ▸ hm)).coe_sort
      let lamStar := (Matrix.isHermitian_iff_isSymm.mpr
        (compressedProj_isSymm hProj_t.1 S_star)).minEigenvalue
      let dStar := (compressedProj Proj_t S_star).det
      r_bound ≤ dStar * Real.exp (-perturbationTermOne m r_bound lamStar) / 2)
    {P : ℕ}
    (hmargin :
      have : Nonempty S_star := (Finset.card_pos.mp (hS_star.1 ▸ hm)).coe_sort
      let lamStar := (Matrix.isHermitian_iff_isSymm.mpr
        (compressedProj_isSymm hProj_t.1 S_star)).minEigenvalue
      let dStar := (compressedProj Proj_t S_star).det
      (perturbationBudget m r_bound lamStar dStar : EReal) <
        distanceMargin G_mv (undersampledObj Proj_t) m S_star P)
    (q : Fin m ≃ S_star)
    (hsep : m = 1 ∨ (2 ≤ m ∧ ∀ i j : Fin m, i ≠ j → 2 * P < G_mv.dist (q i).1 (q j).1)) :
    (∀ S ∈ argmaxConfig (undersampledObj Proj_next) m,
      S ∈ voronoiLocalFamily G_mv (fun j ↦ (q j).1) P) ∧
    (⨆ (S' : Finset V) (_ : S' ∈ voronoiLocalFamily G_mv (fun j ↦ (q j).1) P),
        undersampledObj Proj_next S') =
      (⨆ (S' : Finset V) (_ : S'.card = m), undersampledObj Proj_next S') ∧
    argmaxConstrained (undersampledObj Proj_next)
      (voronoiLocalFamily G_mv (fun j ↦ (q j).1) P) =
      argmaxConfig (undersampledObj Proj_next) m := by
  obtain ⟨hbd, _, _, _⟩ := pHopBridge hm hmk hProj_t hProj_next hS_star hr_norm hsmall1 hsmall2
    hmargin
  have hcontain : ∀ S ∈ argmaxConfig (undersampledObj Proj_next) m,
      S ∈ voronoiLocalFamily G_mv (fun j ↦ (q j).1) P := by
    intro S hS
    have hdist_S := hbd S hS
    obtain ⟨e, he⟩ :=
      (bottleneckDist_le_iff_exists_equiv (hS_star.1.trans hS.1.symm) P).mp hdist_S
    let r : Fin m ≃ S := q.trans e
    have hcomp : ∀ i, (r i).1 ∈ strictVoronoiCell G_mv (fun j ↦ (q j).1) i ∧
        G_mv.dist (q i).1 (r i).1 ≤ P := by
      rcases hsep with rfl | ⟨_, hsep2⟩
      · intro i
        refine ⟨mem_strictVoronoiCell_iff.mpr fun j hj ↦ ?_, he (q i)⟩
        exact absurd (Fin.ext (by omega)) hj
      · exact compatible_of_separation hconn hsep2 (Equiv.refl (Fin m))
          fun i ↦ by simpa using he (q i)
    exact (voronoi_lossless_of_compatible_core q hS r (Equiv.refl (Fin m)) hcomp).1
  have hne_next : (argmaxConfig (undersampledObj Proj_next) m).Nonempty :=
    argmaxConfig_nonempty _ (hS_star.1 ▸ S_star.card_le_univ)
  have ⟨S₀, hS₀⟩ := hne_next
  have hsup :
      (⨆ (S' : Finset V) (_ : S' ∈ voronoiLocalFamily G_mv (fun j ↦ (q j).1) P),
          undersampledObj Proj_next S') =
        ⨆ (S' : Finset V) (_ : S'.card = m), undersampledObj Proj_next S' :=
    iSup_mem_eq_iSup_of_exists_argmax (fun _ ↦ voronoiLocalFamily_card_eq) hS₀ (hcontain S₀ hS₀)
  have harg : argmaxConstrained (undersampledObj Proj_next)
      (voronoiLocalFamily G_mv (fun j ↦ (q j).1) P) =
      argmaxConfig (undersampledObj Proj_next) m :=
    argmaxConstrained_eq_argmaxConfig (fun _ ↦ voronoiLocalFamily_card_eq) hcontain hne_next
  exact ⟨hcontain, hsup, harg⟩

end Voronoi

/-! ### 4. Concrete Non-Vacuity Witness for Standing Hypotheses -/

section Witness

/-- Concrete non-vacuity witness on `SimpleGraph.pathGraph 4` (`K = 2`, `m = 1`, `P = 1`,
`Proj_t ≠ Proj_next`, `r = 800 / 10001 > 0`) jointly satisfying all standing hypotheses of
Theorem 3.4 (`distance_margin_stability`) and Theorem 6.1 (`pHopBridge`), including
`perturbationBudget < distanceMargin` and non-degeneracy `0 < det C_t(S_star)`. -/
theorem nonvacuous_standing_hypotheses_witness :
    ∃ (Proj_t Proj_next : Matrix (Fin 4) (Fin 4) ℝ)
      (S_star : Finset (Fin 4)) (hne : S_star.Nonempty)
      (hCherm : (compressedProj Proj_t S_star).IsHermitian) (r : ℝ),
      (SimpleGraph.pathGraph 4).Connected ∧
      Proj_t ≠ Proj_next ∧
      0 < r ∧
      IsRankKOrthProj Proj_t 2 ∧
      IsRankKOrthProj Proj_next 2 ∧
      0 < (compressedProj Proj_t S_star).det ∧
      S_star ∈ argmaxConfig (undersampledObj Proj_t) 1 ∧
      ‖Proj_t - Proj_next‖ ≤ r ∧
      (have : Nonempty S_star := hne.coe_sort
       let lamStar := hCherm.minEigenvalue
       let dStar := (compressedProj Proj_t S_star).det
       r ≤ lamStar / 2 ∧
       r ≤ dStar * Real.exp (-perturbationTermOne 1 r lamStar) / 2 ∧
       (perturbationBudget 1 r lamStar dStar : EReal) <
         distanceMargin (SimpleGraph.pathGraph 4) (undersampledObj Proj_t) 1 S_star 1) := by
  let c : ℝ := 9999 / 10001
  let s : ℝ := 200 / 10001
  let r : ℝ := 4 * s
  let u0 : Fin 4 → ℝ := ![1, 0, 0, 0]
  let v0 : Fin 4 → ℝ := ![c, 0, 0, s]
  let u1 : Fin 4 → ℝ := ![0, 4 / 5, 3 / 5, 0]
  let U_t : Matrix (Fin 4) (Fin 2) ℝ := Matrix.of fun i j ↦ if j = 0 then u0 i else u1 i
  let U_next : Matrix (Fin 4) (Fin 2) ℝ := Matrix.of fun i j ↦ if j = 0 then v0 i else u1 i
  let Proj_t : Matrix (Fin 4) (Fin 4) ℝ := U_t * U_tᵀ
  let Proj_next : Matrix (Fin 4) (Fin 4) ℝ := U_next * U_nextᵀ
  have hUt_orth : U_tᵀ * U_t = 1 := by
    ext j₁ j₂; rw [Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases j₁ <;> fin_cases j₂ <;> simp [U_t, u0, u1, Matrix.transpose_apply]
    norm_num
  have hUn_orth : U_nextᵀ * U_next = 1 := by
    ext j₁ j₂; rw [Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases j₁ <;> fin_cases j₂ <;>
      simp [U_next, v0, u1, c, s, Matrix.transpose_apply] <;> norm_num
  have hProj_t : IsRankKOrthProj Proj_t 2 :=
    isRankKOrthProj_of_isOrthonormalBasisFor ⟨hUt_orth, rfl⟩
  have hProj_next : IsRankKOrthProj Proj_next 2 :=
    isRankKOrthProj_of_isOrthonormalBasisFor ⟨hUn_orth, rfl⟩
  have hPt_entry : ∀ i j : Fin 4, Proj_t i j = u0 i * u0 j + u1 i * u1 j := fun i j ↦ by
    dsimp only [Proj_t]; rw [Matrix.mul_apply, Fin.sum_univ_two]; simp [U_t, Matrix.transpose_apply]
  have hPn_entry : ∀ i j : Fin 4, Proj_next i j = v0 i * v0 j + u1 i * u1 j := fun i j ↦ by
    dsimp only [Proj_next]; rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp [U_next, Matrix.transpose_apply]
  have hPt_diag : ∀ j : Fin 4, (compressedProj Proj_t {j}).det = Proj_t j j := fun j ↦ by
    let e : Fin 1 ≃ ({j} : Finset (Fin 4)) :=
      ⟨fun _ ↦ ⟨j, Finset.mem_singleton_self j⟩, fun _ ↦ 0,
       fun _ ↦ Fin.ext (by simp), fun x ↦ Subtype.ext (Finset.mem_singleton.mp x.2).symm⟩
    rw [← Matrix.det_submatrix_equiv_self e (compressedProj Proj_t {j}), Matrix.det_fin_one]; rfl
  have hPt_00 : Proj_t 0 0 = 1 := by rw [hPt_entry]; norm_num [u0, u1]
  have hPt_11 : Proj_t 1 1 = 16 / 25 := by rw [hPt_entry]; norm_num [u0, u1]
  have hPt_22 : Proj_t 2 2 = 9 / 25 := by rw [hPt_entry]; norm_num [u0, u1]
  have hPt_33 : Proj_t 3 3 = 0 := by rw [hPt_entry]; norm_num [u0, u1]
  have hP_ne : Proj_t ≠ Proj_next := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0
    rw [hPt_00, hPn_entry] at h00; norm_num [v0, u1, c] at h00
  let S_star : Finset (Fin 4) := {0}
  have hne_star : S_star.Nonempty := Finset.singleton_nonempty 0
  have hdStar_eq : (compressedProj Proj_t S_star).det = 1 := by rw [hPt_diag 0, hPt_00]
  have hdStar_pos : 0 < (compressedProj Proj_t S_star).det := by rw [hdStar_eq]; norm_num
  have hS_star : S_star ∈ argmaxConfig (undersampledObj Proj_t) 1 := by
    rw [mem_argmaxConfig_iff]; refine ⟨Finset.card_singleton 0, fun S' hS' ↦ ?_⟩
    obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp hS'
    rw [undersampledObj_of_det_pos hdStar_pos, hdStar_eq]
    rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with
        rfl | rfl | rfl | rfl
    · rw [undersampledObj_of_det_pos hdStar_pos, hdStar_eq]
    · have h1 : (compressedProj Proj_t {1}).det = 16 / 25 := by rw [hPt_diag 1, hPt_11]
      rw [undersampledObj_of_det_pos (by rw [h1]; norm_num), h1, EReal.coe_le_coe_iff]
      exact Real.log_le_log (by norm_num) (by norm_num)
    · have h2 : (compressedProj Proj_t {2}).det = 9 / 25 := by rw [hPt_diag 2, hPt_22]
      rw [undersampledObj_of_det_pos (by rw [h2]; norm_num), h2, EReal.coe_le_coe_iff]
      exact Real.log_le_log (by norm_num) (by norm_num)
    · have h3 : (compressedProj Proj_t {3}).det = 0 := by rw [hPt_diag 3, hPt_33]
      rw [undersampledObj_of_det_nonpos h3.le]; exact bot_le
  have hentry : ∀ i j : Fin 4, ‖(Proj_t - Proj_next) i j‖ ≤ s := by
    intro i j
    rw [Matrix.sub_apply, hPt_entry, hPn_entry, Real.norm_eq_abs]
    fin_cases i <;> fin_cases j <;> simp [u0, v0, c, s] <;> norm_num
  have hnorm_le : ‖Proj_t - Proj_next‖ ≤ r := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num [r, s]) fun x ↦ ?_
    change ‖Matrix.toEuclideanLin (Proj_t - Proj_next) x‖ ≤ r * ‖x‖
    simpa [r] using Matrix.norm_toEuclideanLin_le_of_entry_le_square hentry x
  have hlog2_ge : 1 / 2 ≤ Real.log 2 := by
    linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hdet1 : r ≤ (compressedProj Proj_t S_star).det / 4 := by
    rw [hdStar_eq]; norm_num [r, s]
  have hdet2 : 2 * ((1 : ℕ) : ℝ) * r / (compressedProj Proj_t S_star).det ≤ Real.log 2 := by
    rw [hdStar_eq]; norm_num [r, s]; linarith [hlog2_ge]
  obtain ⟨hs1, hs2, hB_le, _⟩ := determinant_movement_bound (G_mv := SimpleGraph.pathGraph 4)
    le_rfl (by decide : 1 ≤ 2) hProj_t hProj_next hS_star hnorm_le hdet1 hdet2
  have hmargin_ge :
      ((16 / 25 : ℝ) : EReal) ≤
        distanceMargin (SimpleGraph.pathGraph 4) (undersampledObj Proj_t) 1 S_star 1 := by
    rw [le_distanceMargin_iff]; intro S hScard hfar
    obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp hScard
    have hdist_j : bottleneckDist (SimpleGraph.pathGraph 4) {j} S_star = j.1 := by
      dsimp [S_star]; rw [bottleneckDist_singleton, pathGraph_dist]; simp
    rw [hdist_j] at hfar
    have hstar0 : undersampledObj Proj_t S_star = (0 : EReal) := by
      rw [undersampledObj_of_det_pos hdStar_pos, hdStar_eq, Real.log_one]; rfl
    rw [hstar0]
    rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with
        rfl | rfl | rfl | rfl
    · exact absurd hfar (by decide)
    · exact absurd hfar (by decide)
    · have h2 : (compressedProj Proj_t {2}).det = 9 / 25 := by rw [hPt_diag 2, hPt_22]
      rw [undersampledObj_of_det_pos (by rw [h2]; norm_num), h2, zero_sub, ← EReal.coe_neg,
        EReal.coe_le_coe_iff, ← Real.log_inv]
      linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < (9 / 25 : ℝ)⁻¹)]
    · have h3 : (compressedProj Proj_t {3}).det = 0 := by rw [hPt_diag 3, hPt_33]
      rw [undersampledObj_of_det_nonpos h3.le]; simp
  have hCherm : (compressedProj Proj_t S_star).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (compressedProj_isSymm hProj_t.1 S_star)
  have hB_lt :
      (perturbationBudget 1 r hCherm.minEigenvalue (compressedProj Proj_t S_star).det : EReal) <
        ((16 / 25 : ℝ) : EReal) := by
    rw [EReal.coe_lt_coe_iff]
    exact lt_of_le_of_lt hB_le (by rw [hdStar_eq]; norm_num [r, s])
  exact ⟨Proj_t, Proj_next, S_star, hne_star, hCherm, r,
    SimpleGraph.connected_pathGraph_add_one 3, hP_ne, by norm_num [r, s],
    hProj_t, hProj_next, hdStar_pos, hS_star, hnorm_le,
    ⟨hs1, hs2, lt_of_lt_of_le hB_lt hmargin_ge⟩⟩

end Witness

end Papers.arxiv_2610_08152

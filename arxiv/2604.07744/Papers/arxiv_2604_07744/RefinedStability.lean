module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Romano Li, Jianfei Cao, "The
   Condition-Number Principle for Prototype Clustering", arXiv:2604.07744 (v1),
   https://arxiv.org/abs/2604.07744v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_07744.Defs
public import Papers.arxiv_2604_07744.MainStability

import Papers.arxiv_2604_07744.LossExamples

/-!
# Refined Stability Analysis: Core–Belt Localization and the Hamming Tube

Refined stability results from Li and Cao (`arXiv:2604.07744v1`, Sections 5.1–5.2, Section 5.4,
and Appendix B.2), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2604_07744.clusterCore`, `Papers.arxiv_2604_07744.clusterBelt`,
  `Papers.arxiv_2604_07744.core_enhanced_margin`: core–belt decomposition at depth $s$ and the
  anchor-depth enhanced margin $\gamma + 2s$.
- `Papers.arxiv_2604_07744.localCondNumber`, `Papers.arxiv_2604_07744.coreMisclassRate`,
  `Papers.arxiv_2604_07744.core_local_stability`,
  `Papers.arxiv_2604_07744.zero_error_core_of_lt_inv_card`,
  `Papers.arxiv_2604_07744.hammingDist_le_belt_add_core`: local core stability inequality,
  zero-error core certificate, and partial-separation belt-plus-core decomposition.
- `Papers.arxiv_2604_07744.small_disp_strict_dist`,
  `Papers.arxiv_2604_07744.small_disp_voronoi_optimal`,
  `Papers.arxiv_2604_07744.benchmark_voronoi_optimal`: strict nearest-prototype assignment and
  generalized Voronoi optimality under small prototype displacement $\eta < \gamma / 2$.
- `Papers.arxiv_2604_07744.hamming_tube_effective`, `Papers.arxiv_2604_07744.hamming_tube`:
  pairwise Hamming tube bounds on the near-optimal solution set.
- `Papers.arxiv_2604_07744.exists_nondegenerate_core_and_tube`: non-degenerate Euclidean witness
  in $\mathbb{R}^2$ jointly realizing core–belt localization, zero-error core recovery, Voronoi
  optimality, and the Hamming tube bound.

## Source correspondence (`arXiv:2604.07744v1`)

- `\label{subsec:5.1}`, `\label{eq:enhanced_margin}`
  (`05-stability.tex:30-63`): `clusterCore`, `clusterBelt`, `core_enhanced_margin`.
- `\label{subsec:5.2}`,
  `\label{eq:core_bound}` (`05-stability.tex:69-90`, `B.tex:130-277`): `localCondNumber`,
  `coreMisclassRate`, `core_local_stability`, `zero_error_core_of_lt_inv_card`.
- `\label{rem:partial-separation}` (`05-stability.tex:172-175`): `hammingDist_le_belt_add_core`.
- `\label{lem:small_eta_assignment}` (`B.tex:90-128`): `small_disp_strict_dist`,
  `small_disp_voronoi_optimal`.
- `\label{thm:tube}`, `\label{eq:tube-bound}` (`05-stability.tex:140-149`, `B.tex:452-555`):
  `hamming_tube_effective`, `hamming_tube`.

## Formalization Notes
None in the results formalized in this module.
-/

public section

namespace Papers.arxiv_2604_07744

open scoped NNReal
open ProbabilityTheory

/-! ### Section 1: Core–Belt Decomposition and Local Stability -/

section CoreBelt

variable {ι κ X : Type*} [Fintype ι] [Nonempty ι] [PseudoMetricSpace X]

/-- Depth-$s$ cluster core consisting of all observations whose distance to their benchmark
prototype is at most $D_{\mathrm{eff}} - s$. -/
noncomputable def clusterCore (x : ι → X) (cStar : ι → κ) (θStar : κ → X) (s : ℝ) : Finset ι :=
  @Finset.filter ι (fun i ↦ dist (x i) (θStar (cStar i)) ≤ effRadius x cStar θStar - s)
    (fun _ ↦ Classical.propDecidable _) Finset.univ

/-- Unfolding identity for `clusterCore`. -/
lemma clusterCore_def (x : ι → X) (cStar : ι → κ) (θStar : κ → X) (s : ℝ) :
    clusterCore x cStar θStar s =
      @Finset.filter ι (fun i ↦ dist (x i) (θStar (cStar i)) ≤ effRadius x cStar θStar - s)
        (fun _ ↦ Classical.propDecidable _) Finset.univ := by
  rfl

/-- Membership characterization for `clusterCore`. -/
@[simp, grind =]
lemma mem_clusterCore_iff (x : ι → X) (cStar : ι → κ) (θStar : κ → X) (s : ℝ) (i : ι) :
    i ∈ clusterCore x cStar θStar s ↔
      dist (x i) (θStar (cStar i)) ≤ effRadius x cStar θStar - s := by
  rw [clusterCore_def, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]

/-- Depth-$s$ boundary belt: complement of the depth-$s$ cluster core in the dataset. -/
noncomputable def clusterBelt (x : ι → X) (cStar : ι → κ) (θStar : κ → X) (s : ℝ) : Finset ι :=
  @SDiff.sdiff (Finset ι) (@Finset.instSDiff ι (Classical.typeDecidableEq ι))
    Finset.univ (clusterCore x cStar θStar s)

/-- Unfolding identity for `clusterBelt`. -/
lemma clusterBelt_def (x : ι → X) (cStar : ι → κ) (θStar : κ → X) (s : ℝ) :
    clusterBelt x cStar θStar s =
      @SDiff.sdiff (Finset ι) (@Finset.instSDiff ι (Classical.typeDecidableEq ι))
        Finset.univ (clusterCore x cStar θStar s) := by
  rfl

/-- Membership characterization for `clusterBelt`. -/
@[simp, grind =]
lemma mem_clusterBelt_iff (x : ι → X) (cStar : ι → κ) (θStar : κ → X) (s : ℝ) (i : ι) :
    i ∈ clusterBelt x cStar θStar s ↔
      effRadius x cStar θStar - s < dist (x i) (θStar (cStar i)) := by
  let _ : DecidableEq ι := Classical.typeDecidableEq ι
  rw [clusterBelt_def, Finset.mem_sdiff]
  simp only [Finset.mem_univ, true_and, mem_clusterCore_iff, not_le]

/-- The depth-$s$ cluster core and boundary belt are disjoint. -/
theorem disjoint_clusterCore_clusterBelt (x : ι → X) (cStar : ι → κ) (θStar : κ → X) (s : ℝ) :
    Disjoint (clusterCore x cStar θStar s) (clusterBelt x cStar θStar s) := by
  let _ : DecidableEq ι := Classical.typeDecidableEq ι
  rw [clusterBelt_def]
  exact Finset.disjoint_sdiff

/-- The cardinalities of the depth-$s$ core and boundary belt sum to the sample size. -/
theorem card_clusterCore_add_clusterBelt (x : ι → X) (cStar : ι → κ) (θStar : κ → X) (s : ℝ) :
    (clusterCore x cStar θStar s).card + (clusterBelt x cStar θStar s).card = Fintype.card ι := by
  let _ : DecidableEq ι := Classical.typeDecidableEq ι
  rw [clusterBelt_def, add_comm, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _),
    Finset.card_univ]

/-- Anchor-depth enhanced geometric margin: any point in the depth-$s$ cluster core is separated
from every competing benchmark prototype by at least its anchor distance plus $\gamma + 2s$. -/
theorem core_enhanced_margin [Fintype κ] [Nontrivial κ] (x : ι → X) (cStar : ι → κ)
    (θStar : κ → X) {s : ℝ} {i : ι} (hi : i ∈ clusterCore x cStar θStar s) {l : κ}
    (hne : l ≠ cStar i) :
    dist (x i) (θStar (cStar i)) + geomMargin x cStar θStar + 2 * s ≤ dist (x i) (θStar l) := by
  have hcore : dist (x i) (θStar (cStar i)) ≤ effRadius x cStar θStar - s :=
    (mem_clusterCore_iff x cStar θStar s i).mp hi
  have hsep : protoSep θStar ≤ dist (θStar (cStar i)) (θStar l) :=
    protoSep_le θStar hne.symm
  have htri : dist (θStar (cStar i)) (θStar l) ≤
      dist (x i) (θStar (cStar i)) + dist (x i) (θStar l) := by
    rw [dist_comm (x i) (θStar (cStar i))]
    exact dist_triangle (θStar (cStar i)) (x i) (θStar l)
  rw [geomMargin_def]
  linarith

end CoreBelt

section LocalStability

/-- Local clustering condition number at core depth $s$:
$\kappa(s) := g(D_{\mathrm{eff}}) / \Delta_g(\gamma - \eta + 2s; D_{\mathrm{eff}} - s)$. -/
noncomputable def localCondNumber (g : ℝ → ℝ) (γ η D s : ℝ) : ℝ :=
  g D / uniformIncrement g (γ - η + 2 * s) (D - s)

/-- Unfolding identity for `localCondNumber`. -/
lemma localCondNumber_def (g : ℝ → ℝ) (γ η D s : ℝ) :
    localCondNumber g γ η D s = g D / uniformIncrement g (γ - η + 2 * s) (D - s) := by
  rfl

/-- At depth $s = 0$, `localCondNumber` coincides with `condNumber` at the effective margin
$\gamma - \eta$. -/
@[simp]
theorem localCondNumber_zero (g : ℝ → ℝ) (γ η D : ℝ) :
    localCondNumber g γ η D 0 = condNumber g (γ - η) D := by
  simp [localCondNumber_def, condNumber_def]

/-- Moving deeper into cluster cores ($0 \le s \le D$) increases the uniform loss increment from
$\Delta_g(\gamma - \eta; D)$ to $\Delta_g(\gamma - \eta + 2s; D - s)$. -/
theorem uniformIncrement_le_core {g : ℝ → ℝ} (hg : IsAdmissibleLoss g) {γ η D s : ℝ}
    (hη : η ≤ γ) (hs0 : 0 ≤ s) (hsD : s ≤ D) :
    uniformIncrement g (γ - η) D ≤ uniformIncrement g (γ - η + 2 * s) (D - s) := by
  have hD : 0 ≤ D := hs0.trans hsD
  have h1 : uniformIncrement g (γ - η) D ≤ uniformIncrement g (γ - η + 2 * s) D :=
    uniformIncrement_mono_left hg (sub_nonneg.mpr hη) (by linarith) hD
  have h2 : uniformIncrement g (γ - η + 2 * s) D ≤ uniformIncrement g (γ - η + 2 * s) (D - s) :=
    uniformIncrement_anti_right hg (by linarith) (sub_nonneg.mpr hsD) (by linarith)
  exact h1.trans h2

/-- Nonnegativity of `localCondNumber` for an admissible loss with $\eta \le \gamma$ and
$0 \le s \le D$. -/
theorem localCondNumber_nonneg {g : ℝ → ℝ} (hg : IsAdmissibleLoss g) {γ η D s : ℝ}
    (hη : η ≤ γ) (hs0 : 0 ≤ s) (hsD : s ≤ D) :
    0 ≤ localCondNumber g γ η D s := by
  rw [localCondNumber_def]
  exact div_nonneg (hg.nonneg (hs0.trans hsD))
    (uniformIncrement_nonneg hg (by linarith) (sub_nonneg.mpr hsD))

/-- The local condition number at depth $s \in [0, D]$ is no larger than the global effective
condition number at margin $\gamma - \eta$. -/
theorem localCondNumber_le_condNumber {g : ℝ → ℝ} (hg : IsAdmissibleLoss g) {γ η D s : ℝ}
    (hη : η ≤ γ) (hs0 : 0 ≤ s) (hsD : s ≤ D) (hΔ : 0 < uniformIncrement g (γ - η) D) :
    localCondNumber g γ η D s ≤ condNumber g (γ - η) D := by
  rw [localCondNumber_def, condNumber_def]
  exact div_le_div_of_nonneg_left (hg.nonneg (hs0.trans hsD)) hΔ
    (uniformIncrement_le_core hg hη hs0 hsD)

variable {ι κ X : Type*} [Fintype ι] [Nonempty ι] [PseudoMetricSpace X]

/-- Fraction of observations (normalized by the total sample size $n$) that belong to the depth-$s$
core and are misclassified under label alignment $\pi$. -/
noncomputable def coreMisclassRate [DecidableEq κ] (x : ι → X) (cHat cStar : ι → κ)
    (θStar : κ → X) (s : ℝ) (π : Equiv.Perm κ) : ℝ :=
  (((clusterCore x cStar θStar s).filter fun i ↦ cHat i ≠ (π ∘ cStar) i).card : ℝ) /
    (Fintype.card ι : ℝ)

/-- Unfolding identity for `coreMisclassRate`. -/
lemma coreMisclassRate_def [DecidableEq κ] (x : ι → X) (cHat cStar : ι → κ) (θStar : κ → X)
    (s : ℝ) (π : Equiv.Perm κ) :
    coreMisclassRate x cHat cStar θStar s π =
      (((clusterCore x cStar θStar s).filter fun i ↦ cHat i ≠ (π ∘ cStar) i).card : ℝ) /
        (Fintype.card ι : ℝ) := by
  rfl

/-- Nonnegativity of `coreMisclassRate`. -/
theorem coreMisclassRate_nonneg [DecidableEq κ] (x : ι → X) (cHat cStar : ι → κ) (θStar : κ → X)
    (s : ℝ) (π : Equiv.Perm κ) : 0 ≤ coreMisclassRate x cHat cStar θStar s π := by
  rw [coreMisclassRate_def]
  positivity

/-- Characterization of zero core misclassification rate: every point in the depth-$s$ core is
assigned its aligned benchmark label. -/
theorem coreMisclassRate_eq_zero_iff [DecidableEq κ] (x : ι → X) (cHat cStar : ι → κ)
    (θStar : κ → X) (s : ℝ) (π : Equiv.Perm κ) :
    coreMisclassRate x cHat cStar θStar s π = 0 ↔
      ∀ i ∈ clusterCore x cStar θStar s, cHat i = π (cStar i) := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [coreMisclassRate_def, div_eq_zero_iff]
  simp only [hn, or_false, Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
    Function.comp_apply, not_ne_iff]

/-- Pointwise loss penalty for a misclassified point in the depth-$s$ core under an optimal
prototype alignment $\pi$ with $\eta < \gamma$ and $s \ge 0$. -/
theorem pointwise_cost_core_misclassification [Fintype κ] [Nontrivial κ] [DecidableEq κ]
    {x : ι → X} {g : ℝ → ℝ} {cStar : ι → κ} {θHat θStar : κ → X} {s : ℝ}
    (hg : IsAdmissibleLoss g) {π : Equiv.Perm κ}
    (hπ : ∀ j : κ, dist (θHat (π j)) (θStar j) ≤ protoDisp θHat θStar)
    (hη : protoDisp θHat θStar < geomMargin x cStar θStar) (hs0 : 0 ≤ s)
    {i : ι} (hi : i ∈ clusterCore x cStar θStar s) {l : κ} (hne : l ≠ π (cStar i)) :
    uniformIncrement g (geomMargin x cStar θStar - protoDisp θHat θStar + 2 * s)
        (effRadius x cStar θStar - s) ≤
      g (dist (x i) (θHat l)) - g (dist (x i) (θStar (cStar i))) := by
  have hne' : π.symm l ≠ cStar i := fun h ↦ hne (by rw [← h, Equiv.apply_symm_apply])
  have hmargin : dist (x i) (θStar (cStar i)) + geomMargin x cStar θStar + 2 * s ≤
      dist (x i) (θStar (π.symm l)) :=
    core_enhanced_margin x cStar θStar hi hne'
  have htri : dist (x i) (θStar (π.symm l)) ≤
      dist (x i) (θHat l) + dist (θHat l) (θStar (π.symm l)) :=
    dist_triangle (x i) (θHat l) (θStar (π.symm l))
  have hdisp : dist (θHat l) (θStar (π.symm l)) ≤ protoDisp θHat θStar := by
    simpa only [Equiv.apply_symm_apply] using hπ (π.symm l)
  have hdist : dist (x i) (θStar (cStar i)) +
      (geomMargin x cStar θStar - protoDisp θHat θStar + 2 * s) ≤ dist (x i) (θHat l) := by
    linarith
  have hmono :
      g (dist (x i) (θStar (cStar i)) +
          (geomMargin x cStar θStar - protoDisp θHat θStar + 2 * s)) ≤
        g (dist (x i) (θHat l)) :=
    hg.mono (by linarith [dist_nonneg (x := x i) (y := θStar (cStar i)), hη, hs0]) hdist
  have hcore : dist (x i) (θStar (cStar i)) ≤ effRadius x cStar θStar - s :=
    (mem_clusterCore_iff x cStar θStar s i).mp hi
  have hinc :
      uniformIncrement g (geomMargin x cStar θStar - protoDisp θHat θStar + 2 * s)
          (effRadius x cStar θStar - s) ≤
        g (dist (x i) (θStar (cStar i)) +
            (geomMargin x cStar θStar - protoDisp θHat θStar + 2 * s)) -
          g (dist (x i) (θStar (cStar i))) :=
    uniformIncrement_le hg (by linarith) dist_nonneg hcore
  linarith

/-- Local stability bound for the depth-$s$ cluster core: misclassified core points incur at least
the enhanced increment $\Delta_g(\gamma - \eta + 2s; D_{\mathrm{eff}} - s)$, while belt
misclassifications contribute nonnegatively and are dropped conservatively. -/
theorem core_local_stability [Fintype κ] [Nontrivial κ] [DecidableEq κ]
    {x : ι → X} {g : ℝ → ℝ} {L_g : ℝ≥0} {Θ : Set X} {cHat cStar : ι → κ} {θHat θStar : κ → X}
    {s δ δApprox : ℝ} (hg : IsAdmissibleLoss g)
    (hLip : LipschitzOnWith L_g g (Set.Icc 0 (effRadius x cStar θStar + protoSep θStar)))
    {π : Equiv.Perm κ}
    (hπ : ∀ j : κ, dist (θHat (π j)) (θStar j) ≤ protoDisp θHat θStar)
    (hη : protoDisp θHat θStar < geomMargin x cStar θStar) (hs0 : 0 ≤ s)
    (hΔs : 0 < uniformIncrement g (geomMargin x cStar θStar - protoDisp θHat θStar + 2 * s)
      (effRadius x cStar θStar - s))
    (hθStar : ∀ j : κ, θStar j ∈ Θ) (hδapprox_nonneg : 0 ≤ δApprox)
    (hgap : clusteringObj x g cHat θHat ≤ (1 + δ) * optObj κ x g Θ)
    (happrox : clusteringObj x g cStar θStar = (1 + δApprox) * optObj κ x g Θ) :
    coreMisclassRate x cHat cStar θStar s π ≤
      (optObj κ x g Θ /
          ((Fintype.card ι : ℝ) *
            uniformIncrement g (geomMargin x cStar θStar - protoDisp θHat θStar + 2 * s)
              (effRadius x cStar θStar - s))) * (δ + δApprox) +
        ((L_g : ℝ) * protoDisp θHat θStar) /
          uniformIncrement g (geomMargin x cStar θStar - protoDisp θHat θStar + 2 * s)
            (effRadius x cStar θStar - s) := by
  set Δs := uniformIncrement g (geomMargin x cStar θStar - protoDisp θHat θStar + 2 * s)
    (effRadius x cStar θStar - s)
  set η := protoDisp θHat θStar
  set D := effRadius x cStar θStar
  set M := (Finset.univ : Finset ι).filter fun i ↦ cHat i ≠ (π ∘ cStar) i
  set M' := (Finset.univ : Finset ι).filter fun i ↦ ¬ cHat i ≠ (π ∘ cStar) i
  let pCore : ι → Prop := fun i ↦ i ∈ clusterCore x cStar θStar s
  let dCore : DecidablePred pCore := fun _ ↦ Classical.propDecidable _
  set Mcore := @Finset.filter ι pCore dCore M
  set Mbelt := @Finset.filter ι (fun i ↦ ¬ pCore i) (fun i ↦ @instDecidableNot _ (dCore i)) M
  have hobj :
      clusteringObj x g cHat θHat - clusteringObj x g cStar θStar =
        (∑ i ∈ Mcore, (g (dist (x i) (θHat (cHat i))) - g (dist (x i) (θStar (cStar i))))) +
        (∑ i ∈ Mbelt, (g (dist (x i) (θHat (cHat i))) - g (dist (x i) (θStar (cStar i))))) +
        (∑ i ∈ M', (g (dist (x i) (θHat (cHat i))) - g (dist (x i) (θStar (cStar i))))) := by
    rw [clusteringObj_eq_sum, clusteringObj_eq_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : ι ↦ cHat i ≠ (π ∘ cStar) i),
      ← @Finset.sum_filter_add_sum_filter_not _ _ _ M pCore dCore]
  have hMcore : (Mcore.card : ℝ) * Δs ≤
      ∑ i ∈ Mcore, (g (dist (x i) (θHat (cHat i))) - g (dist (x i) (θStar (cStar i)))) := by
    calc (Mcore.card : ℝ) * Δs = ∑ _i ∈ Mcore, Δs := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun i hi ↦ by
            have hi' := (@Finset.mem_filter _ pCore dCore _ _).mp hi
            exact pointwise_cost_core_misclassification hg hπ hη hs0 hi'.2
              (Finset.mem_filter.mp hi'.1).2
  have hMbelt : 0 ≤
      ∑ i ∈ Mbelt, (g (dist (x i) (θHat (cHat i))) - g (dist (x i) (θStar (cStar i)))) := by
    refine Finset.sum_nonneg fun i hi ↦ ?_
    have hΔ_nn : 0 ≤ uniformIncrement g (geomMargin x cStar θStar - η) D :=
      uniformIncrement_nonneg hg (sub_nonneg.mpr hη.le) (effRadius_nonneg x cStar θStar)
    have hi' := (@Finset.mem_filter _ (fun i ↦ ¬ pCore i)
      (fun i ↦ @instDecidableNot _ (dCore i)) _ _).mp hi
    exact hΔ_nn.trans (pointwise_cost_misclassification hg hπ hη (Finset.mem_filter.mp hi'.1).2)
  have hM' : -((Fintype.card ι : ℝ) * ((L_g : ℝ) * η)) ≤
      ∑ i ∈ M', (g (dist (x i) (θHat (cHat i))) - g (dist (x i) (θStar (cStar i)))) := by
    have h1 : -((M'.card : ℝ) * ((L_g : ℝ) * η)) ≤
        ∑ i ∈ M', (g (dist (x i) (θHat (cHat i))) - g (dist (x i) (θStar (cStar i)))) := by
      calc -((M'.card : ℝ) * ((L_g : ℝ) * η)) = ∑ _i ∈ M', -((L_g : ℝ) * η) := by
              simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := by
              refine Finset.sum_le_sum fun i hi ↦ ?_
              have heq : cHat i = π (cStar i) := not_ne_iff.mp (Finset.mem_filter.mp hi).2
              rw [heq]
              have hD_nn : 0 ≤ D := effRadius_nonneg x cStar θStar
              have hsep_nn : 0 ≤ protoSep θStar := protoSep_nonneg θStar
              have hr1 : dist (x i) (θStar (cStar i)) ≤ D := dist_le_effRadius x cStar θStar i
              have hdisp : dist (θHat (π (cStar i))) (θStar (cStar i)) ≤ η := hπ (cStar i)
              have htri1 := dist_triangle (x i) (θHat (π (cStar i))) (θStar (cStar i))
              have htri2 := dist_triangle (x i) (θStar (cStar i)) (θHat (π (cStar i)))
              rw [dist_comm (θStar (cStar i)) (θHat (π (cStar i)))] at htri2
              have hmem1 : dist (x i) (θStar (cStar i)) ∈ Set.Icc 0 (D + protoSep θStar) :=
                ⟨dist_nonneg, by linarith⟩
              have hmem2 : dist (x i) (θHat (π (cStar i))) ∈ Set.Icc 0 (D + protoSep θStar) :=
                ⟨dist_nonneg, by have := geomMargin_def x cStar θStar; linarith⟩
              have hdd : dist (dist (x i) (θStar (cStar i)))
                  (dist (x i) (θHat (π (cStar i)))) ≤ η := by
                rw [Real.dist_eq, abs_sub_le_iff]; constructor <;> linarith
              have hglip := hLip.dist_le_mul _ hmem1 _ hmem2
              rw [Real.dist_eq] at hglip
              have hsub := ((le_abs_self _).trans hglip).trans
                (mul_le_mul_of_nonneg_left hdd L_g.coe_nonneg)
              linarith
    have hM'_card : (M'.card : ℝ) ≤ (Fintype.card ι : ℝ) := by
      exact_mod_cast (Finset.card_filter_le Finset.univ _).trans_eq Finset.card_univ
    have hmul : (M'.card : ℝ) * ((L_g : ℝ) * η) ≤ (Fintype.card ι : ℝ) * ((L_g : ℝ) * η) :=
      mul_le_mul_of_nonneg_right hM'_card (mul_nonneg L_g.coe_nonneg (protoDisp_nonneg θHat θStar))
    linarith
  have hMcore_card : Mcore.card =
      ((clusterCore x cStar θStar s).filter fun i ↦ cHat i ≠ (π ∘ cStar) i).card := by
    congr 1; ext i
    simp only [Mcore, M, pCore, Finset.mem_filter, Finset.mem_univ, true_and, and_comm]
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hrate :
      (Fintype.card ι : ℝ) * coreMisclassRate x cHat cStar θStar s π = (Mcore.card : ℝ) := by
    rw [coreMisclassRate_def, hMcore_card, mul_div_cancel₀ _ hn.ne']
  have hprod : 0 ≤ δApprox * optObj κ x g Θ :=
    mul_nonneg hδapprox_nonneg (optObj_nonneg x hg cStar hθStar)
  have hdiv : coreMisclassRate x cHat cStar θStar s π ≤
      ((δ + δApprox) * optObj κ x g Θ + (Fintype.card ι : ℝ) * (L_g : ℝ) * η) /
        ((Fintype.card ι : ℝ) * Δs) := (le_div_iff₀ (mul_pos hn hΔs)).mpr (by nlinarith)
  have heq :
      ((δ + δApprox) * optObj κ x g Θ + (Fintype.card ι : ℝ) * (L_g : ℝ) * η) /
          ((Fintype.card ι : ℝ) * Δs) =
        (optObj κ x g Θ / ((Fintype.card ι : ℝ) * Δs)) * (δ + δApprox) +
          ((L_g : ℝ) * η) / Δs := by field_simp [hn.ne', hΔs.ne']
  rwa [heq] at hdiv

/-- Local condition-number form of the core stability bound using
$\mathsf{OPT}_n / n \le g(D_{\mathrm{eff}})$. -/
theorem core_local_stability_localCondNumber [Fintype κ] [Nontrivial κ] [DecidableEq κ]
    {x : ι → X} {g : ℝ → ℝ} {L_g : ℝ≥0} {Θ : Set X} {cHat cStar : ι → κ} {θHat θStar : κ → X}
    {s δ δApprox : ℝ} (hg : IsAdmissibleLoss g)
    (hLip : LipschitzOnWith L_g g (Set.Icc 0 (effRadius x cStar θStar + protoSep θStar)))
    {π : Equiv.Perm κ}
    (hπ : ∀ j : κ, dist (θHat (π j)) (θStar j) ≤ protoDisp θHat θStar)
    (hη : protoDisp θHat θStar < geomMargin x cStar θStar) (hs0 : 0 ≤ s)
    (hΔs : 0 < uniformIncrement g (geomMargin x cStar θStar - protoDisp θHat θStar + 2 * s)
      (effRadius x cStar θStar - s))
    (hθStar : ∀ j : κ, θStar j ∈ Θ) (hδ_nonneg : 0 ≤ δ) (hδapprox_nonneg : 0 ≤ δApprox)
    (hgap : clusteringObj x g cHat θHat ≤ (1 + δ) * optObj κ x g Θ)
    (happrox : clusteringObj x g cStar θStar = (1 + δApprox) * optObj κ x g Θ) :
    coreMisclassRate x cHat cStar θStar s π ≤
      localCondNumber g (geomMargin x cStar θStar) (protoDisp θHat θStar)
          (effRadius x cStar θStar) s * (δ + δApprox) +
        ((L_g : ℝ) * protoDisp θHat θStar) /
          uniformIncrement g (geomMargin x cStar θStar - protoDisp θHat θStar + 2 * s)
            (effRadius x cStar θStar - s) := by
  have hcore := core_local_stability hg hLip hπ hη hs0 hΔs hθStar hδapprox_nonneg hgap happrox
  have hopt := optObj_div_card_le_effRadius x hg cStar hθStar
  have hsum_nn : 0 ≤ δ + δApprox := add_nonneg hδ_nonneg hδapprox_nonneg
  rw [localCondNumber_def]
  calc coreMisclassRate x cHat cStar θStar s π
      ≤ (optObj κ x g Θ / (Fintype.card ι : ℝ)) /
            uniformIncrement g (geomMargin x cStar θStar - protoDisp θHat θStar + 2 * s)
              (effRadius x cStar θStar - s) * (δ + δApprox) +
          ((L_g : ℝ) * protoDisp θHat θStar) /
            uniformIncrement g (geomMargin x cStar θStar - protoDisp θHat θStar + 2 * s)
              (effRadius x cStar θStar - s) := by simpa only [div_div] using hcore
    _ ≤ g (effRadius x cStar θStar) /
            uniformIncrement g (geomMargin x cStar θStar - protoDisp θHat θStar + 2 * s)
              (effRadius x cStar θStar - s) * (δ + δApprox) +
          ((L_g : ℝ) * protoDisp θHat θStar) /
            uniformIncrement g (geomMargin x cStar θStar - protoDisp θHat θStar + 2 * s)
              (effRadius x cStar θStar - s) := by gcongr

/-- Zero-error core certificate: because the core misclassification rate changes in integer
multiples of $1 / n$, any strict upper bound below $1 / n$ forces exact recovery on the entire
depth-$s$ cluster core. -/
theorem zero_error_core_of_lt_inv_card [DecidableEq κ] {x : ι → X} {cHat cStar : ι → κ}
    {θStar : κ → X} {s : ℝ} {π : Equiv.Perm κ}
    (hlt : coreMisclassRate x cHat cStar θStar s π < 1 / (Fintype.card ι : ℝ)) :
    coreMisclassRate x cHat cStar θStar s π = 0 ∧
      ∀ i ∈ clusterCore x cStar θStar s, cHat i = π (cStar i) := by
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hcard_lt :
      (((clusterCore x cStar θStar s).filter fun i ↦ cHat i ≠ (π ∘ cStar) i).card : ℝ) < 1 := by
    rw [coreMisclassRate_def, div_lt_div_iff_of_pos_right hn] at hlt
    exact hlt
  have hcard_zero :
      ((clusterCore x cStar θStar s).filter fun i ↦ cHat i ≠ (π ∘ cStar) i).card = 0 := by
    have hnat : ((clusterCore x cStar θStar s).filter fun i ↦ cHat i ≠ (π ∘ cStar) i).card < 1 := by
      exact_mod_cast hcard_lt
    omega
  have hzero : coreMisclassRate x cHat cStar θStar s π = 0 := by
    rw [coreMisclassRate_def, hcard_zero, Nat.cast_zero, zero_div]
  exact ⟨hzero, (coreMisclassRate_eq_zero_iff x cHat cStar θStar s π).mp hzero⟩

/-- Partial-separation decomposition: total misclassification rate is at most the boundary-belt
fraction plus the aligned core misclassification rate. -/
theorem hammingDist_le_belt_add_core [Fintype κ] [DecidableEq κ] (x : ι → X)
    (cHat cStar : ι → κ) (θStar : κ → X) (s : ℝ) (π : Equiv.Perm κ) :
    hammingDist cHat cStar ≤
      ((clusterBelt x cStar θStar s).card : ℝ) / (Fintype.card ι : ℝ) +
        coreMisclassRate x cHat cStar θStar s π := by
  let _ : DecidableEq ι := Classical.typeDecidableEq ι
  refine (hammingDist_le_perm cHat cStar π).trans ?_
  rw [classificationErrorRate_apply, Finset.card_univ, coreMisclassRate_def, ← add_div]
  gcongr
  rw [← Nat.cast_add]
  norm_cast
  let sBelt := clusterBelt x cStar θStar s
  let sCore := (clusterCore x cStar θStar s).filter fun i ↦ cHat i ≠ (π ∘ cStar) i
  have hsub : (Finset.univ.filter fun i : ι ↦ cHat i ≠ (π ∘ cStar) i) ⊆ sBelt ∪ sCore := by
    intro i hi
    have hne : cHat i ≠ (π ∘ cStar) i := (Finset.mem_filter.mp hi).2
    rw [Finset.mem_union]
    by_cases hcore : i ∈ clusterCore x cStar θStar s
    · exact Or.inr (Finset.mem_filter.mpr ⟨hcore, hne⟩)
    · exact Or.inl ((mem_clusterBelt_iff x cStar θStar s i).mpr
        (not_le.mp fun hle ↦ hcore ((mem_clusterCore_iff x cStar θStar s i).mpr hle)))
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le sBelt sCore)

end LocalStability

/-! ### Section 2: Small Prototype Displacement and Voronoi Optimality -/

section SmallDispVoronoi

variable {ι κ X : Type*} [Fintype ι] [Nonempty ι] [Fintype κ] [Nontrivial κ] [DecidableEq κ]
  [PseudoMetricSpace X]

/-- Strict nearest-prototype inequality under small displacement: if $\eta < \gamma / 2$ and $\pi$
attains $\eta$, then every point $x_i$ is strictly closer to its aligned candidate prototype
$\hat{\theta}_{\pi(c^*(i))}$ than to any other candidate prototype $\hat{\theta}_l$. -/
theorem small_disp_strict_dist {x : ι → X} {cStar : ι → κ} {θHat θStar : κ → X}
    {π : Equiv.Perm κ}
    (hπ : ∀ j : κ, dist (θHat (π j)) (θStar j) ≤ protoDisp θHat θStar)
    (hη : protoDisp θHat θStar < geomMargin x cStar θStar / 2)
    {i : ι} {l : κ} (hne : l ≠ π (cStar i)) :
    dist (x i) (θHat (π (cStar i))) < dist (x i) (θHat l) := by
  have hne' : π.symm l ≠ cStar i := fun h ↦ hne (by rw [← h, Equiv.apply_symm_apply])
  have hmargin : dist (x i) (θStar (cStar i)) + geomMargin x cStar θStar ≤
      dist (x i) (θStar (π.symm l)) :=
    dist_add_geomMargin_le_dist x cStar θStar hne'
  have htri1 : dist (x i) (θStar (π.symm l)) ≤
      dist (x i) (θHat l) + dist (θHat l) (θStar (π.symm l)) :=
    dist_triangle (x i) (θHat l) (θStar (π.symm l))
  have hdisp1 : dist (θHat l) (θStar (π.symm l)) ≤ protoDisp θHat θStar := by
    simpa only [Equiv.apply_symm_apply] using hπ (π.symm l)
  have htri2 : dist (x i) (θHat (π (cStar i))) ≤
      dist (x i) (θStar (cStar i)) + dist (θStar (cStar i)) (θHat (π (cStar i))) :=
    dist_triangle (x i) (θStar (cStar i)) (θHat (π (cStar i)))
  have hdisp2 : dist (θStar (cStar i)) (θHat (π (cStar i))) ≤ protoDisp θHat θStar := by
    rw [dist_comm]
    exact hπ (cStar i)
  linarith

/-- Generalized Voronoi optimality under small displacement: if $\eta < \gamma / 2$ and $\pi$
attains $\eta$, then $\pi \circ c^*$ is a generalized Voronoi assignment for $\hat{\theta}$ and
minimizes the clustering objective over all partitions. -/
theorem small_disp_voronoi_optimal {x : ι → X} {g : ℝ → ℝ} {cStar : ι → κ} {θHat θStar : κ → X}
    (hg : IsAdmissibleLoss g) {π : Equiv.Perm κ}
    (hπ : ∀ j : κ, dist (θHat (π j)) (θStar j) ≤ protoDisp θHat θStar)
    (hη : protoDisp θHat θStar < geomMargin x cStar θStar / 2) :
    IsGenVoronoiAssignment (fun a b ↦ g (dist a b)) θHat x (π ∘ cStar) ∧
      ∀ c : ι → κ, clusteringObj x g (π ∘ cStar) θHat ≤ clusteringObj x g c θHat := by
  have hvor : IsGenVoronoiAssignment (fun a b ↦ g (dist a b)) θHat x (π ∘ cStar) := by
    rw [isGenVoronoiAssignment_iff]
    intro i
    rw [isInGenVoronoiCell_iff_forall_ne]
    intro l hne
    exact hg.mono dist_nonneg (small_disp_strict_dist hπ hη hne).le
  refine ⟨hvor, fun c ↦ ?_⟩
  rw [clusteringObj_def, clusteringObj_def]
  exact indexedGenCVTEnergy_voronoi_le hvor

/-- Benchmark Voronoi optimality in the separable regime $\gamma > 0$: $c^*$ is a generalized
Voronoi assignment for $\theta^*$ and minimizes $\mathcal{L}_n(\cdot, \theta^*)$. -/
theorem benchmark_voronoi_optimal {x : ι → X} {g : ℝ → ℝ} {cStar : ι → κ} {θStar : κ → X}
    (hg : IsAdmissibleLoss g) (hγ : 0 < geomMargin x cStar θStar) :
    IsGenVoronoiAssignment (fun a b ↦ g (dist a b)) θStar x cStar ∧
      ∀ c : ι → κ, clusteringObj x g cStar θStar ≤ clusteringObj x g c θStar := by
  have h := small_disp_voronoi_optimal (θHat := θStar) (θStar := θStar)
    (π := (1 : Equiv.Perm κ)) hg (fun j ↦ by simp) (by simp; linarith)
  simpa only [Equiv.Perm.coe_one, Function.id_comp] using h

end SmallDispVoronoi

/-! ### Section 3: The Hamming Tube of Near-Optimal Solutions -/

section HammingTube

variable {ι κ X : Type*} [Fintype ι] [Nonempty ι] [Fintype κ] [Nontrivial κ] [DecidableEq κ]
  [PseudoMetricSpace X]

/-- Effective-margin Hamming tube bound: any two $(1 + \delta)$-near-optimal solutions with
prototype displacements $\eta_1, \eta_2$ satisfying $\eta_{\max} := \max(\eta_1, \eta_2) < \gamma$
lie within label-invariant Hamming distance controlled by the shrunken-margin condition number
$\kappa(g, \gamma - \eta_{\max}, D_{\mathrm{eff}})$. -/
theorem hamming_tube_effective {x : ι → X} {g : ℝ → ℝ} {L_g : ℝ≥0} {Θ : Set X}
    {cHat₁ cHat₂ cStar : ι → κ} {θHat₁ θHat₂ θStar : κ → X} {δ δApprox : ℝ}
    (hg : IsAdmissibleLoss g)
    (hLip : LipschitzOnWith L_g g (Set.Icc 0 (effRadius x cStar θStar + protoSep θStar)))
    (hη : max (protoDisp θHat₁ θStar) (protoDisp θHat₂ θStar) < geomMargin x cStar θStar)
    (hΔ : 0 < uniformIncrement g
      (geomMargin x cStar θStar - max (protoDisp θHat₁ θStar) (protoDisp θHat₂ θStar))
      (effRadius x cStar θStar))
    (hθStar : ∀ j : κ, θStar j ∈ Θ) (hδ_nonneg : 0 ≤ δ) (hδapprox_nonneg : 0 ≤ δApprox)
    (hgap₁ : clusteringObj x g cHat₁ θHat₁ ≤ (1 + δ) * optObj κ x g Θ)
    (hgap₂ : clusteringObj x g cHat₂ θHat₂ ≤ (1 + δ) * optObj κ x g Θ)
    (happrox : clusteringObj x g cStar θStar = (1 + δApprox) * optObj κ x g Θ) :
    hammingDist cHat₁ cHat₂ ≤
      2 * condNumber g
          (geomMargin x cStar θStar - max (protoDisp θHat₁ θStar) (protoDisp θHat₂ θStar))
          (effRadius x cStar θStar) * (δ + δApprox) +
        ((L_g : ℝ) * (protoDisp θHat₁ θStar + protoDisp θHat₂ θStar)) /
          uniformIncrement g
            (geomMargin x cStar θStar - max (protoDisp θHat₁ θStar) (protoDisp θHat₂ θStar))
            (effRadius x cStar θStar) := by
  set γ := geomMargin x cStar θStar
  set D := effRadius x cStar θStar
  set η₁ := protoDisp θHat₁ θStar
  set η₂ := protoDisp θHat₂ θStar
  set ηMax := max η₁ η₂
  set ΔMax := uniformIncrement g (γ - ηMax) D
  have hD_nn : 0 ≤ D := effRadius_nonneg x cStar θStar
  have hopt_le := optObj_div_card_le_effRadius x hg cStar hθStar
  have hsum_nn : 0 ≤ δ + δApprox := add_nonneg hδ_nonneg hδapprox_nonneg
  have hbound : ∀ (cHat : ι → κ) (θHat : κ → X),
      protoDisp θHat θStar ≤ ηMax →
      clusteringObj x g cHat θHat ≤ (1 + δ) * optObj κ x g Θ →
      hammingDist cHat cStar ≤
        condNumber g (γ - ηMax) D * (δ + δApprox) +
          ((L_g : ℝ) * protoDisp θHat θStar) / ΔMax := by
    intro cHat θHat hle hgap
    set η := protoDisp θHat θStar
    set Δ := uniformIncrement g (γ - η) D
    have hη_lt : η < γ := hle.trans_lt hη
    have hΔMax_le : ΔMax ≤ Δ :=
      uniformIncrement_mono_left hg (sub_nonneg.mpr hη.le) (by linarith) hD_nn
    have hΔ_pos : 0 < Δ := hΔ.trans_le hΔMax_le
    have hstab := global_stability (cHat := cHat) hg hLip hη_lt hΔ_pos hθStar
      hδapprox_nonneg hgap happrox
    rw [condNumber_def]
    calc hammingDist cHat cStar
        ≤ (optObj κ x g Θ / (Fintype.card ι : ℝ)) / Δ * (δ + δApprox) +
            ((L_g : ℝ) * η) / Δ := by simpa only [div_div] using hstab
      _ ≤ g D / ΔMax * (δ + δApprox) + ((L_g : ℝ) * η) / ΔMax := by
            have ht1 : (optObj κ x g Θ / (Fintype.card ι : ℝ)) / Δ * (δ + δApprox) ≤
                g D / ΔMax * (δ + δApprox) :=
              mul_le_mul_of_nonneg_right ((div_le_div_of_nonneg_right hopt_le hΔ_pos.le).trans
                (div_le_div_of_nonneg_left (hg.nonneg hD_nn) hΔ hΔMax_le)) hsum_nn
            have ht2 : ((L_g : ℝ) * η) / Δ ≤ ((L_g : ℝ) * η) / ΔMax :=
              div_le_div_of_nonneg_left (mul_nonneg L_g.coe_nonneg (protoDisp_nonneg θHat θStar))
                hΔ hΔMax_le
            exact add_le_add ht1 ht2
  have hbound₁ := hbound cHat₁ θHat₁ (le_max_left η₁ η₂) hgap₁
  have hbound₂ := hbound cHat₂ θHat₂ (le_max_right η₁ η₂) hgap₂
  have htri : hammingDist cHat₁ cHat₂ ≤ hammingDist cHat₁ cStar + hammingDist cHat₂ cStar := by
    rw [hammingDist_comm cHat₂ cStar]
    exact hammingDist_triangle cHat₁ cStar cHat₂
  have hadd_div : ((L_g : ℝ) * η₁) / ΔMax + ((L_g : ℝ) * η₂) / ΔMax =
      ((L_g : ℝ) * (η₁ + η₂)) / ΔMax := by rw [← add_div, ← mul_add]
  linarith

/-- Hamming tube theorem in terms of the benchmark clustering condition number
$\kappa(g, \gamma, D_{\mathrm{eff}})$ with universal constant $4$: any two
$(1 + \delta)$-near-optimal solutions with $\max(\eta_1, \eta_2) < \gamma$ have pairwise Hamming
distance at most $4 \kappa(g, \gamma, D_{\mathrm{eff}}) (\delta + \delta_{\mathrm{approx}}) +
L_g (\eta_1 + \eta_2) / \Delta_g(\gamma - \max(\eta_1, \eta_2); D_{\mathrm{eff}})$. -/
theorem hamming_tube {x : ι → X} {g : ℝ → ℝ} {L_g : ℝ≥0} {Θ : Set X}
    {cHat₁ cHat₂ cStar : ι → κ} {θHat₁ θHat₂ θStar : κ → X} {δ δApprox : ℝ}
    (hg : IsAdmissibleLoss g)
    (hLip : LipschitzOnWith L_g g (Set.Icc 0 (effRadius x cStar θStar + protoSep θStar)))
    (hη : max (protoDisp θHat₁ θStar) (protoDisp θHat₂ θStar) < geomMargin x cStar θStar)
    (hΔ : 0 < uniformIncrement g
      (geomMargin x cStar θStar - max (protoDisp θHat₁ θStar) (protoDisp θHat₂ θStar))
      (effRadius x cStar θStar))
    (hθStar : ∀ j : κ, θStar j ∈ Θ) (hδ_nonneg : 0 ≤ δ) (hδapprox_nonneg : 0 ≤ δApprox)
    (hgap₁ : clusteringObj x g cHat₁ θHat₁ ≤ (1 + δ) * optObj κ x g Θ)
    (hgap₂ : clusteringObj x g cHat₂ θHat₂ ≤ (1 + δ) * optObj κ x g Θ)
    (happrox : clusteringObj x g cStar θStar = (1 + δApprox) * optObj κ x g Θ) :
    hammingDist cHat₁ cHat₂ ≤
      4 * condNumber g (geomMargin x cStar θStar) (effRadius x cStar θStar) * (δ + δApprox) +
        ((L_g : ℝ) * (protoDisp θHat₁ θStar + protoDisp θHat₂ θStar)) /
          uniformIncrement g
            (geomMargin x cStar θStar - max (protoDisp θHat₁ θStar) (protoDisp θHat₂ θStar))
            (effRadius x cStar θStar) := by
  set γ := geomMargin x cStar θStar
  set D := effRadius x cStar θStar
  set η₁ := protoDisp θHat₁ θStar
  set η₂ := protoDisp θHat₂ θStar
  set ηMax := max η₁ η₂
  set ΔMax := uniformIncrement g (γ - ηMax) D
  set Δ₀ := uniformIncrement g γ D
  have hD_nn : 0 ≤ D := effRadius_nonneg x cStar θStar
  have hηMax_nn : 0 ≤ ηMax := le_max_of_le_left (protoDisp_nonneg θHat₁ θStar)
  have hsum_nn : 0 ≤ δ + δApprox := add_nonneg hδ_nonneg hδapprox_nonneg
  have hκ_nn : 0 ≤ condNumber g γ D := condNumber_nonneg hg (by linarith) hD_nn
  by_cases hdisp_big : 1 ≤ ((L_g : ℝ) * (η₁ + η₂)) / ΔMax
  · have h1 := hammingDist_le_one cHat₁ cHat₂
    have hterm_nn : 0 ≤ 4 * condNumber g γ D * (δ + δApprox) := by positivity
    linarith
  · push Not at hdisp_big
    have hdisp_lt : (L_g : ℝ) * (η₁ + η₂) < ΔMax := (div_lt_one hΔ).mp hdisp_big
    have hLηMax_lt : (L_g : ℝ) * ηMax < ΔMax :=
      (mul_le_mul_of_nonneg_left (max_le (by linarith [protoDisp_nonneg θHat₂ θStar])
        (by linarith [protoDisp_nonneg θHat₁ θStar])) L_g.coe_nonneg).trans_lt hdisp_lt
    have hLip_sub : LipschitzOnWith L_g g (Set.Icc 0 (D + γ)) := by
      refine hLip.mono (Set.Icc_subset_Icc_right ?_)
      dsimp only [γ]; rw [geomMargin_def]; linarith
    have hΔ₀_le : Δ₀ ≤ 2 * ΔMax := by
      have := uniformIncrement_le_add_lipschitz hg hLip_sub hηMax_nn hη.le hD_nn
      linarith
    have hΔ₀_pos : 0 < Δ₀ :=
      hΔ.trans_le (uniformIncrement_mono_left hg (sub_nonneg.mpr hη.le) (by linarith) hD_nn)
    have hκ_le : condNumber g (γ - ηMax) D ≤ 2 * condNumber g γ D := by
      rw [condNumber_def, condNumber_def]
      have hdiv : g D / (2 * ΔMax) ≤ g D / Δ₀ :=
        div_le_div_of_nonneg_left (hg.nonneg hD_nn) hΔ₀_pos hΔ₀_le
      have hmul := mul_le_mul_of_nonneg_left hdiv (by norm_num : (0 : ℝ) ≤ 2)
      have hlhs : 2 * (g D / (2 * ΔMax)) = g D / ΔMax := by field_simp [hΔ.ne']
      rwa [hlhs] at hmul
    have heff := hamming_tube_effective hg hLip hη hΔ hθStar hδ_nonneg hδapprox_nonneg
      hgap₁ hgap₂ happrox
    have hfirst : 2 * condNumber g (γ - ηMax) D * (δ + δApprox) ≤
        4 * condNumber g γ D * (δ + δApprox) := by nlinarith
    linarith

end HammingTube

/-! ### Section 4: Non-Degenerate Intended-Domain Witness -/

section NonVacuity

private lemma dist_euclidean2 (a b c d : ℝ) :
    dist (WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2))
      (WithLp.toLp 2 ![c, d]) = Real.sqrt ((a - c) ^ 2 + (b - d) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs]

/-- Non-degenerate intended-domain witness in $\mathbb{R}^2$ ($n = 8$, $k = 2$): eight distinct
non-collinear points forming two separated clusters jointly realize `core_local_stability`,
`zero_error_core_of_lt_inv_card`, `small_disp_voronoi_optimal`, and `hamming_tube` with $s > 0$,
nonempty core and belt, zero core misclassification error,
$0 < d_{\mathrm{Ham}}(\hat{\mathcal{C}}_1,
\hat{\mathcal{C}}_2)$, and a strictly nontrivial Hamming tube bound $< 1$. -/
theorem exists_nondegenerate_core_and_tube :
    ∃ (x : Fin 8 → EuclideanSpace ℝ (Fin 2)) (cStar cHat₁ cHat₂ : Fin 8 → Fin 2)
      (θStar θHat₁ θHat₂ : Fin 2 → EuclideanSpace ℝ (Fin 2)) (g : ℝ → ℝ) (L_g : ℝ≥0)
      (Θ : Set (EuclideanSpace ℝ (Fin 2))) (s δ δApprox : ℝ),
      Function.Injective x ∧
      (∀ t : ℝ, x 2 - x 0 ≠ t • (x 1 - x 0)) ∧
      0 < s ∧ (clusterCore x cStar θStar s).Nonempty ∧ (clusterBelt x cStar θStar s).Nonempty ∧
      0 < effRadius x cStar θStar ∧ 0 < geomMargin x cStar θStar ∧
      0 < protoDisp θHat₁ θStar ∧ 0 < protoDisp θHat₂ θStar ∧
      protoDisp θHat₁ θStar < geomMargin x cStar θStar / 2 ∧
      protoDisp θHat₂ θStar < geomMargin x cStar θStar / 2 ∧
      0 < δ ∧ 0 ≤ δApprox ∧ 0 < hammingDist cHat₁ cHat₂ ∧
      IsAdmissibleLoss g ∧
      LipschitzOnWith L_g g (Set.Icc 0 (effRadius x cStar θStar + protoSep θStar)) ∧
      0 < uniformIncrement g (geomMargin x cStar θStar - protoDisp θHat₂ θStar + 2 * s)
        (effRadius x cStar θStar - s) ∧
      0 < uniformIncrement g
        (geomMargin x cStar θStar - max (protoDisp θHat₁ θStar) (protoDisp θHat₂ θStar))
        (effRadius x cStar θStar) ∧
      (∀ j : Fin 2, θStar j ∈ Θ) ∧
      clusteringObj x g cHat₁ θHat₁ ≤ (1 + δ) * optObj (Fin 2) x g Θ ∧
      clusteringObj x g cHat₂ θHat₂ ≤ (1 + δ) * optObj (Fin 2) x g Θ ∧
      clusteringObj x g cStar θStar = (1 + δApprox) * optObj (Fin 2) x g Θ ∧
      IsGenVoronoiAssignment (fun a b ↦ g (dist a b)) θHat₁ x cStar ∧
      (optObj (Fin 2) x g Θ / ((Fintype.card (Fin 8) : ℝ) *
          uniformIncrement g (geomMargin x cStar θStar - protoDisp θHat₂ θStar + 2 * s)
            (effRadius x cStar θStar - s))) * (δ + δApprox) +
        ((L_g : ℝ) * protoDisp θHat₂ θStar) /
          uniformIncrement g (geomMargin x cStar θStar - protoDisp θHat₂ θStar + 2 * s)
            (effRadius x cStar θStar - s) < 1 / (Fintype.card (Fin 8) : ℝ) ∧
      coreMisclassRate x cHat₂ cStar θStar s 1 = 0 ∧
      4 * condNumber g (geomMargin x cStar θStar) (effRadius x cStar θStar) * (δ + δApprox) +
        ((L_g : ℝ) * (protoDisp θHat₁ θStar + protoDisp θHat₂ θStar)) /
          uniformIncrement g
            (geomMargin x cStar θStar - max (protoDisp θHat₁ θStar) (protoDisp θHat₂ θStar))
            (effRadius x cStar θStar) < 1 ∧
      hammingDist cHat₁ cHat₂ < 1 := by
  let p0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let p1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, -1]
  let p2 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
  let p3 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-2, 0]
  let p4 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![40, 1]
  let p5 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![40, -1]
  let p6 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![42, 0]
  let p7 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![38, 0]
  let x : Fin 8 → EuclideanSpace ℝ (Fin 2) := ![p0, p1, p2, p3, p4, p5, p6, p7]
  let cStar : Fin 8 → Fin 2 := ![0, 0, 0, 0, 1, 1, 1, 1]
  let cHat₂ : Fin 8 → Fin 2 := ![0, 0, 1, 0, 1, 1, 1, 1]
  let θStar : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![40, 0]]
  let θHat₁ : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![40 + 1 / 8, 0]]
  let θHat₂ : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![40 + (-1 / 8), 0]]
  let g : ℝ → ℝ := fun r ↦ r
  refine ⟨x, cStar, cStar, cHat₂, θStar, θHat₁, θHat₂, g, 1, Set.univ, 1, 97 / 32, 0, ?_⟩
  have hg : IsAdmissibleLoss g := isAdmissibleLoss_id
  have hLip : LipschitzOnWith 1 g (Set.Icc 0 (effRadius x cStar θStar + protoSep θStar)) :=
    lipschitzOnWith_id _
  have hinj : Function.Injective x := by
    intro i j hij
    have hsq : (x i 0 - x j 0) ^ 2 + (x i 1 - x j 1) ^ 2 = 0 := by rw [hij]; ring
    fin_cases i <;> fin_cases j <;>
      first | rfl | norm_num [x, p0, p1, p2, p3, p4, p5, p6, p7] at hsq
  have hnoncol : ∀ t : ℝ, x 2 - x 0 ≠ t • (x 1 - x 0) := by
    intro t ht
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) ht
    simp [x, p0, p1, p2] at h0
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hd_star : ∀ i : Fin 8, dist (x i) (θStar (cStar i)) =
      if i.val = 0 ∨ i.val = 1 ∨ i.val = 4 ∨ i.val = 5 then 1 else 2 := by
    intro i
    (fin_cases i <;> simp [x, cStar, θStar, p0, p1, p2, p3, p4, p5, p6, p7, dist_euclidean2]) <;>
      norm_num [hsqrt4]
  have hDeff : effRadius x cStar θStar = 2 := by
    refine le_antisymm ((effRadius_le_iff _ _ _ _).mpr fun i ↦ ?_) ?_
    · rw [hd_star i]; split_ifs <;> norm_num
    · have hle := dist_le_effRadius x cStar θStar 2
      have h2 : dist (x 2) (θStar (cStar 2)) = 2 := by simp [hd_star 2]
      linarith
  have hcore_ne : (clusterCore x cStar θStar 1).Nonempty :=
    ⟨0, (mem_clusterCore_iff x cStar θStar 1 0).mpr (by rw [hDeff, hd_star 0]; norm_num)⟩
  have hbelt_ne : (clusterBelt x cStar θStar 1).Nonempty :=
    ⟨2, (mem_clusterBelt_iff x cStar θStar 1 2).mpr (by rw [hDeff, hd_star 2]; norm_num)⟩
  have hd_centers : dist (θStar 0) (θStar 1) = 40 := by simp [θStar, dist_euclidean2]
  have hsep : protoSep θStar = 40 := by
    refine le_antisymm ((protoSep_le θStar (by decide : (0 : Fin 2) ≠ 1)).trans_eq hd_centers)
      ((le_protoSep_iff _ _).mpr fun j l hne ↦ ?_)
    fin_cases j <;> fin_cases l <;> first | exact absurd rfl hne | simp [θStar, dist_euclidean2]
  have hγ : geomMargin x cStar θStar = 36 := by rw [geomMargin_def, hsep, hDeff]; norm_num
  have hfin2 : ∀ k : Fin 2, k = 0 ∨ k = 1 := fun k ↦ by fin_cases k <;> simp
  have hη_eq : ∀ d : ℝ, |d| = 1 / 8 →
      protoDisp ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![40 + d, 0]] θStar = 1 / 8 := by
    intro d hd
    set θ := ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![40 + d, 0]]
    have hatt : ∀ j : Fin 2, dist (θ j) (θStar j) ≤ 1 / 8 := by
      intro j
      fin_cases j <;> simp [θ, θStar, dist_euclidean2, Real.sqrt_sq_eq_abs, hd]
    refine le_antisymm (protoDisp_le_of_perm θ θStar 1 hatt) ?_
    obtain ⟨π, hπ⟩ := exists_perm_protoDisp θ θStar
    have hd1 := hπ 1
    rcases hfin2 (π 1) with h0 | h0 <;> rw [h0] at hd1
    · have hge : (40 : ℝ) ≤ dist (θ 0) (θStar 1) := by
        simp only [θ, θStar, Matrix.cons_val_zero, Matrix.cons_val_one, dist_euclidean2]
        exact Real.le_sqrt_of_sq_le (by norm_num)
      linarith
    · have heq : dist (θ 1) (θStar 1) = 1 / 8 := by
        simp [θ, θStar, dist_euclidean2, Real.sqrt_sq_eq_abs, hd]
      linarith
  have hη₁ : protoDisp θHat₁ θStar = 1 / 8 := hη_eq (1 / 8) (by norm_num)
  have hη₂ : protoDisp θHat₂ θStar = 1 / 8 := hη_eq (-1 / 8) (by norm_num)
  have hobj_star : clusteringObj x g cStar θStar = 12 := by
    rw [clusteringObj_eq_sum, Fin.sum_univ_eight]
    simp only [g, hd_star]; norm_num
  have hopt : optObj (Fin 2) x g Set.univ = 12 := by
    refine le_antisymm ((optObj_le x hg cStar fun _ ↦ Set.mem_univ _).trans_eq hobj_star) ?_
    rw [optObj_def]
    refine le_csInf ⟨12, cStar, θStar, fun _ ↦ Set.mem_univ _, hobj_star.symm⟩ ?_
    rintro _ ⟨c, θ, _, rfl⟩
    rw [clusteringObj_eq_sum]
    have htri : ∀ i j : Fin 8, c i = c j →
        dist (x i) (x j) ≤ dist (x i) (θ (c i)) + dist (x j) (θ (c j)) := fun i j hij ↦ by
      rw [← hij, dist_comm (x j) (θ (c i))]; exact dist_triangle _ _ _
    have hcross : ∀ a b : Fin 8, a.val < 4 → 4 ≤ b.val → (36 : ℝ) ≤ dist (x a) (x b) := by
      intro a b ha hb
      have hda : dist (x a) (θStar 0) ≤ 2 := by
        have hc0 : cStar a = 0 := by fin_cases a <;> first | decide | exact absurd ha (by decide)
        have hda' := hd_star a
        rw [hc0] at hda'
        rw [hda']; split_ifs <;> norm_num
      have hdb : dist (x b) (θStar 1) ≤ 2 := by
        have hc1 : cStar b = 1 := by fin_cases b <;> first | decide | exact absurd hb (by decide)
        have hdb' := hd_star b
        rw [hc1] at hdb'
        rw [hdb']; split_ifs <;> norm_num
      have ht := (dist_triangle (θStar 0) (x a) (θStar 1)).trans
        (add_le_add le_rfl (dist_triangle (x a) (x b) (θStar 1)))
      rw [dist_comm (θStar 0) (x a)] at ht
      linarith
    by_cases hcross_ex : ∃ a b : Fin 8, a.val < 4 ∧ 4 ≤ b.val ∧ c a = c b
    · obtain ⟨a, b, ha, hb, hab⟩ := hcross_ex
      have hne : a ≠ b := Fin.ne_of_val_ne (by omega)
      have hsub : dist (x a) (θ (c a)) + dist (x b) (θ (c b)) ≤
          ∑ i : Fin 8, g (dist (x i) (θ (c i))) := by
        have hle := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ ({a, b} : Finset (Fin 8)))
          (fun i _ _ ↦ show 0 ≤ g (dist (x i) (θ (c i))) from dist_nonneg)
        rwa [Finset.sum_pair hne] at hle
      linarith [htri a b hab, hcross a b ha hb]
    · push Not at hcross_ex
      have hsame_lo : ∀ a : Fin 8, a.val < 4 → c a = c 0 := fun a ha ↦ by
        have ha4 := hcross_ex a 4 ha (by decide)
        have h04 := hcross_ex 0 4 (by decide) (by decide)
        rcases hfin2 (c a) with h1 | h1 <;> rcases hfin2 (c 0) with h2 | h2 <;>
          rcases hfin2 (c 4) with h4 | h4 <;> simp_all
      have hsame_hi : ∀ b : Fin 8, 4 ≤ b.val → c b = c 4 := fun b hb ↦ by
        have h0b := hcross_ex 0 b (by decide) hb
        have h04 := hcross_ex 0 4 (by decide) (by decide)
        rcases hfin2 (c b) with h1 | h1 <;> rcases hfin2 (c 4) with h2 | h2 <;>
          rcases hfin2 (c 0) with h0 | h0 <;> simp_all
      have hd01 : dist (x 0) (x 1) = 2 := by simp [x, p0, p1, dist_euclidean2]; norm_num [hsqrt4]
      have hd23 : dist (x 2) (x 3) = 4 := by simp [x, p2, p3, dist_euclidean2]; norm_num
      have hd45 : dist (x 4) (x 5) = 2 := by simp [x, p4, p5, dist_euclidean2]; norm_num [hsqrt4]
      have hsqrt16 : Real.sqrt 16 = 4 := by
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hd67 : dist (x 6) (x 7) = 4 := by
        simp [x, p6, p7, dist_euclidean2]; norm_num [hsqrt16]
      rw [Fin.sum_univ_eight]
      linarith [htri 0 1 (hsame_lo 1 (by decide)).symm,
        htri 2 3 ((hsame_lo 2 (by decide)).trans (hsame_lo 3 (by decide)).symm),
        htri 4 5 (hsame_hi 5 (by decide)).symm,
        htri 6 7 ((hsame_hi 6 (by decide)).trans (hsame_hi 7 (by decide)).symm)]
  have hη₁_att : ∀ j : Fin 2, dist (θHat₁ j) (θStar j) ≤ 1 / 8 := fun j ↦ by
    fin_cases j
    · simp [θHat₁, θStar]
    · simp [θHat₁, θStar, dist_euclidean2]
  have hsqrt64 : Real.sqrt 64 = 8 := by
    rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hη₂_att : ∀ j : Fin 2, dist (θHat₂ j) (θStar j) ≤ 1 / 8 := fun j ↦ by
    fin_cases j
    · simp [θHat₂, θStar]
    · simp [θHat₂, θStar, dist_euclidean2]; norm_num [hsqrt64]
  have hobj_hat1 : clusteringObj x g cStar θHat₁ ≤ (1 + 97 / 32) * 12 := by
    rw [clusteringObj_eq_sum]
    have hle : ∑ i : Fin 8, g (dist (x i) (θHat₁ (cStar i))) ≤
        ∑ i : Fin 8, (dist (x i) (θStar (cStar i)) + 1 / 8) := Finset.sum_le_sum fun i _ ↦
      (dist_triangle (x i) (θStar (cStar i)) (θHat₁ (cStar i))).trans
        (add_le_add_right (by rw [dist_comm]; exact hη₁_att (cStar i)) _)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hle
    have hsum_star : ∑ i : Fin 8, dist (x i) (θStar (cStar i)) = 12 := by
      simpa only [clusteringObj_eq_sum, g] using hobj_star
    linarith
  have hobj_hat2 : clusteringObj x g cHat₂ θHat₂ ≤ (1 + 97 / 32) * 12 := by
    rw [clusteringObj_eq_sum, Fin.sum_univ_eight]
    simp only [g]
    have h0 : dist (x 0) (θHat₂ (cHat₂ 0)) = 1 := by simp [x, p0, cHat₂, θHat₂, dist_euclidean2]
    have h1 : dist (x 1) (θHat₂ (cHat₂ 1)) = 1 := by simp [x, p1, cHat₂, θHat₂, dist_euclidean2]
    have h2 : dist (x 2) (θHat₂ (cHat₂ 2)) = 38 - 1 / 8 := by
      have h2_val : dist (x 2) (θHat₂ (cHat₂ 2)) =
          Real.sqrt ((2 - (40 + (-1 / 8 : ℝ))) ^ 2) := by
        simp [x, p2, cHat₂, θHat₂, dist_euclidean2]
      rw [h2_val, show (2 - (40 + (-1 / 8 : ℝ))) ^ 2 = (303 / 8 : ℝ) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
      norm_num
    have h3 : dist (x 3) (θHat₂ (cHat₂ 3)) = 2 := by simp [x, p3, cHat₂, θHat₂, dist_euclidean2]
    have htri4 : ∀ i : Fin 8, dist (x i) (θHat₂ 1) ≤ dist (x i) (θStar 1) + 1 / 8 := fun i ↦
      (dist_triangle (x i) (θStar 1) (θHat₂ 1)).trans
        (add_le_add_right (by rw [dist_comm]; exact hη₂_att 1) _)
    have h4 : dist (x 4) (θHat₂ (cHat₂ 4)) ≤ 1 + 1 / 8 := by
      have hds : dist (x 4) (θStar 1) = 1 := by
        simpa [show cStar 4 = 1 from rfl] using hd_star 4
      rw [show cHat₂ 4 = 1 from rfl]; linarith [htri4 4]
    have h5 : dist (x 5) (θHat₂ (cHat₂ 5)) ≤ 1 + 1 / 8 := by
      have hds : dist (x 5) (θStar 1) = 1 := by
        simpa [show cStar 5 = 1 from rfl] using hd_star 5
      rw [show cHat₂ 5 = 1 from rfl]; linarith [htri4 5]
    have h6 : dist (x 6) (θHat₂ (cHat₂ 6)) ≤ 2 + 1 / 8 := by
      have hds : dist (x 6) (θStar 1) = 2 := by
        simpa [show cStar 6 = 1 from rfl] using hd_star 6
      rw [show cHat₂ 6 = 1 from rfl]; linarith [htri4 6]
    have h7 : dist (x 7) (θHat₂ (cHat₂ 7)) ≤ 2 + 1 / 8 := by
      have hds : dist (x 7) (θStar 1) = 2 := by
        simpa [show cStar 7 = 1 from rfl] using hd_star 7
      rw [show cHat₂ 7 = 1 from rfl]; linarith [htri4 7]
    linarith
  have hham_pos : 0 < hammingDist cStar cHat₂ := by
    by_contra hle
    push Not at hle
    obtain ⟨π, hπ⟩ := (hammingDist_eq_zero_iff cStar cHat₂).mp
      (le_antisymm hle (hammingDist_nonneg cStar cHat₂))
    have hcard0 : (clusterFiber cStar 0).card = (clusterFiber cHat₂ (π.symm 0)).card := by
      congr 1; ext i
      simp only [mem_clusterFiber_iff, hπ, Function.comp_apply]
      exact (Equiv.eq_symm_apply π).symm
    have h0 : (clusterFiber cStar 0).card = 4 := by decide
    have h1 : (clusterFiber cHat₂ 0).card = 3 := by decide
    have h2 : (clusterFiber cHat₂ 1).card = 5 := by decide
    rcases hfin2 (π.symm 0) with hs | hs <;> rw [hs] at hcard0 <;> omega
  have hΔ_core : uniformIncrement g (geomMargin x cStar θStar - protoDisp θHat₂ θStar + 2 * 1)
      (effRadius x cStar θStar - 1) = 303 / 8 := by
    rw [hγ, hη₂, hDeff]; dsimp only [g]; rw [uniformIncrement_id (by norm_num) (by norm_num)]
    norm_num
  have hΔ_tube : uniformIncrement g
      (geomMargin x cStar θStar - max (protoDisp θHat₁ θStar) (protoDisp θHat₂ θStar))
      (effRadius x cStar θStar) = 287 / 8 := by
    rw [hγ, hη₁, hη₂, hDeff]; dsimp only [g]; rw [uniformIncrement_id (by norm_num) (by norm_num)]
    norm_num
  have hvor : IsGenVoronoiAssignment (fun a b ↦ g (dist a b)) θHat₁ x cStar := by
    have h := (small_disp_voronoi_optimal (x := x) (g := g) (cStar := cStar) (θHat := θHat₁)
      (θStar := θStar) (π := (1 : Equiv.Perm (Fin 2))) hg (fun j ↦ by
        rw [Equiv.Perm.coe_one, id_eq, hη₁]; exact hη₁_att j) (by rw [hγ, hη₁]; norm_num)).1
    simpa only [Equiv.Perm.coe_one, Function.id_comp] using h
  have hcore_lt :
      (optObj (Fin 2) x g Set.univ / ((Fintype.card (Fin 8) : ℝ) *
          uniformIncrement g (geomMargin x cStar θStar - protoDisp θHat₂ θStar + 2 * 1)
            (effRadius x cStar θStar - 1))) * (97 / 32 + 0) +
        (((1 : ℝ≥0) : ℝ) * protoDisp θHat₂ θStar) /
          uniformIncrement g (geomMargin x cStar θStar - protoDisp θHat₂ θStar + 2 * 1)
            (effRadius x cStar θStar - 1) < 1 / (Fintype.card (Fin 8) : ℝ) := by
    rw [hopt, hΔ_core, hη₂, Fintype.card_fin]; norm_num
  have hcore_stab := core_local_stability (x := x) (g := g) (L_g := 1) (Θ := Set.univ)
    (cHat := cHat₂) (cStar := cStar) (θHat := θHat₂) (θStar := θStar) (s := 1) (δ := 97 / 32)
    (δApprox := 0) (π := 1) hg hLip
    (fun j ↦ by rw [Equiv.Perm.coe_one, id_eq, hη₂]; exact hη₂_att j)
    (by rw [hγ, hη₂]; norm_num) zero_le_one (by rw [hΔ_core]; norm_num) (fun _ ↦ Set.mem_univ _)
    le_rfl (by rw [hopt]; exact hobj_hat2) (by rw [hobj_star, hopt]; norm_num)
  have hzero_core := (zero_error_core_of_lt_inv_card (hcore_stab.trans_lt hcore_lt)).1
  have htube_lt :
      4 * condNumber g (geomMargin x cStar θStar) (effRadius x cStar θStar) * (97 / 32 + 0) +
        (((1 : ℝ≥0) : ℝ) * (protoDisp θHat₁ θStar + protoDisp θHat₂ θStar)) /
          uniformIncrement g
            (geomMargin x cStar θStar - max (protoDisp θHat₁ θStar) (protoDisp θHat₂ θStar))
            (effRadius x cStar θStar) < 1 := by
    rw [hΔ_tube]
    dsimp only [g]
    rw [condNumber_id (by rw [hγ]; norm_num) (by rw [hDeff]; norm_num), hγ, hDeff, hη₁, hη₂]
    norm_num
  have htube := (hamming_tube (x := x) (g := g) (L_g := 1) (Θ := Set.univ)
    (cHat₁ := cStar) (cHat₂ := cHat₂) (cStar := cStar) (θHat₁ := θHat₁) (θHat₂ := θHat₂)
    (θStar := θStar) (δ := 97 / 32) (δApprox := 0) hg hLip (by rw [hγ, hη₁, hη₂]; norm_num)
    (by rw [hΔ_tube]; norm_num) (fun _ ↦ Set.mem_univ _) (by norm_num) le_rfl
    (by rw [hopt]; exact hobj_hat1) (by rw [hopt]; exact hobj_hat2)
    (by rw [hobj_star, hopt]; norm_num)).trans_lt htube_lt
  refine ⟨hinj, hnoncol, zero_lt_one, hcore_ne, hbelt_ne, by linarith, by linarith,
    by linarith, by linarith, by rw [hγ, hη₁]; norm_num, by rw [hγ, hη₂]; norm_num,
    by norm_num, le_rfl, hham_pos, hg, hLip, by rw [hΔ_core]; norm_num,
    by rw [hΔ_tube]; norm_num, fun _ ↦ Set.mem_univ _,
    by rw [hopt]; exact hobj_hat1, by rw [hopt]; exact hobj_hat2,
    by rw [hobj_star, hopt]; norm_num, hvor, hcore_lt, hzero_core, htube_lt, htube⟩

end NonVacuity

end Papers.arxiv_2604_07744

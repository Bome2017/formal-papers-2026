module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiguang Yu, "Optimization Workshop Notes
   for Mathematical Programming with Equilibrium Constraints (MPECs): Verification of MPEC
   Hypotheses", arXiv:2604.20988, https://arxiv.org/abs/2604.20988. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_20988.Basic
public import PaperLib.Analysis.BrouwerDegree.Basic
public import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import TauCeti.AlgebraicTopology.Singular.LocalHomology.LocalIndex
import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
import TauCeti.Topology.Covering.Clopen
import TauCeti.Topology.Covering.Proper
import TauCeti.Topology.Homotopy.Covering

/-!
# Piecewise Smooth (`PC¹`) Calculus, Brouwer Degree Additivity, and Hadamard Homeomorphisms

This module develops four analytical pillars used in the implicit function and regularity theory
of Chapter 4 of the MPEC workshop notes under standard Lean axioms:

1. **Piecewise `C¹` (`PC¹`) calculus**: local Lipschitz continuity via finite-selection jump
   induction, existence of directional derivatives matching an active selection derivative via
   connectedness, Bouligand (`B`-)differentiability, first-order little-`o` approximation, and
   closure under composition.
2. **Proposition 4.2.2(d)**: on a finite-dimensional real normed space, a `B`-differentiable map
   is Fréchet differentiable at `z` if and only if its directional derivative `d ↦ dirDeriv G z d`
   is continuous and linear.
3. **Brouwer degree additivity over finite isolated zeros**: decomposition of
   `TauCeti.brouwerDegree f Ω p` as the finite sum of local ball degrees around isolated zeros.
4. **Hadamard global homeomorphism theorems**: global bijectivity and continuity of the inverse
   for proper local homeomorphisms on `EuclideanSpace ℝ (Fin m)` and on punctured
   `EuclideanSpace ℝ (Fin m)` for `3 ≤ m`.

## Main declarations

- `Papers.arxiv_2604_20988.IsPC1On.exists_lipschitzOnWith_closedBall`,
  `Papers.arxiv_2604_20988.IsPC1At.exists_lipschitzOnWith`,
  `Papers.arxiv_2604_20988.exists_hasDirDerivAt_of_pc1On`,
  `Papers.arxiv_2604_20988.IsPC1At.exists_hasDirDerivAt`,
  `Papers.arxiv_2604_20988.IsPC1At.isBDifferentiableAt`,
  `Papers.arxiv_2604_20988.IsBDifferentiableAt.isLittleO_dirDeriv`,
  `Papers.arxiv_2604_20988.IsPC1At.isLittleO_dirDeriv`: `PC¹` and `B`-differentiability
  calculus.
- `Papers.arxiv_2604_20988.hasFDerivAt_of_isBDifferentiableAt_linear`,
  `Papers.arxiv_2604_20988.differentiableAt_iff_linear_dirDeriv_of_isBDifferentiableAt`:
  equivalence between Fréchet differentiability and linearity of the `B`-derivative.
- `Papers.arxiv_2604_20988.brouwerDegree_eq_sum_ball_of_finite_zeros`: finite-zero additivity
  of Brouwer degree on Euclidean space.
- `Papers.arxiv_2604_20988.bijective_of_proper_isLocalHomeomorph_euclidean`,
  `Papers.arxiv_2604_20988.bijective_of_proper_isLocalHomeomorph_punctured_euclidean`,
  `Papers.arxiv_2604_20988.bijective_of_coercive_isLocalHomeomorph_punctured_euclidean`:
  Hadamard global homeomorphism theorems on Euclidean and punctured Euclidean spaces.

## Source correspondence

- `ch4.tex`: `PC¹` local Lipschitz, directional and
  `B`-differentiability, Proposition 4.2.2(d), Brouwer degree additivity, and Hadamard global
  homeomorphism theorems.

## Formalization Notes

None.
-/

public section

open Filter Set Metric
open scoped Topology BigOperators NNReal

namespace Papers.arxiv_2604_20988

/-! ### 1. Piecewise `C¹` (`PC¹`) Calculus -/

section PC1Calculus

variable {E F H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- The locus `{t ∈ s | f t = g t}` of agreement of two continuous-on functions on a closed set
`s` is closed. -/
private lemma isClosed_sep_eq_of_continuousOn {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] {s : Set X} {f g : X → Y}
    (hs : IsClosed s) (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    IsClosed {t ∈ s | f t = g t} := by
  have hcl : IsClosed {t : s | f t.1 = g t.1} := isClosed_eq hf.domRestrict hg.domRestrict
  have heq : {t ∈ s | f t = g t} = Subtype.val '' {t : s | f t.1 = g t.1} := by
    ext t
    exact ⟨fun ht ↦ ⟨⟨t, ht.1⟩, ht.2, rfl⟩, fun ⟨⟨_, ht1⟩, ht2, h⟩ ↦ h ▸ ⟨ht1, ht2⟩⟩
  rw [heq]
  exact hs.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed.mp hcl

omit [NormedSpace ℝ F] in
/-- Segment-jump induction bound: if a continuous map `G` agrees pointwise on a segment
`γ t = (1 - t) • a + t • b` (`t ∈ [s, 1]`) with a finite family of `K`-Lipschitz selections
indexed by `S`, then `dist (G (γ s)) (G (γ 1)) ≤ K * (1 - s) * dist a b`. -/
private lemma dist_segment_le_of_finite_selection {k : ℕ} {G : E → F} {sel : Fin k → E → F}
    {U : Set E} {K : ℝ≥0} {a b : E} (ha : a ∈ U) (hb : b ∈ U) (hU : Convex ℝ U)
    (hGc : ContinuousOn G U) (hsel_c : ∀ i, ContinuousOn (sel i) U)
    (hsel_lip : ∀ i, LipschitzOnWith K (sel i) U) :
    ∀ (n : ℕ) (S : Finset (Fin k)), S.card ≤ n →
      ∀ s ∈ Icc (0 : ℝ) 1,
        (∀ t ∈ Icc s 1, ∃ i ∈ S, G ((1 - t) • a + t • b) = sel i ((1 - t) • a + t • b)) →
        dist (G ((1 - s) • a + s • b)) (G ((1 - (1 : ℝ)) • a + (1 : ℝ) • b)) ≤
          (K : ℝ) * (1 - s) * dist a b := by
  let γ : ℝ → E := fun t ↦ (1 - t) • a + t • b
  have hγ_cont : Continuous γ := by fun_prop
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ U := fun t ht ↦
    hU ha hb (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hγ_dist : ∀ s t : ℝ, dist (γ s) (γ t) = |t - s| * dist a b := fun s t ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    have hsub : γ s - γ t = -(t - s) • (b - a) := by
      dsimp only [γ]
      module
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, norm_sub_rev]
  intro n
  induction n with
  | zero =>
    intro S hS s hs hcov
    have hSe : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hS)
    rcases hcov s ⟨le_rfl, hs.2⟩ with ⟨i, hi, _⟩
    simp [hSe] at hi
  | succ n ih =>
    intro S hS s hs hcov
    rcases hcov s ⟨le_rfl, hs.2⟩ with ⟨i₀, hi₀S, hi₀s⟩
    let A : Set ℝ := {t ∈ Icc s 1 | G (γ t) = sel i₀ (γ t)}
    have hsA : s ∈ A := ⟨⟨le_rfl, hs.2⟩, hi₀s⟩
    have hAne : A.Nonempty := ⟨s, hsA⟩
    have hAbdd : BddAbove A := ⟨1, fun _ ht ↦ ht.1.2⟩
    have hGγ : ContinuousOn (G ∘ γ) (Icc s 1) :=
      hGc.comp hγ_cont.continuousOn fun t ht ↦ hγ_mem t ⟨hs.1.trans ht.1, ht.2⟩
    have hselγ : ∀ i, ContinuousOn (sel i ∘ γ) (Icc s 1) := fun i ↦
      (hsel_c i).comp hγ_cont.continuousOn fun t ht ↦ hγ_mem t ⟨hs.1.trans ht.1, ht.2⟩
    have hA_closed : IsClosed A :=
      isClosed_sep_eq_of_continuousOn isClosed_Icc hGγ (hselγ i₀)
    set tStar : ℝ := sSup A
    have htStarA : tStar ∈ A := hA_closed.csSup_mem hAne hAbdd
    have htStar_le : s ≤ tStar := htStarA.1.1
    have htStar_le1 : tStar ≤ 1 := htStarA.1.2
    have hdist1 : dist (G (γ s)) (G (γ tStar)) ≤ (K : ℝ) * (tStar - s) * dist a b := by
      rw [hi₀s, htStarA.2]
      calc dist (sel i₀ (γ s)) (sel i₀ (γ tStar))
        _ ≤ (K : ℝ) * dist (γ s) (γ tStar) :=
            (hsel_lip i₀).dist_le_mul _ (hγ_mem s hs) _
              (hγ_mem tStar ⟨hs.1.trans htStar_le, htStar_le1⟩)
        _ = (K : ℝ) * (|tStar - s| * dist a b) := by rw [hγ_dist]
        _ = (K : ℝ) * (tStar - s) * dist a b := by
            rw [abs_of_nonneg (sub_nonneg.mpr htStar_le), mul_assoc]
    rcases eq_or_lt_of_le htStar_le1 with h1 | hlt
    · simpa [γ, h1] using hdist1
    · have hcov_erase : ∀ t ∈ Icc tStar 1, ∃ i ∈ S.erase i₀, G (γ t) = sel i (γ t) := by
        let C : Set ℝ := ⋃ i ∈ (S.erase i₀ : Set (Fin k)), {t ∈ Icc tStar 1 | G (γ t) = sel i (γ t)}
        have hC_closed : IsClosed C :=
          (S.erase i₀).finite_toSet.isClosed_biUnion fun i _ ↦
            isClosed_sep_eq_of_continuousOn isClosed_Icc
              (hGγ.mono (Icc_subset_Icc_left htStar_le))
              ((hselγ i).mono (Icc_subset_Icc_left htStar_le))
        have hIoc_sub : Ioc tStar 1 ⊆ C := by
          intro t ht
          rcases hcov t ⟨htStar_le.trans ht.1.le, ht.2⟩ with ⟨i, hiS, hi⟩
          have hine : i ≠ i₀ := by
            rintro rfl
            have htA : t ∈ A := ⟨⟨htStar_le.trans ht.1.le, ht.2⟩, hi⟩
            exact ht.1.not_ge (le_csSup hAbdd htA)
          exact mem_iUnion₂.mpr ⟨i, Finset.mem_erase.mpr ⟨hine, hiS⟩, ⟨ht.1.le, ht.2⟩, hi⟩
        have hIcc_sub : Icc tStar 1 ⊆ C := by
          rw [← closure_Ioc hlt.ne]
          exact closure_minimal hIoc_sub hC_closed
        intro t ht
        rcases mem_iUnion₂.mp (hIcc_sub ht) with ⟨i, hi, _, hEq⟩
        exact ⟨i, hi, hEq⟩
      have hcard : (S.erase i₀).card ≤ n := by
        have hlt_card : (S.erase i₀).card < S.card := Finset.card_erase_lt_of_mem hi₀S
        omega
      have hdist2 := ih (S.erase i₀) hcard tStar ⟨hs.1.trans htStar_le, htStar_le1⟩ hcov_erase
      calc dist (G (γ s)) (G (γ 1))
        _ ≤ dist (G (γ s)) (G (γ tStar)) + dist (G (γ tStar)) (G (γ 1)) := dist_triangle _ _ _
        _ ≤ (K : ℝ) * (tStar - s) * dist a b + (K : ℝ) * (1 - tStar) * dist a b :=
            add_le_add hdist1 hdist2
        _ = (K : ℝ) * (1 - s) * dist a b := by ring

/-- If `G` is `PC¹` on a neighborhood `U` of `z`, then there exist `r > 0` and `K : ℝ≥0` such
that `closedBall z r ⊆ U` and `G` is `K`-Lipschitz on `closedBall z r`. -/
theorem IsPC1On.exists_lipschitzOnWith_closedBall {G : E → F} {U : Set E} {z : E}
    (hG : IsPC1On G U) (hU : U ∈ 𝓝 z) :
    ∃ r > 0, closedBall z r ⊆ U ∧ ∃ K : ℝ≥0, LipschitzOnWith K G (closedBall z r) := by
  rcases hG with ⟨hGc, k, sel, hsel, hcov⟩
  have hlip_i : ∀ i : Fin k, ∃ K : ℝ≥0, ∃ t ∈ 𝓝 z, LipschitzOnWith K (sel i) t := fun i ↦
    ((hsel i z (mem_of_mem_nhds hU)).contDiffAt hU).exists_lipschitzOnWith
  choose K_i t_i ht_i hlip_sel using hlip_i
  have hmem : U ∩ ⋂ i : Fin k, t_i i ∈ 𝓝 z :=
    Filter.inter_mem hU (Filter.iInter_mem.mpr ht_i)
  rcases Metric.nhds_basis_closedBall.mem_iff.mp hmem with ⟨r, hr, hball⟩
  let K : ℝ≥0 := Finset.univ.sup K_i
  have hsubU : closedBall z r ⊆ U := hball.trans inter_subset_left
  refine ⟨r, hr, hsubU, K, ?_⟩
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro a ha b hb
  have hsel_lip : ∀ i : Fin k, LipschitzOnWith K (sel i) (closedBall z r) := fun i ↦
    ((hlip_sel i).mono (hball.trans (inter_subset_right.trans (iInter_subset t_i i)))).weaken
      (Finset.le_sup (f := K_i) (Finset.mem_univ i))
  have hbound := dist_segment_le_of_finite_selection ha hb (convex_closedBall z r)
    (hGc.mono hsubU) (fun i ↦ (hsel i).continuousOn.mono hsubU) hsel_lip
    k Finset.univ (by simp) 0 ⟨le_rfl, zero_le_one⟩ fun t ht ↦ by
      rcases hcov ((1 - t) • a + t • b)
        (hsubU (convex_closedBall z r ha hb (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)))
        with ⟨i, hi⟩
      exact ⟨i, Finset.mem_univ i, hi⟩
  simpa using hbound

/-- Every map that is `PC¹` at `z` is Lipschitz on some closed ball `closedBall z r` (`r > 0`). -/
theorem IsPC1At.exists_lipschitzOnWith_closedBall {G : E → F} {z : E} (hG : IsPC1At G z) :
    ∃ r > 0, ∃ K : ℝ≥0, LipschitzOnWith K G (closedBall z r) := by
  rcases hG with ⟨U, hUo, hzU, hGU⟩
  rcases hGU.exists_lipschitzOnWith_closedBall (hUo.mem_nhds hzU) with ⟨r, hr, _, K, hK⟩
  exact ⟨r, hr, K, hK⟩

/-- Every map that is `PC¹` at `z` is locally Lipschitz on a neighborhood of `z`. -/
theorem IsPC1At.exists_lipschitzOnWith {G : E → F} {z : E} (hG : IsPC1At G z) :
    ∃ U ∈ 𝓝 z, ∃ K : ℝ≥0, LipschitzOnWith K G U := by
  rcases hG.exists_lipschitzOnWith_closedBall with ⟨r, hr, K, hK⟩
  exact ⟨closedBall z r, closedBall_mem_nhds z hr, K, hK⟩

/-- If `G` is continuous on an open neighborhood `U` of `z` and covered pointwise on `U` by
finitely many `C¹` selections `sel : Fin k → E → F`, then for every direction `d : E` there
exists an active selection `i : Fin k` (`G z = sel i z`) whose directional derivative
`fderiv ℝ (sel i) z d` is the one-sided directional derivative of `G` at `z` along `d`. -/
theorem exists_hasDirDerivAt_of_pc1On {k : ℕ} {G : E → F} {sel : Fin k → E → F} {U : Set E}
    {z : E} (hUo : IsOpen U) (hzU : z ∈ U) (hGc : ContinuousOn G U)
    (hsel : ∀ i, ContDiffOn ℝ 1 (sel i) U) (hcov : ∀ x ∈ U, ∃ i, G x = sel i x) (d : E) :
    ∃ i : Fin k, G z = sel i z ∧ HasDirDerivAt G (fderiv ℝ (sel i) z d) z d := by
  classical
  have hU : U ∈ 𝓝 z := hUo.mem_nhds hzU
  let Iact : Finset (Fin k) := Finset.univ.filter fun i ↦ G z = sel i z
  let v : Fin k → F := fun i ↦ fderiv ℝ (sel i) z d
  have hdir_sel : ∀ i : Fin k, HasDirDerivAt (sel i) (v i) z d := fun i ↦
    HasFDerivAt.hasDirDerivAt
      (((hsel i z hzU).contDiffAt hU).differentiableAt one_ne_zero).hasFDerivAt d
  have hray : Tendsto (fun t : ℝ ↦ z + t • d) (𝓝[>] 0) (𝓝 z) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    simpa using tendsto_const_nhds.add
      ((tendsto_id : Tendsto (fun t : ℝ ↦ t) (𝓝 0) (𝓝 0)).smul_const d)
  have hev_U : ∀ᶠ t : ℝ in 𝓝[>] 0, z + t • d ∈ U := hray.eventually hU
  have hev_inact : ∀ i : Fin k, i ∉ Iact →
      ∀ᶠ t : ℝ in 𝓝[>] 0, G (z + t • d) ≠ sel i (z + t • d) := by
    intro i hi
    have hne : G z ≠ sel i z := by
      simpa [Iact] using hi
    have hGc_at : ContinuousAt G z := hGc.continuousAt hU
    have hsc_at : ContinuousAt (sel i) z := (hsel i).continuousOn.continuousAt hU
    exact ((hGc_at.tendsto.comp hray).prodMk_nhds (hsc_at.tendsto.comp hray)).eventually
      (isClosed_diagonal.isOpen_compl.mem_nhds hne)
  have hev_sep : ∀ i ∈ Iact, ∀ j ∈ Iact, v i ≠ v j →
      ∀ᶠ t : ℝ in 𝓝[>] 0, sel i (z + t • d) ≠ sel j (z + t • d) := by
    intro i hi j hj hvne
    have hiz : G z = sel i z := (Finset.mem_filter.mp hi).2
    have hjz : G z = sel j z := (Finset.mem_filter.mp hj).2
    have hsub : Tendsto (fun t : ℝ ↦ t⁻¹ • (sel i (z + t • d) - sel j (z + t • d)))
        (𝓝[>] 0) (𝓝 (v i - v j)) := by
      refine ((hdir_sel i).sub (hdir_sel j)).congr fun t ↦ ?_
      rw [← smul_sub, ← hiz, ← hjz, sub_sub_sub_cancel_right]
    filter_upwards [hsub.eventually_ne (sub_ne_zero.mpr hvne), self_mem_nhdsWithin] with
      t ht (_ : 0 < t) heq
    apply ht
    rw [heq, sub_self, smul_zero]
  have hev_all : ∀ᶠ t : ℝ in 𝓝[>] 0,
      z + t • d ∈ U ∧
      (∀ i : Fin k, i ∉ Iact → G (z + t • d) ≠ sel i (z + t • d)) ∧
      (∀ (i j : Fin k), i ∈ Iact → j ∈ Iact → v i ≠ v j →
        sel i (z + t • d) ≠ sel j (z + t • d)) := by
    refine hev_U.and ?_
    refine (Filter.eventually_all.mpr fun i ↦ ?_).and ?_
    · by_cases hi : i ∈ Iact
      · exact Eventually.of_forall fun _ h ↦ (h hi).elim
      · filter_upwards [hev_inact i hi] with t ht _ using ht
    · refine Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr fun j ↦ ?_
      by_cases hij : i ∈ Iact ∧ j ∈ Iact ∧ v i ≠ v j
      · filter_upwards [hev_sep i hij.1 j hij.2.1 hij.2.2] with t ht _ _ _ using ht
      · exact Eventually.of_forall fun _ hi hj hv ↦ (hij ⟨hi, hj, hv⟩).elim
  rcases mem_nhdsGT_iff_exists_Ioo_subset.mp hev_all with ⟨ε, hε, hε_prop⟩
  let W : Finset F := Iact.image v
  let C : F → Set ℝ := fun w ↦
    {t ∈ Ioo 0 ε | ∃ i ∈ Iact, v i = w ∧ G (z + t • d) = sel i (z + t • d)}
  have hcov_Ioo : ∀ t ∈ Ioo 0 ε, ∃ w ∈ W, t ∈ C w := by
    intro t ht
    rcases hcov (z + t • d) (hε_prop ht).1 with ⟨i, hi⟩
    have hiact : i ∈ Iact := by
      by_contra hni
      exact (hε_prop ht).2.1 i hni hi
    exact ⟨v i, Finset.mem_image_of_mem v hiact, ht, i, hiact, rfl, hi⟩
  have hdisj : ∀ w₁ w₂, w₁ ≠ w₂ → Disjoint (C w₁) (C w₂) := by
    intro w₁ w₂ hne
    rw [Set.disjoint_left]
    rintro t ⟨ht, i, hi, rfl, hGi⟩ ⟨_, j, hj, rfl, hGj⟩
    exact (hε_prop ht).2.2 i j hi hj hne (hGi.symm.trans hGj)
  have hray_cont : Continuous (fun t : Ioo 0 ε ↦ z + (t : ℝ) • d) := by fun_prop
  have hC_closed : ∀ w : F, IsClosed {t : Ioo 0 ε | t.1 ∈ C w} := by
    intro w
    have hG_Ioo : Continuous (fun t : Ioo 0 ε ↦ G (z + (t : ℝ) • d)) :=
      hGc.comp_continuous hray_cont fun t ↦ (hε_prop t.2).1
    have hEq : {t : Ioo 0 ε | t.1 ∈ C w} =
        ⋃ i ∈ ((Iact.filter (fun i ↦ v i = w) : Finset (Fin k)) : Set (Fin k)),
          {t : Ioo 0 ε | G (z + (t : ℝ) • d) = sel i (z + (t : ℝ) • d)} := by
      ext t
      simp only [mem_ofPred_eq, mem_iUnion, Finset.mem_coe, Finset.mem_filter, C]
      exact ⟨fun ⟨_, i, hi, hv, hG⟩ ↦ ⟨i, ⟨hi, hv⟩, hG⟩,
        fun ⟨i, ⟨hi, hv⟩, hG⟩ ↦ ⟨t.2, i, hi, hv, hG⟩⟩
    rw [hEq]
    refine (Iact.filter (fun i ↦ v i = w)).finite_toSet.isClosed_biUnion fun i _ ↦ ?_
    have hs_Ioo : Continuous (fun t : Ioo 0 ε ↦ sel i (z + (t : ℝ) • d)) :=
      (hsel i).continuousOn.comp_continuous hray_cont fun t ↦ (hε_prop t.2).1
    exact isClosed_eq hG_Ioo hs_Ioo
  have hhalf : ε / 2 ∈ Ioo 0 ε := ⟨half_pos hε, half_lt_self hε⟩
  rcases hcov_Ioo (ε / 2) hhalf with ⟨w₀, hw₀W, hw₀_half⟩
  have hAll : ∀ t ∈ Ioo 0 ε, t ∈ C w₀ := by
    let A : Set (Ioo 0 ε) := {t | t.1 ∈ C w₀}
    let B : Set (Ioo 0 ε) := ⋃ w ∈ ((W.erase w₀ : Finset F) : Set F), {t : Ioo 0 ε | t.1 ∈ C w}
    have hA_cl : IsClosed A := hC_closed w₀
    have hB_cl : IsClosed B := (W.erase w₀).finite_toSet.isClosed_biUnion fun w _ ↦ hC_closed w
    have hAB_univ : A ∪ B = Set.univ := by
      ext t
      simp only [mem_union, mem_univ, iff_true, A, B, mem_ofPred_eq, mem_iUnion,
        Finset.mem_coe, Finset.mem_erase]
      rcases hcov_Ioo t.1 t.2 with ⟨w, hwW, htw⟩
      by_cases hw : w = w₀
      · left; rwa [← hw]
      · right; exact ⟨w, ⟨hw, hwW⟩, htw⟩
    have hAB_disj : Disjoint A B := by
      rw [Set.disjoint_left]
      intro t htA htB
      rcases mem_iUnion₂.mp htB with ⟨w, hw, htw⟩
      exact Set.disjoint_left.mp (hdisj w₀ w (Finset.mem_erase.mp hw).1.symm) htA htw
    have hAne : A.Nonempty := ⟨⟨ε / 2, hhalf⟩, hw₀_half⟩
    have hA_open : IsOpen A := by
      have hAc : Aᶜ = B := by
        ext t
        constructor
        · intro ht
          have := hAB_univ.symm ▸ mem_univ t
          exact this.resolve_left ht
        · intro htB htA
          exact Set.disjoint_left.mp hAB_disj htA htB
      rw [← isClosed_compl_iff, hAc]
      exact hB_cl
    have : PreconnectedSpace (Ioo 0 ε) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
    have hA_eq : A = Set.univ := IsClopen.eq_univ ⟨hA_cl, hA_open⟩ hAne
    intro t ht
    have : (⟨t, ht⟩ : Ioo 0 ε) ∈ A := hA_eq.symm ▸ mem_univ _
    exact this
  rcases Finset.mem_image.mp hw₀W with ⟨i₀, hi₀act, hi₀v⟩
  refine ⟨i₀, (Finset.mem_filter.mp hi₀act).2, ?_⟩
  change HasDirDerivAt G (v i₀) z d
  rw [hi₀v, hasDirDerivAt_def, Metric.tendsto_nhds]
  intro δ hδ
  have hev_fin : ∀ᶠ t : ℝ in 𝓝[>] 0,
      ∀ i ∈ Iact, v i = w₀ →
        dist (t⁻¹ • (sel i (z + t • d) - sel i z)) w₀ < δ := by
    refine Filter.eventually_all.mpr fun i ↦ ?_
    by_cases hi : i ∈ Iact ∧ v i = w₀
    · have hlim := Metric.tendsto_nhds.mp (hdir_sel i) δ hδ
      rw [hi.2] at hlim
      filter_upwards [hlim] with t ht _ _ using ht
    · exact Eventually.of_forall fun _ h1 h2 ↦ (hi ⟨h1, h2⟩).elim
  filter_upwards [Ioo_mem_nhdsGT hε, hev_fin] with t htIoo hfin
  rcases hAll t htIoo with ⟨_, i, hiact, hvi, hGi⟩
  have hiz : G z = sel i z := (Finset.mem_filter.mp hiact).2
  rw [hGi, hiz]
  exact hfin i hiact hvi

/-- Every map that is `PC¹` at `z` admits a directional derivative in every direction `d`. -/
theorem IsPC1At.exists_hasDirDerivAt {G : E → F} {z : E} (hG : IsPC1At G z) (d : E) :
    ∃ g' : F, HasDirDerivAt G g' z d := by
  rcases hG with ⟨U, hUo, hzU, hGc, k, sel, hsel, hcov⟩
  rcases exists_hasDirDerivAt_of_pc1On hUo hzU hGc hsel hcov d with ⟨i, _, hdir⟩
  exact ⟨fderiv ℝ (sel i) z d, hdir⟩

/-- Every map that is `PC¹` at `z` is Bouligand (`B`-)differentiable at `z`. -/
theorem IsPC1At.isBDifferentiableAt {G : E → F} {z : E} (hG : IsPC1At G z) :
    IsBDifferentiableAt G z :=
  ⟨hG.exists_lipschitzOnWith, hG.exists_hasDirDerivAt⟩

/-- For a `B`-differentiable map `G` at `z`, the directional derivative `d ↦ dirDeriv G z d` is
positively homogeneous: `dirDeriv G z (c • d) = c • dirDeriv G z d` for all `0 ≤ c`. -/
theorem IsBDifferentiableAt.dirDeriv_smul {G : E → F} {z : E} (hG : IsBDifferentiableAt G z)
    {c : ℝ} (hc : 0 ≤ c) (d : E) :
    dirDeriv G z (c • d) = c • dirDeriv G z d := by
  rcases hc.eq_or_lt with rfl | hpos
  · simp [(hasDirDerivAt_zero_dir G z).eq_dirDeriv]
  · rcases hG.2 d with ⟨g', hg'⟩
    rw [hg'.eq_dirDeriv, (hg'.smul_dir hpos).eq_dirDeriv]

/-- For a `B`-differentiable map `G` at `z`, the directional derivative `dirDeriv G z` is
globally Lipschitz on `E`. -/
theorem IsBDifferentiableAt.lipschitzWith_dirDeriv {G : E → F} {z : E}
    (hG : IsBDifferentiableAt G z) :
    ∃ K : ℝ≥0, LipschitzWith K (dirDeriv G z) := by
  rcases hG with ⟨⟨U, hU, K, hLip⟩, hdir⟩
  refine ⟨K, LipschitzWith.of_dist_le_mul fun d₁ d₂ ↦ ?_⟩
  rcases hdir d₁ with ⟨g₁, hg₁⟩
  rcases hdir d₂ with ⟨g₂, hg₂⟩
  rw [hg₁.eq_dirDeriv, hg₂.eq_dirDeriv]
  have hray : ∀ d : E, Tendsto (fun t : ℝ ↦ z + t • d) (𝓝[>] 0) (𝓝 z) := fun d ↦ by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    simpa using tendsto_const_nhds.add
      ((tendsto_id : Tendsto (fun t : ℝ ↦ t) (𝓝 0) (𝓝 0)).smul_const d)
  have hlim : Tendsto (fun t : ℝ ↦
      dist (t⁻¹ • (G (z + t • d₁) - G z)) (t⁻¹ • (G (z + t • d₂) - G z)))
      (𝓝[>] 0) (𝓝 (dist g₁ g₂)) :=
    hg₁.dist hg₂
  refine le_of_tendsto hlim ?_
  filter_upwards [(hray d₁).eventually hU, (hray d₂).eventually hU, self_mem_nhdsWithin] with
    t ht₁ ht₂ (htpos : 0 < t)
  rw [dist_eq_norm, ← smul_sub, sub_sub_sub_cancel_right, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr htpos.le), ← dist_eq_norm]
  have hlip := hLip.dist_le_mul _ ht₁ _ ht₂
  have hdistx : dist (z + t • d₁) (z + t • d₂) = t * dist d₁ d₂ := by
    rw [dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub, norm_smul,
      Real.norm_of_nonneg htpos.le]
  rw [hdistx] at hlip
  calc t⁻¹ * dist (G (z + t • d₁)) (G (z + t • d₂))
    _ ≤ t⁻¹ * ((K : ℝ) * (t * dist d₁ d₂)) :=
        mul_le_mul_of_nonneg_left hlip (inv_nonneg.mpr htpos.le)
    _ = (K : ℝ) * dist d₁ d₂ := by field_simp [htpos.ne']

/-- The directional derivative of a `B`-differentiable map is continuous in the direction. -/
theorem IsBDifferentiableAt.continuous_dirDeriv {G : E → F} {z : E}
    (hG : IsBDifferentiableAt G z) :
    Continuous (dirDeriv G z) := by
  rcases hG.lipschitzWith_dirDeriv with ⟨_, hK⟩
  exact hK.continuous

/-- On a finite-dimensional real normed space, every `B`-differentiable map satisfies the
first-order Bouligand expansion `G (z + h) - G z - dirDeriv G z h = o(‖h‖)` as `h → 0`. -/
theorem IsBDifferentiableAt.isLittleO_dirDeriv [FiniteDimensional ℝ E] {G : E → F} {z : E}
    (hG : IsBDifferentiableAt G z) :
    (fun h ↦ G (z + h) - G z - dirDeriv G z h) =o[𝓝 (0 : E)] id := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  by_contra hnot
  have hfreq : ∃ᶠ h in 𝓝 (0 : E), c * ‖h‖ < ‖G (z + h) - G z - dirDeriv G z h‖ := by
    have hnot' : ∃ᶠ h in 𝓝 (0 : E), ¬‖G (z + h) - G z - dirDeriv G z h‖ ≤ c * ‖h‖ :=
      Filter.not_eventually.mp hnot
    exact hnot'.mono fun h hh ↦ lt_of_not_ge hh
  have hseq : ∀ n : ℕ, ∃ h : E, ‖h‖ < (1 : ℝ) / (n + 1 : ℝ) ∧
      c * ‖h‖ < ‖G (z + h) - G z - dirDeriv G z h‖ := by
    intro n
    have hball : Metric.ball (0 : E) ((1 : ℝ) / (n + 1 : ℝ)) ∈ 𝓝 (0 : E) :=
      Metric.ball_mem_nhds 0 (by positivity)
    rcases (hfreq.and_eventually hball).exists with ⟨h, hgt, hmem⟩
    exact ⟨h, by simpa [Metric.mem_ball, dist_zero_right] using hmem, hgt⟩
  choose h hh_norm hh_gt using hseq
  have hh_ne : ∀ n, h n ≠ 0 := by
    intro n h0
    have hgt := hh_gt n
    simp only [h0, add_zero, sub_self, (hasDirDerivAt_zero_dir G z).eq_dirDeriv,
      norm_zero, mul_zero] at hgt
    exact lt_irrefl (0 : ℝ) hgt
  let t : ℕ → ℝ := fun n ↦ ‖h n‖
  let u : ℕ → E := fun n ↦ (t n)⁻¹ • h n
  have ht_pos : ∀ n, 0 < t n := fun n ↦ norm_pos_iff.mpr (hh_ne n)
  have hu_sphere : ∀ n, u n ∈ sphere (0 : E) 1 := fun n ↦ by
    simp only [mem_sphere_zero_iff_norm, u, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (ht_pos n).le)]
    exact inv_mul_cancel₀ (ht_pos n).ne'
  rcases (isCompact_sphere (0 : E) 1).tendsto_subseq hu_sphere with ⟨d, _, φ, hφ_mono, hu_lim⟩
  have ht_lim : Tendsto (t ∘ φ) atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ (ht_pos (φ n)).le) (fun n ↦ (hh_norm (φ n)).le) ?_
    exact (tendsto_one_div_add_atTop_nhds_zero_nat).comp hφ_mono.tendsto_atTop
  rcases hG.1 with ⟨U, hU, K, hLip⟩
  rcases hG.2 d with ⟨g', hg'⟩
  have hwithin : HasDirDerivWithinAt G Set.univ g' z d :=
    hg'.hasDirDerivWithinAt_of_lipschitzOn hU hLip
  have hquot_lim : Tendsto (fun n ↦ (t (φ n))⁻¹ • (G (z + t (φ n) • u (φ n)) - G z))
      atTop (𝓝 g') :=
    hwithin (t ∘ φ) (u ∘ φ) (fun n ↦ ht_pos (φ n)) ht_lim hu_lim (fun _ ↦ mem_univ _)
  have hdir_lim : Tendsto (fun n ↦ dirDeriv G z (u (φ n))) atTop (𝓝 g') := by
    rw [← hg'.eq_dirDeriv]
    exact hG.continuous_dirDeriv.continuousAt.tendsto.comp hu_lim
  have hdiff_lim : Tendsto (fun n ↦
      ‖(t (φ n))⁻¹ • (G (z + t (φ n) • u (φ n)) - G z) - dirDeriv G z (u (φ n))‖)
      atTop (𝓝 0) := by
    simpa [sub_self] using (hquot_lim.sub hdir_lim).norm
  have hge : ∀ n, c ≤
      ‖(t (φ n))⁻¹ • (G (z + t (φ n) • u (φ n)) - G z) - dirDeriv G z (u (φ n))‖ := by
    intro n
    have htn : 0 < t (φ n) := ht_pos (φ n)
    have htu : t (φ n) • u (φ n) = h (φ n) := smul_inv_smul₀ htn.ne' (h (φ n))
    have hhom : dirDeriv G z (h (φ n)) = t (φ n) • dirDeriv G z (u (φ n)) := by
      rw [← htu, hG.dirDeriv_smul htn.le]
    have hgt := hh_gt (φ n)
    have heq : (t (φ n))⁻¹ • (G (z + t (φ n) • u (φ n)) - G z) - dirDeriv G z (u (φ n)) =
        (t (φ n))⁻¹ • (G (z + h (φ n)) - G z - dirDeriv G z (h (φ n))) := by
      rw [htu, hhom, smul_sub (t (φ n))⁻¹ (G (z + h (φ n)) - G z), inv_smul_smul₀ htn.ne']
    rw [heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr htn.le)]
    exact le_of_lt ((lt_inv_mul_iff₀ htn).mpr (by simpa [mul_comm] using hgt))
  have hc_le : c ≤ 0 := ge_of_tendsto hdiff_lim (Eventually.of_forall hge)
  linarith

/-- On a finite-dimensional real normed space, every `PC¹` map satisfies the first-order
Bouligand expansion `G (z + h) - G z - dirDeriv G z h = o(‖h‖)` as `h → 0`. -/
theorem IsPC1At.isLittleO_dirDeriv [FiniteDimensional ℝ E] {G : E → F} {z : E}
    (hG : IsPC1At G z) :
    (fun h ↦ G (z + h) - G z - dirDeriv G z h) =o[𝓝 (0 : E)] id :=
  hG.isBDifferentiableAt.isLittleO_dirDeriv

/-- Monotonicity of `IsPC1On` under subset restriction. -/
theorem IsPC1On.mono {G : E → F} {U V : Set E} (hG : IsPC1On G U) (hVU : V ⊆ U) :
    IsPC1On G V := by
  rcases hG with ⟨hGc, k, sel, hsel, hcov⟩
  exact ⟨hGc.mono hVU, k, sel, fun i ↦ (hsel i).mono hVU, fun x hx ↦ hcov x (hVU hx)⟩

/-- Every `C¹` map on `U` is `PC¹` on `U`. -/
theorem ContDiffOn.isPC1On {G : E → F} {U : Set E} (hG : ContDiffOn ℝ 1 G U) :
    IsPC1On G U :=
  ⟨hG.continuousOn, 1, fun _ ↦ G, fun _ ↦ hG, fun _ _ ↦ ⟨0, rfl⟩⟩

/-- Every map that is `C¹` at `z` is `PC¹` at `z`. -/
theorem ContDiffAt.isPC1At {G : E → F} {z : E} (hG : ContDiffAt ℝ 1 G z) :
    IsPC1At G z := by
  rcases hG.contDiffOn le_rfl (by simp) with ⟨U, hU, hGU⟩
  rcases _root_.mem_nhds_iff.mp hU with ⟨V, hVU, hVo, hzV⟩
  exact ⟨V, hVo, hzV, ContDiffOn.isPC1On (hGU.mono hVU)⟩

/-- Composition of a `PC¹` map on `U` with a `C¹` map on `W` mapping into `U`. -/
theorem IsPC1On.comp_contDiffOn {G : F → H} {U : Set F} {K : E → F} {W : Set E}
    (hG : IsPC1On G U) (hK : ContDiffOn ℝ 1 K W) (hmaps : MapsTo K W U) :
    IsPC1On (G ∘ K) W := by
  rcases hG with ⟨hGc, k, sel, hsel, hcov⟩
  refine ⟨hGc.comp hK.continuousOn hmaps, k, fun i ↦ sel i ∘ K,
    fun i ↦ (hsel i).comp hK hmaps, fun x hx ↦ ?_⟩
  rcases hcov (K x) (hmaps hx) with ⟨i, hi⟩
  exact ⟨i, hi⟩

/-- Post-composition of a `PC¹` map on `U` with a globally `C¹` map. -/
theorem ContDiff.comp_isPC1On {A : F → H} {G : E → F} {U : Set E}
    (hA : ContDiff ℝ 1 A) (hG : IsPC1On G U) :
    IsPC1On (A ∘ G) U := by
  rcases hG with ⟨hGc, k, sel, hsel, hcov⟩
  refine ⟨hA.continuous.comp_continuousOn hGc, k, fun i ↦ A ∘ sel i,
    fun i ↦ hA.comp_contDiffOn (hsel i), fun x hx ↦ ?_⟩
  rcases hcov x hx with ⟨i, hi⟩
  exact ⟨i, congrArg A hi⟩

/-- Composition of a globally `PC¹` map with a `PC¹` map on `U`. -/
theorem IsPC1On.comp_univ {A : F → H} {G : E → F} {U : Set E}
    (hA : IsPC1On A Set.univ) (hG : IsPC1On G U) :
    IsPC1On (A ∘ G) U := by
  rcases hA with ⟨hAc, k₁, sel₁, hsel₁, hcov₁⟩
  rcases hG with ⟨hGc, k₂, sel₂, hsel₂, hcov₂⟩
  refine ⟨hAc.comp hGc (mapsTo_univ _ _), k₁ * k₂,
    fun p ↦ sel₁ (finProdFinEquiv.symm p).1 ∘ sel₂ (finProdFinEquiv.symm p).2,
    fun p ↦ (hsel₁ _).comp (hsel₂ _) (mapsTo_univ _ _), fun x hx ↦ ?_⟩
  rcases hcov₂ x hx with ⟨j, hj⟩
  rcases hcov₁ (G x) (mem_univ _) with ⟨i, hi⟩
  refine ⟨finProdFinEquiv (i, j), ?_⟩
  simp only [Function.comp_def, finProdFinEquiv.symm_apply_apply]
  exact hi.trans (congrArg (sel₁ i) hj)

/-- Local post-composition of a `PC¹` map at `z` with a `PC¹` map at `G z`. -/
theorem IsPC1At.comp {A : F → H} {G : E → F} {z : E}
    (hA : IsPC1At A (G z)) (hG : IsPC1At G z) :
    IsPC1At (A ∘ G) z := by
  classical
  rcases hA with ⟨V, hVo, hGzV, hAc, k₁, sel₁, hsel₁, hcov₁⟩
  rcases hG with ⟨U, hUo, hzU, hGc, k₂, sel₂, hsel₂, hcov₂⟩
  let Iact : Finset (Fin k₂) := Finset.univ.filter fun j ↦ G z = sel₂ j z
  have hU_mem : U ∈ 𝓝 z := hUo.mem_nhds hzU
  have hGc_at : ContinuousAt G z := hGc.continuousAt hU_mem
  have hV_pre : G ⁻¹' V ∈ 𝓝 z := hGc_at.preimage_mem_nhds (hVo.mem_nhds hGzV)
  have hsel_pre : ∀ j ∈ Iact, sel₂ j ⁻¹' V ∈ 𝓝 z := fun j hj ↦ by
    have hsc : ContinuousAt (sel₂ j) z := (hsel₂ j).continuousOn.continuousAt hU_mem
    have hmem : sel₂ j z ∈ V := (Finset.mem_filter.mp hj).2 ▸ hGzV
    exact hsc.preimage_mem_nhds (hVo.mem_nhds hmem)
  have hinact : ∀ j : Fin k₂, j ∉ Iact → ∀ᶠ x in 𝓝 z, G x ≠ sel₂ j x := fun j hj ↦ by
    have hne : G z ≠ sel₂ j z := by simpa [Iact] using hj
    have hsc : ContinuousAt (sel₂ j) z := (hsel₂ j).continuousOn.continuousAt hU_mem
    exact (hGc_at.tendsto.prodMk_nhds hsc.tendsto).eventually
      (isClosed_diagonal.isOpen_compl.mem_nhds hne)
  have hU_ev : ∀ᶠ x in 𝓝 z, x ∈ U := hU_mem
  have hV_ev : ∀ᶠ x in 𝓝 z, G x ∈ V := hV_pre
  have hgood : ∀ᶠ x in 𝓝 z,
      x ∈ U ∧ G x ∈ V ∧
      (∀ j ∈ Iact, sel₂ j x ∈ V) ∧
      (∀ j : Fin k₂, j ∉ Iact → G x ≠ sel₂ j x) := by
    refine hU_ev.and (hV_ev.and ?_)
    refine (Filter.eventually_all.mpr fun j ↦ ?_).and (Filter.eventually_all.mpr fun j ↦ ?_)
    · by_cases hj : j ∈ Iact
      · filter_upwards [hsel_pre j hj] with x hx _ using hx
      · exact Eventually.of_forall fun _ h ↦ (hj h).elim
    · by_cases hj : j ∈ Iact
      · exact Eventually.of_forall fun _ h ↦ (h hj).elim
      · filter_upwards [hinact j hj] with x hx _ using hx
  rcases _root_.mem_nhds_iff.mp hgood with ⟨W, hW_sub, hWo, hzW⟩
  let eJ : Fin Iact.card ≃ {j : Fin k₂ // j ∈ Iact} := Iact.equivFin.symm
  refine ⟨W, hWo, hzW, hAc.comp (hGc.mono fun x hx ↦ (hW_sub hx).1) fun x hx ↦ (hW_sub hx).2.1,
    k₁ * Iact.card,
    fun p ↦ sel₁ (finProdFinEquiv.symm p).1 ∘ sel₂ (eJ (finProdFinEquiv.symm p).2).1,
    fun p ↦ (hsel₁ _).comp ((hsel₂ _).mono fun x hx ↦ (hW_sub hx).1)
      fun x hx ↦ (hW_sub hx).2.2.1 _ (eJ _).2,
    fun x hx ↦ ?_⟩
  rcases hcov₂ x (hW_sub hx).1 with ⟨j, hj⟩
  have hjact : j ∈ Iact := by
    by_contra hnj
    exact (hW_sub hx).2.2.2 j hnj hj
  rcases hcov₁ (G x) (hW_sub hx).2.1 with ⟨i, hi⟩
  refine ⟨finProdFinEquiv (i, eJ.symm ⟨j, hjact⟩), ?_⟩
  simp only [Function.comp_def, finProdFinEquiv.symm_apply_apply, Equiv.apply_symm_apply]
  exact hi.trans (congrArg (sel₁ i) hj)

/-- Local post-composition of a `PC¹` map at `z` with a `C¹` map at `G z`. -/
theorem ContDiffAt.comp_isPC1At {A : F → H} {G : E → F} {z : E}
    (hA : ContDiffAt ℝ 1 A (G z)) (hG : IsPC1At G z) :
    IsPC1At (A ∘ G) z :=
  (ContDiffAt.isPC1At hA).comp hG

/-- Local pre-composition of a `PC¹` map at `K z` with a `C¹` map at `z`. -/
theorem IsPC1At.comp_contDiffAt {G : F → H} {K : E → F} {z : E}
    (hG : IsPC1At G (K z)) (hK : ContDiffAt ℝ 1 K z) :
    IsPC1At (G ∘ K) z :=
  hG.comp (ContDiffAt.isPC1At hK)

end PC1Calculus

/-! ### 2. Proposition 4.2.2(d): `B`-Differentiability + Linear Directional Derivative -/

section Proposition422d

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Proposition 4.2.2(d) (sufficiency)**: if `G : E → F` is `B`-differentiable at `z` on a
finite-dimensional space `E` and its directional derivatives agree with a continuous linear map
`L : E →L[ℝ] F`, then `G` has Fréchet derivative `L` at `z`. -/
theorem hasFDerivAt_of_isBDifferentiableAt_linear {G : E → F} {z : E}
    (hG : IsBDifferentiableAt G z) {L : E →L[ℝ] F} (hL : ∀ d : E, HasDirDerivAt G (L d) z d) :
    HasFDerivAt G L z := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have heq : (fun h ↦ G (z + h) - G z - L h) = (fun h ↦ G (z + h) - G z - dirDeriv G z h) := by
    ext h
    rw [(hL h).eq_dirDeriv]
  rw [heq]
  exact hG.isLittleO_dirDeriv

/-- **Proposition 4.2.2(d)**: a `B`-differentiable map `G : E → F` at `z` on a finite-dimensional
real normed space is Fréchet differentiable at `z` if and only if its directional derivative map
`d ↦ dirDeriv G z d` agrees with a continuous linear map `L : E →L[ℝ] F`. -/
theorem differentiableAt_iff_linear_dirDeriv_of_isBDifferentiableAt {G : E → F} {z : E}
    (hG : IsBDifferentiableAt G z) :
    DifferentiableAt ℝ G z ↔ ∃ L : E →L[ℝ] F, ∀ d : E, dirDeriv G z d = L d := by
  constructor
  · intro hdiff
    refine ⟨fderiv ℝ G z, fun d ↦ ?_⟩
    exact (HasFDerivAt.hasDirDerivAt hdiff.hasFDerivAt d).eq_dirDeriv
  · rintro ⟨L, hL⟩
    refine (hasFDerivAt_of_isBDifferentiableAt_linear hG (L := L) fun d ↦ ?_).differentiableAt
    rcases hG.2 d with ⟨_, hg'⟩
    rw [← hL d]
    exact hg'.hasDirDerivAt_dirDeriv

end Proposition422d

/-! ### 3. Brouwer Degree Additivity over Finite Isolated Zeros -/

section BrouwerAdditivity

/-- **Brouwer degree additivity over finite isolated zeros**: if `Ω ⊆ EuclideanSpace ℝ (Fin m)`
is bounded and open, `f` is continuous on `closure Ω` with `p ∉ f '' frontier Ω`, the zero set
`{x ∈ Ω | f x = p}` is finite, and around each zero `z` the ball `ball z (r z) ⊆ Ω` has `z` as
the unique zero in `closedBall z (r z)`, then `brouwerDegree f Ω p` equals the sum of the local
ball degrees `brouwerDegree f (ball z (r z)) p`. -/
theorem brouwerDegree_eq_sum_ball_of_finite_zeros {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin m))} {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {p : EuclideanSpace ℝ (Fin m)}
    (hΩ : IsOpen Ω) (hf : ContinuousOn f (closure Ω))
    (hfin : {x ∈ Ω | f x = p}.Finite)
    (r : EuclideanSpace ℝ (Fin m) → ℝ)
    (hr_pos : ∀ z ∈ hfin.toFinset, 0 < r z)
    (hr_sub : ∀ z ∈ hfin.toFinset, ball z (r z) ⊆ Ω)
    (hr_uniq : ∀ z ∈ hfin.toFinset, ∀ x ∈ closedBall z (r z), f x = p → x = z) :
    TauCeti.brouwerDegree f Ω p =
      ∑ z ∈ hfin.toFinset, TauCeti.brouwerDegree f (ball z (r z)) p := by
  let E := EuclideanSpace ℝ (Fin m)
  have hd : Module.finrank ℝ E = m := finrank_euclideanSpace_fin (𝕜 := ℝ) (n := m)
  let o : TauCeti.HomologicalOrientation E E m :=
    (TauCeti.HomologicalOrientation.nonempty_of_simplyConnectedSpace (M := E) hd).some
  have hfΩ : ContinuousOn f Ω := hf.mono subset_closure
  let U : TopologicalSpace.Opens E := ⟨Ω, hΩ⟩
  let fU : C(U, E) := ⟨fun x : U ↦ f x.1, hfΩ.comp_continuous continuous_subtype_val fun x ↦ x.2⟩
  rw [TauCeti.brouwerDegree_euclideanSpace_eq_localDegree o hΩ hfΩ p]
  have hfinU : (fU ⁻¹' {p}).Finite := by
    refine (hfin.preimage (f := Subtype.val)
      (fun x₁ _ x₂ _ h ↦ Subtype.ext h)).subset fun x hx ↦ ⟨x.2, hx⟩
  rw [(o.comap U.isOpenEmbedding').localDegree_eq_sum_localIndex o hd hd fU hfinU]
  refine Finset.sum_bij (fun (x : U) _ ↦ x.1) ?_ ?_ ?_ ?_
  · intro x hx
    rw [Finite.mem_toFinset] at hx ⊢
    exact ⟨x.2, hx⟩
  · intro x₁ _ x₂ _ h
    exact Subtype.ext h
  · intro z hz
    rw [Finite.mem_toFinset] at hz
    refine ⟨⟨z, hz.1⟩, ?_, rfl⟩
    rw [Finite.mem_toFinset]
    exact hz.2
  · intro x hx
    have hxfin : x.1 ∈ hfin.toFinset := by
      rw [Finite.mem_toFinset] at hx ⊢
      exact ⟨x.2, hx⟩
    have hfx : f x.1 = p := by
      rw [Finite.mem_toFinset] at hx
      exact hx
    have hBsub : ball x.1 (r x.1) ⊆ Ω := hr_sub x.1 hxfin
    have hBpos : 0 < r x.1 := hr_pos x.1 hxfin
    have hfB : ContinuousOn f (ball x.1 (r x.1)) := hfΩ.mono hBsub
    let B : TopologicalSpace.Opens E := ⟨ball x.1 (r x.1), isOpen_ball⟩
    let fB : C(B, E) :=
      ⟨fun y : B ↦ f y.1, hfB.comp_continuous continuous_subtype_val fun y ↦ y.2⟩
    rw [TauCeti.brouwerDegree_euclideanSpace_eq_localDegree o isOpen_ball hfB p]
    let xB : B := ⟨x.1, mem_ball_self hBpos⟩
    have hfibB : fB ⁻¹' {p} = {xB} := by
      ext y
      simp only [mem_preimage, mem_singleton_iff, fB, ContinuousMap.coe_mk]
      constructor
      · intro hy
        exact Subtype.ext (hr_uniq x.1 hxfin y.1 (ball_subset_closedBall y.2) hy)
      · rintro rfl
        exact hfx
    rw [(o.comap B.isOpenEmbedding').localDegree_eq_localIndex o hd hd fB hfibB]
    let j : B → U := fun y ↦ ⟨y.1, hBsub y.2⟩
    have hj_emb : Topology.IsOpenEmbedding j := by
      refine (Topology.IsOpenEmbedding.of_comp_iff j U.isOpenEmbedding').mp ?_
      exact B.isOpenEmbedding'
    have hcomp_o : o.comap B.isOpenEmbedding' = (o.comap U.isOpenEmbedding').comap hj_emb := by
      ext y
      rw [TauCeti.HomologicalOrientation.comap_apply, TauCeti.HomologicalOrientation.comap_apply,
        TauCeti.HomologicalOrientation.comap_apply, ← Equiv.symm_trans_apply,
        ← Topology.IsOpenEmbedding.localOrientationEquiv_trans hj_emb U.isOpenEmbedding' y m]
    have hoid : o.comap Topology.IsOpenEmbedding.id = o := o.comap_id
    have hloc := TauCeti.HomologicalOrientation.localIndex_comap hd
      (o.comap U.isOpenEmbedding') o hj_emb Topology.IsOpenEmbedding.id
      (f := fB) (g := fU) (x := xB) (Eventually.of_forall fun _ ↦ rfl)
    rw [← hcomp_o, hoid] at hloc
    exact hloc.symm

end BrouwerAdditivity

/-! ### 4. Hadamard Global Homeomorphism Theorems -/

section HadamardHomeomorphism

/-- On a finite-dimensional real normed space, a continuous map with bounded preimages of bounded
sets is a proper map. -/
theorem isProperMap_of_norm_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → E} (hf : Continuous f)
    (hbound : ∀ R : ℝ, ∃ M : ℝ, ∀ x : E, ‖f x‖ ≤ R → ‖x‖ ≤ M) :
    IsProperMap f := by
  rw [isProperMap_iff_isCompact_preimage]
  refine ⟨hf, fun K hK ↦ ?_⟩
  rcases hK.isBounded.subset_closedBall (0 : E) with ⟨R, hKR⟩
  rcases hbound R with ⟨M, hM⟩
  refine (isCompact_closedBall (0 : E) M).of_isClosed_subset (hK.isClosed.preimage hf) ?_
  intro x hx
  rw [mem_closedBall_zero_iff]
  exact hM x (mem_closedBall_zero_iff.mp (hKR hx))

/-- Helper: a proper continuous bijection has a continuous inverse. -/
private lemma continuous_invFun_of_isProperMap_bijective {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [Nonempty X] {f : X → Y}
    (hprop : IsProperMap f) (hbij : Function.Bijective f) :
    Continuous (Function.invFun f) := by
  rw [continuous_iff_isClosed]
  intro s hs
  have heq : Function.invFun f ⁻¹' s = f '' s := by
    ext y
    constructor
    · intro hy
      refine ⟨Function.invFun f y, hy, Function.rightInverse_invFun hbij.2 y⟩
    · rintro ⟨x, hx, rfl⟩
      simpa [Function.leftInverse_invFun hbij.1 x] using hx
  rw [heq]
  exact hprop.isClosedMap s hs

/-- **Hadamard global homeomorphism theorem on `EuclideanSpace ℝ (Fin m)`** (proper-map form):
every proper local homeomorphism `f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)` is a
global homeomorphism. -/
theorem bijective_of_isProperMap_isLocalHomeomorph_euclidean {m : ℕ}
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    (hloc : IsLocalHomeomorph f) (hprop : IsProperMap f) :
    Function.Bijective f ∧ Continuous (Function.invFun f) := by
  have hcov : IsCoveringMap f := hloc.isCoveringMap_of_isProperMap hprop
  have hbij : Function.Bijective f := ⟨hcov.injective, hcov.surjective⟩
  exact ⟨hbij, continuous_invFun_of_isProperMap_bijective hprop hbij⟩

/-- **Hadamard global homeomorphism theorem on `EuclideanSpace ℝ (Fin m)`**: every local
homeomorphism `f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)` with bounded preimages of
bounded sets is a global bijection with continuous inverse. -/
theorem bijective_of_proper_isLocalHomeomorph_euclidean {m : ℕ}
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    (hloc : IsLocalHomeomorph f)
    (hbound : ∀ R : ℝ, ∃ M : ℝ, ∀ x : EuclideanSpace ℝ (Fin m), ‖f x‖ ≤ R → ‖x‖ ≤ M) :
    Function.Bijective f ∧ Continuous (Function.invFun f) :=
  bijective_of_isProperMap_isLocalHomeomorph_euclidean hloc
    (isProperMap_of_norm_bound hloc.continuous hbound)

/-- Radial homotopy equivalence between punctured Euclidean space `({0}ᶜ : Set E)` and the unit
sphere `sphere (0 : E) 1`. -/
private noncomputable def puncturedHomotopyEquivSphere {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ContinuousMap.HomotopyEquiv (({(0 : E)}ᶜ : Set E)) (sphere (0 : E) 1) where
  toFun :=
    ⟨fun x ↦ ⟨‖x.1‖⁻¹ • x.1, by
      have hx : ‖x.1‖ ≠ 0 := norm_ne_zero_iff.mpr x.2
      simp [norm_smul, inv_mul_cancel₀ hx]⟩,
      by
        refine Continuous.subtype_mk ?_ _
        refine Continuous.smul ?_ continuous_subtype_val
        exact (continuous_norm.comp continuous_subtype_val).inv₀
          fun x ↦ norm_ne_zero_iff.mpr x.2⟩
  invFun :=
    ⟨fun u ↦ ⟨u.1, fun h0 ↦ by
      have hu : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
      rw [h0, norm_zero] at hu
      exact zero_ne_one hu⟩,
      continuous_subtype_val.subtype_mk _⟩
  left_inv := by
    refine ⟨{
      toFun := fun p ↦ ⟨((p.1 : ℝ) + (1 - (p.1 : ℝ)) * ‖p.2.1‖⁻¹) • p.2.1, by
        have hxpos : 0 < ‖p.2.1‖ := norm_pos_iff.mpr p.2.2
        have hcoeff : 0 < (p.1 : ℝ) + (1 - (p.1 : ℝ)) * ‖p.2.1‖⁻¹ := by
          rcases p.1.2.2.eq_or_lt with ht1 | htlt
          · rw [ht1]; norm_num
          · linarith [p.1.2.1, mul_pos (sub_pos.mpr htlt) (inv_pos.mpr hxpos)]
        exact smul_ne_zero hcoeff.ne' p.2.2⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        refine Continuous.smul ?_ (continuous_subtype_val.comp continuous_snd)
        have h1 : Continuous (fun p : unitInterval × ({(0 : E)}ᶜ : Set E) ↦ (p.1 : ℝ)) :=
          continuous_subtype_val.comp continuous_fst
        have h2 : Continuous (fun p : unitInterval × ({(0 : E)}ᶜ : Set E) ↦ ‖p.2.1‖⁻¹) :=
          (continuous_norm.comp (continuous_subtype_val.comp continuous_snd)).inv₀
            fun p ↦ norm_ne_zero_iff.mpr p.2.2
        exact h1.add ((continuous_const.sub h1).mul h2)
      map_zero_left := fun x ↦ by
        apply Subtype.ext
        simp
      map_one_left := fun x ↦ by
        apply Subtype.ext
        simp }⟩
  right_inv := by
    have heq :
        (⟨fun x : ({(0 : E)}ᶜ : Set E) ↦ ⟨‖x.1‖⁻¹ • x.1, by
          have hx : ‖x.1‖ ≠ 0 := norm_ne_zero_iff.mpr x.2
          simp [norm_smul, inv_mul_cancel₀ hx]⟩, by
            refine Continuous.subtype_mk ?_ _
            refine Continuous.smul ?_ continuous_subtype_val
            exact (continuous_norm.comp continuous_subtype_val).inv₀
              fun x ↦ norm_ne_zero_iff.mpr x.2⟩ :
          C(({(0 : E)}ᶜ : Set E), sphere (0 : E) 1)).comp
        ⟨fun u : sphere (0 : E) 1 ↦ ⟨u.1, fun h0 ↦ by
          have hu : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
          rw [h0, norm_zero] at hu
          exact zero_ne_one hu⟩, continuous_subtype_val.subtype_mk _⟩ =
        ContinuousMap.id (sphere (0 : E) 1) := by
      ext u
      have hu : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
      simp [hu]
    rw [heq]

/-- **Hadamard global homeomorphism theorem on punctured Euclidean space** (`3 ≤ m`, general
proper-map form): if `f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)` is continuous,
has bounded preimages of bounded sets, vanishes only at `0`, and is a local homeomorphism on
`{0}ᶜ`, then `f` is a global bijection with continuous inverse. -/
theorem bijective_of_proper_isLocalHomeomorph_punctured_euclidean {m : ℕ} (hm : 3 ≤ m)
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    (hf : Continuous f) (hf0 : f 0 = 0) (hzero : ∀ x, f x = 0 → x = 0)
    (hbound : ∀ R : ℝ, ∃ M : ℝ, ∀ x : EuclideanSpace ℝ (Fin m), ‖f x‖ ≤ R → ‖x‖ ≤ M)
    (hloc : IsLocalHomeomorphOn f ({(0 : EuclideanSpace ℝ (Fin m))}ᶜ)) :
    Function.Bijective f ∧ Continuous (Function.invFun f) := by
  let E := EuclideanSpace ℝ (Fin m)
  let E₀ := ({(0 : E)}ᶜ : Set E)
  have hE₀_open : IsOpen E₀ := isOpen_compl_singleton
  have hprop : IsProperMap f := isProperMap_of_norm_bound hf hbound
  let f₀ : E₀ → E₀ := fun x ↦ ⟨f x.1, fun hfx ↦ x.2 (hzero x.1 hfx)⟩
  have hf₀_cont : Continuous f₀ := (hf.comp continuous_subtype_val).subtype_mk _
  have hf₀_loc : IsLocalHomeomorph f₀ := by
    rw [isLocalHomeomorph_iff_isOpenEmbedding_restrict]
    rw [isLocalHomeomorphOn_iff_isOpenEmbedding_restrict] at hloc
    intro x
    rcases hloc x.1 x.2 with ⟨U, hU, hUemb⟩
    rcases _root_.mem_nhds_iff.mp (Filter.inter_mem hU (hE₀_open.mem_nhds x.2)) with
      ⟨W, hWsub, hWo, hxW⟩
    let V : Set E₀ := Subtype.val ⁻¹' W
    have hVo : IsOpen V := hWo.preimage continuous_subtype_val
    have hV : V ∈ 𝓝 x := hVo.mem_nhds hxW
    refine ⟨V, hV, ?_⟩
    have hcomp_eq : (Subtype.val : E₀ → E) ∘ V.domRestrict f₀ =
        U.domRestrict f ∘ (fun y : V ↦ ⟨y.1.1, (hWsub y.2).1⟩) := rfl
    have hdom_emb : Topology.IsOpenEmbedding (fun y : V ↦ (⟨y.1.1, (hWsub y.2).1⟩ : U)) := by
      refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
        (fun y₁ y₂ h ↦ Subtype.ext (Subtype.ext (congrArg (Subtype.val : U → E) h))) ?_
      intro s hs
      have hs_E : IsOpen ((Subtype.val : E₀ → E) '' ((Subtype.val : V → E₀) '' s)) :=
        hE₀_open.isOpenEmbedding_subtypeVal.isOpenMap _
          (hVo.isOpenEmbedding_subtypeVal.isOpenMap _ hs)
      have himg : (fun y : V ↦ (⟨y.1.1, (hWsub y.2).1⟩ : U)) '' s =
          (Subtype.val : U → E) ⁻¹' ((Subtype.val : E₀ → E) '' ((Subtype.val : V → E₀) '' s)) := by
        ext ⟨u, hu⟩
        constructor
        · rintro ⟨a, ha, hEq⟩
          have hau : a.1.1 = u := congrArg (Subtype.val : U → E) hEq
          exact ⟨a.1, ⟨a, ha, rfl⟩, hau⟩
        · rintro ⟨b, ⟨a, ha, hba⟩, hbu⟩
          have hau : a.1.1 = u := (congrArg (Subtype.val : E₀ → E) hba).trans hbu
          exact ⟨a, ha, Subtype.ext hau⟩
      rw [himg]
      exact hs_E.preimage continuous_subtype_val
    exact (Topology.IsOpenEmbedding.of_comp_iff _ hE₀_open.isOpenEmbedding_subtypeVal).mp
      (hcomp_eq ▸ hUemb.comp hdom_emb)
  have hf₀_prop : IsProperMap f₀ := by
    have : LocallyCompactSpace E₀ := hE₀_open.locallyCompactSpace
    rw [isProperMap_iff_isCompact_preimage]
    refine ⟨hf₀_cont, fun K hK ↦ ?_⟩
    have hK_E : IsCompact ((Subtype.val : E₀ → E) '' K) := hK.image continuous_subtype_val
    have hpre_E : IsCompact (f ⁻¹' ((Subtype.val : E₀ → E) '' K)) := hprop.isCompact_preimage hK_E
    have hpre_sub : f ⁻¹' ((Subtype.val : E₀ → E) '' K) ⊆ E₀ := by
      intro x hx h0
      rcases hx with ⟨y, _, hy⟩
      exact y.2 (hy.trans (h0.symm ▸ hf0))
    have hpre_eq : f₀ ⁻¹' K = Subtype.val ⁻¹' (f ⁻¹' ((Subtype.val : E₀ → E) '' K)) := by
      ext x
      simp only [mem_preimage, mem_image, Subtype.exists, f₀]
      constructor
      · intro hx
        exact ⟨f x.1, fun hfx ↦ x.2 (hzero x.1 hfx), hx, rfl⟩
      · rintro ⟨y, hy, hyK, hyEq⟩
        have hEq : (⟨f x.1, fun hfx ↦ x.2 (hzero x.1 hfx)⟩ : E₀) = ⟨y, hy⟩ := Subtype.ext hyEq.symm
        simpa [hEq] using hyK
    rw [hpre_eq]
    exact TauCeti.isCompact_preimage_of_isOpenEmbedding_subset_range
      hE₀_open.isOpenEmbedding_subtypeVal hpre_E (by simpa [Subtype.range_coe] using hpre_sub)
  have hcov₀ : IsCoveringMap f₀ := hf₀_loc.isCoveringMap_of_isProperMap hf₀_prop
  have hrank : 2 < Module.rank ℝ E := by
    have hfin : Module.finrank ℝ E = m := finrank_euclideanSpace_fin (𝕜 := ℝ) (n := m)
    rw [← Module.finrank_eq_rank, hfin]
    exact_mod_cast (by omega : 2 < m)
  have : SimplyConnectedSpace E₀ :=
    (puncturedHomotopyEquivSphere (E := E)).simplyConnectedSpace_of_sphere hrank zero_le_one
  have hbij₀ : Function.Bijective f₀ := ⟨hcov₀.injective, hcov₀.surjective⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun x₁ x₂ hx ↦ ?_, fun y ↦ ?_⟩
    · by_cases h1 : x₁ = 0
      · subst h1
        exact (hzero x₂ (hx.symm.trans hf0)).symm
      · by_cases h2 : x₂ = 0
        · subst h2
          exact hzero x₁ (hx.trans hf0)
        · exact congrArg Subtype.val (hbij₀.1 (Subtype.ext hx : f₀ ⟨x₁, h1⟩ = f₀ ⟨x₂, h2⟩))
    · by_cases hy : y = 0
      · exact ⟨0, hy ▸ hf0⟩
      · rcases hbij₀.2 ⟨y, hy⟩ with ⟨x, hx⟩
        exact ⟨x.1, congrArg Subtype.val hx⟩
  exact ⟨hbij, continuous_invFun_of_isProperMap_bijective hprop hbij⟩

/-- **Hadamard global homeomorphism theorem on punctured Euclidean space** (`3 ≤ m`, coercive
form): if `f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)` is continuous, `f 0 = 0`,
coercive (`∃ c > 0, ∀ x, c * ‖x‖ ≤ ‖f x‖`), and a local homeomorphism at every `x ≠ 0`, then
`f` is a global bijection with continuous inverse. -/
theorem bijective_of_coercive_isLocalHomeomorph_punctured_euclidean {m : ℕ} (hm : 3 ≤ m)
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    (hf : Continuous f) (hf0 : f 0 = 0)
    (hcoerc : ∃ c > 0, ∀ x : EuclideanSpace ℝ (Fin m), c * ‖x‖ ≤ ‖f x‖)
    (hloc : IsLocalHomeomorphOn f ({(0 : EuclideanSpace ℝ (Fin m))}ᶜ)) :
    Function.Bijective f ∧ Continuous (Function.invFun f) := by
  rcases hcoerc with ⟨c, hc, hcx⟩
  have hzero : ∀ x : EuclideanSpace ℝ (Fin m), f x = 0 → x = 0 := fun x hx ↦ by
    have hle : c * ‖x‖ ≤ 0 := by simpa [hx] using hcx x
    have hnorm : ‖x‖ ≤ 0 := nonpos_of_mul_nonpos_right hle hc
    exact norm_eq_zero.mp (le_antisymm hnorm (norm_nonneg x))
  have hbound : ∀ R : ℝ, ∃ M : ℝ, ∀ x : EuclideanSpace ℝ (Fin m), ‖f x‖ ≤ R → ‖x‖ ≤ M :=
    fun R ↦ ⟨R / c, fun x hx ↦ (le_div_iff₀' hc).mpr ((hcx x).trans hx)⟩
  exact bijective_of_proper_isLocalHomeomorph_punctured_euclidean hm hf hf0 hzero hbound hloc

end HadamardHomeomorphism

end Papers.arxiv_2604_20988

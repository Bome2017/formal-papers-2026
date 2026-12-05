module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shubhabrata Das, Partha Sarathi Ghosh,
   "Stability of Haagerup property under graph product", arXiv:2602.03568,
   https://arxiv.org/abs/2602.03568, DOI: https://doi.org/10.1007/s00013-023-01904-8. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Amenable.HaagerupProperty.Basic
public import PaperLib.GroupTheory.Amenable.HaagerupProperty.Characterization
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2602_03568.GraphProductWords

import TauCeti.GroupTheory.HaagerupProperty.FreeGroup

/-!
# Stability of the Haagerup Property under Graph Products

For a simple graph `Γ : SimpleGraph V` and a family of vertex groups `G : V → Type*`, this module
constructs the star-coset Hilbert direct sum $\mathcal{H} = \bigoplus_{t \in T} \mathcal{H}_t$,
the shuffle-invariant map $R : G(\Gamma) \to \mathcal{H}$, and the combined conditionally
negative-definite function $\phi_\Gamma = l_r + \tilde{\phi}$ proving that the Haagerup property
passes to graph products over arbitrary finite graphs `Γ` (without countability or finite
generation restrictions on the vertex groups `G v`), together with a non-abelian infinite
four-cycle witness.

## Main declarations

- **Star-coset Hilbert direct sum and shuffle-invariant embedding**:
  `Papers.arxiv_2602_03568.GraphProdHilbertSpace`,
  `Papers.arxiv_2602_03568.graphProdHilbertMap`,
  `Papers.arxiv_2602_03568.graphProdHilbertMap_evalWord_of_isReducedWord`.
- **Left-invariance of the Hilbert kernel and Bożejko-type splitting**:
  `Papers.arxiv_2602_03568.graphProdKernel`,
  `Papers.arxiv_2602_03568.graphProdKernel_mul_left`,
  `Papers.arxiv_2602_03568.graphProdKernel_eq_inv_mul_one`,
  `Papers.arxiv_2602_03568.tildePhi`,
  `Papers.arxiv_2602_03568.tildePhi_inv_mul`,
  `Papers.arxiv_2602_03568.tildePhi_inv`,
  `Papers.arxiv_2602_03568.isConditionallyNegDef_tildePhi_inv_mul`,
  `Papers.arxiv_2602_03568.tildePhi_evalWord_of_isReducedWord`.
- **Combined function $\phi_\Gamma$, vertex restrictions, and properness**:
  `Papers.arxiv_2602_03568.phiGamma`,
  `Papers.arxiv_2602_03568.phiGamma_inv`,
  `Papers.arxiv_2602_03568.isConditionallyNegDef_phiGamma_inv_mul`,
  `Papers.arxiv_2602_03568.phiGamma_of`,
  `Papers.arxiv_2602_03568.phiGamma_of_ne_one`,
  `Papers.arxiv_2602_03568.phiGamma_restriction_counterexample_at_one`,
  `Papers.arxiv_2602_03568.tendsto_phiGamma_cofinite_atTop`,
  `Papers.arxiv_2602_03568.isProperSymmetricCND_phiGamma`,
  `Papers.arxiv_2602_03568.graphProdGenSet`,
  `Papers.arxiv_2602_03568.tendsto_phiGamma_wordLength_atTop`.
- **Stability of the Haagerup property and four-cycle witness**:
  `Papers.arxiv_2602_03568.hasProperSymmetricCND`,
  `Papers.arxiv_2602_03568.hasHaagerupProperty`,
  `Papers.arxiv_2602_03568.cycleFourGraph`,
  `Papers.arxiv_2602_03568.cycleFourGroups`,
  `Papers.arxiv_2602_03568.cycleFourGraph_ne_bot_and_ne_top`,
  `Papers.arxiv_2602_03568.noncomm_cycleFourGraphProduct`,
  `Papers.arxiv_2602_03568.fg_and_infinite_cycleFourGroups`,
  `Papers.arxiv_2602_03568.hasHaagerupProperty_cycleFourGroups`,
  `Papers.arxiv_2602_03568.hasHaagerupProperty_cycleFourGraphProduct`.

## Source correspondence

All anchors refer to `main.tex` (`arXiv:2602.03568v1`):

- Section 4.2 (`\subsection*{Main Result}`), star-coset Hilbert direct sum
  $\mathcal{H} = \bigoplus_{t \in T} \mathcal{H}_t$ and shuffle-invariant map $R : G(\Gamma) \to
  \mathcal{H}$: `Papers.arxiv_2602_03568.GraphProdHilbertSpace`,
  `Papers.arxiv_2602_03568.graphProdHilbertMap`,
  `Papers.arxiv_2602_03568.graphProdHilbertMap_one`,
  `Papers.arxiv_2602_03568.graphProdHilbertMap_evalWord_of_isReducedWord`.
- Lemma 4.2 ($G(\Gamma)$-invariance of $k(g, h) = \|R(g) - R(h)\|^2$):
  `Papers.arxiv_2602_03568.graphProdKernel`,
  `Papers.arxiv_2602_03568.graphProdKernel_mul_left`,
  `Papers.arxiv_2602_03568.graphProdKernel_eq_inv_mul_one`.
- Equation (5) (`\label{bozejko type splitting}`, $\tilde{\phi}(g) = \sum_{i=1}^m \phi_{v_i}(g_i)$):
  `Papers.arxiv_2602_03568.tildePhi`,
  `Papers.arxiv_2602_03568.isConditionallyNegDef_tildePhi_inv_mul`,
  `Papers.arxiv_2602_03568.tildePhi_evalWord_of_isReducedWord`.
- Combined function $\phi_\Gamma = l_r + \tilde{\phi}$ and Remark 4.3:
  `Papers.arxiv_2602_03568.phiGamma`,
  `Papers.arxiv_2602_03568.isConditionallyNegDef_phiGamma_inv_mul`,
  `Papers.arxiv_2602_03568.phiGamma_of`,
  `Papers.arxiv_2602_03568.phiGamma_of_ne_one`.
- Lemma 4.3:
  `Papers.arxiv_2602_03568.tendsto_phiGamma_cofinite_atTop`,
  `Papers.arxiv_2602_03568.isProperSymmetricCND_phiGamma`,
  `Papers.arxiv_2602_03568.graphProdGenSet`,
  `Papers.arxiv_2602_03568.tendsto_phiGamma_wordLength_atTop`.
- Theorem 1.1 and Theorem 4.4:
  `Papers.arxiv_2602_03568.hasProperSymmetricCND`,
  `Papers.arxiv_2602_03568.hasHaagerupProperty`.

## Formalization Notes

- Remark 4.3 (`main.tex`, lines 354–357, `arXiv:2602.03568v1`):
  the stated identity $\phi_\Gamma|_{G_v} \equiv 1 + \phi_v$ holds on $G_v \setminus \{1\}$
  (`phiGamma_of_ne_one`), whereas at the identity $1 \in G_v$ one has $l_r(1) = 0$ and
  $\tilde{\phi}(1) = 0 = \phi_v(1)$, so $\phi_\Gamma(1) = 0 \ne 1 = 1 + \phi_v(1)$
  (`phiGamma_of`, `phiGamma_restriction_counterexample_at_one`).
-/

public section

namespace Papers.arxiv_2602_03568

open Filter Set SimpleGraph.GraphProduct Topology
open PaperLib
open scoped BigOperators ENNReal Papers.arxiv_2602_03568 RealInnerProductSpace

/-! ### Star-Coset Hilbert Direct Sum and Shuffle-Invariant Map -/

section HilbertMap

variable {V : Type*} (Γ : SimpleGraph V) (G : V → Type*) [∀ v, Group (G v)]
variable (H : V → Type*) [∀ v, NormedAddCommGroup (H v)]

/-- Hilbert direct sum $\bigoplus_{t \in T} \mathcal{H}_{t.1}$ indexed by the star-coset space
$T = \bigsqcup_{v \in V} (\Gamma.\mathrm{GraphProduct}\ G) / G(\mathrm{st}(v))$. -/
abbrev GraphProdHilbertSpace : Type _ :=
  lp (fun t : StarCoset Γ G ↦ H t.1) 2

variable {G H}

/-- Square-summability of the star-coset coordinate family `t ↦ R t.1 (cosetSyllable g t)`. -/
lemma memℓp_cosetSyllable (R : ∀ v, G v → H v) (hR0 : ∀ v, R v 1 = 0)
    (g : Γ.GraphProduct G) :
    Memℓp (fun t : StarCoset Γ G ↦ R t.1 (cosetSyllable g t)) 2 := by
  classical
  refine memℓp_gen (summable_of_ne_finset_zero
    (s := (finite_support_cosetSyllable g).toFinset) fun t ht ↦ ?_)
  have h1 : cosetSyllable g t = 1 := by
    by_contra hne
    exact ht ((finite_support_cosetSyllable g).mem_toFinset.mpr hne)
  rw [h1, hR0, norm_zero, Real.zero_rpow (by norm_num)]

/-- Shuffle-invariant Hilbert-space embedding $R : \Gamma.\mathrm{GraphProduct}\ G \to
\bigoplus_{t \in T} \mathcal{H}_{t.1}$ placing $R_{t.1}(\sigma_t(g))$ in coordinate `t`. -/
@[expose] noncomputable def graphProdHilbertMap (R : ∀ v, G v → H v) (hR0 : ∀ v, R v 1 = 0)
    (g : Γ.GraphProduct G) : GraphProdHilbertSpace Γ G H :=
  ⟨fun t ↦ R t.1 (cosetSyllable g t), memℓp_cosetSyllable Γ R hR0 g⟩

/-- Definitional unfolding of `graphProdHilbertMap Γ R hR0 g`. -/
theorem graphProdHilbertMap_def (R : ∀ v, G v → H v) (hR0 : ∀ v, R v 1 = 0)
    (g : Γ.GraphProduct G) :
    graphProdHilbertMap Γ R hR0 g =
      ⟨fun t ↦ R t.1 (cosetSyllable g t), memℓp_cosetSyllable Γ R hR0 g⟩ := (rfl)

/-- Coordinate evaluation of `graphProdHilbertMap Γ R hR0 g` at a star-coset `t`. -/
@[simp, grind =] theorem graphProdHilbertMap_apply (R : ∀ v, G v → H v) (hR0 : ∀ v, R v 1 = 0)
    (g : Γ.GraphProduct G) (t : StarCoset Γ G) :
    graphProdHilbertMap Γ R hR0 g t = R t.1 (cosetSyllable g t) := rfl

/-- At the identity `1 : Γ.GraphProduct G`, `graphProdHilbertMap Γ R hR0 1 = 0`. -/
@[simp, grind =] theorem graphProdHilbertMap_one (R : ∀ v, G v → H v) (hR0 : ∀ v, R v 1 = 0) :
    graphProdHilbertMap Γ R hR0 1 = 0 := by
  ext t; simp [hR0 t.1]

/-- On the evaluation of any reduced syllable word `W`, `graphProdHilbertMap` decomposes as the
orthogonal sum of single-coordinate vectors `lp.single 2 (wordStarCoset Γ W i) (R _ (W[i]).2.1)`.
-/
theorem graphProdHilbertMap_evalWord_of_isReducedWord (R : ∀ v, G v → H v) (hR0 : ∀ v, R v 1 = 0)
    [DecidableEq (StarCoset Γ G)] {W : List (Syllable G)} (hW : IsReducedWord Γ W) :
    graphProdHilbertMap Γ R hR0 (evalWord Γ W) =
      ∑ i : Fin W.length, lp.single (E := fun s : StarCoset Γ G ↦ H s.1) 2
        (wordStarCoset Γ W i)
        ((wordStarCoset_fst W i).symm ▸ R (W[i]).1 (W[i]).2.1) := by
  ext t
  rw [graphProdHilbertMap_apply, lp.coeFn_sum, Finset.sum_apply]
  have hsingle (i : Fin W.length) :
      (lp.single (E := fun s : StarCoset Γ G ↦ H s.1) 2 (wordStarCoset Γ W i)
        ((wordStarCoset_fst W i).symm ▸ R (W[i]).1 (W[i]).2.1)) t =
        if h : wordStarCoset Γ W i = t then
          cast (congrArg (fun s : StarCoset Γ G ↦ H s.1) h)
            ((wordStarCoset_fst W i).symm ▸ R (W[i]).1 (W[i]).2.1)
        else 0 := by
    rw [lp.single_apply]
    if h : wordStarCoset Γ W i = t then
      rw [dite_eq_left h]; subst h; exact Pi.single_eq_same _ _
    else
      rw [dite_eq_right fun h' ↦ (h h').elim]; exact Pi.single_eq_of_ne (Ne.symm h) _
  simp_rw [hsingle]
  classical
  if hmem : t ∈ Set.range (wordStarCoset Γ W) then
    obtain ⟨i₀, hi₀⟩ := hmem
    have hsum : (∑ i : Fin W.length,
        if h : wordStarCoset Γ W i = t then
          cast (congrArg (fun s : StarCoset Γ G ↦ H s.1) h)
            ((wordStarCoset_fst W i).symm ▸ R (W[i]).1 (W[i]).2.1)
        else 0) =
        cast (congrArg (fun s : StarCoset Γ G ↦ H s.1) hi₀)
          ((wordStarCoset_fst W i₀).symm ▸ R (W[i₀]).1 (W[i₀]).2.1) := by
      rw [Finset.sum_eq_single i₀]
      · exact dite_eq_left hi₀
      · intro j _ hne
        exact dite_eq_right fun hj ↦
          (hne (wordStarCoset_injective_of_isReducedWord hW (hj.trans hi₀.symm))).elim
      · intro hi0; exact (hi0 (Finset.mem_univ i₀)).elim
    rw [hsum]
    subst hi₀
    exact congrArg (R (W[i₀]).1) (cosetSyllable_evalWord_wordStarCoset_of_isReducedWord hW i₀)
  else
    have hsum : (∑ i : Fin W.length,
        if h : wordStarCoset Γ W i = t then
          cast (congrArg (fun s : StarCoset Γ G ↦ H s.1) h)
            ((wordStarCoset_fst W i).symm ▸ R (W[i]).1 (W[i]).2.1)
        else 0) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ dite_eq_right fun hi ↦ (hmem ⟨i, hi⟩).elim
    rw [hsum, cosetSyllable_evalWord_eq_one_of_notMem_range hmem, hR0]

end HilbertMap

/-! ### Left-Invariance of the Hilbert Kernel and Bożejko-Type Splitting -/

section KernelAndTildePhi

variable {V : Type*} (Γ : SimpleGraph V) {G : V → Type*} [∀ v, Group (G v)]
variable {H : V → Type*} [∀ v, NormedAddCommGroup (H v)]

/-- Squared Hilbert distance kernel `‖R(g) - R(h)‖^2` induced by `graphProdHilbertMap`. -/
@[expose] noncomputable def graphProdKernel (R : ∀ v, G v → H v) (hR0 : ∀ v, R v 1 = 0)
    (g h : Γ.GraphProduct G) : ℝ :=
  ‖graphProdHilbertMap Γ R hR0 g - graphProdHilbertMap Γ R hR0 h‖ ^ 2

/-- Definitional unfolding of `graphProdKernel Γ R hR0 g h`. -/
theorem graphProdKernel_def (R : ∀ v, G v → H v) (hR0 : ∀ v, R v 1 = 0)
    (g h : Γ.GraphProduct G) :
    graphProdKernel Γ R hR0 g h =
      ‖graphProdHilbertMap Γ R hR0 g - graphProdHilbertMap Γ R hR0 h‖ ^ 2 := (rfl)

/-- `graphProdKernel` vanishes on the diagonal. -/
@[simp, grind =] theorem graphProdKernel_self (R : ∀ v, G v → H v) (hR0 : ∀ v, R v 1 = 0)
    (g : Γ.GraphProduct G) : graphProdKernel Γ R hR0 g g = 0 := by
  simp [graphProdKernel_def]

/-- Symmetry `graphProdKernel Γ R hR0 g h = graphProdKernel Γ R hR0 h g`. -/
theorem graphProdKernel_symm (R : ∀ v, G v → H v) (hR0 : ∀ v, R v 1 = 0)
    (g h : Γ.GraphProduct G) : graphProdKernel Γ R hR0 g h = graphProdKernel Γ R hR0 h g := by
  rw [graphProdKernel_def, graphProdKernel_def, norm_sub_rev]

/-- Nonnegativity `0 ≤ graphProdKernel Γ R hR0 g h`. -/
theorem graphProdKernel_nonneg (R : ∀ v, G v → H v) (hR0 : ∀ v, R v 1 = 0)
    (g h : Γ.GraphProduct G) : 0 ≤ graphProdKernel Γ R hR0 g h := by
  rw [graphProdKernel_def]; positivity

private lemma lp_norm_sq_eq_tsum (u : GraphProdHilbertSpace Γ G H) :
    ‖u‖ ^ 2 = ∑' t : StarCoset Γ G, ‖u t‖ ^ 2 := by
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have htsum := lp.norm_rpow_eq_tsum hp u
  rw [ENNReal.toReal_ofNat, Real.rpow_two] at htsum
  exact htsum.trans (tsum_congr fun t ↦ Real.rpow_two ‖u t‖)

private lemma lp_norm_sq_eq_sum_of_finite {S : Finset (StarCoset Γ G)}
    {u : GraphProdHilbertSpace Γ G H} (hu : ∀ t ∉ S, u t = 0) :
    ‖u‖ ^ 2 = ∑ t ∈ S, ‖u t‖ ^ 2 := by
  rw [lp_norm_sq_eq_tsum]
  exact tsum_eq_sum fun t ht ↦ by rw [hu t ht, norm_zero, zero_pow two_ne_zero]

private lemma graphProdKernel_of_mul_left (R : ∀ v, G v → H v) (hR0 : ∀ v, R v 1 = 0)
    (hinv : ∀ (v : V) (z x y : G v), ‖R v (z * x) - R v (z * y)‖ ^ 2 = ‖R v x - R v y‖ ^ 2)
    (v : V) (z : G v) (g h : Γ.GraphProduct G) :
    graphProdKernel Γ R hR0 (of Γ G v z * g) (of Γ G v z * h) =
      graphProdKernel Γ R hR0 g h := by
  classical
  let t₀ := baseStarCoset Γ G v
  let A : Set (StarCoset Γ G) :=
    {t : StarCoset Γ G | cosetSyllable g t ≠ 1} ∪
      {t : StarCoset Γ G | cosetSyllable h t ≠ 1}
  have hA : A.Finite := (finite_support_cosetSyllable g).union (finite_support_cosetSyllable h)
  let S : Finset (StarCoset Γ G) := insert t₀ hA.toFinset
  let T : Finset (StarCoset Γ G) :=
    insert t₀ (hA.toFinset.map (MulAction.toPerm (of Γ G v z)).toEmbedding)
  have hT_zero : ∀ t ∉ T,
      (graphProdHilbertMap Γ R hR0 (of Γ G v z * g) -
        graphProdHilbertMap Γ R hR0 (of Γ G v z * h)) t = 0 := by
    intro t ht
    have ht0 : t ≠ t₀ := fun heq ↦ ht (heq ▸ Finset.mem_insert_self t₀ _)
    have htA : (of Γ G v z)⁻¹ • t ∉ hA.toFinset := by
      intro hmem; apply ht
      exact Finset.mem_insert_of_mem
        (Finset.mem_map.mpr ⟨(of Γ G v z)⁻¹ • t, hmem, by simp [MulAction.toPerm_apply]⟩)
    have hnot : cosetSyllable g ((of Γ G v z)⁻¹ • t) = 1 ∧
        cosetSyllable h ((of Γ G v z)⁻¹ • t) = 1 := by
      by_contra hnot; apply htA
      rw [Set.Finite.mem_toFinset]
      simp only [A, Set.mem_union, Set.mem_ofPred_eq]; tauto
    change R t.1 (cosetSyllable (of Γ G v z * g) t) -
        R t.1 (cosetSyllable (of Γ G v z * h) t) = 0
    rw [cosetSyllable_of_mul_of_ne_baseStarCoset z g ht0,
      cosetSyllable_of_mul_of_ne_baseStarCoset z h ht0, hnot.1, hnot.2, sub_self]
  have hS_zero : ∀ u ∉ S,
      (graphProdHilbertMap Γ R hR0 g - graphProdHilbertMap Γ R hR0 h) u = 0 := by
    intro u hu
    have huA : u ∉ hA.toFinset := fun hmem ↦ hu (Finset.mem_insert_of_mem hmem)
    have hnot : cosetSyllable g u = 1 ∧ cosetSyllable h u = 1 := by
      by_contra hnot; apply huA
      rw [Set.Finite.mem_toFinset]
      simp only [A, Set.mem_union, Set.mem_ofPred_eq]; tauto
    change R u.1 (cosetSyllable g u) - R u.1 (cosetSyllable h u) = 0
    rw [hnot.1, hnot.2, sub_self]
  rw [graphProdKernel_def, graphProdKernel_def,
    lp_norm_sq_eq_sum_of_finite Γ (S := T) hT_zero,
    lp_norm_sq_eq_sum_of_finite Γ (S := S) hS_zero]
  have hbij : ∀ t ∈ T, ∃ u ∈ S, (of Γ G v z)⁻¹ • t = u := by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | htmap
    · refine ⟨t₀, Finset.mem_insert_self _ _, ?_⟩
      change (of Γ G v z)⁻¹ • baseStarCoset Γ G v = baseStarCoset Γ G v
      rw [← map_inv]; exact of_smul_baseStarCoset v z⁻¹
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp htmap
      exact ⟨u, Finset.mem_insert_of_mem hu, by simp [MulAction.toPerm_apply]⟩
  refine Finset.sum_nbij' (fun t ↦ (of Γ G v z)⁻¹ • t) (fun u ↦ of Γ G v z • u)
    (fun t ht ↦ (hbij t ht).choose_spec.2 ▸ (hbij t ht).choose_spec.1)
    (fun u hu ↦ ?_) (fun _ _ ↦ smul_inv_smul _ _) (fun _ _ ↦ inv_smul_smul _ _)
    fun t _ ↦ ?_
  · rcases Finset.mem_insert.mp hu with rfl | huA
    · rw [of_smul_baseStarCoset]; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem
        (Finset.mem_map.mpr ⟨u, huA, rfl⟩)
  · if hteq : t = t₀ then
      subst hteq
      have hfix : (of Γ G v z)⁻¹ • t₀ = t₀ := by
        change (of Γ G v z)⁻¹ • baseStarCoset Γ G v = baseStarCoset Γ G v
        rw [← map_inv]; exact of_smul_baseStarCoset v z⁻¹
      rw [hfix]
      change ‖R v (cosetSyllable (of Γ G v z * g) (baseStarCoset Γ G v)) -
          R v (cosetSyllable (of Γ G v z * h) (baseStarCoset Γ G v))‖ ^ 2 =
        ‖R v (cosetSyllable g (baseStarCoset Γ G v)) -
          R v (cosetSyllable h (baseStarCoset Γ G v))‖ ^ 2
      rw [cosetSyllable_of_mul_baseStarCoset, cosetSyllable_of_mul_baseStarCoset]
      exact hinv v z _ _
    else
      change ‖R t.1 (cosetSyllable (of Γ G v z * g) t) -
          R t.1 (cosetSyllable (of Γ G v z * h) t)‖ ^ 2 =
        ‖R ((of Γ G v z)⁻¹ • t).1 (cosetSyllable g ((of Γ G v z)⁻¹ • t)) -
          R ((of Γ G v z)⁻¹ • t).1 (cosetSyllable h ((of Γ G v z)⁻¹ • t))‖ ^ 2
      rw [cosetSyllable_of_mul_of_ne_baseStarCoset z g hteq,
        cosetSyllable_of_mul_of_ne_baseStarCoset z h hteq]
      rfl

/-- Left-invariance of the Hilbert squared-distance kernel `graphProdKernel` on `Γ.GraphProduct G`
whenever each vertex map `R v` is left-invariant on `G v`. -/
theorem graphProdKernel_mul_left (R : ∀ v, G v → H v) (hR0 : ∀ v, R v 1 = 0)
    (hinv : ∀ (v : V) (z x y : G v), ‖R v (z * x) - R v (z * y)‖ ^ 2 = ‖R v x - R v y‖ ^ 2)
    (f g h : Γ.GraphProduct G) :
    graphProdKernel Γ R hR0 (f * g) (f * h) = graphProdKernel Γ R hR0 g h := by
  induction f using induction_left with
  | one => simp
  | mul_of v z y ih =>
    rw [mul_assoc, mul_assoc, graphProdKernel_of_mul_left Γ R hR0 hinv v z, ih]

/-- Reduction of `graphProdKernel Γ R hR0 g h` to `graphProdKernel Γ R hR0 (h⁻¹ * g) 1`. -/
theorem graphProdKernel_eq_inv_mul_one (R : ∀ v, G v → H v) (hR0 : ∀ v, R v 1 = 0)
    (hinv : ∀ (v : V) (z x y : G v), ‖R v (z * x) - R v (z * y)‖ ^ 2 = ‖R v x - R v y‖ ^ 2)
    (g h : Γ.GraphProduct G) :
    graphProdKernel Γ R hR0 g h = graphProdKernel Γ R hR0 (h⁻¹ * g) 1 := by
  simpa using (graphProdKernel_mul_left Γ R hR0 hinv h⁻¹ g h).symm

/-- Induced conditionally negative-definite function $\tilde{\phi}(g) = \|R(g)\|^2$ on
`Γ.GraphProduct G`. -/
@[expose] noncomputable def tildePhi (R : ∀ v, G v → H v) (hR0 : ∀ v, R v 1 = 0)
    (g : Γ.GraphProduct G) : ℝ :=
  ‖graphProdHilbertMap Γ R hR0 g‖ ^ 2

/-- Definitional unfolding of `tildePhi Γ R hR0 g`. -/
theorem tildePhi_def (R : ∀ v, G v → H v) (hR0 : ∀ v, R v 1 = 0) (g : Γ.GraphProduct G) :
    tildePhi Γ R hR0 g = ‖graphProdHilbertMap Γ R hR0 g‖ ^ 2 := (rfl)

/-- At `1 : Γ.GraphProduct G`, `tildePhi Γ R hR0 1 = 0`. -/
@[simp, grind =] theorem tildePhi_one (R : ∀ v, G v → H v) (hR0 : ∀ v, R v 1 = 0) :
    tildePhi Γ R hR0 1 = 0 := by simp [tildePhi_def]

/-- `tildePhi` is everywhere nonnegative. -/
theorem tildePhi_nonneg (R : ∀ v, G v → H v) (hR0 : ∀ v, R v 1 = 0) (g : Γ.GraphProduct G) :
    0 ≤ tildePhi Γ R hR0 g := by rw [tildePhi_def]; positivity

private lemma left_inv_of_realization (φ : ∀ v, G v → ℝ) (R : ∀ v, G v → H v)
    (hφ : ∀ (v : V) (x y : G v), φ v (y⁻¹ * x) = ‖R v x - R v y‖ ^ 2)
    (v : V) (z x y : G v) :
    ‖R v (z * x) - R v (z * y)‖ ^ 2 = ‖R v x - R v y‖ ^ 2 := by
  rw [← hφ v (z * x) (z * y), show (z * y)⁻¹ * (z * x) = y⁻¹ * x by group, hφ v x y]

/-- Left-invariant kernel identity `tildePhi Γ R hR0 (h⁻¹ * g) = graphProdKernel Γ R hR0 g h`. -/
theorem tildePhi_inv_mul (φ : ∀ v, G v → ℝ) (R : ∀ v, G v → H v) (hR0 : ∀ v, R v 1 = 0)
    (hφ : ∀ (v : V) (x y : G v), φ v (y⁻¹ * x) = ‖R v x - R v y‖ ^ 2)
    (g h : Γ.GraphProduct G) :
    tildePhi Γ R hR0 (h⁻¹ * g) = graphProdKernel Γ R hR0 g h := by
  rw [tildePhi_def, ← sub_zero (graphProdHilbertMap Γ R hR0 (h⁻¹ * g)),
    ← graphProdHilbertMap_one Γ R hR0, ← graphProdKernel_def,
    ← graphProdKernel_eq_inv_mul_one Γ R hR0 (left_inv_of_realization φ R hφ)]

/-- Symmetry `tildePhi Γ R hR0 g⁻¹ = tildePhi Γ R hR0 g` under vertex realization hypotheses. -/
theorem tildePhi_inv (φ : ∀ v, G v → ℝ) (R : ∀ v, G v → H v) (hR0 : ∀ v, R v 1 = 0)
    (hφ : ∀ (v : V) (x y : G v), φ v (y⁻¹ * x) = ‖R v x - R v y‖ ^ 2)
    (g : Γ.GraphProduct G) :
    tildePhi Γ R hR0 g⁻¹ = tildePhi Γ R hR0 g := by
  calc
    tildePhi Γ R hR0 g⁻¹ = tildePhi Γ R hR0 (g⁻¹ * 1) := by rw [mul_one]
    _ = graphProdKernel Γ R hR0 1 g := tildePhi_inv_mul Γ φ R hR0 hφ 1 g
    _ = graphProdKernel Γ R hR0 g 1 := graphProdKernel_symm Γ R hR0 1 g
    _ = tildePhi Γ R hR0 (1⁻¹ * g) := (tildePhi_inv_mul Γ φ R hR0 hφ g 1).symm
    _ = tildePhi Γ R hR0 g := by rw [inv_one, one_mul]

/-- When each `H v` is a real inner-product space, `(g, h) ↦ tildePhi Γ R hR0 (h⁻¹ * g)` is
conditionally negative definite. -/
theorem isConditionallyNegDef_tildePhi_inv_mul [∀ v, InnerProductSpace ℝ (H v)]
    (φ : ∀ v, G v → ℝ) (R : ∀ v, G v → H v) (hR0 : ∀ v, R v 1 = 0)
    (hφ : ∀ (v : V) (x y : G v), φ v (y⁻¹ * x) = ‖R v x - R v y‖ ^ 2) :
    TauCeti.IsConditionallyNegDef (fun g h : Γ.GraphProduct G ↦ tildePhi Γ R hR0 (h⁻¹ * g)) := by
  have hnorm : TauCeti.IsConditionallyNegDef
      (fun g h : Γ.GraphProduct G ↦
        ‖graphProdHilbertMap Γ R hR0 g - graphProdHilbertMap Γ R hR0 h‖ ^ 2) :=
    TauCeti.isConditionallyNegDef_norm_sub_sq.comp (graphProdHilbertMap Γ R hR0)
  exact hnorm.congr fun g h ↦ (tildePhi_inv_mul Γ φ R hR0 hφ g h).symm

/-- **Bożejko-type splitting**: on any reduced syllable word `W`, `tildePhi Γ R hR0 (evalWord Γ W)`
equals the sum `∑ i : Fin W.length, φ (W[i]).1 (W[i]).2.1`. -/
theorem tildePhi_evalWord_of_isReducedWord (φ : ∀ v, G v → ℝ) (R : ∀ v, G v → H v)
    (hR0 : ∀ v, R v 1 = 0) (hφ : ∀ (v : V) (x y : G v), φ v (y⁻¹ * x) = ‖R v x - R v y‖ ^ 2)
    {W : List (Syllable G)} (hW : IsReducedWord Γ W) :
    tildePhi Γ R hR0 (evalWord Γ W) = ∑ i : Fin W.length, φ (W[i]).1 (W[i]).2.1 := by
  classical
  have hnorm : ‖graphProdHilbertMap Γ R hR0 (evalWord Γ W)‖ ^ 2 =
      ∑ t ∈ (Finset.univ.image (wordStarCoset Γ W)),
        ‖graphProdHilbertMap Γ R hR0 (evalWord Γ W) t‖ ^ 2 := by
    refine lp_norm_sq_eq_sum_of_finite (Γ := Γ) fun t ht ↦ ?_
    have hnot : t ∉ Set.range (wordStarCoset Γ W) := by
      rintro ⟨i, hi⟩
      exact ht (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩)
    rw [graphProdHilbertMap_apply, cosetSyllable_evalWord_eq_one_of_notMem_range hnot, hR0]
  rw [tildePhi_def, hnorm, Finset.sum_image fun i _ j _ hij ↦
    wordStarCoset_injective_of_isReducedWord hW hij]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [graphProdHilbertMap_apply, cosetSyllable_evalWord_wordStarCoset_of_isReducedWord hW i]
  have h1 := (hφ (W[i]).1 (W[i]).2.1 1).symm
  rw [hR0, sub_zero, inv_one, one_mul] at h1
  exact h1

end KernelAndTildePhi

/-! ### Combined Function $\phi_\Gamma$, Vertex Restrictions, and Properness -/

section PhiGammaAndProperness

variable {V : Type*} (Γ : SimpleGraph V) {G : V → Type*} [∀ v, Group (G v)]
variable {H : V → Type*} [∀ v, NormedAddCommGroup (H v)]

/-- Combined proper conditionally negative-definite function $\phi_\Gamma = l_r + \tilde{\phi}$ on
`Γ.GraphProduct G`. -/
noncomputable def phiGamma (R : ∀ v, G v → H v) (hR0 : ∀ v, R v 1 = 0)
    (g : Γ.GraphProduct G) : ℝ :=
  reducedLength g + tildePhi Γ R hR0 g

/-- Definitional unfolding of `phiGamma Γ R hR0 g`. -/
theorem phiGamma_def (R : ∀ v, G v → H v) (hR0 : ∀ v, R v 1 = 0) (g : Γ.GraphProduct G) :
    phiGamma Γ R hR0 g = reducedLength g + tildePhi Γ R hR0 g := (rfl)

/-- At the identity `1 : Γ.GraphProduct G`, `phiGamma Γ R hR0 1 = 0`. -/
@[simp, grind =] theorem phiGamma_one (R : ∀ v, G v → H v) (hR0 : ∀ v, R v 1 = 0) :
    phiGamma Γ R hR0 1 = 0 := by simp [phiGamma_def]

/-- `phiGamma` is everywhere nonnegative. -/
theorem phiGamma_nonneg (R : ∀ v, G v → H v) (hR0 : ∀ v, R v 1 = 0) (g : Γ.GraphProduct G) :
    0 ≤ phiGamma Γ R hR0 g :=
  add_nonneg (reducedLength_nonneg g) (tildePhi_nonneg Γ R hR0 g)

/-- Symmetry `phiGamma Γ R hR0 g⁻¹ = phiGamma Γ R hR0 g` under vertex realization hypotheses. -/
theorem phiGamma_inv (φ : ∀ v, G v → ℝ) (R : ∀ v, G v → H v) (hR0 : ∀ v, R v 1 = 0)
    (hφ : ∀ (v : V) (x y : G v), φ v (y⁻¹ * x) = ‖R v x - R v y‖ ^ 2)
    (g : Γ.GraphProduct G) :
    phiGamma Γ R hR0 g⁻¹ = phiGamma Γ R hR0 g := by
  rw [phiGamma_def, phiGamma_def, reducedLength_inv, tildePhi_inv Γ φ R hR0 hφ]

/-- When each `H v` is a real inner-product space, `(g, h) ↦ phiGamma Γ R hR0 (h⁻¹ * g)` is
conditionally negative definite. -/
theorem isConditionallyNegDef_phiGamma_inv_mul [∀ v, InnerProductSpace ℝ (H v)]
    (φ : ∀ v, G v → ℝ) (R : ∀ v, G v → H v) (hR0 : ∀ v, R v 1 = 0)
    (hφ : ∀ (v : V) (x y : G v), φ v (y⁻¹ * x) = ‖R v x - R v y‖ ^ 2) :
    TauCeti.IsConditionallyNegDef (fun g h : Γ.GraphProduct G ↦ phiGamma Γ R hR0 (h⁻¹ * g)) :=
  (isConditionallyNegDef_reducedLength_inv_mul.add
    (isConditionallyNegDef_tildePhi_inv_mul Γ φ R hR0 hφ)).congr fun _ _ ↦ rfl

/-- Exact formula for `phiGamma` restricted along `of Γ G v`:
`phiGamma Γ R hR0 (of Γ G v g) = (if g = 1 then 0 else 1) + φ v g`. -/
theorem phiGamma_of (φ : ∀ v, G v → ℝ) (R : ∀ v, G v → H v) (hR0 : ∀ v, R v 1 = 0)
    (hφ : ∀ (v : V) (x y : G v), φ v (y⁻¹ * x) = ‖R v x - R v y‖ ^ 2)
    (v : V) (g : G v) [Decidable (g = 1)] :
    phiGamma Γ R hR0 (of Γ G v g) = (if g = 1 then 0 else 1) + φ v g := by
  if hg : g = 1 then
    subst hg
    have hφ1 : φ v 1 = 0 := by simpa [hR0 v] using hφ v 1 1
    simp [phiGamma_def, hφ1]
  else
    let s : Syllable G := ⟨v, ⟨g, hg⟩⟩
    have hs : IsReducedWord Γ [s] := isReducedWord_singleton Γ s
    have heval : of Γ G v g = evalWord Γ [s] := (evalWord_singleton Γ s).symm
    rw [phiGamma_def, reducedLength_of_ne_one hg, heval,
      tildePhi_evalWord_of_isReducedWord Γ φ R hR0 hφ hs]
    have hsum : (∑ i : Fin [s].length, φ ([s][i]).1 ([s][i]).2.1) = φ v g := by
      simp [s]
    rw [hsum, ite_eq_right_iff.mpr fun h ↦ (hg h).elim]

/-- On non-identity elements `g ≠ 1` of `G v`, `phiGamma Γ R hR0 (of Γ G v g) = 1 + φ v g`. -/
theorem phiGamma_of_ne_one (φ : ∀ v, G v → ℝ) (R : ∀ v, G v → H v) (hR0 : ∀ v, R v 1 = 0)
    (hφ : ∀ (v : V) (x y : G v), φ v (y⁻¹ * x) = ‖R v x - R v y‖ ^ 2)
    {v : V} {g : G v} (hg : g ≠ 1) :
    phiGamma Γ R hR0 (of Γ G v g) = 1 + φ v g := by
  classical
  simpa [hg] using phiGamma_of Γ φ R hR0 hφ v g

/-- Counterexample showing that `phiGamma Γ R hR0 (of Γ G v g) = 1 + φ v g` fails at `g = 1`:
on the two-vertex edgeless graph with vertex groups `Multiplicative ℤ` and quadratic Haagerup
realizations, both `phiGamma` and `φ 0` vanish at `1`. -/
theorem phiGamma_restriction_counterexample_at_one :
    let Γ : SimpleGraph (Fin 2) := ⊥
    let G : Fin 2 → Type := fun _ ↦ Multiplicative ℤ
    let φ : ∀ v, G v → ℝ := fun _ g ↦ ((Multiplicative.toAdd g : ℤ) : ℝ) ^ 2
    let R : ∀ v, G v → ℝ := fun _ g ↦ ((Multiplicative.toAdd g : ℤ) : ℝ)
    (∀ v, Group.FG (G v)) ∧ (∀ v, Infinite (G v)) ∧
      (∀ v, HaagerupProperty.IsHaagerupRealization (φ v) (R v)) ∧
      ¬ ∀ g : G 0, phiGamma Γ R (fun _ ↦ by simp [R]) (of Γ G 0 g) = 1 + φ 0 g := by
  refine ⟨fun _ ↦ inferInstance, fun _ ↦ inferInstance,
    fun _ ↦ HaagerupProperty.isHaagerupRealization_multiplicative_int, fun hall ↦ ?_⟩
  have h1 := hall 1
  simp only [map_one, phiGamma_one, toAdd_one, Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, add_zero] at h1
  norm_num at h1

private lemma finite_syllable_of_bound [Finite V] (φ : ∀ v, G v → ℝ)
    (hφ_proper : ∀ v, Tendsto (φ v) cofinite atTop) (B : ℝ) :
    {s : Syllable G | φ s.1 s.2.1 ≤ B}.Finite := by
  classical
  have hSv_fin (v : V) : {x : G v | φ v x ≤ B}.Finite := by
    have hlt := eventually_cofinite.mp (tendsto_atTop.mp (hφ_proper v) (B + 1))
    exact hlt.subset fun x hx ↦ by
      rw [Set.mem_ofPred_eq, not_le]; exact lt_of_le_of_lt hx (lt_add_one B)
  let ι : Syllable G → Σ v : V, G v := fun s ↦ ⟨s.1, s.2.1⟩
  have hι : Function.Injective ι := by
    rintro ⟨v₁, x₁, hx₁⟩ ⟨v₂, x₂, hx₂⟩ h
    obtain ⟨rfl, hxeq⟩ := Sigma.mk.inj_iff.mp h
    cases eq_of_heq hxeq
    rfl
  have hsub : ι '' {s : Syllable G | φ s.1 s.2.1 ≤ B} ⊆
      ⋃ v : V, Sigma.mk v '' {x : G v | φ v x ≤ B} := by
    rintro _ ⟨s, hs, rfl⟩
    exact Set.mem_iUnion.mpr ⟨s.1, s.2.1, hs, rfl⟩
  have hunion : (⋃ v : V, Sigma.mk v '' {x : G v | φ v x ≤ B}).Finite :=
    Set.finite_iUnion fun v ↦ (hSv_fin v).image _
  exact (hunion.subset hsub).of_finite_image hι.injOn

private lemma finite_list_length_le {α : Type*} [Finite α] (k : ℕ) :
    Finite {L : List α // L.length ≤ k} := by
  induction k with
  | zero =>
    refine Finite.of_injective (fun _ ↦ ()) fun L₁ L₂ _ ↦ Subtype.ext ?_
    rw [List.eq_nil_of_length_eq_zero (Nat.le_zero.mp L₁.2),
      List.eq_nil_of_length_eq_zero (Nat.le_zero.mp L₂.2)]
  | succ k ih =>
    let f : {L : List α // L.length ≤ k + 1} →
        Option (α × {L : List α // L.length ≤ k})
      | ⟨[], _⟩ => none
      | ⟨a :: L, hlen⟩ => some (a, ⟨L, Nat.succ_le_succ_iff.mp hlen⟩)
    have hf : Function.Injective f := by
      rintro ⟨_ | ⟨a₁, L₁⟩, h₁⟩ ⟨_ | ⟨a₂, L₂⟩, h₂⟩ h
      · rfl
      · simp [f] at h
      · simp [f] at h
      · simp only [f, Option.some.injEq, Prod.mk.injEq, Subtype.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rfl
    exact Finite.of_injective f hf

/-- Properness of `phiGamma` along the cofinite filter when `V` is finite and each vertex group
is equipped with a proper `IsHaagerupRealization`. -/
theorem tendsto_phiGamma_cofinite_atTop [Finite V] (φ : ∀ v, G v → ℝ) (R : ∀ v, G v → H v)
    (hR0 : ∀ v, R v 1 = 0) (hReal : ∀ v, HaagerupProperty.IsHaagerupRealization (φ v) (R v)) :
    Tendsto (phiGamma Γ R hR0) cofinite atTop := by
  classical
  have hReal' (v : V) :
      R v 1 = 0 ∧ (∀ g h : G v, φ v (h⁻¹ * g) = ‖R v g - R v h‖ ^ 2) ∧
        Tendsto (φ v) cofinite atTop :=
    HaagerupProperty.isHaagerupRealization_iff.mp (hReal v)
  refine tendsto_atTop.mpr fun B ↦ eventually_cofinite.mpr ?_
  by_cases hB : B < 0
  · exact Set.finite_empty.subset fun g hg ↦ by
      rw [Set.mem_ofPred_eq, not_le] at hg
      linarith [phiGamma_nonneg Γ R hR0 g]
  · push Not at hB
    let k : ℕ := Nat.floor B
    let S : Set (Syllable G) := {s : Syllable G | φ s.1 s.2.1 ≤ B}
    have hS : S.Finite := finite_syllable_of_bound φ (fun v ↦ (hReal' v).2.2) B
    have hSub : Finite S := hS.to_subtype
    let _ := hSub
    let embed : {L : List S // L.length ≤ k} → Γ.GraphProduct G :=
      fun L ↦ evalWord Γ (L.1.map Subtype.val)
    let _ : Finite {L : List S // L.length ≤ k} := finite_list_length_le k
    refine (Set.finite_range embed).subset fun g hg ↦ ?_
    rw [Set.mem_ofPred_eq, not_le] at hg
    obtain ⟨W, hW, rfl⟩ := exists_isReducedWord_evalWord_eq (Γ := Γ) g
    have hnonneg_t : 0 ≤ tildePhi Γ R hR0 (evalWord Γ W) := tildePhi_nonneg Γ R hR0 _
    have hlt_real : (W.length : ℝ) < (k + 1 : ℕ) := by
      have hk1 : (W.length : ℝ) ≤ phiGamma Γ R hR0 (evalWord Γ W) := by
        rw [phiGamma_def, reducedLength_evalWord_of_isReducedWord hW]; linarith
      have hk2 : B < (k + 1 : ℕ) := by exact_mod_cast Nat.lt_floor_add_one B
      linarith
    have hlen : W.length ≤ k := Nat.le_of_lt_succ (by exact_mod_cast hlt_real)
    have hmem : ∀ s ∈ W, s ∈ S := by
      intro s hs
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hs
      let idx : Fin W.length := ⟨i, hi⟩
      have hφ_nonneg : ∀ (v : V) (x : G v), 0 ≤ φ v x := fun v x ↦ (hReal v).nonneg x
      have hterm : φ (W[i]).1 (W[i]).2.1 ≤
          ∑ j : Fin W.length, φ (W[j]).1 (W[j]).2.1 :=
        Finset.single_le_sum (f := fun j : Fin W.length ↦ φ (W[j]).1 (W[j]).2.1)
          (fun j _ ↦ hφ_nonneg _ _) (Finset.mem_univ idx)
      have hsplit := tildePhi_evalWord_of_isReducedWord Γ φ R hR0
        (fun v x y ↦ (hReal' v).2.1 x y) hW
      have hred_nonneg : 0 ≤ reducedLength (evalWord Γ W) := reducedLength_nonneg _
      have hphi_lt : tildePhi Γ R hR0 (evalWord Γ W) < B := by
        rw [phiGamma_def] at hg; linarith
      change φ (W[i]).1 (W[i]).2.1 ≤ B
      linarith
    refine ⟨⟨W.attachWith (· ∈ S) hmem, by simpa using hlen⟩, ?_⟩
    simp [embed]

/-- When `V` is finite and each `H v` is a real inner-product space realizing `(φ v, R v)`,
`phiGamma Γ R hR0` is proper, symmetric, and conditionally negative definite. -/
theorem isProperSymmetricCND_phiGamma [Finite V] [∀ v, InnerProductSpace ℝ (H v)]
    (φ : ∀ v, G v → ℝ) (R : ∀ v, G v → H v) (hR0 : ∀ v, R v 1 = 0)
    (hReal : ∀ v, HaagerupProperty.IsHaagerupRealization (φ v) (R v)) :
    HaagerupProperty.IsProperSymmetricCND (phiGamma Γ R hR0) := by
  have hReal' (v : V) :
      R v 1 = 0 ∧ (∀ g h : G v, φ v (h⁻¹ * g) = ‖R v g - R v h‖ ^ 2) ∧
        Tendsto (φ v) cofinite atTop :=
    HaagerupProperty.isHaagerupRealization_iff.mp (hReal v)
  exact HaagerupProperty.isProperSymmetricCND_iff.mpr
    ⟨isConditionallyNegDef_phiGamma_inv_mul Γ φ R hR0 fun v x y ↦ (hReal' v).2.1 x y,
      phiGamma_inv Γ φ R hR0 fun v x y ↦ (hReal' v).2.1 x y,
      tendsto_phiGamma_cofinite_atTop Γ φ R hR0 hReal⟩

/-- Generating subset `⋃ v, of Γ G v '' S v` of `Γ.GraphProduct G` lifted from vertex generating
sets `S v : Set (G v)`. -/
def graphProdGenSet (G : V → Type*) [∀ v, Group (G v)] (S : ∀ v, Set (G v)) :
    Set (Γ.GraphProduct G) :=
  ⋃ v : V, of Γ G v '' S v

/-- Definitional unfolding of `graphProdGenSet Γ G S`. -/
theorem graphProdGenSet_def (G : V → Type*) [∀ v, Group (G v)] (S : ∀ v, Set (G v)) :
    graphProdGenSet Γ G S = ⋃ v : V, of Γ G v '' S v := (rfl)

/-- If `V` is finite and every `S v` is finite, then `graphProdGenSet Γ G S` is finite. -/
theorem graphProdGenSet_finite [Finite V] (S : ∀ v, Set (G v)) (hS : ∀ v, (S v).Finite) :
    (graphProdGenSet Γ G S).Finite :=
  Set.finite_iUnion fun v ↦ (hS v).image (of Γ G v)

/-- If each `S v` generates `G v`, then `graphProdGenSet Γ G S` generates `Γ.GraphProduct G`. -/
theorem closure_graphProdGenSet_eq_top (S : ∀ v, Set (G v))
    (hgen : ∀ v, Subgroup.closure (S v) = ⊤) :
    Subgroup.closure (graphProdGenSet Γ G S) = ⊤ := by
  rw [eq_top_iff]; intro g _
  induction g using induction_on with
  | one => exact Subgroup.one_mem _
  | of v x =>
    have hx : x ∈ Subgroup.closure (S v) := hgen v ▸ Subgroup.mem_top x
    have hmap : of Γ G v x ∈ (Subgroup.closure (S v)).map (of Γ G v) :=
      Subgroup.mem_map_of_mem _ hx
    rw [MonoidHom.map_closure] at hmap
    exact Subgroup.closure_mono (Set.subset_iUnion (fun w ↦ of Γ G w '' S w) v) hmap
  | mul _ _ hx hy =>
    exact Subgroup.mul_mem _ (hx (Subgroup.mem_top _)) (hy (Subgroup.mem_top _))

/-- Explicit word-length properness of `phiGamma`: on a finite graph whose vertex groups carry
finite generating sets `S v`, `phiGamma Γ R hR0 g → ∞` as the word length `|g|_{graphProdGenSet}`
tends to `∞`. -/
theorem tendsto_phiGamma_wordLength_atTop [Finite V] (S : ∀ v, Set (G v))
    (hSFin : ∀ v, (S v).Finite) (hgen : ∀ v, Subgroup.closure (S v) = ⊤)
    (φ : ∀ v, G v → ℝ) (R : ∀ v, G v → H v) (hR0 : ∀ v, R v 1 = 0)
    (hReal : ∀ v, HaagerupProperty.IsHaagerupRealization (φ v) (R v)) :
    Tendsto (phiGamma Γ R hR0)
      (Filter.comap (Group.wordLength (graphProdGenSet Γ G S)) atTop) atTop := by
  rw [HaagerupProperty.tendsto_wordLength_atTop_iff_tendsto_cofinite
    (closure_graphProdGenSet_eq_top Γ S hgen) (graphProdGenSet_finite Γ S hSFin)]
  exact tendsto_phiGamma_cofinite_atTop Γ φ R hR0 hReal

end PhiGammaAndProperness

/-! ### Stability of the Haagerup Property and Non-Abelian Infinite Four-Cycle Witness -/

section MainTheorems

universe u

/-- **Countable stability of `HaagerupProperty.HasProperSymmetricCND` under graph products**: for
any finite graph `Γ` and countable vertex groups `G v` satisfying `TauCeti.HasHaagerupProperty`, the
graph product `Γ.GraphProduct G` admits a proper symmetric conditionally negative-definite function.
-/
theorem hasProperSymmetricCND {V : Type*} [Finite V] (Γ : SimpleGraph V)
    {G : V → Type u} [∀ v, Group (G v)] [∀ v, Countable (G v)]
    (hG : ∀ v, TauCeti.HasHaagerupProperty (G v)) :
    HaagerupProperty.HasProperSymmetricCND (Γ.GraphProduct G) := by
  have hex (v : V) :
      ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
        (φ : G v → ℝ) (R : G v → H), HaagerupProperty.IsHaagerupRealization φ R :=
    HaagerupProperty.hasHaagerupProperty_iff_exists_isHaagerupRealization.mp (hG v)
  choose H instNorm instInner instComp φ R hReal using hex
  have hR0 : ∀ v, R v 1 = 0 := fun v ↦ (HaagerupProperty.isHaagerupRealization_iff.mp (hReal v)).1
  exact HaagerupProperty.hasProperSymmetricCND_iff.mpr ⟨phiGamma Γ R hR0,
    isProperSymmetricCND_phiGamma Γ φ R hR0 hReal⟩

private lemma isReducedWord_map_of_injective {V : Type*} {Γ : SimpleGraph V}
    {G₁ G₂ : V → Type*} [∀ v, Group (G₁ v)] [∀ v, Group (G₂ v)]
    (f : ∀ v, G₁ v →* G₂ v) (hf : ∀ v, Function.Injective (f v))
    {W : List (Syllable G₁)} (hW : IsReducedWord Γ W) :
    IsReducedWord Γ (W.map fun s ↦ (⟨s.1, ⟨f s.1 s.2.1,
      fun h1 ↦ s.2.2 ((hf s.1).eq_iff.mp (h1.trans (map_one _).symm))⟩⟩ : Syllable G₂)) := by
  rw [isReducedWord_def] at hW ⊢
  intro i j hij hv
  have hi_lt : i.1 < W.length := by simpa only [List.length_map] using i.2
  have hj_lt : j.1 < W.length := by simpa only [List.length_map] using j.2
  have hv' : (W[i.1]'hi_lt).1 = (W[j.1]'hj_lt).1 := by
    simpa [List.getElem_map] using hv
  obtain ⟨k, hik, hkj, hnotadj⟩ := hW ⟨i.1, hi_lt⟩ ⟨j.1, hj_lt⟩ hij hv'
  refine ⟨⟨k.1, by simp [k.2]⟩, hik, hkj, ?_⟩
  simpa [List.getElem_map] using hnotadj

private lemma evalWord_lift_map {V : Type*} {Γ : SimpleGraph V}
    {G₁ G₂ : V → Type*} [∀ v, Group (G₁ v)] [∀ v, Group (G₂ v)]
    (f : ∀ v, G₁ v →* G₂ v) (hf : ∀ v, Function.Injective (f v))
    (hcomm : ∀ ⦃u v : V⦄, Γ.Adj u v → ∀ (g : G₁ u) (k : G₁ v),
      Commute (of Γ G₂ u (f u g)) (of Γ G₂ v (f v k)))
    (W : List (Syllable G₁)) :
    lift (fun v ↦ (of Γ G₂ v).comp (f v)) hcomm (evalWord Γ W) =
      evalWord Γ (W.map fun s ↦ (⟨s.1, ⟨f s.1 s.2.1,
        fun h1 ↦ s.2.2 ((hf s.1).eq_iff.mp (h1.trans (map_one _).symm))⟩⟩ : Syllable G₂)) := by
  induction W with
  | nil => simp
  | cons s U ih => simp [evalWord_cons, map_mul, lift_of, ih]

/-- **Stability of the Haagerup property under graph products**: for any finite simple graph `Γ`
and any family of discrete groups `{G v}_{v : V}` with the Haagerup property (without countability
or finite generation hypotheses), the graph product `Γ.GraphProduct G` has the Haagerup property.
-/
theorem hasHaagerupProperty {V : Type*} [Finite V] (Γ : SimpleGraph V)
    {G : V → Type*} [∀ v, Group (G v)]
    (hG : ∀ v, TauCeti.HasHaagerupProperty (G v)) :
    TauCeti.HasHaagerupProperty (Γ.GraphProduct G) := by
  classical
  refine TauCeti.hasHaagerupProperty_iff.mpr fun F ε hε ↦ ?_
  have hword (g : Γ.GraphProduct G) :
      ∃ W : List (Syllable G), IsReducedWord Γ W ∧ evalWord Γ W = g :=
    exists_isReducedWord_evalWord_eq (Γ := Γ) g
  choose W_of _ hW_eval using hword
  let gens : ∀ v : V, Finset (G v) := fun v ↦
    F.biUnion fun g ↦
      ((W_of g).filterMap fun s ↦ if h : s.1 = v then some (h ▸ s.2.1) else none).toFinset
  let K : ∀ v : V, Subgroup (G v) := fun v ↦ Subgroup.closure (gens v : Set (G v))
  have hK_cnt (v : V) : Countable (K v) :=
    HaagerupProperty.countable_of_closure_eq_top_of_finite (A := {x : K v | x.1 ∈ gens v})
      (by
        rw [eq_top_iff]; rintro ⟨x, hx⟩ _
        refine Subgroup.closure_induction
          (fun y hy ↦ Subgroup.subset_closure (by simpa using hy))
          (Subgroup.one_mem _)
          (fun a b _ _ iha ihb ↦ Subgroup.mul_mem _ iha ihb)
          (fun a _ iha ↦ Subgroup.inv_mem _ iha) hx)
      ((gens v).finite_toSet.preimage Subtype.coe_injective.injOn)
  have hK_haag (v : V) : TauCeti.HasHaagerupProperty (K v) := (hG v).subgroup (K v)
  have hGP_haag : TauCeti.HasHaagerupProperty (Γ.GraphProduct fun v ↦ K v) :=
    (hasProperSymmetricCND Γ hK_haag).hasHaagerupProperty
  let hcomm : ∀ ⦃u v : V⦄, Γ.Adj u v → ∀ (g : K u) (k : K v),
      Commute (of Γ G u ((K u).subtype g)) (of Γ G v ((K v).subtype k)) :=
    fun _ _ hadj g k ↦ commute_of_adj hadj g.1 k.1
  let ι : Γ.GraphProduct (fun v ↦ K v) →* Γ.GraphProduct G :=
    lift (fun v ↦ (of Γ G v).comp (K v).subtype) hcomm
  have hι_inj : Function.Injective ι := by
    rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
    intro x hx; rw [MonoidHom.mem_ker] at hx
    obtain ⟨Wx, hWx, rfl⟩ := exists_isReducedWord_evalWord_eq (Γ := Γ) x
    rw [show ι (evalWord Γ Wx) = _ from evalWord_lift_map (fun v ↦ (K v).subtype)
      (fun v ↦ (K v).subtype_injective) hcomm Wx,
      evalWord_eq_one_iff (isReducedWord_map_of_injective (fun v ↦ (K v).subtype)
        (fun v ↦ (K v).subtype_injective) hWx),
      List.map_eq_nil_iff] at hx
    subst hx; exact evalWord_nil Γ
  have hrange_haag : TauCeti.HasHaagerupProperty ι.range :=
    (MulEquiv.hasHaagerupProperty_iff (MonoidHom.ofInjective hι_inj)).mp hGP_haag
  have hF_mem : ∀ g ∈ F, g ∈ ι.range := by
    intro g hg
    have hmem_word : ∀ s ∈ W_of g, s.2.1 ∈ K s.1 := by
      intro s hs
      refine Subgroup.subset_closure (Finset.mem_biUnion.mpr ⟨g, hg, ?_⟩)
      rw [List.mem_toFinset, List.mem_filterMap]
      exact ⟨s, hs, by simp⟩
    let W' : List (Syllable fun v ↦ K v) :=
      (W_of g).attach.map fun ⟨s, hs⟩ ↦ ⟨s.1, ⟨⟨s.2.1, hmem_word s hs⟩,
        fun h1 ↦ s.2.2 (congrArg Subtype.val h1)⟩⟩
    refine ⟨evalWord Γ W', ?_⟩
    rw [← hW_eval g]
    have hW_eq : lift (fun v ↦ (of Γ G v).comp (K v).subtype) hcomm (evalWord Γ W') =
        evalWord Γ (W'.map fun s ↦ (⟨s.1, ⟨(K s.1).subtype s.2.1,
          fun h1 ↦ s.2.2 ((K s.1).subtype_injective.eq_iff.mp
            (h1.trans (map_one _).symm))⟩⟩ : Syllable G)) :=
      evalWord_lift_map (fun v ↦ (K v).subtype) (fun v ↦ (K v).subtype_injective) hcomm W'
    rw [hW_eq]
    congr 1
    simp [W']
  let F' : Finset ι.range := F.subtype (· ∈ ι.range)
  obtain ⟨φ₀, hpd₀, h1₀, hlim₀, hF₀⟩ :=
    TauCeti.hasHaagerupProperty_iff.mp hrange_haag F' ε hε
  refine ⟨PaperLib.Subgroup.extendZero ι.range φ₀,
    PaperLib.Subgroup.posSemidef_extendZero ι.range hpd₀,
    by rw [PaperLib.Subgroup.extendZero_one, h1₀],
    PaperLib.Subgroup.tendsto_extendZero_cofinite ι.range hlim₀, fun g hg ↦ ?_⟩
  rw [PaperLib.Subgroup.extendZero_of_mem ι.range φ₀ (hF_mem g hg)]
  exact hF₀ ⟨g, hF_mem g hg⟩ (Finset.mem_subtype.mpr hg)

/-- The four-cycle simple graph $C_4$ on `Fin 4`. -/
def cycleFourGraph : SimpleGraph (Fin 4) :=
  SimpleGraph.fromRel fun i j : Fin 4 ↦ j = i + 1 ∨ i = j + 1

/-- Definitional unfolding of `cycleFourGraph`. -/
theorem cycleFourGraph_def :
    cycleFourGraph = SimpleGraph.fromRel fun i j : Fin 4 ↦ j = i + 1 ∨ i = j + 1 := (rfl)

/-- Alternating family of non-abelian free groups `FreeGroup (Fin 2)` at even vertices and
`Multiplicative ℤ` at odd vertices of the four-cycle. -/
@[reducible, expose] def cycleFourGroups : Fin 4 → Type
  | i => if i.1 % 2 = 0 then FreeGroup (Fin 2) else Multiplicative ℤ

/-- Pointwise `Group` structure on the four-cycle vertex family `cycleFourGroups`. -/
scoped instance instGroupCycleFourGroups (v : Fin 4) : Group (cycleFourGroups v) := by
  dsimp [cycleFourGroups]; split_ifs <;> infer_instance

/-- `cycleFourGraph` is neither edgeless (`⊥`) nor complete (`⊤`). -/
theorem cycleFourGraph_ne_bot_and_ne_top :
    cycleFourGraph ≠ ⊥ ∧ cycleFourGraph ≠ ⊤ := by
  refine ⟨fun hbot ↦ ?_, fun htop ↦ ?_⟩
  · have hadj : cycleFourGraph.Adj 0 1 := by
      rw [cycleFourGraph_def, SimpleGraph.fromRel_adj]
      exact ⟨by decide, Or.inl (Or.inl (by decide))⟩
    rw [hbot] at hadj; exact (SimpleGraph.bot_adj 0 1).mp hadj
  · have hnot : ¬ cycleFourGraph.Adj 0 2 := by
      rw [cycleFourGraph_def, SimpleGraph.fromRel_adj]
      decide
    apply hnot; rw [htop]; exact (SimpleGraph.top_adj 0 2).mpr (by decide)

/-- The graph product `cycleFourGraph.GraphProduct cycleFourGroups` is non-abelian. -/
theorem noncomm_cycleFourGraphProduct :
    ¬ ∀ x y : cycleFourGraph.GraphProduct cycleFourGroups, x * y = y * x := by
  intro hcomm
  let a0 : cycleFourGroups 0 := FreeGroup.of (0 : Fin 2)
  let a1 : cycleFourGroups 0 := FreeGroup.of (1 : Fin 2)
  have heq : of cycleFourGraph cycleFourGroups 0 a0 * of cycleFourGraph cycleFourGroups 0 a1 =
      of cycleFourGraph cycleFourGroups 0 a1 * of cycleFourGraph cycleFourGroups 0 a0 :=
    hcomm _ _
  rw [← map_mul, ← map_mul, of_inj] at heq
  let φ : FreeGroup (Fin 2) →* Equiv.Perm (Fin 3) :=
    FreeGroup.lift ![Equiv.swap 0 1, Equiv.swap 1 2]
  have hφ : φ a0 * φ a1 = φ a1 * φ a0 := by
    rw [← map_mul, ← map_mul]
    exact congrArg φ heq
  have h0 := congrArg (fun σ : Equiv.Perm (Fin 3) ↦ σ 0) hφ
  simp only [φ, a0, a1, Equiv.Perm.mul_apply, FreeGroup.lift_apply_of, Matrix.cons_val_zero,
    Matrix.cons_val_one, Equiv.swap_apply_left] at h0
  revert h0; decide

private lemma infinite_freeGroup_fin_two : Infinite (FreeGroup (Fin 2)) := by
  let ψ : FreeGroup (Fin 2) →* Multiplicative ℤ :=
    FreeGroup.lift fun _ ↦ Multiplicative.ofAdd 1
  refine Infinite.of_surjective ψ fun z ↦ ⟨FreeGroup.of (0 : Fin 2) ^ Multiplicative.toAdd z, ?_⟩
  rw [map_zpow, FreeGroup.lift_apply_of, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]

/-- Every vertex group `cycleFourGroups v` (`v : Fin 4`) is finitely generated and infinite. -/
theorem fg_and_infinite_cycleFourGroups (v : Fin 4) :
    Group.FG (cycleFourGroups v) ∧ Infinite (cycleFourGroups v) := by
  fin_cases v
  · exact ⟨inferInstanceAs (Group.FG (FreeGroup (Fin 2))), infinite_freeGroup_fin_two⟩
  · exact ⟨inferInstanceAs (Group.FG (Multiplicative ℤ)),
      inferInstanceAs (Infinite (Multiplicative ℤ))⟩
  · exact ⟨inferInstanceAs (Group.FG (FreeGroup (Fin 2))), infinite_freeGroup_fin_two⟩
  · exact ⟨inferInstanceAs (Group.FG (Multiplicative ℤ)),
      inferInstanceAs (Infinite (Multiplicative ℤ))⟩

/-- Every vertex group `cycleFourGroups v` satisfies `TauCeti.HasHaagerupProperty`. -/
theorem hasHaagerupProperty_cycleFourGroups (v : Fin 4) :
    TauCeti.HasHaagerupProperty (cycleFourGroups v) := by
  fin_cases v
  · exact TauCeti.hasHaagerupProperty_freeGroup (Fin 2)
  · exact HaagerupProperty.hasHaagerupProperty_multiplicative_int
  · exact TauCeti.hasHaagerupProperty_freeGroup (Fin 2)
  · exact HaagerupProperty.hasHaagerupProperty_multiplicative_int

/-- Non-degenerate intended-domain witness: the non-abelian graph product
`cycleFourGraph.GraphProduct cycleFourGroups` over the four-cycle has both the Haagerup property
and a proper symmetric conditionally negative-definite function. -/
theorem hasHaagerupProperty_cycleFourGraphProduct :
    TauCeti.HasHaagerupProperty (cycleFourGraph.GraphProduct cycleFourGroups) ∧
      HaagerupProperty.HasProperSymmetricCND (cycleFourGraph.GraphProduct cycleFourGroups) := by
  have : ∀ v : Fin 4, Countable (cycleFourGroups v) := fun v ↦ by
    obtain ⟨S, hgen, hSFin⟩ := Group.fg_iff.mp (fg_and_infinite_cycleFourGroups v).1
    exact HaagerupProperty.countable_of_closure_eq_top_of_finite hgen hSFin
  exact ⟨hasHaagerupProperty cycleFourGraph hasHaagerupProperty_cycleFourGroups,
    hasProperSymmetricCND cycleFourGraph hasHaagerupProperty_cycleFourGroups⟩

end MainTheorems

end Papers.arxiv_2602_03568

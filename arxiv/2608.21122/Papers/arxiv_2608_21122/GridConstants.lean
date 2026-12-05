module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Fryzlewicz, "LABS: Extending the
   scope of binary segmentation via a look-ahead device", arXiv:2608.21122 (v1),
   https://arxiv.org/abs/2608.21122. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_21122.ContinuumKernel
public import Papers.arxiv_2608_21122.GridProfile
public import Papers.arxiv_2608_21122.GridPopulation
public import Papers.arxiv_2608_21122.PopulationConstants
public import Papers.arxiv_2608_21122.PopulationPerturbation

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Grid Non-Degeneracy, Constants, and Uniform Perturbation Stability

This module formalizes the grid non-degeneracy assumption `GridPopNonDegenerate`, uniqueness of
attaining-pair maxima, the finite-set grid constants $\kappa_M$, $\iota$, $\Lambda_{\min}$,
$\Lambda_{\max}$, $\Lambda^{M,R}_{\mathrm{det}}$, and $\iota^{M,R}_{\mathrm{rt}}$, interior and
exterior $\kappa_M$-separation across grid points and re-test windows, uniform perturbation
stability (`gridAttainingPair_conseq`) across all attaining node--pair combinations, and the
$M = R = 2$ equivalence with `PopNonDegenerate`.

## Main declarations

- `GridPopNonDegenerate`, `GridPopNonDegenerate_def`, `attainingGridPair_unique_max`: grid
  non-degeneracy and individual attaining-pair unique maximization.
- `gridPopNonemptyNodes`, `gridKappaDistances`, `gridKappa`, `gridKappa_pos`,
  `gridKappa_le_kink_gap`, `gridKappa_le_abs_kink_sub_gridPoint`,
  `gridKappa_le_abs_split_sub_kink`, `gridKappa_sep_of_mem_gridPopPoints`,
  `gridKappa_le_subwindow_len`, `gridKappa_sep_retest`: grid separation constant $\kappa_M$.
- `nonAttainingGridTriples`, `gridGapIota`, `gridLambdaMin`, `gridLambdaMax`, `gridLambdaDet`,
  `retestWindowGap`, `gridRetestGapIota`: finite-set grid constants and strict positivity.
- `gridAttainingPair_conseq`: uniform perturbation constants $(\varkappa, \varrho_0, \varsigma_0,
  C_L)$ over all attaining node--pair combinations.
- `attainingGridPairs_two_eq`, `gridGapIota_two_two_eq_one`, `GridPopNonDegenerate_two_two_iff`:
  exact reduction to standard population LABS at $M = R = 2$.

## Source correspondence

Formalizes Supplement Section S4.2 (`\ref{sup:gridass}`, Assumption `\ref{ass:gnondeg}`,
`\eqref{eq:kappaM}`--`\eqref{eq:LamdetMR}`), $\iota^{M,R}_{\mathrm{rt}}$ in Lemma `\ref{lem:grt}`,
and Remark S4.4 (`\ref{rem:M2}`) of Piotr Fryzlewicz, *"LABS: Extending the scope of binary
segmentation via a look-ahead device"*, `arXiv:2608.21122v1`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_21122

section GridAssumptionsAndConstants

/-- Grid non-degeneracy assumption: at every non-empty node
$(\alpha, \beta) \in \mathcal{T}_{M,R}(g)$, the pooled profile $\bar D^{(M)}_{\alpha\beta}$ has
unique maximizer $c_M(\alpha, \beta)$ on $(\alpha, \beta)$, and every
$(i, j) \in \mathcal{P}^*(\alpha, \beta)$ satisfies
$\partial_v^2 |\bar D_{\gamma_i \gamma_j}|(c_M(\alpha, \beta)) < 0$. -/
def GridPopNonDegenerate {N : ℕ} (q d : Fin N → ℝ) (M R : ℕ) : Prop :=
  ∀ (α β : ℝ), (α, β) ∈ gridPopTree q d M R → (popLiveKinks q α β).Nonempty →
    (∀ v ∈ Set.Ioo α β,
      pooledProfile q d M α β v = pooledAmplitude q d M α β → v = pooledArgmax q d M α β) ∧
      ∀ p ∈ attainingGridPairs q d M α β,
        deriv (deriv (fun v ↦ |popProfile q d
          (rescaledGridPoint α β M p.1) (rescaledGridPoint α β M p.2) v|))
          (pooledArgmax q d M α β) < 0

/-- Definitional unfolding lemma for `GridPopNonDegenerate`. -/
theorem GridPopNonDegenerate_def {N : ℕ} (q d : Fin N → ℝ) (M R : ℕ) :
    GridPopNonDegenerate q d M R ↔
      ∀ (α β : ℝ), (α, β) ∈ gridPopTree q d M R → (popLiveKinks q α β).Nonempty →
        (∀ v ∈ Set.Ioo α β,
          pooledProfile q d M α β v = pooledAmplitude q d M α β → v = pooledArgmax q d M α β) ∧
          ∀ p ∈ attainingGridPairs q d M α β,
            deriv (deriv (fun v ↦ |popProfile q d
              (rescaledGridPoint α β M p.1) (rescaledGridPoint α β M p.2) v|))
              (pooledArgmax q d M α β) < 0 := by rfl

/-- Under `GridPopNonDegenerate`, for every non-empty node
$(\alpha, \beta) \in \mathcal{T}_{M,R}(g)$ and every attaining pair
$p = (i, j) \in \mathcal{P}^*(\alpha, \beta)$, $c_M(\alpha, \beta)$ lies strictly inside
$(\gamma_i, \gamma_j)$ and is the unique maximizer of $|\bar D_{\gamma_i \gamma_j}|$ on
$(\gamma_i, \gamma_j)$ (with $V(\gamma_i, \gamma_j)$ nonempty). -/
theorem attainingGridPair_unique_max {N : ℕ} {q d : Fin N → ℝ} {M R : ℕ}
    (hM : 2 ≤ M) (hterm : GridPopTerminates q d M R)
    (hnondeg : GridPopNonDegenerate q d M R) (hq : StrictMono q) (hd : ∀ j, d j ≠ 0)
    {α β : ℝ} (hnode : (α, β) ∈ gridPopTree q d M R) (hV : (popLiveKinks q α β).Nonempty)
    {p : Fin M × Fin M} (hp : p ∈ attainingGridPairs q d M α β) :
    let γ₁ := rescaledGridPoint α β M p.1
    let γ₂ := rescaledGridPoint α β M p.2
    let c := pooledArgmax q d M α β
    (popLiveKinks q γ₁ γ₂).Nonempty ∧ c ∈ Set.Ioo γ₁ γ₂ ∧
      |popProfile q d γ₁ γ₂ c| = popAmplitude q d γ₁ γ₂ ∧ popArgmax q d γ₁ γ₂ = c ∧
      ∀ v ∈ Set.Ioo γ₁ γ₂, |popProfile q d γ₁ γ₂ v| = popAmplitude q d γ₁ γ₂ → v = c := by
  set γ₁ := rescaledGridPoint α β M p.1; set γ₂ := rescaledGridPoint α β M p.2
  set c := pooledArgmax q d M α β
  obtain ⟨_, hαβ, _⟩ := gridPopTree_bounds hM hterm hq hd (α, β) hnode
  rw [mem_attainingGridPairs] at hp
  have hlt := rescaledGridPoint_strictMono hαβ hM (mem_gridIndexPairs.mp hp.1)
  have h1 := rescaledGridPoint_mem_Icc hαβ.le hM p.1
  have h2 := rescaledGridPoint_mem_Icc hαβ.le hM p.2
  have hamp_pos : 0 < popAmplitude q d γ₁ γ₂ :=
    hp.2.symm ▸ pooledAmplitude_pos_of_nonempty hM hαβ hq hd hV
  have hVsub : (popLiveKinks q γ₁ γ₂).Nonempty := by
    by_contra hempty
    linarith [popAmplitude_eq_zero_of_empty q d hlt (Finset.not_nonempty_iff_eq_empty.mp hempty)]
  have huniq_sub : ∀ v ∈ Set.Ioo γ₁ γ₂,
      |popProfile q d γ₁ γ₂ v| = popAmplitude q d γ₁ γ₂ → v = c := fun v hv hveq ↦
    (hnondeg α β hnode hV).1 v ⟨h1.1.trans_lt hv.1, hv.2.trans_le h2.2⟩ (le_antisymm
      (pooledAmplitude_def q d M α β ▸ le_csSup (pooledProfile_bddAbove q d M hαβ)
        (Set.mem_image_of_mem _ ⟨h1.1.trans_lt hv.1, hv.2.trans_le h2.2⟩))
      (by rw [← hp.2, ← hveq]; exact abs_popProfile_le_pooledProfile q d hp.1))
  obtain ⟨hsub_mem, hsub_eq⟩ := popArgmax_mem hlt hq hd hVsub
  have harg_eq : popArgmax q d γ₁ γ₂ = c := huniq_sub _ hsub_mem hsub_eq
  exact ⟨hVsub, harg_eq ▸ hsub_mem, harg_eq ▸ hsub_eq, harg_eq, huniq_sub⟩

/-- Non-empty nodes of the population LABS-Grid recursion tree $\mathcal{T}_{M,R}(g)$. -/
def gridPopNonemptyNodes {N : ℕ} (q d : Fin N → ℝ) (M R : ℕ) : Finset (ℝ × ℝ) :=
  (gridPopTree q d M R).filter fun p ↦ (popLiveKinks q p.1 p.2).Nonempty

/-- Definitional unfolding lemma for `gridPopNonemptyNodes`. -/
theorem gridPopNonemptyNodes_def {N : ℕ} (q d : Fin N → ℝ) (M R : ℕ) :
    gridPopNonemptyNodes q d M R =
      (gridPopTree q d M R).filter fun p ↦ (popLiveKinks q p.1 p.2).Nonempty := by rfl

/-- Membership characterization for `gridPopNonemptyNodes`. -/
@[simp, grind =]
theorem mem_gridPopNonemptyNodes {N : ℕ} {q d : Fin N → ℝ} {M R : ℕ} {p : ℝ × ℝ} :
    p ∈ gridPopNonemptyNodes q d M R ↔
      p ∈ gridPopTree q d M R ∧ (popLiveKinks q p.1 p.2).Nonempty := by
  simp [gridPopNonemptyNodes]

/-- The finite set of positive distances whose minimum defines $\kappa_M$: kink-to-boundary gaps,
kink-to-kink gaps, nonzero $|q_l - \gamma|$ for $\gamma \in \mathcal{G}_{M,R}(g)$, and nonzero
$|c_M(\alpha, \beta) - q_l|$ at non-empty nodes of $\mathcal{T}_{M,R}(g)$. -/
def gridKappaDistances {N : ℕ} (q d : Fin N → ℝ) (M R : ℕ) : Finset ℝ :=
  insert 1 ((Finset.univ.image q) ∪ (Finset.univ.image fun j : Fin N ↦ 1 - q j) ∪
    (((Finset.univ : Finset (Fin N × Fin N)).filter fun p ↦ p.1 < p.2).image
      fun p ↦ q p.2 - q p.1)) ∪
  ((((gridPopPoints q d M R) ×ˢ (Finset.univ : Finset (Fin N))).filter
      fun p ↦ q p.2 ≠ p.1).image (fun p ↦ |q p.2 - p.1|) ∪
    (((gridPopNonemptyNodes q d M R) ×ˢ (Finset.univ : Finset (Fin N))).filter
      fun p ↦ pooledArgmax q d M p.1.1 p.1.2 ≠ q p.2).image
      (fun p ↦ |pooledArgmax q d M p.1.1 p.1.2 - q p.2|))

/-- Nonemptiness of `gridKappaDistances`. -/
theorem gridKappaDistances_nonempty {N : ℕ} (q d : Fin N → ℝ) (M R : ℕ) :
    (gridKappaDistances q d M R).Nonempty :=
  ⟨1, Finset.mem_union_left _ (Finset.mem_insert_self _ _)⟩

/-- The grid separation constant $\kappa_M$: minimum over the kink gaps, nonzero distances between
kinks and grid points in $\mathcal{G}_{M,R}(g)$, and nonzero distances between kinks and proposal
splits $c_M(\alpha, \beta)$ at non-empty nodes of $\mathcal{T}_{M,R}(g)$. -/
def gridKappa {N : ℕ} (q d : Fin N → ℝ) (M R : ℕ) : ℝ :=
  (gridKappaDistances q d M R).min' (gridKappaDistances_nonempty q d M R)

/-- Definitional unfolding lemma for `gridKappa`. -/
theorem gridKappa_def {N : ℕ} (q d : Fin N → ℝ) (M R : ℕ) :
    gridKappa q d M R =
      (gridKappaDistances q d M R).min' (gridKappaDistances_nonempty q d M R) := by rfl

/-- Strict positivity $\kappa_M > 0$ of the grid separation constant. -/
theorem gridKappa_pos {N : ℕ} {q d : Fin N → ℝ} {M R : ℕ}
    (hq : StrictMono q) (hq01 : ∀ j, q j ∈ Set.Ioo 0 1) : 0 < gridKappa q d M R := by
  unfold gridKappa; rw [Finset.lt_min'_iff]; intro x hx; unfold gridKappaDistances at hx
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
    Finset.mem_product, Finset.mem_univ, true_and, and_true] at hx
  rcases hx with (rfl | ((⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨p, hp, rfl⟩)) |
      (⟨p, ⟨_, hne⟩, rfl⟩ | ⟨p, ⟨_, hne⟩, rfl⟩)
  · norm_num
  · exact (hq01 j).1
  · exact sub_pos.mpr (hq01 j).2
  · exact sub_pos.mpr (hq hp)
  · exact abs_pos.mpr (sub_ne_zero.mpr hne)
  · exact abs_pos.mpr (sub_ne_zero.mpr hne)

/-- `gridKappa` is bounded above by every kink-to-boundary and kink-to-kink gap. -/
theorem gridKappa_le_kink_gap {N : ℕ} {q d : Fin N → ℝ} {M R : ℕ} :
    (∀ j, gridKappa q d M R ≤ q j ∧ gridKappa q d M R ≤ 1 - q j) ∧
      ∀ i j, i < j → gridKappa q d M R ≤ q j - q i := by
  unfold gridKappa gridKappaDistances
  refine ⟨fun j ↦ ⟨?_, ?_⟩, fun i j hij ↦ ?_⟩
  · exact Finset.min'_le _ _ (Finset.mem_union_left _ (Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image_of_mem q (Finset.mem_univ j))))))
  · exact Finset.min'_le _ _ (Finset.mem_union_left _ (Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem (fun k : Fin N ↦ 1 - q k) (Finset.mem_univ j))))))
  · have hmem : (i, j) ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p ↦ p.1 < p.2) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hij⟩
    exact Finset.min'_le _ _ (Finset.mem_union_left _ (Finset.mem_insert_of_mem
      (Finset.mem_union_right _
        (Finset.mem_image_of_mem (fun p : Fin N × Fin N ↦ q p.2 - q p.1) hmem))))

/-- `gridKappa` bounds every nonzero distance $|q_l - \gamma|$ for
$\gamma \in \mathcal{G}_{M,R}(g)$. -/
theorem gridKappa_le_abs_kink_sub_gridPoint {N : ℕ} {q d : Fin N → ℝ} {M R : ℕ}
    {γ : ℝ} (hγ : γ ∈ gridPopPoints q d M R) {l : Fin N} (hne : q l ≠ γ) :
    gridKappa q d M R ≤ |q l - γ| := by
  unfold gridKappa gridKappaDistances
  have hmem : (γ, l) ∈ ((gridPopPoints q d M R) ×ˢ (Finset.univ : Finset (Fin N))).filter
      (fun p ↦ q p.2 ≠ p.1) :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hγ, Finset.mem_univ l⟩, hne⟩
  exact Finset.min'_le _ _ (Finset.mem_union_right _ (Finset.mem_union_left _
    (Finset.mem_image_of_mem (fun p : ℝ × Fin N ↦ |q p.2 - p.1|) hmem)))

/-- `gridKappa` bounds every nonzero distance $|c_M(\alpha, \beta) - q_l|$ at non-empty nodes. -/
theorem gridKappa_le_abs_split_sub_kink {N : ℕ} {q d : Fin N → ℝ} {M R : ℕ}
    {α β : ℝ} (hnode : (α, β) ∈ gridPopTree q d M R) (hV : (popLiveKinks q α β).Nonempty)
    {l : Fin N} (hne : pooledArgmax q d M α β ≠ q l) :
    gridKappa q d M R ≤ |pooledArgmax q d M α β - q l| := by
  unfold gridKappa gridKappaDistances
  have hmem : ((α, β), l) ∈
      ((gridPopNonemptyNodes q d M R) ×ˢ (Finset.univ : Finset (Fin N))).filter
        (fun p ↦ pooledArgmax q d M p.1.1 p.1.2 ≠ q p.2) :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨mem_gridPopNonemptyNodes.mpr ⟨hnode, hV⟩, Finset.mem_univ l⟩, hne⟩
  exact Finset.min'_le _ _ (Finset.mem_union_right _ (Finset.mem_union_right _
    (Finset.mem_image_of_mem (fun p : (ℝ × ℝ) × Fin N ↦ |pooledArgmax q d M p.1.1 p.1.2 - q p.2|)
      hmem)))

/-- Interior and exterior $\kappa_M$-separation of kinks on every window $(\gamma_1, \gamma_2)$
whose endpoints lie in $\mathcal{G}_{M,R}(g)$. -/
theorem gridKappa_sep_of_mem_gridPopPoints {N : ℕ} {q d : Fin N → ℝ} {M R : ℕ}
    {γ₁ γ₂ : ℝ} (hγ₁ : γ₁ ∈ gridPopPoints q d M R) (hγ₂ : γ₂ ∈ gridPopPoints q d M R) :
    (∀ j ∈ popLiveKinks q γ₁ γ₂,
        γ₁ + gridKappa q d M R ≤ q j ∧ q j ≤ γ₂ - gridKappa q d M R) ∧
      (∀ j ∉ popLiveKinks q γ₁ γ₂,
        q j = γ₁ ∨ q j = γ₂ ∨ q j + gridKappa q d M R ≤ γ₁ ∨ γ₂ + gridKappa q d M R ≤ q j) := by
  refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := mem_popLiveKinks.mp hj
    have hd1 := gridKappa_le_abs_kink_sub_gridPoint (d := d) (M := M) (R := R) hγ₁ h1.ne'
    have hd2 := gridKappa_le_abs_kink_sub_gridPoint (d := d) (M := M) (R := R) hγ₂ h2.ne
    rw [abs_of_pos (sub_pos.mpr h1)] at hd1; rw [abs_sub_comm, abs_of_pos (sub_pos.mpr h2)] at hd2
    exact ⟨by linarith, by linarith⟩
  · by_cases h1 : q j = γ₁
    · exact Or.inl h1
    · by_cases h2 : q j = γ₂
      · exact Or.inr (Or.inl h2)
      · rw [mem_popLiveKinks] at hj; push Not at hj
        rcases lt_or_gt_of_ne h1 with hlt | hgt
        · have hd1 := gridKappa_le_abs_kink_sub_gridPoint (d := d) (M := M) (R := R) hγ₁ h1
          rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hlt)] at hd1
          exact Or.inr (Or.inr (Or.inl (by linarith)))
        · have hgt2 : γ₂ < q j := lt_of_le_of_ne (hj hgt) (Ne.symm h2)
          have hd2 := gridKappa_le_abs_kink_sub_gridPoint (d := d) (M := M) (R := R) hγ₂ h2
          rw [abs_of_pos (sub_pos.mpr hgt2)] at hd2
          exact Or.inr (Or.inr (Or.inr (by linarith)))

/-- Every $M$-grid point of a node in $\mathcal{T}_{M,R}(g)$ belongs to $\mathcal{G}_{M,R}(g)$. -/
theorem rescaledGridPoint_mem_gridPopPoints_of_node {N : ℕ} {q d : Fin N → ℝ} {M R : ℕ}
    {α β : ℝ} (hnode : (α, β) ∈ gridPopTree q d M R) (i : Fin M) :
    rescaledGridPoint α β M i ∈ gridPopPoints q d M R := by
  rw [gridPopPoints_def]
  exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
    ⟨(α, β), hnode, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)

/-- Every $R$-grid point of a re-test window belongs to $\mathcal{G}_{M,R}(g)$. -/
theorem rescaledGridPoint_mem_gridPopPoints_of_retest {N : ℕ} {q d : Fin N → ℝ} {M R : ℕ}
    {w : ℝ × ℝ} (hw : w ∈ gridPopAllRetestWindows q d M R) (i : Fin R) :
    rescaledGridPoint w.1 w.2 R i ∈ gridPopPoints q d M R := by
  rw [gridPopPoints_def]
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨w, hw, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)

/-- Length lower bound $\kappa_M \le \gamma_2 - \gamma_1$ on any sub-window $(\gamma_1, \gamma_2)$
with endpoints in $\mathcal{G}_{M,R}(g)$ and a non-empty live-kink set. -/
theorem gridKappa_le_subwindow_len {N : ℕ} {q d : Fin N → ℝ} {M R : ℕ}
    (hq : StrictMono q) (hq01 : ∀ j, q j ∈ Set.Ioo 0 1) {γ₁ γ₂ : ℝ}
    (hγ₁ : γ₁ ∈ gridPopPoints q d M R) (hγ₂ : γ₂ ∈ gridPopPoints q d M R)
    (hV : (popLiveKinks q γ₁ γ₂).Nonempty) :
    gridKappa q d M R ≤ γ₂ - γ₁ := by
  obtain ⟨j, hj⟩ := hV
  obtain ⟨h1, h2⟩ := (gridKappa_sep_of_mem_gridPopPoints hγ₁ hγ₂).1 j hj
  have hpos := gridKappa_pos (q := q) (d := d) (M := M) (R := R) hq hq01
  linarith

/-- Interior and exterior $\kappa_M$-separation on any look-ahead re-test window
$(\alpha', \beta')$ at a non-empty node $(\alpha, \beta) \in \mathcal{T}_{M,R}(g)$. -/
theorem gridKappa_sep_retest {N : ℕ} {q d : Fin N → ℝ} {M R : ℕ}
    (hM : 2 ≤ M) (hR : 2 ≤ R) (hterm : GridPopTerminates q d M R) (hq : StrictMono q)
    (hd : ∀ j, d j ≠ 0) {α β : ℝ} (hnode : (α, β) ∈ gridPopTree q d M R)
    (hV : (popLiveKinks q α β).Nonempty) :
    let α' := gridPopRetestLeft q d M α β
    let β' := gridPopRetestRight q d M α β
    (0 ≤ α' ∧ α' < β' ∧ β' ≤ 1) ∧
      (∀ j ∈ popLiveKinks q α' β',
        α' + gridKappa q d M R ≤ q j ∧ q j ≤ β' - gridKappa q d M R) ∧
      (∀ j ∉ popLiveKinks q α' β',
        q j = α' ∨ q j = β' ∨ q j + gridKappa q d M R ≤ α' ∨ β' + gridKappa q d M R ≤ q j) := by
  have hR_pos : 0 < R := by omega
  obtain ⟨hα0, hαβ, hβ1⟩ := gridPopTree_bounds hM hterm hq hd (α, β) hnode
  have hc_mem := (pooledArgmax_mem hM hαβ hq hd hV).1
  obtain ⟨hα', hβ', _⟩ := gridPopRetest_liveKinks_iff (q := q) (d := d) (M := M) hc_mem
  have hbds : 0 ≤ gridPopRetestLeft q d M α β ∧
      gridPopRetestLeft q d M α β < gridPopRetestRight q d M α β ∧
      gridPopRetestRight q d M α β ≤ 1 :=
    ⟨hα0.trans hα'.2, hα'.1.trans hβ'.1, hβ'.2.trans hβ1⟩
  by_cases hLR : (popLiveKinks q α (pooledArgmax q d M α β)).Nonempty ∨
      (popLiveKinks q (pooledArgmax q d M α β) β).Nonempty
  · have hw : (gridPopRetestLeft q d M α β, gridPopRetestRight q d M α β) ∈
        gridPopAllRetestWindows q d M R :=
      mem_gridPopAllRetestWindows.mpr ⟨(α, β), hnode, hV, hLR, rfl⟩
    have hα'_mem : gridPopRetestLeft q d M α β ∈ gridPopPoints q d M R := by
      simpa only [rescaledGridPoint_zero _ _ hR_pos] using
        rescaledGridPoint_mem_gridPopPoints_of_retest hw ⟨0, hR_pos⟩
    have hβ'_mem : gridPopRetestRight q d M α β ∈ gridPopPoints q d M R := by
      simpa only [rescaledGridPoint_last _ _ hR] using
        rescaledGridPoint_mem_gridPopPoints_of_retest hw ⟨R - 1, by omega⟩
    exact ⟨hbds, gridKappa_sep_of_mem_gridPopPoints hα'_mem hβ'_mem⟩
  · obtain ⟨hnL, hnR⟩ := not_or.mp hLR
    have hLi : ¬ ((popLiveKinks q α (pooledArgmax q d M α β)).image q).Nonempty := by
      simpa only [Finset.image_nonempty] using hnL
    have hRi : ¬ ((popLiveKinks q (pooledArgmax q d M α β) β).image q).Nonempty := by
      simpa only [Finset.image_nonempty] using hnR
    have hα'_eq : gridPopRetestLeft q d M α β = α := by
      rw [gridPopRetestLeft_def]; exact dite_eq_right hLi
    have hβ'_eq : gridPopRetestRight q d M α β = β := by
      rw [gridPopRetestRight_def]; exact dite_eq_right hRi
    have hα_mem : α ∈ gridPopPoints q d M R := by
      simpa only [rescaledGridPoint_zero _ _ (by omega : 0 < M)] using
        rescaledGridPoint_mem_gridPopPoints_of_node hnode ⟨0, by omega⟩
    have hβ_mem : β ∈ gridPopPoints q d M R := by
      simpa only [rescaledGridPoint_last _ _ hM] using
        rescaledGridPoint_mem_gridPopPoints_of_node hnode ⟨M - 1, by omega⟩
    rw [hα'_eq, hβ'_eq] at hbds ⊢
    exact ⟨hbds, gridKappa_sep_of_mem_gridPopPoints hα_mem hβ_mem⟩

/-- Non-attaining node--pair triples $\mathcal{Q}$: pairs $((\alpha, \beta), (i, j))$ where
$(\alpha, \beta) \in \mathcal{T}_{M,R}(g)$ has $V(\alpha, \beta) \ne \emptyset$ and
$(i, j) \in \mathcal{P}_M \setminus \mathcal{P}^*(\alpha, \beta)$. -/
def nonAttainingGridTriples {N : ℕ} (q d : Fin N → ℝ) (M R : ℕ) :
    Finset ((ℝ × ℝ) × (Fin M × Fin M)) :=
  ((gridPopNonemptyNodes q d M R) ×ˢ (gridIndexPairs M)).filter fun t ↦
    t.2 ∉ attainingGridPairs q d M t.1.1 t.1.2

/-- Definitional unfolding lemma for `nonAttainingGridTriples`. -/
theorem nonAttainingGridTriples_def {N : ℕ} (q d : Fin N → ℝ) (M R : ℕ) :
    nonAttainingGridTriples q d M R =
      ((gridPopNonemptyNodes q d M R) ×ˢ (gridIndexPairs M)).filter fun t ↦
        t.2 ∉ attainingGridPairs q d M t.1.1 t.1.2 := by rfl

/-- The gap constant $\iota$: minimum of $\Lambda_M(\alpha, \beta) - \Lambda(\gamma_i, \gamma_j)$
over non-attaining pairs at non-empty nodes of $\mathcal{T}_{M,R}(g)$, or $1$ if none exists. -/
def gridGapIota {N : ℕ} (q d : Fin N → ℝ) (M R : ℕ) : ℝ :=
  let s := (nonAttainingGridTriples q d M R).image fun t ↦
    pooledAmplitude q d M t.1.1 t.1.2 -
      popAmplitude q d (rescaledGridPoint t.1.1 t.1.2 M t.2.1)
        (rescaledGridPoint t.1.1 t.1.2 M t.2.2)
  if h : s.Nonempty then s.min' h else 1

/-- Definitional unfolding lemma for `gridGapIota`. -/
theorem gridGapIota_def {N : ℕ} (q d : Fin N → ℝ) (M R : ℕ) :
    gridGapIota q d M R =
      let s := (nonAttainingGridTriples q d M R).image fun t ↦
        pooledAmplitude q d M t.1.1 t.1.2 -
          popAmplitude q d (rescaledGridPoint t.1.1 t.1.2 M t.2.1)
            (rescaledGridPoint t.1.1 t.1.2 M t.2.2)
      if h : s.Nonempty then s.min' h else 1 := by rfl

/-- Strict positivity $\iota > 0$ of the non-attaining pair amplitude gap. -/
theorem gridGapIota_pos {N : ℕ} {q d : Fin N → ℝ} {M R : ℕ}
    (hM : 2 ≤ M) (hterm : GridPopTerminates q d M R) (hq : StrictMono q) (hd : ∀ j, d j ≠ 0) :
    0 < gridGapIota q d M R := by
  unfold gridGapIota; dsimp only; split_ifs with h
  · rw [Finset.lt_min'_iff]; intro x hx; obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
    rw [nonAttainingGridTriples, Finset.mem_filter, Finset.mem_product,
      mem_gridPopNonemptyNodes] at ht
    obtain ⟨_, hαβ, _⟩ := gridPopTree_bounds hM hterm hq hd t.1 ht.1.1.1
    exact sub_pos.mpr (lt_of_le_of_ne (popAmplitude_subwindow_le_pooledAmplitude q d hM hαβ ht.1.2)
      fun heq ↦ ht.2 (mem_attainingGridPairs.mpr ⟨ht.1.2, heq⟩))
  · norm_num

/-- Every non-attaining ordered grid pair at a non-empty node has sub-window amplitude at most
$\Lambda_M(\alpha, \beta) - \iota$. -/
theorem popAmplitude_le_pooledAmplitude_sub_gridGapIota {N : ℕ} {q d : Fin N → ℝ} {M R : ℕ}
    {α β : ℝ} (hnode : (α, β) ∈ gridPopTree q d M R) (hV : (popLiveKinks q α β).Nonempty)
    {p : Fin M × Fin M} (hp : p ∈ gridIndexPairs M)
    (hnot : p ∉ attainingGridPairs q d M α β) :
    popAmplitude q d (rescaledGridPoint α β M p.1) (rescaledGridPoint α β M p.2) ≤
      pooledAmplitude q d M α β - gridGapIota q d M R := by
  have ht : ((α, β), p) ∈ nonAttainingGridTriples q d M R :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨mem_gridPopNonemptyNodes.mpr ⟨hnode, hV⟩, hp⟩,
      hnot⟩
  set f : (ℝ × ℝ) × Fin M × Fin M → ℝ := fun t ↦ pooledAmplitude q d M t.1.1 t.1.2 -
    popAmplitude q d (rescaledGridPoint t.1.1 t.1.2 M t.2.1) (rescaledGridPoint t.1.1 t.1.2 M t.2.2)
  have hmem := Finset.mem_image_of_mem f ht
  have hle : gridGapIota q d M R ≤ f ((α, β), p) := by
    unfold gridGapIota; dsimp only; rw [dite_eq_left ⟨_, hmem⟩]; exact Finset.min'_le _ _ hmem
  dsimp only [f] at hle; linarith

/-- The minimum pooled node amplitude
$\Lambda_{\min} = \min_{(\alpha, \beta) \in \mathcal{T}_{M,R}(g) : V(\alpha, \beta) \ne \emptyset}
\Lambda_M(\alpha, \beta)$ (equal to $0$ if no non-empty node exists). -/
def gridLambdaMin {N : ℕ} (q d : Fin N → ℝ) (M R : ℕ) : ℝ :=
  let amps := (gridPopNonemptyNodes q d M R).image fun p ↦ pooledAmplitude q d M p.1 p.2
  if h : amps.Nonempty then amps.min' h else 0

/-- Definitional unfolding lemma for `gridLambdaMin`. -/
theorem gridLambdaMin_def {N : ℕ} (q d : Fin N → ℝ) (M R : ℕ) :
    gridLambdaMin q d M R =
      let amps := (gridPopNonemptyNodes q d M R).image fun p ↦ pooledAmplitude q d M p.1 p.2
      if h : amps.Nonempty then amps.min' h else 0 := by rfl

/-- The maximum pooled node amplitude
$\Lambda_{\max} = \max_{(\alpha, \beta) \in \mathcal{T}_{M,R}(g) : V(\alpha, \beta) \ne \emptyset}
\Lambda_M(\alpha, \beta)$ (equal to $0$ if no non-empty node exists). -/
def gridLambdaMax {N : ℕ} (q d : Fin N → ℝ) (M R : ℕ) : ℝ :=
  let amps := (gridPopNonemptyNodes q d M R).image fun p ↦ pooledAmplitude q d M p.1 p.2
  if h : amps.Nonempty then amps.sup' h fun x : ℝ ↦ x else 0

/-- Definitional unfolding lemma for `gridLambdaMax`. -/
theorem gridLambdaMax_def {N : ℕ} (q d : Fin N → ℝ) (M R : ℕ) :
    gridLambdaMax q d M R =
      let amps := (gridPopNonemptyNodes q d M R).image fun p ↦ pooledAmplitude q d M p.1 p.2
      if h : amps.Nonempty then amps.sup' h fun x : ℝ ↦ x else 0 := by rfl

/-- Strict positivity $\Lambda_{\min} > 0$ when $0 < N$ and all kinks lie in $(0, 1)$. -/
theorem gridLambdaMin_pos {N : ℕ} (hN : 0 < N) {q d : Fin N → ℝ} {M R : ℕ}
    (hM : 2 ≤ M) (hterm : GridPopTerminates q d M R) (hq : StrictMono q)
    (hq01 : ∀ j, q j ∈ Set.Ioo 0 1) (hd : ∀ j, d j ≠ 0) : 0 < gridLambdaMin q d M R := by
  have hroot : (0, 1) ∈ gridPopNonemptyNodes q d M R := mem_gridPopNonemptyNodes.mpr
    ⟨gridPopTree_mem_root hterm, ⟨⟨0, hN⟩, mem_popLiveKinks.mpr (hq01 ⟨0, hN⟩)⟩⟩
  set f : ℝ × ℝ → ℝ := fun p ↦ pooledAmplitude q d M p.1 p.2
  have hne : ((gridPopNonemptyNodes q d M R).image f).Nonempty :=
    ⟨_, Finset.mem_image_of_mem f hroot⟩
  unfold gridLambdaMin; dsimp only; rw [dite_eq_left hne, Finset.lt_min'_iff]
  intro x hx; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
  rw [mem_gridPopNonemptyNodes] at hp
  exact pooledAmplitude_pos_of_nonempty hM (gridPopTree_bounds hM hterm hq hd p hp.1).2.1 hq hd hp.2

/-- `gridLambdaMin` bounds `pooledAmplitude q d M α β` from below at every non-empty node. -/
theorem gridLambdaMin_le_pooledAmplitude {N : ℕ} {q d : Fin N → ℝ} {M R : ℕ}
    {α β : ℝ} (hnode : (α, β) ∈ gridPopTree q d M R) (hV : (popLiveKinks q α β).Nonempty) :
    gridLambdaMin q d M R ≤ pooledAmplitude q d M α β := by
  set f : ℝ × ℝ → ℝ := fun p ↦ pooledAmplitude q d M p.1 p.2
  have hmem := Finset.mem_image_of_mem f (mem_gridPopNonemptyNodes.mpr ⟨hnode, hV⟩)
  unfold gridLambdaMin; dsimp only; rw [dite_eq_left ⟨_, hmem⟩]; exact Finset.min'_le _ _ hmem

/-- `pooledAmplitude q d M α β` is bounded above by `gridLambdaMax` at every non-empty node. -/
theorem pooledAmplitude_le_gridLambdaMax {N : ℕ} {q d : Fin N → ℝ} {M R : ℕ}
    {α β : ℝ} (hnode : (α, β) ∈ gridPopTree q d M R) (hV : (popLiveKinks q α β).Nonempty) :
    pooledAmplitude q d M α β ≤ gridLambdaMax q d M R := by
  set f : ℝ × ℝ → ℝ := fun p ↦ pooledAmplitude q d M p.1 p.2
  have hmem := Finset.mem_image_of_mem f (mem_gridPopNonemptyNodes.mpr ⟨hnode, hV⟩)
  unfold gridLambdaMax; dsimp only; rw [dite_eq_left ⟨_, hmem⟩]
  exact Finset.le_sup' (fun x : ℝ ↦ x) hmem

/-- Lower bound $\Lambda_{\min} \le \Lambda_{\max}$ whenever a non-empty node exists. -/
theorem gridLambdaMin_le_gridLambdaMax {N : ℕ} (hN : 0 < N) {q d : Fin N → ℝ} {M R : ℕ}
    (hterm : GridPopTerminates q d M R) (hq01 : ∀ j, q j ∈ Set.Ioo 0 1) :
    gridLambdaMin q d M R ≤ gridLambdaMax q d M R :=
  (gridLambdaMin_le_pooledAmplitude (gridPopTree_mem_root hterm)
    ⟨⟨0, hN⟩, mem_popLiveKinks.mpr (hq01 ⟨0, hN⟩)⟩).trans
    (pooledAmplitude_le_gridLambdaMax (gridPopTree_mem_root hterm)
      ⟨⟨0, hN⟩, mem_popLiveKinks.mpr (hq01 ⟨0, hN⟩)⟩)

/-- The grid detection amplitude constant $\Lambda^{M,R}_{\mathrm{det}}$: minimum of
$\Lambda_M(\alpha, \beta)$ over non-empty nodes of $\mathcal{T}_{M,R}(g)$ and single-kink
full-window amplitudes $\Lambda(\alpha', \beta')$ over Case B re-test windows. -/
def gridLambdaDet {N : ℕ} (q d : Fin N → ℝ) (M R : ℕ) : ℝ :=
  let allAmps := ((gridPopNonemptyNodes q d M R).image fun p ↦ pooledAmplitude q d M p.1 p.2) ∪
    ((gridPopRetestWindows q d M R).image fun w ↦ popAmplitude q d w.1 w.2)
  if h : allAmps.Nonempty then allAmps.min' h else 0

/-- Definitional unfolding lemma for `gridLambdaDet`. -/
theorem gridLambdaDet_def {N : ℕ} (q d : Fin N → ℝ) (M R : ℕ) :
    gridLambdaDet q d M R =
      let allAmps :=
        ((gridPopNonemptyNodes q d M R).image fun p ↦ pooledAmplitude q d M p.1 p.2) ∪
          ((gridPopRetestWindows q d M R).image fun w ↦ popAmplitude q d w.1 w.2)
      if h : allAmps.Nonempty then allAmps.min' h else 0 := by rfl

/-- Strict positivity $\Lambda^{M,R}_{\mathrm{det}} > 0$ when $0 < N$ and all kinks lie in
$(0, 1)$. -/
theorem gridLambdaDet_pos {N : ℕ} (hN : 0 < N) {q d : Fin N → ℝ} {M R : ℕ}
    (hM : 2 ≤ M) (hterm : GridPopTerminates q d M R) (hq : StrictMono q)
    (hq01 : ∀ j, q j ∈ Set.Ioo 0 1) (hd : ∀ j, d j ≠ 0) : 0 < gridLambdaDet q d M R := by
  have hroot : (0, 1) ∈ gridPopNonemptyNodes q d M R := mem_gridPopNonemptyNodes.mpr
    ⟨gridPopTree_mem_root hterm, ⟨⟨0, hN⟩, mem_popLiveKinks.mpr (hq01 ⟨0, hN⟩)⟩⟩
  set fN : ℝ × ℝ → ℝ := fun p ↦ pooledAmplitude q d M p.1 p.2
  set fR : ℝ × ℝ → ℝ := fun w ↦ popAmplitude q d w.1 w.2
  have hne : ((gridPopNonemptyNodes q d M R).image fN ∪
      (gridPopRetestWindows q d M R).image fR).Nonempty :=
    ⟨_, Finset.mem_union_left _ (Finset.mem_image_of_mem fN hroot)⟩
  unfold gridLambdaDet; dsimp only; rw [dite_eq_left hne, Finset.lt_min'_iff]
  intro x hx; rcases Finset.mem_union.mp hx with hxN | hxR
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hxN; rw [mem_gridPopNonemptyNodes] at hp
    exact pooledAmplitude_pos_of_nonempty hM
      (gridPopTree_bounds hM hterm hq hd p hp.1).2.1 hq hd hp.2
  · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hxR
    obtain ⟨_, hlt, _, jstar, hsing⟩ := gridPopRetestWindows_singleton hM hterm hq hd hw
    exact popAmplitude_pos_of_nonempty hlt hq hd ⟨jstar, hsing ▸ Finset.mem_singleton_self jstar⟩

/-- `gridLambdaDet` is bounded above by `gridLambdaMin` whenever $0 < N$. -/
theorem gridLambdaDet_le_gridLambdaMin {N : ℕ} (hN : 0 < N) {q d : Fin N → ℝ} {M R : ℕ}
    (hterm : GridPopTerminates q d M R) (hq01 : ∀ j, q j ∈ Set.Ioo 0 1) :
    gridLambdaDet q d M R ≤ gridLambdaMin q d M R := by
  have hroot : (0, 1) ∈ gridPopNonemptyNodes q d M R := mem_gridPopNonemptyNodes.mpr
    ⟨gridPopTree_mem_root hterm, ⟨⟨0, hN⟩, mem_popLiveKinks.mpr (hq01 ⟨0, hN⟩)⟩⟩
  set fN : ℝ × ℝ → ℝ := fun p ↦ pooledAmplitude q d M p.1 p.2
  set fR : ℝ × ℝ → ℝ := fun w ↦ popAmplitude q d w.1 w.2
  have hneN : ((gridPopNonemptyNodes q d M R).image fN).Nonempty :=
    ⟨_, Finset.mem_image_of_mem fN hroot⟩
  have hneU : ((gridPopNonemptyNodes q d M R).image fN ∪
      (gridPopRetestWindows q d M R).image fR).Nonempty :=
    hneN.mono Finset.subset_union_left
  unfold gridLambdaDet gridLambdaMin; dsimp only
  rw [dite_eq_left hneU, dite_eq_left hneN]
  exact Finset.min'_subset hneN Finset.subset_union_left

/-- `gridLambdaDet` bounds `pooledAmplitude` from below at every non-empty node. -/
theorem gridLambdaDet_le_node {N : ℕ} {q d : Fin N → ℝ} {M R : ℕ}
    {α β : ℝ} (hnode : (α, β) ∈ gridPopTree q d M R) (hV : (popLiveKinks q α β).Nonempty) :
    gridLambdaDet q d M R ≤ pooledAmplitude q d M α β := by
  set fN : ℝ × ℝ → ℝ := fun p ↦ pooledAmplitude q d M p.1 p.2
  set fR : ℝ × ℝ → ℝ := fun w ↦ popAmplitude q d w.1 w.2
  have hmem : fN (α, β) ∈ (gridPopNonemptyNodes q d M R).image fN ∪
      (gridPopRetestWindows q d M R).image fR :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem fN (mem_gridPopNonemptyNodes.mpr ⟨hnode, hV⟩))
  unfold gridLambdaDet; dsimp only; rw [dite_eq_left ⟨_, hmem⟩]; exact Finset.min'_le _ _ hmem

/-- `gridLambdaDet` bounds `popAmplitude` from below on every Case B re-test window. -/
theorem gridLambdaDet_le_retest {N : ℕ} {q d : Fin N → ℝ} {M R : ℕ}
    {w : ℝ × ℝ} (hw : w ∈ gridPopRetestWindows q d M R) :
    gridLambdaDet q d M R ≤ popAmplitude q d w.1 w.2 := by
  set fN : ℝ × ℝ → ℝ := fun p ↦ pooledAmplitude q d M p.1 p.2
  set fR : ℝ × ℝ → ℝ := fun w ↦ popAmplitude q d w.1 w.2
  have hmem : fR w ∈ (gridPopNonemptyNodes q d M R).image fN ∪
      (gridPopRetestWindows q d M R).image fR :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem fR hw)
  unfold gridLambdaDet; dsimp only; rw [dite_eq_left ⟨_, hmem⟩]; exact Finset.min'_le _ _ hmem

/-- The re-test sub-window gap on $w = (\alpha', \beta')$ with $R$-grid: difference between
$\Lambda(\alpha', \beta')$ and the maximum sub-window amplitude over proper ordered $R$-grid pairs
$(i, j) \ne (0, R - 1)$ (or $\Lambda(\alpha', \beta')$ when $R = 2$). -/
def retestWindowGap {N : ℕ} (q d : Fin N → ℝ) (R : ℕ) (α' β' : ℝ) : ℝ :=
  if hR : 2 ≤ R then
    let proper := (gridIndexPairs R).erase (⟨0, by omega⟩, ⟨R - 1, by omega⟩)
    popAmplitude q d α' β' -
      if hp : proper.Nonempty then
        proper.sup' hp fun p ↦
          popAmplitude q d (rescaledGridPoint α' β' R p.1) (rescaledGridPoint α' β' R p.2)
      else 0
  else 0

/-- Definitional unfolding lemma for `retestWindowGap`. -/
theorem retestWindowGap_def {N : ℕ} (q d : Fin N → ℝ) (R : ℕ) (α' β' : ℝ) :
    retestWindowGap q d R α' β' =
      if hR : 2 ≤ R then
        let proper := (gridIndexPairs R).erase (⟨0, by omega⟩, ⟨R - 1, by omega⟩)
        popAmplitude q d α' β' -
          if hp : proper.Nonempty then
            proper.sup' hp fun p ↦
              popAmplitude q d (rescaledGridPoint α' β' R p.1) (rescaledGridPoint α' β' R p.2)
          else 0
      else 0 := by rfl

/-- The re-test gap constant $\iota^{M,R}_{\mathrm{rt}}$: minimum over Case B re-test windows of
`retestWindowGap` (or $1$ if no Case B re-test window exists). -/
def gridRetestGapIota {N : ℕ} (q d : Fin N → ℝ) (M R : ℕ) : ℝ :=
  let gaps := (gridPopRetestWindows q d M R).image fun w ↦ retestWindowGap q d R w.1 w.2
  if h : gaps.Nonempty then gaps.min' h else 1

/-- Definitional unfolding lemma for `gridRetestGapIota`. -/
theorem gridRetestGapIota_def {N : ℕ} (q d : Fin N → ℝ) (M R : ℕ) :
    gridRetestGapIota q d M R =
      let gaps := (gridPopRetestWindows q d M R).image fun w ↦ retestWindowGap q d R w.1 w.2
      if h : gaps.Nonempty then gaps.min' h else 1 := by rfl

/-- Strict positivity $\iota^{M,R}_{\mathrm{rt}} > 0$ for all $M, R \ge 2$. -/
theorem gridRetestGapIota_pos {N : ℕ} {q d : Fin N → ℝ} {M R : ℕ}
    (hM : 2 ≤ M) (hR : 2 ≤ R) (hterm : GridPopTerminates q d M R)
    (hq : StrictMono q) (hd : ∀ j, d j ≠ 0) : 0 < gridRetestGapIota q d M R := by
  unfold gridRetestGapIota; dsimp only; split_ifs with h
  · rw [Finset.lt_min'_iff]; intro x hx; obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨_, hlt, _, jstar, hsing⟩ := gridPopRetestWindows_singleton hM hterm hq hd hw
    have hfull_pos :=
      popAmplitude_pos_of_nonempty hlt hq hd ⟨jstar, hsing ▸ Finset.mem_singleton_self jstar⟩
    have hsing_res := pooledArgmax_singleton hR hlt hq hd hsing
    rw [retestWindowGap, dite_eq_left hR]; dsimp only; split_ifs with hp
    · rw [sub_pos, Finset.sup'_lt_iff]; intro p hp_mem
      obtain ⟨hp_ne, hp_in⟩ := Finset.mem_erase.mp hp_mem
      refine lt_of_le_of_ne
        (hsing_res.2.2.1 ▸ popAmplitude_subwindow_le_pooledAmplitude q d hR hlt hp_in)
        fun heq ↦ hp_ne (Finset.mem_singleton.mp
          (hsing_res.2.2.2.2 ▸ mem_attainingGridPairs.mpr ⟨hp_in, heq.trans hsing_res.2.2.1.symm⟩))
    · linarith
  · norm_num

/-- On every Case B re-test window $w = (\alpha', \beta')$, every proper ordered $R$-grid pair
$(i, j) \ne (0, R - 1)$ has sub-window amplitude at most
$\Lambda(\alpha', \beta') - \iota^{M,R}_{\mathrm{rt}}$. -/
theorem popAmplitude_retest_subwindow_le_sub_gridRetestGapIota {N : ℕ} {q d : Fin N → ℝ}
    {M R : ℕ} (hR : 2 ≤ R) {w : ℝ × ℝ} (hw : w ∈ gridPopRetestWindows q d M R)
    {p : Fin R × Fin R} (hp : p ∈ gridIndexPairs R)
    (hne : p ≠ (⟨0, by omega⟩, ⟨R - 1, by omega⟩)) :
    popAmplitude q d (rescaledGridPoint w.1 w.2 R p.1) (rescaledGridPoint w.1 w.2 R p.2) ≤
      popAmplitude q d w.1 w.2 - gridRetestGapIota q d M R := by
  set f : ℝ × ℝ → ℝ := fun u ↦ retestWindowGap q d R u.1 u.2
  have hmem := Finset.mem_image_of_mem f hw
  have hiota : gridRetestGapIota q d M R ≤ f w := by
    unfold gridRetestGapIota; dsimp only; rw [dite_eq_left ⟨_, hmem⟩]; exact Finset.min'_le _ _ hmem
  set proper := (gridIndexPairs R).erase (⟨0, by omega⟩, ⟨R - 1, by omega⟩)
  have hp_er : p ∈ proper := Finset.mem_erase.mpr ⟨hne, hp⟩
  have hpne : proper.Nonempty := ⟨p, hp_er⟩
  have hgap : f w = popAmplitude q d w.1 w.2 -
      proper.sup' hpne fun r ↦
        popAmplitude q d (rescaledGridPoint w.1 w.2 R r.1) (rescaledGridPoint w.1 w.2 R r.2) := by
    dsimp only [f]; rw [retestWindowGap, dite_eq_left hR]; dsimp only
    exact congrArg _ (dite_eq_left hpne)
  linarith [Finset.le_sup' (f := fun r : Fin R × Fin R ↦
    popAmplitude q d (rescaledGridPoint w.1 w.2 R r.1) (rescaledGridPoint w.1 w.2 R r.2)) hp_er]

/-- Uniform perturbation stability across all attaining node--pair combinations
$((\alpha, \beta), (i, j))$ with $(\alpha, \beta) \in \mathcal{T}_{M,R}(g)$ non-empty and
$(i, j) \in \mathcal{P}^*(\alpha, \beta)$: there exist uniform constants
$\varkappa, \varrho_0, \varsigma_0, C_L > 0$ (with $\varrho_0 \le 1/2$) giving curvature,
relative interior margin, amplitude bounds, and endpoint-perturbation stability simultaneously for
every attaining sub-window $(\gamma_i, \gamma_j)$. -/
theorem gridAttainingPair_conseq {N : ℕ} {q d : Fin N → ℝ} {M R : ℕ}
    (hN : 0 < N) (hM : 2 ≤ M) (hterm : GridPopTerminates q d M R)
    (hnondeg : GridPopNonDegenerate q d M R) (hq : StrictMono q) (hq01 : ∀ j, q j ∈ Set.Ioo 0 1)
    (hd : ∀ j, d j ≠ 0) :
    ∃ ϰ > 0, ∃ ϱ₀ > 0, ϱ₀ ≤ 1 / 2 ∧ ∃ ς₀ > 0, ∃ C_L > 0,
      ∀ α β : ℝ, (α, β) ∈ gridPopTree q d M R → (popLiveKinks q α β).Nonempty →
        ∀ p ∈ attainingGridPairs q d M α β,
          let γ₁ := rescaledGridPoint α β M p.1
          let γ₂ := rescaledGridPoint α β M p.2
          let V := popLiveKinks q γ₁ γ₂
          let c := pooledArgmax q d M α β
          γ₁ < γ₂ ∧ V.Nonempty ∧ c ∈ Set.Ioo γ₁ γ₂ ∧
            ϱ₀ * (γ₂ - γ₁) ≤ min (c - γ₁) (γ₂ - c) ∧
            gridLambdaMin q d M R ≤ |popProfileSubset q d V γ₁ γ₂ c| ∧
            |popProfileSubset q d V γ₁ γ₂ c| ≤ gridLambdaMax q d M R ∧
            (∀ γ₁' γ₂' : ℝ, |γ₁' - γ₁| + |γ₂' - γ₂| < ς₀ →
              γ₁' < γ₂' ∧ (∀ j ∈ V, γ₁' < q j ∧ q j < γ₂') ∧
              ∃ c' ∈ Set.Ioo γ₁' γ₂',
                (∀ v ∈ Set.Ioo γ₁' γ₂', |popProfileSubset q d V γ₁' γ₂' v| ≤
                  |popProfileSubset q d V γ₁' γ₂' c'|) ∧
                (∀ v ∈ Set.Ioo γ₁' γ₂',
                  |popProfileSubset q d V γ₁' γ₂' v| = |popProfileSubset q d V γ₁' γ₂' c'| →
                    v = c') ∧
                |c' - c| ≤ C_L * (|γ₁' - γ₁| + |γ₂' - γ₂|) ∧
                (1 / 2) * |popProfileSubset q d V γ₁ γ₂ c| ≤
                  |popProfileSubset q d V γ₁' γ₂' c'| ∧
                (∀ v ∈ Set.Ioo γ₁' γ₂', (1 / 2) * ϰ * (v - c') ^ 2 ≤
                  |popProfileSubset q d V γ₁' γ₂' c'| - |popProfileSubset q d V γ₁' γ₂' v|) ∧
                (1 / 2) * (min (c - γ₁) (γ₂ - c) / (γ₂ - γ₁)) * (γ₂' - γ₁') ≤
                  min (c' - γ₁') (γ₂' - c')) := by
  classical
  set T_att : Finset ((ℝ × ℝ) × (Fin M × Fin M)) :=
    ((gridPopNonemptyNodes q d M R) ×ˢ (gridIndexPairs M)).filter fun t ↦
      t.2 ∈ attainingGridPairs q d M t.1.1 t.1.2
  have hroot : (0, 1) ∈ gridPopNonemptyNodes q d M R := mem_gridPopNonemptyNodes.mpr
    ⟨gridPopTree_mem_root hterm, ⟨⟨0, hN⟩, mem_popLiveKinks.mpr (hq01 ⟨0, hN⟩)⟩⟩
  obtain ⟨p_root, hp_root⟩ := attainingGridPairs_nonempty hM (by norm_num : (0 : ℝ) < 1) hq hd
    ⟨⟨0, hN⟩, mem_popLiveKinks.mpr (hq01 ⟨0, hN⟩)⟩
  have hT_ne : T_att.Nonempty := ⟨((0, 1), p_root),
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨hroot, (mem_attainingGridPairs.mp hp_root).1⟩, hp_root⟩⟩
  have ht_prop : ∀ t : {t // t ∈ T_att},
      ∃ ϰ > 0, ∃ ϱ > 0, ϱ ≤ 1 / 2 ∧ ∃ ς₀ > 0, ∃ C_L > 0,
        let γ₁ := rescaledGridPoint t.1.1.1 t.1.1.2 M t.1.2.1
        let γ₂ := rescaledGridPoint t.1.1.1 t.1.1.2 M t.1.2.2
        let V := popLiveKinks q γ₁ γ₂
        let c := pooledArgmax q d M t.1.1.1 t.1.1.2
        γ₁ < γ₂ ∧ V.Nonempty ∧ c ∈ Set.Ioo γ₁ γ₂ ∧
          ϱ * (γ₂ - γ₁) ≤ min (c - γ₁) (γ₂ - c) ∧
          gridLambdaMin q d M R ≤ |popProfileSubset q d V γ₁ γ₂ c| ∧
          |popProfileSubset q d V γ₁ γ₂ c| ≤ gridLambdaMax q d M R ∧
          (∀ γ₁' γ₂' : ℝ, |γ₁' - γ₁| + |γ₂' - γ₂| < ς₀ →
            γ₁' < γ₂' ∧ (∀ j ∈ V, γ₁' < q j ∧ q j < γ₂') ∧
            ∃ c' ∈ Set.Ioo γ₁' γ₂',
              (∀ v ∈ Set.Ioo γ₁' γ₂', |popProfileSubset q d V γ₁' γ₂' v| ≤
                |popProfileSubset q d V γ₁' γ₂' c'|) ∧
              (∀ v ∈ Set.Ioo γ₁' γ₂',
                |popProfileSubset q d V γ₁' γ₂' v| = |popProfileSubset q d V γ₁' γ₂' c'| →
                  v = c') ∧
              |c' - c| ≤ C_L * (|γ₁' - γ₁| + |γ₂' - γ₂|) ∧
              (1 / 2) * |popProfileSubset q d V γ₁ γ₂ c| ≤
                |popProfileSubset q d V γ₁' γ₂' c'| ∧
              (∀ v ∈ Set.Ioo γ₁' γ₂', (1 / 2) * ϰ * (v - c') ^ 2 ≤
                |popProfileSubset q d V γ₁' γ₂' c'| - |popProfileSubset q d V γ₁' γ₂' v|) ∧
              (1 / 2) * (min (c - γ₁) (γ₂ - c) / (γ₂ - γ₁)) * (γ₂' - γ₁') ≤
                min (c' - γ₁') (γ₂' - c')) := by
    rintro ⟨⟨⟨α, β⟩, p⟩, ht⟩
    obtain ⟨hp_prod, hp_att⟩ := Finset.mem_filter.mp ht
    obtain ⟨hp_node, hp_grid⟩ := Finset.mem_product.mp hp_prod
    obtain ⟨hp_tree, hp_V⟩ := mem_gridPopNonemptyNodes.mp hp_node
    obtain ⟨_, hαβ, _⟩ := gridPopTree_bounds hM hterm hq hd (α, β) hp_tree
    have hlt := rescaledGridPoint_strictMono hαβ hM (mem_gridIndexPairs.mp hp_grid)
    set γ₁ := rescaledGridPoint α β M p.1; set γ₂ := rescaledGridPoint α β M p.2
    set V := popLiveKinks q γ₁ γ₂; set c := pooledArgmax q d M α β
    obtain ⟨hVsub, hc_sub, hval_eq, _, huniq_sub⟩ :=
      attainingGridPair_unique_max hM hterm hnondeg hq hd hp_tree hp_V hp_att
    have hamp_eq : popAmplitude q d γ₁ γ₂ = pooledAmplitude q d M α β :=
      (mem_attainingGridPairs.mp hp_att).2
    have hprof_eq : popProfileSubset q d V γ₁ γ₂ = popProfile q d γ₁ γ₂ :=
      funext fun v ↦ (popProfile_def q d γ₁ γ₂ v).symm
    have hpos_val : 0 < |popProfileSubset q d V γ₁ γ₂ c| := by
      rw [← popProfile_def, hval_eq, hamp_eq]
      exact pooledAmplitude_pos_of_nonempty hM hαβ hq hd hp_V
    have hmax_le : ∀ v ∈ Set.Ioo γ₁ γ₂,
        |popProfileSubset q d V γ₁ γ₂ v| ≤ |popProfileSubset q d V γ₁ γ₂ c| := fun v hv ↦ by
      rw [← popProfile_def, ← popProfile_def, hval_eq]
      exact le_csSup (popProfile_bddAbove q d hlt) (Set.mem_image_of_mem _ hv)
    have huniq_v : ∀ v ∈ Set.Ioo γ₁ γ₂,
        |popProfileSubset q d V γ₁ γ₂ v| = |popProfileSubset q d V γ₁ γ₂ c| → v = c :=
      fun v hv hveq ↦ huniq_sub v hv (by rw [← hval_eq, popProfile_def]; exact hveq)
    have hderiv2 : deriv (deriv (fun v ↦ |popProfileSubset q d V γ₁ γ₂ v|)) c < 0 := by
      rw [hprof_eq]; exact (hnondeg α β hp_tree hp_V).2 p hp_att
    obtain ⟨ϰ, hϰ, ς₀, hς₀, C_L, hCL, _, hpert⟩ :=
      popProfileSubset_conseq hlt V (fun j hj ↦ mem_popLiveKinks.mp hj) hc_sub hmax_le huniq_v
        hpos_val hderiv2
    set ϱ : ℝ := min (c - γ₁) (γ₂ - c) / (γ₂ - γ₁)
    have hden : 0 < γ₂ - γ₁ := sub_pos.mpr hlt
    have hϱ_pos : 0 < ϱ := div_pos (lt_min (sub_pos.mpr hc_sub.1) (sub_pos.mpr hc_sub.2)) hden
    have hϱ_half : ϱ ≤ 1 / 2 := by
      dsimp only [ϱ]; rw [div_le_iff₀ hden]
      linarith [min_le_left (c - γ₁) (γ₂ - c), min_le_right (c - γ₁) (γ₂ - c)]
    have hval_lo : gridLambdaMin q d M R ≤ |popProfileSubset q d V γ₁ γ₂ c| := by
      rw [← popProfile_def, hval_eq, hamp_eq]; exact gridLambdaMin_le_pooledAmplitude hp_tree hp_V
    have hval_hi : |popProfileSubset q d V γ₁ γ₂ c| ≤ gridLambdaMax q d M R := by
      rw [← popProfile_def, hval_eq, hamp_eq]; exact pooledAmplitude_le_gridLambdaMax hp_tree hp_V
    exact ⟨ϰ, hϰ, ϱ, hϱ_pos, hϱ_half, ς₀, hς₀, C_L, hCL, hlt, hVsub, hc_sub,
      by dsimp only [ϱ]; rw [div_mul_cancel₀ _ hden.ne'], hval_lo, hval_hi, hpert⟩
  choose fϰ hfϰ fϱ hfϱ fϱ_half fς hfς fCL hfCL hspec using ht_prop
  have hT_att : T_att.attach.Nonempty := Finset.attach_nonempty_iff.mpr hT_ne
  obtain ⟨t₀, ht₀⟩ := id hT_att
  let ϰ := T_att.attach.inf' hT_att fϰ
  let ϱ₀ := T_att.attach.inf' hT_att fϱ
  let ς₀ := T_att.attach.inf' hT_att fς
  let C_L := T_att.attach.sup' hT_att fCL
  have hϰ_pos : 0 < ϰ := (Finset.lt_inf'_iff _).mpr fun t _ ↦ hfϰ t
  have hϱ_pos : 0 < ϱ₀ := (Finset.lt_inf'_iff _).mpr fun t _ ↦ hfϱ t
  have hϱ_half : ϱ₀ ≤ 1 / 2 := (Finset.inf'_le fϱ ht₀).trans (fϱ_half t₀)
  have hς_pos : 0 < ς₀ := (Finset.lt_inf'_iff _).mpr fun t _ ↦ hfς t
  have hCL_pos : 0 < C_L := (hfCL t₀).trans_le (Finset.le_sup' fCL ht₀)
  refine ⟨ϰ, hϰ_pos, ϱ₀, hϱ_pos, hϱ_half, ς₀, hς_pos, C_L, hCL_pos,
    fun α β hnode hV p hp ↦ ?_⟩
  have ht : ((α, β), p) ∈ T_att := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨mem_gridPopNonemptyNodes.mpr ⟨hnode, hV⟩, (mem_attainingGridPairs.mp hp).1⟩, hp⟩
  let ts : {t // t ∈ T_att} := ⟨((α, β), p), ht⟩
  have hϰ_le : ϰ ≤ fϰ ts := Finset.inf'_le fϰ (Finset.mem_attach _ ts)
  have hϱ_le : ϱ₀ ≤ fϱ ts := Finset.inf'_le fϱ (Finset.mem_attach _ ts)
  have hς_le : ς₀ ≤ fς ts := Finset.inf'_le fς (Finset.mem_attach _ ts)
  have hCL_ge : fCL ts ≤ C_L := Finset.le_sup' fCL (Finset.mem_attach _ ts)
  obtain ⟨hlt, hVsub, hc_sub, hmarg, hlo, hhi, hpert⟩ := hspec ts
  refine ⟨hlt, hVsub, hc_sub,
    (mul_le_mul_of_nonneg_right hϱ_le (sub_pos.mpr hlt).le).trans hmarg, hlo, hhi,
    fun γ₁' γ₂' hbd ↦ ?_⟩
  obtain ⟨h1, h2, c', hc', hmax', huniq', hdrift', hamp', hquad', hmarg'⟩ :=
    hpert γ₁' γ₂' (hbd.trans_le hς_le)
  exact ⟨h1, h2, c', hc', hmax', huniq',
    hdrift'.trans (mul_le_mul_of_nonneg_right hCL_ge (add_nonneg (abs_nonneg _) (abs_nonneg _))),
    hamp', fun v hv ↦ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hϰ_le (by norm_num : (0 : ℝ) ≤ 1 / 2))
      (sq_nonneg _)).trans (hquad' v hv), hmarg'⟩

end GridAssumptionsAndConstants

section TwoPointNonDegeneracy

/-- At $M = 2$, the attaining pair set $\mathcal{P}^*(\alpha, \beta)$ is `{(0, 1)}`. -/
theorem attainingGridPairs_two_eq {N : ℕ} (q d : Fin N → ℝ) (α β : ℝ) :
    attainingGridPairs q d 2 α β = {(⟨0, by omega⟩, ⟨1, by omega⟩)} := by
  ext p; rw [mem_attainingGridPairs, gridIndexPairs_two, Finset.mem_singleton]
  refine ⟨fun h ↦ h.1, ?_⟩; rintro rfl
  exact ⟨rfl, by rw [rescaledGridPoint_zero α β (by omega), rescaledGridPoint_last α β le_rfl,
    pooledAmplitude_two_eq]⟩

/-- At $M = R = 2$, the non-attaining pair gap constant satisfies $\iota = 1$. -/
theorem gridGapIota_two_two_eq_one {N : ℕ} (q d : Fin N → ℝ) : gridGapIota q d 2 2 = 1 := by
  have hempty : nonAttainingGridTriples q d 2 2 = ∅ :=
    Finset.eq_empty_of_forall_notMem fun t ht ↦ by
      rw [nonAttainingGridTriples, Finset.mem_filter, Finset.mem_product, gridIndexPairs_two,
        attainingGridPairs_two_eq] at ht
      exact ht.2 ht.1.2
  unfold gridGapIota; simp [hempty]

/-- At $M = R = 2$, `GridPopNonDegenerate` is equivalent to `PopNonDegenerate`. -/
theorem GridPopNonDegenerate_two_two_iff {N : ℕ} (q d : Fin N → ℝ) :
    GridPopNonDegenerate q d 2 2 ↔ PopNonDegenerate q d := by
  rw [GridPopNonDegenerate_def, PopNonDegenerate_def, gridPopTree_two_two_eq]
  refine ⟨fun h α β hnode hV ↦ ?_, fun h α β hnode hV ↦ ?_⟩
  · obtain ⟨huniq, hderiv⟩ := h α β hnode hV
    refine ⟨fun v hv hveq ↦ ?_, ?_⟩
    · rw [← pooledProfile_two_eq, ← pooledAmplitude_two_eq] at hveq
      rw [← pooledArgmax_two_eq]; exact huniq v hv hveq
    · have h01 := hderiv (⟨0, by omega⟩, ⟨1, by omega⟩)
        (by rw [attainingGridPairs_two_eq]; exact Finset.mem_singleton_self _)
      rwa [rescaledGridPoint_zero α β (by omega), rescaledGridPoint_last α β le_rfl,
        pooledArgmax_two_eq] at h01
  · obtain ⟨huniq, hderiv⟩ := h α β hnode hV
    refine ⟨fun v hv hveq ↦ ?_, fun p hp ↦ ?_⟩
    · rw [pooledProfile_two_eq, pooledAmplitude_two_eq] at hveq
      rw [pooledArgmax_two_eq]; exact huniq v hv hveq
    · rw [attainingGridPairs_two_eq, Finset.mem_singleton] at hp; subst hp
      rwa [rescaledGridPoint_zero α β (by omega), rescaledGridPoint_last α β le_rfl,
        pooledArgmax_two_eq]

end TwoPointNonDegeneracy

end Papers.arxiv_2608_21122

end

end

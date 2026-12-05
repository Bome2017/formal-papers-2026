module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yichen Shen, Mengxin Yu, "Conditional
   Predictive Inference for General Structured Data with Group Symmetries", arXiv:2605.17934
   (v1), https://arxiv.org/abs/2605.17934. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_17934.Hierarchical

/-!
# Cluster Randomized Trials via C-SymmPI (Section 4.2.3)

This module formalizes Section 4.2.3 (`\label{sec:crt}`, `examples.tex:181-231`) of Shen and Yu,
*Conditional Predictive Inference for General Structured Data with Group Symmetries*
(`arXiv:2605.17934v1`), under standard Lean axioms. For the finite-cluster singleton
counterexample and intended-domain joint non-vacuity witnesses, see
`Papers.arxiv_2605_17934.CRTExamples`.

## Main declarations

* `CRTIndividual`, `crtIndivY1`, `crtIndivY0`, `crtIndivX`, `crtIndivC`, `crtIndivOutcome`,
  `crtIndivScore`, `crtIndivEffect`, `crtIndivPotentialSet`, `crtIndivEffectSet`,
  `mem_crtIndivEffectSet_iff`: individual-level CRT data tuples `(Y(1), Y(0), X, C)`, residual
  scores, individual treatment effect `Y(1) - Y(0)`, potential-outcome interval $\hat{C}_{mn}$, and
  treatment-effect interval $T^{\mathrm{C\text{-}SymmPI}}$.
* `clusterSubset`, `isWithinClusterExchangeable_clusterSubset`,
  `isBetweenClusterExchangeable_clusterSubset`: subset projection preserving two-layer
  exchangeability on $\mathcal{I}_{a^\star} \cup \{m\}$.
* `crtIndivObj`, `crtFullIndivObj`, `crtIndivObj_eq_crtFullIndivObj_of_size_one`,
  `crtIndiv_near_conditional_coverage`, `crtIndiv_near_conditional_coverage_of_indep`,
  `crtIndiv_singleton_near_conditional_coverage`: singleton-extracted and full-cluster objectives
  and sharp coverage repairs (including independent treatment assignment $A \perp Z$).
* `CRTClusterTuple`, `crtClusterY1`, `crtClusterY0`, `crtClusterX`, `crtClusterC`,
  `crtClusterOutcome`, `crtClusterAvg`, `crtClusterTotalAvg`, `crtClusterScore`,
  `crtClusterEffect`, `crtClusterObj`, `crtClusterPotentialSet`, `crtClusterEffectSet`,
  `mem_crtClusterEffectSet_iff`, `crtCluster_near_conditional_coverage`,
  `crtCluster_near_conditional_coverage_of_hierarchical`: cluster-level CRT aggregation relaxing
  within-cluster exchangeability, deduced from `projCSymmpi_near_conditional_coverage`.

## Source correspondence

* Section 4.2.3 (`examples.tex:181-231`): all individual- and cluster-level
  CRT definitions and coverage guarantees (with counterexample and joint witnesses in
  `Papers.arxiv_2605_17934.CRTExamples`).
-/

public section

namespace Papers.arxiv_2605_17934

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal

/-! ### Section 1: Subset Projection of Two-Layer Exchangeable Clusters -/

/-- Reindexing a `HierarchicalData K Z₀` family along an embedding `ι : Fin r ↪ Fin K`, used to
extract the calibration clusters $\mathcal{I}_{a^\star}$ together with the target cluster $m$. -/
def clusterSubset {K r : ℕ} {Z₀ : Type*} (ι : Fin r ↪ Fin K) (z : HierarchicalData K Z₀) :
    HierarchicalData r Z₀ := fun j ↦ z (ι j)

theorem clusterSubset_def {K r : ℕ} {Z₀ : Type*} (ι : Fin r ↪ Fin K)
    (z : HierarchicalData K Z₀) : clusterSubset ι z = fun j ↦ z (ι j) := by
  unfold clusterSubset; rfl

@[simp, grind =]
theorem clusterSubset_apply {K r : ℕ} {Z₀ : Type*} (ι : Fin r ↪ Fin K)
    (z : HierarchicalData K Z₀) (j : Fin r) : clusterSubset ι z j = z (ι j) := by
  unfold clusterSubset; rfl

theorem measurable_clusterSubset {K r : ℕ} {Z₀ : Type*} [MeasurableSpace Z₀]
    (ι : Fin r ↪ Fin K) : Measurable (clusterSubset (Z₀ := Z₀) ι) :=
  Measurable.of_eval fun j ↦ measurable_pi_apply (ι j)

private theorem measurable_of_sigma_crt {α W : Type*} {β : α → Type*}
    [∀ a, MeasurableSpace (β a)] [MeasurableSpace W] {f : Sigma β → W}
    (hf : ∀ a, Measurable (fun v : β a ↦ f ⟨a, v⟩)) : Measurable f := fun _ hs ↦
  MeasurableSpace.measurableSet_iInf.mpr fun a ↦ MeasurableSpace.map_def.mpr ((hf a) hs)

/-- Lifting a within-cluster permutation family along an injective embedding `ι : Fin r ↪ Fin K`
by acting identically outside the range of `ι`. -/
private noncomputable def liftWithinPerm {K r : ℕ} (ι : Fin r ↪ Fin K)
    (σ : (m : ℕ) → Fin r → Equiv.Perm (Fin m)) : (m : ℕ) → Fin K → Equiv.Perm (Fin m) :=
  fun m i ↦ if h : ∃ j : Fin r, ι j = i then σ m (Classical.choose h) else 1

private theorem liftWithinPerm_apply_emb {K r : ℕ} (ι : Fin r ↪ Fin K)
    (σ : (m : ℕ) → Fin r → Equiv.Perm (Fin m)) (m : ℕ) (j : Fin r) :
    liftWithinPerm ι σ m (ι j) = σ m j := by
  have hex : ∃ j' : Fin r, ι j' = ι j := ⟨j, rfl⟩
  dsimp only [liftWithinPerm]
  rw [dite_eq_left hex, ι.injective (Classical.choose_spec hex)]

/-- Subset projection preserves within-cluster exchangeability (`IsWithinClusterExchangeable`). -/
theorem isWithinClusterExchangeable_clusterSubset {K r : ℕ} {Z₀ : Type*} [MeasurableSpace Z₀]
    {P : Measure (HierarchicalData K Z₀)} (hwithin : IsWithinClusterExchangeable P)
    (ι : Fin r ↪ Fin K) :
    IsWithinClusterExchangeable (P.map (clusterSubset ι)) := by
  rw [isWithinClusterExchangeable_def] at hwithin ⊢
  intro σ
  rw [Measure.map_map (measurable_withinClusterAction σ) (measurable_clusterSubset ι)]
  have hcomm : withinClusterAction (Z₀ := Z₀) σ ∘ clusterSubset ι =
      clusterSubset ι ∘ withinClusterAction (liftWithinPerm ι σ) := by
    funext z j
    rw [Function.comp_apply, Function.comp_apply, withinClusterAction_apply, clusterSubset_apply,
      clusterSubset_apply, withinClusterAction_apply]
    exact Sigma.ext rfl (heq_of_eq (by rw [liftWithinPerm_apply_emb]))
  rw [hcomm, ← Measure.map_map (measurable_clusterSubset ι) (measurable_withinClusterAction _),
    hwithin (liftWithinPerm ι σ)]

/-- Extending a permutation on `Fin r` along an embedding `ι : Fin r ↪ Fin K` via
`Equiv.Perm.extendDomain`. -/
private noncomputable def liftBetweenPerm {K r : ℕ} (ι : Fin r ↪ Fin K)
    (π : Equiv.Perm (Fin r)) : Equiv.Perm (Fin K) :=
  π.extendDomain (Equiv.ofInjective ι ι.injective)

private theorem liftBetweenPerm_inv_emb {K r : ℕ} (ι : Fin r ↪ Fin K)
    (π : Equiv.Perm (Fin r)) (j : Fin r) :
    (liftBetweenPerm ι π)⁻¹ (ι j) = ι (π⁻¹ j) := by
  rw [Equiv.Perm.inv_eq_iff_eq]
  have h : liftBetweenPerm ι π (ι (π⁻¹ j)) = ι (π (π⁻¹ j)) :=
    Equiv.Perm.extendDomain_apply_image π (Equiv.ofInjective ι ι.injective) (π⁻¹ j)
  simpa using h.symm

/-- Subset projection preserves between-cluster exchangeability (`IsBetweenClusterExchangeable`). -/
theorem isBetweenClusterExchangeable_clusterSubset {K r : ℕ} {Z₀ : Type*} [MeasurableSpace Z₀]
    {P : Measure (HierarchicalData K Z₀)} (hbetween : IsBetweenClusterExchangeable P)
    (ι : Fin r ↪ Fin K) :
    IsBetweenClusterExchangeable (P.map (clusterSubset ι)) := by
  rw [isBetweenClusterExchangeable_def, isDistInvariant_def] at hbetween ⊢
  intro π
  rw [Measure.map_map (measurable_permAction π) (measurable_clusterSubset ι)]
  have hcomm : permAction (Z₀ := ClusterData Z₀) π ∘ clusterSubset (Z₀ := Z₀) ι =
      clusterSubset (Z₀ := Z₀) ι ∘
        permAction (Z₀ := ClusterData Z₀) (liftBetweenPerm ι π) := by
    funext z j
    simp [clusterSubset_apply, permAction_apply, liftBetweenPerm_inv_emb]
  rw [hcomm, ← Measure.map_map (measurable_clusterSubset ι) (measurable_permAction _),
    hbetween (liftBetweenPerm ι π)]

/-! ### Section 2: Individual-Level CRT Data, Scores, and Effect Sets (`sec:crt`) -/

/-- Individual-level complete CRT record $(Y_{ij}(1), Y_{ij}(0), X_{ij}, C_i)$ encoded on standard
product types so product and singleton measurability hold automatically. -/
abbrev CRTIndividual (𝒳 𝒞 : Type*) : Type _ := (ℝ × ℝ) × (𝒳 × 𝒞)

/-- Potential outcome $Y_{ij}(1)$ under treatment (`a = true`) for an individual CRT record. -/
@[simp, grind =] def crtIndivY1 {𝒳 𝒞 : Type*} (u : CRTIndividual 𝒳 𝒞) : ℝ := u.1.1
/-- Potential outcome $Y_{ij}(0)$ under control (`a = false`) for an individual CRT record. -/
@[simp, grind =] def crtIndivY0 {𝒳 𝒞 : Type*} (u : CRTIndividual 𝒳 𝒞) : ℝ := u.1.2
/-- Individual-level covariate $X_{ij}$ for an individual CRT record. -/
@[simp, grind =] def crtIndivX {𝒳 𝒞 : Type*} (u : CRTIndividual 𝒳 𝒞) : 𝒳 := u.2.1
/-- Cluster-level covariate $C_i$ for an individual CRT record. -/
@[simp, grind =] def crtIndivC {𝒳 𝒞 : Type*} (u : CRTIndividual 𝒳 𝒞) : 𝒞 := u.2.2

/-- Potential outcome $Y_{ij}(a)$ selected by treatment indicator `a : Bool` (`true = 1`,
`false = 0`). -/
@[simp, grind =]
def crtIndivOutcome {𝒳 𝒞 : Type*} (a : Bool) (u : CRTIndividual 𝒳 𝒞) : ℝ :=
  if a then u.1.1 else u.1.2

theorem crtIndivOutcome_apply {𝒳 𝒞 : Type*} (a : Bool) (u : CRTIndividual 𝒳 𝒞) :
    crtIndivOutcome a u = if a then u.1.1 else u.1.2 := by
  unfold crtIndivOutcome; rfl

theorem measurable_crtIndivOutcome {𝒳 𝒞 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒞]
    (a : Bool) : Measurable (crtIndivOutcome (𝒳 := 𝒳) (𝒞 := 𝒞) a) := by
  cases a
  · exact measurable_snd.comp measurable_fst
  · exact measurable_fst.comp measurable_fst

/-- Individual treatment effect $\Delta_{ij} = Y_{ij}(1) - Y_{ij}(0)$. -/
@[simp, grind =]
def crtIndivEffect {𝒳 𝒞 : Type*} (u : CRTIndividual 𝒳 𝒞) : ℝ := u.1.1 - u.1.2

/-- Individual non-conformity score $S_{ij}(a) = |Y_{ij}(a) - \hat{\mu}_a(X_{ij}, C_i)|$. -/
def crtIndivScore {𝒳 𝒞 : Type*} (μhat : Bool → 𝒳 × 𝒞 → ℝ) (a : Bool)
    (u : CRTIndividual 𝒳 𝒞) : ℝ :=
  |crtIndivOutcome a u - μhat a u.2|

theorem crtIndivScore_def {𝒳 𝒞 : Type*} (μhat : Bool → 𝒳 × 𝒞 → ℝ) (a : Bool)
    (u : CRTIndividual 𝒳 𝒞) :
    crtIndivScore μhat a u = |crtIndivOutcome a u - μhat a u.2| := by
  unfold crtIndivScore; rfl

theorem measurable_crtIndivScore {𝒳 𝒞 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒞]
    {μhat : Bool → 𝒳 × 𝒞 → ℝ} (hμ : ∀ a, Measurable (μhat a)) (a : Bool) :
    Measurable (crtIndivScore μhat a) :=
  continuous_abs.measurable.comp ((measurable_crtIndivOutcome a).sub ((hμ a).comp measurable_snd))

/-- Potential-outcome prediction interval
$\hat{C}_{mn}(a^\star) = \{y \in \mathbb{R} : |y - \hat{\mu}_{a^\star}(x, c)| \le t(x, c)\}$. -/
def crtIndivPotentialSet {𝒳 𝒞 : Type*} (μhat : Bool → 𝒳 × 𝒞 → ℝ) (aStar : Bool)
    (t : 𝒳 × 𝒞 → ℝ) (xc : 𝒳 × 𝒞) : Set ℝ :=
  {y : ℝ | |y - μhat aStar xc| ≤ t xc}

theorem mem_crtIndivPotentialSet_iff {𝒳 𝒞 : Type*} (μhat : Bool → 𝒳 × 𝒞 → ℝ) (aStar : Bool)
    (t : 𝒳 × 𝒞 → ℝ) (xc : 𝒳 × 𝒞) (y : ℝ) :
    y ∈ crtIndivPotentialSet μhat aStar t xc ↔ |y - μhat aStar xc| ≤ t xc := Iff.rfl

/-- Treatment-effect prediction set $T^{\mathrm{C\text{-}SymmPI}}(z_{\mathrm{obs}})$ on
`examples.tex:215-219`: $\hat{C}_{mn}(1) - Y_{mn}(0)$ if $A_m = 0$, and $Y_{mn}(1) -
\hat{C}_{mn}(0)$ if $A_m = 1$. -/
def crtIndivEffectSet {𝒳 𝒞 : Type*} (μhat : Bool → 𝒳 × 𝒞 → ℝ) (Am : Bool) (yObs : ℝ)
    (t : 𝒳 × 𝒞 → ℝ) (xc : 𝒳 × 𝒞) : Set ℝ :=
  if Am then {d : ℝ | ∃ y ∈ crtIndivPotentialSet μhat false t xc, d = yObs - y}
  else {d : ℝ | ∃ y ∈ crtIndivPotentialSet μhat true t xc, d = y - yObs}

/-- Exact equivalence between coverage of the individual treatment effect $\Delta_{mn}$ by
`crtIndivEffectSet` and the unobserved residual score inequality
$S_{mn}(1 - A_m) \le \hat{t}_Z(X_{mn}, C_m)$. -/
theorem mem_crtIndivEffectSet_iff {𝒳 𝒞 : Type*} (μhat : Bool → 𝒳 × 𝒞 → ℝ) (Am : Bool)
    (t : 𝒳 × 𝒞 → ℝ) (u : CRTIndividual 𝒳 𝒞) :
    crtIndivEffect u ∈ crtIndivEffectSet μhat Am (crtIndivOutcome Am u) t u.2 ↔
      crtIndivScore μhat (!Am) u ≤ t u.2 := by
  cases Am
  · simp only [crtIndivEffectSet, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
      crtIndivEffect, crtIndivOutcome, crtIndivScore_def, mem_crtIndivPotentialSet_iff,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨y, hy, heq⟩
      have hy_eq : y = u.1.1 := by linarith
      rwa [← hy_eq]
    · intro hle
      exact ⟨u.1.1, hle, rfl⟩
  · simp only [crtIndivEffectSet, ↓reduceIte, Bool.not_true, crtIndivEffect, crtIndivOutcome,
      crtIndivScore_def, mem_crtIndivPotentialSet_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨y, hy, heq⟩
      have hy_eq : y = u.1.2 := by linarith
      rwa [← hy_eq]
    · intro hle
      exact ⟨u.1.2, hle, rfl⟩

/-! ### Section 3: Individual-Level CRT Objectives and Sharp Repairs -/

/-- Singleton-extracted individual CRT pinball objective (`examples.tex:206`), evaluated over `K₁`
calibration clusters (indices `0 .. K₁ - 1` receiving treatment `a* = !Am`) plus the extracted
target individual `(Fin.last K₁, n)` as a singleton cluster. -/
noncomputable def crtIndivObj {K₁ : ℕ} {𝒳 𝒞 : Type*} (μhat : Bool → 𝒳 × 𝒞 → ℝ)
    (aStar : Bool) (α : ℝ) (R : (𝒳 × 𝒞 → ℝ) → ℝ)
    (z : HierarchicalData (K₁ + 1) (CRTIndividual 𝒳 𝒞)) (n : Fin (z (Fin.last K₁)).1)
    (t : 𝒳 × 𝒞 → ℝ) : ℝ :=
  (1 / (K₁ + 1 : ℝ)) *
    ((∑ i : Fin K₁, (1 / ((z i.castSucc).1 : ℝ)) *
        ∑ j : Fin (z i.castSucc).1,
          pinballLoss α (t ((z i.castSucc).2 j).2)
            (crtIndivScore μhat aStar ((z i.castSucc).2 j))) +
      pinballLoss α (t ((z (Fin.last K₁)).2 n).2)
        (crtIndivScore μhat aStar ((z (Fin.last K₁)).2 n))) + R t

theorem crtIndivObj_def {K₁ : ℕ} {𝒳 𝒞 : Type*} (μhat : Bool → 𝒳 × 𝒞 → ℝ)
    (aStar : Bool) (α : ℝ) (R : (𝒳 × 𝒞 → ℝ) → ℝ)
    (z : HierarchicalData (K₁ + 1) (CRTIndividual 𝒳 𝒞)) (n : Fin (z (Fin.last K₁)).1)
    (t : 𝒳 × 𝒞 → ℝ) :
    crtIndivObj μhat aStar α R z n t =
      (1 / (K₁ + 1 : ℝ)) *
        ((∑ i : Fin K₁, (1 / ((z i.castSucc).1 : ℝ)) *
            ∑ j : Fin (z i.castSucc).1,
              pinballLoss α (t ((z i.castSucc).2 j).2)
                (crtIndivScore μhat aStar ((z i.castSucc).2 j))) +
          pinballLoss α (t ((z (Fin.last K₁)).2 n).2)
            (crtIndivScore μhat aStar ((z (Fin.last K₁)).2 n))) + R t := by
  rw [crtIndivObj]

/-- Full-cluster individual CRT pinball objective weighting all $K_1 + 1$ clusters (including all
$N_m$ individuals in the target cluster $m$) symmetrically. -/
noncomputable def crtFullIndivObj {K₁ : ℕ} {𝒳 𝒞 : Type*} (μhat : Bool → 𝒳 × 𝒞 → ℝ)
    (aStar : Bool) (α : ℝ) (R : (𝒳 × 𝒞 → ℝ) → ℝ)
    (z : HierarchicalData (K₁ + 1) (CRTIndividual 𝒳 𝒞)) (t : 𝒳 × 𝒞 → ℝ) : ℝ :=
  (1 / (K₁ + 1 : ℝ)) *
    ∑ i : Fin (K₁ + 1), (1 / ((z i).1 : ℝ)) *
      ∑ j : Fin (z i).1,
        pinballLoss α (t ((z i).2 j).2) (crtIndivScore μhat aStar ((z i).2 j)) + R t

theorem crtFullIndivObj_def {K₁ : ℕ} {𝒳 𝒞 : Type*} (μhat : Bool → 𝒳 × 𝒞 → ℝ)
    (aStar : Bool) (α : ℝ) (R : (𝒳 × 𝒞 → ℝ) → ℝ)
    (z : HierarchicalData (K₁ + 1) (CRTIndividual 𝒳 𝒞)) (t : 𝒳 × 𝒞 → ℝ) :
    crtFullIndivObj μhat aStar α R z t =
      (1 / (K₁ + 1 : ℝ)) *
        ∑ i : Fin (K₁ + 1), (1 / ((z i).1 : ℝ)) *
          ∑ j : Fin (z i).1,
            pinballLoss α (t ((z i).2 j).2) (crtIndivScore μhat aStar ((z i).2 j)) + R t := by
  rw [crtFullIndivObj]

/-- When the target cluster has size `1`, `crtIndivObj` coincides identically with
`crtFullIndivObj`. -/
theorem crtIndivObj_eq_crtFullIndivObj_of_size_one {K₁ : ℕ} {𝒳 𝒞 : Type*}
    (μhat : Bool → 𝒳 × 𝒞 → ℝ) (aStar : Bool) (α : ℝ) (R : (𝒳 × 𝒞 → ℝ) → ℝ)
    (z : HierarchicalData (K₁ + 1) (CRTIndividual 𝒳 𝒞)) (h1 : (z (Fin.last K₁)).1 = 1)
    (n : Fin (z (Fin.last K₁)).1) (t : 𝒳 × 𝒞 → ℝ) :
    crtIndivObj μhat aStar α R z n t = crtFullIndivObj μhat aStar α R z t := by
  rw [crtIndivObj_def, crtFullIndivObj_def, Fin.sum_univ_castSucc]
  have hn0 : (Finset.univ : Finset (Fin (z (Fin.last K₁)).1)) = {n} := by
    ext m
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Fin.ext (by have := m.isLt; have := n.isLt; omega)
  rw [show ((z (Fin.last K₁)).1 : ℝ) = 1 by rw [h1]; norm_num, div_one, one_mul, hn0,
    Finset.sum_singleton]

/-- Guarded target-individual coverage residual $f(X_{mn}, C_m)(\mathbf{1}\{\Delta_{mn} \in T\} -
(1 - \alpha))$ using `clusterLastElem (z (Fin.last K₁)) hz`. -/
noncomputable def crtIndivCovResidual {K₁ : ℕ} {𝒳 𝒞 : Type*} (μhat : Bool → 𝒳 × 𝒞 → ℝ)
    (Am : Bool) (α : ℝ) (t_hat : HierarchicalData (K₁ + 1) (CRTIndividual 𝒳 𝒞) → 𝒳 × 𝒞 → ℝ)
    (f : 𝒳 × 𝒞 → ℝ) (z : HierarchicalData (K₁ + 1) (CRTIndividual 𝒳 𝒞)) : ℝ :=
  if h : 0 < (z (Fin.last K₁)).1 then
    let u := clusterLastElem (z (Fin.last K₁)) h
    f u.2 * (({d : ℝ | d ∈ crtIndivEffectSet μhat Am (crtIndivOutcome Am u) (t_hat z) u.2}.indicator
      (fun _ ↦ (1 : ℝ)) (crtIndivEffect u)) - (1 - α))
  else 0

theorem crtIndivCovResidual_def {K₁ : ℕ} {𝒳 𝒞 : Type*} (μhat : Bool → 𝒳 × 𝒞 → ℝ)
    (Am : Bool) (α : ℝ) (t_hat : HierarchicalData (K₁ + 1) (CRTIndividual 𝒳 𝒞) → 𝒳 × 𝒞 → ℝ)
    (f : 𝒳 × 𝒞 → ℝ) (z : HierarchicalData (K₁ + 1) (CRTIndividual 𝒳 𝒞)) :
    crtIndivCovResidual μhat Am α t_hat f z =
      if h : 0 < (z (Fin.last K₁)).1 then
        let u := clusterLastElem (z (Fin.last K₁)) h
        f u.2 *
          (({d : ℝ | d ∈ crtIndivEffectSet μhat Am (crtIndivOutcome Am u) (t_hat z) u.2}.indicator
            (fun _ ↦ (1 : ℝ)) (crtIndivEffect u)) - (1 - α))
      else 0 := by
  rw [crtIndivCovResidual]

/-- Guarded target-individual interpolation term
$|f(X_{mn}, C_m)| \mathbf{1}\{S_{mn}(1 - A_m) = \hat{t}_Z(X_{mn}, C_m)\}$. -/
noncomputable def crtIndivInterpTerm {K₁ : ℕ} {𝒳 𝒞 : Type*} (μhat : Bool → 𝒳 × 𝒞 → ℝ)
    (Am : Bool) (t_hat : HierarchicalData (K₁ + 1) (CRTIndividual 𝒳 𝒞) → 𝒳 × 𝒞 → ℝ)
    (f : 𝒳 × 𝒞 → ℝ) (z : HierarchicalData (K₁ + 1) (CRTIndividual 𝒳 𝒞)) : ℝ :=
  if h : 0 < (z (Fin.last K₁)).1 then
    let u := clusterLastElem (z (Fin.last K₁)) h
    if crtIndivScore μhat (!Am) u = t_hat z u.2 then |f u.2| else 0
  else 0

theorem crtIndivInterpTerm_def {K₁ : ℕ} {𝒳 𝒞 : Type*} (μhat : Bool → 𝒳 × 𝒞 → ℝ)
    (Am : Bool) (t_hat : HierarchicalData (K₁ + 1) (CRTIndividual 𝒳 𝒞) → 𝒳 × 𝒞 → ℝ)
    (f : 𝒳 × 𝒞 → ℝ) (z : HierarchicalData (K₁ + 1) (CRTIndividual 𝒳 𝒞)) :
    crtIndivInterpTerm μhat Am t_hat f z =
      if h : 0 < (z (Fin.last K₁)).1 then
        let u := clusterLastElem (z (Fin.last K₁)) h
        if crtIndivScore μhat (!Am) u = t_hat z u.2 then |f u.2| else 0
      else 0 := by
  rw [crtIndivInterpTerm]

private theorem crt_to_hier_residual_eq {K₁ : ℕ} {𝒳 𝒞 : Type*} (μhat : Bool → 𝒳 × 𝒞 → ℝ)
    (Am : Bool) (α : ℝ)
    (t_hat : HierarchicalData (K₁ + 1) (CRTIndividual 𝒳 𝒞) → 𝒳 × 𝒞 → ℝ)
    (f : 𝒳 × 𝒞 → ℝ) (z : HierarchicalData (K₁ + 1) (CRTIndividual 𝒳 𝒞)) :
    crtIndivCovResidual μhat Am α t_hat f z =
      if h : 0 < (z (Fin.last K₁)).1 then
        let u := clusterLastElem (z (Fin.last K₁)) h
        f u.2 * ((if crtIndivScore μhat (!Am) u ≤ t_hat z u.2 then (1 : ℝ) else 0) - (1 - α))
      else 0 := by
  unfold crtIndivCovResidual
  by_cases h : 0 < (z (Fin.last K₁)).1
  · rw [dite_eq_left h, dite_eq_left h]
    dsimp only
    by_cases hle : crtIndivScore μhat (!Am) (clusterLastElem (z (Fin.last K₁)) h) ≤
        t_hat z (clusterLastElem (z (Fin.last K₁)) h).2
    · rw [Set.indicator_of_mem (s := {d : ℝ | d ∈ crtIndivEffectSet μhat Am _ (t_hat z) _})
          ((mem_crtIndivEffectSet_iff _ _ _ _).mpr hle), ite_eq_left hle]
    · rw [Set.indicator_of_notMem (s := {d : ℝ | d ∈ crtIndivEffectSet μhat Am _ (t_hat z) _})
          (fun hm ↦ hle ((mem_crtIndivEffectSet_iff _ _ _ _).mp hm)), ite_eq_right hle]
  · rw [dite_eq_right h, dite_eq_right h]

/-- Sharp repair 1 of individual-level CRT: replacing the singleton-extracted objective
`crtIndivObj` with the symmetric full-cluster objective `crtFullIndivObj` over a `(K₁ + 1)`-cluster
law satisfying Assumptions 4.2–4.3 yields the near-conditional coverage guarantee for
`crtIndivEffectSet`. -/
theorem crtIndiv_near_conditional_coverage {K₁ : ℕ} {𝒳 𝒞 : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒞]
    (P : Measure (HierarchicalData (K₁ + 1) (CRTIndividual 𝒳 𝒞)))
    (hpos : ∀ᵐ z ∂P, ∀ i : Fin (K₁ + 1), 0 < (z i).1)
    (μhat : Bool → 𝒳 × 𝒞 → ℝ) (Am : Bool) (α : ℝ)
    {R : (𝒳 × 𝒞 → ℝ) → ℝ} (hR : IsConvexDirDiff R)
    (hwithin : IsWithinClusterExchangeable P) (hbetween : IsBetweenClusterExchangeable P)
    {t_hat : HierarchicalData (K₁ + 1) (CRTIndividual 𝒳 𝒞) → 𝒳 × 𝒞 → ℝ}
    (ht_within : ∀ σ : (m : ℕ) → Fin (K₁ + 1) → Equiv.Perm (Fin m), ∀ z,
      t_hat (withinClusterAction σ z) = t_hat z)
    (ht_between : ∀ π : Equiv.Perm (Fin (K₁ + 1)), ∀ z, t_hat (permAction π z) = t_hat z)
    (ht_min : ∀ z, (∀ i : Fin (K₁ + 1), 0 < (z i).1) → ∀ t : 𝒳 × 𝒞 → ℝ,
      crtFullIndivObj μhat (!Am) α R z (t_hat z) ≤ crtFullIndivObj μhat (!Am) α R z t)
    (f : 𝒳 × 𝒞 → ℝ)
    (hres_int : Integrable (crtIndivCovResidual μhat Am α t_hat f) P)
    (hdir_int : Integrable (fun z ↦ dirDeriv R (t_hat z) f) P)
    (hitp_int : Integrable (crtIndivInterpTerm μhat Am t_hat f) P) :
    |∫ z, crtIndivCovResidual μhat Am α t_hat f z ∂P| ≤
      penaltyError P R t_hat f + ∫ z, crtIndivInterpTerm μhat Am t_hat f z ∂P :=
  hier_weighted_near_conditional_coverage P hpos Prod.snd (crtIndivScore μhat (!Am)) α hR
    hwithin hbetween ht_within ht_between
    (fun z hz t ↦ by simpa only [crtFullIndivObj_def] using ht_min z hz t) f
    (crtIndivCovResidual μhat Am α t_hat f)
    (Filter.Eventually.of_forall fun z hz ↦ by
      rw [crt_to_hier_residual_eq, dite_eq_left hz])
    (crtIndivInterpTerm μhat Am t_hat f)
    (Filter.Eventually.of_forall fun z hz ↦ by
      dsimp only [crtIndivInterpTerm]; rw [dite_eq_left hz])
    hres_int hdir_int hitp_int

/-- Sharp individual CRT coverage on any `(K₁ + 1)`-cluster subset extracted via `ι : Fin (K₁ + 1)
↪ Fin K` (modeling the fixed-treatment calibration subset $\mathcal{I}_{a^\star} \cup \{m\}$ under
independent randomized treatment assignment $A \perp Z$). -/
theorem crtIndiv_near_conditional_coverage_of_indep {K K₁ : ℕ} {𝒳 𝒞 : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒞]
    (P : Measure (HierarchicalData K (CRTIndividual 𝒳 𝒞)))
    (hpos : ∀ᵐ z ∂P, ∀ i : Fin K, 0 < (z i).1)
    (ι : Fin (K₁ + 1) ↪ Fin K)
    (μhat : Bool → 𝒳 × 𝒞 → ℝ) (Am : Bool) (α : ℝ)
    {R : (𝒳 × 𝒞 → ℝ) → ℝ} (hR : IsConvexDirDiff R)
    (hwithin : IsWithinClusterExchangeable P) (hbetween : IsBetweenClusterExchangeable P)
    {t_hat : HierarchicalData (K₁ + 1) (CRTIndividual 𝒳 𝒞) → 𝒳 × 𝒞 → ℝ}
    (ht_within : ∀ σ : (m : ℕ) → Fin (K₁ + 1) → Equiv.Perm (Fin m), ∀ z,
      t_hat (withinClusterAction σ z) = t_hat z)
    (ht_between : ∀ π : Equiv.Perm (Fin (K₁ + 1)), ∀ z, t_hat (permAction π z) = t_hat z)
    (ht_min : ∀ z, (∀ i : Fin (K₁ + 1), 0 < (z i).1) → ∀ t : 𝒳 × 𝒞 → ℝ,
      crtFullIndivObj μhat (!Am) α R z (t_hat z) ≤ crtFullIndivObj μhat (!Am) α R z t)
    (f : 𝒳 × 𝒞 → ℝ)
    (hres_int : Integrable (crtIndivCovResidual μhat Am α t_hat f) (P.map (clusterSubset ι)))
    (hdir_int : Integrable (fun z ↦ dirDeriv R (t_hat z) f) (P.map (clusterSubset ι)))
    (hitp_int : Integrable (crtIndivInterpTerm μhat Am t_hat f) (P.map (clusterSubset ι))) :
    |∫ z, crtIndivCovResidual μhat Am α t_hat f z ∂(P.map (clusterSubset ι))| ≤
      penaltyError (P.map (clusterSubset ι)) R t_hat f +
        ∫ z, crtIndivInterpTerm μhat Am t_hat f z ∂(P.map (clusterSubset ι)) := by
  have hpos_sub : ∀ᵐ z ∂(P.map (clusterSubset ι)), ∀ j : Fin (K₁ + 1), 0 < (z j).1 := by
    have hm : MeasurableSet {z : HierarchicalData (K₁ + 1) (CRTIndividual 𝒳 𝒞) |
        ∀ j : Fin (K₁ + 1), 0 < (z j).1} := by
      have heq : {z : HierarchicalData (K₁ + 1) (CRTIndividual 𝒳 𝒞) |
          ∀ j : Fin (K₁ + 1), 0 < (z j).1} =
          ⋂ j : Fin (K₁ + 1), (fun z ↦ (clusterSizes z) j) ⁻¹' {0}ᶜ := by
        ext z; simp [Nat.pos_iff_ne_zero]
      rw [heq]
      exact MeasurableSet.iInter fun j ↦
        ((measurable_pi_apply j).comp measurable_clusterSizes) (measurableSet_singleton 0).compl
    rw [ae_iff]
    rw [show {a : HierarchicalData (K₁ + 1) (CRTIndividual 𝒳 𝒞) |
        ¬ ∀ j : Fin (K₁ + 1), 0 < (a j).1} =
        {z : HierarchicalData (K₁ + 1) (CRTIndividual 𝒳 𝒞) |
          ∀ j : Fin (K₁ + 1), 0 < (z j).1}ᶜ from rfl,
      Measure.map_apply (measurable_clusterSubset ι) hm.compl]
    have hpre : (clusterSubset ι) ⁻¹' {z : HierarchicalData (K₁ + 1) (CRTIndividual 𝒳 𝒞) |
        ∀ j : Fin (K₁ + 1), 0 < (z j).1}ᶜ ⊆
        {z : HierarchicalData K (CRTIndividual 𝒳 𝒞) | ∀ i : Fin K, 0 < (z i).1}ᶜ := by
      intro z hz hgood
      apply hz
      intro j
      exact hgood (ι j)
    exact measure_mono_null hpre (ae_iff.mp hpos)
  exact crtIndiv_near_conditional_coverage (P.map (clusterSubset ι)) hpos_sub μhat Am α hR
    (isWithinClusterExchangeable_clusterSubset hwithin ι)
    (isBetweenClusterExchangeable_clusterSubset hbetween ι)
    ht_within ht_between ht_min f hres_int hdir_int hitp_int

/-- Sharp repair 2 of individual-level CRT: when all `K₁ + 1` selected clusters (calibration
clusters in $\mathcal{I}_{a^\star}$ and the target cluster $m$, e.g. after drawing one
representative individual per cluster) have size `1`, the singleton-extracted objective
`crtIndivObj` (`examples.tex:206`) satisfies the Corollary 3.1 near-conditional coverage
guarantee. -/
theorem crtIndiv_singleton_near_conditional_coverage {K₁ : ℕ} {𝒳 𝒞 : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒞]
    (P : Measure (HierarchicalData (K₁ + 1) (CRTIndividual 𝒳 𝒞)))
    (h1 : ∀ᵐ z ∂P, ∀ i : Fin (K₁ + 1), (z i).1 = 1)
    (μhat : Bool → 𝒳 × 𝒞 → ℝ) (Am : Bool) (α : ℝ)
    {R : (𝒳 × 𝒞 → ℝ) → ℝ} (hR : IsConvexDirDiff R)
    (hbetween : IsBetweenClusterExchangeable P)
    {t_hat : HierarchicalData (K₁ + 1) (CRTIndividual 𝒳 𝒞) → 𝒳 × 𝒞 → ℝ}
    (ht_between : ∀ π : Equiv.Perm (Fin (K₁ + 1)), ∀ z, t_hat (permAction π z) = t_hat z)
    (ht_min : ∀ z, (hz : ∀ i : Fin (K₁ + 1), (z i).1 = 1) → ∀ t : 𝒳 × 𝒞 → ℝ,
      crtIndivObj μhat (!Am) α R z ⟨0, Nat.lt_of_lt_of_eq zero_lt_one (hz (Fin.last K₁)).symm⟩
        (t_hat z) ≤
      crtIndivObj μhat (!Am) α R z ⟨0, Nat.lt_of_lt_of_eq zero_lt_one (hz (Fin.last K₁)).symm⟩ t)
    (f : 𝒳 × 𝒞 → ℝ)
    (hres_int : Integrable (crtIndivCovResidual μhat Am α t_hat f) P)
    (hdir_int : Integrable (fun z ↦ dirDeriv R (t_hat z) f) P)
    (hitp_int : Integrable (crtIndivInterpTerm μhat Am t_hat f) P) :
    |∫ z, crtIndivCovResidual μhat Am α t_hat f z ∂P| ≤
      penaltyError P R t_hat f + ∫ z, crtIndivInterpTerm μhat Am t_hat f z ∂P := by
  let t_hat' : HierarchicalData (K₁ + 1) (CRTIndividual 𝒳 𝒞) → 𝒳 × 𝒞 → ℝ := fun z ↦
    if _ : ∀ i : Fin (K₁ + 1), (z i).1 = 1 then t_hat z else fun _ ↦ 0
  have ht'_between : ∀ π : Equiv.Perm (Fin (K₁ + 1)), ∀ z,
      t_hat' (permAction π z) = t_hat' z := fun π z ↦ by
    dsimp only [t_hat']
    by_cases hz : ∀ i : Fin (K₁ + 1), (z i).1 = 1
    · have hz' : ∀ i : Fin (K₁ + 1), (permAction π z i).1 = 1 := fun i ↦ by
        rw [permAction_apply]; exact hz (π⁻¹ i)
      rw [dite_eq_left hz', dite_eq_left hz, ht_between]
    · have hz' : ¬ ∀ i : Fin (K₁ + 1), (permAction π z i).1 = 1 := fun h ↦
        hz fun i ↦ by simpa [permAction_apply] using h (π i)
      rw [dite_eq_right hz', dite_eq_right hz]
  have ht'_eq_on : ∀ z, (∀ i : Fin (K₁ + 1), (z i).1 = 1) → t_hat' z = t_hat z := fun z hz ↦
    dite_eq_left hz
  have hres_eq : crtIndivCovResidual μhat Am α t_hat f =ᵐ[P]
      crtIndivCovResidual μhat Am α t_hat' f := by
    filter_upwards [h1] with z hz
    dsimp only [crtIndivCovResidual]; rw [ht'_eq_on z hz]
  have hitp_eq : crtIndivInterpTerm μhat Am t_hat f =ᵐ[P]
      crtIndivInterpTerm μhat Am t_hat' f := by
    filter_upwards [h1] with z hz
    dsimp only [crtIndivInterpTerm]; rw [ht'_eq_on z hz]
  have hdir_eq : (fun z ↦ dirDeriv R (t_hat z) f) =ᵐ[P] (fun z ↦ dirDeriv R (t_hat' z) f) := by
    filter_upwards [h1] with z hz
    rw [ht'_eq_on z hz]
  rw [integral_congr_ae hres_eq, integral_congr_ae hitp_eq,
    show penaltyError P R t_hat f = penaltyError P R t_hat' f by
      rw [penaltyError_def, penaltyError_def, integral_congr_ae hdir_eq]]
  have hres_int' : Integrable (crtIndivCovResidual μhat Am α t_hat' f) P := hres_int.congr hres_eq
  have hitp_int' : Integrable (crtIndivInterpTerm μhat Am t_hat' f) P := hitp_int.congr hitp_eq
  have hdir_int' : Integrable (fun z ↦ dirDeriv R (t_hat' z) f) P := hdir_int.congr hdir_eq
  let lastRes : Fin (K₁ + 1) → HierarchicalData (K₁ + 1) (CRTIndividual 𝒳 𝒞) → ℝ := fun i z ↦
    crtIndivCovResidual μhat Am α t_hat' f (permAction (Equiv.swap i (Fin.last K₁)) z)
  let lastItp : Fin (K₁ + 1) → HierarchicalData (K₁ + 1) (CRTIndividual 𝒳 𝒞) → ℝ := fun i z ↦
    crtIndivInterpTerm μhat Am t_hat' f (permAction (Equiv.swap i (Fin.last K₁)) z)
  have hdist : IsDistInvariant (permAction (n := K₁ + 1) (Z₀ := ClusterData (CRTIndividual 𝒳 𝒞)))
      P := (isBetweenClusterExchangeable_def _).mp hbetween
  have hres_comp_int : ∀ i : Fin (K₁ + 1), Integrable (lastRes i) P := fun i ↦
    (((isDistInvariant_def _ _).mp hdist (Equiv.swap i (Fin.last K₁))).symm ▸
      hres_int').comp_aemeasurable (measurable_permAction _).aemeasurable
  have hitp_comp_int : ∀ i : Fin (K₁ + 1), Integrable (lastItp i) P := fun i ↦
    (((isDistInvariant_def _ _).mp hdist (Equiv.swap i (Fin.last K₁))).symm ▸
      hitp_int').comp_aemeasurable (measurable_permAction _).aemeasurable
  have hres_comp_eq : ∀ i : Fin (K₁ + 1),
      (∫ z, lastRes i z ∂P) = ∫ z, crtIndivCovResidual μhat Am α t_hat' f z ∂P := fun i ↦
    hdist.integral_comp (Equiv.swap i (Fin.last K₁))
      (measurable_permAction _).aemeasurable hres_int'.aestronglyMeasurable
  have hitp_comp_eq : ∀ i : Fin (K₁ + 1),
      (∫ z, lastItp i z ∂P) = ∫ z, crtIndivInterpTerm μhat Am t_hat' f z ∂P := fun i ↦
    hdist.integral_comp (Equiv.swap i (Fin.last K₁))
      (measurable_permAction _).aemeasurable hitp_int'.aestronglyMeasurable
  have hres_avg : (∫ z, crtIndivCovResidual μhat Am α t_hat' f z ∂P) =
      ∫ z, (1 / (K₁ + 1 : ℝ)) * ∑ i : Fin (K₁ + 1), lastRes i z ∂P := by
    rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hres_comp_int i]
    simp_rw [hres_comp_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; field_simp [show (K₁ : ℝ) + 1 ≠ 0 by positivity]
  have hitp_avg : (∫ z, (1 / (K₁ + 1 : ℝ)) * ∑ i : Fin (K₁ + 1), lastItp i z ∂P) =
      ∫ z, crtIndivInterpTerm μhat Am t_hat' f z ∂P := by
    rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hitp_comp_int i]
    simp_rw [hitp_comp_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; field_simp [show (K₁ : ℝ) + 1 ≠ 0 by positivity]
  have hpt : ∀ᵐ z ∂P, |(1 / (K₁ + 1 : ℝ)) * ∑ i : Fin (K₁ + 1), lastRes i z +
      dirDeriv R (t_hat' z) f| ≤ (1 / (K₁ + 1 : ℝ)) * ∑ i : Fin (K₁ + 1), lastItp i z := by
    filter_upwards [h1] with z hz
    have h0z : ∀ i : Fin (K₁ + 1), 0 < (z i).1 := fun i ↦ (hz i).symm ▸ zero_lt_one
    let u : Fin (K₁ + 1) → CRTIndividual 𝒳 𝒞 := fun i ↦ (z i).2 ⟨0, h0z i⟩
    have hlast_u : ∀ i, ∃ hpi : 0 < (permAction (Equiv.swap i (Fin.last K₁)) z (Fin.last K₁)).1,
        clusterLastElem (permAction (Equiv.swap i (Fin.last K₁)) z (Fin.last K₁)) hpi = u i :=
      fun i ↦ by
        have hp : permAction (Equiv.swap i (Fin.last K₁)) z (Fin.last K₁) = z i := by
          simp [permAction_apply]
        have hp0 : 0 < (permAction (Equiv.swap i (Fin.last K₁)) z (Fin.last K₁)).1 := hp ▸ h0z i
        refine ⟨hp0, ?_⟩
        rw [show clusterLastElem (permAction (Equiv.swap i (Fin.last K₁)) z (Fin.last K₁)) hp0 =
            clusterLastElem (z i) (h0z i) by
          congr 1]
        rw [clusterLastElem_def]
        exact congrArg (z i).2 (show (⟨(z i).1 - 1, Nat.sub_lt (h0z i) one_pos⟩ :
          Fin (z i).1) = ⟨0, h0z i⟩ from Fin.ext (show (z i).1 - 1 = 0 by rw [hz i]))
    have hres_sum_eq : (1 / (K₁ + 1 : ℝ)) * ∑ i : Fin (K₁ + 1), lastRes i z =
        ∑ i : Fin (K₁ + 1), (1 / (K₁ + 1 : ℝ)) * (f (u i).2 *
          (α - if t_hat' z (u i).2 < crtIndivScore μhat (!Am) (u i) then 1 else 0)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      obtain ⟨hpi, hcl⟩ := hlast_u i
      dsimp only [lastRes, crtIndivCovResidual]; rw [dite_eq_left hpi, hcl, ht'_between]
      have hcov_iff : crtIndivEffect (u i) ∈
          crtIndivEffectSet μhat Am (crtIndivOutcome Am (u i)) (t_hat' z) (u i).2 ↔
          crtIndivScore μhat (!Am) (u i) ≤ t_hat' z (u i).2 := mem_crtIndivEffectSet_iff _ _ _ _
      by_cases hc : crtIndivScore μhat (!Am) (u i) ≤ t_hat' z (u i).2
      · rw [Set.indicator_of_mem (s := {d : ℝ | d ∈ crtIndivEffectSet μhat Am _ (t_hat' z) _})
            (hcov_iff.mpr hc), ite_eq_right (not_lt.mpr hc)]; ring
      · rw [Set.indicator_of_notMem (s := {d : ℝ | d ∈ crtIndivEffectSet μhat Am _ (t_hat' z) _})
            (fun h ↦ hc (hcov_iff.mp h)), ite_eq_left (lt_of_not_ge hc)]; ring
    have hitp_sum_eq : (1 / (K₁ + 1 : ℝ)) * ∑ i : Fin (K₁ + 1), lastItp i z =
        ∑ i : Fin (K₁ + 1), (1 / (K₁ + 1 : ℝ)) *
          (if crtIndivScore μhat (!Am) (u i) = t_hat' z (u i).2 then |f (u i).2| else 0) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      obtain ⟨hpi, hcl⟩ := hlast_u i
      dsimp only [lastItp, crtIndivInterpTerm]; rw [dite_eq_left hpi, hcl, ht'_between]
    rw [hres_sum_eq, hitp_sum_eq]
    refine abs_sum_pinball_first_order_add_dirDeriv_le (fun _ ↦ by positivity)
      (fun i ↦ (u i).2) (fun i ↦ crtIndivScore μhat (!Am) (u i))
      (hR.hasDirectionalDeriv (t_hat' z) f) fun ε ↦ ?_
    have hmin_orig := ht_min z hz (t_hat z + ε • f)
    have hfull_eq : ∀ t : 𝒳 × 𝒞 → ℝ, crtIndivObj μhat (!Am) α R z
        ⟨0, Nat.lt_of_lt_of_eq zero_lt_one (hz (Fin.last K₁)).symm⟩ t =
        (∑ i : Fin (K₁ + 1), (1 / (K₁ + 1 : ℝ)) *
          pinballLoss α (t (u i).2) (crtIndivScore μhat (!Am) (u i))) + R t := fun t ↦ by
      rw [crtIndivObj_eq_crtFullIndivObj_of_size_one _ _ _ _ z (hz (Fin.last K₁)),
        crtFullIndivObj_def, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hlen : (z i).1 = 1 := hz i
      have hsum1 : ∑ j : Fin (z i).1,
          pinballLoss α (t ((z i).2 j).2) (crtIndivScore μhat (!Am) ((z i).2 j)) =
          pinballLoss α (t (u i).2) (crtIndivScore μhat (!Am) (u i)) := by
        have huniv : (Finset.univ : Finset (Fin (z i).1)) = {⟨0, h0z i⟩} := by
          ext j; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
          exact Fin.ext (by have := j.isLt; omega)
        rw [huniv, Finset.sum_singleton]
      rw [hsum1, show ((z i).1 : ℝ) = 1 by rw [hlen]; norm_num, div_one, one_mul]
    have ht_eq' : t_hat' z = t_hat z := ht'_eq_on z hz
    simpa [ht_eq', hfull_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hmin_orig
  have hsum_bd : |(∫ z, crtIndivCovResidual μhat Am α t_hat' f z ∂P) +
      ∫ z, dirDeriv R (t_hat' z) f ∂P| ≤
      ∫ z, crtIndivInterpTerm μhat Am t_hat' f z ∂P := by
    have havg1 : Integrable (fun z ↦ (1 / (K₁ + 1 : ℝ)) * ∑ i : Fin (K₁ + 1), lastRes i z) P :=
      (integrable_finsetSum Finset.univ fun i _ ↦ hres_comp_int i).const_mul _
    have havg2 : Integrable (fun z ↦ (1 / (K₁ + 1 : ℝ)) * ∑ i : Fin (K₁ + 1), lastItp i z) P :=
      (integrable_finsetSum Finset.univ fun i _ ↦ hitp_comp_int i).const_mul _
    rw [hres_avg, ← integral_add havg1 hdir_int', ← hitp_avg]
    exact abs_integral_le_integral_abs.trans (integral_mono_ae (havg1.add hdir_int').norm havg2 hpt)
  have h1 := abs_add_le ((∫ z, crtIndivCovResidual μhat Am α t_hat' f z ∂P) +
      ∫ z, dirDeriv R (t_hat' z) f ∂P) (-(∫ z, dirDeriv R (t_hat' z) f ∂P))
  rw [add_neg_cancel_right, abs_neg] at h1
  rw [penaltyError_def]
  linarith

/-! ### Section 4: Cluster-Level CRT Aggregation (Relaxing Within-Cluster Exchangeability) -/

/-- Cluster-level summary record $(\bar{Y}_i(1), \bar{Y}_i(0), \bar{X}_i, C_i)$ on
`examples.tex:228`. -/
abbrev CRTClusterTuple (𝒳 𝒞 : Type*) : Type _ := (ℝ × ℝ) × (𝒳 × 𝒞)

/-- Cluster-average potential outcome $\bar{Y}_i(1)$ under treatment (`a = true`). -/
@[simp, grind =] def crtClusterY1 {𝒳 𝒞 : Type*} (c : CRTClusterTuple 𝒳 𝒞) : ℝ := c.1.1
/-- Cluster-average potential outcome $\bar{Y}_i(0)$ under control (`a = false`). -/
@[simp, grind =] def crtClusterY0 {𝒳 𝒞 : Type*} (c : CRTClusterTuple 𝒳 𝒞) : ℝ := c.1.2
/-- Cluster-average covariate $\bar{X}_i$ for a cluster-level CRT summary record. -/
@[simp, grind =] def crtClusterX {𝒳 𝒞 : Type*} (c : CRTClusterTuple 𝒳 𝒞) : 𝒳 := c.2.1
/-- Cluster-level covariate $C_i$ for a cluster-level CRT summary record. -/
@[simp, grind =] def crtClusterC {𝒳 𝒞 : Type*} (c : CRTClusterTuple 𝒳 𝒞) : 𝒞 := c.2.2

/-- Cluster-average potential outcome $\bar{Y}_i(a)$ selected by `a : Bool`. -/
@[simp, grind =]
def crtClusterOutcome {𝒳 𝒞 : Type*} (a : Bool) (c : CRTClusterTuple 𝒳 𝒞) : ℝ :=
  if a then c.1.1 else c.1.2

theorem crtClusterOutcome_apply {𝒳 𝒞 : Type*} (a : Bool) (c : CRTClusterTuple 𝒳 𝒞) :
    crtClusterOutcome a c = if a then c.1.1 else c.1.2 := by
  unfold crtClusterOutcome; rfl

theorem measurable_crtClusterOutcome {𝒳 𝒞 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒞]
    (a : Bool) : Measurable (crtClusterOutcome (𝒳 := 𝒳) (𝒞 := 𝒞) a) := by
  cases a
  · exact measurable_snd.comp measurable_fst
  · exact measurable_fst.comp measurable_fst

/-- Cluster-level treatment effect $\Delta_i = \bar{Y}_i(1) - \bar{Y}_i(0)$. -/
@[simp, grind =]
def crtClusterEffect {𝒳 𝒞 : Type*} (c : CRTClusterTuple 𝒳 𝒞) : ℝ := c.1.1 - c.1.2

/-- Cluster-level non-conformity score $S_i(a) = |\bar{Y}_i(a) - \hat{\mu}_a(\bar{X}_i, C_i)|$. -/
def crtClusterScore {𝒳 𝒞 : Type*} (μhat : Bool → 𝒳 × 𝒞 → ℝ) (a : Bool)
    (c : CRTClusterTuple 𝒳 𝒞) : ℝ :=
  |crtClusterOutcome a c - μhat a c.2|

theorem crtClusterScore_def {𝒳 𝒞 : Type*} (μhat : Bool → 𝒳 × 𝒞 → ℝ) (a : Bool)
    (c : CRTClusterTuple 𝒳 𝒞) :
    crtClusterScore μhat a c = |crtClusterOutcome a c - μhat a c.2| := by
  unfold crtClusterScore; rfl

/-- Aggregate individual records in a non-empty cluster $c$ (`0 < c.1`) into a cluster-level
tuple $(\bar{Y}(1), \bar{Y}(0), \bar{X}, C_0)$, reading the cluster-level covariate $C_i$ at index
`⟨0, hc⟩`. -/
noncomputable def crtClusterAvg {𝒳 𝒞 : Type*} [AddCommMonoid 𝒳] [Module ℝ 𝒳]
    (c : ClusterData (CRTIndividual 𝒳 𝒞)) (hc : 0 < c.1) : CRTClusterTuple 𝒳 𝒞 :=
  (((c.1 : ℝ)⁻¹ * ∑ j : Fin c.1, (c.2 j).1.1,
    (c.1 : ℝ)⁻¹ * ∑ j : Fin c.1, (c.2 j).1.2),
   ((c.1 : ℝ)⁻¹ • ∑ j : Fin c.1, (c.2 j).2.1,
    (c.2 ⟨0, hc⟩).2.2))

/-- Guarded measurable aggregation map `ClusterData (CRTIndividual 𝒳 𝒞) → CRTClusterTuple 𝒳 𝒞`
for pushforward measures, agreeing with `crtClusterAvg` when `0 < c.1`. -/
noncomputable def crtClusterTotalAvg {𝒳 𝒞 : Type*} [AddCommMonoid 𝒳] [Module ℝ 𝒳] [Nonempty 𝒞]
    (c : ClusterData (CRTIndividual 𝒳 𝒞)) : CRTClusterTuple 𝒳 𝒞 :=
  if h : 0 < c.1 then crtClusterAvg c h else ((0, 0), (0, Classical.arbitrary 𝒞))

theorem crtClusterTotalAvg_of_pos {𝒳 𝒞 : Type*} [AddCommMonoid 𝒳] [Module ℝ 𝒳] [Nonempty 𝒞]
    {c : ClusterData (CRTIndividual 𝒳 𝒞)} (hc : 0 < c.1) :
    crtClusterTotalAvg c = crtClusterAvg c hc := dite_eq_left hc

theorem measurable_crtClusterTotalAvg {𝒳 𝒞 : Type*} [AddCommMonoid 𝒳] [Module ℝ 𝒳]
    [MeasurableSpace 𝒳] [MeasurableAdd₂ 𝒳] [MeasurableConstSMul ℝ 𝒳]
    [MeasurableSpace 𝒞] [Nonempty 𝒞] :
    Measurable (crtClusterTotalAvg (𝒳 := 𝒳) (𝒞 := 𝒞)) := by
  refine measurable_of_sigma_crt fun m ↦ ?_
  by_cases hm : 0 < m
  · have heq : (fun v : Fin m → CRTIndividual 𝒳 𝒞 ↦ crtClusterTotalAvg ⟨m, v⟩) =
        fun v ↦ (((m : ℝ)⁻¹ * ∑ j : Fin m, (v j).1.1, (m : ℝ)⁻¹ * ∑ j : Fin m, (v j).1.2),
          ((m : ℝ)⁻¹ • ∑ j : Fin m, (v j).2.1, (v ⟨0, hm⟩).2.2)) := by
      ext v <;> simp [crtClusterTotalAvg, crtClusterAvg, hm]
    rw [heq]
    have hY1 : Measurable fun v : Fin m → CRTIndividual 𝒳 𝒞 ↦
        (m : ℝ)⁻¹ * ∑ j : Fin m, (v j).1.1 :=
      measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ ↦
        measurable_fst.comp (measurable_fst.comp (measurable_pi_apply j)))
    have hY0 : Measurable fun v : Fin m → CRTIndividual 𝒳 𝒞 ↦
        (m : ℝ)⁻¹ * ∑ j : Fin m, (v j).1.2 :=
      measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ ↦
        measurable_snd.comp (measurable_fst.comp (measurable_pi_apply j)))
    have hX : Measurable fun v : Fin m → CRTIndividual 𝒳 𝒞 ↦
        (m : ℝ)⁻¹ • ∑ j : Fin m, (v j).2.1 :=
      Measurable.const_smul (Finset.measurable_sum Finset.univ fun j _ ↦
        measurable_fst.comp (measurable_snd.comp (measurable_pi_apply j))) _
    have hC : Measurable fun v : Fin m → CRTIndividual 𝒳 𝒞 ↦
        (v (⟨0, hm⟩ : Fin m)).2.2 :=
      measurable_snd.comp (measurable_snd.comp (measurable_pi_apply (⟨0, hm⟩ : Fin m)))
    exact (hY1.prodMk hY0).prodMk (hX.prodMk hC)
  · have heq : (fun v : Fin m → CRTIndividual 𝒳 𝒞 ↦ crtClusterTotalAvg ⟨m, v⟩) =
        fun _ ↦ ((0, 0), (0, Classical.arbitrary 𝒞)) := by
      ext v <;> simp [crtClusterTotalAvg, hm]
    rw [heq]; exact measurable_const

/-- Cluster-level potential-outcome prediction interval $\hat{C}_m(a^\star)$. -/
def crtClusterPotentialSet {𝒳 𝒞 : Type*} (μhat : Bool → 𝒳 × 𝒞 → ℝ) (aStar : Bool)
    (t : 𝒳 × 𝒞 → ℝ) (xc : 𝒳 × 𝒞) : Set ℝ :=
  {y : ℝ | |y - μhat aStar xc| ≤ t xc}

/-- Cluster-level treatment-effect prediction set $T^{\mathrm{C\text{-}SymmPI}}(z_{\mathrm{obs}})$
for $\Delta_m = \bar{Y}_m(1) - \bar{Y}_m(0)$ (`examples.tex:230`). -/
def crtClusterEffectSet {𝒳 𝒞 : Type*} (μhat : Bool → 𝒳 × 𝒞 → ℝ) (Am : Bool) (yObs : ℝ)
    (t : 𝒳 × 𝒞 → ℝ) (xc : 𝒳 × 𝒞) : Set ℝ :=
  if Am then {d : ℝ | ∃ y ∈ crtClusterPotentialSet μhat false t xc, d = yObs - y}
  else {d : ℝ | ∃ y ∈ crtClusterPotentialSet μhat true t xc, d = y - yObs}

theorem mem_crtClusterEffectSet_iff {𝒳 𝒞 : Type*} (μhat : Bool → 𝒳 × 𝒞 → ℝ) (Am : Bool)
    (t : 𝒳 × 𝒞 → ℝ) (c : CRTClusterTuple 𝒳 𝒞) :
    crtClusterEffect c ∈ crtClusterEffectSet μhat Am (crtClusterOutcome Am c) t c.2 ↔
      crtClusterScore μhat (!Am) c ≤ t c.2 := by
  cases Am
  · simp only [crtClusterEffectSet, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
      crtClusterEffect, crtClusterOutcome, crtClusterScore_def, crtClusterPotentialSet,
      Set.mem_ofPred_eq]
    exact ⟨fun ⟨y, hy, heq⟩ ↦ (show y = c.1.1 by linarith) ▸ hy, fun h ↦ ⟨c.1.1, h, rfl⟩⟩
  · simp only [crtClusterEffectSet, ↓reduceIte, Bool.not_true, crtClusterEffect, crtClusterOutcome,
      crtClusterScore_def, crtClusterPotentialSet, Set.mem_ofPred_eq]
    exact ⟨fun ⟨y, hy, heq⟩ ↦ (show y = c.1.2 by linarith) ▸ hy, fun h ↦ ⟨c.1.2, h, rfl⟩⟩

/-- Observation function for cluster-level CRT: reveals all observed clusters
$(\bar{Y}_i(a^\star), \bar{X}_i, C_i)$ for $i \in \mathcal{I}_{a^\star}$ (`0 .. K₁ - 1`) and
covariates $(\bar{X}_m, C_m)$ of the target cluster $m$ (`Fin.last K₁`). -/
def crtClusterObs {K₁ : ℕ} {𝒳 𝒞 : Type*}
    (z : Fin (K₁ + 1) → CRTClusterTuple 𝒳 𝒞) :
    (Fin K₁ → CRTClusterTuple 𝒳 𝒞) × (𝒳 × 𝒞) :=
  (fun i ↦ z i.castSucc, (z (Fin.last K₁)).2)

/-- Projection map `η` extracting the target cluster covariates $(\bar{X}_m, C_m)$. -/
def crtClusterProjEta {K₁ : ℕ} {𝒳 𝒞 : Type*}
    (o : (Fin K₁ → CRTClusterTuple 𝒳 𝒞) × (𝒳 × 𝒞)) : 𝒳 × 𝒞 := o.2

@[grind =]
theorem projMap_crtClusterObs_eta {K₁ : ℕ} {𝒳 𝒞 : Type*}
    (z : Fin (K₁ + 1) → CRTClusterTuple 𝒳 𝒞) :
    projMap crtClusterObs crtClusterProjEta z = (z (Fin.last K₁)).2 := by
  rw [projMap_apply]; rfl

/-- Cluster-level empirical pinball objective (`examples.tex:230`):
$\frac{1}{K_1 + 1}\sum_{i=0}^{K_1}\ell_\alpha(t(\bar{X}_i, C_i), S_i(a^\star)) + \mathcal{R}(t)$. -/
noncomputable def crtClusterObj {K₁ : ℕ} {𝒳 𝒞 : Type*} (μhat : Bool → 𝒳 × 𝒞 → ℝ)
    (aStar : Bool) (α : ℝ) (R : (𝒳 × 𝒞 → ℝ) → ℝ)
    (z : Fin (K₁ + 1) → CRTClusterTuple 𝒳 𝒞) (t : 𝒳 × 𝒞 → ℝ) : ℝ :=
  (1 / (K₁ + 1 : ℝ)) *
    ∑ i : Fin (K₁ + 1), pinballLoss α (t (z i).2) (crtClusterScore μhat aStar (z i)) + R t

theorem crtClusterObj_def {K₁ : ℕ} {𝒳 𝒞 : Type*} (μhat : Bool → 𝒳 × 𝒞 → ℝ)
    (aStar : Bool) (α : ℝ) (R : (𝒳 × 𝒞 → ℝ) → ℝ)
    (z : Fin (K₁ + 1) → CRTClusterTuple 𝒳 𝒞) (t : 𝒳 × 𝒞 → ℝ) :
    crtClusterObj μhat aStar α R z t =
      (1 / (K₁ + 1 : ℝ)) *
        ∑ i : Fin (K₁ + 1), pinballLoss α (t (z i).2) (crtClusterScore μhat aStar (z i)) + R t := by
  rw [crtClusterObj]

/-- Exact fiber reduction from the $S_{K_1 + 1}$ Projected C-SymmPI objective to `crtClusterObj`. -/
theorem projCSymmpiObj_eq_crtClusterObj {K₁ : ℕ} {𝒳 𝒞 : Type*} (μhat : Bool → 𝒳 × 𝒞 → ℝ)
    (aStar : Bool) (α : ℝ) (R : (𝒳 × 𝒞 → ℝ) → ℝ)
    (z : Fin (K₁ + 1) → CRTClusterTuple 𝒳 𝒞) (t : 𝒳 × 𝒞 → ℝ) :
    projCSymmpiObj (permAction (n := K₁ + 1)) (permAction (n := K₁ + 1))
        crtClusterObs crtClusterProjEta
        (fun w i ↦ crtClusterScore μhat aStar (w i)) (lastCoordProj K₁) α R z t =
      crtClusterObj μhat aStar α R z t := by
  rw [projCSymmpiObj_def, cSymmpiObj_def, crtClusterObj_def]; congr 1
  rw [Fintype.card_perm, Fintype.card_fin]
  have hsum : (∑ g : Equiv.Perm (Fin (K₁ + 1)),
      pinballLoss α (t (projMap crtClusterObs crtClusterProjEta (permAction g z)))
        (lastCoordProj K₁ (permAction g fun i ↦ crtClusterScore μhat aStar (z i)))) =
      (K₁.factorial : ℝ) * ∑ i : Fin (K₁ + 1),
        pinballLoss α (t (z i).2) (crtClusterScore μhat aStar (z i)) := by
    have hpt : ∀ g : Equiv.Perm (Fin (K₁ + 1)),
        pinballLoss α (t (projMap crtClusterObs crtClusterProjEta (permAction g z)))
          (lastCoordProj K₁ (permAction g fun i ↦ crtClusterScore μhat aStar (z i))) =
        pinballLoss α (t (z (g⁻¹ (Fin.last K₁))).2)
          (crtClusterScore μhat aStar (z (g⁻¹ (Fin.last K₁)))) := fun g ↦ by
      rw [projMap_crtClusterObs_eta, lastCoordProj_apply]
      simp [permAction_apply]
    simp_rw [hpt]
    rw [← Finset.sum_fiberwise (s := Finset.univ)
      (g := fun g : Equiv.Perm (Fin (K₁ + 1)) ↦ g⁻¹ (Fin.last K₁)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_congr rfl fun g hg ↦ by rw [(Finset.mem_filter.mp hg).2], Finset.sum_const,
      nsmul_eq_mul, card_perm_inv_apply_eq K₁ (Fin.last K₁) i]
  rw [hsum, show ((K₁ + 1).factorial : ℝ) = (K₁ + 1 : ℝ) * (K₁.factorial : ℝ) by
    rw [Nat.factorial_succ]; push_cast; ring]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero K₁),
    show (K₁ : ℝ) + 1 ≠ 0 by positivity]

/-- Near-conditional coverage for cluster-level CRT effect prediction sets (`examples.tex:230`),
deduced directly from `projCSymmpi_near_conditional_coverage` (Corollary 3.1 / Theorem 3.1). -/
theorem crtCluster_near_conditional_coverage {K₁ : ℕ} {𝒳 𝒞 : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒞]
    (P : Measure (Fin (K₁ + 1) → CRTClusterTuple 𝒳 𝒞))
    (hdist : IsDistInvariant (permAction (n := K₁ + 1) (Z₀ := CRTClusterTuple 𝒳 𝒞)) P)
    (μhat : Bool → 𝒳 × 𝒞 → ℝ) (Am : Bool) (α : ℝ)
    {R : (𝒳 × 𝒞 → ℝ) → ℝ} (hR : IsConvexDirDiff R)
    {t_hat : (Fin (K₁ + 1) → CRTClusterTuple 𝒳 𝒞) → 𝒳 × 𝒞 → ℝ}
    (ht_inv : ∀ π : Equiv.Perm (Fin (K₁ + 1)), ∀ z, t_hat (permAction π z) = t_hat z)
    (ht_min : ∀ z, ∀ t : 𝒳 × 𝒞 → ℝ,
      crtClusterObj μhat (!Am) α R z (t_hat z) ≤ crtClusterObj μhat (!Am) α R z t)
    (f : 𝒳 × 𝒞 → ℝ)
    (hres_int : Integrable (fun z ↦ f (z (Fin.last K₁)).2 *
      (({d : ℝ | d ∈ crtClusterEffectSet μhat Am (crtClusterOutcome Am (z (Fin.last K₁)))
        (t_hat z) (z (Fin.last K₁)).2}.indicator (fun _ ↦ (1 : ℝ))
          (crtClusterEffect (z (Fin.last K₁)))) - (1 - α))) P)
    (hdir_int : Integrable (fun z ↦ dirDeriv R (t_hat z) f) P)
    (hitp_int : Integrable (fun z ↦
      if crtClusterScore μhat (!Am) (z (Fin.last K₁)) = t_hat z (z (Fin.last K₁)).2 then
        |f (z (Fin.last K₁)).2| else 0) P) :
    |∫ z, f (z (Fin.last K₁)).2 *
        (({d : ℝ | d ∈ crtClusterEffectSet μhat Am (crtClusterOutcome Am (z (Fin.last K₁)))
          (t_hat z) (z (Fin.last K₁)).2}.indicator (fun _ ↦ (1 : ℝ))
            (crtClusterEffect (z (Fin.last K₁)))) - (1 - α)) ∂P| ≤
      penaltyError P R t_hat f +
        ∫ z, (if crtClusterScore μhat (!Am) (z (Fin.last K₁)) = t_hat z (z (Fin.last K₁)).2 then
          |f (z (Fin.last K₁)).2| else 0) ∂P := by
  let V : (Fin (K₁ + 1) → CRTClusterTuple 𝒳 𝒞) → Fin (K₁ + 1) → ℝ :=
    fun z i ↦ crtClusterScore μhat (!Am) (z i)
  have hequiv : IsDetEquivariant (permAction (n := K₁ + 1)) (permAction (n := K₁ + 1)) V :=
    (isDetEquivariant_def _ _ _).mpr fun π z ↦ funext fun i ↦ by simp [V, permAction_apply]
  have ht_thr : IsCSymmpiThreshold (permAction (n := K₁ + 1)) (permAction (n := K₁ + 1))
      (projMap crtClusterObs crtClusterProjEta) V (lastCoordProj K₁) α R t_hat :=
    (isCSymmpiThreshold_def _ _ _ _ _ _ _ _).mpr ⟨ht_inv, fun z f' ε ↦ by
      rw [← projCSymmpiObj_def, projCSymmpiObj_eq_crtClusterObj,
        ← projCSymmpiObj_def, projCSymmpiObj_eq_crtClusterObj]; exact ht_min z _⟩
  have hcov_eq : ∀ z, covIndicator crtClusterObs
      (projCSymmpiSet crtClusterObs crtClusterProjEta V (lastCoordProj K₁) t_hat) z =
      {d : ℝ | d ∈ crtClusterEffectSet μhat Am (crtClusterOutcome Am (z (Fin.last K₁)))
        (t_hat z) (z (Fin.last K₁)).2}.indicator (fun _ ↦ (1 : ℝ))
          (crtClusterEffect (z (Fin.last K₁))) := fun z ↦ by
    rw [covIndicator_projCSymmpiSet_eq]
    by_cases hc : crtClusterScore μhat (!Am) (z (Fin.last K₁)) ≤ t_hat z (z (Fin.last K₁)).2
    · have hc' : lastCoordProj K₁ (V z) ≤ t_hat z (projMap crtClusterObs crtClusterProjEta z) := by
        rw [projMap_crtClusterObs_eta]; simpa [lastCoordProj_apply, V] using hc
      rw [covIndicator_of_mem ((mem_cSymmpiSet_self_iff _ _ _ _ _).mpr hc'),
        Set.indicator_of_mem (s := {d : ℝ | d ∈ crtClusterEffectSet μhat Am _ (t_hat z) _})
          ((mem_crtClusterEffectSet_iff _ _ _ _).mpr hc)]
    · have hc' : ¬ lastCoordProj K₁ (V z) ≤ t_hat z (projMap crtClusterObs crtClusterProjEta z) :=
        fun h ↦ hc (by rw [projMap_crtClusterObs_eta] at h; simpa [lastCoordProj_apply, V] using h)
      rw [covIndicator_of_notMem (fun hm ↦ hc' ((mem_cSymmpiSet_self_iff _ _ _ _ _).mp hm)),
        Set.indicator_of_notMem (s := {d : ℝ | d ∈ crtClusterEffectSet μhat Am _ (t_hat z) _})
          (fun hm ↦ hc ((mem_crtClusterEffectSet_iff _ _ _ _).mp hm))]
  have hmain := projCSymmpi_near_conditional_coverage P (permAction (n := K₁ + 1))
    (permAction (n := K₁ + 1)) crtClusterObs crtClusterProjEta V (lastCoordProj K₁) α hR hdist
    hequiv ht_thr (fun π ↦ (measurable_permAction π).aemeasurable) f
    (by simpa only [projMap_crtClusterObs_eta, hcov_eq] using hres_int)
    hdir_int
    (by simpa only [projMap_crtClusterObs_eta, lastCoordProj_apply, V] using hitp_int)
  simpa only [projMap_crtClusterObs_eta, hcov_eq, interpError_def, lastCoordProj_apply, V]
    using hmain

/-- Cluster-level CRT near-conditional coverage deduced from a general variable-length hierarchical
law `P` satisfying **only `IsBetweenClusterExchangeable P`** (explicitly relaxing
`IsWithinClusterExchangeable P` as stated on `examples.tex:228`) and an arbitrary cluster subset
embedding `ι : Fin (K₁ + 1) ↪ Fin K` (modeling $\mathcal{I}_{a^\star} \cup \{m\}$ under
independent treatment assignment $A \perp Z$). -/
theorem crtCluster_near_conditional_coverage_of_hierarchical {K K₁ : ℕ} {𝒳 𝒞 : Type*}
    [AddCommMonoid 𝒳] [Module ℝ 𝒳] [MeasurableSpace 𝒳] [MeasurableAdd₂ 𝒳]
    [MeasurableConstSMul ℝ 𝒳] [MeasurableSpace 𝒞] [Nonempty 𝒞]
    (P : Measure (HierarchicalData K (CRTIndividual 𝒳 𝒞)))
    (hbetween : IsBetweenClusterExchangeable P) (ι : Fin (K₁ + 1) ↪ Fin K)
    (μhat : Bool → 𝒳 × 𝒞 → ℝ) (Am : Bool) (α : ℝ)
    {R : (𝒳 × 𝒞 → ℝ) → ℝ} (hR : IsConvexDirDiff R)
    {t_hat : (Fin (K₁ + 1) → CRTClusterTuple 𝒳 𝒞) → 𝒳 × 𝒞 → ℝ}
    (ht_inv : ∀ π : Equiv.Perm (Fin (K₁ + 1)), ∀ z, t_hat (permAction π z) = t_hat z)
    (ht_min : ∀ z, ∀ t : 𝒳 × 𝒞 → ℝ,
      crtClusterObj μhat (!Am) α R z (t_hat z) ≤ crtClusterObj μhat (!Am) α R z t)
    (f : 𝒳 × 𝒞 → ℝ)
    (hres_int : Integrable (fun z ↦ f (z (Fin.last K₁)).2 *
      (({d : ℝ | d ∈ crtClusterEffectSet μhat Am (crtClusterOutcome Am (z (Fin.last K₁)))
        (t_hat z) (z (Fin.last K₁)).2}.indicator (fun _ ↦ (1 : ℝ))
          (crtClusterEffect (z (Fin.last K₁)))) - (1 - α)))
      ((P.map (clusterSubset ι)).map (fun z i ↦ crtClusterTotalAvg (z i))))
    (hdir_int : Integrable (fun z ↦ dirDeriv R (t_hat z) f)
      ((P.map (clusterSubset ι)).map (fun z i ↦ crtClusterTotalAvg (z i))))
    (hitp_int : Integrable (fun z ↦
      if crtClusterScore μhat (!Am) (z (Fin.last K₁)) = t_hat z (z (Fin.last K₁)).2 then
        |f (z (Fin.last K₁)).2| else 0)
      ((P.map (clusterSubset ι)).map (fun z i ↦ crtClusterTotalAvg (z i)))) :
    let Q := (P.map (clusterSubset ι)).map (fun z i ↦ crtClusterTotalAvg (z i))
    |∫ z, f (z (Fin.last K₁)).2 *
        (({d : ℝ | d ∈ crtClusterEffectSet μhat Am (crtClusterOutcome Am (z (Fin.last K₁)))
          (t_hat z) (z (Fin.last K₁)).2}.indicator (fun _ ↦ (1 : ℝ))
            (crtClusterEffect (z (Fin.last K₁)))) - (1 - α)) ∂Q| ≤
      penaltyError Q R t_hat f +
        ∫ z, (if crtClusterScore μhat (!Am) (z (Fin.last K₁)) = t_hat z (z (Fin.last K₁)).2 then
          |f (z (Fin.last K₁)).2| else 0) ∂Q := by
  intro Q
  have hagg_meas : Measurable (fun z : HierarchicalData (K₁ + 1) (CRTIndividual 𝒳 𝒞) ↦
      fun i : Fin (K₁ + 1) ↦ crtClusterTotalAvg (z i)) :=
    Measurable.of_eval fun i ↦ measurable_crtClusterTotalAvg.comp (measurable_pi_apply i)
  have hsub_bet := isBetweenClusterExchangeable_clusterSubset hbetween ι
  have hQ_dist : IsDistInvariant (permAction (n := K₁ + 1) (Z₀ := CRTClusterTuple 𝒳 𝒞)) Q := by
    rw [isDistInvariant_def]; intro π
    dsimp only [Q]
    rw [Measure.map_map (measurable_permAction π) hagg_meas]
    have hcomm : permAction (Z₀ := CRTClusterTuple 𝒳 𝒞) π ∘
          (fun z : HierarchicalData (K₁ + 1) (CRTIndividual 𝒳 𝒞) ↦
            fun i ↦ crtClusterTotalAvg (z i)) =
        (fun z i ↦ crtClusterTotalAvg (z i)) ∘
          permAction (Z₀ := ClusterData (CRTIndividual 𝒳 𝒞)) π := by
      funext z i; simp [permAction_apply]
    rw [hcomm, ← Measure.map_map hagg_meas (measurable_permAction π),
      (isDistInvariant_def _ _).mp ((isBetweenClusterExchangeable_def _).mp hsub_bet) π]
  exact crtCluster_near_conditional_coverage Q hQ_dist μhat Am α hR ht_inv ht_min f
    hres_int hdir_int hitp_int

end Papers.arxiv_2605_17934

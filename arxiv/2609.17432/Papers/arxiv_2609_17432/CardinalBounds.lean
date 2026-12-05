module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jerzy Kąkol, "Normal sequences without
   strongly normal subsequences", arXiv:2609.17432, https://arxiv.org/abs/2609.17432. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.NormedSpace.BanachCardinality
public import PaperLib.SetTheory.BanachBiorthogonalConsistency.MartinsAxiom
public import PaperLib.Topology.Metrizable.CardinalInvariants
public import PaperLib.Topology.SelectionPrinciples.BaireCardinals
public import Papers.arxiv_2609_17432.LargeSets

import Mathlib.SetTheory.Cardinal.Finsupp

/-!
# Cardinal Bounds and Independence for Strongly Normal Subsequences

Formalization of Section 3 (, lines 271–357) of Jerzy Kąkol,
*"Normal sequences without strongly normal subsequences"*:

1. **Proposition 3.1**: every normal sequence in the dual of a Banach space
   of topological density `< 𝔟` admits a strongly normal subsequence.
2. **Density of $\ell_1(\Gamma)$**: for every infinite set $\Gamma$, the topological density of
   $\ell_1(\Gamma)$ equals $|\Gamma|$.
3. **Theorem B**: for every infinite cardinal $\kappa$,
   $\kappa < \mathfrak{b}$ implies $\mathsf{P}_\kappa$, whereas $\kappa \ge \mathfrak{c}$ implies
   $\neg \mathsf{P}_\kappa$.
4. **Corollary 3.2**: $\mathrm{CH}$ implies
   $\neg \mathsf{P}_{\aleph_1}$ while $\mathfrak{b} > \aleph_1$ (in particular
   $\mathrm{MA}(\aleph_1)$ or $\mathrm{MA} + \neg\mathrm{CH}$) implies $\mathsf{P}_{\aleph_1}$.
5. **Threshold cardinal $\theta$ bounds and monotonicity**:
   $\neg \mathsf{P}_{\aleph_1} \Rightarrow \mathfrak{b} = \aleph_1$, the equivalence
   $(\mathfrak{b} = \aleph_1 \Rightarrow \neg \mathsf{P}_{\aleph_1}) \Leftrightarrow
   (\mathsf{P}_{\aleph_1} \Leftrightarrow \aleph_1 < \mathfrak{b})$,
   $\aleph_0 < \mathfrak{b} \le \theta \le \mathfrak{c}$, and preservation of
   $\neg \mathsf{P}_\kappa$ for larger cardinals.

## Main declarations

- `Papers.arxiv_2609_17432` Proposition 3.1:
  `exists_stronglyNormalSequence_subseq_of_topologicalDensity_lt_boundingNumber`
  and `exists_stronglyNormalSequence_subseq_of_topologicalDensity_lt_boundingNumber₀`.
- `Papers.arxiv_2609_17432.topologicalDensity_lp_one_eq`:
  identity $\mathrm{dens}\,\ell_1(\Gamma) = |\Gamma|$.
- `Papers.arxiv_2609_17432.hasStronglyNormalSubseqProp_of_lt_boundingNumber`,
  `Papers.arxiv_2609_17432.thm_bounds`: Theorem B.
- `Papers.arxiv_2609_17432.cor_independence`: Corollary 3.2.
- `Papers.arxiv_2609_17432.boundingNumber_le_thresholdCardinal`,
  `Papers.arxiv_2609_17432.thresholdCardinal_le_continuum`,
  `Papers.arxiv_2609_17432.not_hasStronglyNormalSubseqProp_of_le`,
  `Papers.arxiv_2609_17432.not_hasStronglyNormalSubseqProp_aleph_one_of_eq_iff_iff_lt`:
  threshold bounds, monotonicity, and the $\aleph_1$ equivalence.

## Source correspondence

- `Kakol_normal_sequences_revised.tex`:
  - Section 3, lines 271–357.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_17432

open Cardinal Filter Topology
open scoped ENNReal

section SmallDensity

universe u

/-- **Proposition 3.1**: if `E : Type u` is a normed space whose
topological density is strictly less than `𝔟`, then every normal sequence in `StrongDual 𝕜 E`
admits a strictly increasing subsequence that is strongly normal. -/
theorem exists_stronglyNormalSequence_subseq_of_topologicalDensity_lt_boundingNumber
    {𝕜 : Type*} [RCLike 𝕜] {E : Type u} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (hd : Cardinal.lift.{0, u} (TopologicalSpace.topologicalDensity E) <
      Cardinal.lift.{u, 0} Cardinal.boundingNumber)
    {y : ℕ → StrongDual 𝕜 E} (hy : IsNormalSequence y) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ IsStronglyNormalSequence (y ∘ φ) := by
  classical
  obtain ⟨hy_norm, hy_lim⟩ := isNormalSequence_iff.mp hy
  obtain ⟨D, hD_dense, hD_card⟩ := TopologicalSpace.exists_dense_card_eq_topologicalDensity E
  have hrate : ∀ (x : D) (k : ℕ), ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ‖y n x.1‖ ≤ (1 / 2 : ℝ) ^ k := by
    intro x k
    have hlim : Tendsto (fun n : ℕ ↦ ‖y n x.1‖) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mp (hy_lim x.1)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim ((1 / 2 : ℝ) ^ k) (by positivity)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hnd := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hnd
    exact hnd.le
  choose f hf using hrate
  have hD_lt : #D < Cardinal.lift.{u} Cardinal.boundingNumber := by
    rw [hD_card]
    simpa only [Cardinal.lift_uzero] using hd
  obtain ⟨g, hg⟩ := Cardinal.exists_eventually_le_of_mk_lt_boundingNumber f hD_lt
  let φ : ℕ → ℕ := Nat.rec (g 0) fun k prev ↦ max (prev + 1) (g (k + 1))
  have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
    lt_max_iff.mpr (Or.inl (Nat.lt_succ_self (φ k)))
  have hg_le_φ : ∀ k : ℕ, g k ≤ φ k := fun k ↦ by
    cases k with
    | zero => exact le_rfl
    | succ k => exact le_max_right (φ k + 1) (g (k + 1))
  have hD_sub : D ⊆ (summabilityDomain (y ∘ φ) : Set E) := by
    intro x hxD
    rw [SetLike.mem_coe, mem_summabilityDomain_iff]
    obtain ⟨K, hK⟩ := eventually_atTop.mp (hg ⟨x, hxD⟩)
    have hshift : Summable (fun j : ℕ ↦ ‖(y ∘ φ) (j + K) x‖) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
        ((summable_nat_add_iff K).mpr summable_geometric_two)
      exact hf ⟨x, hxD⟩ (j + K) (φ (j + K)) ((hK (j + K) (Nat.le_add_left K j)).trans (hg_le_φ _))
    exact (summable_nat_add_iff K).mp hshift
  exact ⟨φ, hφ_strict, isStronglyNormalSequence_iff.mpr
    ⟨fun k ↦ hy_norm (φ k), hD_dense.mono hD_sub⟩⟩

/-- `Type 0` specialization of Proposition 3.1. -/
theorem exists_stronglyNormalSequence_subseq_of_topologicalDensity_lt_boundingNumber₀
    {𝕜 : Type*} [RCLike 𝕜] {E : Type} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (hd : TopologicalSpace.topologicalDensity E < Cardinal.boundingNumber)
    {y : ℕ → StrongDual 𝕜 E} (hy : IsNormalSequence y) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ IsStronglyNormalSequence (y ∘ φ) :=
  exists_stronglyNormalSequence_subseq_of_topologicalDensity_lt_boundingNumber
    (by simpa only [Cardinal.lift_id] using hd) hy

end SmallDensity

section LpDensity

universe u v

private def rclikeGridElem (𝕜 : Type v) [RCLike 𝕜] (q : ℚ × ℚ) : 𝕜 :=
  ((q.1 : ℝ) : 𝕜) + ((q.2 : ℝ) : 𝕜) * RCLike.I

private lemma rclikeGridElem_zero (𝕜 : Type v) [RCLike 𝕜] : rclikeGridElem 𝕜 0 = 0 := by
  simp [rclikeGridElem]

private lemma norm_rclike_I_le_one (𝕜 : Type v) [RCLike 𝕜] : ‖(RCLike.I : 𝕜)‖ ≤ 1 := by
  rcases eq_or_ne (RCLike.I : 𝕜) 0 with h0 | hne
  · simp [h0]
  · exact le_of_eq (RCLike.norm_I_of_ne_zero hne)

private lemma denseRange_rclikeGridElem (𝕜 : Type v) [RCLike 𝕜] :
    DenseRange (rclikeGridElem 𝕜) := by
  rw [Metric.denseRange_iff]
  intro z ε hε
  obtain ⟨q₁, hq₁⟩ :=
    Metric.denseRange_iff.mp Rat.denseRange_cast (RCLike.re z) (ε / 2) (half_pos hε)
  obtain ⟨q₂, hq₂⟩ :=
    Metric.denseRange_iff.mp Rat.denseRange_cast (RCLike.im z) (ε / 2) (half_pos hε)
  refine ⟨(q₁, q₂), ?_⟩
  rw [dist_eq_norm]
  have hsplit : z - rclikeGridElem 𝕜 (q₁, q₂) =
      (((RCLike.re z - (q₁ : ℝ) : ℝ) : 𝕜)) +
        (((RCLike.im z - (q₂ : ℝ) : ℝ) : 𝕜)) * RCLike.I := by
    dsimp only [rclikeGridElem]
    conv_lhs => rw [← RCLike.re_add_im z]
    push_cast
    ring
  rw [hsplit]
  have h1 : ‖(((RCLike.re z - (q₁ : ℝ) : ℝ) : 𝕜))‖ < ε / 2 := by
    rw [RCLike.norm_ofReal, ← Real.dist_eq]
    exact hq₁
  have h2 : ‖(((RCLike.im z - (q₂ : ℝ) : ℝ) : 𝕜)) * RCLike.I‖ ≤ ε / 2 := by
    calc
      ‖(((RCLike.im z - (q₂ : ℝ) : ℝ) : 𝕜)) * RCLike.I‖
          = ‖(((RCLike.im z - (q₂ : ℝ) : ℝ) : 𝕜))‖ * ‖(RCLike.I : 𝕜)‖ := norm_mul _ _
      _ ≤ ‖(((RCLike.im z - (q₂ : ℝ) : ℝ) : 𝕜))‖ * 1 :=
        mul_le_mul_of_nonneg_left (norm_rclike_I_le_one 𝕜) (norm_nonneg _)
      _ = dist (RCLike.im z) (q₂ : ℝ) := by
        rw [mul_one, RCLike.norm_ofReal, Real.dist_eq]
      _ ≤ ε / 2 := hq₂.le
  have htri := norm_add_le (((RCLike.re z - (q₁ : ℝ) : ℝ) : 𝕜))
    ((((RCLike.im z - (q₂ : ℝ) : ℝ) : 𝕜)) * RCLike.I)
  linarith

private lemma norm_sub_finset_single_eq (𝕜 : Type v) [RCLike 𝕜] {Γ : Type u} [DecidableEq Γ]
    (x : lp (fun _ : Γ ↦ 𝕜) 1) (s : Finset Γ) :
    ‖x - ∑ γ ∈ s, x γ • lp.single 1 γ (1 : 𝕜)‖ = ‖x‖ - ∑ γ ∈ s, ‖x γ‖ := by
  let y : lp (fun _ : Γ ↦ 𝕜) 1 := x - ∑ γ ∈ s, x γ • lp.single 1 γ (1 : 𝕜)
  have hy_coord : ∀ γ : Γ, y γ = if γ ∈ s then 0 else x γ := by
    intro γ
    change x γ - (∑ γ' ∈ s, x γ' • lp.single 1 γ' (1 : 𝕜)) γ = _
    rw [lp.coeFn_sum, Finset.sum_apply]
    by_cases hγ : γ ∈ s
    · rw [Finset.sum_eq_single γ]
      · simp [hγ, lp.coeFn_single]
      · intro γ' _ hne
        simp [lp.coeFn_single, hne.symm]
      · intro hnot
        exact False.elim (hnot hγ)
    · rw [Finset.sum_eq_zero]
      · simp [hγ]
      · intro γ' hγ'
        have hne : γ ≠ γ' := fun h ↦ hγ (h ▸ hγ')
        simp [lp.coeFn_single, hne]
  have hsum_split : HasSum (fun γ : Γ ↦ ‖y γ‖ + if γ ∈ s then ‖x γ‖ else 0) ‖x‖ := by
    refine (lp.hasSum_norm_one x).congr_fun fun γ ↦ ?_
    rw [hy_coord]
    split_ifs <;> simp
  have hsum_mem : HasSum (fun γ : Γ ↦ if γ ∈ s then ‖x γ‖ else 0) (∑ γ ∈ s, ‖x γ‖) := by
    refine tendsto_nhds_of_eventually_eq (Filter.eventually_atTop.mpr ⟨s, fun t hst ↦ ?_⟩)
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hst]
  exact (lp.hasSum_norm_one y).unique (by simpa using hsum_split.sub hsum_mem)

private noncomputable def finsetGridSum (𝕜 : Type v) [RCLike 𝕜] {Γ : Type u} [DecidableEq Γ]
    (u : Γ →₀ ℚ × ℚ) : lp (fun _ : Γ ↦ 𝕜) 1 :=
  ∑ γ ∈ u.support, rclikeGridElem 𝕜 (u γ) • lp.single (E := fun _ : Γ ↦ 𝕜) 1 γ (1 : 𝕜)

private noncomputable def finsetGridSumAux (𝕜 : Type v) [RCLike 𝕜] {Γ : Type u} [DecidableEq Γ]
    (s : Finset Γ) (q : Γ → ℚ × ℚ) : lp (fun _ : Γ ↦ 𝕜) 1 :=
  ∑ γ ∈ s, rclikeGridElem 𝕜 (q γ) • lp.single (E := fun _ : Γ ↦ 𝕜) 1 γ (1 : 𝕜)

private lemma norm_finsetGridSum_sub_le {𝕜 : Type v} [RCLike 𝕜] {Γ : Type u} [DecidableEq Γ]
    (s : Finset Γ) (x : lp (fun _ : Γ ↦ 𝕜) 1) (q : Γ → ℚ × ℚ) {δ : ℝ}
    (hq : ∀ γ : Γ, dist (x γ) (rclikeGridElem 𝕜 (q γ)) < δ) :
    ‖finsetGridSumAux 𝕜 s q - ∑ γ ∈ s, x γ • lp.single (E := fun _ : Γ ↦ 𝕜) 1 γ (1 : 𝕜)‖ ≤
      (s.card : ℝ) * δ := by
  dsimp only [finsetGridSumAux]
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le s _).trans ?_
  have hterm : ∀ γ ∈ s,
      ‖rclikeGridElem 𝕜 (q γ) • lp.single (E := fun _ : Γ ↦ 𝕜) 1 γ (1 : 𝕜) -
          x γ • lp.single (E := fun _ : Γ ↦ 𝕜) 1 γ (1 : 𝕜)‖ ≤ δ := by
    intro γ _
    rw [← sub_smul, norm_smul, lp.norm_single (E := fun _ : Γ ↦ 𝕜) one_pos γ (1 : 𝕜),
      norm_one, mul_one, ← dist_eq_norm, dist_comm]
    exact (hq γ).le
  exact (Finset.sum_le_sum hterm).trans (by simp)

private lemma dense_range_finsetGridSum (𝕜 : Type v) [RCLike 𝕜] (Γ : Type u) [DecidableEq Γ] :
    Dense (Set.range (finsetGridSum 𝕜 (Γ := Γ))) := by
  rw [Metric.dense_iff]
  intro x ε hε
  obtain ⟨s, hs⟩ := Filter.eventually_atTop.mp
    (Metric.tendsto_nhds.mp (lp.hasSum_norm_one x) (ε / 2) (half_pos hε))
  have htail : ‖x - ∑ γ ∈ s, x γ • lp.single (E := fun _ : Γ ↦ 𝕜) 1 γ (1 : 𝕜)‖ < ε / 2 := by
    rw [norm_sub_finset_single_eq]
    have hs' := hs s le_rfl
    have hle : ∑ γ ∈ s, ‖x γ‖ ≤ ‖x‖ := by
      rw [← (lp.hasSum_norm_one x).tsum_eq]
      exact (lp.hasSum_norm_one x).summable.sum_le_tsum s (fun _ _ ↦ norm_nonneg _)
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at hs'
    exact hs'
  let δ : ℝ := ε / (2 * ((s.card : ℝ) + 1))
  have hδ : 0 < δ := by positivity
  choose q hq using fun γ : Γ ↦
    Metric.denseRange_iff.mp (denseRange_rclikeGridElem 𝕜) (x γ) δ hδ
  let u : Γ →₀ ℚ × ℚ :=
    { support := s.filter fun γ ↦ q γ ≠ 0
      toFun := fun γ ↦ if γ ∈ s then q γ else 0
      mem_support_toFun := fun γ ↦ by
        simp only [Finset.mem_filter, ne_eq]
        constructor
        · rintro ⟨hγs, hq0⟩
          simpa [hγs] using hq0
        · intro hne
          by_cases hγs : γ ∈ s
          · exact ⟨hγs, by simpa [hγs] using hne⟩
          · simp [hγs] at hne }
  have hsupp : u.support ⊆ s := Finset.filter_subset _ _
  have hu_eq : finsetGridSum 𝕜 u = finsetGridSumAux 𝕜 s q := by
    dsimp only [finsetGridSum, finsetGridSumAux]
    rw [← Finset.sum_subset hsupp]
    · refine Finset.sum_congr rfl fun γ hγ ↦ ?_
      have huγ : u γ = q γ := ite_eq_left_iff.mpr fun h ↦ absurd (hsupp hγ) h
      rw [huγ]
    · intro γ hγs hnot
      have hq0 : q γ = 0 := by
        by_contra hne
        exact hnot (Finset.mem_filter.mpr ⟨hγs, hne⟩)
      rw [hq0, rclikeGridElem_zero, zero_smul]
  have hfin_err :
      ‖finsetGridSum 𝕜 u - ∑ γ ∈ s, x γ • lp.single (E := fun _ : Γ ↦ 𝕜) 1 γ (1 : 𝕜)‖ <
        ε / 2 := by
    rw [hu_eq]
    refine (norm_finsetGridSum_sub_le s x q hq).trans_lt ?_
    dsimp only [δ]
    rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  refine ⟨finsetGridSum 𝕜 u, ?_, ⟨u, rfl⟩⟩
  rw [Metric.mem_ball]
  calc
    dist (finsetGridSum 𝕜 u) x
        ≤ dist (finsetGridSum 𝕜 u)
            (∑ γ ∈ s, x γ • lp.single (E := fun _ : Γ ↦ 𝕜) 1 γ (1 : 𝕜)) +
            dist (∑ γ ∈ s, x γ • lp.single (E := fun _ : Γ ↦ 𝕜) 1 γ (1 : 𝕜)) x :=
      dist_triangle _ _ _
    _ = ‖finsetGridSum 𝕜 u - ∑ γ ∈ s, x γ • lp.single (E := fun _ : Γ ↦ 𝕜) 1 γ (1 : 𝕜)‖ +
        ‖x - ∑ γ ∈ s, x γ • lp.single (E := fun _ : Γ ↦ 𝕜) 1 γ (1 : 𝕜)‖ := by
      rw [dist_eq_norm, dist_comm, dist_eq_norm]
    _ < ε / 2 + ε / 2 := add_lt_add hfin_err htail
    _ = ε := add_halves ε

private lemma mk_finsupp_rat_prod_le (Γ : Type u) [Infinite Γ] :
    Cardinal.lift.{v, u} #(Γ →₀ ℚ × ℚ) ≤ Cardinal.lift.{v, u} #Γ := by
  let liftFun : (Γ →₀ ℚ × ℚ) → (ULift.{v, u} Γ →₀ ULift.{max u v, 0} (ℚ × ℚ)) := fun u ↦
    (u.mapRange (ULift.up : ℚ × ℚ → ULift.{max u v, 0} (ℚ × ℚ)) rfl).embDomain
      Equiv.ulift.symm.toEmbedding
  have hlift_inj : Function.Injective liftFun := fun u₁ u₂ h ↦ by
    have h1 := Finsupp.embDomain_injective _ h
    exact Finsupp.ext fun γ ↦ ULift.up_injective (DFunLike.congr_fun h1 γ)
  have hQ_le : #(ULift.{max u v, 0} (ℚ × ℚ)) ≤ #(ULift.{v, u} Γ) := by
    calc
      #(ULift.{max u v, 0} (ℚ × ℚ)) = Cardinal.lift.{max u v, 0} #(ℚ × ℚ) := Cardinal.mk_uLift _
      _ ≤ Cardinal.lift.{max u v, 0} Cardinal.aleph0.{0} :=
        Cardinal.lift_le.mpr Cardinal.mk_le_aleph0
      _ = Cardinal.aleph0.{max u v} := Cardinal.lift_aleph0
      _ = Cardinal.lift.{v, u} Cardinal.aleph0.{u} := Cardinal.lift_aleph0.symm
      _ ≤ Cardinal.lift.{v, u} #Γ := Cardinal.lift_le.mpr (Cardinal.aleph0_le_mk Γ)
      _ = #(ULift.{v, u} Γ) := (Cardinal.mk_uLift Γ).symm
  calc
    Cardinal.lift.{v, u} #(Γ →₀ ℚ × ℚ) = #(ULift.{v, u} (Γ →₀ ℚ × ℚ)) :=
      (Cardinal.mk_uLift _).symm
    _ ≤ #(ULift.{v, u} Γ →₀ ULift.{max u v, 0} (ℚ × ℚ)) :=
      Cardinal.mk_le_of_injective (hlift_inj.comp ULift.down_injective)
    _ = max #(ULift.{v, u} Γ) #(ULift.{max u v, 0} (ℚ × ℚ)) :=
      Cardinal.mk_finsupp_of_infinite (ULift.{v, u} Γ) (ULift.{max u v, 0} (ℚ × ℚ))
    _ = #(ULift.{v, u} Γ) := max_eq_left hQ_le
    _ = Cardinal.lift.{v, u} #Γ := Cardinal.mk_uLift Γ

private lemma topologicalDensity_lp_one_eq_lift (𝕜 : Type v) [RCLike 𝕜] (Γ : Type u) [Infinite Γ] :
    TopologicalSpace.topologicalDensity (lp (fun _ : Γ ↦ 𝕜) 1) = Cardinal.lift.{v, u} #Γ := by
  classical
  refine le_antisymm ?_ ?_
  · have hrange : #(Set.range (finsetGridSum 𝕜 (Γ := Γ))) ≤ Cardinal.lift.{v, u} #(Γ →₀ ℚ × ℚ) := by
      have h1 := Cardinal.mk_range_le_lift (f := finsetGridSum 𝕜 (Γ := Γ))
      have hlift_eq : Cardinal.lift.{max u v, u} #(Γ →₀ ℚ × ℚ) =
          Cardinal.lift.{v, u} #(Γ →₀ ℚ × ℚ) :=
        Cardinal.mk_congr (Equiv.ulift.trans Equiv.ulift.symm)
      rw [Cardinal.lift_id'.{u, max u v}, hlift_eq] at h1
      exact h1
    exact (TopologicalSpace.topologicalDensity_le_card_of_dense
      (dense_range_finsetGridSum 𝕜 Γ)).trans (hrange.trans (mk_finsupp_rat_prod_le.{u, v} Γ))
  · obtain ⟨D, hD_dense, hD_card⟩ :=
      TopologicalSpace.exists_dense_card_eq_topologicalDensity (lp (fun _ : Γ ↦ 𝕜) 1)
    have hchoose : ∀ γ : Γ, ∃ d : D,
        dist (d : lp (fun _ : Γ ↦ 𝕜) 1) (lp.single (E := fun _ : Γ ↦ 𝕜) 1 γ (1 : 𝕜)) < 1 / 2 :=
      fun γ ↦ by
        obtain ⟨d, hd_ball, hdD⟩ := Metric.dense_iff.mp hD_dense
          (lp.single (E := fun _ : Γ ↦ 𝕜) 1 γ (1 : 𝕜)) (1 / 2) (by norm_num)
        exact ⟨⟨d, hdD⟩, by simpa [Metric.mem_ball] using hd_ball⟩
    choose f hf using hchoose
    have hf_inj : Function.Injective f := by
      intro γ₁ γ₂ h
      by_contra hne
      have htri : dist (lp.single (E := fun _ : Γ ↦ 𝕜) 1 γ₁ (1 : 𝕜))
          (lp.single (E := fun _ : Γ ↦ 𝕜) 1 γ₂ (1 : 𝕜)) < 1 := by
        calc
          dist (lp.single (E := fun _ : Γ ↦ 𝕜) 1 γ₁ (1 : 𝕜))
              (lp.single (E := fun _ : Γ ↦ 𝕜) 1 γ₂ (1 : 𝕜))
              ≤ dist (lp.single (E := fun _ : Γ ↦ 𝕜) 1 γ₁ (1 : 𝕜))
                  (f γ₁ : lp (fun _ : Γ ↦ 𝕜) 1) +
                  dist (f γ₁ : lp (fun _ : Γ ↦ 𝕜) 1)
                    (lp.single (E := fun _ : Γ ↦ 𝕜) 1 γ₂ (1 : 𝕜)) :=
            dist_triangle _ _ _
          _ < 1 / 2 + 1 / 2 := by
            rw [dist_comm (lp.single (E := fun _ : Γ ↦ 𝕜) 1 γ₁ (1 : 𝕜)), h]
            exact add_lt_add (by rw [← h]; exact hf γ₁) (hf γ₂)
          _ = 1 := by norm_num
      have hcoord : (1 : ℝ) ≤ dist (lp.single (E := fun _ : Γ ↦ 𝕜) 1 γ₁ (1 : 𝕜))
          (lp.single (E := fun _ : Γ ↦ 𝕜) 1 γ₂ (1 : 𝕜)) := by
        rw [dist_eq_norm]
        have hle := lp.norm_apply_le_norm (by norm_num : (1 : ℝ≥0∞) ≠ 0)
          (lp.single (E := fun _ : Γ ↦ 𝕜) 1 γ₁ (1 : 𝕜) -
            lp.single (E := fun _ : Γ ↦ 𝕜) 1 γ₂ (1 : 𝕜)) γ₁
        have hval : (lp.single (E := fun _ : Γ ↦ 𝕜) 1 γ₁ (1 : 𝕜) -
            lp.single (E := fun _ : Γ ↦ 𝕜) 1 γ₂ (1 : 𝕜)) γ₁ = 1 := by
          change (lp.single (E := fun _ : Γ ↦ 𝕜) 1 γ₁ (1 : 𝕜) : lp (fun _ : Γ ↦ 𝕜) 1) γ₁ -
            (lp.single (E := fun _ : Γ ↦ 𝕜) 1 γ₂ (1 : 𝕜) : lp (fun _ : Γ ↦ 𝕜) 1) γ₁ = 1
          rw [lp.coeFn_single, lp.coeFn_single, Pi.single_apply, Pi.single_apply,
            ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hne), sub_zero]
        rw [hval, norm_one] at hle
        exact hle
      linarith
    have hle := Cardinal.lift_mk_le_lift_mk_of_injective hf_inj
    have hlift_eq : Cardinal.lift.{max u v, u} #Γ = Cardinal.lift.{v, u} #Γ :=
      Cardinal.mk_congr (Equiv.ulift.trans Equiv.ulift.symm)
    rw [hlift_eq, Cardinal.lift_id'.{u, max u v}, hD_card] at hle
    exact hle

/-- **Density of $\ell_1(\Gamma)$**: for every scalar field `𝕜` (`[RCLike 𝕜]`) and infinite index
set `Γ : Type u`, the topological density of `lp (fun _ : Γ ↦ 𝕜) 1` equals `#Γ`. -/
theorem topologicalDensity_lp_one_eq (𝕜 : Type u) [RCLike 𝕜] (Γ : Type u) [Infinite Γ] :
    TopologicalSpace.topologicalDensity (lp (fun _ : Γ ↦ 𝕜) 1) = #Γ := by
  simpa using topologicalDensity_lp_one_eq_lift 𝕜 Γ

end LpDensity

section TheoremBAndIndependence

universe u v

/-- Positive direction of Theorem B: for every infinite cardinal
`κ < 𝔟`, property $\mathsf{P}_\kappa$ holds. -/
theorem hasStronglyNormalSubseqProp_of_lt_boundingNumber (𝕜 : Type v) [RCLike 𝕜]
    {κ : Cardinal.{u}} (hκ₀ : Cardinal.aleph0.{u} ≤ κ)
    (hκ : κ < Cardinal.lift.{u, 0} Cardinal.boundingNumber) :
    HasStronglyNormalSubseqProp.{u} 𝕜 κ := by
  intro Γ hΓ y hy
  have hinf : Infinite Γ := Cardinal.aleph0_le_mk_iff.mp (hΓ ▸ hκ₀)
  have hd_eq : TopologicalSpace.topologicalDensity (lp (fun _ : Γ ↦ 𝕜) 1) =
      Cardinal.lift.{v, u} κ := by
    rw [topologicalDensity_lp_one_eq_lift 𝕜 Γ, hΓ]
  have hd_lt :
      Cardinal.lift.{0, max u v} (TopologicalSpace.topologicalDensity (lp (fun _ : Γ ↦ 𝕜) 1)) <
        Cardinal.lift.{max u v, 0} Cardinal.boundingNumber := by
    rw [hd_eq]
    have h1 := Cardinal.lift_lt.mpr hκ
    simpa only [Cardinal.lift_lift, Cardinal.lift_uzero] using h1
  exact exists_stronglyNormalSequence_subseq_of_topologicalDensity_lt_boundingNumber hd_lt hy

/-- **Theorem B**: for every infinite cardinal $\kappa$,
$\kappa < \mathfrak{b}$ implies $\mathsf{P}_\kappa$, whereas $\kappa \ge \mathfrak{c}$ implies
$\neg \mathsf{P}_\kappa$. -/
theorem thm_bounds (𝕜 : Type v) [RCLike 𝕜] {κ : Cardinal.{u}} (hκ₀ : Cardinal.aleph0.{u} ≤ κ) :
    (κ < Cardinal.lift.{u, 0} Cardinal.boundingNumber → HasStronglyNormalSubseqProp.{u} 𝕜 κ) ∧
      (Cardinal.continuum.{u} ≤ κ → ¬ HasStronglyNormalSubseqProp.{u} 𝕜 κ) :=
  ⟨hasStronglyNormalSubseqProp_of_lt_boundingNumber 𝕜 hκ₀,
    not_hasStronglyNormalSubseqProp_of_continuum_le 𝕜⟩

/-- Standard Lean axioms lower bound $\aleph_1 \le \mathfrak{b}$. -/
theorem aleph_one_le_boundingNumber : Cardinal.aleph 1 ≤ Cardinal.boundingNumber :=
  Cardinal.aleph_one_le_boundingNumber

/-- Standard Lean axioms upper bound $\mathfrak{b} \le \mathfrak{c}$. -/
theorem boundingNumber_le_continuum : Cardinal.boundingNumber ≤ Cardinal.continuum.{0} :=
  Cardinal.boundingNumber_le_continuum

/-- Under the Continuum Hypothesis ($\mathrm{CH}$), property $\mathsf{P}_{\aleph_1}$ fails. -/
theorem not_hasStronglyNormalSubseqProp_aleph_one_of_ch (𝕜 : Type*) [RCLike 𝕜]
    (hCH : Cardinal.ContinuumHypothesis) :
    ¬ HasStronglyNormalSubseqProp.{0} 𝕜 (Cardinal.aleph 1) :=
  not_hasStronglyNormalSubseqProp_of_continuum_le 𝕜
    (Cardinal.continuumHypothesis_iff.mp hCH).le

/-- Whenever $\mathfrak{b} > \aleph_1$, property $\mathsf{P}_{\aleph_1}$ holds. -/
theorem hasStronglyNormalSubseqProp_aleph_one_of_aleph_one_lt_boundingNumber
    (𝕜 : Type*) [RCLike 𝕜] (hb : Cardinal.aleph 1 < Cardinal.boundingNumber) :
    HasStronglyNormalSubseqProp.{0} 𝕜 (Cardinal.aleph 1) :=
  hasStronglyNormalSubseqProp_of_lt_boundingNumber 𝕜 (Cardinal.aleph0_le_aleph 1)
    (by simpa using hb)

/-- Under Martin's Axiom $\mathrm{MA}(\aleph_1)$, property $\mathsf{P}_{\aleph_1}$ holds. -/
theorem hasStronglyNormalSubseqProp_aleph_one_of_ma (𝕜 : Type*) [RCLike 𝕜]
    (hMA : Cardinal.MartinsAxiom (Cardinal.aleph 1)) :
    HasStronglyNormalSubseqProp.{0} 𝕜 (Cardinal.aleph 1) :=
  hasStronglyNormalSubseqProp_aleph_one_of_aleph_one_lt_boundingNumber 𝕜
    hMA.aleph_one_lt_boundingNumber

/-- **Corollary 3.2**: $\mathrm{CH}$ implies
$\neg\mathsf{P}_{\aleph_1}$, while $\mathfrak{b} > \aleph_1$ (and in particular
$\mathrm{MA}(\aleph_1)$ or $\mathrm{MA} + \neg\mathrm{CH}$) implies $\mathsf{P}_{\aleph_1}$. -/
theorem cor_independence (𝕜 : Type*) [RCLike 𝕜] :
    (Cardinal.ContinuumHypothesis → ¬ HasStronglyNormalSubseqProp.{0} 𝕜 (Cardinal.aleph 1)) ∧
      (Cardinal.aleph 1 < Cardinal.boundingNumber →
        HasStronglyNormalSubseqProp.{0} 𝕜 (Cardinal.aleph 1)) ∧
      (Cardinal.MartinsAxiom (Cardinal.aleph 1) →
        HasStronglyNormalSubseqProp.{0} 𝕜 (Cardinal.aleph 1)) ∧
      (Cardinal.MartinsAxiomFull.{0} →
        Cardinal.boundingNumber = Cardinal.continuum.{0} ∧
          (¬ Cardinal.ContinuumHypothesis →
            HasStronglyNormalSubseqProp.{0} 𝕜 (Cardinal.aleph 1))) := by
  refine ⟨not_hasStronglyNormalSubseqProp_aleph_one_of_ch 𝕜,
    hasStronglyNormalSubseqProp_aleph_one_of_aleph_one_lt_boundingNumber 𝕜,
    hasStronglyNormalSubseqProp_aleph_one_of_ma 𝕜, fun hMA ↦ ⟨hMA.boundingNumber_eq_continuum, ?_⟩⟩
  intro hnotCH
  have hne : Cardinal.aleph 1 ≠ Cardinal.continuum.{0} :=
    fun h ↦ hnotCH (Cardinal.continuumHypothesis_iff.mpr h.symm)
  have hlt : Cardinal.aleph 1 < Cardinal.continuum.{0} :=
    lt_of_le_of_ne Cardinal.aleph_one_le_continuum hne
  rw [← hMA.boundingNumber_eq_continuum] at hlt
  exact hasStronglyNormalSubseqProp_aleph_one_of_aleph_one_lt_boundingNumber 𝕜 hlt

end TheoremBAndIndependence

section ThresholdCardinal

/-- Contrapositive of Proposition 3.1 at $\aleph_1$: if $\neg\mathsf{P}_{\aleph_1}$, then
$\mathfrak{b} = \aleph_1$. -/
theorem boundingNumber_eq_aleph_one_of_not_hasStronglyNormalSubseqProp_aleph_one
    (𝕜 : Type*) [RCLike 𝕜] (h : ¬ HasStronglyNormalSubseqProp.{0} 𝕜 (Cardinal.aleph 1)) :
    Cardinal.boundingNumber = Cardinal.aleph 1 := by
  refine le_antisymm ?_ aleph_one_le_boundingNumber
  by_contra! hlt
  exact h (hasStronglyNormalSubseqProp_aleph_one_of_aleph_one_lt_boundingNumber 𝕜 hlt)

private lemma thresholdCardinal_mem_set (𝕜 : Type*) [RCLike 𝕜] :
    thresholdCardinal 𝕜 ∈
      {κ : Cardinal.{0} | Cardinal.aleph0 ≤ κ ∧ ¬ HasStronglyNormalSubseqProp.{0} 𝕜 κ} :=
  csInf_mem ⟨Cardinal.continuum.{0}, Cardinal.aleph0_le_continuum,
    not_hasStronglyNormalSubseqProp_of_continuum_le 𝕜 le_rfl⟩

/-- The threshold cardinal $\theta$ is infinite ($\aleph_0 \le \theta$). -/
theorem aleph0_le_thresholdCardinal (𝕜 : Type*) [RCLike 𝕜] :
    Cardinal.aleph0 ≤ thresholdCardinal 𝕜 :=
  (thresholdCardinal_mem_set 𝕜).1

/-- Property $\mathsf{P}_\theta$ fails at the threshold cardinal $\theta$. -/
theorem not_hasStronglyNormalSubseqProp_thresholdCardinal (𝕜 : Type*) [RCLike 𝕜] :
    ¬ HasStronglyNormalSubseqProp.{0} 𝕜 (thresholdCardinal 𝕜) :=
  (thresholdCardinal_mem_set 𝕜).2

/-- Lower bound $\mathfrak{b} \le \theta$ on the threshold cardinal. -/
theorem boundingNumber_le_thresholdCardinal (𝕜 : Type*) [RCLike 𝕜] :
    Cardinal.boundingNumber ≤ thresholdCardinal 𝕜 := by
  by_contra! hlt
  exact not_hasStronglyNormalSubseqProp_thresholdCardinal 𝕜
    (hasStronglyNormalSubseqProp_of_lt_boundingNumber 𝕜
      (aleph0_le_thresholdCardinal 𝕜) (by simpa using hlt))

/-- Upper bound $\theta \le \mathfrak{c}$ on the threshold cardinal. -/
theorem thresholdCardinal_le_continuum (𝕜 : Type*) [RCLike 𝕜] :
    thresholdCardinal 𝕜 ≤ Cardinal.continuum.{0} :=
  csInf_le (OrderBot.bddBelow _)
    ⟨Cardinal.aleph0_le_continuum, not_hasStronglyNormalSubseqProp_of_continuum_le 𝕜 le_rfl⟩

private lemma surjective_restrictLpOne (𝕜 : Type*) [RCLike 𝕜] {α β : Type*} (ι : α ↪ β) :
    Function.Surjective (restrictLpOne 𝕜 ι) := by
  intro z
  let x₀ : β → 𝕜 := Function.extend ι (fun a ↦ z a) (fun _ ↦ 0)
  have hx₀_mem : Memℓp x₀ 1 := by
    refine memℓp_gen ?_
    have hz : Summable (fun a : α ↦ ‖z a‖) := (lp.hasSum_norm_one z).summable
    have hx₀_sum : Summable (fun b : β ↦ ‖x₀ b‖) := by
      rw [← Function.Injective.summable_iff ι.injective (f := fun b : β ↦ ‖x₀ b‖)]
      · refine hz.congr fun a ↦ ?_
        dsimp only [Function.comp_apply]
        exact congrArg norm (ι.injective.extend_apply (fun a ↦ z a) (fun _ ↦ 0) a).symm
      · intro b hb
        dsimp only [x₀]
        rw [Function.extend_apply' _ _ _ hb, norm_zero]
    exact hx₀_sum.congr fun b ↦ by rw [ENNReal.toReal_one, Real.rpow_one]
  refine ⟨⟨x₀, hx₀_mem⟩, ?_⟩
  apply lp.ext
  funext a
  rw [restrictLpOne_apply]
  exact ι.injective.extend_apply (fun a ↦ z a) (fun _ ↦ 0) a

/-- Monotonicity of $\neg\mathsf{P}_\kappa$: if $\kappa_1 \le \kappa_2$ and
$\neg\mathsf{P}_{\kappa_1}$, then $\neg\mathsf{P}_{\kappa_2}$. -/
theorem not_hasStronglyNormalSubseqProp_of_le (𝕜 : Type*) [RCLike 𝕜]
    {κ₁ κ₂ : Cardinal.{0}} (hle : κ₁ ≤ κ₂)
    (hnot : ¬ HasStronglyNormalSubseqProp.{0} 𝕜 κ₁) :
    ¬ HasStronglyNormalSubseqProp.{0} 𝕜 κ₂ := by
  intro hP₂
  apply hnot
  intro Γ₁ hΓ₁ y hy
  have hle_mk : #Γ₁ ≤ #κ₂.out := by
    rw [hΓ₁, Cardinal.mk_out]
    exact hle
  obtain ⟨ι⟩ := (Cardinal.le_def Γ₁ κ₂.out).mp hle_mk
  obtain ⟨hy_norm, hy_lim⟩ := isNormalSequence_iff.mp hy
  let R : lp (fun _ : κ₂.out ↦ 𝕜) 1 →L[𝕜] lp (fun _ : Γ₁ ↦ 𝕜) 1 := restrictLpOne 𝕜 ι
  let y₂ : ℕ → StrongDual 𝕜 (lp (fun _ : κ₂.out ↦ 𝕜) 1) :=
    fun n ↦ extendDualByZero 𝕜 ι (y n)
  have hy₂_norm : ∀ n : ℕ, ‖y₂ n‖ = 1 := fun n ↦ by
    dsimp only [y₂]
    rw [LinearIsometry.norm_map, hy_norm n]
  have hy₂ : IsNormalSequence y₂ := by
    rw [isNormalSequence_iff]
    refine ⟨hy₂_norm, fun x ↦ ?_⟩
    simpa [y₂, R, extendDualByZero_apply] using hy_lim (R x)
  obtain ⟨φ, hφ, hsn₂⟩ := hP₂ κ₂.out (Cardinal.mk_out κ₂) y₂ hy₂
  refine ⟨φ, hφ, isStronglyNormalSequence_iff.mpr ⟨fun k ↦ hy_norm (φ k), ?_⟩⟩
  have himg_sub : R '' (summabilityDomain (y₂ ∘ φ) : Set (lp (fun _ : κ₂.out ↦ 𝕜) 1)) ⊆
      (summabilityDomain (y ∘ φ) : Set (lp (fun _ : Γ₁ ↦ 𝕜) 1)) := by
    rintro _ ⟨x, hx, rfl⟩
    rw [SetLike.mem_coe, mem_summabilityDomain_iff] at hx ⊢
    exact hx.congr fun k ↦ by simp [y₂, R, extendDualByZero_apply]
  have himg_dense : Dense (R '' (summabilityDomain (y₂ ∘ φ) : Set (lp (fun _ : κ₂.out ↦ 𝕜) 1))) :=
    (surjective_restrictLpOne 𝕜 ι).denseRange.dense_image R.continuous hsn₂.2
  exact himg_dense.mono himg_sub

/-- Property $\mathsf{P}_\kappa$ fails for every cardinal $\kappa \ge \theta$. -/
theorem not_hasStronglyNormalSubseqProp_of_thresholdCardinal_le (𝕜 : Type*) [RCLike 𝕜]
    {κ : Cardinal.{0}} (hκ : thresholdCardinal 𝕜 ≤ κ) :
    ¬ HasStronglyNormalSubseqProp.{0} 𝕜 κ :=
  not_hasStronglyNormalSubseqProp_of_le 𝕜 hκ
    (not_hasStronglyNormalSubseqProp_thresholdCardinal 𝕜)

/-- Equivalence from Problem 3.3: the implication
`\mathfrak{b} = \aleph_1 → ¬ \mathsf{P}_{\aleph_1}` is equivalent to
`\mathsf{P}_{\aleph_1} ↔ \aleph_1 < \mathfrak{b}`. -/
theorem not_hasStronglyNormalSubseqProp_aleph_one_of_eq_iff_iff_lt (𝕜 : Type*) [RCLike 𝕜] :
    (Cardinal.boundingNumber = Cardinal.aleph 1 →
        ¬ HasStronglyNormalSubseqProp.{0} 𝕜 (Cardinal.aleph 1)) ↔
      (HasStronglyNormalSubseqProp.{0} 𝕜 (Cardinal.aleph 1) ↔
        Cardinal.aleph 1 < Cardinal.boundingNumber) := by
  constructor
  · intro h
    refine ⟨fun hP ↦ ?_, hasStronglyNormalSubseqProp_aleph_one_of_aleph_one_lt_boundingNumber 𝕜⟩
    exact lt_of_le_of_ne aleph_one_le_boundingNumber fun heq ↦ h heq.symm hP
  · intro hiff heq hP
    exact (heq ▸ (hiff.mp hP)).false

end ThresholdCardinal

end Papers.arxiv_2609_17432

end

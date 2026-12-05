module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gleb Smirnov, Roman Vershynin, "Random sets
   are close to low-discrepancy sets", arXiv:2607.12263v1, https://arxiv.org/abs/2607.12263v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_12263.CubeEmbedding

import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Random Sets Are Close to Low-Discrepancy Sets (Main Theorem)

This module formalizes Theorem 1 of Smirnov–Vershynin (`arXiv:2607.12263v1`):
for every dimension $d \in \mathbb{N}$, sample size $n \ge 1$, arbitrary Borel probability measure
$\mu$ on $\mathbb{R}^d$, and real parameter $m \in (0, n]$, given an i.i.d. random sample
$X = (X_1, \dots, X_n) \sim \mu^{\otimes n}$, there exists a randomized algorithm (Markov kernel
$\kappa$) mapping $X$ to $Y = (Y_1, \dots, Y_n) \in (\mathbb{R}^d)^n$ such that:
1. the expected number of modified sample points satisfies
   $$\mathbb{E}\bigl[\#\{i \in \mathrm{Fin}\,n : Y_i \neq X_i\}\bigr] \le m,$$
   and
2. the expected lower-orthant star discrepancy of $Y$ with respect to $\mu$ satisfies
   $$\mathbb{E}\bigl[\sup_{t \in \mathbb{R}^d}
      |\mu_n^Y((-\infty, t]) - \mu((-\infty, t])|\bigr]
      \le \frac{C^d \log^{3d/2 + 1}(2 n)}{m},$$
   where $C = \mathrm{mainTheoremConst} \ge 1$ is a universal constant independent of
   $d, n, m, \mu$.

## Main declarations

* `Papers.arxiv_2607_12263.theorem_random_sets_close_to_low_discrepancy`: complete proof of
  Theorem 1 over `(Measure.pi fun _ : Fin n ↦ μ) ⊗ₘ κ`.
* `Papers.arxiv_2607_12263.theorem_random_sets_close_to_low_discrepancy_iid`: corollary for any
  i.i.d. family $X : \mathrm{Fin}\,n \to \Omega \to \mathrm{Fin}\,d \to \mathbb{R}$ with common
  distribution $\mu$ on a probability space $(\Omega, P)$.

## Source correspondence

* `main.tex`:
  Theorem 1, small-budget regime $\delta = m / (3n) \le n^{-1/2}$ via VC
  empirical process bounds, and large-sample coupling regime $\delta > n^{-1/2}$ with
  $N = n 2^k$ ($k = \lceil \log_2(2n) \rceil$) via Proposition 3
  (`proposition_sparse_approximation`).
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2607_12263

/-! ### 3. Deterministic Subsample Reconstruction and Discrepancy Transfer -/

section SubsampleReconstruction

private abbrev Emb (n N : ℕ) := {σ : Fin n → Fin N // Function.Injective σ}

private noncomputable def matchIdx {n N : ℕ} (σ : Emb n N) (Q : Finset (Fin N)) (j : Fin n) :
    Fin N := by
  classical
  let S : Finset (Fin N) := Finset.univ.image σ.1
  let Jout : Finset (Fin n) := Finset.univ.filter fun j' : Fin n ↦ σ.1 j' ∉ Q
  let Iin : Finset (Fin N) := Q \ S
  exact if hcard : Jout.card = Iin.card then
    if hj : σ.1 j ∈ Q then σ.1 j
    else
      let eJ : Fin Jout.card ≃o Jout := Jout.orderIsoOfFin rfl
      let eI : Fin Jout.card ≃o Iin := Iin.orderIsoOfFin hcard.symm
      (eI (eJ.symm ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩)).1
  else σ.1 j

private lemma card_filter_emb_notMem_eq {n N : ℕ} (σ : Emb n N) {Q : Finset (Fin N)}
    (hQ : Q.card = n) :
    (Finset.univ.filter fun j : Fin n ↦ σ.1 j ∉ Q).card =
      (Q \ Finset.univ.image σ.1).card := by
  classical
  let S : Finset (Fin N) := Finset.univ.image σ.1
  let Jin : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ σ.1 j ∈ Q
  let Jout : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ σ.1 j ∉ Q
  have hS_card : S.card = n := by
    rw [Finset.card_image_of_injective _ σ.2, Finset.card_fin]
  have hJin_card : Jin.card = (Q ∩ S).card := by
    refine Finset.card_bij (fun j _ ↦ σ.1 j) ?_ ?_ ?_
    · intro j hj
      have hjQ : σ.1 j ∈ Q := (Finset.mem_filter.mp hj).2
      exact Finset.mem_inter.mpr ⟨hjQ, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩
    · intro j₁ _ j₂ _ h; exact σ.2 h
    · intro i hi
      rcases Finset.mem_inter.mp hi with ⟨hiQ, hiS⟩
      rcases Finset.mem_image.mp hiS with ⟨j, _, rfl⟩
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hiQ⟩, rfl⟩
  have hsum_J : Jin.card + Jout.card = n := by
    have hdisj : Disjoint Jin Jout :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
    have hunion : Jin ∪ Jout = Finset.univ := by
      ext j
      simp only [Jin, Jout, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact iff_true_intro (em _)
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hdiff : (Q \ S).card + (Q ∩ S).card = Q.card := Finset.card_sdiff_add_card_inter Q S
  change Jout.card = (Q \ S).card
  omega

private lemma card_filter_emb_notMem_eq_sub {n N : ℕ} (σ : Emb n N) {Q : Finset (Fin N)}
    (_hQ : Q.card = n) :
    (Finset.univ.filter fun j : Fin n ↦ σ.1 j ∉ Q).card =
      n - (Q ∩ Finset.univ.image σ.1).card := by
  classical
  let Jin : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ σ.1 j ∈ Q
  let Jout : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ σ.1 j ∉ Q
  have hsum : Jin.card + Jout.card = n := by
    have hdisj : Disjoint Jin Jout :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
    have hunion : Jin ∪ Jout = Finset.univ := by
      ext j
      simp only [Jin, Jout, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact iff_true_intro (em _)
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hJin : Jin.card = (Q ∩ Finset.univ.image σ.1).card := by
    refine Finset.card_bij (fun j _ ↦ σ.1 j) ?_ ?_ ?_
    · intro j hj
      exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hj).2,
        Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩
    · intro j₁ _ j₂ _ h; exact σ.2 h
    · intro i hi
      rcases Finset.mem_inter.mp hi with ⟨hiQ, hiS⟩
      rcases Finset.mem_image.mp hiS with ⟨j, _, rfl⟩
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hiQ⟩, rfl⟩
  change Jout.card = _
  omega

private lemma matchIdx_injective {n N : ℕ} (σ : Emb n N) {Q : Finset (Fin N)} (hQ : Q.card = n) :
    Function.Injective (matchIdx σ Q) := by
  classical
  have hcard := card_filter_emb_notMem_eq σ hQ
  intro j₁ j₂ heq
  simp only [matchIdx, dite_eq_left hcard] at heq
  by_cases hj₁ : σ.1 j₁ ∈ Q <;> by_cases hj₂ : σ.1 j₂ ∈ Q
  · rw [dite_eq_left hj₁, dite_eq_left hj₂] at heq; exact σ.2 heq
  · rw [dite_eq_left hj₁, dite_eq_right hj₂] at heq
    have hmem : σ.1 j₁ ∈ Q \ Finset.univ.image σ.1 := by
      rw [heq]; exact Subtype.coe_prop _
    exact False.elim ((Finset.mem_sdiff.mp hmem).2 (Finset.mem_image_of_mem _ (Finset.mem_univ j₁)))
  · rw [dite_eq_right hj₁, dite_eq_left hj₂] at heq
    have hmem : σ.1 j₂ ∈ Q \ Finset.univ.image σ.1 := by
      rw [← heq]; exact Subtype.coe_prop _
    exact False.elim ((Finset.mem_sdiff.mp hmem).2 (Finset.mem_image_of_mem _ (Finset.mem_univ j₂)))
  · rw [dite_eq_right hj₁, dite_eq_right hj₂] at heq
    have hsub := Subtype.ext heq
    have hsymm := (Finset.orderIsoOfFin (Q \ Finset.univ.image σ.1) hcard.symm).injective hsub
    have hj_sub :=
      (Finset.orderIsoOfFin (Finset.univ.filter fun j' : Fin n ↦ σ.1 j' ∉ Q) rfl).symm.injective
        hsymm
    exact congrArg Subtype.val hj_sub

private lemma image_matchIdx_eq {n N : ℕ} (σ : Emb n N) {Q : Finset (Fin N)} (hQ : Q.card = n) :
    Finset.univ.image (matchIdx σ Q) = Q := by
  classical
  have hcard := card_filter_emb_notMem_eq σ hQ
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro i hi
    rcases Finset.mem_image.mp hi with ⟨j, _, rfl⟩
    simp only [matchIdx, dite_eq_left hcard]
    split_ifs with hj
    · exact hj
    · exact (Finset.mem_sdiff.mp (Subtype.coe_prop _)).1
  · rw [Finset.card_image_of_injective _ (matchIdx_injective σ hQ), Finset.card_fin, hQ]

private noncomputable def reconstructY {d n N : ℕ} (X : Fin n → Fin d → ℝ)
    (W : Fin N → Fin d → ℝ) (σ : Emb n N) (Q : Finset (Fin N)) (j : Fin n) : Fin d → ℝ := by
  classical
  exact if σ.1 j ∈ Q then X j else cubeToVec (W (matchIdx σ Q j))

private lemma card_reconstructY_ne_le {d n N : ℕ} (X : Fin n → Fin d → ℝ)
    (W : Fin N → Fin d → ℝ) (σ : Emb n N) {Q : Finset (Fin N)} (hQ : Q.card = n) :
    (Finset.univ.filter fun j : Fin n ↦ reconstructY X W σ Q j ≠ X j).card ≤
      n - (Q ∩ Finset.univ.image σ.1).card := by
  classical
  rw [← card_filter_emb_notMem_eq_sub σ hQ]
  refine Finset.card_le_card fun j hj ↦ ?_
  have hne : reconstructY X W σ Q j ≠ X j := (Finset.mem_filter.mp hj).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, fun hjQ ↦ hne ?_⟩
  simp [reconstructY, hjQ]

private lemma vecToCube_reconstructY_eq {d n N : ℕ} (X : Fin n → Fin d → ℝ)
    (W : Fin N → Fin d → ℝ) (σ : Emb n N) (Q : Finset (Fin N))
    (hW_emb : ∀ j : Fin n, W (σ.1 j) = vecToCube (X j))
    (hW_cube : ∀ i : Fin N, vecToCube (cubeToVec (W i)) = W i) (j : Fin n) :
    vecToCube (reconstructY X W σ Q j) = W (matchIdx σ Q j) := by
  classical
  by_cases hcard :
      (Finset.univ.filter fun j' : Fin n ↦ σ.1 j' ∉ Q).card = (Q \ Finset.univ.image σ.1).card
  · by_cases hj : σ.1 j ∈ Q
    · simp [reconstructY, matchIdx, hcard, hj, hW_emb j]
    · simp [reconstructY, matchIdx, hcard, hj, hW_cube]
  · by_cases hj : σ.1 j ∈ Q
    · simp [reconstructY, matchIdx, hcard, hj, hW_emb j]
    · simp [reconstructY, matchIdx, hcard, hj, hW_cube]

private lemma abs_empiricalExpectation_indicator_le_one {α κ : Type*} [Fintype κ]
    (x : κ → α) (B : Set α) :
    0 ≤ empiricalExpectation x (B.indicator (1 : α → ℝ)) ∧
      empiricalExpectation x (B.indicator (1 : α → ℝ)) ≤ 1 := by
  classical
  rw [empiricalExpectation_def]
  rcases Nat.eq_zero_or_pos (Fintype.card κ) with h0 | hpos
  · simp [h0]
  · have hcard : (0 : ℝ) < (Fintype.card κ : ℝ) := Nat.cast_pos.mpr hpos
    constructor
    · refine mul_nonneg (inv_nonneg.mpr hcard.le) (Finset.sum_nonneg fun i _ ↦ ?_)
      by_cases hi : x i ∈ B <;> simp [hi]
    · have hsum :
          ∑ i : κ, B.indicator (1 : α → ℝ) (x i) ≤ (Fintype.card κ : ℝ) := by
        calc ∑ i : κ, B.indicator (1 : α → ℝ) (x i)
            ≤ ∑ _i : κ, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
              by_cases hi : x i ∈ B <;> simp [hi]
          _ = (Fintype.card κ : ℝ) := by simp
      calc (Fintype.card κ : ℝ)⁻¹ * ∑ i : κ, B.indicator (1 : α → ℝ) (x i)
          ≤ (Fintype.card κ : ℝ)⁻¹ * (Fintype.card κ : ℝ) :=
            mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hcard.le)
        _ = 1 := inv_mul_cancel₀ hcard.ne'

private lemma lowerOrthantStarDiscrepancy_reconstructY_le {d n N : ℕ} (hn : 1 ≤ n) (hN : 1 ≤ N)
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    (X : Fin n → Fin d → ℝ) (W : Fin N → Fin d → ℝ) (σ : Emb n N) {Q : Finset (Fin N)}
    (hQ : Q.card = n) (hW_emb : ∀ j : Fin n, W (σ.1 j) = vecToCube (X j))
    (hW_cube : ∀ i : Fin N, vecToCube (cubeToVec (W i)) = W i) :
    lowerOrthantStarDiscrepancy μ (reconstructY X W σ Q) ≤
      supAnchoredBoxSubsampleDiscrepancy n W Q +
        lowerOrthantStarDiscrepancy (μ.map vecToCube) W := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hQ_le : Q.card ≤ n := hQ.le
  have hbdd_sub := bddAbove_range_anchoredBoxSubsampleDiscrepancy hn hN hQ_le W
  have hbdd_full : BddAbove (Set.range fun t : Fin d → ℝ ↦
      |empiricalExpectation W ((piLowerOrthant t).indicator 1) -
        (μ.map vecToCube).real (piLowerOrthant t)|) := by
    refine ⟨2, ?_⟩
    rintro _ ⟨t, rfl⟩
    have hemp := abs_empiricalExpectation_indicator_le_one W (piLowerOrthant t)
    have hprob : |(μ.map vecToCube).real (piLowerOrthant t)| ≤ 1 := by
      rw [abs_of_nonneg measureReal_nonneg, measureReal_def]
      have : IsProbabilityMeasure (μ.map vecToCube) :=
        (Measure.isProbabilityMeasure_map_iff measurable_vecToCube.aemeasurable).mpr ‹_›
      exact (ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one).trans_eq (by simp)
    exact (abs_sub _ _).trans
      ((add_le_add ((abs_of_nonneg hemp.1).trans_le hemp.2) hprob).trans_eq (by norm_num))
  rw [lowerOrthantStarDiscrepancy_def]
  refine ciSup_le fun t ↦ ?_
  let Y := reconstructY X W σ Q
  let u := vecToCube t
  have hind_Y : ∀ j : Fin n,
      (piLowerOrthant t).indicator (1 : (Fin d → ℝ) → ℝ) (Y j) =
        (anchoredBox u).indicator (1 : (Fin d → ℝ) → ℝ) (W (matchIdx σ Q j)) := by
    intro j
    dsimp only [Set.indicator]
    refine ite_congr ?_ (fun _ ↦ rfl) (fun _ ↦ rfl)
    rw [← vecToCube_mem_lowerOrthant_iff (Y j) t,
      vecToCube_reconstructY_eq X W σ Q hW_emb hW_cube j]
    exact propext ⟨fun h k hk ↦ ⟨by
      rw [← vecToCube_reconstructY_eq X W σ Q hW_emb hW_cube j]
      exact (mem_unitCube_iff.mp (vecToCube_mem_unitCube (Y j)) k).1, h k hk⟩,
      fun h k hk ↦ (h k hk).2⟩
  have hsum_Y :
      empiricalExpectation Y ((piLowerOrthant t).indicator 1) =
        (1 / (n : ℝ)) * ∑ i ∈ Q, (anchoredBox u).indicator (1 : (Fin d → ℝ) → ℝ) (W i) := by
    rw [empiricalExpectation_def, Fintype.card_fin]
    simp_rw [hind_Y]
    have himg : ∑ i ∈ Q, (anchoredBox u).indicator (1 : (Fin d → ℝ) → ℝ) (W i) =
        ∑ j : Fin n, (anchoredBox u).indicator (1 : (Fin d → ℝ) → ℝ) (W (matchIdx σ Q j)) := by
      nth_rw 1 [← image_matchIdx_eq σ hQ]
      rw [Finset.sum_image (fun _ _ _ _ h ↦ matchIdx_injective σ hQ h)]
    rw [himg]; ring
  have hmu_eq : μ.real (piLowerOrthant t) = (μ.map vecToCube).real (piLowerOrthant u) :=
    (map_vecToCube_real_lowerOrthant μ t).symm
  have hind_W : ∀ i : Fin N,
      (anchoredBox u).indicator (1 : (Fin d → ℝ) → ℝ) (W i) =
        (piLowerOrthant u).indicator (1 : (Fin d → ℝ) → ℝ) (W i) := by
    intro i
    have hWi : W i ∈ unitCube d := by
      rw [← hW_cube i]; exact vecToCube_mem_unitCube _
    dsimp only [Set.indicator]
    refine ite_congr ?_ (fun _ ↦ rfl) (fun _ ↦ rfl)
    exact propext ⟨fun h k hk ↦ (h k hk).2,
      fun h k hk ↦ ⟨(mem_unitCube_iff.mp hWi k).1, h k hk⟩⟩
  have htri :
      |empiricalExpectation Y ((piLowerOrthant t).indicator 1) - μ.real (piLowerOrthant t)| ≤
        anchoredBoxSubsampleDiscrepancy n W Q u +
          |empiricalExpectation W ((piLowerOrthant u).indicator 1) -
            (μ.map vecToCube).real (piLowerOrthant u)| := by
    rw [hsum_Y, hmu_eq, anchoredBoxSubsampleDiscrepancy_def, empiricalExpectation_def,
      Fintype.card_fin]
    simp_rw [hind_W]
    have hrearr :
        (1 / (n : ℝ)) * ∑ i ∈ Q, (piLowerOrthant u).indicator (1 : (Fin d → ℝ) → ℝ) (W i) -
          (μ.map vecToCube).real (piLowerOrthant u) =
        ((1 / (n : ℝ)) * ∑ i ∈ Q, (piLowerOrthant u).indicator (1 : (Fin d → ℝ) → ℝ) (W i) -
          (1 / (N : ℝ)) * ∑ i : Fin N, (piLowerOrthant u).indicator (1 : (Fin d → ℝ) → ℝ) (W i)) +
        ((N : ℝ)⁻¹ * ∑ i : Fin N, (piLowerOrthant u).indicator (1 : (Fin d → ℝ) → ℝ) (W i) -
          (μ.map vecToCube).real (piLowerOrthant u)) := by ring
    rw [hrearr]; exact abs_add_le _ _
  exact htri.trans (add_le_add (le_ciSup hbdd_sub u) (le_ciSup hbdd_full u))

end SubsampleReconstruction

/-! ### 4. Uniform Injection Coupling and Kernel Fubini Transfer -/

section InjectionCoupling

private noncomputable def uniformEmbMeasure (n N : ℕ) : Measure (Emb n N) :=
  ProbabilityTheory.uniformOn Set.univ

private lemma isProbabilityMeasure_uniformEmbMeasure {n N : ℕ} (hnN : n ≤ N) :
    IsProbabilityMeasure (uniformEmbMeasure n N) := by
  have hne : Nonempty (Emb n N) := ⟨⟨Fin.castLE hnN, Fin.castLE_injective hnN⟩⟩
  exact ProbabilityTheory.isProbabilityMeasure_uniformOn (Set.toFinite _) Set.univ_nonempty

private lemma uniformEmbMeasure_singleton {n N : ℕ} (σ : Emb n N) :
    uniformEmbMeasure n N {σ} = (Fintype.card (Emb n N) : ℝ≥0∞)⁻¹ := by
  rw [uniformEmbMeasure, ← Finset.coe_univ, ← Finset.coe_singleton,
    ProbabilityTheory.uniformOn_apply_finset]
  simp

private noncomputable def embFiberEquiv {n N : ℕ} (S : Finset (Fin N)) (hS : S.card = n) :
    {σ : Emb n N // Finset.univ.image σ.1 = S} ≃ (Fin n ≃ S) where
  toFun s :=
    let f : Fin n → S := fun j ↦
      ⟨s.1.1 j, Finset.mem_of_subset (Finset.subset_of_eq s.2)
        (Finset.mem_image_of_mem _ (Finset.mem_univ j))⟩
    have hf_inj : Function.Injective f := fun j₁ j₂ h ↦ s.1.2 (congrArg Subtype.val h)
    have hf_card : Fintype.card (Fin n) = Fintype.card S := by
      rw [Fintype.card_fin, Fintype.card_coe, hS]
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hf_card⟩)
  invFun e :=
    ⟨⟨fun j ↦ (e j).1, fun j₁ j₂ h ↦ e.injective (Subtype.ext h)⟩, by
      ext i
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨fun ⟨j, hj⟩ ↦ hj ▸ (e j).2, fun hi ↦ ?_⟩
      refine ⟨e.symm ⟨i, hi⟩, ?_⟩
      exact congrArg Subtype.val (e.apply_symm_apply ⟨i, hi⟩)⟩
  left_inv s := by ext j; rfl
  right_inv e := by ext j; rfl

private lemma card_embFiber {n N : ℕ} (S : Finset (Fin N)) (hS : S.card = n) :
    Fintype.card {σ : Emb n N // Finset.univ.image σ.1 = S} = n.factorial := by
  classical
  have eS : S ≃ Fin n := S.equivFin.trans (finCongr hS)
  rw [Fintype.card_congr ((embFiberEquiv S hS).trans (Equiv.equivCongr (Equiv.refl _) eS)),
    Fintype.card_perm, Fintype.card_fin]

private lemma card_emb_eq {n N : ℕ} : Fintype.card (Emb n N) = N.choose n * n.factorial := by
  classical
  have hpart : Fintype.card (Emb n N) =
      ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard n,
        Fintype.card {σ : Emb n N // Finset.univ.image σ.1 = S} := by
    simp_rw [← Finset.card_univ]
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun σ _ ↦ ⟨Finset.univ.image σ.1, σ, rfl⟩) ?_ ?_ ?_
    · intro σ _
      refine Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
        Finset.mem_univ _⟩
      rw [Finset.card_image_of_injective _ σ.2, Finset.card_fin]
    · intro σ₁ _ σ₂ _ h
      exact congrArg (fun p : Σ S : Finset (Fin N), {σ : Emb n N // Finset.univ.image σ.1 = S} ↦
        p.2.1) h
    · intro p _
      rcases p with ⟨S, σ, hσ⟩
      subst hσ
      exact ⟨σ, Finset.mem_univ _, rfl⟩
  rw [hpart]
  have hcongr :
      ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard n,
        Fintype.card {σ : Emb n N // Finset.univ.image σ.1 = S} =
      ∑ _S ∈ (Finset.univ : Finset (Fin N)).powersetCard n, n.factorial := by
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    exact card_embFiber S (Finset.mem_powersetCard.mp hS).2
  rw [hcongr, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]

private lemma map_uniformEmbMeasure_image_eq {n N : ℕ} (hnN : n ≤ N) :
    (uniformEmbMeasure n N).map (fun σ : Emb n N ↦ Finset.univ.image σ.1) =
      fixedCardSubsetMeasure N n := by
  classical
  have hprob_emb := isProbabilityMeasure_uniformEmbMeasure hnN
  have hprob_fix := isProbabilityMeasure_fixedCardSubsetMeasure hnN
  refine Measure.ext_of_singleton fun S ↦ ?_
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton S),
    fixedCardSubsetMeasure_singleton]
  by_cases hS : S.card = n
  · rw [ite_eq_left hS]
    have hpre_fin : ((fun σ : Emb n N ↦ Finset.univ.image σ.1) ⁻¹' {S}).Finite := Set.toFinite _
    have hpre_eq : ((fun σ : Emb n N ↦ Finset.univ.image σ.1) ⁻¹' {S}) =
        ⋃ σ ∈ hpre_fin.toFinset, ({σ} : Set (Emb n N)) := by
      ext σ; simp
    rw [hpre_eq, measure_biUnion_finset (by simp) (fun _ _ ↦ measurableSet_singleton _)]
    simp_rw [uniformEmbMeasure_singleton]
    have hcard_pre : hpre_fin.toFinset.card = n.factorial := by
      rw [← card_embFiber S hS, ← Fintype.card_coe]
      refine Fintype.card_congr ?_
      exact
        { toFun := fun x ↦ ⟨x.1, by
            have hx := x.2; rw [Set.Finite.mem_toFinset] at hx; exact hx⟩
          invFun := fun x ↦ ⟨x.1, (Set.Finite.mem_toFinset hpre_fin).mpr x.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [Finset.sum_const, hcard_pre, nsmul_eq_mul, card_emb_eq, Nat.cast_mul,
      ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr (Nat.choose_pos hnN).ne'))
        (Or.inl (ENNReal.natCast_ne_top _))]
    have hfac_ne0 : (n.factorial : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hfac_top : (n.factorial : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    rw [mul_comm ((N.choose n : ℝ≥0∞)⁻¹), ← mul_assoc, ENNReal.mul_inv_cancel hfac_ne0 hfac_top,
      one_mul]
  · rw [ite_eq_right hS]
    have hemp : (fun σ : Emb n N ↦ Finset.univ.image σ.1) ⁻¹' {S} = ∅ := by
      ext σ
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      intro h
      apply hS
      rw [← h, Finset.card_image_of_injective _ σ.2, Finset.card_fin]
    rw [hemp, measure_empty]

private noncomputable def mergeSample {d n N : ℕ} (X : Fin n → Fin d → ℝ)
    (σ : Emb n N) (Z_aux : Fin N → Fin d → ℝ) (i : Fin N) : Fin d → ℝ := by
  classical
  exact if hi : ∃ j : Fin n, σ.1 j = i then vecToCube (X (Classical.choose hi))
    else vecToCube (Z_aux i)

private lemma mergeSample_apply_emb {d n N : ℕ} (X : Fin n → Fin d → ℝ)
    (σ : Emb n N) (Z_aux : Fin N → Fin d → ℝ) (j : Fin n) :
    mergeSample X σ Z_aux (σ.1 j) = vecToCube (X j) := by
  classical
  have hex : ∃ j' : Fin n, σ.1 j' = σ.1 j := ⟨j, rfl⟩
  simp only [mergeSample, dite_eq_left hex]
  congr 2
  exact σ.2 (Classical.choose_spec hex)

private lemma mergeSample_mem_range {d n N : ℕ} (X : Fin n → Fin d → ℝ)
    (σ : Emb n N) (Z_aux : Fin N → Fin d → ℝ) (i : Fin N) :
    mergeSample X σ Z_aux i ∈ Set.range vecToCube := by
  classical
  simp only [mergeSample]
  split_ifs
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

private lemma cubeToVec_mergeSample {d n N : ℕ} (X : Fin n → Fin d → ℝ)
    (σ : Emb n N) (Z_aux : Fin N → Fin d → ℝ) (i : Fin N) :
    vecToCube (cubeToVec (mergeSample X σ Z_aux i)) = mergeSample X σ Z_aux i := by
  rcases mergeSample_mem_range X σ Z_aux i with ⟨x, hx⟩
  rw [← hx, cubeToVec_vecToCube]

private lemma measurable_mergeSample_fixed {d n N : ℕ} (σ : Emb n N) :
    Measurable fun p : (Fin n → Fin d → ℝ) × (Fin N → Fin d → ℝ) ↦
      mergeSample p.1 σ p.2 := by
  classical
  refine measurable_pi_iff.mpr fun i ↦ ?_
  simp only [mergeSample]
  split_ifs
  · exact measurable_vecToCube.comp ((measurable_pi_apply _).comp measurable_fst)
  · exact measurable_vecToCube.comp ((measurable_pi_apply i).comp measurable_snd)

private lemma measurable_mergeSample {d n N : ℕ} :
    Measurable fun p : (Fin n → Fin d → ℝ) × (Emb n N × (Fin N → Fin d → ℝ)) ↦
      mergeSample p.1 p.2.1 p.2.2 := by
  classical
  refine measurable_pi_iff.mpr fun i ↦ ?_
  have heq :
      (fun p : (Fin n → Fin d → ℝ) × (Emb n N × (Fin N → Fin d → ℝ)) ↦
        mergeSample p.1 p.2.1 p.2.2 i) =
      fun p ↦ ∑ σ : Emb n N, if p.2.1 = σ then mergeSample p.1 σ p.2.2 i else 0 := by
    ext p; rw [Finset.sum_ite_eq]; simp
  rw [heq]
  refine Finset.measurable_sum Finset.univ fun σ _ ↦ ?_
  have hset : MeasurableSet
      {p : (Fin n → Fin d → ℝ) × (Emb n N × (Fin N → Fin d → ℝ)) | p.2.1 = σ} :=
    (measurableSet_singleton σ).preimage (measurable_fst.comp measurable_snd)
  exact Measurable.ite hset
    ((measurable_pi_apply i).comp
      ((measurable_mergeSample_fixed σ).comp
        (measurable_fst.prodMk (measurable_snd.comp measurable_snd))))
    measurable_const

private lemma measurable_reconstructY {d n N : ℕ} :
    Measurable fun q : ((Fin n → Fin d → ℝ) × (Emb n N × (Fin N → Fin d → ℝ))) × Finset (Fin N) ↦
      reconstructY q.1.1 (mergeSample q.1.1 q.1.2.1 q.1.2.2) q.1.2.1 q.2 := by
  classical
  refine measurable_pi_iff.mpr fun j ↦ ?_
  have heq :
      (fun q : ((Fin n → Fin d → ℝ) × (Emb n N × (Fin N → Fin d → ℝ))) × Finset (Fin N) ↦
        reconstructY q.1.1 (mergeSample q.1.1 q.1.2.1 q.1.2.2) q.1.2.1 q.2 j) =
      fun q ↦ ∑ σ : Emb n N, ∑ Q : Finset (Fin N),
        if q.1.2.1 = σ ∧ q.2 = Q then
          (if σ.1 j ∈ Q then q.1.1 j else cubeToVec (mergeSample q.1.1 σ q.1.2.2 (matchIdx σ Q j)))
        else 0 := by
    ext q
    rw [Finset.sum_eq_single q.1.2.1, Finset.sum_eq_single q.2]
    · simp [reconstructY]
    · intro Q _ hQ; simp [hQ.symm]
    · intro h; exact False.elim (h (Finset.mem_univ _))
    · intro σ _ hσ
      refine Finset.sum_eq_zero fun Q _ ↦ ?_
      simp [hσ.symm]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  rw [heq]
  refine Finset.measurable_sum Finset.univ fun σ _ ↦ Finset.measurable_sum Finset.univ fun Q _ ↦ ?_
  have hset : MeasurableSet
      {q : ((Fin n → Fin d → ℝ) × (Emb n N × (Fin N → Fin d → ℝ))) × Finset (Fin N) |
        q.1.2.1 = σ ∧ q.2 = Q} :=
    ((measurableSet_singleton σ).preimage
      ((measurable_fst.comp measurable_snd).comp measurable_fst)).inter
      ((measurableSet_singleton Q).preimage measurable_snd)
  have hbranch : Measurable
      fun q : ((Fin n → Fin d → ℝ) × (Emb n N × (Fin N → Fin d → ℝ))) × Finset (Fin N) ↦
        if σ.1 j ∈ Q then q.1.1 j
        else cubeToVec (mergeSample q.1.1 σ q.1.2.2 (matchIdx σ Q j)) := by
    split_ifs
    · exact (measurable_pi_apply j).comp (measurable_fst.comp measurable_fst)
    · have htan_meas : Measurable Real.tan := by
        have htan_eq : Real.tan = fun x : ℝ ↦ Real.sin x / Real.cos x :=
          funext Real.tan_eq_sin_div_cos
        rw [htan_eq]
        exact Real.continuous_sin.measurable.div Real.continuous_cos.measurable
      have hmeas_c2v : Measurable (cubeToVec (d := d)) :=
        measurable_pi_iff.mpr fun k ↦
          htan_meas.comp (measurable_const.mul ((measurable_pi_apply k).sub measurable_const))
      exact hmeas_c2v.comp
        ((measurable_pi_apply (matchIdx σ Q j)).comp
          ((measurable_mergeSample_fixed σ).comp
            ((measurable_fst.comp measurable_fst).prodMk
              ((measurable_snd.comp measurable_snd).comp measurable_fst))))
  exact Measurable.ite hset hbranch measurable_const

private lemma map_mergeSample_fixed_eq_pi {d n N : ℕ}
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] (σ : Emb n N) :
    ((Measure.pi fun _ : Fin n ↦ μ).prod (Measure.pi fun _ : Fin N ↦ μ)).map
        (fun p : (Fin n → Fin d → ℝ) × (Fin N → Fin d → ℝ) ↦ mergeSample p.1 σ p.2) =
      Measure.pi fun _ : Fin N ↦ μ.map vecToCube := by
  classical
  have hprob_map : IsProbabilityMeasure (μ.map vecToCube) :=
    (Measure.isProbabilityMeasure_map_iff measurable_vecToCube.aemeasurable).mpr ‹_›
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply (measurable_mergeSample_fixed σ) (MeasurableSet.univ_pi hs)]
  let t : Fin N → Set (Fin d → ℝ) := fun i ↦ vecToCube ⁻¹' s i
  have ht_meas : ∀ i : Fin N, MeasurableSet (t i) := fun i ↦ measurable_vecToCube (hs i)
  let S : Finset (Fin N) := Finset.univ.image σ.1
  have hpre :
      (fun p : (Fin n → Fin d → ℝ) × (Fin N → Fin d → ℝ) ↦ mergeSample p.1 σ p.2) ⁻¹'
        (Set.univ.pi s) =
      (Set.univ.pi fun j : Fin n ↦ t (σ.1 j)) ×ˢ
        (Set.univ.pi fun i : Fin N ↦ if i ∈ S then Set.univ else t i) := by
    ext ⟨X, Z_aux⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, t, S, Finset.mem_image,
      Finset.mem_univ, true_and]
    refine ⟨fun h ↦ ⟨fun j ↦ ?_, fun i ↦ ?_⟩, fun ⟨hX, hZ⟩ i ↦ ?_⟩
    · have hi := h (σ.1 j)
      rwa [mergeSample_apply_emb] at hi
    · split_ifs with hex
      · trivial
      · have hi := h i
        simp only [mergeSample, dite_eq_right hex] at hi
        exact hi
    · simp only [mergeSample]
      split_ifs with hex
      · have hch : σ.1 (Classical.choose hex) = i := Classical.choose_spec hex
        have hp := hX (Classical.choose hex)
        rwa [hch] at hp
      · have hi := hZ i
        rw [ite_eq_right hex] at hi
        exact hi
  rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi]
  have hprod1 : ∏ j : Fin n, μ (t (σ.1 j)) = ∏ i ∈ S, μ (t i) := by
    rw [Finset.prod_image (fun _ _ _ _ h ↦ σ.2 h)]
  have hprod2 :
      (∏ i : Fin N, μ (if i ∈ S then Set.univ else t i)) =
        ∏ i ∈ Finset.univ \ S, μ (t i) := by
    have hsplit :
        (∏ i : Fin N, μ (if i ∈ S then Set.univ else t i)) =
          (∏ i ∈ Finset.univ \ S, μ (if i ∈ S then Set.univ else t i)) *
            (∏ i ∈ S, μ (if i ∈ S then Set.univ else t i)) :=
      (Finset.prod_sdiff (Finset.subset_univ S)).symm
    have hS1 : (∏ i ∈ S, μ (if i ∈ S then Set.univ else t i)) = 1 :=
      Finset.prod_eq_one fun i hi ↦ by simp [hi]
    have hS2 :
        (∏ i ∈ Finset.univ \ S, μ (if i ∈ S then Set.univ else t i)) =
          ∏ i ∈ Finset.univ \ S, μ (t i) :=
      Finset.prod_congr rfl fun i hi ↦ by
        have hni : i ∉ S := (Finset.mem_sdiff.mp hi).2
        simp [hni]
    rw [hsplit, hS1, hS2, mul_one]
  rw [hprod1, hprod2, mul_comm, Finset.prod_sdiff (Finset.subset_univ S)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Measure.map_apply measurable_vecToCube (hs i)]

private lemma map_coupling_merge_image_eq {d n N : ℕ} (hnN : n ≤ N)
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] :
    ((Measure.pi fun _ : Fin n ↦ μ).prod
        ((uniformEmbMeasure n N).prod (Measure.pi fun _ : Fin N ↦ μ))).map
      (fun p : (Fin n → Fin d → ℝ) × (Emb n N × (Fin N → Fin d → ℝ)) ↦
        (mergeSample p.1 p.2.1 p.2.2, Finset.univ.image p.2.1.1)) =
      (Measure.pi fun _ : Fin N ↦ μ.map vecToCube).prod (fixedCardSubsetMeasure N n) := by
  classical
  have hprob_emb := isProbabilityMeasure_uniformEmbMeasure hnN
  have hprob_fix := isProbabilityMeasure_fixedCardSubsetMeasure hnN
  have hprob_map : IsProbabilityMeasure (μ.map vecToCube) :=
    (Measure.isProbabilityMeasure_map_iff measurable_vecToCube.aemeasurable).mpr ‹_›
  let φ : (Fin n → Fin d → ℝ) × (Emb n N × (Fin N → Fin d → ℝ)) →
      (Fin N → Fin d → ℝ) × Finset (Fin N) :=
    fun p ↦ (mergeSample p.1 p.2.1 p.2.2, Finset.univ.image p.2.1.1)
  have hφ : Measurable φ :=
    measurable_mergeSample.prodMk
      ((Measurable.of_discrete (f := fun σ : Emb n N ↦ Finset.univ.image σ.1)).comp
        (measurable_fst.comp measurable_snd))
  refine (Measure.prod_eq fun A B hA hB ↦ ?_).symm
  rw [Measure.map_apply hφ (hA.prod hB)]
  let P_X : Measure (Fin n → Fin d → ℝ) := Measure.pi fun _ : Fin n ↦ μ
  let P_Z : Measure (Fin N → Fin d → ℝ) := Measure.pi fun _ : Fin N ↦ μ
  let P_W : Measure (Fin N → Fin d → ℝ) := Measure.pi fun _ : Fin N ↦ μ.map vecToCube
  have hpre :
      φ ⁻¹' (A ×ˢ B) =
        ⋃ σ : Emb n N,
          if Finset.univ.image σ.1 ∈ B then
            {p : (Fin n → Fin d → ℝ) × (Emb n N × (Fin N → Fin d → ℝ)) |
              p.2.1 = σ ∧ mergeSample p.1 σ p.2.2 ∈ A}
          else ∅ := by
    ext ⟨X, σ, Z_aux⟩
    simp only [φ, Set.mem_preimage, Set.mem_prod, Set.mem_iUnion]
    refine ⟨fun ⟨hA_mem, hB_mem⟩ ↦ ⟨σ, ?_⟩, fun ⟨σ', hmem⟩ ↦ ?_⟩
    · rw [ite_eq_left hB_mem]; exact ⟨rfl, hA_mem⟩
    · split_ifs at hmem with hB_mem
      · rcases hmem with ⟨rfl, hA_mem⟩; exact ⟨hA_mem, hB_mem⟩
      · simp at hmem
  have hdisj :
      Pairwise (Function.onFun Disjoint fun σ : Emb n N ↦
        if Finset.univ.image σ.1 ∈ B then
          {p : (Fin n → Fin d → ℝ) × (Emb n N × (Fin N → Fin d → ℝ)) |
            p.2.1 = σ ∧ mergeSample p.1 σ p.2.2 ∈ A}
        else ∅) := by
    intro σ₁ σ₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro p hp₁ hp₂
    split_ifs at hp₁ hp₂
    · exact hne (hp₁.1.symm.trans hp₂.1)
    · simp at hp₂
    · simp at hp₁
    · simp at hp₁
  have hmeas_piece : ∀ σ : Emb n N, MeasurableSet
      (if Finset.univ.image σ.1 ∈ B then
        {p : (Fin n → Fin d → ℝ) × (Emb n N × (Fin N → Fin d → ℝ)) |
          p.2.1 = σ ∧ mergeSample p.1 σ p.2.2 ∈ A}
      else ∅) := by
    intro σ; split_ifs
    · exact ((measurableSet_singleton σ).preimage (measurable_fst.comp measurable_snd)).inter
        (hA.preimage ((measurable_mergeSample_fixed σ).comp
          (measurable_fst.prodMk (measurable_snd.comp measurable_snd))))
    · exact MeasurableSet.empty
  rw [hpre, measure_iUnion hdisj hmeas_piece]
  have hterm : ∀ σ : Emb n N,
      (P_X.prod ((uniformEmbMeasure n N).prod P_Z))
        (if Finset.univ.image σ.1 ∈ B then
          {p : (Fin n → Fin d → ℝ) × (Emb n N × (Fin N → Fin d → ℝ)) |
            p.2.1 = σ ∧ mergeSample p.1 σ p.2.2 ∈ A}
        else ∅) =
      if Finset.univ.image σ.1 ∈ B then P_W A * uniformEmbMeasure n N {σ} else 0 := by
    intro σ
    split_ifs with hB_mem
    · let e : ((Fin n → Fin d → ℝ) × (Fin N → Fin d → ℝ)) × Emb n N ≃
          (Fin n → Fin d → ℝ) × (Emb n N × (Fin N → Fin d → ℝ)) :=
        { toFun := fun q ↦ (q.1.1, (q.2, q.1.2))
          invFun := fun p ↦ ((p.1, p.2.2), p.2.1)
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      have he_meas : Measurable e :=
        (measurable_fst.comp measurable_fst).prodMk
          (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
      have he_mp :
          MeasurePreserving e ((P_X.prod P_Z).prod (uniformEmbMeasure n N))
            (P_X.prod ((uniformEmbMeasure n N).prod P_Z)) := by
        refine ⟨he_meas, (Measure.prod_eq fun U V hU hV ↦ ?_).symm⟩
        rw [Measure.map_apply he_meas (hU.prod hV)]
        have hpre_V : e ⁻¹' (U ×ˢ V) =
            ⋃ σ' : Emb n N, (U ×ˢ {Z | (σ', Z) ∈ V}) ×ˢ ({σ'} : Set (Emb n N)) := by
          ext ⟨⟨X, Z⟩, σ'⟩; simp [e]
        rw [hpre_V, measure_iUnion]
        · have hsum_V : ∀ σ' : Emb n N,
              ((P_X.prod P_Z).prod (uniformEmbMeasure n N))
                ((U ×ˢ {Z | (σ', Z) ∈ V}) ×ˢ ({σ'} : Set (Emb n N))) =
              P_X U * (uniformEmbMeasure n N {σ'} * P_Z {Z | (σ', Z) ∈ V}) := by
            intro σ'
            rw [Measure.prod_prod, Measure.prod_prod]
            ring
          simp_rw [hsum_V]
          rw [tsum_fintype, ← Finset.mul_sum, Measure.prod_apply hV]
          congr 1
          rw [lintegral_countable' (f := fun σ' : Emb n N ↦ P_Z (Prod.mk σ' ⁻¹' V)), tsum_fintype]
          exact Finset.sum_congr rfl fun σ' _ ↦ mul_comm _ _
        · intro σ₁ σ₂ hne
          rw [Function.onFun, Set.disjoint_left]
          intro q hq₁ hq₂
          exact hne (hq₁.2.symm.trans hq₂.2)
        · intro σ'
          exact (hU.prod (hV.preimage (measurable_const.prodMk measurable_id))).prod
            (measurableSet_singleton σ')
      have hset_σ : MeasurableSet
          {p : (Fin n → Fin d → ℝ) × (Emb n N × (Fin N → Fin d → ℝ)) |
            p.2.1 = σ ∧ mergeSample p.1 σ p.2.2 ∈ A} :=
        ((measurableSet_singleton σ).preimage (measurable_fst.comp measurable_snd)).inter
          (hA.preimage ((measurable_mergeSample_fixed σ).comp
            (measurable_fst.prodMk (measurable_snd.comp measurable_snd))))
      rw [← he_mp.measure_preimage hset_σ.nullMeasurableSet]
      have hpre_e :
          e ⁻¹' {p | p.2.1 = σ ∧ mergeSample p.1 σ p.2.2 ∈ A} =
            {q : (Fin n → Fin d → ℝ) × (Fin N → Fin d → ℝ) | mergeSample q.1 σ q.2 ∈ A} ×ˢ
              ({σ} : Set (Emb n N)) := by
        ext ⟨⟨X, Z⟩, σ'⟩
        simp only [e, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_singleton_iff,
          eq_comm]
        tauto
      rw [hpre_e, Measure.prod_prod]
      change (P_X.prod P_Z) ((fun q ↦ mergeSample q.1 σ q.2) ⁻¹' A) *
          uniformEmbMeasure n N {σ} = P_W A * uniformEmbMeasure n N {σ}
      rw [← Measure.map_apply (measurable_mergeSample_fixed σ) hA,
        map_mergeSample_fixed_eq_pi μ σ]
    · exact measure_empty
  have hsum_term :
      (∑' σ : Emb n N,
        (P_X.prod ((uniformEmbMeasure n N).prod P_Z))
          (if Finset.univ.image σ.1 ∈ B then
            {p : (Fin n → Fin d → ℝ) × (Emb n N × (Fin N → Fin d → ℝ)) |
              p.2.1 = σ ∧ mergeSample p.1 σ p.2.2 ∈ A}
          else ∅)) =
      ∑' σ : Emb n N, if Finset.univ.image σ.1 ∈ B then P_W A * uniformEmbMeasure n N {σ} else 0 :=
    tsum_congr hterm
  have hpull_PW :
      (∑' σ : Emb n N, if Finset.univ.image σ.1 ∈ B then P_W A * uniformEmbMeasure n N {σ} else 0) =
        P_W A *
          ∑ σ : Emb n N, if Finset.univ.image σ.1 ∈ B then uniformEmbMeasure n N {σ} else 0 := by
    rw [tsum_fintype, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    split_ifs <;> ring
  rw [hsum_term, hpull_PW,
    ← map_uniformEmbMeasure_image_eq hnN, Measure.map_apply Measurable.of_discrete hB]
  have hpre_B : (fun σ : Emb n N ↦ Finset.univ.image σ.1) ⁻¹' B =
      ⋃ σ : Emb n N, if Finset.univ.image σ.1 ∈ B then ({σ} : Set (Emb n N)) else ∅ := by
    ext σ; simp
  rw [hpre_B, measure_iUnion]
  · rw [tsum_fintype]
    dsimp [P_W]
    congr 1
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    split_ifs <;> simp
  · intro σ₁ σ₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro σ h1 h2
    split_ifs at h1 h2 <;> simp only [Set.mem_singleton_iff, Set.mem_empty_iff_false] at h1 h2
    exact hne (h1.symm.trans h2)
  · intro σ; split_ifs
    · exact measurableSet_singleton σ
    · exact MeasurableSet.empty

private lemma kernel_comp_compProd_integral {α β γ δ : Type*}
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    (P : Measure α) [IsProbabilityMeasure P]
    (ν : Measure β) [IsProbabilityMeasure ν]
    (κ_Q : ProbabilityTheory.Kernel (α × β) γ) [ProbabilityTheory.IsMarkovKernel κ_Q]
    (g : (α × β) × γ → δ) (hg : Measurable g)
    (f : α × δ → ℝ) (hf : Measurable f) {C : ℝ}
    (hf_bdd : ∀ x y, |f (x, y)| ≤ C) :
    (∫ p : α × δ, f p ∂(P ⊗ₘ
      ((ProbabilityTheory.Kernel.deterministic g hg) ∘ₖ
        ((ProbabilityTheory.Kernel.prod (ProbabilityTheory.Kernel.id (α := α × β)) κ_Q) ∘ₖ
          (ProbabilityTheory.Kernel.prod (ProbabilityTheory.Kernel.id (α := α))
            (ProbabilityTheory.Kernel.const α ν)))))) =
    ∫ q : (α × β) × γ, f (q.1.1, g q) ∂((P.prod ν) ⊗ₘ κ_Q) := by
  let κ_aux : ProbabilityTheory.Kernel α (α × β) :=
    ProbabilityTheory.Kernel.prod (ProbabilityTheory.Kernel.id (α := α))
      (ProbabilityTheory.Kernel.const α ν)
  let κ_mid : ProbabilityTheory.Kernel (α × β) ((α × β) × γ) :=
    ProbabilityTheory.Kernel.prod (ProbabilityTheory.Kernel.id (α := α × β)) κ_Q
  let κ_out : ProbabilityTheory.Kernel ((α × β) × γ) δ :=
    ProbabilityTheory.Kernel.deterministic g hg
  let κ : ProbabilityTheory.Kernel α δ := κ_out ∘ₖ (κ_mid ∘ₖ κ_aux)
  have hint_lhs : Integrable f (P ⊗ₘ κ) :=
    Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ fun p ↦ by
      rw [Real.norm_eq_abs]; exact hf_bdd p.1 p.2)
  have hint_rhs : Integrable (fun q : (α × β) × γ ↦ f (q.1.1, g q)) ((P.prod ν) ⊗ₘ κ_Q) :=
    Integrable.of_bound
      (hf.comp ((measurable_fst.comp measurable_fst).prodMk hg)).aestronglyMeasurable C
      (ae_of_all _ fun q ↦ by rw [Real.norm_eq_abs]; exact hf_bdd q.1.1 (g q))
  rw [Measure.integral_compProd hint_lhs, Measure.integral_compProd hint_rhs,
    integral_prod _ (Integrable.of_bound
      ((StronglyMeasurable.integral_kernel_prod_right (κ := κ_Q)
        (f := fun p c ↦ f (p.1, g (p, c)))
        (hf.comp ((measurable_fst.comp measurable_fst).prodMk
          hg)).stronglyMeasurable).aestronglyMeasurable)
      C (ae_of_all _ fun p ↦ by
        rw [Real.norm_eq_abs]
        exact (abs_integral_le_integral_abs.trans
          (integral_mono (Integrable.of_bound
            ((hf.comp ((measurable_fst.comp measurable_fst).prodMk hg)).comp
              (measurable_const.prodMk measurable_id)).aestronglyMeasurable.norm C
            (ae_of_all _ fun c ↦ by
              rw [Real.norm_eq_abs, abs_abs]; exact hf_bdd p.1 (g (p, c))))
            (integrable_const C) (fun c ↦ hf_bdd p.1 (g (p, c))))).trans_eq (by simp)))]
  refine integral_congr_ae (ae_of_all _ fun a ↦ ?_)
  dsimp only
  have hκ_a : κ a = κ_out ∘ₘ (κ_mid ∘ₘ (κ_aux a)) := rfl
  have haux_a : κ_aux a = (Measure.dirac a).prod ν := by
    ext s hs
    simp [κ_aux, ProbabilityTheory.Kernel.prod_apply, ProbabilityTheory.Kernel.id_apply,
      ProbabilityTheory.Kernel.const_apply]
  have hmid_p : ∀ p : α × β, κ_mid p = (Measure.dirac p).prod (κ_Q p) := fun p ↦ by
    ext s hs
    simp [κ_mid, ProbabilityTheory.Kernel.prod_apply, ProbabilityTheory.Kernel.id_apply]
  have hmap_out : κ_out ∘ₘ (κ_mid ∘ₘ (κ_aux a)) = (κ_mid ∘ₘ (κ_aux a)).map g := by
    ext s hs
    rw [Measure.bind_apply hs κ_out.aemeasurable, Measure.map_apply hg hs]
    simp only [κ_out, ProbabilityTheory.Kernel.deterministic_apply, Measure.dirac_apply' _ hs]
    have hind_eq : (fun q : (α × β) × γ ↦ s.indicator (1 : δ → ℝ≥0∞) (g q)) =
        (g ⁻¹' s).indicator 1 := by
      ext q; by_cases hq : g q ∈ s <;> simp [hq]
    rw [hind_eq, lintegral_indicator_one (hg hs)]
  have hf_sec : Measurable (fun b : δ ↦ f (a, b)) :=
    hf.comp (measurable_const.prodMk measurable_id)
  rw [hκ_a, hmap_out, integral_map hg.aemeasurable hf_sec.aestronglyMeasurable]
  have hbind1 : κ_mid ∘ₘ (κ_aux a) = (κ_aux a) ⊗ₘ κ_Q := by
    ext s hs
    rw [Measure.bind_apply hs (κ_mid.aemeasurable), Measure.compProd_apply hs]
    refine lintegral_congr fun p ↦ ?_
    rw [hmid_p p, Measure.prod_apply hs]
    exact lintegral_dirac' p
      ((ProbabilityTheory.Kernel.const (α × β) (κ_Q p)).measurable_kernel_prodMk_left hs)
  have hf_comp : Measurable (fun q : (α × β) × γ ↦ f (a, g q)) :=
    hf.comp (measurable_const.prodMk hg)
  rw [hbind1, Measure.integral_compProd (Integrable.of_bound
    hf_comp.aestronglyMeasurable C
    (ae_of_all _ fun q ↦ by rw [Real.norm_eq_abs]; exact hf_bdd a (g q)))]
  rw [haux_a, integral_prod _ (Integrable.of_bound
    ((StronglyMeasurable.integral_kernel_prod_right (κ := κ_Q)
      (f := fun p c ↦ f (a, g (p, c)))
      (hf.comp (measurable_const.prodMk hg)).stronglyMeasurable).aestronglyMeasurable)
    C (ae_of_all _ fun p ↦ by
      rw [Real.norm_eq_abs]
      exact (abs_integral_le_integral_abs.trans
        (integral_mono (Integrable.of_bound
          ((hf.comp (measurable_const.prodMk hg)).comp
            (measurable_const.prodMk measurable_id)).aestronglyMeasurable.norm C
          (ae_of_all _ fun c ↦ by rw [Real.norm_eq_abs, abs_abs]; exact hf_bdd a (g (p, c))))
          (integrable_const C) (fun c ↦ hf_bdd a (g (p, c))))).trans_eq (by simp)))]
  rw [integral_dirac]

private lemma comap_compProd_map_eq {E F G : Type*}
    [MeasurableSpace E] [MeasurableSpace F] [MeasurableSpace G]
    (M : Measure E) [IsProbabilityMeasure M]
    (κ_prop : ProbabilityTheory.Kernel F G) [ProbabilityTheory.IsMarkovKernel κ_prop]
    (φ : E → F) (hφ : Measurable φ) :
    (M ⊗ₘ (κ_prop.comap φ hφ)).map (fun q : E × G ↦ (φ q.1, q.2)) = (M.map φ) ⊗ₘ κ_prop := by
  have hmap_meas : Measurable (fun q : E × G ↦ (φ q.1, q.2)) :=
    (hφ.comp measurable_fst).prodMk measurable_snd
  ext s hs
  rw [Measure.map_apply hmap_meas hs, Measure.compProd_apply (hmap_meas hs),
    Measure.compProd_apply hs]
  have hslice_eq :
      ∀ a : E, Prod.mk a ⁻¹' ((fun q : E × G ↦ (φ q.1, q.2)) ⁻¹' s) = Prod.mk (φ a) ⁻¹' s :=
    fun _ ↦ rfl
  simp only [ProbabilityTheory.Kernel.comap_apply, hslice_eq]
  rw [← lintegral_map (ProbabilityTheory.Kernel.measurable_kernel_prodMk_left hs) hφ]

end InjectionCoupling

/-! ### 5. Main Theorem and i.i.d. Corollary -/

section MainTheorem

private lemma deterministic_id_card_ne_integral_zero {d n : ℕ}
    (P_X : Measure (Fin n → Fin d → ℝ)) [IsProbabilityMeasure P_X] :
    (∫ p : (Fin n → Fin d → ℝ) × (Fin n → Fin d → ℝ),
      ((Finset.univ.filter fun i : Fin n ↦ p.2 i ≠ p.1 i).card : ℝ)
      ∂(P_X ⊗ₘ ProbabilityTheory.Kernel.deterministic id measurable_id)) = 0 := by
  have hmeas : Measurable fun p : (Fin n → Fin d → ℝ) × (Fin n → Fin d → ℝ) ↦
      ((Finset.univ.filter fun i : Fin n ↦ p.2 i ≠ p.1 i).card : ℝ) := by
    have heq : (fun p : (Fin n → Fin d → ℝ) × (Fin n → Fin d → ℝ) ↦
        ((Finset.univ.filter fun i : Fin n ↦ p.2 i ≠ p.1 i).card : ℝ)) =
        fun p ↦ ∑ i : Fin n, if p.2 i ≠ p.1 i then (1 : ℝ) else 0 := by
      ext p; simp [Finset.card_filter]
    rw [heq]; refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
    have hset : MeasurableSet
        {p : (Fin n → Fin d → ℝ) × (Fin n → Fin d → ℝ) | p.2 i ≠ p.1 i} :=
      isClosed_diagonal.measurableSet.compl.preimage
        (((measurable_pi_apply i).comp measurable_snd).prodMk
          ((measurable_pi_apply i).comp measurable_fst))
    exact Measurable.ite hset measurable_const measurable_const
  have hint : Integrable (fun p : (Fin n → Fin d → ℝ) × (Fin n → Fin d → ℝ) ↦
      ((Finset.univ.filter fun i : Fin n ↦ p.2 i ≠ p.1 i).card : ℝ))
      (P_X ⊗ₘ ProbabilityTheory.Kernel.deterministic id measurable_id) :=
    Integrable.of_bound hmeas.aestronglyMeasurable (n : ℝ) (ae_of_all _ fun p ↦ by
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact Nat.cast_le.mpr ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n)))
  rw [Measure.integral_compProd hint]
  simp [ProbabilityTheory.Kernel.deterministic_apply]

private lemma deterministic_id_discrepancy_integral_eq {d n : ℕ}
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    (P_X : Measure (Fin n → Fin d → ℝ)) [IsProbabilityMeasure P_X] :
    (∫ p : (Fin n → Fin d → ℝ) × (Fin n → Fin d → ℝ),
      lowerOrthantStarDiscrepancy μ p.2
      ∂(P_X ⊗ₘ ProbabilityTheory.Kernel.deterministic id measurable_id)) =
    ∫ X : Fin n → Fin d → ℝ, lowerOrthantStarDiscrepancy μ X ∂P_X := by
  have hint : Integrable (fun p : (Fin n → Fin d → ℝ) × (Fin n → Fin d → ℝ) ↦
      lowerOrthantStarDiscrepancy μ p.2)
      (P_X ⊗ₘ ProbabilityTheory.Kernel.deterministic id measurable_id) :=
    (integrable_lowerOrthantStarDiscrepancy μ).comp_measurable measurable_snd
  rw [Measure.integral_compProd hint]
  simp [ProbabilityTheory.Kernel.deterministic_apply]

/-- **Theorem 1 (`\label{thm_main}` — A random sample is close to a low-discrepancy set)**:
for every dimension `d : ℕ`, sample size `1 ≤ n`, Borel probability measure `μ` on `Fin d → ℝ`,
and parameter `0 < m ≤ n`, there exists a Markov kernel `κ` on `Fin n → Fin d → ℝ` such that
under `(Measure.pi fun _ : Fin n ↦ μ) ⊗ₘ κ`:
1. `E[# {i : Fin n | Y i ≠ X i}] ≤ m`, and
2. `E[lowerOrthantStarDiscrepancy μ Y] ≤
   mainTheoremConst ^ d * log(2 * n) ^ (3 * d / 2 + 1) / m`. -/
theorem theorem_random_sets_close_to_low_discrepancy
    {d n : ℕ} (hn : 1 ≤ n)
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    {m : ℝ} (hm₀ : 0 < m) (hmn : m ≤ (n : ℝ)) :
    ∃ (κ : ProbabilityTheory.Kernel (Fin n → Fin d → ℝ) (Fin n → Fin d → ℝ)),
      ProbabilityTheory.IsMarkovKernel κ ∧
      (∫ p : (Fin n → Fin d → ℝ) × (Fin n → Fin d → ℝ),
        ((Finset.univ.filter fun i : Fin n ↦ p.2 i ≠ p.1 i).card : ℝ)
        ∂((Measure.pi fun _ : Fin n ↦ μ) ⊗ₘ κ) ≤ m) ∧
      (∫ p : (Fin n → Fin d → ℝ) × (Fin n → Fin d → ℝ),
        ProbabilityTheory.lowerOrthantStarDiscrepancy μ p.2
        ∂((Measure.pi fun _ : Fin n ↦ μ) ⊗ₘ κ) ≤
        mainTheoremConst ^ d * (Real.log (2 * (n : ℝ))) ^ (3 * (d : ℝ) / 2 + 1) / m) := by
  classical
  have hne_n : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (lt_of_lt_of_le zero_lt_one hn)
  let P_X : Measure (Fin n → Fin d → ℝ) := Measure.pi fun _ : Fin n ↦ μ
  have hP_X_prob : IsProbabilityMeasure P_X := Measure.pi.instIsProbabilityMeasure _
  -- Case 1: `d = 0`
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨ProbabilityTheory.Kernel.deterministic id measurable_id, inferInstance, ?_, ?_⟩
    · rw [deterministic_id_card_ne_integral_zero P_X]; exact hm₀.le
    · rw [deterministic_id_discrepancy_integral_eq μ P_X]
      simp_rw [lowerOrthantStarDiscrepancy_zero_dim]
      rw [integral_zero]
      have hlog_pos : 0 < Real.log (2 * (n : ℝ)) := by linarith [half_le_log_two_mul hn]
      positivity
  -- Case 2: `1 ≤ d` and `δ := m / (3 * n) ≤ 1 / √n`
  let δ : ℝ := m / (3 * (n : ℝ))
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hδ₀ : 0 < δ := by dsimp [δ]; positivity
  by_cases hsmall : δ ≤ 1 / Real.sqrt (n : ℝ)
  · refine ⟨ProbabilityTheory.Kernel.deterministic id measurable_id, inferInstance, ?_, ?_⟩
    · rw [deterministic_id_card_ne_integral_zero P_X]; exact hm₀.le
    · rw [deterministic_id_discrepancy_integral_eq μ P_X]
      have hvc := integral_lowerOrthantStarDiscrepancy_pi_le (κ := Fin n) μ
      rw [Fintype.card_fin] at hvc
      exact hvc.trans (small_budget_algebraic_bound hd hn hm₀ hsmall)
  -- Case 3: `1 ≤ d` and `1 / √n < δ`
  · push Not at hsmall
    have hδ₁ : δ < 1 := by
      dsimp [δ]
      rw [div_lt_one (by positivity)]
      linarith
    have hsqn_gt3 : 3 < Real.sqrt (n : ℝ) := by
      have h1 :=
        (div_lt_div_iff₀ (Real.sqrt_pos.mpr hn_pos) (by positivity : (0 : ℝ) < 3 * (n : ℝ))).mp
          hsmall
      have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
      nlinarith
    let k : ℕ := max 1 ⌈Real.logb 2 (2 * (n : ℝ))⌉₊
    let N : ℕ := n * 2 ^ k
    have hk_ge1 : 1 ≤ k := le_max_left 1 _
    have hlogb_le_k : Real.logb 2 (2 * (n : ℝ)) ≤ (k : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
    have hk_le : (k : ℝ) ≤ 4 * Real.log (2 * (n : ℝ)) := by
      have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (2 * (n : ℝ)) := half_le_log_two_mul hn
      have hlogb_nn : 0 ≤ Real.logb 2 (2 * (n : ℝ)) :=
        Real.logb_nonneg one_lt_two (by linarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn])
      have hlogb_le : Real.logb 2 (2 * (n : ℝ)) ≤ 2 * Real.log (2 * (n : ℝ)) := by
        rw [Real.logb, div_le_iff₀ (Real.log_pos one_lt_two)]
        nlinarith [half_le_log_two]
      have hceil_le : (⌈Real.logb 2 (2 * (n : ℝ))⌉₊ : ℝ) ≤ Real.logb 2 (2 * (n : ℝ)) + 1 :=
        (Nat.ceil_lt_add_one hlogb_nn).le
      have hmax_le : (k : ℝ) ≤ max 1 (Real.logb 2 (2 * (n : ℝ)) + 1) := by
        rw [Nat.cast_max]; push_cast; exact max_le_max_left 1 hceil_le
      exact hmax_le.trans (max_le (by linarith) (by linarith))
    have hN_ge : (n : ℝ) ^ 2 ≤ (N : ℝ) := by
      have h2n_le : 2 * (n : ℝ) ≤ (2 : ℝ) ^ k := by
        have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hlogb_le_k
        rw [Real.rpow_logb zero_lt_two (by norm_num) (by positivity), Real.rpow_natCast] at hpow
        exact hpow
      have hN_cast : (N : ℝ) = (n : ℝ) * (2 : ℝ) ^ k := by simp [N]
      rw [hN_cast]
      nlinarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn]
    have hnN : n ≤ N := Nat.le_mul_of_pos_right n (Nat.two_pow_pos k)
    have hN : 1 ≤ N := hn.trans hnN
    let μCube : Measure (Fin d → ℝ) := μ.map vecToCube
    have hμCube_prob : IsProbabilityMeasure μCube :=
      (Measure.isProbabilityMeasure_map_iff measurable_vecToCube.aemeasurable).mpr ‹_›
    have hμCube_supp : μCube (unitCube d)ᶜ = 0 := map_vecToCube_compl_unitCube μ
    obtain ⟨κ_prop, hκ_prop_markov, hcard_prop, hov_prop, hdisc_prop⟩ :=
      proposition_sparse_approximation (k := k) hd hn hδ₀ hδ₁ hμCube_supp
    let μ_emb : Measure (Emb n N) := uniformEmbMeasure n N
    have hμ_emb_prob : IsProbabilityMeasure μ_emb := isProbabilityMeasure_uniformEmbMeasure hnN
    let P_Zaux : Measure (Fin N → Fin d → ℝ) := Measure.pi fun _ : Fin N ↦ μ
    have hP_Zaux_prob : IsProbabilityMeasure P_Zaux := Measure.pi.instIsProbabilityMeasure _
    let ν : Measure (Emb n N × (Fin N → Fin d → ℝ)) := μ_emb.prod P_Zaux
    have hν_prob : IsProbabilityMeasure ν := inferInstance
    let φ : (Fin n → Fin d → ℝ) × (Emb n N × (Fin N → Fin d → ℝ)) →
        (Fin N → Fin d → ℝ) × Finset (Fin N) :=
      fun p ↦ (mergeSample p.1 p.2.1 p.2.2, Finset.univ.image p.2.1.1)
    have hφ : Measurable φ :=
      measurable_mergeSample.prodMk
        ((Measurable.of_discrete (f := fun σ : Emb n N ↦ Finset.univ.image σ.1)).comp
          (measurable_fst.comp measurable_snd))
    let κ_Q : ProbabilityTheory.Kernel
        ((Fin n → Fin d → ℝ) × (Emb n N × (Fin N → Fin d → ℝ))) (Finset (Fin N)) :=
      κ_prop.comap φ hφ
    let g : ((Fin n → Fin d → ℝ) × (Emb n N × (Fin N → Fin d → ℝ))) × Finset (Fin N) →
        Fin n → Fin d → ℝ :=
      fun q ↦ reconstructY q.1.1 (mergeSample q.1.1 q.1.2.1 q.1.2.2) q.1.2.1 q.2
    have hg : Measurable g := measurable_reconstructY
    let κ : ProbabilityTheory.Kernel (Fin n → Fin d → ℝ) (Fin n → Fin d → ℝ) :=
      (ProbabilityTheory.Kernel.deterministic g hg) ∘ₖ
        ((ProbabilityTheory.Kernel.prod
            (ProbabilityTheory.Kernel.id
              (α := (Fin n → Fin d → ℝ) × (Emb n N × (Fin N → Fin d → ℝ))))
            κ_Q) ∘ₖ
          (ProbabilityTheory.Kernel.prod
            (ProbabilityTheory.Kernel.id (α := Fin n → Fin d → ℝ))
            (ProbabilityTheory.Kernel.const _ ν)))
    have hκ_markov : ProbabilityTheory.IsMarkovKernel κ := inferInstance
    let M_coupl : Measure ((Fin n → Fin d → ℝ) × (Emb n N × (Fin N → Fin d → ℝ))) := P_X.prod ν
    have hM_coupl_prob : IsProbabilityMeasure M_coupl := inferInstance
    have hmap_M : M_coupl.map φ =
        (Measure.pi fun _ : Fin N ↦ μCube).prod (fixedCardSubsetMeasure N n) :=
      map_coupling_merge_image_eq hnN μ
    have hmap_joint :
        (M_coupl ⊗ₘ κ_Q).map (fun q ↦ (φ q.1, q.2)) =
          ((Measure.pi fun _ : Fin N ↦ μCube).prod (fixedCardSubsetMeasure N n)) ⊗ₘ κ_prop := by
      rw [comap_compProd_map_eq M_coupl κ_prop φ hφ, hmap_M]
    have hae_Q_card : ∀ᵐ q ∂(M_coupl ⊗ₘ κ_Q), q.2.card = n := by
      have hset : MeasurableSet
          {q : ((Fin n → Fin d → ℝ) × (Emb n N × (Fin N → Fin d → ℝ))) × Finset (Fin N) |
            q.2.card = n} :=
        (MeasurableSet.of_discrete (s := {Q : Finset (Fin N) | Q.card = n})).preimage measurable_snd
      rw [Measure.ae_compProd_iff hset]
      refine ae_of_all _ fun p ↦ hcard_prop (φ p).1 (φ p).2 ?_
      dsimp [φ]
      rw [Finset.card_image_of_injective _ p.2.1.2, Finset.card_fin]
    refine ⟨κ, hκ_markov, ?_, ?_⟩
    -- 1. Expected number of modified sample points
    · let f_ham : (Fin n → Fin d → ℝ) × (Fin n → Fin d → ℝ) → ℝ :=
        fun p ↦ ((Finset.univ.filter fun i : Fin n ↦ p.2 i ≠ p.1 i).card : ℝ)
      have hf_ham_meas : Measurable f_ham := by
        have heq : f_ham = fun p ↦ ∑ i : Fin n, if p.2 i ≠ p.1 i then (1 : ℝ) else 0 := by
          ext p; simp [f_ham, Finset.card_filter]
        rw [heq]; refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
        have hset : MeasurableSet
            {p : (Fin n → Fin d → ℝ) × (Fin n → Fin d → ℝ) | p.2 i ≠ p.1 i} :=
          isClosed_diagonal.measurableSet.compl.preimage
            (((measurable_pi_apply i).comp measurable_snd).prodMk
              ((measurable_pi_apply i).comp measurable_fst))
        exact Measurable.ite hset measurable_const measurable_const
      have hf_ham_bdd : ∀ x y, |f_ham (x, y)| ≤ (n : ℝ) := fun x y ↦ by
        dsimp [f_ham]; rw [abs_of_nonneg (Nat.cast_nonneg _)]
        exact Nat.cast_le.mpr ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n))
      rw [kernel_comp_compProd_integral P_X ν κ_Q g hg f_ham hf_ham_meas hf_ham_bdd]
      let f_ov : ((Fin N → Fin d → ℝ) × Finset (Fin N)) × Finset (Fin N) → ℝ :=
        fun q' ↦ ((q'.2 ∩ q'.1.2).card : ℝ)
      have hf_ov_meas : Measurable f_ov := by
        have heq : f_ov = fun q' ↦ ∑ i : Fin N, if i ∈ q'.2 ∧ i ∈ q'.1.2 then (1 : ℝ) else 0 := by
          ext q'
          have hf : q'.2 ∩ q'.1.2 = Finset.univ.filter fun i : Fin N ↦ i ∈ q'.2 ∧ i ∈ q'.1.2 := by
            ext i; simp
          dsimp [f_ov]; rw [hf, Finset.sum_boole]
        rw [heq]; refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
        have hs1 : MeasurableSet
            {q' : ((Fin N → Fin d → ℝ) × Finset (Fin N)) × Finset (Fin N) | i ∈ q'.2} :=
          (MeasurableSet.of_discrete (s := {Q : Finset (Fin N) | i ∈ Q})).preimage measurable_snd
        have hs2 : MeasurableSet
            {q' : ((Fin N → Fin d → ℝ) × Finset (Fin N)) × Finset (Fin N) | i ∈ q'.1.2} :=
          (MeasurableSet.of_discrete (s := {S : Finset (Fin N) | i ∈ S})).preimage
            (measurable_snd.comp measurable_fst)
        exact Measurable.ite (hs1.inter hs2) measurable_const measurable_const
      have hint_ov_prop :
          Integrable f_ov
            (((Measure.pi fun _ : Fin N ↦ μCube).prod (fixedCardSubsetMeasure N n)) ⊗ₘ κ_prop) :=
        Integrable.of_bound hf_ov_meas.aestronglyMeasurable (N : ℝ) (ae_of_all _ fun q' ↦ by
          rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
          exact Nat.cast_le.mpr ((Finset.card_le_univ _).trans_eq (Fintype.card_fin N)))
      have hint_ov_coupl : Integrable (fun q ↦ f_ov (φ q.1, q.2)) (M_coupl ⊗ₘ κ_Q) :=
        Integrable.of_bound
          (hf_ov_meas.comp ((hφ.comp measurable_fst).prodMk measurable_snd)).aestronglyMeasurable
          (N : ℝ) (ae_of_all _ fun q ↦ by
            rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
            exact Nat.cast_le.mpr ((Finset.card_le_univ _).trans_eq (Fintype.card_fin N)))
      have hint_lhs_ham : Integrable (fun q ↦ f_ham (q.1.1, g q)) (M_coupl ⊗ₘ κ_Q) :=
        Integrable.of_bound
          (hf_ham_meas.comp ((measurable_fst.comp measurable_fst).prodMk hg)).aestronglyMeasurable
          (n : ℝ) (ae_of_all _ fun q ↦ by
            rw [Real.norm_eq_abs]; exact hf_ham_bdd q.1.1 (g q))
      have hae_le_sub :
          (fun q ↦ f_ham (q.1.1, g q)) ≤ᵐ[M_coupl ⊗ₘ κ_Q]
            fun q ↦ (n : ℝ) - f_ov (φ q.1, q.2) := by
        filter_upwards [hae_Q_card] with q hQ
        have hle_nat := card_reconstructY_ne_le q.1.1
          (mergeSample q.1.1 q.1.2.1 q.1.2.2) q.1.2.1 hQ
        have hle_real : (f_ham (q.1.1, g q)) ≤
            ((n - (q.2 ∩ Finset.univ.image q.1.2.1.1).card : ℕ) : ℝ) :=
          Nat.cast_le.mpr hle_nat
        have hsub_le : (q.2 ∩ Finset.univ.image q.1.2.1.1).card ≤ n := by
          calc (q.2 ∩ Finset.univ.image q.1.2.1.1).card
              ≤ q.2.card := Finset.card_le_card Finset.inter_subset_left
            _ = n := hQ
        rw [Nat.cast_sub hsub_le] at hle_real
        exact hle_real
      have hψ_meas :
          Measurable
            (fun q : ((Fin n → Fin d → ℝ) × (Emb n N × (Fin N → Fin d → ℝ))) × Finset (Fin N) ↦
              (φ q.1, q.2)) :=
        (hφ.comp measurable_fst).prodMk measurable_snd
      have hov_int_eq :
          (∫ q, f_ov (φ q.1, q.2) ∂(M_coupl ⊗ₘ κ_Q)) =
            ∫ q', f_ov q' ∂(((Measure.pi fun _ : Fin N ↦ μCube).prod
              (fixedCardSubsetMeasure N n)) ⊗ₘ κ_prop) := by
        rw [← integral_map (μ := M_coupl ⊗ₘ κ_Q) (f := f_ov) hψ_meas.aemeasurable
          hf_ov_meas.aestronglyMeasurable, hmap_joint]
      have hsqrtn_le_nδ : Real.sqrt (n : ℝ) ≤ (n : ℝ) * δ := by
        have h1 := (div_lt_iff₀ (Real.sqrt_pos.mpr hn_pos)).mp hsmall
        have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
        nlinarith [Real.sqrt_pos.mpr hn_pos]
      calc (∫ q, f_ham (q.1.1, g q) ∂(M_coupl ⊗ₘ κ_Q))
          ≤ ∫ q, ((n : ℝ) - f_ov (φ q.1, q.2)) ∂(M_coupl ⊗ₘ κ_Q) :=
            integral_mono_ae hint_lhs_ham ((integrable_const _).sub hint_ov_coupl) hae_le_sub
        _ = (n : ℝ) - ∫ q, f_ov (φ q.1, q.2) ∂(M_coupl ⊗ₘ κ_Q) := by
            rw [integral_sub (integrable_const _) hint_ov_coupl, integral_const, probReal_univ,
              one_smul]
        _ ≤ (n : ℝ) - ((n : ℝ) * (1 - δ) - 2 * Real.sqrt (n : ℝ)) := by
            rw [hov_int_eq]; exact sub_le_sub_left hov_prop _
        _ = (n : ℝ) * δ + 2 * Real.sqrt (n : ℝ) := by ring
        _ ≤ 3 * (n : ℝ) * δ := by linarith
        _ = m := by dsimp [δ]; field_simp [hn_pos.ne']
    -- 2. Expected lower-orthant star discrepancy bound
    · let f_disc : (Fin n → Fin d → ℝ) × (Fin n → Fin d → ℝ) → ℝ :=
        fun p ↦ lowerOrthantStarDiscrepancy μ p.2
      have hf_disc_meas : Measurable f_disc :=
        (measurable_lowerOrthantStarDiscrepancy μ).comp measurable_snd
      have hf_disc_bdd : ∀ x y, |f_disc (x, y)| ≤ 2 := fun _ y ↦ by
        dsimp [f_disc]
        rw [abs_of_nonneg (lowerOrthantStarDiscrepancy_nonneg μ y), lowerOrthantStarDiscrepancy_def]
        refine ciSup_le fun t ↦ ?_
        have hemp := abs_empiricalExpectation_indicator_le_one y (piLowerOrthant t)
        have hprob : |μ.real (piLowerOrthant t)| ≤ 1 := by
          rw [abs_of_nonneg measureReal_nonneg, measureReal_def]
          exact (ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one).trans_eq (by simp)
        exact (abs_sub _ _).trans
          ((add_le_add ((abs_of_nonneg hemp.1).trans_le hemp.2) hprob).trans_eq (by norm_num))
      rw [kernel_comp_compProd_integral P_X ν κ_Q g hg f_disc hf_disc_meas hf_disc_bdd]
      let f_sub : ((Fin N → Fin d → ℝ) × Finset (Fin N)) × Finset (Fin N) → ℝ :=
        fun q' ↦ supAnchoredBoxSubsampleDiscrepancy n q'.1.1 q'.2
      let f_full : ((Fin N → Fin d → ℝ) × Finset (Fin N)) × Finset (Fin N) → ℝ :=
        fun q' ↦ lowerOrthantStarDiscrepancy μCube q'.1.1
      have hint_lhs_disc : Integrable (fun q ↦ f_disc (q.1.1, g q)) (M_coupl ⊗ₘ κ_Q) :=
        Integrable.of_bound
          (hf_disc_meas.comp
            ((measurable_fst.comp measurable_fst).prodMk hg)).aestronglyMeasurable 2
          (ae_of_all _ fun q ↦ by rw [Real.norm_eq_abs]; exact hf_disc_bdd q.1.1 (g q))
      have hint_sub_coupl : Integrable (fun q ↦ f_sub (φ q.1, q.2)) (M_coupl ⊗ₘ κ_Q) := by
        have hae_ite :
            (fun q ↦ if q.2.card ≤ n then f_sub (φ q.1, q.2) else 0) =ᵐ[M_coupl ⊗ₘ κ_Q]
              fun q ↦ f_sub (φ q.1, q.2) :=
          hae_Q_card.mono fun q hQ ↦ ite_eq_left hQ.le
        refine (Integrable.of_bound
          ((measurable_supAnchoredBoxSubsampleDiscrepancy hn hN).comp
            (((measurable_fst.comp hφ).comp measurable_fst).prodMk
              measurable_snd)).aestronglyMeasurable 2
          (ae_of_all _ fun q ↦ ?_)).congr hae_ite
        dsimp [f_sub]; split_ifs with hQ
        · rw [abs_of_nonneg (supAnchoredBoxSubsampleDiscrepancy_nonneg hn hN hQ _)]
          exact supAnchoredBoxSubsampleDiscrepancy_le_two hn hN hQ _
        · simp
      have hf_full_meas : Measurable f_full :=
        (measurable_lowerOrthantStarDiscrepancy μCube).comp (measurable_fst.comp measurable_fst)
      have hint_full_coupl : Integrable (fun q ↦ f_full (φ q.1, q.2)) (M_coupl ⊗ₘ κ_Q) :=
        (integrable_lowerOrthantStarDiscrepancy μCube).comp_measurable
          ((measurable_fst.comp hφ).comp measurable_fst)
      have hae_disc_le :
          (fun q ↦ f_disc (q.1.1, g q)) ≤ᵐ[M_coupl ⊗ₘ κ_Q]
            fun q ↦ f_sub (φ q.1, q.2) + f_full (φ q.1, q.2) := by
        filter_upwards [hae_Q_card] with q hQ
        exact lowerOrthantStarDiscrepancy_reconstructY_le hn hN μ q.1.1
          (mergeSample q.1.1 q.1.2.1 q.1.2.2) q.1.2.1 hQ
          (mergeSample_apply_emb q.1.1 q.1.2.1 q.1.2.2)
          (cubeToVec_mergeSample q.1.1 q.1.2.1 q.1.2.2)
      have hψ_meas2 :
          Measurable
            (fun q : ((Fin n → Fin d → ℝ) × (Emb n N × (Fin N → Fin d → ℝ))) × Finset (Fin N) ↦
              (φ q.1, q.2)) :=
        (hφ.comp measurable_fst).prodMk measurable_snd
      have hsub_int :
          (∫ q, f_sub (φ q.1, q.2) ∂(M_coupl ⊗ₘ κ_Q)) ≤
            sparseApproxConst ^ d *
              (Real.log (2 * (n : ℝ)) ^ (3 * (d : ℝ) / 2) / (n : ℝ)) *
              ((k : ℝ) / δ + Real.log (2 * (n : ℝ))) := by
        have hite_eq :
            (∫ q, f_sub (φ q.1, q.2) ∂(M_coupl ⊗ₘ κ_Q)) =
              ∫ q, (if q.2.card ≤ n then f_sub (φ q.1, q.2) else 0) ∂(M_coupl ⊗ₘ κ_Q) :=
          integral_congr_ae (hae_Q_card.mono fun q hQ ↦ (ite_eq_left hQ.le).symm)
        have hite_eq2 :
            (∫ q', f_sub q' ∂
              (((Measure.pi fun _ : Fin N ↦ μCube).prod (fixedCardSubsetMeasure N n)) ⊗ₘ κ_prop)) =
              ∫ q', (if q'.2.card ≤ n then f_sub q' else 0) ∂
                (((Measure.pi fun _ : Fin N ↦ μCube).prod (fixedCardSubsetMeasure N n)) ⊗ₘ
                  κ_prop) := by
          refine integral_congr_ae ?_
          have hset : MeasurableSet
              {q' : ((Fin N → Fin d → ℝ) × Finset (Fin N)) × Finset (Fin N) | q'.2.card ≤ n} :=
            (MeasurableSet.of_discrete (s := {Q : Finset (Fin N) | Q.card ≤ n})).preimage
              measurable_snd
          have hae_prop :
              ∀ᵐ q' ∂(((Measure.pi fun _ : Fin N ↦ μCube).prod (fixedCardSubsetMeasure N n)) ⊗ₘ
                κ_prop), q'.2.card ≤ n := by
            rw [Measure.ae_compProd_iff hset]
            have hae_S :
                ∀ᵐ ws ∂((Measure.pi fun _ : Fin N ↦ μCube).prod (fixedCardSubsetMeasure N n)),
                  ws.2.card = n :=
              Measure.quasiMeasurePreserving_snd.ae (fixedCardSubsetMeasure_ae_card N n)
            filter_upwards [hae_S] with ws hws
            filter_upwards [hcard_prop ws.1 ws.2 hws] with Q hQ
            exact hQ.le
          exact hae_prop.mono fun q' hq' ↦ (ite_eq_left hq').symm
        have hmeas_ite :
            Measurable fun q' : ((Fin N → Fin d → ℝ) × Finset (Fin N)) × Finset (Fin N) ↦
              if q'.2.card ≤ n then f_sub q' else 0 :=
          (measurable_supAnchoredBoxSubsampleDiscrepancy hn hN).comp
            ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
        rw [hite_eq,
          ← integral_map (μ := M_coupl ⊗ₘ κ_Q)
            (f := fun q' : ((Fin N → Fin d → ℝ) × Finset (Fin N)) × Finset (Fin N) ↦
              if q'.2.card ≤ n then f_sub q' else 0)
            hψ_meas2.aemeasurable hmeas_ite.aestronglyMeasurable,
          hmap_joint, ← hite_eq2]
        exact hdisc_prop
      have hfull_int :
          (∫ q, f_full (φ q.1, q.2) ∂(M_coupl ⊗ₘ κ_Q)) ≤
            vcDudleyConst * Real.sqrt ((d : ℝ) / (N : ℝ)) := by
        have _ := isProbabilityMeasure_fixedCardSubsetMeasure hnN
        rw [← integral_map (μ := M_coupl ⊗ₘ κ_Q) (f := f_full)
            hψ_meas2.aemeasurable hf_full_meas.aestronglyMeasurable,
          hmap_joint]
        change (∫ y : ((Fin N → Fin d → ℝ) × Finset (Fin N)) × Finset (Fin N),
            (lowerOrthantStarDiscrepancy μCube ∘ Prod.fst ∘ Prod.fst) y
            ∂(((Measure.pi fun _ : Fin N ↦ μCube).prod (fixedCardSubsetMeasure N n)) ⊗ₘ κ_prop)) ≤ _
        rw [Measure.integral_compProd
            ((integrable_lowerOrthantStarDiscrepancy μCube).comp_measurable
              (measurable_fst.comp measurable_fst))]
        dsimp only [Function.comp]
        have hinner1 :
            ∀ x : (Fin N → Fin d → ℝ) × Finset (Fin N),
              (∫ _ : Finset (Fin N), lowerOrthantStarDiscrepancy μCube x.1 ∂κ_prop x) =
                lowerOrthantStarDiscrepancy μCube x.1 := fun x ↦ by
          rw [integral_const, probReal_univ, one_smul]
        rw [integral_congr_ae (ae_of_all _ hinner1)]
        change (∫ x : (Fin N → Fin d → ℝ) × Finset (Fin N),
            (lowerOrthantStarDiscrepancy μCube ∘ Prod.fst) x
            ∂((Measure.pi fun _ : Fin N ↦ μCube).prod (fixedCardSubsetMeasure N n))) ≤ _
        rw [integral_prod _
            ((integrable_lowerOrthantStarDiscrepancy μCube).comp_measurable measurable_fst)]
        dsimp only [Function.comp]
        have hinner2 :
            ∀ x : Fin N → Fin d → ℝ,
              (∫ _ : Finset (Fin N), lowerOrthantStarDiscrepancy μCube x
                ∂fixedCardSubsetMeasure N n) =
                lowerOrthantStarDiscrepancy μCube x := fun x ↦ by
          rw [integral_const, probReal_univ, one_smul]
        rw [integral_congr_ae (ae_of_all _ hinner2)]
        have hne_N : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp (lt_of_lt_of_le zero_lt_one hN)
        simpa [Fintype.card_fin] using integral_lowerOrthantStarDiscrepancy_pi_le (κ := Fin N) μCube
      calc (∫ q, f_disc (q.1.1, g q) ∂(M_coupl ⊗ₘ κ_Q))
          ≤ ∫ q, (f_sub (φ q.1, q.2) + f_full (φ q.1, q.2)) ∂(M_coupl ⊗ₘ κ_Q) :=
            integral_mono_ae hint_lhs_disc (hint_sub_coupl.add hint_full_coupl) hae_disc_le
        _ = (∫ q, f_sub (φ q.1, q.2) ∂(M_coupl ⊗ₘ κ_Q)) +
              ∫ q, f_full (φ q.1, q.2) ∂(M_coupl ⊗ₘ κ_Q) :=
            integral_add hint_sub_coupl hint_full_coupl
        _ ≤ sparseApproxConst ^ d *
              (Real.log (2 * (n : ℝ)) ^ (3 * (d : ℝ) / 2) / (n : ℝ)) *
              ((k : ℝ) / δ + Real.log (2 * (n : ℝ))) +
            vcDudleyConst * Real.sqrt ((d : ℝ) / (N : ℝ)) :=
            add_le_add hsub_int hfull_int
        _ ≤ mainTheoremConst ^ d * (Real.log (2 * (n : ℝ))) ^ (3 * (d : ℝ) / 2 + 1) / m :=
            large_budget_algebraic_bound hd hn hk_le hN_ge hm₀ hmn

/-- **Theorem 1 (`\label{thm_main}` — i.i.d. random-variable form)**:
for any independent family `X : Fin n → Ω → Fin d → ℝ` (`1 ≤ n`) of measurable random vectors
with common distribution `μ` on a probability space `(Ω, P)` and any `0 < m ≤ n`, there exists a
Markov kernel `κ` on `Fin n → Fin d → ℝ` such that under `(P.map fun ω i ↦ X i ω) ⊗ₘ κ`:
1. `E[# {i : Fin n | Y i ≠ X i}] ≤ m`, and
2. `E[lowerOrthantStarDiscrepancy μ Y] ≤
   mainTheoremConst ^ d * log(2 * n) ^ (3 * d / 2 + 1) / m`. -/
theorem theorem_random_sets_close_to_low_discrepancy_iid
    {d n : ℕ} (hn : 1 ≤ n)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    {X : Fin n → Ω → Fin d → ℝ}
    (hindep : iIndepFun X P) (hmeas : ∀ i, Measurable (X i)) (hmap : ∀ i, P.map (X i) = μ)
    {m : ℝ} (hm₀ : 0 < m) (hmn : m ≤ (n : ℝ)) :
    ∃ (κ : ProbabilityTheory.Kernel (Fin n → Fin d → ℝ) (Fin n → Fin d → ℝ)),
      ProbabilityTheory.IsMarkovKernel κ ∧
      (∫ p : (Fin n → Fin d → ℝ) × (Fin n → Fin d → ℝ),
        ((Finset.univ.filter fun i : Fin n ↦ p.2 i ≠ p.1 i).card : ℝ)
        ∂((P.map fun ω (i : Fin n) ↦ X i ω) ⊗ₘ κ) ≤ m) ∧
      (∫ p : (Fin n → Fin d → ℝ) × (Fin n → Fin d → ℝ),
        ProbabilityTheory.lowerOrthantStarDiscrepancy μ p.2
        ∂((P.map fun ω (i : Fin n) ↦ X i ω) ⊗ₘ κ) ≤
        mainTheoremConst ^ d * (Real.log (2 * (n : ℝ))) ^ (3 * (d : ℝ) / 2 + 1) / m) := by
  have hpi : P.map (fun ω (i : Fin n) ↦ X i ω) = Measure.pi (fun _ : Fin n ↦ μ) := by
    rw [hindep.map_fun_eq_pi_map fun i ↦ (hmeas i).aemeasurable]; simp [hmap]
  rw [hpi]
  exact theorem_random_sets_close_to_low_discrepancy hn μ hm₀ hmn

end MainTheorem

/- Unconditional non-degenerate non-vacuity witness for
`theorem_random_sets_close_to_low_discrepancy` on `[0, 1]^2` with `n = 4, m = 2`. -/
example :
    let μ : Measure (Fin 2 → ℝ) :=
      Measure.pi fun _ : Fin 2 ↦ volume.restrict (Set.Icc (0 : ℝ) 1)
    ∃ (κ : ProbabilityTheory.Kernel (Fin 4 → Fin 2 → ℝ) (Fin 4 → Fin 2 → ℝ)),
      ProbabilityTheory.IsMarkovKernel κ ∧
      (∫ p : (Fin 4 → Fin 2 → ℝ) × (Fin 4 → Fin 2 → ℝ),
        ((Finset.univ.filter fun i : Fin 4 ↦ p.2 i ≠ p.1 i).card : ℝ)
        ∂((Measure.pi fun _ : Fin 4 ↦ μ) ⊗ₘ κ) ≤ (2 : ℝ)) ∧
      (∫ p : (Fin 4 → Fin 2 → ℝ) × (Fin 4 → Fin 2 → ℝ),
        ProbabilityTheory.lowerOrthantStarDiscrepancy μ p.2
        ∂((Measure.pi fun _ : Fin 4 ↦ μ) ⊗ₘ κ) ≤
        mainTheoremConst ^ 2 *
          (Real.log (2 * (4 : ℝ))) ^ (3 * (2 : ℝ) / 2 + 1) / (2 : ℝ)) := by
  intro μ
  have : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨by simp⟩
  have hres := theorem_random_sets_close_to_low_discrepancy (d := 2) (n := 4) (by decide)
    μ (m := (2 : ℝ)) (by norm_num) (by norm_num)
  simpa only [Nat.cast_ofNat] using hres

end Papers.arxiv_2607_12263

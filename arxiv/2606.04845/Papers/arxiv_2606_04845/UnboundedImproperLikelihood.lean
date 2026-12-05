module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chon Wai Ho, Sumeetpal S. Singh, Jiaqi Guo,
   "Bayesian learning for the stochastic shortest path problem", arXiv:2606.04845 (v1),
   https://arxiv.org/abs/2606.04845. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_04845.ReachabilityInvariance
public import Papers.arxiv_2606_04845.TabularDifferentiability

import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Complete Datasets, Lemma 2, and Theorem 4 (Unbounded Improper Likelihood)

Formalization of Section 4.3 (`lem:propernou`, `thm:unboundedlh`, Remark 4) and Appendix Sections
`apd:lem:propernou`–`apd:unboundedlhproof` of `arXiv:2606.04845v1` under standard Lean axioms:

- `Papers.«arxiv-2606.04845».FiniteMDP.IsCompleteDataset`,
  `Papers.«arxiv-2606.04845».FiniteMDP.IsCompleteObs`: complete non-goal state-action dataset
  predicates (`\mathcal{D}^{\mathrm{full}}`).
- `FiniteMDP.TabularQ.gaussianApproxLikelihood_complete_invariance_imp_zero`
  and `FiniteMDP.TabularQ.obsGaussianLikelihood_complete_invariance_imp_zero`:
  Lemma 2 (`\label{lem:propernou}`) and Remark 4 (only `u = 0` leaves the complete
  Gaussian-kernel likelihood invariant along `θ + c u` when every greedy policy of `θ` is
  proper).
- `Papers.«arxiv-2606.04845».FiniteMDP.TabularQ.gaussianApproxLikelihood_improper_integral_eq_top`
  and `Papers.«arxiv-2606.04845».FiniteMDP.TabularQ.obsGaussianLikelihood_improper_integral_eq_top`:
  Theorem 4(i) (`\label{thm:unboundedlh}`) and Remark 4 (`∫_{O^φ} L̂_ε(θ | D) dθ = ⊤` for any
  dataset or observation sequence).
- `Papers.«arxiv-2606.04845».FiniteMDP.TabularQ.gaussianApproxLikelihood_proper_integral_lt_top`
  and `Papers.«arxiv-2606.04845».FiniteMDP.TabularQ.obsGaussianLikelihood_proper_integral_lt_top`:
  Theorem 4(ii) (`\label{thm:unboundedlh}`) and Remark 4 (`∫_{O^μ} L̂_ε(θ | D^{full}) dθ < ⊤`
  for any proper deterministic stationary policy `μ` on a complete dataset).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Module Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal Matrix RealInnerProductSpace Real

namespace Papers.arxiv_2606_04845

section CompleteDatasets

namespace FiniteMDP

variable {S : Type*} {A : Type*} [Fintype S] [Fintype A] (M : FiniteMDP S A)

/-- A unique non-goal dataset `D` is *complete* (`\mathcal{D}^{\mathrm{full}}`,
`theoretical_results.tex:174`) if every admissible non-goal state-action pair occurs in `D`. -/
def IsCompleteDataset (sg : S) {n : ℕ} (D : M.UniqueDataset sg n) : Prop :=
  ∀ s : S, s ≠ sg → ∀ a ∈ M.admissible s, ∃ i : Fin n, D.state i = s ∧ D.action i = a

/-- An observation sequence `obs : Fin m → S × A × ℝ` is *complete* (Remark 4) if every admissible
non-goal state-action pair occurs at some index in `obs`. -/
def IsCompleteObs (sg : S) {m : ℕ} (obs : Fin m → S × A × ℝ) : Prop :=
  ∀ s : S, s ≠ sg → ∀ a ∈ M.admissible s, ∃ t : Fin m, (obs t).1 = s ∧ (obs t).2.1 = a

/-- View a unique noiseless dataset `D` as an observation sequence `(s_i, a_i, r̄_{s_i, a_i})`. -/
def obsOfUniqueDataset {sg : S} {n : ℕ} (D : M.UniqueDataset sg n) : Fin n → S × A × ℝ :=
  fun i ↦ (D.state i, D.action i, M.meanReward (D.state i) (D.action i))

@[simp]
lemma isCompleteObs_obsOfUniqueDataset {sg : S} {n : ℕ} (D : M.UniqueDataset sg n) :
    M.IsCompleteObs sg (M.obsOfUniqueDataset D) ↔ M.IsCompleteDataset sg D := Iff.rfl

lemma obsGaussianLikelihood_obsOfUniqueDataset {Θ : Type*} {sg : S} {n : ℕ}
    (D : M.UniqueDataset sg n) (Qparam : Θ → S → A → ℝ) (ε : ℝ) (θ : Θ) :
    M.obsGaussianLikelihood Qparam (M.obsOfUniqueDataset D) ε θ =
      M.gaussianApproxLikelihood D Qparam ε θ := rfl

namespace TabularQ

variable {M} {sg : S} {ag : A} {dΘ : ℕ} (T : M.TabularQ sg ag dΘ)

/-- Canonical complete non-goal dataset `\mathcal{D}^{\mathrm{full}}` enumerating every
admissible non-goal state-action pair via `T.invIdx`. -/
def fullDataset (hSSP : M.IsSSP sg ag) :
    M.UniqueDataset sg dΘ where
  state j := (T.invIdx hSSP j).1.1.1
  action j := (T.invIdx hSSP j).1.1.2
  ne_goal j := (T.invIdx hSSP j).2
  admissible j := (T.invIdx hSSP j).1.2
  pairwise_ne j₁ j₂ heq := by
    have hp : (T.invIdx hSSP j₁).1 = (T.invIdx hSSP j₂).1 := Subtype.ext heq
    have hidx := congrArg (fun p : M.AdmissiblePair ↦ T.ν p) hp
    have hv1 : T.ν (T.invIdx hSSP j₁).1 = Fin.castSucc j₁ := by
      change T.ν (T.ν.symm (Fin.castSucc j₁)) = _
      exact T.ν.apply_symm_apply _
    have hv2 : T.ν (T.invIdx hSSP j₂).1 = Fin.castSucc j₂ := by
      change T.ν (T.ν.symm (Fin.castSucc j₂)) = _
      exact T.ν.apply_symm_apply _
    rw [hv1, hv2] at hidx
    exact Fin.castSucc_injective dΘ hidx

lemma isCompleteDataset_fullDataset (hSSP : M.IsSSP sg ag) :
    M.IsCompleteDataset sg (T.fullDataset hSSP) := by
  intro s hs a ha
  refine ⟨T.idx hs ha, ?_, ?_⟩
  · change (T.invIdx hSSP (T.idx hs ha)).1.1.1 = s
    rw [T.invIdx_idx hSSP hs ha]
  · change (T.invIdx hSSP (T.idx hs ha)).1.1.2 = a
    rw [T.invIdx_idx hSSP hs ha]

end TabularQ

end FiniteMDP

end CompleteDatasets

section Lemma2ProperNoU

private lemma gaussianKernel_eq (η x y : ℝ) :
    gaussianKernel η x y =
      (√(2 * π * η ^ 2))⁻¹ * Real.exp (-(y - x) ^ 2 / (2 * η ^ 2)) := rfl

private lemma continuous_finset_prod_fn {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a t ha ih =>
    have hfn : (fun x ↦ ∏ i ∈ insert a t, f i x) = fun x ↦ f a x * ∏ i ∈ t, f i x :=
      funext fun x ↦ Finset.prod_insert ha
    rw [hfn]
    exact (hf a (Finset.mem_insert_self a t)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_finset_sum_fn {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a t ha ih =>
    have hfn : (fun x ↦ ∑ i ∈ insert a t, f i x) = fun x ↦ f a x + ∑ i ∈ t, f i x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [hfn]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_finsetMax_fn {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ finsetMax s hs (fun i ↦ f i x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact False.elim (Finset.not_nonempty_empty hs)
  | insert a t ha ih =>
    by_cases hne : t.Nonempty
    · have hfun : (fun x ↦ finsetMax (insert a t) hs (fun i ↦ f i x)) =
          fun x ↦ max (f a x) (finsetMax t hne (fun i ↦ f i x)) := by
        funext x
        refine le_antisymm ((finsetMax_le_iff _).2 fun i hi ↦ ?_)
          (max_le (le_finsetMax_iff hs (f := fun i ↦ f i x) (Finset.mem_insert_self a t))
            ((finsetMax_le_iff hne).2 fun i hi ↦
              le_finsetMax_iff hs (f := fun i ↦ f i x) (Finset.mem_insert_of_mem hi)))
        rcases Finset.mem_insert.1 hi with rfl | hit
        · exact le_max_left _ _
        · exact (le_finsetMax_iff hne (f := fun i ↦ f i x) hit).trans (le_max_right _ _)
      rw [hfun]
      exact (hf a (Finset.mem_insert_self a t)).max
        (ih hne fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    · have hte : t = ∅ := Finset.not_nonempty_iff_eq_empty.1 hne
      subst hte
      have hfun : (fun x ↦ finsetMax (insert a ∅) hs (fun i ↦ f i x)) = f a := by
        funext x
        simp [finsetMax_def]
      rw [hfun]
      exact hf a (Finset.mem_insert_self a ∅)

namespace FiniteMDP

variable {S : Type*} {A : Type*} [Fintype S] [Fintype A] {M : FiniteMDP S A}
variable {sg : S} {ag : A} {dΘ : ℕ}

private lemma obsGaussianLikelihood_eq_prod_norm {m : ℕ}
    (Qparam : EuclideanSpace ℝ (Fin dΘ) → S → A → ℝ) (obs : Fin m → S × A × ℝ) (η : ℝ)
    (θ : EuclideanSpace ℝ (Fin dΘ)) :
    M.obsGaussianLikelihood Qparam obs η θ =
      ((√(2 * π * η ^ 2))⁻¹) ^ m *
        Real.exp (-(∑ t : Fin m, ((obs t).2.2 -
          M.bellmanResidual Qparam θ (obs t).1 (obs t).2.1) ^ 2) / (2 * η ^ 2)) := by
  rw [obsGaussianLikelihood_def]
  simp_rw [gaussianKernel_eq]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, ← Real.exp_sum,
    ← Finset.sum_div, ← Finset.sum_neg_distrib]

private lemma sumSq_eq_of_obsGaussianLikelihood_eq {m : ℕ}
    (Qparam : EuclideanSpace ℝ (Fin dΘ) → S → A → ℝ) (obs : Fin m → S × A × ℝ) {η : ℝ}
    (hη : 0 < η) {θ₁ θ₂ : EuclideanSpace ℝ (Fin dΘ)}
    (heq : M.obsGaussianLikelihood Qparam obs η θ₁ =
      M.obsGaussianLikelihood Qparam obs η θ₂) :
    (∑ t : Fin m, ((obs t).2.2 - M.bellmanResidual Qparam θ₁ (obs t).1 (obs t).2.1) ^ 2) =
      ∑ t : Fin m, ((obs t).2.2 - M.bellmanResidual Qparam θ₂ (obs t).1 (obs t).2.1) ^ 2 := by
  rw [obsGaussianLikelihood_eq_prod_norm, obsGaussianLikelihood_eq_prod_norm] at heq
  have hconst_ne : ((√(2 * π * η ^ 2))⁻¹) ^ m ≠ 0 := by positivity
  have hexp := Real.exp_injective (mul_left_cancel₀ hconst_ne heq)
  have hden : 2 * η ^ 2 ≠ 0 := by positivity
  have hneg := congrArg (fun x ↦ -(2 * η ^ 2) * x) hexp
  have hl : -(2 * η ^ 2) * (-(∑ t : Fin m, ((obs t).2.2 -
      M.bellmanResidual Qparam θ₁ (obs t).1 (obs t).2.1) ^ 2) / (2 * η ^ 2)) =
      ∑ t : Fin m, ((obs t).2.2 - M.bellmanResidual Qparam θ₁ (obs t).1 (obs t).2.1) ^ 2 := by
    rw [neg_div, neg_mul_neg, mul_div_cancel₀ _ hden]
  have hr : -(2 * η ^ 2) * (-(∑ t : Fin m, ((obs t).2.2 -
      M.bellmanResidual Qparam θ₂ (obs t).1 (obs t).2.1) ^ 2) / (2 * η ^ 2)) =
      ∑ t : Fin m, ((obs t).2.2 - M.bellmanResidual Qparam θ₂ (obs t).1 (obs t).2.1) ^ 2 := by
    rw [neg_div, neg_mul_neg, mul_div_cancel₀ _ hden]
  exact hl.symm.trans (hneg.trans hr)

namespace TabularQ

variable (T : M.TabularQ sg ag dΘ)

private lemma exists_tieBreakingGreedyPolicy [DecidableEq S] [DecidableEq A]
    (θ u : EuclideanSpace ℝ (Fin dΘ)) :
    ∃ (μθ : S → A) (c₀ : ℝ), 0 < c₀ ∧
      (∀ s : S, μθ s ∈ finsetArgmax (M.admissible s) (T.qVal θ s)) ∧
      (∀ c : ℝ, c ∈ Set.Icc 0 c₀ →
        ∀ s : S, μθ s ∈ finsetArgmax (M.admissible s) (T.qVal (θ + c • u) s)) := by
  classical
  let A_max : S → Finset A := fun s ↦
    (M.admissible s).filter fun a ↦ ∀ b ∈ M.admissible s, T.qVal θ s b ≤ T.qVal θ s a
  have hA_ne : ∀ s : S, (A_max s).Nonempty := fun s ↦ by
    obtain ⟨a, ha⟩ := finsetArgmax_nonempty (M.nonempty_admissible s) (T.qVal θ s)
    exact ⟨a, Finset.mem_filter.2 ⟨ha.1, ha.2⟩⟩
  let μθ : S → A := fun s ↦ (exists_mem_eq_finsetMax (A_max s) (hA_ne s) (T.qVal u s)).choose
  have hμθ_mem : ∀ s : S, μθ s ∈ A_max s := fun s ↦
    (exists_mem_eq_finsetMax (A_max s) (hA_ne s) (T.qVal u s)).choose_spec.1
  have hμθ_u_max : ∀ s : S,
      T.qVal u s (μθ s) = finsetMax (A_max s) (hA_ne s) (T.qVal u s) := fun s ↦
    (exists_mem_eq_finsetMax (A_max s) (hA_ne s) (T.qVal u s)).choose_spec.2
  have hμθ_arg : ∀ s : S, μθ s ∈ finsetArgmax (M.admissible s) (T.qVal θ s) := fun s ↦ by
    have hm := Finset.mem_filter.1 (hμθ_mem s)
    exact ⟨hm.1, hm.2⟩
  let gap : S × A → ℝ := fun p ↦
    if _ : p.2 ∈ M.admissible p.1 ∧ T.qVal θ p.1 p.2 < T.qVal θ p.1 (μθ p.1) then
      (T.qVal θ p.1 (μθ p.1) - T.qVal θ p.1 p.2) / (|T.qVal u p.1 p.2 - T.qVal u p.1 (μθ p.1)| + 1)
    else 1
  have hgap_pos : ∀ p : S × A, 0 < gap p := fun p ↦ by
    dsimp only [gap]
    split_ifs with h
    · have hnum : 0 < T.qVal θ p.1 (μθ p.1) - T.qVal θ p.1 p.2 := sub_pos.2 h.2
      positivity
    · positivity
  rcases isEmpty_or_nonempty (S × A) with hEmp | hNe
  · refine ⟨μθ, 1, zero_lt_one, hμθ_arg, fun c _ s ↦ False.elim ?_⟩
    obtain ⟨a, _⟩ := M.nonempty_admissible s
    exact hEmp.false (s, a)
  · have huniv : (Finset.univ : Finset (S × A)).Nonempty := Finset.univ_nonempty
    let c₀ : ℝ := Finset.univ.inf' huniv gap
    have hc₀_pos : 0 < c₀ := by
      obtain ⟨p, _, hp⟩ := Finset.exists_mem_eq_inf' huniv gap
      dsimp only [c₀]
      rw [hp]
      exact hgap_pos p
    refine ⟨μθ, c₀, hc₀_pos, hμθ_arg, fun c hc s ↦ ?_⟩
    refine ⟨(hμθ_arg s).1, fun a ha ↦ ?_⟩
    rw [T.qVal_add, T.qVal_add, T.qVal_smul, T.qVal_smul]
    have hle_θ : T.qVal θ s a ≤ T.qVal θ s (μθ s) := (hμθ_arg s).2 a ha
    rcases eq_or_lt_of_le hle_θ with heq_θ | hlt_θ
    · have ha_Amax : a ∈ A_max s := Finset.mem_filter.2 ⟨ha, fun b hb ↦ by
        rw [heq_θ]; exact (hμθ_arg s).2 b hb⟩
      have hle_u : T.qVal u s a ≤ T.qVal u s (μθ s) := by
        rw [hμθ_u_max s]
        exact le_finsetMax_iff (hA_ne s) ha_Amax
      exact add_le_add heq_θ.le (mul_le_mul_of_nonneg_left hle_u hc.1)
    · have hc_le_gap : c ≤ gap (s, a) := hc.2.trans (Finset.inf'_le gap (Finset.mem_univ (s, a)))
      have hgap_eq : gap (s, a) = (T.qVal θ s (μθ s) - T.qVal θ s a) /
          (|T.qVal u s a - T.qVal u s (μθ s)| + 1) := by
        dsimp only [gap]
        exact dite_eq_left ⟨ha, hlt_θ⟩
      rw [hgap_eq] at hc_le_gap
      have hden_pos : 0 < |T.qVal u s a - T.qVal u s (μθ s)| + 1 := by positivity
      have hmul : c * (|T.qVal u s a - T.qVal u s (μθ s)| + 1) ≤
          T.qVal θ s (μθ s) - T.qVal θ s a := (le_div_iff₀ hden_pos).1 hc_le_gap
      have hdiff_u : T.qVal u s a - T.qVal u s (μθ s) ≤ |T.qVal u s a - T.qVal u s (μθ s)| + 1 :=
        (le_abs_self _).trans (by linarith)
      have hstep : c * (T.qVal u s a - T.qVal u s (μθ s)) ≤ T.qVal θ s (μθ s) - T.qVal θ s a :=
        (mul_le_mul_of_nonneg_left hdiff_u hc.1).trans hmul
      linarith

/-- **Remark 4 (`lem:propernou` for noisy Gaussian observations)**: if every greedy deterministic
policy induced by `θ` is proper and `obs` is complete on `(S \ {s^g}) ⊗ A`, then shifting
`θ ↦ θ + c • u` leaves `obsGaussianLikelihood` invariant for all `c > 0` iff `u = 0`. -/
theorem obsGaussianLikelihood_complete_invariance_imp_zero [DecidableEq S] [DecidableEq A]
    [MeasurableSpace S] [MeasurableSingletonClass S] (hSSP : M.IsSSP sg ag) {m : ℕ}
    {obs : Fin m → S × A × ℝ} (hcomp : M.IsCompleteObs sg obs)
    {θ u : EuclideanSpace ℝ (Fin dΘ)}
    (hθ_proper : ∀ μ : S → A,
      (∀ s : S, μ s ∈ finsetArgmax (M.admissible s) (T.qVal θ s)) → M.IsProperDetPolicy sg μ)
    {η : ℝ} (hη : 0 < η)
    (hinv : ∀ c : ℝ, 0 < c →
      M.obsGaussianLikelihood T.qVal obs η (θ + c • u) = M.obsGaussianLikelihood T.qVal obs η θ) :
    u = 0 := by
  obtain ⟨μθ, c₀, hc₀_pos, hμθ_arg, hμθ_ray⟩ := T.exists_tieBreakingGreedyPolicy θ u
  have hμθ_prop : M.IsProperDetPolicy sg μθ := hθ_proper μθ hμθ_arg
  let b : Fin m → ℝ := fun t ↦
    T.qVal u (obs t).1 (obs t).2.1 -
      ∑ s' : S, (M.trans (obs t).1 (obs t).2.1 s').toReal * T.qVal u s' (μθ s')
  have hres_aff : ∀ c ∈ Set.Icc 0 c₀, ∀ t : Fin m,
      M.bellmanResidual T.qVal (θ + c • u) (obs t).1 (obs t).2.1 =
        M.bellmanResidual T.qVal θ (obs t).1 (obs t).2.1 + c * b t := by
    intro c hc t
    have hmax_θ : ∀ s' : S, finsetMax (M.admissible s') (M.nonempty_admissible s')
        (T.qVal θ s') = T.qVal θ s' (μθ s') := fun s' ↦
      ((mem_finsetArgmax_iff_eq_finsetMax (M.nonempty_admissible s')).1 (hμθ_arg s')).2.symm
    have hmax_c : ∀ s' : S, finsetMax (M.admissible s') (M.nonempty_admissible s')
        (T.qVal (θ + c • u) s') = T.qVal θ s' (μθ s') + c * T.qVal u s' (μθ s') := fun s' ↦ by
      have hm := ((mem_finsetArgmax_iff_eq_finsetMax (M.nonempty_admissible s')).1
        (hμθ_ray c hc s')).2.symm
      rw [hm, T.qVal_add, T.qVal_smul]
    simp only [M.bellmanResidual_def, T.qVal_add, T.qVal_smul, b]
    simp_rw [hmax_θ, hmax_c]
    have hsum : (∑ s' : S, (M.trans (obs t).1 (obs t).2.1 s').toReal *
          (T.qVal θ s' (μθ s') + c * T.qVal u s' (μθ s'))) =
        (∑ s' : S, (M.trans (obs t).1 (obs t).2.1 s').toReal * T.qVal θ s' (μθ s')) +
          c * (∑ s' : S, (M.trans (obs t).1 (obs t).2.1 s').toReal * T.qVal u s' (μθ s')) := by
      simp_rw [mul_add, Finset.sum_add_distrib, mul_left_comm, ← Finset.mul_sum]
    rw [hsum]
    ring
  let e : Fin m → ℝ := fun t ↦ (obs t).2.2 - M.bellmanResidual T.qVal θ (obs t).1 (obs t).2.1
  have hpoly : ∀ c ∈ Set.Ioc 0 c₀,
      c ^ 2 * (∑ t : Fin m, b t ^ 2) - 2 * c * (∑ t : Fin m, e t * b t) = 0 := by
    intro c hc
    have hss := M.sumSq_eq_of_obsGaussianLikelihood_eq T.qVal obs hη (hinv c hc.1)
    have hstep : ∑ t : Fin m, (e t - c * b t) ^ 2 = ∑ t : Fin m, e t ^ 2 := by
      convert hss using 2 with t
      rw [hres_aff c ⟨hc.1.le, hc.2⟩ t]
      dsimp only [e]
      ring
    have hexpand : ∑ t : Fin m, (e t - c * b t) ^ 2 =
        (∑ t : Fin m, e t ^ 2) - 2 * c * (∑ t : Fin m, e t * b t) +
          c ^ 2 * (∑ t : Fin m, b t ^ 2) := by
      calc ∑ t : Fin m, (e t - c * b t) ^ 2
          = ∑ t : Fin m, (e t ^ 2 - 2 * c * (e t * b t) + c ^ 2 * b t ^ 2) := by
            refine Finset.sum_congr rfl fun t _ ↦ by ring
        _ = (∑ t : Fin m, e t ^ 2) - 2 * c * (∑ t : Fin m, e t * b t) +
              c ^ 2 * (∑ t : Fin m, b t ^ 2) := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
              ← Finset.mul_sum]
    linarith
  have hhalf : c₀ / 2 ∈ Set.Ioc 0 c₀ := ⟨by linarith, by linarith⟩
  have hfull : c₀ ∈ Set.Ioc 0 c₀ := ⟨hc₀_pos, le_rfl⟩
  have h1 := hpoly (c₀ / 2) hhalf
  have h2 := hpoly c₀ hfull
  have hsum_b : ∑ t : Fin m, b t ^ 2 = 0 := by
    have hc₀_ne : c₀ ≠ 0 := hc₀_pos.ne'
    have h1' : (c₀ / 2) * (∑ t : Fin m, b t ^ 2) - 2 * (∑ t : Fin m, e t * b t) = 0 := by
      have hmul : (c₀ / 2) *
          ((c₀ / 2) * (∑ t : Fin m, b t ^ 2) - 2 * (∑ t : Fin m, e t * b t)) = 0 := by
        linarith
      exact (mul_eq_zero.1 hmul).resolve_left (by linarith)
    have h2' : c₀ * (∑ t : Fin m, b t ^ 2) - 2 * (∑ t : Fin m, e t * b t) = 0 := by
      have hmul : c₀ * (c₀ * (∑ t : Fin m, b t ^ 2) - 2 * (∑ t : Fin m, e t * b t)) = 0 := by
        linarith
      exact (mul_eq_zero.1 hmul).resolve_left hc₀_ne
    have hdiff : (c₀ / 2) * (∑ t : Fin m, b t ^ 2) = 0 := by linarith
    exact (mul_eq_zero.1 hdiff).resolve_left (by linarith)
  have hb_zero : ∀ t : Fin m, b t = 0 := fun t ↦ by
    have hsq : b t ^ 2 = 0 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg (b i))).1
      hsum_b t (Finset.mem_univ t)
    exact sq_eq_zero_iff.1 hsq
  have hQ_bell : ∀ s : S, s ≠ sg → ∀ a ∈ M.admissible s,
      T.qVal u s a =
        ∑ s' ∈ Finset.univ.erase sg, (M.trans s a s').toReal * T.qVal u s' (μθ s') := by
    intro s hs a ha
    obtain ⟨t, hts, hta⟩ := hcomp s hs a ha
    have hbt := hb_zero t
    dsimp only [b] at hbt
    rw [hts, hta] at hbt
    have hsub : T.qVal u s a = ∑ s' : S, (M.trans s a s').toReal * T.qVal u s' (μθ s') :=
      sub_eq_zero.1 hbt
    rw [hsub, ← Finset.sum_erase_add (Finset.univ : Finset S)
      (fun s' ↦ (M.trans s a s').toReal * T.qVal u s' (μθ s')) (Finset.mem_univ sg),
      T.qVal_goal, mul_zero, add_zero]
  have hQ_zero := M.unique_zero_of_proper_bellman hSSP hμθ_prop (T.qVal u) hQ_bell
  ext j
  let p := T.invIdx hSSP j
  have hp0 := hQ_zero p.1.1.1 p.2 p.1.1.2 p.1.2
  rw [T.qVal_of_ne u p.2 p.1.2] at hp0
  simpa [p, T.idx_invIdx hSSP j] using hp0

/-- **Lemma 2 (`\label{lem:propernou}`, `sections/theoretical_results.tex:177-186`)**: under
Assumption 1 and tabular parametrisation `Q_θ`, if every greedy deterministic policy induced by
`θ` is proper and `D` is complete (`\mathcal{D}^{\mathrm{full}}`), then
`\hat{L}_\epsilon(\theta + c u \mid \mathcal{D}^{\mathrm{full}}) =`
`\hat{L}_\epsilon(\theta \mid \mathcal{D}^{\mathrm{full}})` for all `c > 0` implies `u = 0`. -/
theorem gaussianApproxLikelihood_complete_invariance_imp_zero [DecidableEq S] [DecidableEq A]
    [MeasurableSpace S] [MeasurableSingletonClass S] (hSSP : M.IsSSP sg ag) {n : ℕ}
    {D : M.UniqueDataset sg n} (hcomp : M.IsCompleteDataset sg D)
    {θ u : EuclideanSpace ℝ (Fin dΘ)}
    (hθ_proper : ∀ μ : S → A,
      (∀ s : S, μ s ∈ finsetArgmax (M.admissible s) (T.qVal θ s)) → M.IsProperDetPolicy sg μ)
    {ε : ℝ} (hε : 0 < ε)
    (hinv : ∀ c : ℝ, 0 < c →
      M.gaussianApproxLikelihood D T.qVal ε (θ + c • u) = M.gaussianApproxLikelihood D T.qVal ε θ) :
    u = 0 :=
  T.obsGaussianLikelihood_complete_invariance_imp_zero hSSP
    ((M.isCompleteObs_obsOfUniqueDataset D).2 hcomp) hθ_proper hε
    fun c hc ↦ by
      rw [M.obsGaussianLikelihood_obsOfUniqueDataset, M.obsGaussianLikelihood_obsOfUniqueDataset]
      exact hinv c hc

end TabularQ

end FiniteMDP

end Lemma2ProperNoU

section Theorem4UnboundedLikelihood

namespace FiniteMDP

namespace TabularQ

variable {S : Type*} {A : Type*} [Fintype S] [Fintype A] {M : FiniteMDP S A}
variable {sg : S} {ag : A} {dΘ : ℕ} (T : M.TabularQ sg ag dΘ)

lemma continuous_obsGaussianLikelihood [DecidableEq S] [DecidableEq A] {m : ℕ}
    (obs : Fin m → S × A × ℝ) (η : ℝ) :
    Continuous (M.obsGaussianLikelihood T.qVal obs η) := by
  change Continuous (fun θ : EuclideanSpace ℝ (Fin dΘ) ↦ M.obsGaussianLikelihood T.qVal obs η θ)
  simp only [obsGaussianLikelihood_def, gaussianKernel_def, gaussianPDFReal]
  refine continuous_finset_prod_fn Finset.univ _ fun t _ ↦ ?_
  have hbell : Continuous (fun θ : EuclideanSpace ℝ (Fin dΘ) ↦
      M.bellmanResidual T.qVal θ (obs t).1 (obs t).2.1) := by
    simp_rw [M.bellmanResidual_def]
    have h1 : Continuous (fun θ ↦ T.qVal θ (obs t).1 (obs t).2.1) := T.continuous_qVal _ _
    have h2 : Continuous (fun θ ↦ ∑ s' : S,
        (M.trans (obs t).1 (obs t).2.1 s').toReal *
          finsetMax (M.admissible s') (M.nonempty_admissible s') (T.qVal θ s')) :=
      continuous_finset_sum_fn Finset.univ _ fun s' _ ↦
        continuous_const.mul (continuous_finsetMax_fn (M.admissible s')
          (M.nonempty_admissible s') (fun a θ ↦ T.qVal θ s' a)
          (fun a _ ↦ T.continuous_qVal s' a))
    exact h1.sub h2
  fun_prop

/-- **Remark 4 (`thm:unboundedlh` (i) for noisy Gaussian observations)**: on the greedy parameter
cone `\mathcal{O}^\phi` of any `u`-maximising policy `\phi`, the Lebesgue integral of
`obsGaussianLikelihood` is `⊤` for every observation sequence `obs` and `η > 0`. -/
theorem obsGaussianLikelihood_improper_integral_eq_top [DecidableEq S] [DecidableEq A]
    [MeasurableSpace S] [MeasurableSingletonClass S] (hSSP : M.IsSSP sg ag) {sr : S}
    (hsr : sr ≠ sg) {μ : S → A} (hμ : M.IsAdmissibleDetPolicy μ)
    (hrec : (M.stateKernel (detPolicy μ)).IsRecurrent sr) {ϕ : S → A}
    (hϕ : ∀ s : S, ϕ s ∈ finsetArgmax (M.admissible s) (T.qVal (T.maxReachVec hSSP sr) s))
    {m : ℕ} (obs : Fin m → S × A × ℝ)
    (hobs_adm : ∀ t : Fin m, (obs t).2.1 ∈ M.admissible (obs t).1) {η : ℝ} (hη : 0 < η) :
    ∫⁻ θ in M.greedyParamSet T.qVal ϕ, ENNReal.ofReal (M.obsGaussianLikelihood T.qVal obs η θ)
      ∂volume = ⊤ := by
  let u : EuclideanSpace ℝ (Fin dΘ) := T.maxReachVec hSSP sr
  let θBar : EuclideanSpace ℝ (Fin dΘ) := WithLp.toLp 2 fun k : Fin dΘ ↦
    if (T.invIdx hSSP k).1.1.2 = ϕ (T.invIdx hSSP k).1.1.1 then (2 : ℝ) else 0
  have hθBar_phi : ∀ {s : S} (hs : s ≠ sg), θBar (T.idx hs (hϕ s).1) = 2 := fun {s} hs ↦ by
    change (if (T.invIdx hSSP (T.idx hs (hϕ s).1)).1.1.2 =
        ϕ (T.invIdx hSSP (T.idx hs (hϕ s).1)).1.1.1 then (2 : ℝ) else 0) = 2
    rw [T.invIdx_idx hSSP hs (hϕ s).1]
    exact ite_eq_left rfl
  have hθBar_other : ∀ {s : S} {a : A} (hs : s ≠ sg) (ha : a ∈ M.admissible s) (hne : a ≠ ϕ s),
      θBar (T.idx hs ha) = 0 := fun {s} {a} hs ha hne ↦ by
    change (if (T.invIdx hSSP (T.idx hs ha)).1.1.2 =
        ϕ (T.invIdx hSSP (T.idx hs ha)).1.1.1 then (2 : ℝ) else 0) = 0
    rw [T.invIdx_idx hSSP hs ha]
    exact ite_eq_right hne
  let B : ℕ → Set (EuclideanSpace ℝ (Fin dΘ)) := fun j ↦
    (@WithLp.ofLp 2 (Fin dΘ → ℝ)) ⁻¹'
      Set.Icc (fun k ↦ θBar k + 2 * (j : ℝ) * u k - 1) (fun k ↦ θBar k + 2 * (j : ℝ) * u k)
  have hB_meas : ∀ j : ℕ, MeasurableSet (B j) := fun j ↦
    measurableSet_Icc.preimage (PiLp.continuous_ofLp 2 _).measurable
  have hB_sub : ∀ j : ℕ, B j ⊆ M.greedyParamSet T.qVal ϕ := by
    intro j θ hθ s
    refine ⟨(hϕ s).1, fun a ha ↦ ?_⟩
    by_cases hs : s = sg
    · subst hs; simp
    · by_cases hEq : a = ϕ s
      · subst hEq; exact le_rfl
      · let k₁ : Fin dΘ := T.idx hs (hϕ s).1
        let k₂ : Fin dΘ := T.idx hs ha
        have hk₁ : θBar k₁ + 2 * (j : ℝ) * u k₁ - 1 ≤ θ k₁ := hθ.1 k₁
        have hk₂ : θ k₂ ≤ θBar k₂ + 2 * (j : ℝ) * u k₂ := hθ.2 k₂
        rw [hθBar_phi hs] at hk₁
        rw [hθBar_other hs ha hEq] at hk₂
        have hu_le : u k₂ ≤ u k₁ := by
          have harg := (hϕ s).2 a ha
          rwa [T.qVal_of_ne u hs ha, T.qVal_of_ne u hs (hϕ s).1] at harg
        have hj_nn : 0 ≤ 2 * (j : ℝ) := by positivity
        have hmul : 2 * (j : ℝ) * u k₂ ≤ 2 * (j : ℝ) * u k₁ := mul_le_mul_of_nonneg_left hu_le hj_nn
        rw [T.qVal_of_ne θ hs ha, T.qVal_of_ne θ hs (hϕ s).1]
        linarith
  have hu_sr : u (T.idx hsr (hϕ sr).1) = 1 := by
    have hmax1 := T.finsetMax_qVal_maxReachVec_recurrent hSSP hsr hμ
      ((M.isRecurrent_iff_saHitProb_eq_one μ sr).1 hrec)
    have hphi_eq := ((mem_finsetArgmax_iff_eq_finsetMax (M.nonempty_admissible sr)).1 (hϕ sr)).2
    rw [← T.qVal_of_ne u hsr (hϕ sr).1]
    exact hphi_eq.trans hmax1
  have hB_disj : Pairwise (Function.onFun Disjoint B) := by
    intro j₁ j₂ hne
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro θ hθ₁ hθ₂
    let k_sr : Fin dΘ := T.idx hsr (hϕ sr).1
    have hi₁ : θ k_sr ≤ θBar k_sr + 2 * (j₁ : ℝ) * u k_sr := hθ₁.2 k_sr
    have hi₂ : θBar k_sr + 2 * (j₂ : ℝ) * u k_sr - 1 ≤ θ k_sr := hθ₂.1 k_sr
    have hj₁ : θBar k_sr + 2 * (j₁ : ℝ) * u k_sr - 1 ≤ θ k_sr := hθ₁.1 k_sr
    have hj₂ : θ k_sr ≤ θBar k_sr + 2 * (j₂ : ℝ) * u k_sr := hθ₂.2 k_sr
    rw [hu_sr, mul_one] at hi₁ hi₂ hj₁ hj₂
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have hj_le : (j₁ : ℝ) + 1 ≤ (j₂ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      linarith
    · have hj_le : (j₂ : ℝ) + 1 ≤ (j₁ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      linarith
  have hB_vol : ∀ j : ℕ, (volume : Measure (EuclideanSpace ℝ (Fin dΘ))) (B j) = 1 := fun j ↦ by
    have hpre := (PiLp.volume_preserving_ofLp (Fin dΘ)).measure_preimage
      (measurableSet_Icc (a := fun k ↦ θBar k + 2 * (j : ℝ) * u k - 1)
        (b := fun k ↦ θBar k + 2 * (j : ℝ) * u k)).nullMeasurableSet
    dsimp only [B]
    rw [hpre, Real.volume_Icc_pi]
    simp
  have hB0_compact : IsCompact (B 0) := by
    let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin dΘ ↦ ℝ)).symm
    have hB0_img : B 0 =
        e '' Set.pi Set.univ (fun k : Fin dΘ ↦ Set.Icc (θBar k - 1) (θBar k)) := by
      ext θ
      simp only [B, Set.mem_preimage, Set.mem_Icc, Set.mem_image, Set.mem_univ_pi]
      constructor
      · intro hθ
        refine ⟨θ.ofLp, fun k ↦ ⟨?_, ?_⟩, rfl⟩
        · have hz : 2 * ((0 : ℕ) : ℝ) * u k = 0 := by simp
          have h1 : θBar k + 2 * ((0 : ℕ) : ℝ) * u k - 1 ≤ θ k := hθ.1 k
          linarith
        · have hz : 2 * ((0 : ℕ) : ℝ) * u k = 0 := by simp
          have h2 : θ k ≤ θBar k + 2 * ((0 : ℕ) : ℝ) * u k := hθ.2 k
          linarith
      · rintro ⟨x, hx, rfl⟩
        refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
        · have hz : 2 * ((0 : ℕ) : ℝ) * u k = 0 := by simp
          have h1 : θBar k - 1 ≤ x k := (hx k).1
          change θBar k + 2 * ((0 : ℕ) : ℝ) * u k - 1 ≤ x k
          linarith
        · have hz : 2 * ((0 : ℕ) : ℝ) * u k = 0 := by simp
          have h2 : x k ≤ θBar k := (hx k).2
          change x k ≤ θBar k + 2 * ((0 : ℕ) : ℝ) * u k
          linarith
    rw [hB0_img]
    exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image e.continuous
  have hB0_ne : (B 0).Nonempty := ⟨θBar, fun k ↦ by simp, fun k ↦ by simp⟩
  let L : EuclideanSpace ℝ (Fin dΘ) → ℝ := M.obsGaussianLikelihood T.qVal obs η
  obtain ⟨θ₀, _, hθ₀_min⟩ := hB0_compact.exists_isMinOn hB0_ne
    (T.continuous_obsGaussianLikelihood obs η).continuousOn
  have hL_pos : 0 < L θ₀ := by
    dsimp only [L]
    rw [obsGaussianLikelihood_def]
    exact Finset.prod_pos fun _ _ ↦ gaussianKernel_pos hη.ne' _ _
  have hL_ge : ∀ j : ℕ, ∀ θ ∈ B j, L θ₀ ≤ L θ := fun j θ hθ ↦ by
    let θ' : EuclideanSpace ℝ (Fin dΘ) := θ - (2 * (j : ℝ)) • u
    have hθ'_mem : θ' ∈ B 0 := by
      refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
      · have hz : 2 * ((0 : ℕ) : ℝ) * u k = 0 := by simp
        have h1 := hθ.1 k
        change θBar k + 2 * ((0 : ℕ) : ℝ) * u k - 1 ≤ θ k - 2 * (j : ℝ) * u k
        linarith
      · have hz : 2 * ((0 : ℕ) : ℝ) * u k = 0 := by simp
        have h2 := hθ.2 k
        change θ k - 2 * (j : ℝ) * u k ≤ θBar k + 2 * ((0 : ℕ) : ℝ) * u k
        linarith
    have hθ_eq : θ = θ' + (2 * (j : ℝ)) • u := by simp [θ']
    have hθ'_cone : θ' ∈ T.uGreedyCone hSSP sr :=
      T.greedyParamSet_qVal_subset_uGreedyCone hSSP sr hϕ (hB_sub 0 hθ'_mem)
    have hinv : L θ = L θ' := by
      rw [hθ_eq]
      exact T.obsGaussianLikelihood_add_smul_maxReachVec_of_uGreedyCone hSSP hsr hμ
        ((M.isRecurrent_iff_saHitProb_eq_one μ sr).1 hrec) hθ'_cone (by positivity) obs hobs_adm η
    rw [hinv]
    exact hθ₀_min hθ'_mem
  have htop : (⊤ : ℝ≥0∞) ≤
      ∫⁻ θ in M.greedyParamSet T.qVal ϕ, ENNReal.ofReal (L θ) ∂volume := by
    calc (⊤ : ℝ≥0∞)
        = ∑' j : ℕ, ENNReal.ofReal (L θ₀) :=
          (ENNReal.tsum_const_eq_top_of_ne_zero (ENNReal.ofReal_pos.2 hL_pos).ne').symm
      _ = ∑' j : ℕ, ∫⁻ _ in B j, ENNReal.ofReal (L θ₀) ∂volume := by
          refine tsum_congr fun j ↦ ?_
          rw [setLIntegral_const, hB_vol j, mul_one]
      _ ≤ ∑' j : ℕ, ∫⁻ θ in B j, ENNReal.ofReal (L θ) ∂volume := by
          refine tsum_le_tsum fun j ↦ setLIntegral_mono' (hB_meas j) fun θ hθ ↦ ?_
          exact ENNReal.ofReal_le_ofReal (hL_ge j θ hθ)
      _ = ∫⁻ θ in (⋃ j : ℕ, B j), ENNReal.ofReal (L θ) ∂volume :=
          (lintegral_iUnion hB_meas hB_disj _).symm
      _ ≤ ∫⁻ θ in M.greedyParamSet T.qVal ϕ, ENNReal.ofReal (L θ) ∂volume :=
          lintegral_mono_set (Set.iUnion_subset hB_sub)
  exact top_le_iff.1 htop

/-- **Theorem 4(i) (`\label{thm:unboundedlh}`, `sections/theoretical_results.tex:194-197`)**:
on the greedy cone `\mathcal{O}^\phi` of any `u`-maximising policy `\phi`, the Gaussian-kernel
approximate likelihood has infinite Lebesgue integral for every dataset `D` and `ε > 0`. -/
theorem gaussianApproxLikelihood_improper_integral_eq_top [DecidableEq S] [DecidableEq A]
    [MeasurableSpace S] [MeasurableSingletonClass S] (hSSP : M.IsSSP sg ag) {sr : S}
    (hsr : sr ≠ sg) {μ : S → A} (hμ : M.IsAdmissibleDetPolicy μ)
    (hrec : (M.stateKernel (detPolicy μ)).IsRecurrent sr) {ϕ : S → A}
    (hϕ : ∀ s : S, ϕ s ∈ finsetArgmax (M.admissible s) (T.qVal (T.maxReachVec hSSP sr) s))
    {n : ℕ} (D : M.UniqueDataset sg n) {ε : ℝ} (hε : 0 < ε) :
    ∫⁻ θ in M.greedyParamSet T.qVal ϕ, ENNReal.ofReal (M.gaussianApproxLikelihood D T.qVal ε θ)
      ∂volume = ⊤ :=
  T.obsGaussianLikelihood_improper_integral_eq_top hSSP hsr hμ hrec hϕ (M.obsOfUniqueDataset D)
    D.admissible hε

/-- Square linearized Bellman-residual matrix `B_μ ∈ ℝ^{dΘ × dΘ}` (`appendix.tex:558`) for a
deterministic stationary policy `μ`. -/
def properPolicyMatrix [DecidableEq S] (hSSP : M.IsSSP sg ag) {μ : S → A}
    (hμ : M.IsAdmissibleDetPolicy μ) : Matrix (Fin dΘ) (Fin dΘ) ℝ :=
  Matrix.of fun j k ↦
    (if k = j then (1 : ℝ) else 0) -
      ∑ s' ∈ Finset.univ.erase sg,
        if hs' : s' ≠ sg then
          if k = T.idx hs' (hμ s') then
            (M.trans (T.invIdx hSSP j).1.1.1 (T.invIdx hSSP j).1.1.2 s').toReal
          else 0
        else 0

private lemma properPolicyMatrix_mulVec_apply [DecidableEq S] [DecidableEq A]
    (hSSP : M.IsSSP sg ag) {μ : S → A} (hμ : M.IsAdmissibleDetPolicy μ) (α : Fin dΘ → ℝ)
    (j : Fin dΘ) :
    ((T.properPolicyMatrix hSSP hμ) *ᵥ α) j =
      α j - ∑ s' ∈ Finset.univ.erase sg,
        (M.trans (T.invIdx hSSP j).1.1.1 (T.invIdx hSSP j).1.1.2 s').toReal *
          T.qVal (WithLp.toLp 2 α) s' (μ s') := by
  classical
  simp only [Matrix.mulVec, dotProduct, properPolicyMatrix, Matrix.of_apply, sub_mul,
    Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_eq_single j (fun k _ hk ↦ by simp [hk]) (fun h ↦ absurd (Finset.mem_univ j) h)]
    simp
  · simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s' hs' ↦ ?_
    have hs'_ne : s' ≠ sg := (Finset.mem_erase.1 hs').1
    have hite : ∀ k : Fin dΘ,
        (if h : s' ≠ sg then
            if k = T.idx h (hμ s') then
              (M.trans (T.invIdx hSSP j).1.1.1 (T.invIdx hSSP j).1.1.2 s').toReal
            else 0
          else 0) * α k =
          if k = T.idx hs'_ne (hμ s') then
            (M.trans (T.invIdx hSSP j).1.1.1 (T.invIdx hSSP j).1.1.2 s').toReal * α k
          else 0 := fun k ↦ by
      rw [dite_eq_left hs'_ne]
      split_ifs <;> simp
    simp_rw [hite]
    rw [Finset.sum_eq_single (T.idx hs'_ne (hμ s')) (fun k _ hk ↦ by simp [hk])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp [T.qVal_of_ne (WithLp.toLp 2 α) hs'_ne (hμ s')]

private lemma properPolicyMatrix_toEuclideanLin_eq [DecidableEq S] [DecidableEq A]
    (hSSP : M.IsSSP sg ag) {μ : S → A} (hμ : M.IsAdmissibleDetPolicy μ)
    {θ : EuclideanSpace ℝ (Fin dΘ)} (hθ : θ ∈ M.greedyParamSet T.qVal μ) (j : Fin dΘ) :
    ((T.properPolicyMatrix hSSP hμ).toEuclideanLin θ) j =
      M.bellmanResidual T.qVal θ (T.invIdx hSSP j).1.1.1 (T.invIdx hSSP j).1.1.2 := by
  change ((T.properPolicyMatrix hSSP hμ) *ᵥ θ.ofLp) j = _
  rw [T.properPolicyMatrix_mulVec_apply hSSP hμ θ.ofLp j, M.bellmanResidual_def]
  rw [T.qVal_of_ne θ (T.invIdx hSSP j).2 (T.invIdx hSSP j).1.2, T.idx_invIdx hSSP j]
  change θ j - ∑ s' ∈ Finset.univ.erase sg,
      (M.trans (T.invIdx hSSP j).1.1.1 (T.invIdx hSSP j).1.1.2 s').toReal *
        T.qVal θ s' (μ s') =
    θ j - ∑ s' : S,
      (M.trans (T.invIdx hSSP j).1.1.1 (T.invIdx hSSP j).1.1.2 s').toReal *
        finsetMax (M.admissible s') (M.nonempty_admissible s') (T.qVal θ s')
  congr 1
  rw [← Finset.sum_erase_add (Finset.univ : Finset S)
    (fun s' ↦ (M.trans (T.invIdx hSSP j).1.1.1 (T.invIdx hSSP j).1.1.2 s').toReal *
      finsetMax (M.admissible s') (M.nonempty_admissible s') (T.qVal θ s'))
    (Finset.mem_univ sg)]
  have hgoal_max : finsetMax (M.admissible sg) (M.nonempty_admissible sg) (T.qVal θ sg) = 0 := by
    refine le_antisymm ((finsetMax_le_iff _).2 fun _ _ ↦ by simp) ?_
    obtain ⟨a₀, ha₀⟩ := M.nonempty_admissible sg
    simpa using le_finsetMax_iff (M.nonempty_admissible sg) (f := T.qVal θ sg) ha₀
  rw [hgoal_max, mul_zero, add_zero]
  refine Finset.sum_congr rfl fun s' _ ↦ ?_
  congr 1
  exact ((mem_finsetArgmax_iff_eq_finsetMax (M.nonempty_admissible s')).1 (hθ s')).2

private lemma injective_mulVec_properPolicyMatrix [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] (hSSP : M.IsSSP sg ag) {μ : S → A}
    (hμ : M.IsProperDetPolicy sg μ) :
    Function.Injective (T.properPolicyMatrix hSSP hμ.1).mulVec := by
  classical
  have hμ_adm : M.IsAdmissibleDetPolicy μ := hμ.1
  change Function.Injective (T.properPolicyMatrix hSSP hμ_adm).mulVecLin
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro α hα
  let θ : EuclideanSpace ℝ (Fin dΘ) := WithLp.toLp 2 α
  have hbell : ∀ s : S, s ≠ sg → ∀ a ∈ M.admissible s,
      T.qVal θ s a =
        ∑ s' ∈ Finset.univ.erase sg, (M.trans s a s').toReal * T.qVal θ s' (μ s') := by
    intro s hs a ha
    let j : Fin dΘ := T.idx hs ha
    have hj := congrFun hα j
    change ((T.properPolicyMatrix hSSP hμ_adm) *ᵥ α) j = 0 at hj
    rw [T.properPolicyMatrix_mulVec_apply hSSP hμ_adm α j] at hj
    have hinv_j : (T.invIdx hSSP j).1 = ⟨(s, a), ha⟩ := T.invIdx_idx hSSP hs ha
    have hsa : (T.invIdx hSSP j).1.1.1 = s ∧ (T.invIdx hSSP j).1.1.2 = a :=
      ⟨congrArg (fun p : M.AdmissiblePair ↦ p.1.1) hinv_j,
        congrArg (fun p : M.AdmissiblePair ↦ p.1.2) hinv_j⟩
    rw [hsa.1, hsa.2] at hj
    have hq_eq : T.qVal θ s a = α j := T.qVal_of_ne θ hs ha
    linarith
  have hzero := M.unique_zero_of_proper_bellman hSSP hμ (T.qVal θ) hbell
  ext j
  let p := T.invIdx hSSP j
  have hp0 := hzero p.1.1.1 p.2 p.1.1.2 p.1.2
  rw [T.qVal_of_ne θ p.2 p.1.2] at hp0
  simpa [p, T.idx_invIdx hSSP j] using hp0

/-- **Remark 4 (`thm:unboundedlh` (ii) for noisy Gaussian observations)**: on the greedy parameter
cone `\mathcal{O}^\mu` of any proper deterministic stationary policy `\mu`, the Lebesgue integral of
`obsGaussianLikelihood` over a complete observation sequence `obs` is finite (`< ⊤`). -/
theorem obsGaussianLikelihood_proper_integral_lt_top [DecidableEq S] [DecidableEq A]
    [MeasurableSpace S] [MeasurableSingletonClass S] (hSSP : M.IsSSP sg ag) {μ : S → A}
    (hμ : M.IsProperDetPolicy sg μ) {m : ℕ} (obs : Fin m → S × A × ℝ)
    (hcomp : M.IsCompleteObs sg obs) {η : ℝ} (hη : 0 < η) :
    ∫⁻ θ in M.greedyParamSet T.qVal μ, ENNReal.ofReal (M.obsGaussianLikelihood T.qVal obs η θ)
      ∂volume < ⊤ := by
  classical
  have hcomp_idx : ∀ j : Fin dΘ, ∃ t : Fin m,
      (obs t).1 = (T.invIdx hSSP j).1.1.1 ∧ (obs t).2.1 = (T.invIdx hSSP j).1.1.2 := fun j ↦
    hcomp _ (T.invIdx hSSP j).2 _ (T.invIdx hSSP j).1.2
  choose τ hτ using hcomp_idx
  have hτ_inj : Function.Injective τ := by
    intro j₁ j₂ heq
    have h1 : (T.invIdx hSSP j₁).1.1.1 = (T.invIdx hSSP j₂).1.1.1 := by
      rw [← (hτ j₁).1, ← (hτ j₂).1, heq]
    have h2 : (T.invIdx hSSP j₁).1.1.2 = (T.invIdx hSSP j₂).1.1.2 := by
      rw [← (hτ j₁).2, ← (hτ j₂).2, heq]
    have hp : (T.invIdx hSSP j₁).1 = (T.invIdx hSSP j₂).1 := Subtype.ext (Prod.ext h1 h2)
    have hidx := congrArg (fun p : M.AdmissiblePair ↦ T.ν p) hp
    have hv1 : T.ν (T.invIdx hSSP j₁).1 = Fin.castSucc j₁ := by
      change T.ν (T.ν.symm (Fin.castSucc j₁)) = _
      exact T.ν.apply_symm_apply _
    have hv2 : T.ν (T.invIdx hSSP j₂).1 = Fin.castSucc j₂ := by
      change T.ν (T.ν.symm (Fin.castSucc j₂)) = _
      exact T.ν.apply_symm_apply _
    rw [hv1, hv2] at hidx
    exact Fin.castSucc_injective dΘ hidx
  let B : Matrix (Fin dΘ) (Fin dΘ) ℝ := T.properPolicyMatrix hSSP hμ.1
  let gramMat : Matrix (Fin dΘ) (Fin dΘ) ℝ := Bᵀ * B
  have hB_inj : Function.Injective B.mulVec := T.injective_mulVec_properPolicyMatrix hSSP hμ
  have hB_tr : Bᴴ = Bᵀ := by
    ext i j
    simp [Matrix.conjTranspose]
  have hA_pos : gramMat.PosDef := by
    simpa [gramMat, hB_tr] using Matrix.PosDef.conjTranspose_mul_self B hB_inj
  have hA_unit : IsUnit gramMat.det := IsUnit.mk0 gramMat.det (hA_pos.det_pos).ne'
  let Scov : Matrix (Fin dΘ) (Fin dΘ) ℝ := η ^ 2 • gramMat⁻¹
  have hScov_pos : Scov.PosDef := hA_pos.inv.smul (pow_pos hη 2)
  have hScov_inv : Scov⁻¹ = (η ^ 2)⁻¹ • gramMat := by
    refine Matrix.inv_eq_right_inv ?_
    dsimp only [Scov]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      mul_inv_cancel₀ (pow_ne_zero 2 hη.ne'), one_smul, Matrix.nonsing_inv_mul gramMat hA_unit]
  let rVec : EuclideanSpace ℝ (Fin dΘ) := WithLp.toLp 2 fun j : Fin dΘ ↦ (obs (τ j)).2.2
  let θ₀ : EuclideanSpace ℝ (Fin dΘ) := (gramMat⁻¹ * Bᵀ).toEuclideanLin rVec
  have horth : Bᵀ *ᵥ ((B.toEuclideanLin θ₀).ofLp - rVec.ofLp) = 0 := by
    change Bᵀ *ᵥ ((B *ᵥ ((gramMat⁻¹ * Bᵀ) *ᵥ rVec.ofLp)) - rVec.ofLp) = 0
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc]
    have hassoc : (Bᵀ * B) * gramMat⁻¹ * Bᵀ = (gramMat * gramMat⁻¹) * Bᵀ := rfl
    rw [hassoc, Matrix.mul_nonsing_inv gramMat hA_unit, Matrix.one_mul, sub_self]
  let C_extra : ℝ := ((√(2 * π * η ^ 2))⁻¹) ^ (m - dΘ)
  let C_gauss : ℝ := ((√(2 * π * η ^ 2))⁻¹) ^ dΘ /
    ((2 * π) ^ (-(dΘ : ℝ) / 2) * Scov.det ^ (-(1 : ℝ) / 2))
  let C : ℝ := C_extra * C_gauss
  have hCgauss_pos : 0 < C_gauss := by
    have hdet : 0 < Scov.det := hScov_pos.det_pos
    dsimp only [C_gauss]
    positivity
  have hC_pos : 0 < C := by
    dsimp only [C, C_extra]
    exact mul_pos (by positivity) hCgauss_pos
  have hker_le : ∀ x y : ℝ, gaussianKernel η x y ≤ (√(2 * π * η ^ 2))⁻¹ := fun x y ↦ by
    rw [gaussianKernel_eq]
    have hsqrt_nn : 0 ≤ (√(2 * π * η ^ 2))⁻¹ := by positivity
    have hexp_le : Real.exp (-(y - x) ^ 2 / (2 * η ^ 2)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have hden : 0 ≤ 2 * η ^ 2 := by positivity
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) hden
    simpa using mul_le_of_le_one_right hsqrt_nn hexp_le
  have hbound : ∀ θ ∈ M.greedyParamSet T.qVal μ,
      M.obsGaussianLikelihood T.qVal obs η θ ≤ C * multivariateGaussianPDFReal θ₀ Scov θ := by
    intro θ hθ
    let S_img : Finset (Fin m) := Finset.univ.image τ
    have hS_card : S_img.card = dΘ := by
      rw [Finset.card_image_of_injective Finset.univ hτ_inj, Finset.card_fin]
    have hsplit : M.obsGaussianLikelihood T.qVal obs η θ =
        (∏ t ∈ S_img, gaussianKernel η (M.bellmanResidual T.qVal θ (obs t).1 (obs t).2.1)
          (obs t).2.2) *
          (∏ t ∈ Finset.univ \ S_img, gaussianKernel η
            (M.bellmanResidual T.qVal θ (obs t).1 (obs t).2.1) (obs t).2.2) := by
      rw [obsGaussianLikelihood_def,
        ← Finset.prod_sdiff (Finset.subset_univ S_img), mul_comm]
    have hrest_le : (∏ t ∈ Finset.univ \ S_img, gaussianKernel η
        (M.bellmanResidual T.qVal θ (obs t).1 (obs t).2.1) (obs t).2.2) ≤ C_extra := by
      have hcard_rest : (Finset.univ \ S_img).card = m - dΘ := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.2 (Finset.subset_univ S_img),
          Finset.card_fin, hS_card]
      calc (∏ t ∈ Finset.univ \ S_img, gaussianKernel η
            (M.bellmanResidual T.qVal θ (obs t).1 (obs t).2.1) (obs t).2.2)
          ≤ ∏ _ ∈ Finset.univ \ S_img, (√(2 * π * η ^ 2))⁻¹ :=
            Finset.prod_le_prod₀ (fun _ _ ↦ gaussianKernel_nonneg _ _ _) fun _ _ ↦ hker_le _ _
        _ = C_extra := by rw [Finset.prod_const, hcard_rest]
    have hmain_eq : (∏ t ∈ S_img, gaussianKernel η
        (M.bellmanResidual T.qVal θ (obs t).1 (obs t).2.1) (obs t).2.2) =
        ((√(2 * π * η ^ 2))⁻¹) ^ dΘ *
          Real.exp (-(∑ j : Fin dΘ, ((obs (τ j)).2.2 - (B.toEuclideanLin θ) j) ^ 2) /
            (2 * η ^ 2)) := by
      have himg : (∏ t ∈ S_img, gaussianKernel η
          (M.bellmanResidual T.qVal θ (obs t).1 (obs t).2.1) (obs t).2.2) =
          ∏ j : Fin dΘ, gaussianKernel η
            (M.bellmanResidual T.qVal θ (obs (τ j)).1 (obs (τ j)).2.1) (obs (τ j)).2.2 :=
        Finset.prod_image fun x _ y _ hxy ↦ hτ_inj hxy
      rw [himg]
      have hterm : ∀ j : Fin dΘ,
          gaussianKernel η (M.bellmanResidual T.qVal θ (obs (τ j)).1 (obs (τ j)).2.1)
            (obs (τ j)).2.2 =
            (√(2 * π * η ^ 2))⁻¹ *
              Real.exp (-((obs (τ j)).2.2 - (B.toEuclideanLin θ) j) ^ 2 / (2 * η ^ 2)) := by
        intro j
        rw [gaussianKernel_eq, (hτ j).1, (hτ j).2,
          T.properPolicyMatrix_toEuclideanLin_eq hSSP hμ.1 hθ j]
      simp_rw [hterm]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, ← Real.exp_sum,
        ← Finset.sum_div, ← Finset.sum_neg_distrib]
    have hsq_ge : ⟪θ - θ₀, Scov⁻¹.toEuclideanLin (θ - θ₀)⟫ * η ^ 2 ≤
        ∑ j : Fin dΘ, ((obs (τ j)).2.2 - (B.toEuclideanLin θ) j) ^ 2 := by
      let w : EuclideanSpace ℝ (Fin dΘ) := B.toEuclideanLin (θ - θ₀)
      let v : EuclideanSpace ℝ (Fin dΘ) := B.toEuclideanLin θ₀ - rVec
      have horth_wv : ⟪w, v⟫ = 0 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
        have hw_lp : w.ofLp = B *ᵥ (θ - θ₀).ofLp := by
          change (B.toEuclideanLin (θ - θ₀)).ofLp = B *ᵥ (θ - θ₀).ofLp
          rw [Matrix.ofLp_toLpLin, Matrix.toLin'_apply]
        have hv_lp : v.ofLp = (B.toEuclideanLin θ₀).ofLp - rVec.ofLp := rfl
        rw [hw_lp, Matrix.dotProduct_mulVec]
        nth_rw 1 [← Matrix.transpose_transpose B]
        rw [Matrix.vecMul_transpose, hv_lp, horth, zero_dotProduct]
      have hw_sq : ⟪w, w⟫ = ⟪θ - θ₀, Scov⁻¹.toEuclideanLin (θ - θ₀)⟫ * η ^ 2 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, hScov_inv,
          EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
        have hw_lp : w.ofLp = B *ᵥ (θ - θ₀).ofLp := by
          change (B.toEuclideanLin (θ - θ₀)).ofLp = B *ᵥ (θ - θ₀).ofLp
          rw [Matrix.ofLp_toLpLin, Matrix.toLin'_apply]
        have hs_lp : (((η ^ 2)⁻¹ • gramMat).toEuclideanLin (θ - θ₀)).ofLp =
            (η ^ 2)⁻¹ • (gramMat *ᵥ (θ - θ₀).ofLp) := by
          rw [Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.smul_mulVec]
        rw [hw_lp, hs_lp, smul_dotProduct, smul_eq_mul]
        have hdp_B : B *ᵥ (θ - θ₀).ofLp ⬝ᵥ B *ᵥ (θ - θ₀).ofLp =
            (gramMat *ᵥ (θ - θ₀).ofLp) ⬝ᵥ (θ - θ₀).ofLp := by
          let bx := B *ᵥ (θ - θ₀).ofLp
          change bx ⬝ᵥ (B *ᵥ (θ - θ₀).ofLp) = _
          rw [Matrix.dotProduct_mulVec]
          nth_rw 1 [← Matrix.transpose_transpose B]
          rw [Matrix.vecMul_transpose]
          dsimp only [bx]
          rw [Matrix.mulVec_mulVec]
        rw [hdp_B]
        have hne : η ^ 2 ≠ 0 := pow_ne_zero 2 hη.ne'
        field_simp [hne]
      have hsum_eq : ∑ j : Fin dΘ, ((obs (τ j)).2.2 - (B.toEuclideanLin θ) j) ^ 2 =
          ⟪w + v, w + v⟫ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hcomp_eq : (w + v).ofLp j = (B.toEuclideanLin θ) j - (obs (τ j)).2.2 := by
          change (B.toEuclideanLin (θ - θ₀) + (B.toEuclideanLin θ₀ - rVec)).ofLp j =
            (B.toEuclideanLin θ) j - rVec j
          rw [map_sub, sub_add_sub_cancel]
          rfl
        rw [hcomp_eq]
        ring
      have hvw : ⟪v, w⟫ = 0 := by rw [real_inner_comm, horth_wv]
      have hinner_add : ⟪w + v, w + v⟫ = ⟪w, w⟫ + ⟪v, v⟫ := by
        rw [inner_add_left, inner_add_right, inner_add_right, horth_wv, hvw, add_zero, zero_add]
      have hv_nn : 0 ≤ ⟪v, v⟫ := real_inner_self_nonneg
      linarith [hsum_eq, hinner_add, hw_sq, hv_nn]
    have hexp_le : Real.exp (-(∑ j : Fin dΘ, ((obs (τ j)).2.2 - (B.toEuclideanLin θ) j) ^ 2) /
          (2 * η ^ 2)) ≤
        Real.exp (-⟪θ - θ₀, Scov⁻¹.toEuclideanLin (θ - θ₀)⟫ / 2) := by
      rw [Real.exp_le_exp]
      have hden : (0 : ℝ) < 2 * η ^ 2 := by positivity
      have hdiv : ⟪θ - θ₀, Scov⁻¹.toEuclideanLin (θ - θ₀)⟫ * η ^ 2 / (2 * η ^ 2) ≤
          (∑ j : Fin dΘ, ((obs (τ j)).2.2 - (B.toEuclideanLin θ) j) ^ 2) / (2 * η ^ 2) :=
        div_le_div_of_nonneg_right hsq_ge hden.le
      have hcancel : ⟪θ - θ₀, Scov⁻¹.toEuclideanLin (θ - θ₀)⟫ * η ^ 2 / (2 * η ^ 2) =
          ⟪θ - θ₀, Scov⁻¹.toEuclideanLin (θ - θ₀)⟫ / 2 := by
        have hne : η ^ 2 ≠ 0 := pow_ne_zero 2 hη.ne'
        field_simp [hne]
      rw [hcancel] at hdiv
      have hneg := neg_le_neg hdiv
      rwa [← neg_div, ← neg_div] at hneg
    have hmain_le : (∏ t ∈ S_img, gaussianKernel η
        (M.bellmanResidual T.qVal θ (obs t).1 (obs t).2.1) (obs t).2.2) ≤
        C_gauss * multivariateGaussianPDFReal θ₀ Scov θ := by
      rw [hmain_eq, multivariateGaussianPDFReal_def, Fintype.card_fin]
      have hcoeff_pos : 0 < (2 * π) ^ (-(dΘ : ℝ) / 2) * Scov.det ^ (-(1 : ℝ) / 2) := by
        have hdet := hScov_pos.det_pos
        positivity
      have hCgauss_eq : C_gauss * ((2 * π) ^ (-(dΘ : ℝ) / 2) * Scov.det ^ (-(1 : ℝ) / 2)) =
          ((√(2 * π * η ^ 2))⁻¹) ^ dΘ := by
        dsimp only [C_gauss]
        exact div_mul_cancel₀ _ hcoeff_pos.ne'
      calc ((√(2 * π * η ^ 2))⁻¹) ^ dΘ *
            Real.exp (-(∑ j : Fin dΘ, ((obs (τ j)).2.2 - (B.toEuclideanLin θ) j) ^ 2) /
              (2 * η ^ 2))
          ≤ ((√(2 * π * η ^ 2))⁻¹) ^ dΘ *
              Real.exp (-⟪θ - θ₀, Scov⁻¹.toEuclideanLin (θ - θ₀)⟫ / 2) :=
            mul_le_mul_of_nonneg_left hexp_le (by positivity)
        _ = C_gauss * ((2 * π) ^ (-(dΘ : ℝ) / 2) * Scov.det ^ (-(1 : ℝ) / 2) *
              Real.exp (-⟪θ - θ₀, Scov⁻¹.toEuclideanLin (θ - θ₀)⟫ / 2)) := by
            rw [← mul_assoc, hCgauss_eq]
    have hrest_nn : 0 ≤ (∏ t ∈ Finset.univ \ S_img, gaussianKernel η
        (M.bellmanResidual T.qVal θ (obs t).1 (obs t).2.1) (obs t).2.2) :=
      Finset.prod_nonneg fun _ _ ↦ gaussianKernel_nonneg _ _ _
    rw [hsplit]
    calc (∏ t ∈ S_img, gaussianKernel η (M.bellmanResidual T.qVal θ (obs t).1 (obs t).2.1)
            (obs t).2.2) *
          (∏ t ∈ Finset.univ \ S_img, gaussianKernel η
            (M.bellmanResidual T.qVal θ (obs t).1 (obs t).2.1) (obs t).2.2)
        ≤ (C_gauss * multivariateGaussianPDFReal θ₀ Scov θ) * C_extra :=
          mul_le_mul hmain_le hrest_le hrest_nn
            (mul_nonneg hCgauss_pos.le (multivariateGaussianPDFReal_nonneg θ₀ Scov θ))
      _ = C * multivariateGaussianPDFReal θ₀ Scov θ := by
          dsimp only [C]; ring
  have hcone_meas : MeasurableSet (M.greedyParamSet T.qVal μ) := by
    have heq : M.greedyParamSet T.qVal μ =
        ⋂ s : S, ⋂ a : A, ⋂ _ : a ∈ M.admissible s,
          {θ : EuclideanSpace ℝ (Fin dΘ) | T.qVal θ s a ≤ T.qVal θ s (μ s)} := by
      ext θ
      simp only [Set.mem_iInter, Set.mem_ofPred_eq, T.mem_greedyParamSet_qVal_iff hμ.1]
    rw [heq]
    refine MeasurableSet.iInter fun s ↦ MeasurableSet.iInter fun a ↦
      MeasurableSet.iInter fun _ ↦ ?_
    exact (isClosed_le (T.continuous_qVal s a) (T.continuous_qVal s (μ s))).measurableSet
  have hgauss_int : ∫⁻ θ : EuclideanSpace ℝ (Fin dΘ),
      multivariateGaussianPDF θ₀ Scov θ ∂volume = 1 := by
    have hwd := multivariateGaussian_eq_withDensity hScov_pos θ₀
    have h1 := congrArg (fun ν : Measure (EuclideanSpace ℝ (Fin dΘ)) ↦ ν Set.univ) hwd
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, measure_univ] at h1
    exact h1.symm
  calc ∫⁻ θ in M.greedyParamSet T.qVal μ, ENNReal.ofReal (M.obsGaussianLikelihood T.qVal obs η θ)
        ∂volume
      ≤ ∫⁻ θ in M.greedyParamSet T.qVal μ,
          ENNReal.ofReal (C * multivariateGaussianPDFReal θ₀ Scov θ) ∂volume := by
        refine setLIntegral_mono' hcone_meas fun θ hθ ↦ ENNReal.ofReal_le_ofReal (hbound θ hθ)
    _ ≤ ∫⁻ θ : EuclideanSpace ℝ (Fin dΘ),
          ENNReal.ofReal (C * multivariateGaussianPDFReal θ₀ Scov θ) ∂volume :=
        setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal C := by
        have hmul_eq : (fun θ : EuclideanSpace ℝ (Fin dΘ) ↦
              ENNReal.ofReal (C * multivariateGaussianPDFReal θ₀ Scov θ)) =
            fun θ ↦ ENNReal.ofReal C * multivariateGaussianPDF θ₀ Scov θ := by
          funext θ
          rw [ENNReal.ofReal_mul hC_pos.le, multivariateGaussianPDF_def]
        rw [hmul_eq, lintegral_const_mul _ (measurable_multivariateGaussianPDF _ _), hgauss_int,
          mul_one]
    _ < ⊤ := ENNReal.ofReal_lt_top

/-- **Theorem 4(ii) (`\label{thm:unboundedlh}`, `sections/theoretical_results.tex:194-197`)**:
on the greedy cone `\mathcal{O}^\mu` of any proper deterministic stationary policy `\mu`, the
Gaussian-kernel approximate likelihood over a complete dataset `D` (`\mathcal{D}^{\mathrm{full}}`)
has finite Lebesgue integral (`< ⊤`). -/
theorem gaussianApproxLikelihood_proper_integral_lt_top [DecidableEq S] [DecidableEq A]
    [MeasurableSpace S] [MeasurableSingletonClass S] (hSSP : M.IsSSP sg ag) {μ : S → A}
    (hμ : M.IsProperDetPolicy sg μ) {n : ℕ} (D : M.UniqueDataset sg n)
    (hcomp : M.IsCompleteDataset sg D) {ε : ℝ} (hε : 0 < ε) :
    ∫⁻ θ in M.greedyParamSet T.qVal μ, ENNReal.ofReal (M.gaussianApproxLikelihood D T.qVal ε θ)
      ∂volume < ⊤ :=
  T.obsGaussianLikelihood_proper_integral_lt_top hSSP hμ (M.obsOfUniqueDataset D)
    ((M.isCompleteObs_obsOfUniqueDataset D).2 hcomp) hε

end TabularQ

end FiniteMDP

end Theorem4UnboundedLikelihood

end Papers.arxiv_2606_04845

end
end

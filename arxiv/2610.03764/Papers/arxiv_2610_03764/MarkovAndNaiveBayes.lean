module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Liardi, Fernando E. Rosas, Daniele
   Marinazzo, Thomas F. Varley, Michael Gastpar, Pedro A. M. Mediano, "Statistical Dark Matter:
   Synergy is everywhere but is hard to capture", arXiv:2610.03764 (v1),
   https://arxiv.org/abs/2610.03764. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.SourceCoding
public import Papers.arxiv_2610_03764.GraphicalModels

/-!
# Closed-Form O-Information in Markov Chains and Naive Bayes Distributions

This module formalizes the permutation invariance of multivariate information measures and the
closed-form O-information, total correlation, and dual total correlation identities for Markov
chains and Naive Bayes models from Liardi et al. (`arXiv:2610.03764v1`, Results Eqs. 7–8 and
Methods Eqs. 31–45, `\label{app:markov}`–`\label{app:naivebayes}`):

1. **Permutation invariance**: $\mathrm{TC}$, $\mathrm{DTC}$, and $\Omega$ are invariant under
   arbitrary permutations of `Fin n`, and $\Omega(X_0, X_1) = 0$ for any pair of variables.
2. **Markov chains** (Results Eq. 7; Methods Eqs. 31–36, `\label{app:markov}`):
   $\mathrm{TC}(\mathbf{X}^{m+1}) = \sum_{k=0}^{m-1} I(X_{k+1}; X_k)$ (Methods Eq. 32),
   $\Omega(\mathbf{X}^{m+2}) = \sum_{j=0}^{m-1} I(X_{j+2}; X_j) \ge 0$ (Results Eq. 7; Methods
   Eq. 36), and
   $\mathrm{DTC}(\mathbf{X}^{m+2}) = \mathrm{TC}(\mathbf{X}^{m+2}) - \Omega(\mathbf{X}^{m+2})$
   (Methods Eq. 35).
3. **Naive Bayes distributions** (Results Eq. 8; Methods Eqs. 37–45, `\label{app:naivebayes}`):
   for a latent variable $X_m$ with conditionally independent features $X_0, \dots, X_{m-1}$,
   $\mathrm{TC}(\mathbf{X}^{m+1}) = \sum_{i=0}^{m-1} I(X_i; X_m)$ (Methods Eq. 40),
   $\Omega(\mathbf{X}^{m+1}) = \mathrm{TC}(\mathbf{X}^m) \ge 0$ (Results Eq. 8; Methods Eq. 45),
   and $\mathrm{DTC}(\mathbf{X}^{m+1}) = \mathrm{TC}(\mathbf{X}^{m+1}) - \mathrm{TC}(\mathbf{X}^m)$
   (Methods Eq. 44).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory ENNReal Real
open scoped BigOperators

namespace Papers.arxiv_2610_03764

private lemma fin_snoc_castSucc_nondep {m : ℕ} {α : Type*} (u : Fin m → α) (y : α) (i : Fin m) :
    Fin.snoc (α := fun _ ↦ α) u y i.castSucc = u i :=
  Fin.snoc_castSucc (α := fun _ ↦ α) y u i

section PermutationInvariance

variable {Ω α : Type*} [MeasurableSpace Ω] [Fintype α] [MeasurableSpace α]
  [MeasurableSingletonClass α]

private def deleteAtPermEquiv {n : ℕ} {β : Type*} [MeasurableSpace β]
    (σ : Fin n ≃ Fin n) (j : Fin n) :
    ({k : Fin n // k ≠ σ j} → β) ≃ᵐ ({k : Fin n // k ≠ j} → β) :=
  (MeasurableEquiv.piCongrLeft (fun _ ↦ β)
    { toFun := fun (k : {k : Fin n // k ≠ j}) ↦ ⟨σ k.1, fun h ↦ k.2 (σ.injective h)⟩
      invFun := fun (k : {k : Fin n // k ≠ σ j}) ↦
        ⟨σ.symm k.1, fun h ↦ k.2 (σ.symm_apply_eq.1 h)⟩
      left_inv := fun k ↦ Subtype.ext (σ.symm_apply_apply k.1)
      right_inv := fun k ↦ Subtype.ext (σ.apply_symm_apply k.1) }).symm

/-- Joint Shannon entropy is invariant under permuting the coordinate index `Fin n`. -/
theorem jointEntropyRV_comp_equiv {n : ℕ} {X : Fin n → Ω → α} {P : Measure Ω}
    (hX : ∀ i, AEMeasurable (X i) P) (σ : Fin n ≃ Fin n) :
    jointEntropyRV (fun i ω ↦ X (σ i) ω) P = jointEntropyRV X P := by
  have harg : (fun ω (i : Fin n) ↦ X (σ i) ω) =
      (MeasurableEquiv.piCongrLeft (fun _ ↦ α) σ).symm ∘ fun ω i ↦ X i ω := rfl
  rw [jointEntropyRV_def, jointEntropyRV_def, harg]
  exact shannonEntropyRVReal_comp_equiv
    (MeasurableEquiv.piCongrLeft (fun _ ↦ α) σ).symm (AEMeasurable.of_eval hX)

/-- Total correlation is invariant under permuting the coordinate index `Fin n`. -/
theorem totalCorrelationRV_comp_equiv {n : ℕ} {X : Fin n → Ω → α} {P : Measure Ω}
    (hX : ∀ i, AEMeasurable (X i) P) (σ : Fin n ≃ Fin n) :
    totalCorrelationRV (fun i ω ↦ X (σ i) ω) P = totalCorrelationRV X P := by
  rw [totalCorrelationRV_def, totalCorrelationRV_def, jointEntropyRV_comp_equiv hX σ,
    σ.sum_comp (fun j ↦ shannonEntropyRVReal (X j) P)]

/-- Dual total correlation is invariant under permuting the coordinate index `Fin n`. -/
theorem dualTotalCorrelationRV_comp_equiv {n : ℕ} {X : Fin n → Ω → α} {P : Measure Ω}
    (hX : ∀ i, AEMeasurable (X i) P) (σ : Fin n ≃ Fin n) :
    dualTotalCorrelationRV (fun i ω ↦ X (σ i) ω) P = dualTotalCorrelationRV X P := by
  rw [dualTotalCorrelationRV_def, dualTotalCorrelationRV_def, jointEntropyRV_comp_equiv hX σ]
  congr 1
  have hterm : ∀ j : Fin n,
      condEntropyRVReal (fun ω ↦ X (σ j) ω) (fun ω ↦ deleteAt (fun i ↦ X (σ i) ω) j) P =
        condEntropyRVReal (X (σ j)) (fun ω ↦ deleteAt (fun i ↦ X i ω) (σ j)) P := by
    intro j
    have harg : (fun ω ↦ deleteAt (fun i ↦ X (σ i) ω) j) =
        (deleteAtPermEquiv σ j) ∘ fun ω ↦ deleteAt (fun i ↦ X i ω) (σ j) := rfl
    rw [harg]
    exact condEntropyRVReal_comp_equiv_right
      (deleteAtPermEquiv σ j) (hX (σ j)) (AEMeasurable.of_eval fun k ↦ hX k.1)
  exact (Finset.sum_congr rfl fun j _ ↦ hterm j).trans
    (σ.sum_comp (fun j ↦ condEntropyRVReal (X j) (fun ω ↦ deleteAt (fun i ↦ X i ω) j) P))

/-- O-information is invariant under permuting the coordinate index `Fin n`. -/
theorem oInfoRV_comp_equiv {n : ℕ} {X : Fin n → Ω → α} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : ∀ i, AEMeasurable (X i) P) (σ : Fin n ≃ Fin n) :
    oInfoRV (fun i ω ↦ X (σ i) ω) P = oInfoRV X P := by
  have hXσ : ∀ i, AEMeasurable (X (σ i)) P := fun i ↦ hX (σ i)
  rw [oInfoRV_eq_totalCorrelation_sub_dualTotalCorrelation hXσ,
    oInfoRV_eq_totalCorrelation_sub_dualTotalCorrelation hX,
    totalCorrelationRV_comp_equiv hX σ, dualTotalCorrelationRV_comp_equiv hX σ]

private def singletonSubtypeEquiv {β : Type*} [MeasurableSpace β] {n : ℕ} (j a : Fin n)
    (huniq : ∀ k : {k : Fin n // k ≠ j}, k.1 = a) (ha : a ≠ j) :
    ({k : Fin n // k ≠ j} → β) ≃ᵐ β where
  toFun := fun f ↦ f ⟨a, ha⟩
  invFun := fun b _ ↦ b
  left_inv := fun f ↦ funext fun k ↦ by
    have hk : k = ⟨a, ha⟩ := Subtype.ext (huniq k)
    rw [hk]
  right_inv := fun _ ↦ rfl
  measurable_toFun := measurable_pi_apply (⟨a, ha⟩ : {k : Fin n // k ≠ j})
  measurable_invFun := measurable_pi_iff.2 fun _ ↦ measurable_id

/-- O-information of any two random variables vanishes identically. -/
theorem oInfoRV_two_eq_zero {X : Fin 2 → Ω → α} {P : Measure Ω}
    (hX : ∀ i, AEMeasurable (X i) P) :
    oInfoRV X P = 0 := by
  rw [oInfoRV_def, jointEntropyRV_def, Fintype.card_fin, Fin.sum_univ_two]
  let e0 := singletonSubtypeEquiv (β := α) (n := 2) 0 1 (fun k ↦ by
    have hklt := k.1.2
    have hkne : k.1.1 ≠ 0 := fun h0 ↦ k.2 (Fin.ext h0)
    exact Fin.ext (by omega)) (by decide)
  let e1 := singletonSubtypeEquiv (β := α) (n := 2) 1 0 (fun k ↦ by
    have hklt := k.1.2
    have hkne : k.1.1 ≠ 1 := fun h1 ↦ k.2 (Fin.ext h1)
    exact Fin.ext (by omega)) (by decide)
  have hdel0 : (fun ω ↦ deleteAt (fun i : Fin 2 ↦ X i ω) 0) = e0.symm ∘ X 1 := by
    funext ω k
    have hk1 : k.1 = 1 := by
      have hklt := k.1.2
      have hkne : k.1.1 ≠ 0 := fun h0 ↦ k.2 (Fin.ext h0)
      exact Fin.ext (by omega)
    change X k.1 ω = X 1 ω
    exact congrArg (fun j ↦ X j ω) hk1
  have hdel1 : (fun ω ↦ deleteAt (fun i : Fin 2 ↦ X i ω) 1) = e1.symm ∘ X 0 := by
    funext ω k
    have hk0 : k.1 = 0 := by
      have hklt := k.1.2
      have hkne : k.1.1 ≠ 1 := fun h1 ↦ k.2 (Fin.ext h1)
      exact Fin.ext (by omega)
    change X k.1 ω = X 0 ω
    exact congrArg (fun j ↦ X j ω) hk0
  rw [hdel0, shannonEntropyRVReal_comp_equiv e0.symm (hX 1),
    hdel1, shannonEntropyRVReal_comp_equiv e1.symm (hX 0)]
  push_cast
  ring

end PermutationInvariance

private lemma toReal_mutualInfoRV_map_eq {Ω₁ Ω₂ β γ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [Finite β] [MeasurableSpace β] [MeasurableSingletonClass β]
    [Finite γ] [MeasurableSpace γ] [MeasurableSingletonClass γ]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {f : Ω₁ → Ω₂} (hf : Measurable f) (hmarg : P₁.map f = P₂)
    {U₁ : Ω₁ → β} {V₁ : Ω₁ → γ} {U₂ : Ω₂ → β} {V₂ : Ω₂ → γ}
    (hU₁ : AEMeasurable U₁ P₁) (hV₁ : AEMeasurable V₁ P₁)
    (hU₂ : Measurable U₂) (hV₂ : Measurable V₂)
    (hU : U₂ ∘ f = U₁) (hV : V₂ ∘ f = V₁) :
    (mutualInfoRV U₁ V₁ P₁).toReal = (mutualInfoRV U₂ V₂ P₂).toReal := by
  let _ := Fintype.ofFinite β
  let _ := Fintype.ofFinite γ
  have hUV : (fun y ↦ (U₂ y, V₂ y)) ∘ f = fun x ↦ (U₁ x, V₁ x) := by
    funext x; exact Prod.ext (congrFun hU x) (congrFun hV x)
  rw [toReal_mutualInfoRV_eq_add_sub_joint hU₁ hV₁,
    toReal_mutualInfoRV_eq_add_sub_joint hU₂.aemeasurable hV₂.aemeasurable,
    shannonEntropyRVReal_def, shannonEntropyRVReal_def, shannonEntropyRVReal_def,
    shannonEntropyRVReal_def, shannonEntropyRVReal_def, shannonEntropyRVReal_def,
    ← hmarg, Measure.map_map hU₂ hf, hU,
    Measure.map_map hV₂ hf, hV,
    Measure.map_map (hU₂.prodMk hV₂) hf, hUV]

section MarkovChainClosedForm

/-- Marginalizing the last state of `markovChainPMF (m + 1)` yields `markovChainPMF m`. -/
theorem markovChainPMF_init_marginal {α : Type*} (m : ℕ) (p0 : PMF α) (K : ℕ → α → PMF α) :
    (markovChainPMF (m + 1) p0 K).map (fun x (i : Fin m) ↦ x i.castSucc) =
      markovChainPMF m p0 K :=
  treePMF_init_marginal m p0 _ _

private lemma mutualInfoRV_markovChain_castSucc {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {m : ℕ} (p0 : PMF α) (K : ℕ → α → PMF α)
    (i j : Fin (m + 1)) :
    (mutualInfoRV (fun x : Fin (m + 2) → α ↦ x i.castSucc)
      (fun x : Fin (m + 2) → α ↦ x j.castSucc)
      (markovChainPMF (m + 2) p0 K).toMeasure).toReal =
    (mutualInfoRV (fun u : Fin (m + 1) → α ↦ u i)
      (fun u : Fin (m + 1) → α ↦ u j)
      (markovChainPMF (m + 1) p0 K).toMeasure).toReal := by
  let _ := Fintype.ofFinite α
  have hmarg : (markovChainPMF (m + 2) p0 K).toMeasure.map
      (fun x (r : Fin (m + 1)) ↦ x r.castSucc) =
      (markovChainPMF (m + 1) p0 K).toMeasure := by
    have hm := PMF.toMeasure_map
      (f := fun (x : Fin (m + 2) → α) (r : Fin (m + 1)) ↦ x r.castSucc)
      (markovChainPMF (m + 2) p0 K) Measurable.of_discrete
    rw [markovChainPMF_init_marginal] at hm
    exact hm
  exact toReal_mutualInfoRV_map_eq Measurable.of_discrete hmarg
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
    Measurable.of_discrete Measurable.of_discrete rfl rfl

private def skipPenultimate {k : ℕ} {α : Type*} (x : Fin (k + 3) → α) : Fin (k + 2) → α :=
  Fin.snoc (fun i : Fin (k + 1) ↦ x i.castSucc.castSucc) (x (Fin.last (k + 2)))

private lemma map_skipPenultimate_markovChain {α : Type*} [Finite α]
    (k : ℕ) (p0 : PMF α) (K : ℕ → α → PMF α) :
    (markovChainPMF (k + 3) p0 K).map skipPenultimate =
      (markovChainPMF (k + 1) p0 K).bind fun u ↦
        ((K k (u (Fin.last k))).bind (K (k + 1))).map fun y ↦ Fin.snoc u y := by
  let _ := Fintype.ofFinite α
  let _ := Classical.decEq α
  let q := markovChainPMF (k + 1) p0 K
  have hm2 : markovChainPMF (k + 2) p0 K =
      q.bind fun u ↦ (K k (u (Fin.last k))).map fun z ↦ Fin.snoc u z := rfl
  have hm3 : markovChainPMF (k + 3) p0 K =
      (markovChainPMF (k + 2) p0 K).bind fun v ↦
        (K (k + 1) (v (Fin.last (k + 1)))).map fun y ↦ Fin.snoc v y := rfl
  ext w
  rw [PMF.map_apply, hm3, hm2]
  have houter : ∀ u : Fin (k + 1) → α,
      (∑ z : α, ∑ y : α,
        if w = skipPenultimate (snocEquiv (k + 2) α (snocEquiv (k + 1) α (u, z), y)) then
          ((q.bind fun u' ↦ (K k (u' (Fin.last k))).map fun z' ↦ Fin.snoc u' z').bind fun v ↦
            (K (k + 1) (v (Fin.last (k + 1)))).map fun y' ↦ Fin.snoc v y')
            (snocEquiv (k + 2) α (snocEquiv (k + 1) α (u, z), y))
        else 0) =
      if u = fun i : Fin (k + 1) ↦ w i.castSucc then
        q (fun i : Fin (k + 1) ↦ w i.castSucc) *
          ∑ z : α, K k (w (Fin.last k).castSucc) z * K (k + 1) z (w (Fin.last (k + 1)))
      else 0 := by
    intro u
    by_cases hu : u = fun i : Fin (k + 1) ↦ w i.castSucc
    · subst hu
      simp only [↓reduceIte]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [Fintype.sum_eq_single (w (Fin.last (k + 1)))]
      · have hskip : skipPenultimate
            (snocEquiv (k + 2) α
              (snocEquiv (k + 1) α (fun i : Fin (k + 1) ↦ w i.castSucc, z),
                w (Fin.last (k + 1)))) = w := by
          simp only [skipPenultimate, snocEquiv_apply, Fin.snoc_last (α := fun _ ↦ α)]
          have hinit : (fun i : Fin (k + 1) ↦
              (Fin.snoc (α := fun _ ↦ α)
                (Fin.snoc (α := fun _ ↦ α) (fun j : Fin (k + 1) ↦ w j.castSucc) z)
                (w (Fin.last (k + 1)))) i.castSucc.castSucc) =
              fun i : Fin (k + 1) ↦ w i.castSucc := by
            funext i
            rw [fin_snoc_castSucc_nondep, fin_snoc_castSucc_nondep]
          rw [hinit]
          exact Fin.snoc_init_self w
        simp only [hskip, ↓reduceIte]
        rw [snocEquiv_apply, snocEquiv_apply, snoc_bind_apply]
        have hv_init : (fun i : Fin (k + 2) ↦
            (Fin.snoc (α := fun _ ↦ α)
              (Fin.snoc (α := fun _ ↦ α) (fun j : Fin (k + 1) ↦ w j.castSucc) z)
              (w (Fin.last (k + 1)))) i.castSucc) =
            Fin.snoc (fun j : Fin (k + 1) ↦ w j.castSucc) z :=
          funext fun i ↦ fin_snoc_castSucc_nondep _ _ i
        rw [hv_init, Fin.snoc_last (α := fun _ ↦ α), snoc_bind_apply]
        have hu_init : (fun i : Fin (k + 1) ↦
            (Fin.snoc (α := fun _ ↦ α) (fun j : Fin (k + 1) ↦ w j.castSucc) z) i.castSucc) =
            fun j : Fin (k + 1) ↦ w j.castSucc :=
          funext fun i ↦ fin_snoc_castSucc_nondep _ _ i
        rw [hu_init, Fin.snoc_last (α := fun _ ↦ α), Fin.snoc_last (α := fun _ ↦ α), mul_assoc]
      · intro y hy
        have hne : w ≠ skipPenultimate
            (snocEquiv (k + 2) α
              (snocEquiv (k + 1) α (fun i : Fin (k + 1) ↦ w i.castSucc, z), y)) := by
          intro h
          have hlast := congrFun h (Fin.last (k + 1))
          simp only [skipPenultimate, snocEquiv_apply, Fin.snoc_last (α := fun _ ↦ α)] at hlast
          exact hy hlast.symm
        simp only [hne, ↓reduceIte]
    · simp only [hu, ↓reduceIte]
      refine Finset.sum_eq_zero fun z _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
      have hne : w ≠ skipPenultimate
          (snocEquiv (k + 2) α (snocEquiv (k + 1) α (u, z), y)) := by
        intro h
        apply hu
        funext i
        have hi := congrFun h i.castSucc
        simp only [skipPenultimate, snocEquiv_apply] at hi
        rw [fin_snoc_castSucc_nondep, fin_snoc_castSucc_nondep, fin_snoc_castSucc_nondep] at hi
        exact hi.symm
      exact ite_eq_right_iff.2 fun h ↦ absurd h hne
  rw [tsum_fintype, ← (snocEquiv (k + 2) α).sum_comp, Fintype.sum_prod_type]
  have hsum_v : ∀ y : α,
      (∑ v : Fin (k + 2) → α,
        if w = skipPenultimate (snocEquiv (k + 2) α (v, y)) then
          ((q.bind (fun u' ↦
              (K k (u' (Fin.last k))).map fun z' ↦ Fin.snoc u' z')).bind
            fun v' ↦ (K (k + 1) (v' (Fin.last (k + 1)))).map fun y' ↦ Fin.snoc v' y')
            (snocEquiv (k + 2) α (v, y))
        else 0) =
      ∑ u : Fin (k + 1) → α, ∑ z : α,
        if w = skipPenultimate (snocEquiv (k + 2) α (snocEquiv (k + 1) α (u, z), y)) then
          ((q.bind (fun u' ↦
              (K k (u' (Fin.last k))).map fun z' ↦ Fin.snoc u' z')).bind
            fun v' ↦ (K (k + 1) (v' (Fin.last (k + 1)))).map fun y' ↦ Fin.snoc v' y')
            (snocEquiv (k + 2) α (snocEquiv (k + 1) α (u, z), y))
        else 0 := fun y ↦ by
    rw [← (snocEquiv (k + 1) α).sum_comp, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  have hsum_y : (∑ y : α, ∑ v : Fin (k + 2) → α,
      if w = skipPenultimate (snocEquiv (k + 2) α (v, y)) then
        ((q.bind (fun u' ↦
            (K k (u' (Fin.last k))).map fun z' ↦ Fin.snoc u' z')).bind
          fun v' ↦ (K (k + 1) (v' (Fin.last (k + 1)))).map fun y' ↦ Fin.snoc v' y')
          (snocEquiv (k + 2) α (v, y))
      else 0) =
      ∑ y : α, ∑ u : Fin (k + 1) → α, ∑ z : α,
        if w = skipPenultimate (snocEquiv (k + 2) α (snocEquiv (k + 1) α (u, z), y)) then
          ((q.bind (fun u' ↦
              (K k (u' (Fin.last k))).map fun z' ↦ Fin.snoc u' z')).bind
            fun v' ↦ (K (k + 1) (v' (Fin.last (k + 1)))).map fun y' ↦ Fin.snoc v' y')
            (snocEquiv (k + 2) α (snocEquiv (k + 1) α (u, z), y))
        else 0 :=
    Finset.sum_congr rfl fun y _ ↦ hsum_v y
  have houter' : (∑ y : α, ∑ u : Fin (k + 1) → α, ∑ z : α,
      if w = skipPenultimate (snocEquiv (k + 2) α (snocEquiv (k + 1) α (u, z), y)) then
        ((q.bind (fun u' ↦
            (K k (u' (Fin.last k))).map fun z' ↦ Fin.snoc u' z')).bind
          fun v' ↦ (K (k + 1) (v' (Fin.last (k + 1)))).map fun y' ↦ Fin.snoc v' y')
          (snocEquiv (k + 2) α (snocEquiv (k + 1) α (u, z), y))
      else 0) =
      ∑ u : Fin (k + 1) → α,
        if u = fun i : Fin (k + 1) ↦ w i.castSucc then
          q (fun i : Fin (k + 1) ↦ w i.castSucc) *
            ∑ z : α, K k (w (Fin.last k).castSucc) z * K (k + 1) z (w (Fin.last (k + 1)))
        else 0 :=
    Finset.sum_comm.trans
      ((Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans
        (Finset.sum_congr rfl fun u _ ↦ houter u))
  convert hsum_y.trans (houter'.trans ?_)
  rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _), snoc_bind_apply]
  congr 1
  simp only [PMF.bind_apply, tsum_fintype]

variable {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]

private lemma totalCorrelationRV_succ {Ω' β : Type*} [MeasurableSpace Ω']
    [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
    {n : ℕ} {X : Fin (n + 1) → Ω' → β} {P : Measure Ω'}
    [IsProbabilityMeasure P] (hX : ∀ i, AEMeasurable (X i) P) :
    totalCorrelationRV X P =
      totalCorrelationRV (fun (i : Fin n) ω ↦ X i.castSucc ω) P +
        (mutualInfoRV (X (Fin.last n)) (fun ω (i : Fin n) ↦ X i.castSucc ω) P).toReal := by
  rw [totalCorrelationRV_eq_sum_prefix hX,
    totalCorrelationRV_eq_sum_prefix (fun (i : Fin n) ↦ hX i.castSucc),
    Fin.sum_univ_castSucc]
  rfl

private def snocMeasurableEquiv (m : ℕ) {β : Type*} [MeasurableSpace β] :
    (Fin m → β) × β ≃ᵐ (Fin (m + 1) → β) where
  toEquiv := snocEquiv m β
  measurable_toFun := by
    refine measurable_pi_iff.2 fun i ↦ ?_
    refine Fin.lastCases ?_ ?_ i
    · simp only [snocEquiv_apply, Fin.snoc_last (α := fun _ ↦ β)]
      exact measurable_snd
    · intro j
      simp only [snocEquiv_apply, fin_snoc_castSucc_nondep]
      exact (measurable_pi_apply j).comp measurable_fst
  measurable_invFun := (measurable_pi_iff.2 fun j ↦ measurable_pi_apply j.castSucc).prodMk
    (measurable_pi_apply (Fin.last m))

private lemma snocMeasurableEquiv_apply (m : ℕ) {β : Type*} [MeasurableSpace β]
    (p : (Fin m → β) × β) :
    snocMeasurableEquiv m p = Fin.snoc p.1 p.2 := rfl

private def consMeasurableEquiv (m : ℕ) {β : Type*} [MeasurableSpace β] :
    β × (Fin m → β) ≃ᵐ (Fin (m + 1) → β) where
  toEquiv :=
    { toFun := fun p ↦ Fin.cons p.1 p.2
      invFun := fun f ↦ (f 0, fun i ↦ f i.succ)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun f ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i }
  measurable_toFun := by
    refine measurable_pi_iff.2 fun i ↦ ?_
    refine Fin.cases ?_ ?_ i
    · exact measurable_fst
    · intro j
      exact (measurable_pi_apply j).comp measurable_snd
  measurable_invFun := (measurable_pi_apply 0).prodMk
    (measurable_pi_iff.2 fun j ↦ measurable_pi_apply j.succ)

private lemma toReal_mutualInfoRV_comp_right_equiv {Ω' β γ δ : Type*} [MeasurableSpace Ω']
    [Finite β] [Finite γ] [Finite δ]
    [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    [MeasurableSingletonClass β] [MeasurableSingletonClass γ] [MeasurableSingletonClass δ]
    {Q : Measure Ω'} [IsProbabilityMeasure Q] (e : γ ≃ᵐ δ) {U : Ω' → β} {V : Ω' → γ}
    (hU : AEMeasurable U Q) (hV : AEMeasurable V Q) :
    (mutualInfoRV U (e ∘ V) Q).toReal = (mutualInfoRV U V Q).toReal := by
  let _ := Fintype.ofFinite β
  let _ := Fintype.ofFinite γ
  let _ := Fintype.ofFinite δ
  have hcomp : (fun ω ↦ (U ω, (e ∘ V) ω)) =
      ((MeasurableEquiv.refl β).prodCongr e) ∘ fun ω ↦ (U ω, V ω) := rfl
  rw [toReal_mutualInfoRV_eq_add_sub_joint hU (e.measurable.comp_aemeasurable hV),
    toReal_mutualInfoRV_eq_add_sub_joint hU hV,
    shannonEntropyRVReal_comp_equiv e hV, hcomp,
    shannonEntropyRVReal_comp_equiv ((MeasurableEquiv.refl β).prodCongr e) (hU.prodMk hV)]

private lemma condMutualInfoRVReal_comp_equiv_second {Ω' β γ δ ε : Type*} [MeasurableSpace Ω']
    [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
    [Fintype γ] [MeasurableSpace γ] [MeasurableSingletonClass γ]
    [Fintype δ] [MeasurableSpace δ] [MeasurableSingletonClass δ]
    [Fintype ε] [MeasurableSpace ε]
    {U : Ω' → β} {V : Ω' → γ} {W : Ω' → δ} {Z : Ω' → ε}
    {Q : Measure Ω'} (e : ε ≃ᵐ γ)
    (hU : AEMeasurable U Q) (hZ : AEMeasurable Z Q) (hW : AEMeasurable W Q) (hV : V = e ∘ Z) :
    condMutualInfoRVReal U V W Q = condMutualInfoRVReal U Z W Q := by
  subst hV
  have hc1 := condEntropyRVReal_comp_equiv_left e hZ hW
  have hc2 := condEntropyRVReal_comp_equiv_left
    ((MeasurableEquiv.refl β).prodCongr e) (hU.prodMk hZ) hW
  change condEntropyRVReal (fun ω ↦ (U ω, (e ∘ Z) ω)) W Q =
    condEntropyRVReal (fun ω ↦ (U ω, Z ω)) W Q at hc2
  calc condMutualInfoRVReal U (e ∘ Z) W Q
      = condEntropyRVReal U W Q + condEntropyRVReal (e ∘ Z) W Q -
          condEntropyRVReal (fun ω ↦ (U ω, (e ∘ Z) ω)) W Q :=
        condMutualInfoRVReal_def U (e ∘ Z) W Q
    _ = condEntropyRVReal U W Q + condEntropyRVReal Z W Q -
          condEntropyRVReal (fun ω ↦ (U ω, Z ω)) W Q :=
        congr_arg₂ (fun a b ↦ condEntropyRVReal U W Q + a - b) hc1 hc2
    _ = condMutualInfoRVReal U Z W Q :=
        (condMutualInfoRVReal_def U Z W Q).symm

/-- In a Markov chain `markovChainPMF (k + 2)`, the final state $X_{k+1}$ is conditionally
independent of the entire past $\mathbf{X}^{k+1}$ given its immediate predecessor $X_k$. -/
theorem condMutualInfoRVReal_markovChain_last (k : ℕ) (p0 : PMF α) (K : ℕ → α → PMF α) :
    let P := (markovChainPMF (k + 2) p0 K).toMeasure
    condMutualInfoRVReal
      (fun x : Fin (k + 2) → α ↦ x (Fin.last (k + 1)))
      (fun x (i : Fin (k + 1)) ↦ x i.castSucc)
      (fun x ↦ x (Fin.last k).castSucc) P = 0 :=
  condMutualInfoRVReal_treePMF_last k p0
    (fun i hi ↦ ⟨i - 1, Nat.sub_lt hi Nat.one_pos⟩) (fun i _ ↦ K (i - 1))

/-- Two-step Markov property in `markovChainPMF (k + 3)`: $X_{k+2}$ is conditionally independent
of $\mathbf{X}^{k+1}$ given $X_k$. -/
theorem condMutualInfoRVReal_markovChain_twoStep (k : ℕ) (p0 : PMF α) (K : ℕ → α → PMF α) :
    let P := (markovChainPMF (k + 3) p0 K).toMeasure
    condMutualInfoRVReal
      (fun x : Fin (k + 3) → α ↦ x (Fin.last (k + 2)))
      (fun x (i : Fin (k + 1)) ↦ x i.castSucc.castSucc)
      (fun x ↦ x (Fin.last k).castSucc.castSucc) P = 0 := by
  intro P
  let K2 : α → PMF α := fun w ↦ (K k w).bind (K (k + 1))
  let q := markovChainPMF (k + 1) p0 K
  let μ2 := q.bind fun u ↦ (K2 (u (Fin.last k))).map fun y ↦ Fin.snoc (α := fun _ ↦ α) u y
  have hmap : P.map skipPenultimate = μ2.toMeasure := by
    have hm := PMF.toMeasure_map (f := skipPenultimate)
      (markovChainPMF (k + 3) p0 K) Measurable.of_discrete
    rw [map_skipPenultimate_markovChain] at hm
    dsimp only [P]
    exact hm
  have hcmi2 : condMutualInfoRVReal
      (fun z : Fin (k + 2) → α ↦ z (Fin.last (k + 1)))
      (fun z (i : Fin (k + 1)) ↦ z i.castSucc)
      (fun z ↦ z (Fin.last k).castSucc) μ2.toMeasure = 0 :=
    condMutualInfoRVReal_snoc_kernel_eq_zero q (Fin.last k) K2
  have h1 : (fun x : Fin (k + 3) → α ↦ x (Fin.last (k + 2))) =
      (fun z : Fin (k + 2) → α ↦ z (Fin.last (k + 1))) ∘ skipPenultimate := by
    funext x
    simp [skipPenultimate]
  have h2 : (fun x : Fin (k + 3) → α ↦ fun i : Fin (k + 1) ↦ x i.castSucc.castSucc) =
      (fun z : Fin (k + 2) → α ↦ fun i : Fin (k + 1) ↦ z i.castSucc) ∘ skipPenultimate := by
    funext x i
    simp [skipPenultimate]
  have h3 : (fun x : Fin (k + 3) → α ↦ x (Fin.last k).castSucc.castSucc) =
      (fun z : Fin (k + 2) → α ↦ z (Fin.last k).castSucc) ∘ skipPenultimate := by
    funext x
    simp [skipPenultimate]
  have hp1 : (fun x : Fin (k + 3) → α ↦ (x (Fin.last (k + 2)), x (Fin.last k).castSucc.castSucc)) =
      (fun z : Fin (k + 2) → α ↦ (z (Fin.last (k + 1)), z (Fin.last k).castSucc)) ∘
        skipPenultimate := by
    funext x; exact Prod.ext (congrFun h1 x) (congrFun h3 x)
  have hp2 : (fun x : Fin (k + 3) → α ↦
        ((fun i : Fin (k + 1) ↦ x i.castSucc.castSucc), x (Fin.last k).castSucc.castSucc)) =
      (fun z : Fin (k + 2) → α ↦
        ((fun i : Fin (k + 1) ↦ z i.castSucc), z (Fin.last k).castSucc)) ∘
        skipPenultimate := by
    funext x; exact Prod.ext (congrFun h2 x) (congrFun h3 x)
  have hp3 : (fun x : Fin (k + 3) → α ↦
        ((x (Fin.last (k + 2)), fun i : Fin (k + 1) ↦ x i.castSucc.castSucc),
          x (Fin.last k).castSucc.castSucc)) =
      (fun z : Fin (k + 2) → α ↦
        ((z (Fin.last (k + 1)), fun i : Fin (k + 1) ↦ z i.castSucc),
          z (Fin.last k).castSucc)) ∘
        skipPenultimate := by
    funext x; exact Prod.ext (Prod.ext (congrFun h1 x) (congrFun h2 x)) (congrFun h3 x)
  rw [condMutualInfoRVReal_def, condEntropyRVReal_def, condEntropyRVReal_def,
    condEntropyRVReal_def,
    hp1, ← Measure.map_map Measurable.of_discrete Measurable.of_discrete, hmap,
    hp2, ← Measure.map_map Measurable.of_discrete Measurable.of_discrete, hmap,
    hp3, ← Measure.map_map Measurable.of_discrete Measurable.of_discrete, hmap,
    ← condEntropyRVReal_def, ← condEntropyRVReal_def, ← condEntropyRVReal_def,
    ← condMutualInfoRVReal_def]
  exact hcmi2

/-- **Total correlation of a Markov chain** (Methods Eq. 32, `\label{app:markov}`):
$\mathrm{TC}(\mathbf{X}^{m+1}) = \sum_{k=0}^{m-1} I(X_{k+1}; X_k)$. -/
theorem totalCorrelationRV_markovChainPMF (m : ℕ) (p0 : PMF α) (K : ℕ → α → PMF α) :
    let P := (markovChainPMF (m + 1) p0 K).toMeasure
    totalCorrelationRV (fun (j : Fin (m + 1)) (x : Fin (m + 1) → α) ↦ x j) P =
      ∑ k : Fin m,
        (mutualInfoRV (fun x : Fin (m + 1) → α ↦ x k.succ)
          (fun x : Fin (m + 1) → α ↦ x k.castSucc) P).toReal := by
  induction m with
  | zero =>
    intro P
    have hconst : (fun (x : Fin 1 → α) (j : Fin 1) ↦ x j) =
        (MeasurableEquiv.funUnique (Fin 1) α).symm ∘ fun x : Fin 1 → α ↦ x 0 := by
      funext x j
      simp [Fin.eq_zero j]
    rw [totalCorrelationRV_def, jointEntropyRV_def, Fin.sum_univ_one,
      hconst, shannonEntropyRVReal_comp_equiv _ Measurable.of_discrete.aemeasurable,
      Finset.univ_eq_empty, Finset.sum_empty]
    ring
  | succ r ih =>
    intro P
    let P' := (markovChainPMF (r + 1) p0 K).toMeasure
    have hmarg : P.map (fun x (i : Fin (r + 1)) ↦ x i.castSucc) = P' := by
      have hm := PMF.toMeasure_map
        (f := fun (x : Fin (r + 2) → α) (i : Fin (r + 1)) ↦ x i.castSucc)
        (markovChainPMF (r + 2) p0 K) Measurable.of_discrete
      rw [markovChainPMF_init_marginal] at hm
      exact hm
    have hX : ∀ i : Fin (r + 2), AEMeasurable (fun x : Fin (r + 2) → α ↦ x i) P :=
      fun _ ↦ Measurable.of_discrete.aemeasurable
    rw [totalCorrelationRV_succ hX, Fin.sum_univ_castSucc]
    congr 1
    · have htc_init :
          totalCorrelationRV (fun (i : Fin (r + 1)) (x : Fin (r + 2) → α) ↦ x i.castSucc) P =
          totalCorrelationRV (fun (j : Fin (r + 1)) (u : Fin (r + 1) → α) ↦ u j) P' := by
        rw [totalCorrelationRV_def, totalCorrelationRV_def, jointEntropyRV_def, jointEntropyRV_def,
          shannonEntropyRVReal_def, shannonEntropyRVReal_def,
          show (P'.map (fun (u : Fin (r + 1) → α) (j : Fin (r + 1)) ↦ u j)) = P' by simp,
          hmarg]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hcomp : (fun x : Fin (r + 2) → α ↦ x j.castSucc) =
            (fun u : Fin (r + 1) → α ↦ u j) ∘ fun x (i : Fin (r + 1)) ↦ x i.castSucc := rfl
        rw [shannonEntropyRVReal_def, shannonEntropyRVReal_def,
          hcomp, ← Measure.map_map Measurable.of_discrete Measurable.of_discrete, hmarg]
      dsimp only [P'] at htc_init ih
      rw [htc_init, ih]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      exact (mutualInfoRV_markovChain_castSucc p0 K k.succ k.castSucc).symm
    · have hpair : (fun x (i : Fin (r + 1)) ↦ x i.castSucc) =
          snocMeasurableEquiv r ∘
            fun x : Fin (r + 2) → α ↦
              (fun i : Fin r ↦ x i.castSucc.castSucc, x (Fin.last r).castSucc) := by
        funext x i
        simp only [Function.comp_apply, snocMeasurableEquiv_apply]
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simp
        · rw [fin_snoc_castSucc_nondep]
      have hcmi_init : condMutualInfoRVReal
          (fun x : Fin (r + 2) → α ↦ x (Fin.last (r + 1)))
          (fun (x : Fin (r + 2) → α) (i : Fin r) ↦ x i.castSucc.castSucc)
          (fun x : Fin (r + 2) → α ↦ x (Fin.last r).castSucc) P = 0 := by
        have h2 := condMutualInfoRVReal_markovChain_last r p0 K
        dsimp only at h2
        rw [condMutualInfoRVReal_comp_equiv_second (snocMeasurableEquiv r)
          Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
          Measurable.of_discrete.aemeasurable hpair] at h2
        rw [condMutualInfoRVReal_prod_right Measurable.of_discrete.aemeasurable
          Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
          Measurable.of_discrete.aemeasurable] at h2
        have hnn1 := condMutualInfoRVReal_nonneg
          (U := fun x : Fin (r + 2) → α ↦ x (Fin.last (r + 1)))
          (V := fun (x : Fin (r + 2) → α) (i : Fin r) ↦ x i.castSucc.castSucc)
          (W := fun x : Fin (r + 2) → α ↦ x (Fin.last r).castSucc)
          (P := P) Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
          Measurable.of_discrete.aemeasurable
        have hnn2 := condMutualInfoRVReal_nonneg
          (U := fun x : Fin (r + 2) → α ↦ x (Fin.last (r + 1)))
          (V := fun x : Fin (r + 2) → α ↦ x (Fin.last r).castSucc)
          (W := fun x : Fin (r + 2) → α ↦
            ((fun (i : Fin r) ↦ x i.castSucc.castSucc), x (Fin.last r).castSucc))
          (P := P) Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
          Measurable.of_discrete.aemeasurable
        linarith
      rw [hpair, toReal_mutualInfoRV_comp_right_equiv (snocMeasurableEquiv r)
        Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable]
      exact toReal_mutualInfoRV_prod_eq_of_condMutualInfoRVReal_eq_zero
        (U := fun x : Fin (r + 2) → α ↦ x (Fin.last (r + 1)))
        (V := fun (x : Fin (r + 2) → α) (i : Fin r) ↦ x i.castSucc.castSucc)
        (W := fun x : Fin (r + 2) → α ↦ x (Fin.last r).castSucc)
        Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
        Measurable.of_discrete.aemeasurable hcmi_init

private def deleteLastEquiv {β : Type*} [MeasurableSpace β] (m : ℕ) :
    ({k : Fin (m + 1) // k ≠ Fin.last m} → β) ≃ᵐ (Fin m → β) :=
  (MeasurableEquiv.piCongrLeft (fun _ ↦ β)
    { toFun := fun (i : Fin m) ↦ ⟨i.castSucc, (Fin.castSucc_lt_last i).ne⟩
      invFun := fun (r : {k : Fin (m + 1) // k ≠ Fin.last m}) ↦ ⟨r.1.1, by
        have hlt := r.1.2
        have hne : r.1.1 ≠ m := fun hm ↦ r.2 (Fin.ext hm)
        omega⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun r ↦ Subtype.ext (Fin.ext rfl) }).symm

section IrreducibleMarkov

attribute [local irreducible] treePMF markovChainPMF

/-- **Closed-form O-information of a Markov chain** (Results Eq. 7; Methods Eq. 36,
`\label{app:markov}`): for a Markov chain $X_0 - X_1 - \dots - X_{m+1}$,
$\Omega(\mathbf{X}^{m+2}) = \sum_{j=0}^{m-1} I(X_{j+2}; X_j)$. -/
theorem oInfoRV_markovChainPMF (m : ℕ) (p0 : PMF α) (K : ℕ → α → PMF α) :
    let P := (markovChainPMF (m + 2) p0 K).toMeasure
    oInfoRV (fun (j : Fin (m + 2)) (x : Fin (m + 2) → α) ↦ x j) P =
      ∑ j : Fin m,
        (mutualInfoRV (fun x : Fin (m + 2) → α ↦ x j.succ.succ)
          (fun x : Fin (m + 2) → α ↦ x j.castSucc.castSucc) P).toReal := by
  induction m with
  | zero =>
    intro P
    rw [oInfoRV_two_eq_zero (fun _ ↦ Measurable.of_discrete.aemeasurable),
      Finset.univ_eq_empty, Finset.sum_empty]
  | succ k ih =>
    intro P
    let P' := (markovChainPMF (k + 2) p0 K).toMeasure
    have hX : ∀ i : Fin (k + 3), AEMeasurable (fun x : Fin (k + 3) → α ↦ x i) P :=
      fun _ ↦ Measurable.of_discrete.aemeasurable
    have hleaf := oInfoRV_leaf_attach hX (Fin.last (k + 1))
      (condMutualInfoRVReal_markovChain_last (k + 1) p0 K)
    have hmarg : P.map (fun x (i : Fin (k + 2)) ↦ x i.castSucc) = P' := by
      have hm := PMF.toMeasure_map
        (f := fun (x : Fin (k + 3) → α) (i : Fin (k + 2)) ↦ x i.castSucc)
        (markovChainPMF (k + 3) p0 K) Measurable.of_discrete
      rw [markovChainPMF_init_marginal] at hm
      exact hm
    have hinit_o : oInfoRV (fun (i : Fin (k + 2)) (x : Fin (k + 3) → α) ↦ x i.castSucc) P =
        oInfoRV (fun (i : Fin (k + 2)) (u : Fin (k + 2) → α) ↦ u i) P' := by
      change oInfoRV (fun (i : Fin (k + 2)) (x : Fin (k + 3) → α) ↦ x i.castSucc)
          (markovChainPMF (k + 3) p0 K).toMeasure = _
      rw [oInfoRV_def, oInfoRV_def, jointEntropyRV_def, jointEntropyRV_def,
        shannonEntropyRVReal_def, shannonEntropyRVReal_def,
        show (P'.map (fun (u : Fin (k + 2) → α) (i : Fin (k + 2)) ↦ u i)) = P' by simp,
        hmarg]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hcomp1 : (fun x : Fin (k + 3) → α ↦ x j.castSucc) =
          (fun u : Fin (k + 2) → α ↦ u j) ∘ fun x (i : Fin (k + 2)) ↦ x i.castSucc := rfl
      have hcomp2 : (fun x : Fin (k + 3) → α ↦ deleteAt (fun i : Fin (k + 2) ↦ x i.castSucc) j) =
          (fun u : Fin (k + 2) → α ↦ deleteAt (fun i : Fin (k + 2) ↦ u i) j) ∘
            fun x (i : Fin (k + 2)) ↦ x i.castSucc := rfl
      rw [shannonEntropyRVReal_def, shannonEntropyRVReal_def,
        shannonEntropyRVReal_def, shannonEntropyRVReal_def,
        hcomp1, ← Measure.map_map Measurable.of_discrete Measurable.of_discrete, hmarg,
        hcomp2, ← Measure.map_map Measurable.of_discrete Measurable.of_discrete, hmarg]
    have hdel_eq : (fun x : Fin (k + 3) → α ↦
          deleteAt (fun i : Fin (k + 2) ↦ x i.castSucc) (Fin.last (k + 1))) =
        (deleteLastEquiv (k + 1)).symm ∘
          fun x (i : Fin (k + 1)) ↦ x i.castSucc.castSucc := rfl
    have hpair : (fun x : Fin (k + 3) → α ↦ fun i : Fin (k + 1) ↦ x i.castSucc.castSucc) =
        snocMeasurableEquiv k ∘
          fun x : Fin (k + 3) → α ↦
            (fun i : Fin k ↦ x i.castSucc.castSucc.castSucc, x (Fin.last k).castSucc.castSucc) := by
      funext x i
      simp only [Function.comp_apply, snocMeasurableEquiv_apply]
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp
      · rw [fin_snoc_castSucc_nondep]
    have hcmi_init : condMutualInfoRVReal
        (fun x : Fin (k + 3) → α ↦ x (Fin.last (k + 2)))
        (fun (x : Fin (k + 3) → α) (i : Fin k) ↦ x i.castSucc.castSucc.castSucc)
        (fun x : Fin (k + 3) → α ↦ x (Fin.last k).castSucc.castSucc) P = 0 := by
      have h2 := condMutualInfoRVReal_markovChain_twoStep k p0 K
      dsimp only at h2
      rw [condMutualInfoRVReal_comp_equiv_second (snocMeasurableEquiv k)
        Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
        Measurable.of_discrete.aemeasurable hpair] at h2
      rw [condMutualInfoRVReal_prod_right Measurable.of_discrete.aemeasurable
        Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
        Measurable.of_discrete.aemeasurable] at h2
      have hnn1 := condMutualInfoRVReal_nonneg
        (U := fun x : Fin (k + 3) → α ↦ x (Fin.last (k + 2)))
        (V := fun (x : Fin (k + 3) → α) (i : Fin k) ↦ x i.castSucc.castSucc.castSucc)
        (W := fun x : Fin (k + 3) → α ↦ x (Fin.last k).castSucc.castSucc)
        (P := P) Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
        Measurable.of_discrete.aemeasurable
      have hnn2 := condMutualInfoRVReal_nonneg
        (U := fun x : Fin (k + 3) → α ↦ x (Fin.last (k + 2)))
        (V := fun x : Fin (k + 3) → α ↦ x (Fin.last k).castSucc.castSucc)
        (W := fun x : Fin (k + 3) → α ↦
          ((fun (i : Fin k) ↦ x i.castSucc.castSucc.castSucc), x (Fin.last k).castSucc.castSucc))
        (P := P) Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
        Measurable.of_discrete.aemeasurable
      linarith
    have hmi_last :
        (mutualInfoRV (fun x : Fin (k + 3) → α ↦ x (Fin.last (k + 2)))
          (fun x : Fin (k + 3) → α ↦
            deleteAt (fun i : Fin (k + 2) ↦ x i.castSucc) (Fin.last (k + 1))) P).toReal =
        (mutualInfoRV (fun x : Fin (k + 3) → α ↦ x (Fin.last k).succ.succ)
          (fun x : Fin (k + 3) → α ↦ x (Fin.last k).castSucc.castSucc) P).toReal := by
      rw [hdel_eq, toReal_mutualInfoRV_comp_right_equiv (deleteLastEquiv (k + 1)).symm
          Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable,
        hpair, toReal_mutualInfoRV_comp_right_equiv (snocMeasurableEquiv k)
          Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable]
      exact toReal_mutualInfoRV_prod_eq_of_condMutualInfoRVReal_eq_zero
        (U := fun x : Fin (k + 3) → α ↦ x (Fin.last (k + 2)))
        (V := fun (x : Fin (k + 3) → α) (i : Fin k) ↦ x i.castSucc.castSucc.castSucc)
        (W := fun x : Fin (k + 3) → α ↦ x (Fin.last k).castSucc.castSucc)
        Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
        Measurable.of_discrete.aemeasurable hcmi_init
    dsimp only [P'] at hinit_o ih
    rw [hleaf, hinit_o, ih, Fin.sum_univ_castSucc, hmi_last]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact (mutualInfoRV_markovChain_castSucc p0 K j.succ.succ j.castSucc.castSucc).symm

/-- **Dual total correlation of a Markov chain** (Methods Eq. 35, `\label{app:markov}`):
$\mathrm{DTC}(\mathbf{X}^{m+2}) = \mathrm{TC}(\mathbf{X}^{m+2}) -
\sum_{j=0}^{m-1} I(X_{j+2}; X_j)$. -/
theorem dualTotalCorrelationRV_markovChainPMF (m : ℕ) (p0 : PMF α) (K : ℕ → α → PMF α) :
    let P := (markovChainPMF (m + 2) p0 K).toMeasure
    dualTotalCorrelationRV (fun (j : Fin (m + 2)) (x : Fin (m + 2) → α) ↦ x j) P =
      totalCorrelationRV (fun (j : Fin (m + 2)) (x : Fin (m + 2) → α) ↦ x j) P -
        ∑ j : Fin m,
          (mutualInfoRV (fun x : Fin (m + 2) → α ↦ x j.succ.succ)
            (fun x : Fin (m + 2) → α ↦ x j.castSucc.castSucc) P).toReal := by
  intro P
  have hX : ∀ i : Fin (m + 2), AEMeasurable (fun x : Fin (m + 2) → α ↦ x i) P :=
    fun _ ↦ Measurable.of_discrete.aemeasurable
  have ho := oInfoRV_eq_totalCorrelation_sub_dualTotalCorrelation hX
  have hm := oInfoRV_markovChainPMF m p0 K
  linarith

end IrreducibleMarkov

end MarkovChainClosedForm

section NaiveBayesModels

/-- Tree-structured Naive Bayes model rooted at index `0`, where $X_0$ is the latent variable
and $X_1, \dots, X_{n-1}$ are conditionally independent children of $X_0$. -/
noncomputable def naiveBayesRootPMF {α : Type*} (n : ℕ) (pLatent : PMF α) (K : ℕ → α → PMF α) :
    PMF (Fin n → α) :=
  treePMF n pLatent (fun _ hi ↦ ⟨0, hi⟩) (fun i _ ↦ K (i - 1))

/-- Naive Bayes distribution in the ordering of Methods Eq. 37 (`\label{app:naivebayes}`),
where $X_m$ (`Fin.last m`) is the latent variable and $X_0, \dots, X_{m-1}$ are conditionally
independent given $X_m$: $p(\mathbf{x}^{m+1}) = p_{X_m}(x_m) \prod_{i=0}^{m-1} K_i(x_m, x_i)$. -/
noncomputable def naiveBayesPMF {α : Type*} (m : ℕ) (pLatent : PMF α) (K : Fin m → α → PMF α) :
    PMF (Fin (m + 1) → α) :=
  pLatent.bind fun y ↦ (PMF.pi fun i : Fin m ↦ K i y).map fun u ↦ Fin.snoc u y

private def rootToLastPerm (m : ℕ) : Fin (m + 1) ≃ Fin (m + 1) where
  toFun := Fin.cases (Fin.last m) (fun i : Fin m ↦ i.castSucc)
  invFun := Fin.lastCases 0 (fun i : Fin m ↦ i.succ)
  left_inv := Fin.cases (by simp) (fun i ↦ by simp)
  right_inv := Fin.lastCases (by simp) (fun i ↦ by simp)

private lemma rootToLastPerm_symm_castSucc (m : ℕ) (i : Fin m) :
    (rootToLastPerm m).symm i.castSucc = i.succ := by
  simp [rootToLastPerm]

private lemma rootToLastPerm_symm_last (m : ℕ) :
    (rootToLastPerm m).symm (Fin.last m) = 0 := by
  simp [rootToLastPerm]

private lemma naiveBayesRootPMF_apply {α : Type*} (r : ℕ) (pLatent : PMF α)
    (K : ℕ → α → PMF α) (x : Fin (r + 1) → α) :
    naiveBayesRootPMF (r + 1) pLatent K x =
      pLatent (x 0) * ∏ i : Fin r, K i.1 (x 0) (x i.succ) := by
  let _ := Classical.decEq α
  induction r with
  | zero =>
    have htree1 : treePMF 1 pLatent (fun _ hi ↦ ⟨0, hi⟩) (fun i _ ↦ K (i - 1)) =
        pLatent.map fun a (_ : Fin 1) ↦ a := rfl
    rw [naiveBayesRootPMF, htree1, PMF.map_apply]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    refine (tsum_congr fun a ↦ ?_).trans (tsum_ite_eq (x 0) pLatent)
    by_cases ha : a = x 0
    · subst ha
      by_cases h1 : x = fun _ : Fin 1 ↦ x 0
      · rw [ite_eq_left h1, ite_eq_left rfl]
      · exact absurd (funext fun i ↦ congr_arg x (Fin.eq_zero i)) h1
    · have hne : x ≠ fun _ : Fin 1 ↦ a := fun h ↦ ha (congrFun h 0).symm
      split_ifs with h1
      · exact absurd h1 hne
      · rfl
  | succ k ih =>
    change ((naiveBayesRootPMF (k + 1) pLatent K).bind fun u ↦
      (K k (u 0)).map fun y ↦ Fin.snoc u y) x = _
    rw [snoc_bind_apply, ih, Fin.prod_univ_castSucc]
    simp only [Fin.castSucc_zero, Fin.val_castSucc, mul_assoc]
    rfl

private lemma naiveBayesPMF_apply {α : Type*} (m : ℕ) (pLatent : PMF α)
    (K : Fin m → α → PMF α) (z : Fin (m + 1) → α) :
    naiveBayesPMF m pLatent K z =
      pLatent (z (Fin.last m)) * ∏ i : Fin m, K i (z (Fin.last m)) (z i.castSucc) := by
  let _ := Classical.decEq α
  let _ := Classical.decEq (Fin m → α)
  simp only [naiveBayesPMF, PMF.bind_apply]
  refine (tsum_congr fun y ↦ ?_).trans
    (tsum_ite_eq (z (Fin.last m)) (fun y ↦ pLatent y * ∏ i : Fin m, K i y (z i.castSucc)))
  by_cases hy : y = z (Fin.last m)
  · subst hy
    simp only [↓reduceIte, PMF.map_apply]
    congr 1
    refine (tsum_congr fun u ↦ ?_).trans
      (tsum_ite_eq (fun i : Fin m ↦ z i.castSucc)
        (fun u ↦ PMF.pi (fun i : Fin m ↦ K i (z (Fin.last m))) u))
    by_cases hu : u = fun i : Fin m ↦ z i.castSucc
    · subst hu
      have hsnoc : Fin.snoc (fun i : Fin m ↦ z i.castSucc) (z (Fin.last m)) = z :=
        Fin.snoc_init_self z
      simp [hsnoc, PMF.pi_apply]
    · have hne : z ≠ Fin.snoc u (z (Fin.last m)) := fun h ↦ hu (funext fun i ↦ by
        simpa [fin_snoc_castSucc_nondep] using (congrFun h i.castSucc).symm)
      simp [hu, hne]
  · simp only [hy, ↓reduceIte, PMF.map_apply]
    have hne : ∀ u : Fin m → α, z ≠ Fin.snoc u y := fun u h ↦ hy (by
      simpa [Fin.snoc_last (α := fun _ ↦ α)] using (congrFun h (Fin.last m)).symm)
    simp [hne]

private lemma naiveBayesRoot_eq_naiveBayes_apply {α : Type*} (m : ℕ) (pLatent : PMF α)
    (K : Fin m → α → PMF α) (z : Fin (m + 1) → α) :
    naiveBayesRootPMF (m + 1) pLatent
      (fun idx ↦ if h : idx < m then K ⟨idx, h⟩ else fun _ ↦ pLatent)
      (fun j ↦ z (rootToLastPerm m j)) = naiveBayesPMF m pLatent K z := by
  rw [naiveBayesRootPMF_apply, naiveBayesPMF_apply]
  have hx0_zero : z (rootToLastPerm m 0) = z (Fin.last m) := by simp [rootToLastPerm]
  rw [hx0_zero]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hx0_succ : z (rootToLastPerm m i.succ) = z i.castSucc := by simp [rootToLastPerm]
  simp [i.isLt, hx0_succ]

private lemma map_rootToLastPerm_naiveBayesRoot {α : Type*} (m : ℕ) (pLatent : PMF α)
    (K : Fin m → α → PMF α) :
    (naiveBayesRootPMF (m + 1) pLatent
      (fun idx ↦ if h : idx < m then K ⟨idx, h⟩ else fun _ ↦ pLatent)).map
      (fun x i ↦ x ((rootToLastPerm m).symm i)) =
    naiveBayesPMF m pLatent K := by
  let _ := Classical.decEq (Fin (m + 1) → α)
  ext z
  rw [PMF.map_apply]
  let x0 : Fin (m + 1) → α := fun j ↦ z (rootToLastPerm m j)
  have htsum :
      (∑' x : Fin (m + 1) → α,
        if z = fun i ↦ x ((rootToLastPerm m).symm i) then
          naiveBayesRootPMF (m + 1) pLatent
            (fun idx ↦ if h : idx < m then K ⟨idx, h⟩ else fun _ ↦ pLatent) x
        else 0) =
      ∑' x : Fin (m + 1) → α,
        if x = x0 then
          naiveBayesRootPMF (m + 1) pLatent
            (fun idx ↦ if h : idx < m then K ⟨idx, h⟩ else fun _ ↦ pLatent) x0
        else 0 := by
    refine tsum_congr fun x ↦ ?_
    by_cases hx : x = x0
    · subst hx
      have hz : z = fun i ↦ x0 ((rootToLastPerm m).symm i) := by
        funext i; simp [x0]
      simp [hz]
    · have hne : z ≠ fun i ↦ x ((rootToLastPerm m).symm i) := by
        intro h; apply hx; funext j; simp [x0, congrFun h (rootToLastPerm m j)]
      simp [hx, hne]
  rw [htsum, tsum_ite_eq x0, naiveBayesRoot_eq_naiveBayes_apply]

private lemma naiveBayesRootPMF_init_marginal {α : Type*} (k : ℕ) (pLatent : PMF α)
    (K : ℕ → α → PMF α) :
    (naiveBayesRootPMF (k + 2) pLatent K).map (fun x (i : Fin (k + 1)) ↦ x i.castSucc) =
      naiveBayesRootPMF (k + 1) pLatent K :=
  treePMF_init_marginal (k + 1) pLatent _ _

attribute [local irreducible] treePMF

variable {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]

private lemma totalCorrelationRV_naiveBayesRootPMF (r : ℕ) (pLatent : PMF α)
    (K' : ℕ → α → PMF α) :
    let Pr := (naiveBayesRootPMF (r + 1) pLatent K').toMeasure
    totalCorrelationRV (fun (j : Fin (r + 1)) (x : Fin (r + 1) → α) ↦ x j) Pr =
      ∑ i : Fin r,
        (mutualInfoRV (fun x : Fin (r + 1) → α ↦ x i.succ)
          (fun x : Fin (r + 1) → α ↦ x 0) Pr).toReal := by
  induction r with
  | zero =>
    intro Pr
    have hconst : (fun (x : Fin 1 → α) (j : Fin 1) ↦ x j) =
        (MeasurableEquiv.funUnique (Fin 1) α).symm ∘ fun x : Fin 1 → α ↦ x 0 := by
      funext x j; simp [Fin.eq_zero j]
    rw [totalCorrelationRV_def, jointEntropyRV_def, Fin.sum_univ_one,
      hconst, shannonEntropyRVReal_comp_equiv _ Measurable.of_discrete.aemeasurable,
      Finset.univ_eq_empty, Finset.sum_empty]
    ring
  | succ k ih =>
    intro Pr
    let Pk := (naiveBayesRootPMF (k + 1) pLatent K').toMeasure
    have hmarg : Pr.map (fun x (i : Fin (k + 1)) ↦ x i.castSucc) = Pk := by
      have hm := PMF.toMeasure_map
        (f := fun (x : Fin (k + 2) → α) (i : Fin (k + 1)) ↦ x i.castSucc)
        (naiveBayesRootPMF (k + 2) pLatent K') Measurable.of_discrete
      rw [naiveBayesRootPMF_init_marginal] at hm
      exact hm
    have hX : ∀ i : Fin (k + 2), AEMeasurable (fun x : Fin (k + 2) → α ↦ x i) Pr :=
      fun _ ↦ Measurable.of_discrete.aemeasurable
    rw [totalCorrelationRV_succ hX, Fin.sum_univ_castSucc]
    congr 1
    · have htc_init :
          totalCorrelationRV (fun (i : Fin (k + 1)) (x : Fin (k + 2) → α) ↦ x i.castSucc) Pr =
          totalCorrelationRV (fun (j : Fin (k + 1)) (u : Fin (k + 1) → α) ↦ u j) Pk := by
        rw [totalCorrelationRV_def, totalCorrelationRV_def, jointEntropyRV_def, jointEntropyRV_def,
          shannonEntropyRVReal_def, shannonEntropyRVReal_def,
          show (Pk.map (fun (u : Fin (k + 1) → α) (j : Fin (k + 1)) ↦ u j)) = Pk by simp,
          hmarg]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hcomp : (fun x : Fin (k + 2) → α ↦ x j.castSucc) =
            (fun u : Fin (k + 1) → α ↦ u j) ∘ fun x (i : Fin (k + 1)) ↦ x i.castSucc := rfl
        rw [shannonEntropyRVReal_def, shannonEntropyRVReal_def,
          hcomp, ← Measure.map_map Measurable.of_discrete Measurable.of_discrete, hmarg]
      dsimp only [Pk] at htc_init ih
      rw [htc_init, ih]
      refine Finset.sum_congr rfl fun (i : Fin k) _ ↦ ?_
      exact (toReal_mutualInfoRV_map_eq Measurable.of_discrete hmarg
        (U₂ := fun u : Fin (k + 1) → α ↦ u i.succ) (V₂ := fun u : Fin (k + 1) → α ↦ u 0)
        Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
        Measurable.of_discrete Measurable.of_discrete rfl rfl).symm
    · let eCons := (@MeasurableEquiv.prodComm (Fin k → α) α _ _).trans (consMeasurableEquiv k)
      have hpair : (fun x (i : Fin (k + 1)) ↦ x i.castSucc) =
          eCons ∘ fun x : Fin (k + 2) → α ↦
            (fun i : Fin k ↦ x i.succ.castSucc, x 0) := by
        funext x i
        refine Fin.cases ?_ (fun j ↦ ?_) i <;> rfl
      have hcmi_tree : condMutualInfoRVReal
          (fun x : Fin (k + 2) → α ↦ x (Fin.last (k + 1)))
          (fun x (i : Fin (k + 1)) ↦ x i.castSucc)
          (fun x : Fin (k + 2) → α ↦ x 0) Pr = 0 :=
        condMutualInfoRVReal_treePMF_last k pLatent (fun _ hi ↦ ⟨0, hi⟩) (fun i _ ↦ K' (i - 1))
      have hcmi_init : condMutualInfoRVReal
          (fun x : Fin (k + 2) → α ↦ x (Fin.last (k + 1)))
          (fun (x : Fin (k + 2) → α) (i : Fin k) ↦ x i.succ.castSucc)
          (fun x : Fin (k + 2) → α ↦ x 0) Pr = 0 := by
        rw [condMutualInfoRVReal_comp_equiv_second eCons
          Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
          Measurable.of_discrete.aemeasurable hpair] at hcmi_tree
        rw [condMutualInfoRVReal_prod_right Measurable.of_discrete.aemeasurable
          Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
          Measurable.of_discrete.aemeasurable] at hcmi_tree
        have hnn1 := condMutualInfoRVReal_nonneg
          (U := fun x : Fin (k + 2) → α ↦ x (Fin.last (k + 1)))
          (V := fun (x : Fin (k + 2) → α) (i : Fin k) ↦ x i.succ.castSucc)
          (W := fun x : Fin (k + 2) → α ↦ x 0)
          (P := Pr) Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
          Measurable.of_discrete.aemeasurable
        have hnn2 := condMutualInfoRVReal_nonneg
          (U := fun x : Fin (k + 2) → α ↦ x (Fin.last (k + 1)))
          (V := fun x : Fin (k + 2) → α ↦ x 0)
          (W := fun x : Fin (k + 2) → α ↦ ((fun (i : Fin k) ↦ x i.succ.castSucc), x 0))
          (P := Pr) Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
          Measurable.of_discrete.aemeasurable
        linarith
      rw [hpair, toReal_mutualInfoRV_comp_right_equiv eCons
        Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable]
      exact toReal_mutualInfoRV_prod_eq_of_condMutualInfoRVReal_eq_zero
        (U := fun x : Fin (k + 2) → α ↦ x (Fin.last (k + 1)))
        (V := fun (x : Fin (k + 2) → α) (i : Fin k) ↦ x i.succ.castSucc)
        (W := fun x : Fin (k + 2) → α ↦ x 0)
        Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
        Measurable.of_discrete.aemeasurable hcmi_init

/-- **Total correlation of a Naive Bayes model** (Methods Eq. 40, `\label{app:naivebayes}`):
for a Naive Bayes model with latent variable $X_m$ and features $X_0, \dots, X_{m-1}$,
$\mathrm{TC}(\mathbf{X}^{m+1}) = \sum_{i=0}^{m-1} I(X_i; X_m)$. -/
theorem totalCorrelationRV_naiveBayesPMF (m : ℕ) (pLatent : PMF α) (K : Fin m → α → PMF α) :
    let P := (naiveBayesPMF m pLatent K).toMeasure
    totalCorrelationRV (fun (j : Fin (m + 1)) (x : Fin (m + 1) → α) ↦ x j) P =
      ∑ i : Fin m,
        (mutualInfoRV (fun x : Fin (m + 1) → α ↦ x i.castSucc)
          (fun x : Fin (m + 1) → α ↦ x (Fin.last m)) P).toReal := by
  intro P
  let K' : ℕ → α → PMF α := fun idx ↦ if h : idx < m then K ⟨idx, h⟩ else fun _ ↦ pLatent
  have hmap : (naiveBayesRootPMF (m + 1) pLatent K').toMeasure.map
      (fun x i ↦ x ((rootToLastPerm m).symm i)) = P := by
    have hm := PMF.toMeasure_map
      (f := fun (x : Fin (m + 1) → α) (i : Fin (m + 1)) ↦ x ((rootToLastPerm m).symm i))
      (naiveBayesRootPMF (m + 1) pLatent K') Measurable.of_discrete
    exact hm.trans (congrArg PMF.toMeasure (map_rootToLastPerm_naiveBayesRoot m pLatent K))
  have htc_perm :
      totalCorrelationRV (fun (j : Fin (m + 1)) (z : Fin (m + 1) → α) ↦ z j) P =
      totalCorrelationRV (fun (j : Fin (m + 1)) (x : Fin (m + 1) → α) ↦ x j)
        (naiveBayesRootPMF (m + 1) pLatent K').toMeasure := by
    have h1 : totalCorrelationRV (fun (j : Fin (m + 1)) (z : Fin (m + 1) → α) ↦ z j) P =
        totalCorrelationRV
          (fun (j : Fin (m + 1)) (x : Fin (m + 1) → α) ↦ x ((rootToLastPerm m).symm j))
          (naiveBayesRootPMF (m + 1) pLatent K').toMeasure := by
      rw [totalCorrelationRV_def, totalCorrelationRV_def, jointEntropyRV_def, jointEntropyRV_def,
        shannonEntropyRVReal_def, shannonEntropyRVReal_def, ← hmap,
        Measure.map_map Measurable.of_discrete Measurable.of_discrete]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [shannonEntropyRVReal_def, shannonEntropyRVReal_def,
        Measure.map_map Measurable.of_discrete Measurable.of_discrete]
      rfl
    rw [h1]
    exact totalCorrelationRV_comp_equiv
      (X := fun (j : Fin (m + 1)) (x : Fin (m + 1) → α) ↦ x j)
      (P := (naiveBayesRootPMF (m + 1) pLatent K').toMeasure)
      (fun _ ↦ Measurable.of_discrete.aemeasurable) (rootToLastPerm m).symm
  rw [htc_perm, totalCorrelationRV_naiveBayesRootPMF m pLatent K']
  refine Finset.sum_congr rfl fun (i : Fin m) _ ↦ ?_
  have hi : (fun z : Fin (m + 1) → α ↦ z i.castSucc) ∘
      (fun x (j : Fin (m + 1)) ↦ x ((rootToLastPerm m).symm j)) =
      fun x : Fin (m + 1) → α ↦ x i.succ := by
    funext x; simp only [Function.comp_apply, rootToLastPerm_symm_castSucc]
  have hlast : (fun z : Fin (m + 1) → α ↦ z (Fin.last m)) ∘
      (fun x (j : Fin (m + 1)) ↦ x ((rootToLastPerm m).symm j)) =
      fun x : Fin (m + 1) → α ↦ x 0 := by
    funext x; simp only [Function.comp_apply, rootToLastPerm_symm_last]
  exact toReal_mutualInfoRV_map_eq Measurable.of_discrete hmap
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
    Measurable.of_discrete Measurable.of_discrete hi hlast

private def deleteZeroEquiv {β : Type*} [MeasurableSpace β] (k : ℕ) :
    ({i : Fin (k + 1) // i ≠ 0} → β) ≃ᵐ (Fin k → β) :=
  (MeasurableEquiv.piCongrLeft (fun _ ↦ β)
    { toFun := fun (i : Fin k) ↦ ⟨i.succ, Fin.succ_ne_zero i⟩
      invFun := fun (r : {i : Fin (k + 1) // i ≠ 0}) ↦ ⟨r.1.1 - 1, by
        have hlt := r.1.2
        have hne : r.1.1 ≠ 0 := fun h0 ↦ r.2 (Fin.ext h0)
        omega⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun r ↦ by
        ext1
        have hlt := r.1.2
        have hne : r.1.1 ≠ 0 := fun h0 ↦ r.2 (Fin.ext h0)
        exact Fin.ext (by dsimp [Fin.succ]; omega) }).symm

private lemma oInfoRV_naiveBayesRootPMF (r : ℕ) (pLatent : PMF α) (K' : ℕ → α → PMF α) :
    let Pr := (naiveBayesRootPMF (r + 1) pLatent K').toMeasure
    oInfoRV (fun (j : Fin (r + 1)) (x : Fin (r + 1) → α) ↦ x j) Pr =
      totalCorrelationRV (fun (i : Fin r) (x : Fin (r + 1) → α) ↦ x i.succ) Pr := by
  induction r with
  | zero =>
    intro Pr
    have ho0 : oInfoRV (fun (j : Fin 1) (x : Fin 1 → α) ↦ x j) Pr = 0 := by
      rw [oInfoRV_def, jointEntropyRV_def, Fintype.card_fin, Fin.sum_univ_one]
      have hdel0 : (fun (x : Fin 1 → α) ↦ deleteAt (fun j : Fin 1 ↦ x j) 0) =
          fun _ ↦ (fun k : {k : Fin 1 // k ≠ 0} ↦ absurd (Fin.eq_zero k.1) k.2) := by
        funext x k; exact absurd (Fin.eq_zero k.1) k.2
      have h0_eq : (fun (x : Fin 1 → α) ↦ x 0) =
          (MeasurableEquiv.funUnique (Fin 1) α) ∘ fun (x : Fin 1 → α) (j : Fin 1) ↦ x j := rfl
      rw [hdel0, shannonEntropyRVReal_const, h0_eq,
        shannonEntropyRVReal_comp_equiv (MeasurableEquiv.funUnique (Fin 1) α)
          Measurable.of_discrete.aemeasurable]
      push_cast; ring
    have htc0 : totalCorrelationRV (fun (i : Fin 0) (x : Fin 1 → α) ↦ x i.succ) Pr = 0 := by
      have hconst : (fun (x : Fin 1 → α) (i : Fin 0) ↦ x i.succ) =
          fun _ ↦ (Fin.elim0 : Fin 0 → α) := funext fun x ↦ funext fun i ↦ i.elim0
      rw [totalCorrelationRV_def, jointEntropyRV_def, hconst, shannonEntropyRVReal_const,
        Finset.univ_eq_empty, Finset.sum_empty]
      ring
    rw [ho0, htc0]
  | succ k ih =>
    intro Pr
    let Pk := (naiveBayesRootPMF (k + 1) pLatent K').toMeasure
    have hmarg : Pr.map (fun x (i : Fin (k + 1)) ↦ x i.castSucc) = Pk := by
      have hm := PMF.toMeasure_map
        (f := fun (x : Fin (k + 2) → α) (i : Fin (k + 1)) ↦ x i.castSucc)
        (naiveBayesRootPMF (k + 2) pLatent K') Measurable.of_discrete
      rw [naiveBayesRootPMF_init_marginal] at hm
      exact hm
    have hX : ∀ i : Fin (k + 2), AEMeasurable (fun x : Fin (k + 2) → α ↦ x i) Pr :=
      fun _ ↦ Measurable.of_discrete.aemeasurable
    have hcmi_tree : condMutualInfoRVReal
        (fun x : Fin (k + 2) → α ↦ x (Fin.last (k + 1)))
        (fun x (i : Fin (k + 1)) ↦ x i.castSucc)
        (fun x : Fin (k + 2) → α ↦ x 0) Pr = 0 :=
      condMutualInfoRVReal_treePMF_last k pLatent (fun _ hi ↦ ⟨0, hi⟩) (fun i _ ↦ K' (i - 1))
    have hleaf := oInfoRV_leaf_attach hX 0 hcmi_tree
    have hinit_o : oInfoRV (fun (i : Fin (k + 1)) (x : Fin (k + 2) → α) ↦ x i.castSucc) Pr =
        oInfoRV (fun (i : Fin (k + 1)) (u : Fin (k + 1) → α) ↦ u i) Pk := by
      rw [oInfoRV_def, oInfoRV_def, jointEntropyRV_def, jointEntropyRV_def,
        shannonEntropyRVReal_def, shannonEntropyRVReal_def,
        show (Pk.map (fun (u : Fin (k + 1) → α) (i : Fin (k + 1)) ↦ u i)) = Pk by simp,
        hmarg]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hcomp1 : (fun x : Fin (k + 2) → α ↦ x j.castSucc) =
          (fun u : Fin (k + 1) → α ↦ u j) ∘ fun x (i : Fin (k + 1)) ↦ x i.castSucc := rfl
      have hcomp2 : (fun x : Fin (k + 2) → α ↦ deleteAt (fun i : Fin (k + 1) ↦ x i.castSucc) j) =
          (fun u : Fin (k + 1) → α ↦ deleteAt (fun i : Fin (k + 1) ↦ u i) j) ∘
            fun x (i : Fin (k + 1)) ↦ x i.castSucc := rfl
      rw [shannonEntropyRVReal_def, shannonEntropyRVReal_def,
        shannonEntropyRVReal_def, shannonEntropyRVReal_def,
        hcomp1, ← Measure.map_map Measurable.of_discrete Measurable.of_discrete, hmarg,
        hcomp2, ← Measure.map_map Measurable.of_discrete Measurable.of_discrete, hmarg]
    have hdel0_eq : (fun x : Fin (k + 2) → α ↦
          deleteAt (fun i : Fin (k + 1) ↦ x i.castSucc) 0) =
        (deleteZeroEquiv k).symm ∘ fun x (i : Fin k) ↦ x i.succ.castSucc := by
      funext x
      apply (deleteZeroEquiv k).injective
      funext i
      simp [deleteZeroEquiv, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply, deleteAt_apply]
    have hmi_del0 :
        (mutualInfoRV (fun x : Fin (k + 2) → α ↦ x (Fin.last (k + 1)))
          (fun x : Fin (k + 2) → α ↦
            deleteAt (fun i : Fin (k + 1) ↦ x i.castSucc) 0) Pr).toReal =
        (mutualInfoRV (fun x : Fin (k + 2) → α ↦ x (Fin.last k).succ)
          (fun x (j : Fin (Fin.last k).1) ↦
            x (⟨j.1, j.isLt⟩ : Fin k).succ.castSucc) Pr).toReal := by
      rw [hdel0_eq, toReal_mutualInfoRV_comp_right_equiv (deleteZeroEquiv k).symm
        Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable]
      rfl
    have htc_init :
        totalCorrelationRV (fun (i : Fin k) (u : Fin (k + 1) → α) ↦ u i.succ) Pk =
        totalCorrelationRV (fun (i : Fin k) (x : Fin (k + 2) → α) ↦ x i.succ.castSucc) Pr := by
      rw [totalCorrelationRV_def, totalCorrelationRV_def, jointEntropyRV_def, jointEntropyRV_def,
        shannonEntropyRVReal_def, shannonEntropyRVReal_def, ← hmarg,
        Measure.map_map Measurable.of_discrete Measurable.of_discrete]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [shannonEntropyRVReal_def, shannonEntropyRVReal_def,
        Measure.map_map Measurable.of_discrete Measurable.of_discrete]
      rfl
    dsimp only [Pk] at hinit_o ih htc_init
    rw [hleaf, hinit_o, ih, htc_init, hmi_del0,
      totalCorrelationRV_eq_sum_prefix
        (X := fun (i : Fin k) (x : Fin (k + 2) → α) ↦ x i.succ.castSucc)
        (fun _ ↦ Measurable.of_discrete.aemeasurable),
      totalCorrelationRV_eq_sum_prefix
        (X := fun (i : Fin (k + 1)) (x : Fin (k + 2) → α) ↦ x i.succ)
        (fun _ ↦ Measurable.of_discrete.aemeasurable),
      Fin.sum_univ_castSucc]
    rfl

/-- **Closed-form O-information of a Naive Bayes distribution** (Results Eq. 8; Methods Eq. 45,
`\label{app:naivebayes}`): for a Naive Bayes distribution with latent variable $X_m$ and
features $\mathbf{X}^m = (X_0, \dots, X_{m-1})$,
$\Omega(\mathbf{X}^{m+1}) = \mathrm{TC}(\mathbf{X}^m) \ge 0$. -/
theorem oInfoRV_naiveBayesPMF (m : ℕ) (pLatent : PMF α) (K : Fin m → α → PMF α) :
    let P := (naiveBayesPMF m pLatent K).toMeasure
    oInfoRV (fun (j : Fin (m + 1)) (x : Fin (m + 1) → α) ↦ x j) P =
      totalCorrelationRV (fun (i : Fin m) (x : Fin (m + 1) → α) ↦ x i.castSucc) P := by
  intro P
  let K' : ℕ → α → PMF α := fun idx ↦ if h : idx < m then K ⟨idx, h⟩ else fun _ ↦ pLatent
  have hmap : (naiveBayesRootPMF (m + 1) pLatent K').toMeasure.map
      (fun x i ↦ x ((rootToLastPerm m).symm i)) = P := by
    have hm := PMF.toMeasure_map
      (f := fun (x : Fin (m + 1) → α) (i : Fin (m + 1)) ↦ x ((rootToLastPerm m).symm i))
      (naiveBayesRootPMF (m + 1) pLatent K') Measurable.of_discrete
    exact hm.trans (congrArg PMF.toMeasure (map_rootToLastPerm_naiveBayesRoot m pLatent K))
  have ho_perm :
      oInfoRV (fun (j : Fin (m + 1)) (z : Fin (m + 1) → α) ↦ z j) P =
      oInfoRV (fun (j : Fin (m + 1)) (x : Fin (m + 1) → α) ↦ x j)
        (naiveBayesRootPMF (m + 1) pLatent K').toMeasure := by
    have h1 : oInfoRV (fun (j : Fin (m + 1)) (z : Fin (m + 1) → α) ↦ z j) P =
        oInfoRV (fun (j : Fin (m + 1)) (x : Fin (m + 1) → α) ↦ x ((rootToLastPerm m).symm j))
          (naiveBayesRootPMF (m + 1) pLatent K').toMeasure := by
      rw [oInfoRV_def, oInfoRV_def, jointEntropyRV_def, jointEntropyRV_def,
        shannonEntropyRVReal_def, shannonEntropyRVReal_def, ← hmap,
        Measure.map_map Measurable.of_discrete Measurable.of_discrete]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hc1 : (fun z : Fin (m + 1) → α ↦ z j) ∘
          (fun x (i : Fin (m + 1)) ↦ x ((rootToLastPerm m).symm i)) =
          fun x : Fin (m + 1) → α ↦ x ((rootToLastPerm m).symm j) := rfl
      have hc2 : (fun z : Fin (m + 1) → α ↦ deleteAt (fun i : Fin (m + 1) ↦ z i) j) ∘
          (fun x (i : Fin (m + 1)) ↦ x ((rootToLastPerm m).symm i)) =
          fun x : Fin (m + 1) → α ↦
            deleteAt (fun i : Fin (m + 1) ↦ x ((rootToLastPerm m).symm i)) j := rfl
      rw [shannonEntropyRVReal_def, shannonEntropyRVReal_def,
        shannonEntropyRVReal_def, shannonEntropyRVReal_def,
        Measure.map_map Measurable.of_discrete Measurable.of_discrete, hc1,
        Measure.map_map Measurable.of_discrete Measurable.of_discrete, hc2]
    rw [h1]
    exact oInfoRV_comp_equiv
      (X := fun (j : Fin (m + 1)) (x : Fin (m + 1) → α) ↦ x j)
      (P := (naiveBayesRootPMF (m + 1) pLatent K').toMeasure)
      (fun _ ↦ Measurable.of_discrete.aemeasurable) (rootToLastPerm m).symm
  have htc_perm :
      totalCorrelationRV (fun (i : Fin m) (z : Fin (m + 1) → α) ↦ z i.castSucc) P =
      totalCorrelationRV (fun (i : Fin m) (x : Fin (m + 1) → α) ↦ x i.succ)
        (naiveBayesRootPMF (m + 1) pLatent K').toMeasure := by
    have hc : (fun (z : Fin (m + 1) → α) (i : Fin m) ↦ z i.castSucc) ∘
        (fun (x : Fin (m + 1) → α) (j : Fin (m + 1)) ↦ x ((rootToLastPerm m).symm j)) =
        fun (x : Fin (m + 1) → α) (i : Fin m) ↦ x i.succ := by
      funext x i; simp only [Function.comp_apply, rootToLastPerm_symm_castSucc]
    rw [totalCorrelationRV_def, totalCorrelationRV_def, jointEntropyRV_def, jointEntropyRV_def,
      shannonEntropyRVReal_def, shannonEntropyRVReal_def, ← hmap,
      Measure.map_map Measurable.of_discrete Measurable.of_discrete, hc]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hci : (fun z : Fin (m + 1) → α ↦ z i.castSucc) ∘
        (fun x (j : Fin (m + 1)) ↦ x ((rootToLastPerm m).symm j)) =
        fun x : Fin (m + 1) → α ↦ x i.succ := by
      funext x; simp only [Function.comp_apply, rootToLastPerm_symm_castSucc]
    rw [shannonEntropyRVReal_def, shannonEntropyRVReal_def,
      Measure.map_map Measurable.of_discrete Measurable.of_discrete, hci]
  rw [ho_perm, htc_perm, oInfoRV_naiveBayesRootPMF m pLatent K']

/-- **Dual total correlation of a Naive Bayes distribution** (Methods Eq. 44,
`\label{app:naivebayes}`):
$\mathrm{DTC}(\mathbf{X}^{m+1}) = \mathrm{TC}(\mathbf{X}^{m+1}) - \mathrm{TC}(\mathbf{X}^m)$. -/
theorem dualTotalCorrelationRV_naiveBayesPMF (m : ℕ) (pLatent : PMF α) (K : Fin m → α → PMF α) :
    let P := (naiveBayesPMF m pLatent K).toMeasure
    dualTotalCorrelationRV (fun (j : Fin (m + 1)) (x : Fin (m + 1) → α) ↦ x j) P =
      totalCorrelationRV (fun (j : Fin (m + 1)) (x : Fin (m + 1) → α) ↦ x j) P -
        totalCorrelationRV (fun (i : Fin m) (x : Fin (m + 1) → α) ↦ x i.castSucc) P := by
  intro P
  have hX : ∀ j : Fin (m + 1), AEMeasurable (fun x : Fin (m + 1) → α ↦ x j) P :=
    fun _ ↦ Measurable.of_discrete.aemeasurable
  have ho := oInfoRV_eq_totalCorrelation_sub_dualTotalCorrelation hX
  have hnb := oInfoRV_naiveBayesPMF m pLatent K
  linarith

end NaiveBayesModels

end Papers.arxiv_2610_03764

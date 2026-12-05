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

public import Papers.arxiv_2610_03764.MultivariateInfo

/-!
# O-Information in Probabilistic Graphical Models and Tree-Structured Networks

This module formalizes the conditional mutual information product chain rule, leaf-attachment
O-information increment, and tree-structured Bayesian network theorem from
Liardi et al. (`arXiv:2610.03764v1`, Results Eq. 6 and Methods Eqs. 26–31, `\label{app:graphical}`
and `\label{app:markov}`):

1. **Conditional mutual information product chain rule**:
   for discrete random variables $(X, Y, Z, W)$,
   $I(X; (Y, Z) \mid W) = I(X; Y \mid W) + I(X; Z \mid (Y, W))$
   (`condMutualInfoRVReal_prod_right`), so vanishing joint conditional mutual information implies
   vanishing marginal conditional mutual informations, $I(X; (Y, W)) = I(X; W)$
   (`toReal_mutualInfoRV_prod_eq_of_condMutualInfoRVReal_eq_zero`), and
   $I(U; (W, V) \mid Z) = I(U; W \mid Z)$ when $I(U; V \mid (W, Z)) = 0$
   (`condMutualInfoRVReal_prod_eq_of_condMutualInfoRVReal_eq_zero`).
2. **One-step O-information increment and leaf attachment**:
   If a newly attached variable $X_m$ is conditionally independent of $\mathbf{X}^m$ given a
   single parent $X_p$ ($I(X_m; \mathbf{X}^m \mid X_p) = 0$), then
   $\Omega(\mathbf{X}^{m+1}) = \Omega(\mathbf{X}^m) + I(X_m; \mathbf{X}_{-p}^m)
   \ge \Omega(\mathbf{X}^m)$.
3. **Tree-structured Bayesian networks** (Results Eq. 6; Methods Eqs. 26–30,
   `\label{app:graphical}`):
   Every tree-structured graphical model `treePMF` satisfies $\Omega(\mathbf{X}^n) \ge 0$
   (redundancy-dominated); in particular, every Markov chain `markovChainPMF` (Methods Eq. 31,
   `\label{app:markov}`) has $\Omega(\mathbf{X}^n) \ge 0$.

## Main declarations

- `Papers.arxiv_2610_03764.condMutualInfoRVReal_prod_right`,
  `Papers.arxiv_2610_03764.toReal_mutualInfoRV_prod_eq_of_condMutualInfoRVReal_eq_zero`,
  `Papers.arxiv_2610_03764.condMutualInfoRVReal_prod_eq_of_condMutualInfoRVReal_eq_zero`:
  conditional mutual information chain rules and conditional-independence invariances over product
  spaces.
- `Papers.arxiv_2610_03764.oInfoRV_succ_sub`,
  `Papers.arxiv_2610_03764.oInfoRV_leaf_attach`,
  `Papers.arxiv_2610_03764.oInfoRV_le_of_leaf_attach`: general one-step O-information increment
  and nonnegative leaf-attachment identity.
- `Papers.arxiv_2610_03764.treePMF`,
  `Papers.arxiv_2610_03764.oInfoRV_nonneg_of_treePMF`: tree-structured Bayesian networks are
  redundancy-dominated ($\Omega(\mathbf{X}^n) \ge 0$, Eq. 6).
- `Papers.arxiv_2610_03764.markovChainPMF`,
  `Papers.arxiv_2610_03764.oInfoRV_nonneg_of_markovChainPMF`: Markov chain specialization
  (Methods Eq. 31).

## Source correspondence

- `main.tex` (`arXiv:2610.03764v1`):
  - Results Eq. 6 & Methods Eqs. 26–30 (`\label{app:graphical}`): `oInfoRV_leaf_attach`,
    `oInfoRV_nonneg_of_treePMF`.
  - Methods Eq. 31 (`\label{app:markov}`): `markovChainPMF`, `oInfoRV_nonneg_of_markovChainPMF`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory Set

namespace Papers.arxiv_2610_03764

section ConditionalInfoCalculus

variable {Ω α β γ δ : Type*} [MeasurableSpace Ω]
  [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
  [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
  [Fintype γ] [MeasurableSpace γ] [MeasurableSingletonClass γ]
  [Fintype δ] [MeasurableSpace δ] [MeasurableSingletonClass δ]

private lemma shannonEntropyRVReal_comp_left_inv {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → δ} (hZ : AEMeasurable Z P) (f : δ → γ) (g : γ → δ) (hgf : ∀ d, g (f d) = d) :
    shannonEntropyRVReal (f ∘ Z) P = shannonEntropyRVReal Z P := by
  have hfZ : AEMeasurable (f ∘ Z) P := Measurable.of_discrete.comp_aemeasurable hZ
  have h1 : shannonEntropyRVReal (f ∘ Z) P ≤ shannonEntropyRVReal Z P :=
    shannonEntropyRVReal_comp_le hZ (Measurable.of_discrete (f := f))
  have h2 : shannonEntropyRVReal (g ∘ (f ∘ Z)) P ≤ shannonEntropyRVReal (f ∘ Z) P :=
    shannonEntropyRVReal_comp_le hfZ (Measurable.of_discrete (f := g))
  have hgfZ : g ∘ (f ∘ Z) = Z := funext fun ω ↦ hgf (Z ω)
  rw [hgfZ] at h2
  exact le_antisymm h1 h2

private lemma condEntropyRVReal_comp_left_inv_right {U : Ω → α} {W : Ω → γ} {Z : Ω → δ}
    {P : Measure Ω} [IsProbabilityMeasure P] (f : δ → γ) (g : γ → δ) (hgf : ∀ d, g (f d) = d)
    (hU : AEMeasurable U P) (hZ : AEMeasurable Z P) (hW : W = f ∘ Z) :
    condEntropyRVReal U W P = condEntropyRVReal U Z P := by
  subst hW
  have hfZ : AEMeasurable (f ∘ Z) P := Measurable.of_discrete.comp_aemeasurable hZ
  have hsub1 := shannonEntropyRVReal_prod_eq_right hU hfZ
  have hsub2 := shannonEntropyRVReal_prod_eq_right hU hZ
  have h1 : shannonEntropyRVReal (fun ω ↦ (U ω, (f ∘ Z) ω)) P =
      shannonEntropyRVReal (fun ω ↦ (U ω, Z ω)) P :=
    shannonEntropyRVReal_comp_left_inv (hU.prodMk hZ) (Prod.map id f) (Prod.map id g)
      fun ⟨a, d⟩ ↦ Prod.ext rfl (hgf d)
  have h2 : shannonEntropyRVReal (f ∘ Z) P = shannonEntropyRVReal Z P :=
    shannonEntropyRVReal_comp_left_inv hZ f g hgf
  linarith

private lemma condMutualInfoRVReal_comp_left_inv_third {U : Ω → α} {V : Ω → β}
    {W : Ω → γ} {Z : Ω → δ} {P : Measure Ω} [IsProbabilityMeasure P]
    (f : δ → γ) (g : γ → δ) (hgf : ∀ d, g (f d) = d)
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) (hZ : AEMeasurable Z P) (hW : W = f ∘ Z) :
    condMutualInfoRVReal U V W P = condMutualInfoRVReal U V Z P := by
  subst hW
  have hc1 := condEntropyRVReal_comp_left_inv_right f g hgf hU hZ rfl
  have hc2 := condEntropyRVReal_comp_left_inv_right f g hgf hV hZ rfl
  have hc3 := condEntropyRVReal_comp_left_inv_right f g hgf (hU.prodMk hV) hZ rfl
  calc condMutualInfoRVReal U V (f ∘ Z) P
      = condEntropyRVReal U (f ∘ Z) P + condEntropyRVReal V (f ∘ Z) P -
          condEntropyRVReal (fun ω ↦ (U ω, V ω)) (f ∘ Z) P :=
        condMutualInfoRVReal_def U V (f ∘ Z) P
    _ = condEntropyRVReal U Z P + condEntropyRVReal V Z P -
          condEntropyRVReal (fun ω ↦ (U ω, V ω)) Z P := by
        linear_combination hc1 + hc2 - hc3
    _ = condMutualInfoRVReal U V Z P :=
        (condMutualInfoRVReal_def U V Z P).symm

omit [MeasurableSingletonClass δ] in
private lemma condMutualInfoRVReal_comp_equiv_second {U : Ω → α} {V : Ω → β}
    {W : Ω → γ} {Z : Ω → δ} {P : Measure Ω} (e : δ ≃ᵐ β)
    (hU : AEMeasurable U P) (hZ : AEMeasurable Z P) (hW : AEMeasurable W P) (hV : V = e ∘ Z) :
    condMutualInfoRVReal U V W P = condMutualInfoRVReal U Z W P := by
  subst hV
  have hc1 := condEntropyRVReal_comp_equiv_left e hZ hW
  have hc2 := condEntropyRVReal_comp_equiv_left
    ((MeasurableEquiv.refl α).prodCongr e) (hU.prodMk hZ) hW
  change condEntropyRVReal (fun ω ↦ (U ω, (e ∘ Z) ω)) W P =
    condEntropyRVReal (fun ω ↦ (U ω, Z ω)) W P at hc2
  calc condMutualInfoRVReal U (e ∘ Z) W P
      = condEntropyRVReal U W P + condEntropyRVReal (e ∘ Z) W P -
          condEntropyRVReal (fun ω ↦ (U ω, (e ∘ Z) ω)) W P :=
        condMutualInfoRVReal_def U (e ∘ Z) W P
    _ = condEntropyRVReal U W P + condEntropyRVReal Z W P -
          condEntropyRVReal (fun ω ↦ (U ω, Z ω)) W P :=
        congr_arg₂ (fun a b ↦ condEntropyRVReal U W P + a - b) hc1 hc2
    _ = condMutualInfoRVReal U Z W P :=
        (condMutualInfoRVReal_def U Z W P).symm

private lemma toReal_mutualInfoRV_comp_equiv_right {Ω' α' β' δ' : Type*}
    [MeasurableSpace Ω'] [Finite α'] [MeasurableSpace α'] [MeasurableSingletonClass α']
    [Finite β'] [MeasurableSpace β'] [MeasurableSingletonClass β']
    [Finite δ'] [MeasurableSpace δ'] [MeasurableSingletonClass δ']
    {U : Ω' → α'} {V : Ω' → β'} {Z : Ω' → δ'}
    {P : Measure Ω'} [IsProbabilityMeasure P] (e : δ' ≃ᵐ β')
    (hU : AEMeasurable U P) (hZ : AEMeasurable Z P) (hV : V = e ∘ Z) :
    (mutualInfoRV U V P).toReal = (mutualInfoRV U Z P).toReal := by
  let _ := Fintype.ofFinite α'
  let _ := Fintype.ofFinite β'
  let _ := Fintype.ofFinite δ'
  subst hV
  have heZ : AEMeasurable (e ∘ Z) P := e.measurable.comp_aemeasurable hZ
  have hc := condEntropyRVReal_comp_equiv_right e hU hZ
  change condEntropyRVReal U (e ∘ Z) P = condEntropyRVReal U Z P at hc
  calc (mutualInfoRV U (e ∘ Z) P).toReal
      = shannonEntropyRVReal U P - condEntropyRVReal U (e ∘ Z) P :=
        toReal_mutualInfoRV_eq_sub_condEntropyRVReal hU heZ
    _ = shannonEntropyRVReal U P - condEntropyRVReal U Z P :=
        congr_arg (fun a ↦ shannonEntropyRVReal U P - a) hc
    _ = (mutualInfoRV U Z P).toReal :=
        (toReal_mutualInfoRV_eq_sub_condEntropyRVReal hU hZ).symm

private def prodAssocRightMeasurableEquiv (X Y Z : Type*)
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] :
    (X × Y) × Z ≃ᵐ Y × (X × Z) where
  toFun := fun p ↦ (p.1.2, (p.1.1, p.2))
  invFun := fun q ↦ ((q.2.1, q.1), q.2.2)
  left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
  right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl
  measurable_toFun := measurable_fst.snd.prodMk (measurable_fst.fst.prodMk measurable_snd)
  measurable_invFun := (measurable_snd.fst.prodMk measurable_fst).prodMk measurable_snd.snd

/-- Chain rule for discrete conditional mutual information:
$I(U; (V_1, V_2) \mid W) = I(U; V_1 \mid W) + I(U; V_2 \mid (V_1, W))$. -/
theorem condMutualInfoRVReal_prod_right {U : Ω → α} {V1 : Ω → β} {V2 : Ω → γ} {W : Ω → δ}
    {P : Measure Ω} [IsFiniteMeasure P] (hU : AEMeasurable U P) (hV1 : AEMeasurable V1 P)
    (hV2 : AEMeasurable V2 P) (hW : AEMeasurable W P) :
    condMutualInfoRVReal U (fun ω ↦ (V1 ω, V2 ω)) W P =
      condMutualInfoRVReal U V1 W P + condMutualInfoRVReal U V2 (fun ω ↦ (V1 ω, W ω)) P := by
  rw [condMutualInfoRVReal_eq_cond_sub hU (hV1.prodMk hV2) hW,
    condMutualInfoRVReal_eq_cond_sub hU hV1 hW,
    condMutualInfoRVReal_eq_cond_sub hU hV2 (hV1.prodMk hW)]
  have heq : condEntropyRVReal U (fun ω ↦ ((V1 ω, V2 ω), W ω)) P =
      condEntropyRVReal U (fun ω ↦ (V2 ω, (V1 ω, W ω))) P :=
    (condEntropyRVReal_comp_equiv_right
      (prodAssocRightMeasurableEquiv β γ δ) hU ((hV1.prodMk hV2).prodMk hW)).symm
  linarith

/-- Marginalization (contraction) of conditional independence:
$I(U; (V_1, V_2) \mid W) = 0 \implies I(U; V_1 \mid W) = 0$. -/
theorem condMutualInfoRVReal_left_of_prod_right_eq_zero {U : Ω → α} {V1 : Ω → β} {V2 : Ω → γ}
    {W : Ω → δ} {P : Measure Ω} [IsProbabilityMeasure P] (hU : AEMeasurable U P)
    (hV1 : AEMeasurable V1 P) (hV2 : AEMeasurable V2 P) (hW : AEMeasurable W P)
    (h0 : condMutualInfoRVReal U (fun ω ↦ (V1 ω, V2 ω)) W P = 0) :
    condMutualInfoRVReal U V1 W P = 0 := by
  have hchain := condMutualInfoRVReal_prod_right hU hV1 hV2 hW
  have h1 := condMutualInfoRVReal_nonneg hU hV1 hW
  have h2 := condMutualInfoRVReal_nonneg hU hV2 (hV1.prodMk hW)
  linarith

/-- Weak union of conditional independence:
$I(U; (V_1, V_2) \mid W) = 0 \implies I(U; V_2 \mid (V_1, W)) = 0$. -/
theorem condMutualInfoRVReal_right_of_prod_right_eq_zero {U : Ω → α} {V1 : Ω → β} {V2 : Ω → γ}
    {W : Ω → δ} {P : Measure Ω} [IsProbabilityMeasure P] (hU : AEMeasurable U P)
    (hV1 : AEMeasurable V1 P) (hV2 : AEMeasurable V2 P) (hW : AEMeasurable W P)
    (h0 : condMutualInfoRVReal U (fun ω ↦ (V1 ω, V2 ω)) W P = 0) :
    condMutualInfoRVReal U V2 (fun ω ↦ (V1 ω, W ω)) P = 0 := by
  have hchain := condMutualInfoRVReal_prod_right hU hV1 hV2 hW
  have h1 := condMutualInfoRVReal_nonneg hU hV1 hW
  have h2 := condMutualInfoRVReal_nonneg hU hV2 (hV1.prodMk hW)
  linarith

/-- Chain rule for mutual information: $I(U; (V, W)) = I(U; W) + I(U; V \mid W)$. -/
theorem toReal_mutualInfoRV_prod_eq_add_condMutualInfoRVReal {U : Ω → α} {V : Ω → β} {W : Ω → γ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hW : AEMeasurable W P) :
    (mutualInfoRV U (fun ω ↦ (V ω, W ω)) P).toReal =
      (mutualInfoRV U W P).toReal + condMutualInfoRVReal U V W P := by
  rw [toReal_mutualInfoRV_eq_sub_condEntropyRVReal hU (hV.prodMk hW),
    toReal_mutualInfoRV_eq_sub_condEntropyRVReal hU hW,
    condMutualInfoRVReal_eq_cond_sub hU hV hW]
  ring

/-- Conditional independence invariant for mutual information:
$I(U; V \mid W) = 0 \implies I(U; (V, W)) = I(U; W)$. -/
theorem toReal_mutualInfoRV_prod_eq_of_condMutualInfoRVReal_eq_zero {U : Ω → α} {V : Ω → β}
    {W : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P] (hU : AEMeasurable U P)
    (hV : AEMeasurable V P) (hW : AEMeasurable W P)
    (h0 : condMutualInfoRVReal U V W P = 0) :
    (mutualInfoRV U (fun ω ↦ (V ω, W ω)) P).toReal = (mutualInfoRV U W P).toReal := by
  rw [toReal_mutualInfoRV_prod_eq_add_condMutualInfoRVReal hU hV hW, h0, add_zero]

/-- Conditional independence invariant for conditional mutual information:
$I(U; V \mid (W, Z)) = 0 \implies I(U; (W, V) \mid Z) = I(U; W \mid Z)$. -/
theorem condMutualInfoRVReal_prod_eq_of_condMutualInfoRVReal_eq_zero {U : Ω → α} {V : Ω → β}
    {W : Ω → γ} {Z : Ω → δ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) (hW : AEMeasurable W P)
    (hZ : AEMeasurable Z P) (h0 : condMutualInfoRVReal U V (fun ω ↦ (W ω, Z ω)) P = 0) :
    condMutualInfoRVReal U (fun ω ↦ (W ω, V ω)) Z P = condMutualInfoRVReal U W Z P := by
  rw [condMutualInfoRVReal_prod_right hU hW hV hZ, h0, add_zero]

end ConditionalInfoCalculus

section LeafAttachment

variable {Ω α : Type*} [MeasurableSpace Ω]
  [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]

private lemma condMutualInfoRVReal_sub_eq_of_zero {m : ℕ} {p : Fin m} {U : Ω → α} {V : Ω → α}
    {W : Ω → ({k : Fin m // k ≠ p} → α)} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) (hW : AEMeasurable W P)
    (h0 : condMutualInfoRVReal U W V P = 0) :
    condMutualInfoRVReal V U W P =
      (mutualInfoRV U V P).toReal - (mutualInfoRV U W P).toReal := by
  have hcmi := h0
  rw [condMutualInfoRVReal_eq_cond_sub hU hW hV] at hcmi
  have hc_swap := condEntropyRVReal_comp_equiv_right
    (@MeasurableEquiv.prodComm ({k : Fin m // k ≠ p} → α) α _ _) hU (hW.prodMk hV)
  change condEntropyRVReal U (fun ω ↦ (V ω, W ω)) P =
    condEntropyRVReal U (fun ω ↦ (W ω, V ω)) P at hc_swap
  have h1 := condMutualInfoRVReal_comm hV hU hW
  have h2 := condMutualInfoRVReal_eq_cond_sub hU hV hW
  have h3 := toReal_mutualInfoRV_eq_sub_condEntropyRVReal hU hV
  have h4 := toReal_mutualInfoRV_eq_sub_condEntropyRVReal hU hW
  linarith

private lemma real_succ_sub_alg {lhs1 lhs2 rhs1 rhs2 hU hV hUV sum0 sum1 sum2 : ℝ}
    (h1 : lhs1 = hV - sum1) (h2 : lhs2 = rhs2 - sum2)
    (h3 : rhs1 = hU + hV - hUV) (h4 : hUV = hU + rhs2) (h5 : sum0 = sum1 - sum2) :
    lhs1 - lhs2 = rhs1 - sum0 := by
  linear_combination h1 - h2 - h3 + h4 + h5

private lemma real_leaf_attach_alg {a b mi_init mi_p mi_del sum_j cmi_p : ℝ}
    (hrec : a - b = mi_init - sum_j) (hmi : mi_init = mi_p)
    (hsum : sum_j = cmi_p) (hcmi : cmi_p = mi_p - mi_del) :
    a = b + mi_del := by
  linear_combination hrec + hmi - hsum - hcmi

/-- General one-step recursion for O-information when adjoining a new variable $X_m$:
$\Omega(\mathbf{X}^{m+1}) - \Omega(\mathbf{X}^m) =
  I(X_m; \mathbf{X}^m) - \sum_{j=0}^{m-1} I(X_j; X_m \mid \mathbf{X}_{-j}^m)$. -/
theorem oInfoRV_succ_sub {m : ℕ} {X : Fin (m + 1) → Ω → α} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : ∀ i, AEMeasurable (X i) P) :
    oInfoRV X P - oInfoRV (fun (i : Fin m) ω ↦ X i.castSucc ω) P =
      (mutualInfoRV (X (Fin.last m)) (fun ω (i : Fin m) ↦ X i.castSucc ω) P).toReal -
        ∑ j : Fin m, condMutualInfoRVReal (X j.castSucc) (X (Fin.last m))
          (fun ω ↦ deleteAt (fun i : Fin m ↦ X i.castSucc ω) j) P := by
  let X' : Fin m → Ω → α := fun i ↦ X i.castSucc
  have hX' : ∀ i, AEMeasurable (X' i) P := fun i ↦ hX i.castSucc
  have hinit : AEMeasurable (fun ω (i : Fin m) ↦ X' i ω) P := AEMeasurable.of_eval hX'
  have hstep : oInfoRV X P - oInfoRV X' P =
      dualTotalCorrelationRV X' P - condDualTotalCorrelationRV X' (X (Fin.last m)) P := by
    rw [oInfoRV_eq_totalCorrelation_init_sub_condDTC hX,
      oInfoRV_eq_totalCorrelation_sub_dualTotalCorrelation hX']
    ring
  have hprodL := shannonEntropyRVReal_prod_eq_left (hX (Fin.last m)) hinit
  have hmi := toReal_mutualInfoRV_eq_add_sub_joint (hX (Fin.last m)) hinit
  have hsum :
      ∑ j : Fin m, condMutualInfoRVReal (X' j) (X (Fin.last m))
        (fun ω ↦ deleteAt (fun i : Fin m ↦ X' i ω) j) P =
      ∑ j : Fin m,
        (condEntropyRVReal (X' j) (fun ω ↦ deleteAt (fun i : Fin m ↦ X' i ω) j) P -
          condEntropyRVReal (X' j) (fun ω ↦ (deleteAt (fun i : Fin m ↦ X' i ω) j,
            X (Fin.last m) ω)) P) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hdelj : AEMeasurable (fun ω ↦ deleteAt (fun i : Fin m ↦ X' i ω) j) P :=
      AEMeasurable.of_eval fun k ↦ hX' k.1
    have hc_swap := condEntropyRVReal_comp_equiv_right
      (@MeasurableEquiv.prodComm ({k : Fin m // k ≠ j} → α) α _ _) (hX' j)
      (hdelj.prodMk (hX (Fin.last m)))
    change condEntropyRVReal (X' j)
      (fun ω ↦ (X (Fin.last m) ω, deleteAt (fun i : Fin m ↦ X' i ω) j)) P =
      condEntropyRVReal (X' j)
      (fun ω ↦ (deleteAt (fun i : Fin m ↦ X' i ω) j, X (Fin.last m) ω)) P at hc_swap
    have hsub := condMutualInfoRVReal_eq_cond_sub (hX' j) (hX (Fin.last m)) hdelj
    exact hsub.trans (congr_arg (fun a ↦ condEntropyRVReal (X' j)
      (fun ω ↦ deleteAt (fun i : Fin m ↦ X' i ω) j) P - a) hc_swap)
  rw [Finset.sum_sub_distrib] at hsum
  change oInfoRV X P - oInfoRV X' P =
    (mutualInfoRV (X (Fin.last m)) (fun ω (i : Fin m) ↦ X' i ω) P).toReal -
      ∑ j : Fin m, condMutualInfoRVReal (X' j) (X (Fin.last m))
        (fun ω ↦ deleteAt (fun i : Fin m ↦ X' i ω) j) P
  exact hstep.trans (real_succ_sub_alg
    (dualTotalCorrelationRV_def X' P)
    (condDualTotalCorrelationRV_def X' (X (Fin.last m)) P)
    hmi hprodL hsum)

/-- **Leaf-attachment identity**: if $X_m$ is conditionally independent of $\mathbf{X}^m$ given a
single parent $X_p$ ($I(X_m; \mathbf{X}^m \mid X_p) = 0$), then adjoining $X_m$ increases
O-information by $I(X_m; \mathbf{X}_{-p}^m) \ge 0$. -/
theorem oInfoRV_leaf_attach {m : ℕ} {X : Fin (m + 1) → Ω → α} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : ∀ i, AEMeasurable (X i) P) (p : Fin m)
    (hleaf : condMutualInfoRVReal (X (Fin.last m)) (fun ω (i : Fin m) ↦ X i.castSucc ω)
      (X p.castSucc) P = 0) :
    oInfoRV X P =
      oInfoRV (fun (i : Fin m) ω ↦ X i.castSucc ω) P +
        (mutualInfoRV (X (Fin.last m))
          (fun ω ↦ deleteAt (fun i : Fin m ↦ X i.castSucc ω) p) P).toReal := by
  let X' : Fin m → Ω → α := fun i ↦ X i.castSucc
  have hX' : ∀ i, AEMeasurable (X' i) P := fun i ↦ hX i.castSucc
  have hdelp : AEMeasurable (fun ω ↦ deleteAt (fun i : Fin m ↦ X' i ω) p) P :=
    AEMeasurable.of_eval fun k ↦ hX' k.1
  have hsplit_eq : (fun ω (i : Fin m) ↦ X' i ω) =
      (piSplitAtMeasurableEquiv p).symm ∘
        fun ω ↦ (X' p ω, deleteAt (fun i : Fin m ↦ X' i ω) p) := by
    funext ω i
    by_cases hip : i = p
    · subst hip; simp
    · simp [hip]
  have hleaf_pair : condMutualInfoRVReal (X (Fin.last m))
      (fun ω ↦ (X' p ω, deleteAt (fun i : Fin m ↦ X' i ω) p)) (X' p) P = 0 :=
    (condMutualInfoRVReal_comp_equiv_second (piSplitAtMeasurableEquiv p).symm
      (hX (Fin.last m)) ((hX' p).prodMk hdelp) (hX' p) hsplit_eq).symm.trans hleaf
  have hleaf_delp : condMutualInfoRVReal (X (Fin.last m))
      (fun ω ↦ deleteAt (fun i : Fin m ↦ X' i ω) p) (X' p) P = 0 := by
    have h2 := condMutualInfoRVReal_right_of_prod_right_eq_zero
      (hX (Fin.last m)) (hX' p) hdelp (hX' p) hleaf_pair
    exact (condMutualInfoRVReal_comp_left_inv_third (fun a : α ↦ (a, a)) Prod.fst
      (fun _ ↦ rfl) (hX (Fin.last m)) hdelp (hX' p) rfl).symm.trans h2
  have hmi_init :
      (mutualInfoRV (X (Fin.last m)) (fun ω (i : Fin m) ↦ X' i ω) P).toReal =
        (mutualInfoRV (X (Fin.last m)) (X' p) P).toReal := by
    have h1 := toReal_mutualInfoRV_comp_equiv_right (piSplitAtMeasurableEquiv p).symm
      (hX (Fin.last m)) ((hX' p).prodMk hdelp) hsplit_eq
    have hswap := toReal_mutualInfoRV_comp_equiv_right
      (@MeasurableEquiv.prodComm ({k : Fin m // k ≠ p} → α) α _ _)
      (hX (Fin.last m)) (hdelp.prodMk (hX' p)) rfl
    have h2 := toReal_mutualInfoRV_prod_eq_of_condMutualInfoRVReal_eq_zero
      (hX (Fin.last m)) hdelp (hX' p) hleaf_delp
    exact h1.trans (hswap.trans h2)
  have hterm_zero : ∀ j : Fin m, j ≠ p →
      condMutualInfoRVReal (X' j) (X (Fin.last m))
        (fun ω ↦ deleteAt (fun i : Fin m ↦ X' i ω) j) P = 0 := by
    intro j hjp
    have hdelj : AEMeasurable (fun ω ↦ deleteAt (fun i : Fin m ↦ X' i ω) j) P :=
      AEMeasurable.of_eval fun k ↦ hX' k.1
    let p' : {k : Fin m // k ≠ j} := ⟨p, hjp.symm⟩
    have hsubdel : AEMeasurable
        (fun ω ↦ deleteAt (fun k : {k : Fin m // k ≠ j} ↦ X' k.1 ω) p') P :=
      AEMeasurable.of_eval fun k ↦ hX' k.1.1
    let eDelJ : ({k : Fin m // k ≠ j} → α) ≃ᵐ
        α × ({k : {k : Fin m // k ≠ j} // k ≠ p'} → α) :=
      piSplitAtMeasurableEquiv p'
    let eFull : (Fin m → α) ≃ᵐ
        (α × ({k : {k : Fin m // k ≠ j} // k ≠ p'} → α)) × α :=
      { toFun := fun g ↦ (eDelJ (deleteAt g j), g j)
        invFun := fun q i ↦
          if hij : i = j then q.2
          else eDelJ.symm q.1 ⟨i, hij⟩
        left_inv := fun g ↦ by
          funext i
          by_cases hij : i = j
          · simp [hij]
          · simp [hij, eDelJ.symm_apply_apply (deleteAt g j)]
        right_inv := fun ⟨r, b⟩ ↦ by
          dsimp only
          ext1
          · have hdel : deleteAt (fun i : Fin m ↦ if hij : i = j then b
                else eDelJ.symm r ⟨i, hij⟩) j = eDelJ.symm r := by
              funext k
              simp [k.2]
            rw [hdel, eDelJ.apply_symm_apply]
          · simp
        measurable_toFun := Measurable.of_discrete
        measurable_invFun := Measurable.of_discrete }
    have hfull_eq : (fun ω (i : Fin m) ↦ X' i ω) =
        eFull.symm ∘ fun ω ↦
          ((X' p ω, deleteAt (fun k : {k : Fin m // k ≠ j} ↦ X' k.1 ω) p'), X' j ω) := by
      funext ω i
      change X' i ω = if hij : i = j then X' j ω
        else eDelJ.symm (X' p ω, deleteAt (fun k : {k : Fin m // k ≠ j} ↦ X' k.1 ω) p') ⟨i, hij⟩
      by_cases hij : i = j
      · simp [hij]
      · simp only [hij, ↓reduceDIte]
        by_cases hip : i = p
        · subst hip
          simp [eDelJ, p']
        · have hne : (⟨i, hij⟩ : {k : Fin m // k ≠ j}) ≠ p' := fun h ↦
            hip (congrArg Subtype.val h)
          simp [eDelJ, hne]
    have hleaf_reindexed : condMutualInfoRVReal (X (Fin.last m))
        (fun ω ↦ ((X' p ω, deleteAt (fun k : {k : Fin m // k ≠ j} ↦ X' k.1 ω) p'),
          X' j ω)) (X' p) P = 0 :=
      (condMutualInfoRVReal_comp_equiv_second eFull.symm (hX (Fin.last m))
        (((hX' p).prodMk hsubdel).prodMk (hX' j)) (hX' p) hfull_eq).symm.trans hleaf
    have hweak := condMutualInfoRVReal_right_of_prod_right_eq_zero
      (hX (Fin.last m)) ((hX' p).prodMk hsubdel) (hX' j) (hX' p) hleaf_reindexed
    let fInj := fun g : {k : Fin m // k ≠ j} → α ↦ (eDelJ g, (eDelJ g).1)
    let gInv := fun q : (α × ({k : {k : Fin m // k ≠ j} // k ≠ p'} → α)) × α ↦ eDelJ.symm q.1
    have hgf : ∀ g, gInv (fInj g) = g := fun g ↦ eDelJ.symm_apply_apply g
    have harg : (fun ω ↦ ((X' p ω, deleteAt (fun k : {k : Fin m // k ≠ j} ↦ X' k.1 ω) p'),
          X' p ω)) =
        fInj ∘ fun ω ↦ deleteAt (fun i : Fin m ↦ X' i ω) j := by
      funext ω
      have hdel_eq : eDelJ (deleteAt (fun i : Fin m ↦ X' i ω) j) =
          (X' p ω, deleteAt (fun k : {k : Fin m // k ≠ j} ↦ X' k.1 ω) p') := by
        ext1
        · simp [eDelJ, p']
        · funext k
          simp [eDelJ, p']
      simp [fInj, hdel_eq]
    have hlast_j : condMutualInfoRVReal (X (Fin.last m)) (X' j)
        (fun ω ↦ deleteAt (fun i : Fin m ↦ X' i ω) j) P = 0 := by
      rw [← condMutualInfoRVReal_comp_left_inv_third fInj gInv hgf
        (hX (Fin.last m)) (hX' j) hdelj harg]
      exact hweak
    exact (condMutualInfoRVReal_comm (hX' j) (hX (Fin.last m)) hdelj).trans hlast_j
  have hsum_single :
      ∑ j : Fin m, condMutualInfoRVReal (X' j) (X (Fin.last m))
        (fun ω ↦ deleteAt (fun i : Fin m ↦ X' i ω) j) P =
      condMutualInfoRVReal (X' p) (X (Fin.last m))
        (fun ω ↦ deleteAt (fun i : Fin m ↦ X' i ω) p) P :=
    Finset.sum_eq_single p (fun j _ hjp ↦ hterm_zero j hjp) (fun hp ↦ absurd (Finset.mem_univ p) hp)
  have hp_cmi := condMutualInfoRVReal_sub_eq_of_zero (hX (Fin.last m)) (hX' p) hdelp hleaf_delp
  exact real_leaf_attach_alg (oInfoRV_succ_sub hX) hmi_init hsum_single hp_cmi

/-- Nonnegativity of the O-information increment under leaf attachment:
if $I(X_m; \mathbf{X}^m \mid X_p) = 0$ for some $p : \mathrm{Fin}\,m$, then
$\Omega(\mathbf{X}^m) \le \Omega(\mathbf{X}^{m+1})$. -/
theorem oInfoRV_le_of_leaf_attach {m : ℕ} {X : Fin (m + 1) → Ω → α} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : ∀ i, AEMeasurable (X i) P) (p : Fin m)
    (hleaf : condMutualInfoRVReal (X (Fin.last m)) (fun ω (i : Fin m) ↦ X i.castSucc ω)
      (X p.castSucc) P = 0) :
    oInfoRV (fun (i : Fin m) ω ↦ X i.castSucc ω) P ≤ oInfoRV X P := by
  rw [oInfoRV_leaf_attach hX p hleaf]
  exact le_add_of_nonneg_right ENNReal.toReal_nonneg

end LeafAttachment

section TreeAndMarkovModels

variable {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]

/-- Express the real measure of a set `S` under `μ.toMeasure` as a finite sum over `γ`. -/
lemma pmf_toMeasure_real_preimage {γ : Type*} [Fintype γ] [MeasurableSpace γ]
    [MeasurableSingletonClass γ] (μ : PMF γ) (S : Set γ) [DecidablePred (· ∈ S)] :
    μ.toMeasure.real S = ∑ c : γ, if c ∈ S then (μ c).toReal else 0 := by
  rw [Measure.real, PMF.toMeasure_apply_fintype,
    ENNReal.toReal_sum fun c _ ↦ by
      by_cases hc : c ∈ S
      · simp [hc, μ.apply_ne_top]
      · simp [hc]]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  by_cases hc : c ∈ S <;> simp [hc]

/-- Pointwise evaluation of a `Fin.snoc` kernel extension
`q.bind (fun u ↦ (f u).map (Fin.snoc u))`. -/
lemma snoc_bind_apply {α : Type*} {m : ℕ} (q : PMF (Fin m → α))
    (f : (Fin m → α) → PMF α) (z : Fin (m + 1) → α) :
    (q.bind fun u ↦ (f u).map fun y ↦ Fin.snoc u y) z =
      q (fun i : Fin m ↦ z i.castSucc) * f (fun i : Fin m ↦ z i.castSucc) (z (Fin.last m)) := by
  rw [PMF.bind_apply]
  let _ := Classical.decEq (Fin m → α)
  let _ := Classical.decEq α
  refine (tsum_congr fun u ↦ ?_).trans
    (tsum_ite_eq (fun i : Fin m ↦ z i.castSucc) (fun u ↦ q u * f u (z (Fin.last m))))
  by_cases hu : u = fun i : Fin m ↦ z i.castSucc
  · subst hu
    simp only [↓reduceIte, PMF.map_apply]
    congr 1
    refine (tsum_congr fun y ↦ ?_).trans
      (tsum_ite_eq (z (Fin.last m)) (fun y ↦ f (fun i : Fin m ↦ z i.castSucc) y))
    by_cases hy : y = z (Fin.last m)
    · subst hy
      have hsnoc : Fin.snoc (fun i : Fin m ↦ z i.castSucc) (z (Fin.last m)) = z :=
        Fin.snoc_init_self z
      simp [hsnoc]
    · have hne : z ≠ Fin.snoc (fun i : Fin m ↦ z i.castSucc) y := fun h ↦
        hy (by simpa using (congrFun h (Fin.last m)).symm)
      simp [hy, hne]
  · simp only [hu, ↓reduceIte, PMF.map_apply]
    have hne : ∀ y : α, z ≠ Fin.snoc u y := fun y h ↦ hu (funext fun i ↦ by
      simpa using (congrFun h i.castSucc).symm)
    simp [hne]

/-- Sum of `ENNReal.toReal` probabilities of a `PMF` over a `Fintype` equals `1`. -/
lemma pmf_sum_toReal_eq_one {γ : Type*} [Fintype γ] (μ : PMF γ) :
    ∑ c : γ, (μ c).toReal = 1 := by
  have h := PMF.tsum_coe μ
  rw [tsum_fintype] at h
  have h2 := congr_arg ENNReal.toReal h
  rw [ENNReal.toReal_sum fun c _ ↦ μ.apply_ne_top c, ENNReal.toReal_one] at h2
  exact h2

/-- Equivalence `(Fin m → α) × α ≃ (Fin (m + 1) → α)` given by `Fin.snoc`. -/
def snocEquiv (m : ℕ) (α : Type*) : (Fin m → α) × α ≃ (Fin (m + 1) → α) where
  toFun := fun pair ↦ Fin.snoc pair.1 pair.2
  invFun := fun z ↦ (fun i : Fin m ↦ z i.castSucc, z (Fin.last m))
  left_inv := fun ⟨u, b⟩ ↦ Prod.ext (funext fun i ↦ Fin.snoc_castSucc (α := fun _ ↦ α) b u i)
    (Fin.snoc_last (α := fun _ ↦ α) b u)
  right_inv := fun z ↦ Fin.snoc_init_self z

@[simp]
lemma snocEquiv_apply (m : ℕ) (α : Type*) (pair : (Fin m → α) × α) :
    snocEquiv m α pair = Fin.snoc pair.1 pair.2 := rfl

/-- When the `(m + 1)`-st variable is generated from a Markov kernel depending only on coordinate
`p : Fin m`, its conditional mutual information with `Fin m → α` given `X_p` vanishes. -/
lemma condMutualInfoRVReal_snoc_kernel_eq_zero {m : ℕ} (q : PMF (Fin m → α))
    (p : Fin m) (K : α → PMF α) :
    let μ := q.bind fun u ↦ (K (u p)).map fun y ↦ Fin.snoc u y
    condMutualInfoRVReal
      (fun z : Fin (m + 1) → α ↦ z (Fin.last m))
      (fun z (i : Fin m) ↦ z i.castSucc)
      (fun z ↦ z p.castSucc) μ.toMeasure = 0 := by
  classical
  intro μ
  let P := μ.toMeasure
  have hU : AEMeasurable (fun z : Fin (m + 1) → α ↦ z (Fin.last m)) P :=
    Measurable.of_discrete.aemeasurable
  have hV : AEMeasurable (fun z (i : Fin m) ↦ z i.castSucc) P :=
    Measurable.of_discrete.aemeasurable
  have hW : AEMeasurable (fun z : Fin (m + 1) → α ↦ z p.castSucc) P :=
    Measurable.of_discrete.aemeasurable
  rw [condMutualInfoRVReal_eq_zero_iff hU hV hW]
  intro y u w
  have hjoint_uvw :
      P.real ((fun z : Fin (m + 1) → α ↦ z (Fin.last m)) ⁻¹' {y} ∩
        ((fun z (i : Fin m) ↦ z i.castSucc) ⁻¹' {u} ∩
          (fun z : Fin (m + 1) → α ↦ z p.castSucc) ⁻¹' {w})) =
      if u p = w then (q u).toReal * (K w y).toReal else 0 := by
    rw [pmf_toMeasure_real_preimage]
    by_cases hup : u p = w
    · simp only [hup, ↓reduceIte]
      rw [Fintype.sum_eq_single (Fin.snoc u y)]
      · have hmem : Fin.snoc u y ∈
            (fun z : Fin (m + 1) → α ↦ z (Fin.last m)) ⁻¹' {y} ∩
              ((fun z (i : Fin m) ↦ z i.castSucc) ⁻¹' {u} ∩
                (fun z : Fin (m + 1) → α ↦ z p.castSucc) ⁻¹' {w}) :=
          ⟨by simp, funext fun j ↦ Fin.snoc_castSucc (α := fun _ ↦ α) y u j,
            by simpa [Fin.snoc_castSucc] using hup⟩
        simp only [hmem, ↓reduceIte]
        change (μ (Fin.snoc u y)).toReal = (q u).toReal * (K w y).toReal
        have hμ := snoc_bind_apply q (fun u' ↦ K (u' p)) (Fin.snoc u y)
        have hinit : (fun i : Fin m ↦ (Fin.snoc (α := fun _ ↦ α) u y) i.castSucc) = u :=
          funext fun i ↦ Fin.snoc_castSucc (α := fun _ ↦ α) y u i
        rw [hinit, Fin.snoc_last, hup] at hμ
        rw [hμ, ENNReal.toReal_mul]
      · intro z hz
        have hnot : z ∉
            (fun z : Fin (m + 1) → α ↦ z (Fin.last m)) ⁻¹' {y} ∩
              ((fun z (i : Fin m) ↦ z i.castSucc) ⁻¹' {u} ∩
                (fun z : Fin (m + 1) → α ↦ z p.castSucc) ⁻¹' {w}) := by
          rintro ⟨hy, hu, _⟩
          apply hz
          funext i
          refine Fin.lastCases ?_ ?_ i
          · simpa using hy
          · intro j
            simpa using congrFun hu j
        simp only [hnot, ↓reduceIte]
    · simp only [hup, ↓reduceIte]
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      have hnot : z ∉
          (fun z : Fin (m + 1) → α ↦ z (Fin.last m)) ⁻¹' {y} ∩
            ((fun z (i : Fin m) ↦ z i.castSucc) ⁻¹' {u} ∩
              (fun z : Fin (m + 1) → α ↦ z p.castSucc) ⁻¹' {w}) := by
        rintro ⟨_, hu, hw⟩
        exact hup ((congrFun hu p).symm.trans hw)
      simp only [hnot, ↓reduceIte]
  have hvw :
      P.real ((fun z (i : Fin m) ↦ z i.castSucc) ⁻¹' {u} ∩
        (fun z : Fin (m + 1) → α ↦ z p.castSucc) ⁻¹' {w}) =
      if u p = w then (q u).toReal else 0 := by
    rw [pmf_toMeasure_real_preimage, ← (snocEquiv m α).sum_comp, Fintype.sum_prod_type]
    by_cases hup : u p = w
    · simp only [hup, ↓reduceIte]
      rw [Fintype.sum_eq_single u]
      · trans ∑ b : α, (q u).toReal * (K w b).toReal
        · refine Finset.sum_congr rfl fun b _ ↦ ?_
          have hmem : snocEquiv m α (u, b) ∈
              (fun z (i : Fin m) ↦ z i.castSucc) ⁻¹' {u} ∩
                (fun z : Fin (m + 1) → α ↦ z p.castSucc) ⁻¹' {w} :=
            ⟨funext fun j ↦ Fin.snoc_castSucc (α := fun _ ↦ α) b u j,
              by simpa [Fin.snoc_castSucc] using hup⟩
          simp only [hmem, ↓reduceIte]
          have hμ := snoc_bind_apply q (fun u' ↦ K (u' p)) (Fin.snoc u b)
          have hinit : (fun i : Fin m ↦ (Fin.snoc (α := fun _ ↦ α) u b) i.castSucc) = u :=
            funext fun i ↦ Fin.snoc_castSucc (α := fun _ ↦ α) b u i
          rw [hinit, Fin.snoc_last, hup] at hμ
          change (μ (Fin.snoc u b)).toReal = _
          rw [hμ, ENNReal.toReal_mul]
        · rw [← Finset.mul_sum, pmf_sum_toReal_eq_one, mul_one]
      · intro u' hu'
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        have hnot : snocEquiv m α (u', b) ∉
            (fun z (i : Fin m) ↦ z i.castSucc) ⁻¹' {u} ∩
              (fun z : Fin (m + 1) → α ↦ z p.castSucc) ⁻¹' {w} := by
          rintro ⟨hu_eq, _⟩
          exact hu' (funext fun j ↦ by
            simpa [Fin.snoc_castSucc] using congrFun hu_eq j)
        simp only [hnot, ↓reduceIte]
    · simp only [hup, ↓reduceIte]
      refine Finset.sum_eq_zero fun u' _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
      have hnot : snocEquiv m α (u', b) ∉
          (fun z (i : Fin m) ↦ z i.castSucc) ⁻¹' {u} ∩
            (fun z : Fin (m + 1) → α ↦ z p.castSucc) ⁻¹' {w} := by
        rintro ⟨hu_eq, hw⟩
        have h1 : u' p = u p := by
          simpa [Fin.snoc_castSucc] using congrFun hu_eq p
        have h2 : u' p = w := by
          simpa [Fin.snoc_castSucc] using hw
        exact hup (h1.symm.trans h2)
      simp only [hnot, ↓reduceIte]
  have hyw :
      P.real ((fun z : Fin (m + 1) → α ↦ z (Fin.last m)) ⁻¹' {y} ∩
        (fun z : Fin (m + 1) → α ↦ z p.castSucc) ⁻¹' {w}) =
      P.real ((fun z : Fin (m + 1) → α ↦ z p.castSucc) ⁻¹' {w}) * (K w y).toReal := by
    rw [pmf_toMeasure_real_preimage, pmf_toMeasure_real_preimage,
      ← (snocEquiv m α).sum_comp, ← (snocEquiv m α).sum_comp,
      Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u' _ ↦ ?_
    by_cases hup : u' p = w
    · have hinner1 :
          ∑ b : α,
            (if snocEquiv m α (u', b) ∈
              (fun z : Fin (m + 1) → α ↦ z (Fin.last m)) ⁻¹' {y} ∩
                (fun z : Fin (m + 1) → α ↦ z p.castSucc) ⁻¹' {w}
              then (μ (snocEquiv m α (u', b))).toReal else 0) =
          (q u').toReal * (K w y).toReal := by
        rw [Fintype.sum_eq_single y]
        · have hmem : snocEquiv m α (u', y) ∈
              (fun z : Fin (m + 1) → α ↦ z (Fin.last m)) ⁻¹' {y} ∩
                (fun z : Fin (m + 1) → α ↦ z p.castSucc) ⁻¹' {w} :=
            ⟨by simp, by simpa [Fin.snoc_castSucc] using hup⟩
          simp only [hmem, ↓reduceIte]
          have hμ := snoc_bind_apply q (fun u'' ↦ K (u'' p)) (Fin.snoc u' y)
          have hinit : (fun i : Fin m ↦ (Fin.snoc (α := fun _ ↦ α) u' y) i.castSucc) = u' :=
            funext fun i ↦ Fin.snoc_castSucc (α := fun _ ↦ α) y u' i
          rw [hinit, Fin.snoc_last, hup] at hμ
          change (μ (Fin.snoc u' y)).toReal = _
          rw [hμ, ENNReal.toReal_mul]
        · intro b hb
          have hnot : snocEquiv m α (u', b) ∉
              (fun z : Fin (m + 1) → α ↦ z (Fin.last m)) ⁻¹' {y} ∩
                (fun z : Fin (m + 1) → α ↦ z p.castSucc) ⁻¹' {w} := by
            rintro ⟨hy_eq, _⟩
            exact hb (by simpa using hy_eq)
          simp only [hnot, ↓reduceIte]
      have hinner2 :
          ∑ b : α,
            (if snocEquiv m α (u', b) ∈
              (fun z : Fin (m + 1) → α ↦ z p.castSucc) ⁻¹' {w}
              then (μ (snocEquiv m α (u', b))).toReal else 0) =
          (q u').toReal := by
        trans ∑ b : α, (q u').toReal * (K w b).toReal
        · refine Finset.sum_congr rfl fun b _ ↦ ?_
          have hmem : snocEquiv m α (u', b) ∈
              (fun z : Fin (m + 1) → α ↦ z p.castSucc) ⁻¹' {w} := by
            simpa [Fin.snoc_castSucc] using hup
          simp only [hmem, ↓reduceIte]
          have hμ := snoc_bind_apply q (fun u'' ↦ K (u'' p)) (Fin.snoc u' b)
          have hinit : (fun i : Fin m ↦ (Fin.snoc (α := fun _ ↦ α) u' b) i.castSucc) = u' :=
            funext fun i ↦ Fin.snoc_castSucc (α := fun _ ↦ α) b u' i
          rw [hinit, Fin.snoc_last, hup] at hμ
          change (μ (Fin.snoc u' b)).toReal = _
          rw [hμ, ENNReal.toReal_mul]
        · rw [← Finset.mul_sum, pmf_sum_toReal_eq_one, mul_one]
      rw [hinner1, hinner2]
    · have hzero1 :
          ∑ b : α,
            (if snocEquiv m α (u', b) ∈
              (fun z : Fin (m + 1) → α ↦ z (Fin.last m)) ⁻¹' {y} ∩
                (fun z : Fin (m + 1) → α ↦ z p.castSucc) ⁻¹' {w}
              then (μ (snocEquiv m α (u', b))).toReal else 0) = 0 := by
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        have hnot : snocEquiv m α (u', b) ∉
            (fun z : Fin (m + 1) → α ↦ z (Fin.last m)) ⁻¹' {y} ∩
              (fun z : Fin (m + 1) → α ↦ z p.castSucc) ⁻¹' {w} := by
          rintro ⟨_, hw⟩
          exact hup (by simpa [Fin.snoc_castSucc] using hw)
        simp only [hnot, ↓reduceIte]
      have hzero2 :
          ∑ b : α,
            (if snocEquiv m α (u', b) ∈
              (fun z : Fin (m + 1) → α ↦ z p.castSucc) ⁻¹' {w}
              then (μ (snocEquiv m α (u', b))).toReal else 0) = 0 := by
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        have hnot : snocEquiv m α (u', b) ∉
            (fun z : Fin (m + 1) → α ↦ z p.castSucc) ⁻¹' {w} := by
          simpa [Fin.snoc_castSucc] using hup
        simp only [hnot, ↓reduceIte]
      rw [hzero1, hzero2, zero_mul]
  rw [hjoint_uvw, hvw, hyw]
  by_cases hup : u p = w
  · simp only [hup, ↓reduceIte]
    ring
  · simp only [hup, ↓reduceIte, zero_mul, mul_zero]

/-- Joint probability mass function of a tree-structured Bayesian network on `Fin n → α`
given in topological order ($\pi(i) < i$ for $i \ge 1$):
$p(\mathbf{x}^n) = p_0(x_0) \prod_{i=1}^{n-1} K_i(x_{\pi(i)}, x_i)$ (`\label{app:graphical}`). -/
def treePMF {α : Type*} :
    (n : ℕ) → PMF α → (∀ i : ℕ, 0 < i → Fin i) → (∀ i : ℕ, 0 < i → α → PMF α) →
    PMF (Fin n → α)
  | 0, _, _, _ => PMF.pure Fin.elim0
  | 1, p0, _, _ => p0.map fun x0 (_ : Fin 1) ↦ x0
  | m + 2, p0, parent, kernel =>
    (treePMF (m + 1) p0 parent kernel).bind fun u ↦
      (kernel (m + 1) (Nat.succ_pos m) (u (parent (m + 1) (Nat.succ_pos m)))).map
        fun y ↦ Fin.snoc u y

/-- Marginalizing the last coordinate of `treePMF (m + 1)` recovers `treePMF m`. -/
theorem treePMF_init_marginal {α : Type*} (m : ℕ) (p0 : PMF α)
    (parent : ∀ i : ℕ, 0 < i → Fin i) (kernel : ∀ i : ℕ, 0 < i → α → PMF α) :
    (treePMF (m + 1) p0 parent kernel).map (fun x (i : Fin m) ↦ x i.castSucc) =
      treePMF m p0 parent kernel := by
  cases m with
  | zero =>
    ext u
    have hu : u = Fin.elim0 := funext fun i ↦ i.elim0
    subst hu
    simp only [treePMF, PMF.map_apply, PMF.pure_apply, ↓reduceIte]
    have h1 : ∀ a' : Fin 1 → α,
        (if (Fin.elim0 : Fin 0 → α) = (fun i : Fin 0 ↦ a' i.castSucc)
          then ∑' a : α, @ite ℝ≥0∞ (a' = fun _ : Fin 1 ↦ a) (Classical.propDecidable _) (p0 a) 0
          else 0) = p0 (a' 0) := by
      intro a'
      have heq : (Fin.elim0 : Fin 0 → α) = (fun i : Fin 0 ↦ a' i.castSucc) :=
        funext fun i ↦ i.elim0
      simp only [heq, ↓reduceIte]
      let _ := Classical.decEq α
      refine (tsum_congr fun a ↦ ?_).trans (tsum_ite_eq (a' 0) p0)
      by_cases ha : a = a' 0
      · subst ha
        have ha' : a' = fun _ : Fin 1 ↦ a' 0 := funext fun i ↦ congr_arg a' (Fin.eq_zero i)
        rw [ha']
        simp
      · have hne : a' ≠ fun _ : Fin 1 ↦ a := fun h ↦ ha (congrFun h 0).symm
        simp [ha, hne]
    exact (tsum_congr h1).trans (((Equiv.funUnique (Fin 1) α).tsum_eq p0).trans (PMF.tsum_coe p0))
  | succ k =>
    simp only [treePMF, PMF.map_bind]
    have hconst : ∀ u : Fin (k + 1) → α,
        ((kernel (k + 1) (Nat.succ_pos k) (u (parent (k + 1) (Nat.succ_pos k)))).map
          fun y ↦ Fin.snoc u y).map (fun x : Fin (k + 2) → α ↦ fun i : Fin (k + 1) ↦ x i.castSucc) =
        PMF.pure u := by
      intro u
      rw [PMF.map_comp]
      have hfn : ((fun x : Fin (k + 2) → α ↦ fun i : Fin (k + 1) ↦ x i.castSucc) ∘
          fun y ↦ Fin.snoc u y) = Function.const α u :=
        funext fun y ↦ funext fun i ↦ Fin.snoc_castSucc (α := fun _ ↦ α) y u i
      rw [hfn, PMF.map_const]
    simp_rw [hconst, PMF.bind_pure]

/-- In `treePMF (k + 2)`, the newly attached leaf $X_{k+1}$ is conditionally independent of
$\mathbf{X}^{k+1}$ given its parent $X_{\pi(k+1)}$. -/
theorem condMutualInfoRVReal_treePMF_last (k : ℕ) (p0 : PMF α)
    (parent : ∀ i : ℕ, 0 < i → Fin i) (kernel : ∀ i : ℕ, 0 < i → α → PMF α) :
    let P := (treePMF (k + 2) p0 parent kernel).toMeasure
    let p := parent (k + 1) (Nat.succ_pos k)
    condMutualInfoRVReal
      (fun x : Fin (k + 2) → α ↦ x (Fin.last (k + 1)))
      (fun x (i : Fin (k + 1)) ↦ x i.castSucc)
      (fun x ↦ x p.castSucc) P = 0 :=
  condMutualInfoRVReal_snoc_kernel_eq_zero
    (treePMF (k + 1) p0 parent kernel)
    (parent (k + 1) (Nat.succ_pos k))
    (kernel (k + 1) (Nat.succ_pos k))

/-- **Tree-structured graphical models are redundancy-dominated** (Results Eq. 6; Methods
Eqs. 26–30, `\label{app:graphical}`): for any tree-structured Bayesian network on `Fin n → α`,
$\Omega(\mathbf{X}^n) \ge 0$. -/
theorem oInfoRV_nonneg_of_treePMF (n : ℕ) (p0 : PMF α)
    (parent : ∀ i : ℕ, 0 < i → Fin i) (kernel : ∀ i : ℕ, 0 < i → α → PMF α) :
    0 ≤ oInfoRV (fun (j : Fin n) (x : Fin n → α) ↦ x j)
      (treePMF n p0 parent kernel).toMeasure := by
  induction n with
  | zero =>
    have h0 : oInfoRV (fun (j : Fin 0) (x : Fin 0 → α) ↦ x j)
        (treePMF 0 p0 parent kernel).toMeasure = 0 := by
      have hconst : (fun (x : Fin 0 → α) (j : Fin 0) ↦ x j) =
          fun _ ↦ (Fin.elim0 : Fin 0 → α) := funext fun x ↦ funext fun j ↦ j.elim0
      rw [oInfoRV_def, jointEntropyRV_def, hconst, shannonEntropyRVReal_const,
        Finset.univ_eq_empty, Finset.sum_empty]
      ring
    linarith
  | succ m ih =>
    cases m with
    | zero =>
      have h1 : oInfoRV (fun (j : Fin 1) (x : Fin 1 → α) ↦ x j)
          (treePMF 1 p0 parent kernel).toMeasure = 0 := by
        rw [oInfoRV_def, jointEntropyRV_def, Fintype.card_fin, Fin.sum_univ_one]
        have hdel0 : (fun (x : Fin 1 → α) ↦ deleteAt (fun j : Fin 1 ↦ x j) 0) =
            fun _ ↦ (fun k : {k : Fin 1 // k ≠ 0} ↦ absurd (Fin.eq_zero k.1) k.2) := by
          funext x k
          exact absurd (Fin.eq_zero k.1) k.2
        have h0_eq : (fun (x : Fin 1 → α) ↦ x 0) =
            (MeasurableEquiv.funUnique (Fin 1) α) ∘ fun (x : Fin 1 → α) (j : Fin 1) ↦ x j := rfl
        rw [hdel0, shannonEntropyRVReal_const, h0_eq,
          shannonEntropyRVReal_comp_equiv (MeasurableEquiv.funUnique (Fin 1) α)
            Measurable.of_discrete.aemeasurable]
        push_cast
        ring
      linarith
    | succ k =>
      let P := (treePMF (k + 2) p0 parent kernel).toMeasure
      let p := parent (k + 1) (Nat.succ_pos k)
      have hX : ∀ i : Fin (k + 2), AEMeasurable (fun x : Fin (k + 2) → α ↦ x i) P :=
        fun _ ↦ Measurable.of_discrete.aemeasurable
      have hle := oInfoRV_le_of_leaf_attach hX p
        (condMutualInfoRVReal_treePMF_last k p0 parent kernel)
      have hmarg : (treePMF (k + 2) p0 parent kernel).toMeasure.map
          (fun x (i : Fin (k + 1)) ↦ x i.castSucc) =
          (treePMF (k + 1) p0 parent kernel).toMeasure := by
        have hmap := PMF.toMeasure_map
          (f := fun (x : Fin (k + 2) → α) (i : Fin (k + 1)) ↦ x i.castSucc)
          (treePMF (k + 2) p0 parent kernel) Measurable.of_discrete
        rw [treePMF_init_marginal] at hmap
        exact hmap
      have hinit_eq : oInfoRV (fun (i : Fin (k + 1)) (x : Fin (k + 2) → α) ↦ x i.castSucc) P =
          oInfoRV (fun (i : Fin (k + 1)) (u : Fin (k + 1) → α) ↦ u i)
            (treePMF (k + 1) p0 parent kernel).toMeasure := by
        change oInfoRV (fun (i : Fin (k + 1)) (x : Fin (k + 2) → α) ↦ x i.castSucc)
            (treePMF (k + 2) p0 parent kernel).toMeasure = _
        rw [oInfoRV_def, oInfoRV_def, jointEntropyRV_def, jointEntropyRV_def,
          shannonEntropyRVReal_def, shannonEntropyRVReal_def,
          show ((treePMF (k + 1) p0 parent kernel).toMeasure.map
            (fun (u : Fin (k + 1) → α) (i : Fin (k + 1)) ↦ u i)) =
            (treePMF (k + 1) p0 parent kernel).toMeasure by simp,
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
      linarith

/-- Joint probability mass function of a discrete-time Markov chain $X_0 - X_1 - \dots - X_{n-1}$:
$p(\mathbf{x}^n) = p_0(x_0) \prod_{i=0}^{n-2} K_i(x_i, x_{i+1})$
(Methods Eq. 31, `\label{app:markov}`). -/
def markovChainPMF {α : Type*} (n : ℕ) (p0 : PMF α) (K : ℕ → α → PMF α) : PMF (Fin n → α) :=
  treePMF n p0 (fun i hi ↦ ⟨i - 1, Nat.sub_lt hi Nat.one_pos⟩) (fun i _ ↦ K (i - 1))

/-- Every discrete Markov chain has nonnegative O-information
(Results Eq. 6; Methods `\label{app:markov}`). -/
theorem oInfoRV_nonneg_of_markovChainPMF (n : ℕ) (p0 : PMF α) (K : ℕ → α → PMF α) :
    0 ≤ oInfoRV (fun (j : Fin n) (x : Fin n → α) ↦ x j)
      (markovChainPMF n p0 K).toMeasure :=
  oInfoRV_nonneg_of_treePMF n p0 _ _

end TreeAndMarkovModels

end Papers.arxiv_2610_03764

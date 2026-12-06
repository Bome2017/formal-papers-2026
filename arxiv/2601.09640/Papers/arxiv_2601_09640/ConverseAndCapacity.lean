module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: David Miller and Rémi A. Chou,
"Secret Sharing with Additive Access Structures from Correlated Random Variables",
arXiv:2601.09640 (v1), https://arxiv.org/abs/2601.09640. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2601_09640.Defs

import Papers.arxiv_2601_09640.VariationalDistance
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Converse Bound and Threshold Secret Capacity for Additive Access Structures

Finite-blocklength and asymptotic converse upper bounds (Theorem 2)
for secret sharing with Additive Access Structures (AAS) over a discrete memoryless source (DMS),
together with the independent private-key DMS model and threshold secret capacity evaluations
(Appendix Proposition 1 and Section III Theorem 3) of Miller and Chou (arXiv:2601.09640v1):

1. **Block Tensorization of DMS Entropies and Conditional Mutual Information**:
   additivity of `pmfShannonEntropyReal` and `shannonEntropyReal` across finite indexed products
   `PMF.pi` (`pmfShannonEntropyReal_pi`, `pmfShannonEntropyReal_pi_const`,
   `shannonEntropyReal_toMeasure_pi_fin`), coordinatewise pushforward functoriality of `PMF.pi`
   (`pmf_pi_map_comp`, `pmf_pi_fin_map`), and $n$-fold tensorization of DMS block conditional
   entropy and conditional mutual information (`condEntropyRVReal_dmsBlock`,
   `condMutualInfoRVReal_dmsBlock`).
2. **Finite-Blocklength and Asymptotic Converse (Theorem 2)**:
   deterministic factoring of dealer secret $S_t$ and cumulative message history $M^t$ through the
   block dealer observation $Y^n$, the finite-blocklength chain-rule and data-processing converse
   inequality (`shannonEntropyRVReal_secretRV_le_add_dmsCondMutualInfo`), Fano bounds on the
   authorized coalition's residual secret uncertainty via totalized fallback decoding
   (`fallbackDecode`, `condEntropyRVReal_secretRV_le_binEntropy_add`,
   `condEntropyRVReal_secretRV_le_log_two_add`), and the asymptotic pointwise and min-min
   converse bounds (`IsAchievableAASRateTuple.rate_le_dmsCondMutualInfo`,
   `IsAchievableAASRateTuple.rate_le_inf_dmsCondMutualInfo`).
3. **Independent Private-Key DMS Model and Threshold Extremization (Proposition 1 and Theorem 3)**:
   the independent private-key DMS `privateKeyDMS` and its uniform specialization
   `uniformPrivateKeyDMS`, exact coalition conditional entropy and conditional mutual information
   identities (`dmsCondEntropy_privateKeyDMS`, `dmsCondMutualInfo_eq_sub_union`,
   `dmsCondMutualInfo_privateKeyDMS`, `dmsCondMutualInfo_privateKeyDMS_eq_sub_inter`),
   threshold extremization identities (`inf_thresholdUnauth_dmsCondEntropy_privateKeyDMS`,
   `sup_thresholdAuth_dmsCondEntropy_privateKeyDMS`, `threshold_achievableRate_privateKeyDMS`,
   `inf_threshold_dmsCondMutualInfo_privateKeyDMS`), and threshold converse rate bounds
   (`IsAchievableAASRateTuple.rate_le_threshold_privateKeyDMS`,
   `IsAchievableAASRateTuple.rate_le_thresholdAAS_privateKeyDMS`,
   `IsAchievableAASRateTuple.rate_le_thresholdAAS_uniformPrivateKeyDMS`).

## Main declarations

- `pmfShannonEntropyReal_pi`, `pmfShannonEntropyReal_pi_const`, `pmfShannonEntropyReal_pi_fin`,
  `shannonEntropyReal_toMeasure_pi_fin`, `pmf_pi_map_comp`, `pmf_pi_fin_map`,
  `condEntropyRVReal_dmsBlock`, `condMutualInfoRVReal_dmsBlock`.
- `AASStrategy.fallbackDecode`, `shannonEntropyRVReal_secretRV_le_add_dmsCondMutualInfo`,
  `condEntropyRVReal_secretRV_le_binEntropy_add`, `condEntropyRVReal_secretRV_le_log_two_add`,
  `secretRate_le_of_positive_blocklength`,
  `IsAchievableAASRateTuple.rate_le_dmsCondMutualInfo`,
  `IsAchievableAASRateTuple.rate_le_inf_dmsCondMutualInfo`.
- `privateKeyDMS`, `uniformPrivateKeyDMS`, `dmsCondEntropy_privateKeyDMS`,
  `dmsCondMutualInfo_eq_sub_union`, `dmsCondMutualInfo_privateKeyDMS`,
  `dmsCondMutualInfo_privateKeyDMS_eq_sub_inter`,
  `inf_thresholdUnauth_dmsCondEntropy_privateKeyDMS`,
  `sup_thresholdAuth_dmsCondEntropy_privateKeyDMS`, `threshold_achievableRate_privateKeyDMS`,
  `inf_threshold_dmsCondMutualInfo_privateKeyDMS`,
  `IsAchievableAASRateTuple.rate_le_threshold_privateKeyDMS`,
  `IsAchievableAASRateTuple.rate_le_thresholdAAS_privateKeyDMS`,
  `IsAchievableAASRateTuple.rate_le_thresholdAAS_uniformPrivateKeyDMS`.

## Source correspondence

In `main.tex`:
- Section III, Theorem 2 (lines 181–191):
  `condEntropyRVReal_dmsBlock`, `condMutualInfoRVReal_dmsBlock`,
  `shannonEntropyRVReal_secretRV_le_add_dmsCondMutualInfo`,
  `condEntropyRVReal_secretRV_le_binEntropy_add`,
  `condEntropyRVReal_secretRV_le_log_two_add`,
  `secretRate_le_of_positive_blocklength`,
  `IsAchievableAASRateTuple.rate_le_dmsCondMutualInfo`,
  `IsAchievableAASRateTuple.rate_le_inf_dmsCondMutualInfo`.
- Section III, Theorem 3 (lines 198–204) and Appendix Proposition 1 (lines 1017–1068):
  `privateKeyDMS`, `uniformPrivateKeyDMS`, `dmsCondEntropy_privateKeyDMS`,
  `dmsCondMutualInfo_eq_sub_union`, `dmsCondMutualInfo_privateKeyDMS`,
  `dmsCondMutualInfo_privateKeyDMS_eq_sub_inter`,
  `inf_thresholdUnauth_dmsCondEntropy_privateKeyDMS`,
  `sup_thresholdAuth_dmsCondEntropy_privateKeyDMS`,
  `threshold_achievableRate_privateKeyDMS`,
  `inf_threshold_dmsCondMutualInfo_privateKeyDMS`,
  `IsAchievableAASRateTuple.rate_le_threshold_privateKeyDMS`,
  `IsAchievableAASRateTuple.rate_le_thresholdAAS_privateKeyDMS`,
  `IsAchievableAASRateTuple.rate_le_thresholdAAS_uniformPrivateKeyDMS`.
-/

public section
noncomputable section

namespace Papers.arxiv_2601_09640

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set InformationTheory

/-! ### 1. Block Tensorization of DMS Entropies and Conditional Mutual Information -/

section BlockTensorization

private lemma pmfShannonEntropyReal_eq_pmfEntropyBase_two {X : Type*} [Fintype X] (q : PMF X) :
    pmfShannonEntropyReal q = pmfEntropyBase 2 q * Real.log (2 : ℝ) := by
  rw [pmfShannonEntropyReal_def, pmfEntropyBase_def, Nat.cast_ofNat,
    div_mul_cancel₀ _ (Real.log_pos one_lt_two).ne']

/-- Real-valued Shannon entropy is additive across any finite indexed product `PMF.pi p`:
$H_{\mathbb{R}}(\bigotimes_{i} p_i) = \sum_{i} H_{\mathbb{R}}(p_i)$. -/
theorem pmfShannonEntropyReal_pi {ι : Type*} [DecidableEq ι] [Fintype ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] (p : ∀ i, PMF (α i)) :
    pmfShannonEntropyReal (PMF.pi p) = ∑ i : ι, pmfShannonEntropyReal (p i) := by
  rw [pmfShannonEntropyReal_eq_pmfEntropyBase_two (PMF.pi p), pmfEntropyBase_pi, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ (pmfShannonEntropyReal_eq_pmfEntropyBase_two (p i)).symm

/-- Real-valued Shannon entropy of the i.i.d. product `PMF.pi (fun _ : ι ↦ q)` over a finite index
type `ι` equals `|ι| * H_ℝ(q)`. -/
@[scoped simp] theorem pmfShannonEntropyReal_pi_const {ι α : Type*} [DecidableEq ι] [Fintype ι]
    [Fintype α] (q : PMF α) :
    pmfShannonEntropyReal (PMF.pi (fun _ : ι ↦ q)) =
      (Fintype.card ι : ℝ) * pmfShannonEntropyReal q := by
  rw [pmfShannonEntropyReal_pi, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Real-valued Shannon entropy of the $n$-fold i.i.d. product `PMF.pi (fun _ : Fin n ↦ q)` equals
`n * H_ℝ(q)`. -/
theorem pmfShannonEntropyReal_pi_fin {α : Type*} [Fintype α]
    (q : PMF α) (n : ℕ) :
    pmfShannonEntropyReal (PMF.pi (fun _ : Fin n ↦ q)) =
      (n : ℝ) * pmfShannonEntropyReal q := by
  rw [pmfShannonEntropyReal_pi_const, Fintype.card_fin]

/-- Measure-level Shannon entropy of the $n$-fold i.i.d. product measure
`(PMF.pi (fun _ : Fin n ↦ q)).toMeasure` equals `n * H_ℝ(q.toMeasure)`. -/
theorem shannonEntropyReal_toMeasure_pi_fin {α : Type*} [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (q : PMF α) (n : ℕ) :
    shannonEntropyReal (PMF.pi (fun _ : Fin n ↦ q)).toMeasure =
      (n : ℝ) * shannonEntropyReal q.toMeasure := by
  rw [shannonEntropyReal_toMeasure, shannonEntropyReal_toMeasure, pmfShannonEntropyReal_pi_fin]

private lemma pmf_map_equiv_apply {γ δ : Type*} (e : γ ≃ δ) (r : PMF γ) (d : δ) :
    r.map e d = r (e.symm d) := by
  classical
  rw [PMF.map_apply, tsum_eq_single (e.symm d)]
  · simp
  · intro c hc
    have hne : d ≠ e c := fun h ↦ hc (by rw [h, Equiv.symm_apply_apply])
    simp [hne]

private lemma pmf_prod_map {α₁ α₂ β₁ β₂ : Type*} (p₁ : PMF α₁) (p₂ : PMF α₂)
    (f₁ : α₁ → β₁) (f₂ : α₂ → β₂) :
    (p₁.prod p₂).map (Prod.map f₁ f₂) = (p₁.map f₁).prod (p₂.map f₂) := by
  ext ⟨b₁, b₂⟩
  classical
  rw [PMF.prod_apply, PMF.map_apply, PMF.map_apply, PMF.map_apply, tsum_prod',
    ← ENNReal.tsum_mul_right]
  refine tsum_congr fun a₁ ↦ ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun a₂ ↦ ?_
  by_cases h₁ : b₁ = f₁ a₁ <;> by_cases h₂ : b₂ = f₂ a₂ <;> simp [Prod.map, h₁, h₂]

private lemma pmf_pi_succ_eq_map_consEquiv {α : Type*} {n : ℕ}
    (p : ∀ _ : Fin (n + 1), PMF α) :
    PMF.pi p =
      ((p 0).prod (PMF.pi (fun j : Fin n ↦ p j.succ))).map
        (Fin.consEquiv (fun _ : Fin (n + 1) ↦ α)) := by
  ext ω
  rw [pmf_map_equiv_apply, PMF.prod_apply, PMF.pi_apply, PMF.pi_apply, Fin.prod_univ_succ]
  rfl

/-- Pushing a finite indexed product `PMF.pi p` forward along a coordinatewise map
`ω ↦ fun i ↦ f i (ω i)` equals the product of the coordinatewise pushforwards. -/
theorem pmf_pi_map_comp {ι : Type*} [Fintype ι] {α β : ι → Type*} [∀ i, Finite (α i)]
    (p : ∀ i, PMF (α i)) (f : ∀ i, α i → β i) :
    (PMF.pi p).map (fun ω i ↦ f i (ω i)) = PMF.pi (fun i ↦ (p i).map (f i)) := by
  classical
  let _ : ∀ i, Fintype (α i) := fun i ↦ Fintype.ofFinite (α i)
  ext y
  rw [PMF.map_apply, tsum_fintype, PMF.pi_apply]
  have hfactor : ∀ i : ι, (p i).map (f i) (y i) =
      ∑ x : α i, if y i = f i x then p i x else 0 := fun i ↦ by
    rw [PMF.map_apply, tsum_fintype]
  simp_rw [hfactor, Fintype.prod_sum, PMF.pi_apply]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases hy : y = fun i ↦ f i (ω i)
  · simp [hy]
  · obtain ⟨i₀, hi₀⟩ : ∃ i, y i ≠ f i (ω i) := by
      by_contra! h
      exact hy (funext h)
    rw [ite_eq_right hy, eq_comm]
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right hi₀)

/-- Pushing an $n$-fold i.i.d. product `PMF.pi (fun _ : Fin n ↦ q)` forward coordinatewise along
`f : α → β` yields `PMF.pi (fun _ : Fin n ↦ q.map f)`. -/
theorem pmf_pi_fin_map {α β : Type*} (q : PMF α) (f : α → β) (n : ℕ) :
    (PMF.pi (fun _ : Fin n ↦ q)).map (fun ω i ↦ f (ω i)) =
      PMF.pi (fun _ : Fin n ↦ q.map f) := by
  induction n with
  | zero =>
    ext ω
    have hω : ω = default := Unique.eq_default ω
    subst hω
    have h1 := (PMF.pi (fun _ : Fin 0 ↦ q)).map (fun ω (i : Fin 0) ↦ f (ω i)) |>.tsum_coe
    have h2 := (PMF.pi (fun _ : Fin 0 ↦ q.map f)).tsum_coe
    rw [tsum_fintype, Finset.univ_unique, Finset.sum_singleton] at h1 h2
    exact h1.trans h2.symm
  | succ m ih =>
    rw [pmf_pi_succ_eq_map_consEquiv (fun _ : Fin (m + 1) ↦ q),
      pmf_pi_succ_eq_map_consEquiv (fun _ : Fin (m + 1) ↦ q.map f),
      PMF.map_comp]
    have hcomp : (fun ω (i : Fin (m + 1)) ↦ f (ω i)) ∘
        (Fin.consEquiv (fun _ : Fin (m + 1) ↦ α)) =
        (Fin.consEquiv (fun _ : Fin (m + 1) ↦ β)) ∘
          Prod.map f (fun ω (i : Fin m) ↦ f (ω i)) := by
      ext ⟨a, ω⟩ i
      exact Fin.cases rfl (fun _ ↦ rfl) i
    rw [hcomp, ← PMF.map_comp, pmf_prod_map, ih]

/-- Pushing an i.i.d. product `PMF.pi (fun _ : ι ↦ q)` over a finite index type `ι` forward
coordinatewise along `f : α → β` yields `PMF.pi (fun _ : ι ↦ q.map f)`. -/
theorem pmf_pi_const_map {ι α β : Type*} [Fintype ι] [Finite α] (q : PMF α) (f : α → β) :
    (PMF.pi (fun _ : ι ↦ q)).map (fun ω i ↦ f (ω i)) =
      PMF.pi (fun _ : ι ↦ q.map f) :=
  pmf_pi_map_comp (fun _ : ι ↦ q) (fun _ ↦ f)

/-- Tensorization of `shannonEntropyRVReal` for a coordinatewise random variable
`ω ↦ fun i ↦ U (ω i)` under `(PMF.pi (fun _ : Fin n ↦ q)).toMeasure`. -/
theorem shannonEntropyRVReal_pi_fin_comp {Ω α : Type*} [MeasurableSpace Ω]
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (q : PMF Ω) {U : Ω → α} (hU : Measurable U) (n : ℕ) :
    shannonEntropyRVReal (fun (ω : Fin n → Ω) (i : Fin n) ↦ U (ω i))
      (PMF.pi (fun _ : Fin n ↦ q)).toMeasure =
      (n : ℝ) * shannonEntropyRVReal U q.toMeasure := by
  have hUn : Measurable (fun (ω : Fin n → Ω) (i : Fin n) ↦ U (ω i)) := by fun_prop
  rw [shannonEntropyRVReal_def, PMF.toMeasure_map _ _ hUn, shannonEntropyReal_toMeasure,
    pmf_pi_fin_map, pmfShannonEntropyReal_pi_fin,
    shannonEntropyRVReal_def, PMF.toMeasure_map _ _ hU, shannonEntropyReal_toMeasure]

/-- Tensorization of `condEntropyRVReal` for coordinatewise random variables
`(ω ↦ fun i ↦ U (ω i))` and `(ω ↦ fun i ↦ V (ω i))` under the $n$-fold i.i.d. product law. -/
theorem condEntropyRVReal_pi_fin_comp {Ω α β : Type*} [MeasurableSpace Ω]
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
    (q : PMF Ω) {U : Ω → α} {V : Ω → β} (hU : Measurable U) (hV : Measurable V) (n : ℕ) :
    condEntropyRVReal (fun (ω : Fin n → Ω) (i : Fin n) ↦ U (ω i))
      (fun (ω : Fin n → Ω) (i : Fin n) ↦ V (ω i))
      (PMF.pi (fun _ : Fin n ↦ q)).toMeasure =
      (n : ℝ) * condEntropyRVReal U V q.toMeasure := by
  have hUn : Measurable (fun (ω : Fin n → Ω) (i : Fin n) ↦ U (ω i)) := by fun_prop
  have hVn : Measurable (fun (ω : Fin n → Ω) (i : Fin n) ↦ V (ω i)) := by fun_prop
  let e : ((Fin n → α) × (Fin n → β)) ≃ᵐ (Fin n → α × β) :=
    ⟨{ toFun := fun p i ↦ (p.1 i, p.2 i)
       invFun := fun f ↦ (fun i ↦ (f i).1, fun i ↦ (f i).2)
       left_inv := fun _ ↦ rfl
       right_inv := fun _ ↦ rfl },
      Measurable.of_discrete, Measurable.of_discrete⟩
  have hjoint : shannonEntropyRVReal
      (fun (ω : Fin n → Ω) ↦ (fun i ↦ U (ω i), fun i ↦ V (ω i)))
      (PMF.pi (fun _ : Fin n ↦ q)).toMeasure =
      (n : ℝ) * shannonEntropyRVReal (fun ω₀ ↦ (U ω₀, V ω₀)) q.toMeasure := by
    rw [← shannonEntropyRVReal_comp_equiv e (hUn.prodMk hVn).aemeasurable]
    exact shannonEntropyRVReal_pi_fin_comp q (hU.prodMk hV) n
  have h1 := shannonEntropyRVReal_prod_eq_right
    (P := (PMF.pi (fun _ : Fin n ↦ q)).toMeasure) hUn.aemeasurable hVn.aemeasurable
  have h2 := shannonEntropyRVReal_prod_eq_right (P := q.toMeasure) hU.aemeasurable hV.aemeasurable
  have h3 := shannonEntropyRVReal_pi_fin_comp q hV n
  rw [hjoint, h2, h3] at h1
  linarith

/-- Tensorization of `condMutualInfoRVReal` for coordinatewise random variables under the $n$-fold
i.i.d. product law. -/
theorem condMutualInfoRVReal_pi_fin_comp {Ω α β γ : Type*} [MeasurableSpace Ω]
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
    [Fintype γ] [MeasurableSpace γ] [MeasurableSingletonClass γ]
    (q : PMF Ω) {U : Ω → α} {V : Ω → β} {W : Ω → γ}
    (hU : Measurable U) (hV : Measurable V) (hW : Measurable W) (n : ℕ) :
    condMutualInfoRVReal (fun (ω : Fin n → Ω) (i : Fin n) ↦ U (ω i))
      (fun (ω : Fin n → Ω) (i : Fin n) ↦ V (ω i))
      (fun (ω : Fin n → Ω) (i : Fin n) ↦ W (ω i))
      (PMF.pi (fun _ : Fin n ↦ q)).toMeasure =
      (n : ℝ) * condMutualInfoRVReal U V W q.toMeasure := by
  have hUn : Measurable (fun (ω : Fin n → Ω) (i : Fin n) ↦ U (ω i)) := by fun_prop
  have hVn : Measurable (fun (ω : Fin n → Ω) (i : Fin n) ↦ V (ω i)) := by fun_prop
  have hWn : Measurable (fun (ω : Fin n → Ω) (i : Fin n) ↦ W (ω i)) := by fun_prop
  let e : ((Fin n → α) × (Fin n → β)) ≃ᵐ (Fin n → α × β) :=
    ⟨{ toFun := fun p i ↦ (p.1 i, p.2 i)
       invFun := fun f ↦ (fun i ↦ (f i).1, fun i ↦ (f i).2)
       left_inv := fun _ ↦ rfl
       right_inv := fun _ ↦ rfl },
      Measurable.of_discrete, Measurable.of_discrete⟩
  have hUV : condEntropyRVReal
      (fun (ω : Fin n → Ω) ↦ (fun i ↦ U (ω i), fun i ↦ V (ω i)))
      (fun (ω : Fin n → Ω) (i : Fin n) ↦ W (ω i))
      (PMF.pi (fun _ : Fin n ↦ q)).toMeasure =
      (n : ℝ) * condEntropyRVReal (fun ω₀ ↦ (U ω₀, V ω₀)) W q.toMeasure := by
    rw [← condEntropyRVReal_comp_equiv_left e (hUn.prodMk hVn).aemeasurable hWn.aemeasurable]
    exact condEntropyRVReal_pi_fin_comp q (hU.prodMk hV) hW n
  rw [condMutualInfoRVReal_def, condMutualInfoRVReal_def,
    condEntropyRVReal_pi_fin_comp q hU hW n,
    condEntropyRVReal_pi_fin_comp q hV hW n, hUV]
  ring

private lemma dmsCondEntropy_eq {L Y : Type*} {X : L → Type*}
    [Fintype Y] [MeasurableSpace Y] [∀ l, Fintype (X l)] [∀ l, MeasurableSpace (X l)]
    (p : PMF (Y × (∀ l : L, X l))) (S : Finset L) [Fintype (∀ l : S, X l.1)] :
    dmsCondEntropy p S =
      condEntropyRVReal dmsDealerRV (dmsCoalitionRV S) p.toMeasure := by
  rw [dmsCondEntropy_def]
  congr!

private lemma dmsCondMutualInfo_eq {L Y : Type*} {X : L → Type*}
    [Fintype Y] [MeasurableSpace Y] [∀ l, Fintype (X l)] [∀ l, MeasurableSpace (X l)]
    (p : PMF (Y × (∀ l : L, X l))) (A U : Finset L)
    [Fintype (∀ l : A, X l.1)] [Fintype (∀ l : U, X l.1)] :
    dmsCondMutualInfo p A U =
      condMutualInfoRVReal dmsDealerRV (dmsCoalitionRV A) (dmsCoalitionRV U) p.toMeasure := by
  rw [dmsCondMutualInfo_def]
  congr!

/-- **$n$-block DMS conditional entropy tensorization**:
$H(Y^n \mid X_U^n) = n H(Y \mid X_U)$ under the $n$-fold DMS block law `dmsBlockPMF p n`. -/
theorem condEntropyRVReal_dmsBlock {L Y : Type*} [DecidableEq L] {X : L → Type*}
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [∀ l, Fintype (X l)] [∀ l, MeasurableSpace (X l)] [∀ l, MeasurableSingletonClass (X l)]
    (p : PMF (Y × (∀ l : L, X l))) (n : ℕ) (U : Finset L) :
    condEntropyRVReal (dmsBlockDealerRV n) (dmsBlockCoalitionRV n U)
      (dmsBlockPMF p n).toMeasure =
      (n : ℝ) * dmsCondEntropy p U := by
  rw [dmsCondEntropy_eq, dmsBlockPMF_def, dmsBlockDealerRV_def, dmsBlockCoalitionRV_def]
  have h := condEntropyRVReal_pi_fin_comp p measurable_dmsDealerRV (measurable_dmsCoalitionRV U) n
  simpa only [dmsDealerRV_def, dmsCoalitionRV_def] using h

/-- **$n$-block DMS conditional mutual information tensorization**:
$I(Y^n; X_A^n \mid X_U^n) = n I(Y; X_A \mid X_U)$ under `dmsBlockPMF p n`. -/
theorem condMutualInfoRVReal_dmsBlock {L Y : Type*} [DecidableEq L] {X : L → Type*}
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [∀ l, Fintype (X l)] [∀ l, MeasurableSpace (X l)] [∀ l, MeasurableSingletonClass (X l)]
    (p : PMF (Y × (∀ l : L, X l))) (n : ℕ) (A U : Finset L) :
    condMutualInfoRVReal (dmsBlockDealerRV n) (dmsBlockCoalitionRV n A) (dmsBlockCoalitionRV n U)
      (dmsBlockPMF p n).toMeasure =
      (n : ℝ) * dmsCondMutualInfo p A U := by
  rw [dmsCondMutualInfo_eq, dmsBlockPMF_def, dmsBlockDealerRV_def, dmsBlockCoalitionRV_def,
    dmsBlockCoalitionRV_def]
  have h := condMutualInfoRVReal_pi_fin_comp p measurable_dmsDealerRV
    (measurable_dmsCoalitionRV A) (measurable_dmsCoalitionRV U) n
  simpa only [dmsDealerRV_def, dmsCoalitionRV_def] using h

end BlockTensorization

/-! ### 2. Finite-Blocklength and Asymptotic Converse (Theorem 2) -/

section Converse

variable {L : Type*} {T : ℕ} {Y : Type*} {X : L → Type*} {n : ℕ}

namespace AASStrategy

/-- Totalized fallback decoder mapping $(X_A^n, M^t)$ to `Fin (strat.keyCard t)` by replacing
decoding failure `none` with the default key `⟨0, strat.keyCard_pos t⟩`. -/
def fallbackDecode (strat : AASStrategy L T Y X n) (t : Fin T) (A : Finset L)
    (z : (Fin n → ∀ l : A, X l.1) ×
      (∀ i : {i : Fin T // i ≤ t}, Fin (strat.msgCard i.1))) :
    Fin (strat.keyCard t) :=
  (strat.decode t A z.1 z.2).getD ⟨0, strat.keyCard_pos t⟩

/-- Definitional unfolding of `AASStrategy.fallbackDecode`. -/
lemma fallbackDecode_def (strat : AASStrategy L T Y X n) (t : Fin T) (A : Finset L)
    (z : (Fin n → ∀ l : A, X l.1) ×
      (∀ i : {i : Fin T // i ≤ t}, Fin (strat.msgCard i.1))) :
    strat.fallbackDecode t A z =
      (strat.decode t A z.1 z.2).getD ⟨0, strat.keyCard_pos t⟩ := by rfl

/-- Evaluated on `(dmsBlockCoalitionRV n A ω, strat.msgHistoryRV aas t ω)`, `fallbackDecode`
unwraps `strat.decodedSecretRV aas t A ω` with fallback `⟨0, strat.keyCard_pos t⟩`. -/
@[simp, grind =] lemma fallbackDecode_obs (strat : AASStrategy L T Y X n)
    (aas : AdditiveAccessStructure L T) (t : Fin T) (A : Finset L)
    (ω : Fin n → (Y × (∀ l : L, X l))) :
    strat.fallbackDecode t A (dmsBlockCoalitionRV n A ω, strat.msgHistoryRV aas t ω) =
      (strat.decodedSecretRV aas t A ω).getD ⟨0, strat.keyCard_pos t⟩ := by
  rw [AASStrategy.decodedSecretRV_apply]
  rfl

/-- Whenever the totalized fallback decoder errs (`fallbackDecode ≠ S_t`), the partial decoder
`decodedSecretRV` also errs (`decodedSecretRV ≠ some S_t`). -/
theorem fallbackDecode_ne_subset_decodedSecretRV_ne (strat : AASStrategy L T Y X n)
    (aas : AdditiveAccessStructure L T) (t : Fin T) (A : Finset L) :
    {ω | strat.fallbackDecode t A
        (dmsBlockCoalitionRV n A ω, strat.msgHistoryRV aas t ω) ≠ strat.secretRV aas t ω} ⊆
      {ω | strat.decodedSecretRV aas t A ω ≠ some (strat.secretRV aas t ω)} := by
  intro ω hne hsome
  apply hne
  rw [fallbackDecode_obs strat aas t A, hsome, Option.getD_some]

/-- The error probability of `fallbackDecode` is at most `decodingErrorProb p strat aas t A`. -/
theorem measureReal_fallbackDecode_ne_le_decodingErrorProb
    [MeasurableSpace Y] [∀ l, MeasurableSpace (X l)]
    (p : PMF (Y × (∀ l : L, X l))) (strat : AASStrategy L T Y X n)
    (aas : AdditiveAccessStructure L T) (t : Fin T) (A : Finset L) :
    ((dmsBlockPMF p n).toMeasure).real
        {ω | strat.fallbackDecode t A
          (dmsBlockCoalitionRV n A ω, strat.msgHistoryRV aas t ω) ≠ strat.secretRV aas t ω} ≤
      decodingErrorProb p strat aas t A := by
  rw [decodingErrorProb_def]
  exact measureReal_mono (strat.fallbackDecode_ne_subset_decodedSecretRV_ne aas t A)

end AASStrategy

export AASStrategy
  (fallbackDecode fallbackDecode_def fallbackDecode_obs
   fallbackDecode_ne_subset_decodedSecretRV_ne
   measureReal_fallbackDecode_ne_le_decodingErrorProb)

/-- **Finite-blocklength information-theoretic converse bound** for secret sharing with an Additive
Access Structure: for any strategy `strat`, time step $t$, authorized coalition $A$, and
unauthorized coalition $U$,
$$H(S_t) \le I(S_t; M^t, X_U^n) + n I(Y; X_A \mid X_U) + H(S_t \mid X_A^n, M^t).$$ -/
theorem shannonEntropyRVReal_secretRV_le_add_dmsCondMutualInfo [DecidableEq L]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [∀ l, Fintype (X l)] [∀ l, MeasurableSpace (X l)] [∀ l, MeasurableSingletonClass (X l)]
    (p : PMF (Y × (∀ l : L, X l))) (strat : AASStrategy L T Y X n)
    (aas : AdditiveAccessStructure L T) (t : Fin T) (A U : Finset L) :
    shannonEntropyRVReal (strat.secretRV aas t) (dmsBlockPMF p n).toMeasure ≤
      secrecyLeakage p strat aas t U + (n : ℝ) * dmsCondMutualInfo p A U +
        condEntropyRVReal (strat.secretRV aas t)
          (fun ω ↦ (dmsBlockCoalitionRV n A ω, strat.msgHistoryRV aas t ω))
          (dmsBlockPMF p n).toMeasure := by
  have hS : AEMeasurable (strat.secretRV aas t) (dmsBlockPMF p n).toMeasure :=
    (strat.measurable_secretRV aas t).aemeasurable
  have hM : AEMeasurable (strat.msgHistoryRV aas t) (dmsBlockPMF p n).toMeasure :=
    (strat.measurable_msgHistoryRV aas t).aemeasurable
  have hY : AEMeasurable (dmsBlockDealerRV (X := X) n) (dmsBlockPMF p n).toMeasure :=
    (measurable_dmsBlockDealerRV n).aemeasurable
  have hXA : AEMeasurable (dmsBlockCoalitionRV (Y := Y) n A) (dmsBlockPMF p n).toMeasure :=
    (measurable_dmsBlockCoalitionRV n A).aemeasurable
  have hXU : AEMeasurable (dmsBlockCoalitionRV (Y := Y) n U) (dmsBlockPMF p n).toMeasure :=
    (measurable_dmsBlockCoalitionRV n U).aemeasurable
  -- Step 1: I(S_t; M^t, X_U^n) = H(S_t) - H(S_t | M^t, X_U^n)
  have h_sec : secrecyLeakage p strat aas t U =
      shannonEntropyRVReal (strat.secretRV aas t) (dmsBlockPMF p n).toMeasure -
        condEntropyRVReal (strat.secretRV aas t)
          (fun ω ↦ (strat.msgHistoryRV aas t ω, dmsBlockCoalitionRV n U ω))
          (dmsBlockPMF p n).toMeasure := by
    rw [secrecyLeakage_def]
    exact toReal_mutualInfoRV_eq_sub_condEntropyRVReal hS (hM.prodMk hXU)
  -- Step 2: Symmetry of I(S_t; X_A^n | M^t, X_U^n) = I(X_A^n; S_t | M^t, X_U^n)
  have h_cmi1 :
      condEntropyRVReal (strat.secretRV aas t)
        (fun ω ↦ (strat.msgHistoryRV aas t ω, dmsBlockCoalitionRV n U ω))
        (dmsBlockPMF p n).toMeasure -
      condEntropyRVReal (strat.secretRV aas t)
        (fun ω ↦ (dmsBlockCoalitionRV n A ω,
          (strat.msgHistoryRV aas t ω, dmsBlockCoalitionRV n U ω)))
        (dmsBlockPMF p n).toMeasure =
      condEntropyRVReal (dmsBlockCoalitionRV n A)
        (fun ω ↦ (strat.msgHistoryRV aas t ω, dmsBlockCoalitionRV n U ω))
        (dmsBlockPMF p n).toMeasure -
      condEntropyRVReal (dmsBlockCoalitionRV n A)
        (fun ω ↦ (strat.secretRV aas t ω,
          (strat.msgHistoryRV aas t ω, dmsBlockCoalitionRV n U ω)))
        (dmsBlockPMF p n).toMeasure := by
    rw [← condMutualInfoRVReal_eq_cond_sub hS hXA (hM.prodMk hXU),
      ← condMutualInfoRVReal_eq_cond_sub hXA hS (hM.prodMk hXU),
      condMutualInfoRVReal_comm hS hXA (hM.prodMk hXU)]
  -- Step 3: Conditioning X_A^n on M^t reduces entropy: H(X_A^n | M^t, X_U^n) ≤ H(X_A^n | X_U^n)
  have h_dropM :
      condEntropyRVReal (dmsBlockCoalitionRV n A)
        (fun ω ↦ (strat.msgHistoryRV aas t ω, dmsBlockCoalitionRV n U ω))
        (dmsBlockPMF p n).toMeasure ≤
      condEntropyRVReal (dmsBlockCoalitionRV n A) (dmsBlockCoalitionRV n U)
        (dmsBlockPMF p n).toMeasure :=
    condEntropyRVReal_prod_right_le hXA hM hXU
  -- Step 4: Data processing along (Y^n, X_U^n) ↦ (S_t, (M^t, X_U^n))
  let enc : (Fin n → Y) × (Fin n → ∀ l : U, X l.1) →
      Fin (strat.keyCard t) ×
        ((∀ i : {i : Fin T // i ≤ t}, Fin (strat.msgCard i.1)) ×
          (Fin n → ∀ l : U, X l.1)) :=
    fun z ↦ (strat.dealerSecret aas z.1 t,
      (fun i ↦ strat.dealerMsg aas z.1 i.1, z.2))
  have henc_comp : enc ∘ (fun ω ↦ (dmsBlockDealerRV n ω, dmsBlockCoalitionRV n U ω)) =
      fun ω ↦ (strat.secretRV aas t ω,
        (strat.msgHistoryRV aas t ω, dmsBlockCoalitionRV n U ω)) := by
    funext ω
    dsimp only [Function.comp_apply, enc]
    refine Prod.ext (AASStrategy.secretRV_apply _ _ _ _).symm (Prod.ext ?_ rfl)
    funext i
    dsimp only
    rw [AASStrategy.msgHistoryRV_apply, AASStrategy.msgRV_apply]
  have h_dpi :
      condEntropyRVReal (dmsBlockCoalitionRV n A)
        (fun ω ↦ (dmsBlockDealerRV n ω, dmsBlockCoalitionRV n U ω))
        (dmsBlockPMF p n).toMeasure ≤
      condEntropyRVReal (dmsBlockCoalitionRV n A)
        (fun ω ↦ (strat.secretRV aas t ω,
          (strat.msgHistoryRV aas t ω, dmsBlockCoalitionRV n U ω)))
        (dmsBlockPMF p n).toMeasure := by
    rw [← henc_comp]
    exact condEntropyRVReal_le_comp_right (h := enc) hXA (hY.prodMk hXU) Measurable.of_discrete
  -- Step 5: H(X_A^n | X_U^n) - H(X_A^n | Y^n, X_U^n) = I(Y^n; X_A^n | X_U^n) = n I(Y; X_A | X_U)
  have h_cmi2 :
      condEntropyRVReal (dmsBlockCoalitionRV n A) (dmsBlockCoalitionRV n U)
        (dmsBlockPMF p n).toMeasure -
      condEntropyRVReal (dmsBlockCoalitionRV n A)
        (fun ω ↦ (dmsBlockDealerRV n ω, dmsBlockCoalitionRV n U ω))
        (dmsBlockPMF p n).toMeasure =
      (n : ℝ) * dmsCondMutualInfo p A U := by
    rw [← condMutualInfoRVReal_eq_cond_sub hXA hY hXU,
      condMutualInfoRVReal_comm hXA hY hXU,
      condMutualInfoRVReal_dmsBlock p n A U]
  -- Step 6: Dropping X_U^n from the conditioning of S_t cannot decrease conditional entropy
  let projAM :
      (Fin n → ∀ l : A, X l.1) ×
        ((∀ i : {i : Fin T // i ≤ t}, Fin (strat.msgCard i.1)) ×
          (Fin n → ∀ l : U, X l.1)) →
      (Fin n → ∀ l : A, X l.1) ×
        (∀ i : {i : Fin T // i ≤ t}, Fin (strat.msgCard i.1)) :=
    fun z ↦ (z.1, z.2.1)
  have hproj_comp : projAM ∘ (fun ω ↦ (dmsBlockCoalitionRV n A ω,
      (strat.msgHistoryRV aas t ω, dmsBlockCoalitionRV n U ω))) =
      fun ω ↦ (dmsBlockCoalitionRV n A ω, strat.msgHistoryRV aas t ω) := by rfl
  have h_dropU :
      condEntropyRVReal (strat.secretRV aas t)
        (fun ω ↦ (dmsBlockCoalitionRV n A ω,
          (strat.msgHistoryRV aas t ω, dmsBlockCoalitionRV n U ω)))
        (dmsBlockPMF p n).toMeasure ≤
      condEntropyRVReal (strat.secretRV aas t)
        (fun ω ↦ (dmsBlockCoalitionRV n A ω, strat.msgHistoryRV aas t ω))
        (dmsBlockPMF p n).toMeasure := by
    conv_rhs => rw [← hproj_comp]
    exact condEntropyRVReal_le_comp_right (h := projAM) hS (hXA.prodMk (hM.prodMk hXU))
      Measurable.of_discrete
  linarith

/-- **Fano bound on authorized coalition secret uncertainty** (in terms of `Real.binEntropy` of the
totalized fallback decoder error probability and `decodingErrorProb`):
$$H(S_t \mid X_A^n, M^t) \le h_{\mathrm{bin}}(p_e^{\mathrm{fb}}) +
  \mathbb{P}[\hat{S}_t(A) \ne S_t] \log |\mathcal{S}_t|.$$ -/
theorem condEntropyRVReal_secretRV_le_binEntropy_add [DecidableEq L]
    [Finite Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [∀ l, Fintype (X l)] [∀ l, MeasurableSpace (X l)] [∀ l, MeasurableSingletonClass (X l)]
    (p : PMF (Y × (∀ l : L, X l))) (strat : AASStrategy L T Y X n)
    (aas : AdditiveAccessStructure L T) (t : Fin T) (A : Finset L) :
    condEntropyRVReal (strat.secretRV aas t)
        (fun ω ↦ (dmsBlockCoalitionRV n A ω, strat.msgHistoryRV aas t ω))
        (dmsBlockPMF p n).toMeasure ≤
      Real.binEntropy (((dmsBlockPMF p n).toMeasure).real {ω | strat.fallbackDecode t A
        (dmsBlockCoalitionRV n A ω, strat.msgHistoryRV aas t ω) ≠ strat.secretRV aas t ω}) +
        decodingErrorProb p strat aas t A * Real.log (strat.keyCard t : ℝ) := by
  set P := (dmsBlockPMF p n).toMeasure
  set pe := P.real {ω | strat.fallbackDecode t A
    (dmsBlockCoalitionRV n A ω, strat.msgHistoryRV aas t ω) ≠ strat.secretRV aas t ω}
  have hS : AEMeasurable (strat.secretRV aas t) P :=
    (strat.measurable_secretRV aas t).aemeasurable
  have hAM : AEMeasurable
      (fun ω ↦ (dmsBlockCoalitionRV n A ω, strat.msgHistoryRV aas t ω)) P :=
    ((measurable_dmsBlockCoalitionRV n A).prodMk (strat.measurable_msgHistoryRV aas t)).aemeasurable
  have hpe_le : pe ≤ decodingErrorProb p strat aas t A :=
    strat.measureReal_fallbackDecode_ne_le_decodingErrorProb p aas t A
  have hpe_le1 : pe ≤ 1 := hpe_le.trans (decodingErrorProb_le_one p strat aas t A)
  have hpos : 1 ≤ strat.keyCard t := strat.keyCard_pos t
  rcases eq_or_lt_of_le hpos with hcard1 | hcard2
  · have hle_ent :
        condEntropyRVReal (strat.secretRV aas t)
          (fun ω ↦ (dmsBlockCoalitionRV n A ω, strat.msgHistoryRV aas t ω)) P ≤ 0 := by
      calc condEntropyRVReal (strat.secretRV aas t)
            (fun ω ↦ (dmsBlockCoalitionRV n A ω, strat.msgHistoryRV aas t ω)) P
          ≤ shannonEntropyRVReal (strat.secretRV aas t) P :=
            condEntropyRVReal_le_shannonEntropyRVReal hS hAM
        _ ≤ Real.log (Fintype.card (Fin (strat.keyCard t)) : ℝ) := by
            rw [shannonEntropyRVReal_def]
            exact shannonEntropyReal_le_log_card _
        _ = 0 := by rw [Fintype.card_fin, ← hcard1, Nat.cast_one, Real.log_one]
    have hbin_nn : 0 ≤ Real.binEntropy pe := Real.binEntropy_nonneg measureReal_nonneg hpe_le1
    have hmul_nn : 0 ≤ decodingErrorProb p strat aas t A * Real.log (strat.keyCard t : ℝ) := by
      rw [← hcard1, Nat.cast_one, Real.log_one, mul_zero]
    linarith
  · have hcard_fin : 2 ≤ Fintype.card (Fin (strat.keyCard t)) := by
      rw [Fintype.card_fin]; exact hcard2
    have hfano := condEntropyRVReal_le_binEntropy_add_mul_log hcard_fin hS hAM
      (Measurable.of_discrete (f := strat.fallbackDecode t A))
    rw [Fintype.card_fin] at hfano
    have hcast2 : (2 : ℝ) ≤ (strat.keyCard t : ℝ) := by exact_mod_cast hcard2
    have hlog_le : Real.log ((strat.keyCard t : ℝ) - 1) ≤ Real.log (strat.keyCard t : ℝ) :=
      Real.log_le_log (by linarith) (by linarith)
    have hlog_nn : 0 ≤ Real.log (strat.keyCard t : ℝ) := Real.log_nonneg (by linarith)
    have hmul_le : pe * Real.log ((strat.keyCard t : ℝ) - 1) ≤
        decodingErrorProb p strat aas t A * Real.log (strat.keyCard t : ℝ) := by
      calc pe * Real.log ((strat.keyCard t : ℝ) - 1)
          ≤ pe * Real.log (strat.keyCard t : ℝ) :=
            mul_le_mul_of_nonneg_left hlog_le measureReal_nonneg
        _ ≤ decodingErrorProb p strat aas t A * Real.log (strat.keyCard t : ℝ) :=
            mul_le_mul_of_nonneg_right hpe_le hlog_nn
    exact hfano.trans (add_le_add_right hmul_le _)

/-- **Fano bound on authorized coalition secret uncertainty** using
$h_{\mathrm{bin}}(p_e) \le \log 2$:
$$H(S_t \mid X_A^n, M^t) \le \log 2 + \mathbb{P}[\hat{S}_t(A) \ne S_t] \log |\mathcal{S}_t|.$$ -/
theorem condEntropyRVReal_secretRV_le_log_two_add [DecidableEq L]
    [Finite Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [∀ l, Fintype (X l)] [∀ l, MeasurableSpace (X l)] [∀ l, MeasurableSingletonClass (X l)]
    (p : PMF (Y × (∀ l : L, X l))) (strat : AASStrategy L T Y X n)
    (aas : AdditiveAccessStructure L T) (t : Fin T) (A : Finset L) :
    condEntropyRVReal (strat.secretRV aas t)
        (fun ω ↦ (dmsBlockCoalitionRV n A ω, strat.msgHistoryRV aas t ω))
        (dmsBlockPMF p n).toMeasure ≤
      Real.log 2 +
        decodingErrorProb p strat aas t A * Real.log (strat.keyCard t : ℝ) :=
  (condEntropyRVReal_secretRV_le_binEntropy_add p strat aas t A).trans
    (add_le_add_left Real.binEntropy_le_log_two _)

/-- **Non-asymptotic normalized secret rate upper bound** at positive blocklength $n \ge 1$:
$$R_t \le I(Y; X_A \mid X_U) +
  \frac{(\log |\mathcal{S}_t| - H(S_t)) + I(S_t; M^t, X_U^n) + \log 2}{n}
  + \mathbb{P}[\hat{S}_t(A) \ne S_t]\, R_t.$$ -/
theorem secretRate_le_of_positive_blocklength
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [∀ l, Fintype (X l)] [∀ l, MeasurableSpace (X l)] [∀ l, MeasurableSingletonClass (X l)]
    (p : PMF (Y × (∀ l : L, X l))) (strat : AASStrategy L T Y X n)
    (aas : AdditiveAccessStructure L T) (t : Fin T) (A U : Finset L) (hn : 1 ≤ n) :
    strat.secretRate t ≤
      dmsCondMutualInfo p A U +
        (uniformityDeficit p strat aas t + secrecyLeakage p strat aas t U + Real.log 2) *
          ((n : ℝ))⁻¹ +
        decodingErrorProb p strat aas t A * strat.secretRate t := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h1 := shannonEntropyRVReal_secretRV_le_add_dmsCondMutualInfo p strat aas t A U
  have h2 := condEntropyRVReal_secretRV_le_log_two_add p strat aas t A
  have h3 := uniformityDeficit_def p strat aas t
  have hlog : Real.log (strat.keyCard t : ℝ) ≤
      (n : ℝ) * dmsCondMutualInfo p A U +
        (uniformityDeficit p strat aas t + secrecyLeakage p strat aas t U + Real.log 2) +
        decodingErrorProb p strat aas t A * Real.log (strat.keyCard t : ℝ) := by
    linarith
  have hdiv := mul_le_mul_of_nonneg_right hlog (inv_nonneg.2 hn_pos.le)
  rw [secretRate_def, div_eq_mul_inv]
  have hrhs : ((n : ℝ) * dmsCondMutualInfo p A U +
      (uniformityDeficit p strat aas t + secrecyLeakage p strat aas t U + Real.log 2) +
      decodingErrorProb p strat aas t A * Real.log (strat.keyCard t : ℝ)) * ((n : ℝ))⁻¹ =
      dmsCondMutualInfo p A U +
        (uniformityDeficit p strat aas t + secrecyLeakage p strat aas t U + Real.log 2) *
          ((n : ℝ))⁻¹ +
        decodingErrorProb p strat aas t A * (Real.log (strat.keyCard t : ℝ) * ((n : ℝ))⁻¹) := by
    have hne : (n : ℝ) ≠ 0 := hn_pos.ne'
    calc ((n : ℝ) * dmsCondMutualInfo p A U +
          (uniformityDeficit p strat aas t + secrecyLeakage p strat aas t U + Real.log 2) +
          decodingErrorProb p strat aas t A * Real.log (strat.keyCard t : ℝ)) * ((n : ℝ))⁻¹
        = ((n : ℝ) * ((n : ℝ))⁻¹) * dmsCondMutualInfo p A U +
          (uniformityDeficit p strat aas t + secrecyLeakage p strat aas t U + Real.log 2) *
            ((n : ℝ))⁻¹ +
          decodingErrorProb p strat aas t A * (Real.log (strat.keyCard t : ℝ) * ((n : ℝ))⁻¹) := by
          ring
      _ = dmsCondMutualInfo p A U +
          (uniformityDeficit p strat aas t + secrecyLeakage p strat aas t U + Real.log 2) *
            ((n : ℝ))⁻¹ +
          decodingErrorProb p strat aas t A * (Real.log (strat.keyCard t : ℝ) * ((n : ℝ))⁻¹) := by
          rw [mul_inv_cancel₀ hne, one_mul]
  linarith

/-- **Theorem 2 (pointwise form)** of Miller–Chou, arXiv:2601.09640v1:
if a rate tuple $R$ is achievable for discrete memoryless source $p$ and Additive Access Structure
`aas`, then for every time step $t$, unauthorized coalition $U \in \mathbb{U}_t$, and authorized
coalition $A \in \mathbb{A}_t$,
$$R_t \le I(Y; X_A \mid X_U).$$ -/
theorem IsAchievableAASRateTuple.rate_le_dmsCondMutualInfo
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [∀ l, Fintype (X l)] [∀ l, MeasurableSpace (X l)] [∀ l, MeasurableSingletonClass (X l)]
    {p : PMF (Y × (∀ l : L, X l))} {aas : AdditiveAccessStructure L T} {R : Fin T → ℝ}
    (h : IsAchievableAASRateTuple p aas R) (t : Fin T)
    {U : Finset L} (hU : U ∈ aas.unauth t) {A : Finset L} (hA : A ∈ aas.auth t) :
    R t ≤ dmsCondMutualInfo p A U := by
  rw [isAchievableAASRateTuple_iff] at h
  obtain ⟨strat, hstrat⟩ := h
  obtain ⟨hRate, hErr, hSec, hUnif⟩ := hstrat t
  have hinv : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ))⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hrhs : Filter.Tendsto
      (fun n : ℕ ↦ dmsCondMutualInfo p A U +
        (uniformityDeficit p (strat n) aas t +
          secrecyLeakage p (strat n) aas t U + Real.log 2) * ((n : ℝ))⁻¹ +
        decodingErrorProb p (strat n) aas t A * (strat n).secretRate t)
      Filter.atTop (nhds (dmsCondMutualInfo p A U)) := by
    have h1 : Filter.Tendsto
        (fun n : ℕ ↦ (uniformityDeficit p (strat n) aas t +
          secrecyLeakage p (strat n) aas t U + Real.log 2) * ((n : ℝ))⁻¹)
        Filter.atTop (nhds ((0 + 0 + Real.log 2) * 0)) :=
      ((hUnif.add (hSec U hU)).add tendsto_const_nhds).mul hinv
    have h2 : Filter.Tendsto
        (fun n : ℕ ↦ decodingErrorProb p (strat n) aas t A * (strat n).secretRate t)
        Filter.atTop (nhds (0 * R t)) :=
      (hErr A hA).mul hRate
    simpa using (tendsto_const_nhds.add h1).add h2
  refine le_of_tendsto_of_tendsto hRate hrhs (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  exact secretRate_le_of_positive_blocklength p (strat n) aas t A U hn

/-- **Theorem 2 (min-min form)** of Miller–Chou, arXiv:2601.09640v1:
if a rate tuple $R$ is achievable for discrete memoryless source $p$ and Additive Access Structure
`aas`, then at every time step $t$ with $\mathbb{U}_t \ne \emptyset$,
$$R_t \le \min_{U \in \mathbb{U}_t} \min_{A \in \mathbb{A}_t} I(Y; X_A \mid X_U).$$ -/
theorem IsAchievableAASRateTuple.rate_le_inf_dmsCondMutualInfo
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [∀ l, Fintype (X l)] [∀ l, MeasurableSpace (X l)] [∀ l, MeasurableSingletonClass (X l)]
    {p : PMF (Y × (∀ l : L, X l))} {aas : AdditiveAccessStructure L T} {R : Fin T → ℝ}
    (h : IsAchievableAASRateTuple p aas R) (t : Fin T) (hU : (aas.unauth t).Nonempty) :
    R t ≤ (aas.unauth t).inf' hU
      (fun U ↦ (aas.auth t).inf' (aas.auth_nonempty t) (fun A ↦ dmsCondMutualInfo p A U)) := by
  refine Finset.le_inf' _ _ fun U hUt ↦
    Finset.le_inf' _ _ fun A hAt ↦
      h.rate_le_dmsCondMutualInfo t hUt hAt

end Converse

/-! ### 3. Independent Private-Key DMS Model, Proposition 1, and Theorem 3 Formulas -/

section PrivateKeyAndThresholdCapacity

variable {L K : Type*}

/-- **Independent private-key DMS** where each participant $l \in \mathcal{L}$ observes an
independent private key $X_l \sim p_X$ on key alphabet $K$ and the dealer observes the full tuple
$Y = X_{\mathcal{L}}$ (Section III, Theorem 3 / Appendix Proposition 1 of Miller–Chou,
arXiv:2601.09640v1). -/
def privateKeyDMS (L : Type*) [Fintype L] {K : Type*} (pX : PMF K) :
    PMF ((∀ _ : L, K) × (∀ _ : L, K)) :=
  (PMF.pi (fun _ : L ↦ pX)).map (fun x ↦ (x, x))

/-- Definitional unfolding of `privateKeyDMS`. -/
lemma privateKeyDMS_def (L : Type*) [Fintype L] {K : Type*} (pX : PMF K) :
    privateKeyDMS L pX = (PMF.pi (fun _ : L ↦ pX)).map (fun x ↦ (x, x)) := by rfl

/-- **Uniform independent private-key DMS** of Theorem 3 (Miller–Chou, arXiv:2601.09640v1),
where each participant shares an independent uniform private key on $K$ with the dealer
($Y = X_{\mathcal{L}}$, $p_{X_l}(x_l) = 1 / |K|$). -/
def uniformPrivateKeyDMS (L K : Type*) [Fintype L] [Fintype K] [Nonempty K] :
    PMF ((∀ _ : L, K) × (∀ _ : L, K)) :=
  privateKeyDMS L (PMF.uniformFintype K)

/-- Definitional unfolding of `uniformPrivateKeyDMS`. -/
lemma uniformPrivateKeyDMS_def (L K : Type*) [Fintype L] [Fintype K] [Nonempty K] :
    uniformPrivateKeyDMS L K = privateKeyDMS L (PMF.uniformFintype K) := by rfl

/-- Restricting a finite product distribution `PMF.pi p` on `∀ l : L, α l` to a subset of
coordinates `S : Finset L` yields `PMF.pi (fun l : S ↦ p l.1)`. -/
theorem pmf_pi_map_restrict [Fintype L] {α : L → Type*}
    (p : ∀ l : L, PMF (α l)) (S : Finset L) :
    (PMF.pi p).map (fun (x : ∀ l : L, α l) (l : S) ↦ x l.1) =
      PMF.pi (fun l : S ↦ p l.1) := by
  classical
  let e : (∀ l : L, α l) ≃ (∀ l : {l : L // l ∈ S}, α l.1) × (∀ l : {l : L // l ∉ S}, α l.1) :=
    Equiv.piEquivPiSubtypeProd (fun l : L ↦ l ∈ S) α
  have hmap_e : (PMF.pi p).map e =
      (PMF.pi (fun l : {l : L // l ∈ S} ↦ p l.1)).prod
        (PMF.pi (fun l : {l : L // l ∉ S} ↦ p l.1)) := by
    ext ⟨x₁, x₂⟩
    have h1 : ∀ l : {l : L // l ∈ S}, p l.1 (e.symm (x₁, x₂) l.1) = p l.1 (x₁ l) := fun l ↦ by
      change p l.1 (if h : l.1 ∈ S then x₁ ⟨l.1, h⟩ else x₂ ⟨l.1, h⟩) = p l.1 (x₁ l)
      rw [dite_eq_left l.2]
    have h2 : ∀ l : {l : L // l ∉ S}, p l.1 (e.symm (x₁, x₂) l.1) = p l.1 (x₂ l) := fun l ↦ by
      change p l.1 (if h : l.1 ∈ S then x₁ ⟨l.1, h⟩ else x₂ ⟨l.1, h⟩) = p l.1 (x₂ l)
      rw [dite_eq_right l.2]
    rw [pmf_map_equiv_apply, PMF.prod_apply, PMF.pi_apply, PMF.pi_apply, PMF.pi_apply,
      ← Fintype.prod_subtype_mul_prod_subtype (p := fun l : L ↦ l ∈ S)
        (f := fun l ↦ p l (e.symm (x₁, x₂) l))]
    simp_rw [h1, h2]
    congr!
  have hcomp : (fun (x : ∀ l : L, α l) (l : S) ↦ x l.1) = Prod.fst ∘ e := rfl
  rw [hcomp, ← PMF.map_comp, hmap_e, pmf_prod_map_fst]

/-- **Single-letter conditional entropy under `privateKeyDMS`**
(Appendix Proposition 1, lines 1028–1035 of Miller–Chou, arXiv:2601.09640v1):
for any coalition $S \subseteq \mathcal{L}$,
$$H(Y \mid X_S) = H(X_{\mathcal{L}} \mid X_S) = (|\mathcal{L}| - |S|)\, H(X).$$ -/
theorem dmsCondEntropy_privateKeyDMS [Fintype L] [DecidableEq L]
    [Fintype K] [MeasurableSpace K] [MeasurableSingletonClass K]
    (pX : PMF K) (S : Finset L) :
    dmsCondEntropy (privateKeyDMS L pX) S =
      ((Fintype.card L - S.card : ℕ) : ℝ) * pmfShannonEntropyReal pX := by
  have hY : Measurable (dmsDealerRV (Y := ∀ _ : L, K) (X := fun _ : L ↦ K)) :=
    measurable_dmsDealerRV
  have hXS : Measurable (dmsCoalitionRV (Y := ∀ _ : L, K) (X := fun _ : L ↦ K) S) :=
    measurable_dmsCoalitionRV S
  have hchain := shannonEntropyRVReal_prod_eq_right (P := (privateKeyDMS L pX).toMeasure)
    hY.aemeasurable hXS.aemeasurable
  have hjoint : shannonEntropyRVReal
      (fun ω ↦ (dmsDealerRV ω, dmsCoalitionRV S ω)) (privateKeyDMS L pX).toMeasure =
      (Fintype.card L : ℝ) * pmfShannonEntropyReal pX := by
    rw [shannonEntropyRVReal_def, PMF.toMeasure_map _ _ (hY.prodMk hXS),
      shannonEntropyReal_toMeasure, privateKeyDMS_def, PMF.map_comp]
    simp_rw [dmsDealerRV_def, dmsCoalitionRV_def]
    rw [pmfShannonEntropyReal_map_of_injective _ (fun x₁ x₂ h ↦ (Prod.mk.injEq .. ▸ h).1),
      pmfShannonEntropyReal_pi_const]
  have hmarg : shannonEntropyRVReal (dmsCoalitionRV S) (privateKeyDMS L pX).toMeasure =
      (S.card : ℝ) * pmfShannonEntropyReal pX := by
    rw [shannonEntropyRVReal_def, PMF.toMeasure_map _ _ hXS,
      shannonEntropyReal_toMeasure, privateKeyDMS_def, PMF.map_comp]
    simp_rw [dmsCoalitionRV_def]
    have hcomp : ((fun (ω : (∀ _ : L, K) × (∀ _ : L, K)) (l : S) ↦ ω.2 l.1) ∘
        fun x : ∀ _ : L, K ↦ (x, x)) = fun x (l : S) ↦ x l.1 := rfl
    rw [hcomp, pmf_pi_map_restrict (fun _ : L ↦ pX) S, pmfShannonEntropyReal_pi_const,
      Fintype.card_coe]
  rw [dmsCondEntropy_eq, Nat.cast_sub (Finset.card_le_univ S)]
  linarith

/-- For any discrete memoryless source $p_{Y X_{\mathcal{L}}}$ and coalitions
$A, U \subseteq \mathcal{L}$,
$$I(Y; X_A \mid X_U) = H(Y \mid X_U) - H(Y \mid X_{A \cup U})$$
(Appendix Proposition 1, lines 1047–1052 of Miller–Chou, arXiv:2601.09640v1). -/
theorem dmsCondMutualInfo_eq_sub_union [DecidableEq L] {Y : Type*} {X : L → Type*}
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [∀ l, Fintype (X l)] [∀ l, MeasurableSpace (X l)] [∀ l, MeasurableSingletonClass (X l)]
    (p : PMF (Y × (∀ l : L, X l))) (A U : Finset L) :
    dmsCondMutualInfo p A U = dmsCondEntropy p U - dmsCondEntropy p (A ∪ U) := by
  have hY : AEMeasurable (dmsDealerRV (Y := Y) (X := X)) p.toMeasure :=
    measurable_dmsDealerRV.aemeasurable
  have hXA : AEMeasurable (dmsCoalitionRV (Y := Y) (X := X) A) p.toMeasure :=
    (measurable_dmsCoalitionRV A).aemeasurable
  have hXU : AEMeasurable (dmsCoalitionRV (Y := Y) (X := X) U) p.toMeasure :=
    (measurable_dmsCoalitionRV U).aemeasurable
  have hXAU : AEMeasurable (dmsCoalitionRV (Y := Y) (X := X) (A ∪ U)) p.toMeasure :=
    (measurable_dmsCoalitionRV (A ∪ U)).aemeasurable
  let splitAU : (∀ l : ↥(A ∪ U), X l.1) → (∀ l : A, X l.1) × (∀ l : U, X l.1) :=
    fun z ↦ (fun l ↦ z ⟨l.1, Finset.mem_union_left U l.2⟩,
      fun l ↦ z ⟨l.1, Finset.mem_union_right A l.2⟩)
  let mergeAU : (∀ l : A, X l.1) × (∀ l : U, X l.1) → (∀ l : ↥(A ∪ U), X l.1) :=
    fun z l ↦ if hA : l.1 ∈ A then z.1 ⟨l.1, hA⟩
      else z.2 ⟨l.1, (Finset.mem_union.mp l.2).resolve_left hA⟩
  have hsplit_comp : splitAU ∘ dmsCoalitionRV (Y := Y) (X := X) (A ∪ U) =
      fun ω ↦ (dmsCoalitionRV A ω, dmsCoalitionRV U ω) := by
    funext ω
    ext l <;> simp [splitAU, dmsCoalitionRV_apply]
  have hmerge_comp : mergeAU ∘ (fun ω ↦ (dmsCoalitionRV (Y := Y) (X := X) A ω,
      dmsCoalitionRV U ω)) = dmsCoalitionRV (A ∪ U) := by
    funext ω l
    dsimp only [Function.comp_apply, mergeAU]
    simp only [dmsCoalitionRV_apply]
    split_ifs <;> rfl
  have hle1 : condEntropyRVReal dmsDealerRV (dmsCoalitionRV (A ∪ U)) p.toMeasure ≤
      condEntropyRVReal dmsDealerRV
        (fun ω ↦ (dmsCoalitionRV A ω, dmsCoalitionRV U ω)) p.toMeasure := by
    rw [← hsplit_comp]
    exact condEntropyRVReal_le_comp_right (h := splitAU) hY hXAU Measurable.of_discrete
  have hle2 : condEntropyRVReal dmsDealerRV
        (fun ω ↦ (dmsCoalitionRV A ω, dmsCoalitionRV U ω)) p.toMeasure ≤
      condEntropyRVReal dmsDealerRV (dmsCoalitionRV (A ∪ U)) p.toMeasure := by
    conv_rhs => rw [← hmerge_comp]
    exact condEntropyRVReal_le_comp_right (h := mergeAU) hY (hXA.prodMk hXU) Measurable.of_discrete
  rw [dmsCondMutualInfo_eq, dmsCondEntropy_eq, dmsCondEntropy_eq,
    condMutualInfoRVReal_eq_cond_sub hY hXA hXU, le_antisymm hle2 hle1]

/-- **Single-letter conditional mutual information under `privateKeyDMS` in union-minus-unauthorized
form** (Appendix Proposition 1, line 1060 of Miller–Chou, arXiv:2601.09640v1):
$$I(Y; X_A \mid X_U) = (|A \cup U| - |U|)\, H(X).$$ -/
theorem dmsCondMutualInfo_privateKeyDMS [Fintype L] [DecidableEq L]
    [Fintype K] [MeasurableSpace K] [MeasurableSingletonClass K]
    (pX : PMF K) (A U : Finset L) :
    dmsCondMutualInfo (privateKeyDMS L pX) A U =
      (((A ∪ U).card - U.card : ℕ) : ℝ) * pmfShannonEntropyReal pX := by
  have hU_le : U.card ≤ (A ∪ U).card := Finset.card_le_card Finset.subset_union_right
  have hAU_le : (A ∪ U).card ≤ Fintype.card L := Finset.card_le_univ (A ∪ U)
  rw [dmsCondMutualInfo_eq_sub_union, dmsCondEntropy_privateKeyDMS, dmsCondEntropy_privateKeyDMS,
    Nat.cast_sub (hU_le.trans hAU_le), Nat.cast_sub hAU_le, Nat.cast_sub hU_le]
  ring

/-- **Single-letter conditional mutual information under `privateKeyDMS` in
authorized-minus-intersection form** (Appendix Proposition 1, line 1062 of Miller–Chou,
arXiv:2601.09640v1):
$$I(Y; X_A \mid X_U) = (|A| - |A \cap U|)\, H(X).$$ -/
theorem dmsCondMutualInfo_privateKeyDMS_eq_sub_inter [Fintype L] [DecidableEq L]
    [Fintype K] [MeasurableSpace K] [MeasurableSingletonClass K]
    (pX : PMF K) (A U : Finset L) :
    dmsCondMutualInfo (privateKeyDMS L pX) A U =
      ((A.card - (A ∩ U).card : ℕ) : ℝ) * pmfShannonEntropyReal pX := by
  have hcard : (A ∪ U).card - U.card = A.card - (A ∩ U).card := by
    have h := Finset.card_union_add_card_inter A U
    omega
  rw [dmsCondMutualInfo_privateKeyDMS, hcard]

/-- **Minimum unauthorized conditional entropy over `thresholdUnauth v` under `privateKeyDMS`**
(Appendix Proposition 1, lines 1025–1034 of Miller–Chou, arXiv:2601.09640v1):
for $v \le |\mathcal{L}|$,
$$\min_{U \in \mathbb{U}_t} H(Y \mid X_U) = (|\mathcal{L}| - v)\, H(X).$$ -/
theorem inf_thresholdUnauth_dmsCondEntropy_privateKeyDMS [Fintype L] [DecidableEq L]
    [Fintype K] [MeasurableSpace K] [MeasurableSingletonClass K]
    (pX : PMF K) {v : ℕ} (hv : v ≤ Fintype.card L) :
    (thresholdUnauth (L := L) v).inf' (thresholdUnauth_nonempty v)
        (dmsCondEntropy (privateKeyDMS L pX)) =
      ((Fintype.card L - v : ℕ) : ℝ) * pmfShannonEntropyReal pX := by
  refine le_antisymm ?_ ?_
  · obtain ⟨U, _, hUcard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset L))
      (by simpa using hv)
    have hUmem : U ∈ thresholdUnauth (L := L) v := mem_thresholdUnauth_iff.mpr hUcard.le
    calc (thresholdUnauth (L := L) v).inf' (thresholdUnauth_nonempty v)
          (dmsCondEntropy (privateKeyDMS L pX))
        ≤ dmsCondEntropy (privateKeyDMS L pX) U :=
          Finset.inf'_le (dmsCondEntropy (privateKeyDMS L pX)) hUmem
      _ = ((Fintype.card L - v : ℕ) : ℝ) * pmfShannonEntropyReal pX := by
          rw [dmsCondEntropy_privateKeyDMS, hUcard]
  · refine Finset.le_inf' _ _ fun U hU ↦ ?_
    rw [dmsCondEntropy_privateKeyDMS]
    have hUle : U.card ≤ v := mem_thresholdUnauth_iff.mp hU
    have hsub : Fintype.card L - v ≤ Fintype.card L - U.card := Nat.sub_le_sub_left hUle _
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hsub) (pmfShannonEntropyReal_nonneg pX)

/-- **Maximum authorized conditional entropy over `thresholdAuth u` under `privateKeyDMS`**
(Appendix Proposition 1, lines 1026–1035 of Miller–Chou, arXiv:2601.09640v1):
for $u \le |\mathcal{L}|$,
$$\max_{A \in \mathbb{A}_t} H(Y \mid X_A) = (|\mathcal{L}| - u)\, H(X).$$ -/
theorem sup_thresholdAuth_dmsCondEntropy_privateKeyDMS [Fintype L] [DecidableEq L]
    [Fintype K] [MeasurableSpace K] [MeasurableSingletonClass K]
    (pX : PMF K) {u : ℕ} (hu : u ≤ Fintype.card L) :
    (thresholdAuth (L := L) u).sup' ((thresholdAuth_nonempty_iff (L := L) u).mpr hu)
        (dmsCondEntropy (privateKeyDMS L pX)) =
      ((Fintype.card L - u : ℕ) : ℝ) * pmfShannonEntropyReal pX := by
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun A hA ↦ ?_
    rw [dmsCondEntropy_privateKeyDMS]
    have hAle : u ≤ A.card := mem_thresholdAuth_iff.mp hA
    have hsub : Fintype.card L - A.card ≤ Fintype.card L - u := Nat.sub_le_sub_left hAle _
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hsub) (pmfShannonEntropyReal_nonneg pX)
  · obtain ⟨A, _, hAcard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset L))
      (by simpa using hu)
    have hAmem : A ∈ thresholdAuth (L := L) u := mem_thresholdAuth_iff.mpr hAcard.symm.le
    calc ((Fintype.card L - u : ℕ) : ℝ) * pmfShannonEntropyReal pX
        = dmsCondEntropy (privateKeyDMS L pX) A := by
          rw [dmsCondEntropy_privateKeyDMS, hAcard]
      _ ≤ (thresholdAuth (L := L) u).sup' ((thresholdAuth_nonempty_iff (L := L) u).mpr hu)
          (dmsCondEntropy (privateKeyDMS L pX)) :=
          Finset.le_sup' (dmsCondEntropy (privateKeyDMS L pX)) hAmem

/-- **Threshold achievable secret rate evaluation under `privateKeyDMS`**
(Appendix Proposition 1, lines 1024–1038 of Miller–Chou, arXiv:2601.09640v1):
for $v \le u \le |\mathcal{L}|$,
$$\min_{U \in \mathbb{U}_t} H(Y \mid X_U) - \max_{A \in \mathbb{A}_t} H(Y \mid X_A)
  = H(X)\,(u - v).$$ -/
theorem threshold_achievableRate_privateKeyDMS [Fintype L] [DecidableEq L]
    [Fintype K] [MeasurableSpace K] [MeasurableSingletonClass K]
    (pX : PMF K) {u v : ℕ} (hu : u ≤ Fintype.card L) (hvu : v ≤ u) :
    (thresholdUnauth (L := L) v).inf' (thresholdUnauth_nonempty v)
        (dmsCondEntropy (privateKeyDMS L pX)) -
      (thresholdAuth (L := L) u).sup' ((thresholdAuth_nonempty_iff (L := L) u).mpr hu)
        (dmsCondEntropy (privateKeyDMS L pX)) =
      pmfShannonEntropyReal pX * ((u : ℝ) - (v : ℝ)) := by
  rw [inf_thresholdUnauth_dmsCondEntropy_privateKeyDMS pX (hvu.trans hu),
    sup_thresholdAuth_dmsCondEntropy_privateKeyDMS pX hu,
    Nat.cast_sub (hvu.trans hu), Nat.cast_sub hu]
  ring

/-- **Threshold converse min-min conditional mutual information evaluation under `privateKeyDMS`**
(Appendix Proposition 1, lines 1042–1065 of Miller–Chou, arXiv:2601.09640v1):
for $v \le u \le |\mathcal{L}|$,
$$\min_{U \in \mathbb{U}_t} \min_{A \in \mathbb{A}_t} I(Y; X_A \mid X_U) = H(X)\,(u - v).$$ -/
theorem inf_threshold_dmsCondMutualInfo_privateKeyDMS [Fintype L] [DecidableEq L]
    [Fintype K] [MeasurableSpace K] [MeasurableSingletonClass K]
    (pX : PMF K) {u v : ℕ} (hu : u ≤ Fintype.card L) (hvu : v ≤ u) :
    (thresholdUnauth (L := L) v).inf' (thresholdUnauth_nonempty v)
      (fun U ↦ (thresholdAuth (L := L) u).inf' ((thresholdAuth_nonempty_iff (L := L) u).mpr hu)
        (fun A ↦ dmsCondMutualInfo (privateKeyDMS L pX) A U)) =
      pmfShannonEntropyReal pX * ((u : ℝ) - (v : ℝ)) := by
  have hcast : pmfShannonEntropyReal pX * ((u : ℝ) - (v : ℝ)) =
      ((u - v : ℕ) : ℝ) * pmfShannonEntropyReal pX := by
    rw [Nat.cast_sub hvu, mul_comm]
  rw [hcast]
  refine le_antisymm ?_ ?_
  · obtain ⟨A, _, hAcard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset L))
      (by simpa using hu)
    obtain ⟨U, hUA, hUcard⟩ := Finset.exists_subset_card_eq (s := A) (hAcard ▸ hvu)
    have hAmem : A ∈ thresholdAuth (L := L) u := mem_thresholdAuth_iff.mpr hAcard.symm.le
    have hUmem : U ∈ thresholdUnauth (L := L) v := mem_thresholdUnauth_iff.mpr hUcard.le
    have hAU_inter : (A ∩ U).card = v := by
      rw [Finset.inter_eq_right.mpr hUA, hUcard]
    calc (thresholdUnauth (L := L) v).inf' (thresholdUnauth_nonempty v)
          (fun U' ↦ (thresholdAuth (L := L) u).inf'
            ((thresholdAuth_nonempty_iff (L := L) u).mpr hu)
            (fun A' ↦ dmsCondMutualInfo (privateKeyDMS L pX) A' U'))
        ≤ (thresholdAuth (L := L) u).inf' ((thresholdAuth_nonempty_iff (L := L) u).mpr hu)
            (fun A' ↦ dmsCondMutualInfo (privateKeyDMS L pX) A' U) :=
          Finset.inf'_le _ hUmem
      _ ≤ dmsCondMutualInfo (privateKeyDMS L pX) A U :=
          Finset.inf'_le _ hAmem
      _ = ((u - v : ℕ) : ℝ) * pmfShannonEntropyReal pX := by
          rw [dmsCondMutualInfo_privateKeyDMS_eq_sub_inter, hAcard, hAU_inter]
  · refine Finset.le_inf' _ _ fun U hU ↦
      Finset.le_inf' _ _ fun A hA ↦ ?_
    rw [dmsCondMutualInfo_privateKeyDMS_eq_sub_inter]
    have hUle : U.card ≤ v := mem_thresholdUnauth_iff.mp hU
    have hAle : u ≤ A.card := mem_thresholdAuth_iff.mp hA
    have hinter_le : (A ∩ U).card ≤ v :=
      (Finset.card_le_card Finset.inter_subset_right).trans hUle
    have hsub : u - v ≤ A.card - (A ∩ U).card := by omega
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hsub) (pmfShannonEntropyReal_nonneg pX)

/-- **Threshold converse rate upper bound under `privateKeyDMS`**
(Appendix Proposition 1, lines 1041–1065 of Miller–Chou, arXiv:2601.09640v1):
if $R$ is achievable for `(privateKeyDMS L pX, aas)` and at time step $t$ one has
$\mathbb{A}_t = \mathrm{thresholdAuth}(u)$ and $\mathbb{U}_t = \mathrm{thresholdUnauth}(v)$
with $v \le u \le |\mathcal{L}|$, then
$$R_t \le H(X)\,(u - v).$$ -/
theorem IsAchievableAASRateTuple.rate_le_threshold_privateKeyDMS {T : ℕ}
    [Fintype L]
    [Fintype K] [MeasurableSpace K] [MeasurableSingletonClass K]
    {pX : PMF K} {aas : AdditiveAccessStructure L T} {R : Fin T → ℝ}
    (h : IsAchievableAASRateTuple (privateKeyDMS L pX) aas R)
    (t : Fin T) {u v : ℕ} (hAuth : aas.auth t = thresholdAuth u)
    (hUnauth : aas.unauth t = thresholdUnauth v)
    (hu : u ≤ Fintype.card L) (hvu : v ≤ u) :
    R t ≤ pmfShannonEntropyReal pX * ((u : ℝ) - (v : ℝ)) := by
  classical
  rw [← inf_threshold_dmsCondMutualInfo_privateKeyDMS (L := L) pX hu hvu]
  refine Finset.le_inf' _ _ fun U hUt ↦
    Finset.le_inf' _ _ fun A hAt ↦
      h.rate_le_dmsCondMutualInfo t (hUnauth ▸ hUt) (hAuth ▸ hAt)

/-- **Threshold AAS converse rate upper bound under `privateKeyDMS`**
(Appendix Proposition 1 of Miller–Chou, arXiv:2601.09640v1):
for any `taas : ThresholdAAS L T` and achievable rate tuple $R$ under `privateKeyDMS L pX`,
$$R_t \le H(X)\,(f_1(t) - f_2(t)), \quad \forall t \in \mathrm{Fin}\,T.$$ -/
theorem IsAchievableAASRateTuple.rate_le_thresholdAAS_privateKeyDMS {T : ℕ}
    [Fintype L]
    [Fintype K] [MeasurableSpace K] [MeasurableSingletonClass K]
    {pX : PMF K} {taas : ThresholdAAS L T} {R : Fin T → ℝ}
    (h : IsAchievableAASRateTuple (privateKeyDMS L pX) taas.toAdditiveAccessStructure R)
    (t : Fin T) :
    R t ≤ pmfShannonEntropyReal pX * ((taas.f₁ t : ℝ) - (taas.f₂ t : ℝ)) :=
  h.rate_le_threshold_privateKeyDMS t (taas.auth_eq t) (taas.unauth_eq t)
    (taas.f₁_le_card t) (taas.f₂_lt_f₁ t).le

/-- **Uniform private-key TAAS converse rate upper bound**
(Theorem 3 of Miller–Chou, arXiv:2601.09640v1):
for any `taas : ThresholdAAS L T` and achievable rate tuple $R$ under `uniformPrivateKeyDMS L K`,
$$R_t \le \log |K| \cdot (f_1(t) - f_2(t)), \quad \forall t \in \mathrm{Fin}\,T.$$ -/
theorem IsAchievableAASRateTuple.rate_le_thresholdAAS_uniformPrivateKeyDMS {T : ℕ}
    [Fintype L]
    [Fintype K] [Nonempty K] [MeasurableSpace K] [MeasurableSingletonClass K]
    {taas : ThresholdAAS L T} {R : Fin T → ℝ}
    (h : IsAchievableAASRateTuple (uniformPrivateKeyDMS L K) taas.toAdditiveAccessStructure R)
    (t : Fin T) :
    R t ≤ Real.log (Fintype.card K : ℝ) * ((taas.f₁ t : ℝ) - (taas.f₂ t : ℝ)) := by
  simpa [uniformPrivateKeyDMS_def, pmfShannonEntropyReal_uniformFintype] using
    h.rate_le_thresholdAAS_privateKeyDMS t

end PrivateKeyAndThresholdCapacity

end Papers.arxiv_2601_09640

end

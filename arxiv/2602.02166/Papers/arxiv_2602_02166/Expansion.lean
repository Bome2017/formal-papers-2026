module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mindaugas Bloznelis, "On the strength of
   connectedness of unions of random graphs", arXiv:2602.02166,
   https://arxiv.org/abs/2602.02166. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2602_02166.Defs
public import Papers.arxiv_2602_02166.Expansion.BasicSubgraphs
public import Papers.arxiv_2602_02166.Expansion.PermBounds
public import Papers.arxiv_2602_02166.IsolatedPoisson

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Fintype.Perm
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Expansion Inequalities for Random Graph Embeddings and Graph Unions

This module develops probabilistic cut-expansion inequalities for vertex-exchangeable random graphs
and cut non-connection product bounds for unions of random graphs, re-exporting
`Papers.arxiv_2602_02166.Expansion.BasicSubgraphs` and
`Papers.arxiv_2602_02166.Expansion.PermBounds`.

## Main declarations

* **Exchangeable cut expansion (`Corollary r_basic`)**: `etaR`,
  `probReal_connectsSets_of_identDistrib_comap`,
  `probReal_connectsSets_ge_singleEdge_of_identDistrib_comap`.
* **Cut non-connection product bounds (`Lemma q-bounds`)**: `qNonConnect`,
  `kappaVal_bdd_of_uniformlyIntegrableXLogX`, `etaR_expectation_le`, `qBounds_subset`,
  `qBounds_univ`, `qBounds_half`.

## Source correspondence

Source file: `connect_general_2026-02-11.tex`

* Section 3.2 (`Corollary \ref{r_basic}` and single-edge lower bound):
  `etaR`, `probReal_connectsSets_of_identDistrib_comap`,
  `probReal_connectsSets_ge_singleEdge_of_identDistrib_comap`.
* Section 3.2 (`Lemma \ref{q-bounds}`): `qNonConnect`, `etaR_expectation_le`, `qBounds_subset`,
  `qBounds_univ`, `qBounds_half`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Finset

namespace Papers.arxiv_2602_02166

/-! ### 3b. Vertex-Exchangeable Cut Expansion (Corollary `r_basic`) -/

section RandomGraphCutExpansion

private lemma average_perm_connectsSets {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {G : Ω → SimpleGraph (Fin n)}
    (hSymm : ∀ π : Equiv.Perm (Fin n), IdentDistrib (fun ω ↦ (G ω).comap π) G P P)
    (S : Finset (Fin n)) :
    P.real {ω | ConnectsSets (G ω) (S : Set (Fin n)) (S : Set (Fin n))ᶜ} =
      ∫ ω, (permUniformMeasure n).real
        {π | ConnectsSets ((G ω).comap π) (S : Set (Fin n)) (S : Set (Fin n))ᶜ} ∂P := by
  classical
  have hG : AEMeasurable G P := (hSymm (Equiv.refl _)).aemeasurable_snd
  let A : Set (SimpleGraph (Fin n)) :=
    {H | ConnectsSets H (S : Set (Fin n)) (S : Set (Fin n))ᶜ}
  have hA_meas : MeasurableSet A := (Set.toFinite A).measurableSet
  have heq_π : ∀ π : Equiv.Perm (Fin n),
      P.real {ω | (G ω).comap π ∈ A} = P.real {ω | G ω ∈ A} := fun π ↦ by
    rw [measureReal_def, measureReal_def]; congr 1; exact (hSymm π).measure_mem_eq hA_meas
  have hsum_P : (n.factorial : ℝ) * P.real {ω | G ω ∈ A} =
      ∑ π : Equiv.Perm (Fin n), P.real {ω | (G ω).comap π ∈ A} := by
    simp_rw [heq_π, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul]
  have hint_π : ∀ π : Equiv.Perm (Fin n),
      Integrable (fun ω ↦ A.indicator (fun _ ↦ (1 : ℝ)) ((G ω).comap π)) P := fun π ↦
    integrable_of_aemeasurable_simpleGraph hG (fun H ↦ A.indicator (fun _ ↦ 1) (H.comap π))
  have hterm_π : ∀ π : Equiv.Perm (Fin n),
      P.real {ω | (G ω).comap π ∈ A} =
        ∫ ω, A.indicator (fun _ ↦ (1 : ℝ)) ((G ω).comap π) ∂P := fun π ↦ by
    have hs : NullMeasurableSet {ω | (G ω).comap π ∈ A} P :=
      hG.nullMeasurableSet_preimage
        (Set.toFinite {H : SimpleGraph (Fin n) | H.comap π ∈ A}).measurableSet
    have hind : (fun ω ↦ A.indicator (fun _ ↦ (1 : ℝ)) ((G ω).comap π)) =
        ({ω | (G ω).comap π ∈ A}).indicator (fun _ ↦ 1) := by
      ext ω; by_cases hω : (G ω).comap π ∈ A <;> simp [hω]
    rw [hind, integral_indicator₀ hs, setIntegral_const, smul_eq_mul, mul_one]
  simp_rw [hterm_π] at hsum_P
  rw [← integral_finsetSum _ fun π _ ↦ hint_π π] at hsum_P
  have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hdiv := eq_div_of_mul_eq hfac_ne ((mul_comm _ _).trans hsum_P)
  rw [div_eq_inv_mul, ← integral_const_mul] at hdiv
  refine (hdiv : P.real {ω | ConnectsSets (G ω) (S : Set (Fin n)) (S : Set (Fin n))ᶜ} = _).trans ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [permUniformMeasure_real_apply, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hsum_ind : ∑ π : Equiv.Perm (Fin n), A.indicator (fun _ ↦ (1 : ℝ)) ((G ω).comap π) =
      ((Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
        ConnectsSets ((G ω).comap π) (S : Set (Fin n)) (S : Set (Fin n))ᶜ).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    by_cases hπ : ConnectsSets ((G ω).comap π) (S : Set (Fin n)) (S : Set (Fin n))ᶜ
    · simp [Set.indicator_of_mem (show (G ω).comap π ∈ A from hπ), hπ]
    · simp [Set.indicator_of_notMem (show (G ω).comap π ∉ A from hπ), hπ]
  rw [hsum_ind, div_eq_inv_mul]
  congr 2

/-- The clipped remainder function `\eta_r(x) = x \min(1, \frac{3}{2}\frac{r}{n}x)`. -/
noncomputable def etaR (n r : ℕ) (x : ℝ) : ℝ :=
  x * min 1 ((3 / 2 : ℝ) * ((r : ℝ) / n) * x)

/-- Definitional unfolding of `etaR`. -/
theorem etaR_def (n r : ℕ) (x : ℝ) :
    etaR n r x = x * min 1 ((3 / 2 : ℝ) * ((r : ℝ) / n) * x) := (rfl)

/-- Nonnegativity of `etaR` for `x ≥ 0`. -/
theorem etaR_nonneg {n r : ℕ} {x : ℝ} (hx : 0 ≤ x) : 0 ≤ etaR n r x := by
  rw [etaR_def]; exact mul_nonneg hx (le_min zero_le_one (by positivity))

/-- Linear upper bound `etaR n r x ≤ x` for `x ≥ 0`. -/
theorem etaR_le_self {n r : ℕ} {x : ℝ} (hx : 0 ≤ x) : etaR n r x ≤ x := by
  rw [etaR_def]; exact mul_le_of_le_one_right hx (min_le_left _ _)

/-- Quadratic upper bound `etaR n r x ≤ (3 / 2) * (r / n) * x^2` for `x ≥ 0`. -/
theorem etaR_le_mul_sq {n r : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    etaR n r x ≤ (3 / 2 : ℝ) * ((r : ℝ) / n) * x ^ 2 := by
  rw [etaR_def]
  calc x * min 1 ((3 / 2 : ℝ) * ((r : ℝ) / n) * x)
      ≤ x * ((3 / 2 : ℝ) * ((r : ℝ) / n) * x) := mul_le_mul_of_nonneg_left (min_le_right _ _) hx
    _ = (3 / 2 : ℝ) * ((r : ℝ) / n) * x ^ 2 := by ring

/-- Lower bound on the cut-crossing probability `P{ConnectsSets (G ω) S Sᶜ}` of a
vertex-exchangeable random graph in terms of `E[X]` and `E[etaR n r X]` when `1 ≤ r` and
`10 * r ≤ n`. -/
theorem probReal_connectsSets_of_identDistrib_comap {n r : ℕ} (hr1 : 1 ≤ r) (hrn : 10 * r ≤ n)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Ω → SimpleGraph (Fin n)}
    (hSymm : ∀ π : Equiv.Perm (Fin n), IdentDistrib (fun ω ↦ (G ω).comap π) G P P)
    {S : Finset (Fin n)} (hS : S.card = r) :
    P.real {ω | ConnectsSets (G ω) (S : Set (Fin n)) (S : Set (Fin n))ᶜ} ≥
      ((r : ℝ) / n) * (∫ ω, (nonIsolatedCount (G ω) : ℝ) ∂P) -
        ((r : ℝ) / n) * ∫ ω, etaR n r (nonIsolatedCount (G ω) : ℝ) ∂P := by
  have hG : AEMeasurable G P := (hSymm (Equiv.refl _)).aemeasurable_snd
  have hint1 : Integrable (fun ω ↦ ((r : ℝ) / n) * (nonIsolatedCount (G ω) : ℝ)) P :=
    integrable_of_aemeasurable_simpleGraph hG fun H ↦ ((r : ℝ) / n) * (nonIsolatedCount H : ℝ)
  have hint2 : Integrable (fun ω ↦ ((r : ℝ) / n) * etaR n r (nonIsolatedCount (G ω) : ℝ)) P :=
    integrable_of_aemeasurable_simpleGraph hG
      fun H ↦ ((r : ℝ) / n) * etaR n r (nonIsolatedCount H : ℝ)
  have hint3 : Integrable (fun ω ↦ (permUniformMeasure n).real
      {π | ConnectsSets ((G ω).comap π) (S : Set (Fin n)) (S : Set (Fin n))ᶜ}) P :=
    integrable_of_aemeasurable_simpleGraph hG fun H ↦ (permUniformMeasure n).real
      {π | ConnectsSets (H.comap π) (S : Set (Fin n)) (S : Set (Fin n))ᶜ}
  have hpt : ∀ ω, ((r : ℝ) / n) * (nonIsolatedCount (G ω) : ℝ) -
      ((r : ℝ) / n) * etaR n r (nonIsolatedCount (G ω) : ℝ) ≤
      (permUniformMeasure n).real
        {π | ConnectsSets ((G ω).comap π) (S : Set (Fin n)) (S : Set (Fin n))ᶜ} := fun ω ↦ by
    have hc := probReal_connectsSets_clipped hr1 hrn (G ω) hS
    have heq : ((r : ℝ) / n) * (nonIsolatedCount (G ω) : ℝ) -
        ((r : ℝ) / n) * etaR n r (nonIsolatedCount (G ω) : ℝ) =
        ((r : ℝ) / n) * (nonIsolatedCount (G ω) : ℝ) *
          (1 - min 1 ((3 / 2 : ℝ) * ((r : ℝ) / n) * (nonIsolatedCount (G ω) : ℝ))) := by
      rw [etaR_def]; ring
    linarith
  have hmono := integral_mono (hint1.sub hint2) hint3 hpt
  change ∫ ω, (((r : ℝ) / n) * (nonIsolatedCount (G ω) : ℝ) -
    ((r : ℝ) / n) * etaR n r (nonIsolatedCount (G ω) : ℝ)) ∂P ≤ _ at hmono
  rw [integral_sub hint1 hint2, integral_const_mul, integral_const_mul] at hmono
  rwa [average_perm_connectsSets hSymm S]

/-- Single-edge probability lower bound for vertex-exchangeable random graphs. -/
theorem probReal_connectsSets_ge_singleEdge_of_identDistrib_comap {n r : ℕ} (hn : 2 ≤ n)
    (hrn : r ≤ n) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {G : Ω → SimpleGraph (Fin n)}
    (hSymm : ∀ π : Equiv.Perm (Fin n), IdentDistrib (fun ω ↦ (G ω).comap π) G P P)
    {S : Finset (Fin n)} (hS : S.card = r) :
    P.real {ω | ConnectsSets (G ω) (S : Set (Fin n)) (S : Set (Fin n))ᶜ} ≥
      2 * ((r : ℝ) * ((n : ℝ) - r) / ((n : ℝ) * ((n : ℝ) - 1))) *
        P.real {ω | 0 < nonIsolatedCount (G ω)} := by
  have hG : AEMeasurable G P := (hSymm (Equiv.refl _)).aemeasurable_snd
  let c : ℝ := 2 * ((r : ℝ) * ((n : ℝ) - r) / ((n : ℝ) * ((n : ℝ) - 1)))
  let A : Set Ω := {ω | 0 < nonIsolatedCount (G ω)}
  have hA : NullMeasurableSet A P :=
    hG.nullMeasurableSet_preimage
      (Set.toFinite {H : SimpleGraph (Fin n) | 0 < nonIsolatedCount H}).measurableSet
  have hintL : Integrable (fun ω ↦ c * A.indicator (fun _ ↦ (1 : ℝ)) ω) P :=
    ((integrable_const (1 : ℝ)).indicator₀ hA).const_mul c
  have hintR : Integrable (fun ω ↦ (permUniformMeasure n).real
      {π | ConnectsSets ((G ω).comap π) (S : Set (Fin n)) (S : Set (Fin n))ᶜ}) P :=
    integrable_of_aemeasurable_simpleGraph hG fun H ↦ (permUniformMeasure n).real
      {π | ConnectsSets (H.comap π) (S : Set (Fin n)) (S : Set (Fin n))ᶜ}
  have hpt : ∀ ω, c * A.indicator (fun _ ↦ (1 : ℝ)) ω ≤ (permUniformMeasure n).real
      {π | ConnectsSets ((G ω).comap π) (S : Set (Fin n)) (S : Set (Fin n))ᶜ} := fun ω ↦ by
    have hc := probReal_connectsSets_ge_singleEdge hn hrn (G ω) hS
    by_cases hω : ω ∈ A
    · have hpos : 0 < nonIsolatedCount (G ω) := hω
      simpa [A, hω, hpos, c] using hc
    · simp only [A, Set.mem_ofPred_eq] at hω; simp [A, hω]
  have hmono := integral_mono hintL hintR hpt
  rw [integral_const_mul, integral_indicator₀ hA, setIntegral_const, smul_eq_mul, mul_one,
    ← average_perm_connectsSets hSymm S] at hmono
  exact hmono

end RandomGraphCutExpansion

/-! ### 4. Cut Non-Connection Product Bounds (Lemma `q-bounds`) -/

section CutNonConnectionBounds

/-- The cut non-connection probability `q_{r,i} = 1 - P{G_i connects S and Sᶜ}`. -/
noncomputable def qNonConnect (n : ℕ) {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (G : Fin m → Ω → SimpleGraph (Fin n)) (S : Finset (Fin n)) (i : Fin m) : ℝ :=
  1 - P.real {ω | ConnectsSets (G i ω) (S : Set (Fin n)) (S : Set (Fin n))ᶜ}

/-- Definitional unfolding of `qNonConnect`. -/
theorem qNonConnect_def (n : ℕ) {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (G : Fin m → Ω → SimpleGraph (Fin n)) (S : Finset (Fin n)) (i : Fin m) :
    qNonConnect n P G S i =
      1 - P.real {ω | ConnectsSets (G i ω) (S : Set (Fin n)) (S : Set (Fin n))ᶜ} := (rfl)

/-- On a probability space, `0 ≤ qNonConnect n P G S i`. -/
theorem qNonConnect_nonneg (n : ℕ) {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (G : Fin m → Ω → SimpleGraph (Fin n)) (S : Finset (Fin n))
    (i : Fin m) : 0 ≤ qNonConnect n P G S i := by
  rw [qNonConnect_def]; linarith [measureReal_le_one (μ := P)
    (s := {ω | ConnectsSets (G i ω) (S : Set (Fin n)) (S : Set (Fin n))ᶜ})]

private lemma truncXLogX_mono {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {G : Fin m → Ω → SimpleGraph (Fin n)}
    (hG : ∀ i, AEMeasurable (G i) P) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    ((m : ℝ)⁻¹ * ∑ i : Fin m, ∫ ω,
      ((nonIsolatedCount (G i ω) : ℝ) * Real.log (1 + (nonIsolatedCount (G i ω) : ℝ))) *
        (if t₂ < (nonIsolatedCount (G i ω) : ℝ) then (1 : ℝ) else 0) ∂P) ≤
    ((m : ℝ)⁻¹ * ∑ i : Fin m, ∫ ω,
      ((nonIsolatedCount (G i ω) : ℝ) * Real.log (1 + (nonIsolatedCount (G i ω) : ℝ))) *
        (if t₁ < (nonIsolatedCount (G i ω) : ℝ) then (1 : ℝ) else 0) ∂P) := by
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
    (inv_nonneg.mpr (Nat.cast_nonneg m))
  refine integral_mono
    (integrable_of_aemeasurable_simpleGraph (hG i) fun H ↦
      ((nonIsolatedCount H : ℝ) * Real.log (1 + (nonIsolatedCount H : ℝ))) *
        (if t₂ < (nonIsolatedCount H : ℝ) then (1 : ℝ) else 0))
    (integrable_of_aemeasurable_simpleGraph (hG i) fun H ↦
      ((nonIsolatedCount H : ℝ) * Real.log (1 + (nonIsolatedCount H : ℝ))) *
        (if t₁ < (nonIsolatedCount H : ℝ) then (1 : ℝ) else 0))
    fun ω ↦ ?_
  have hX0 : (0 : ℝ) ≤ (nonIsolatedCount (G i ω) : ℝ) := Nat.cast_nonneg _
  have hlog0 : 0 ≤ Real.log (1 + (nonIsolatedCount (G i ω) : ℝ)) := Real.log_nonneg (by linarith)
  split_ifs with h2 h1 h1
  · exact le_rfl
  · exact absurd (lt_of_le_of_lt ht h2) h1
  · simp only [mul_zero, mul_one]; positivity
  · exact le_rfl

/-- Uniform integrability of `X \ln(1 + X)` implies a uniform upper bound on `\kappa_N`. -/
theorem kappaVal_bdd_of_uniformlyIntegrableXLogX {n m : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {G : ∀ N, Fin (m N) → Ω N → SimpleGraph (Fin (n N))}
    (hG : ∀ N i, AEMeasurable (G N i) (P N))
    (hUI : UniformlyIntegrableXLogX n m P G) :
    ∃ M : ℝ, 0 < M ∧ ∀ N : ℕ, kappaVal (n N) (m N) (P N) (G N) ≤ M := by
  obtain ⟨t₀, ht₀⟩ := (uniformlyIntegrableXLogX_iff hG).mp hUI 1 one_pos
  let T : ℝ := max t₀ 2
  refine ⟨T + 1, by dsimp [T]; linarith [le_max_right t₀ 2], fun N ↦ ?_⟩
  rcases Nat.eq_zero_or_pos (m N) with hm0 | hm_pos
  · have hm_inv : (m N : ℝ)⁻¹ = 0 := by simp [hm0]
    rw [kappaVal_def, hm_inv, zero_mul]; dsimp [T]; linarith [le_max_right t₀ 2]
  · have hT2 : 2 ≤ T := le_max_right t₀ 2
    have hlog3 : 1 ≤ Real.log (1 + T) :=
      (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith [Real.exp_one_lt_three])
    have havg := (truncXLogX_mono (hG N) (le_max_left t₀ 2)).trans (ht₀ t₀ le_rfl N)
    rw [kappaVal_def]
    have hsum_le : ∑ i : Fin (m N), ∫ ω, (nonIsolatedCount (G N i ω) : ℝ) ∂(P N) ≤
        ∑ i : Fin (m N), ∫ ω, (T + ((nonIsolatedCount (G N i ω) : ℝ) *
          Real.log (1 + (nonIsolatedCount (G N i ω) : ℝ))) *
          (if T < (nonIsolatedCount (G N i ω) : ℝ) then (1 : ℝ) else 0)) ∂(P N) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      refine integral_mono
        (integrable_of_aemeasurable_simpleGraph (hG N i) fun H ↦ (nonIsolatedCount H : ℝ))
        ((integrable_const T).add (integrable_of_aemeasurable_simpleGraph (hG N i)
          fun H ↦ ((nonIsolatedCount H : ℝ) * Real.log (1 + (nonIsolatedCount H : ℝ))) *
            (if T < (nonIsolatedCount H : ℝ) then (1 : ℝ) else 0)))
        fun ω ↦ ?_
      split_ifs with hX
      · have hlog : 1 ≤ Real.log (1 + (nonIsolatedCount (G N i ω) : ℝ)) :=
          hlog3.trans (Real.log_le_log (by linarith) (by linarith))
        have hX0 : (0 : ℝ) ≤ (nonIsolatedCount (G N i ω) : ℝ) := Nat.cast_nonneg _
        rw [mul_one]; nlinarith
      · push Not at hX; rw [mul_zero]; linarith
    have hmR : (0 : ℝ) < m N := by exact_mod_cast hm_pos
    calc (m N : ℝ)⁻¹ * ∑ i : Fin (m N), ∫ ω, (nonIsolatedCount (G N i ω) : ℝ) ∂(P N)
        ≤ (m N : ℝ)⁻¹ * ∑ i : Fin (m N), (T + ∫ ω, ((nonIsolatedCount (G N i ω) : ℝ) *
            Real.log (1 + (nonIsolatedCount (G N i ω) : ℝ))) *
            (if T < (nonIsolatedCount (G N i ω) : ℝ) then (1 : ℝ) else 0) ∂(P N)) := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hmR.le)
          refine hsum_le.trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
          rw [integral_add (integrable_const T) (integrable_of_aemeasurable_simpleGraph (hG N i)
            fun H ↦ ((nonIsolatedCount H : ℝ) * Real.log (1 + (nonIsolatedCount H : ℝ))) *
              (if T < (nonIsolatedCount H : ℝ) then (1 : ℝ) else 0)),
            integral_const, smul_eq_mul, probReal_univ, one_mul]
      _ = T + (m N : ℝ)⁻¹ * ∑ i : Fin (m N), ∫ ω, ((nonIsolatedCount (G N i ω) : ℝ) *
            Real.log (1 + (nonIsolatedCount (G N i ω) : ℝ))) *
            (if T < (nonIsolatedCount (G N i ω) : ℝ) then (1 : ℝ) else 0) ∂(P N) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_add, ← mul_assoc, inv_mul_cancel₀ hmR.ne', one_mul]
      _ ≤ T + 1 := by linarith

/-- Uniform upper bound on the expected clipped remainder `E[\eta_r(X)]` for `1 ≤ r ≤ n^β`. -/
theorem etaR_expectation_le {n m : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {G : ∀ N, Fin (m N) → Ω N → SimpleGraph (Fin (n N))}
    (hG : ∀ N i, AEMeasurable (G N i) (P N))
    (hn : Tendsto n atTop atTop)
    (hUI : UniformlyIntegrableXLogX n m P G)
    {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    ∀ᶠ N in atTop, ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ (n N : ℝ) ^ β →
      ((m N : ℝ)⁻¹ * ∑ i : Fin (m N),
        ∫ ω, etaR (n N) r (nonIsolatedCount (G N i ω) : ℝ) ∂(P N)) ≤ 2 / Real.log (n N) := by
  obtain ⟨M, hM_pos, hκ_le⟩ := kappaVal_bdd_of_uniformlyIntegrableXLogX hG hUI
  let δ : ℝ := (1 - β) / 2
  have hβ1 : β < 1 := (Set.mem_Ioo.mp hβ).2
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨t₁, ht₁⟩ := (uniformlyIntegrableXLogX_iff hG).mp hUI (δ / 2) (by linarith)
  have hlittle : (fun x : ℝ ↦ Real.log x) =o[atTop] (fun x : ℝ ↦ x ^ δ) :=
    isLittleO_log_rpow_atTop hδ_pos
  have hratio : Tendsto (fun x : ℝ ↦ (x ^ δ) / (M * Real.log x)) atTop atTop := by
    have hMlog : Tendsto (fun x : ℝ ↦ (M * Real.log x) / x ^ δ) atTop (nhds 0) := by
      simpa [mul_div_assoc] using (tendsto_const_nhds (x := M)).mul hlittle.tendsto_div_nhds_zero
    have hpos_ev : ∀ᶠ x : ℝ in atTop, 0 < (M * Real.log x) / x ^ δ := by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      exact div_pos (mul_pos hM_pos (Real.log_pos hx)) (Real.rpow_pos_of_pos (by linarith) δ)
    have hinv : Tendsto (fun x : ℝ ↦ ((M * Real.log x) / x ^ δ)⁻¹) atTop atTop :=
      tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        hMlog hpos_ev)
    refine hinv.congr' (by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x _; rw [inv_div])
  have hnR : Tendsto (fun N ↦ (n N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  filter_upwards [hn.eventually_ge_atTop 2, (hratio.comp hnR).eventually_ge_atTop 1,
    ((tendsto_rpow_atTop hδ_pos).comp hnR).eventually_ge_atTop (max t₁ 1)] with N hn2 hrat hpow
  have hn_gt1 : (1 : ℝ) < (n N : ℝ) := by exact_mod_cast (by omega : 1 < n N)
  have hlog_pos : 0 < Real.log (n N) := Real.log_pos hn_gt1
  have hn_pos : (0 : ℝ) < (n N : ℝ) := by linarith
  let TN : ℝ := (n N : ℝ) ^ (1 - β) / (M * Real.log (n N))
  have h1β : (n N : ℝ) ^ (1 - β) = (n N : ℝ) ^ δ * (n N : ℝ) ^ δ := by
    rw [← Real.rpow_add hn_pos]; congr 1; dsimp [δ]; ring
  have hTN_ge : (n N : ℝ) ^ δ ≤ TN := by
    dsimp [TN]; rw [h1β, mul_div_assoc]; exact le_mul_of_one_le_right (by positivity) hrat
  have hTN_t1 : t₁ ≤ TN := (le_max_left t₁ 1).trans (hpow.trans hTN_ge)
  have hTN_pos : 0 < TN := lt_of_lt_of_le (Real.rpow_pos_of_pos hn_pos δ) hTN_ge
  have hlogTN : δ * Real.log (n N) ≤ Real.log (1 + TN) := by
    have h1 := Real.log_le_log (Real.rpow_pos_of_pos hn_pos δ)
      (by linarith [Real.rpow_pos_of_pos hn_pos δ] : (n N : ℝ) ^ δ ≤ 1 + TN)
    rwa [Real.log_rpow hn_pos] at h1
  intro r hr1 hrβ
  by_cases hκ_small : kappaVal (n N) (m N) (P N) (G N) ≤ 2 / Real.log (n N)
  · refine le_trans ?_ hκ_small
    rw [kappaVal_def]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
      (inv_nonneg.mpr (Nat.cast_nonneg (m N)))
    exact integral_mono
      (integrable_of_aemeasurable_simpleGraph (hG N i)
        fun H ↦ etaR (n N) r (nonIsolatedCount H : ℝ))
      (integrable_of_aemeasurable_simpleGraph (hG N i) fun H ↦ (nonIsolatedCount H : ℝ))
      fun ω ↦ etaR_le_self (Nat.cast_nonneg _)
  · push Not at hκ_small
    set κ := kappaVal (n N) (m N) (P N) (G N)
    have hκ_pos : 0 < κ := lt_trans (div_pos two_pos hlog_pos) hκ_small
    let τ : ℝ := (κ * Real.log (n N))⁻¹
    have hτ_pos : 0 < τ := inv_pos.mpr (mul_pos hκ_pos hlog_pos)
    have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr1
    have hnr_TN : TN ≤ (n N : ℝ) / r * τ := by
      have h1 : (n N : ℝ) ^ (1 - β) ≤ (n N : ℝ) / r := by
        rw [Real.rpow_sub hn_pos, Real.rpow_one]
        exact div_le_div_of_nonneg_left hn_pos.le hr_pos hrβ
      have h2 : (M * Real.log (n N))⁻¹ ≤ τ :=
        inv_anti₀ (mul_pos hκ_pos hlog_pos) (mul_le_mul_of_nonneg_right (hκ_le N) hlog_pos.le)
      calc TN = (n N : ℝ) ^ (1 - β) * (M * Real.log (n N))⁻¹ := by dsimp [TN]; rw [div_eq_mul_inv]
        _ ≤ ((n N : ℝ) / r) * τ := mul_le_mul h1 h2 (by positivity) (by positivity)
    have hpt : ∀ i : Fin (m N), ∀ ω,
        etaR (n N) r (nonIsolatedCount (G N i ω) : ℝ) ≤
          (3 / 2 : ℝ) * τ * (nonIsolatedCount (G N i ω) : ℝ) +
            (Real.log (1 + TN))⁻¹ *
              (((nonIsolatedCount (G N i ω) : ℝ) *
                Real.log (1 + (nonIsolatedCount (G N i ω) : ℝ))) *
                (if TN < (nonIsolatedCount (G N i ω) : ℝ) then (1 : ℝ) else 0)) := fun i ω ↦ by
      set X : ℝ := (nonIsolatedCount (G N i ω) : ℝ)
      have hX0 : 0 ≤ X := Nat.cast_nonneg _
      have hlog1 : 0 < Real.log (1 + TN) := Real.log_pos (by linarith)
      by_cases hcut : (r : ℝ) / (n N : ℝ) * X ≤ τ
      · have h1 : etaR (n N) r X ≤ (3 / 2 : ℝ) * τ * X := by
          calc etaR (n N) r X ≤ (3 / 2 : ℝ) * ((r : ℝ) / n N) * X ^ 2 := etaR_le_mul_sq hX0
            _ = (3 / 2 : ℝ) * (((r : ℝ) / n N) * X) * X := by ring
            _ ≤ (3 / 2 : ℝ) * τ * X :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcut (by norm_num)) hX0
        have h2 : 0 ≤ (Real.log (1 + TN))⁻¹ *
            ((X * Real.log (1 + X)) * (if TN < X then (1 : ℝ) else 0)) := by
          split_ifs
          · exact mul_nonneg (inv_nonneg.mpr hlog1.le)
              (by rw [mul_one]; exact mul_nonneg hX0 (Real.log_nonneg (by linarith)))
          · simp
        linarith
      · push Not at hcut
        have hTX : TN < X := by
          have h1 : (n N : ℝ) / r * τ < X := by
            have := mul_lt_mul_of_pos_left hcut (div_pos hn_pos hr_pos)
            have hcancel : (n N : ℝ) / r * ((r : ℝ) / (n N : ℝ) * X) = X := by
              field_simp [hn_pos.ne', hr_pos.ne']
            linarith
          exact lt_of_le_of_lt hnr_TN h1
        simp only [hTX, ↓reduceIte, mul_one]
        have hlogX : Real.log (1 + TN) ≤ Real.log (1 + X) :=
          Real.log_le_log (by linarith) (by linarith)
        have h2 : etaR (n N) r X ≤ (Real.log (1 + TN))⁻¹ * (X * Real.log (1 + X)) := by
          calc etaR (n N) r X ≤ X := etaR_le_self hX0
            _ = (Real.log (1 + TN))⁻¹ * (X * Real.log (1 + TN)) := by field_simp [hlog1.ne']
            _ ≤ (Real.log (1 + TN))⁻¹ * (X * Real.log (1 + X)) := by gcongr
        have h1 : 0 ≤ (3 / 2 : ℝ) * τ * X := by positivity
        linarith
    have hm0 : (0 : ℝ) ≤ (m N : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
    have hint_avg : ((m N : ℝ)⁻¹ * ∑ i : Fin (m N),
        ∫ ω, etaR (n N) r (nonIsolatedCount (G N i ω) : ℝ) ∂(P N)) ≤
        (3 / 2 : ℝ) * τ * κ + (Real.log (1 + TN))⁻¹ * ((m N : ℝ)⁻¹ * ∑ i : Fin (m N),
          ∫ ω, ((nonIsolatedCount (G N i ω) : ℝ) *
            Real.log (1 + (nonIsolatedCount (G N i ω) : ℝ))) *
            (if TN < (nonIsolatedCount (G N i ω) : ℝ) then (1 : ℝ) else 0) ∂(P N)) := by
      have hsum_mono : ∑ i : Fin (m N),
          ∫ ω, etaR (n N) r (nonIsolatedCount (G N i ω) : ℝ) ∂(P N) ≤
          ∑ i : Fin (m N),
            ((3 / 2 : ℝ) * τ * ∫ ω, (nonIsolatedCount (G N i ω) : ℝ) ∂(P N) +
              (Real.log (1 + TN))⁻¹ * ∫ ω, ((nonIsolatedCount (G N i ω) : ℝ) *
                Real.log (1 + (nonIsolatedCount (G N i ω) : ℝ))) *
                (if TN < (nonIsolatedCount (G N i ω) : ℝ) then (1 : ℝ) else 0) ∂(P N)) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hI := integral_mono
          (integrable_of_aemeasurable_simpleGraph (hG N i)
            fun H ↦ etaR (n N) r (nonIsolatedCount H : ℝ))
          (((integrable_of_aemeasurable_simpleGraph (hG N i)
            fun H ↦ (nonIsolatedCount H : ℝ)).const_mul _).add
            ((integrable_of_aemeasurable_simpleGraph (hG N i)
              fun H ↦ ((nonIsolatedCount H : ℝ) * Real.log (1 + (nonIsolatedCount H : ℝ))) *
                (if TN < (nonIsolatedCount H : ℝ) then (1 : ℝ) else 0)).const_mul _)) (hpt i)
        change _ ≤ ∫ ω, ((3 / 2 : ℝ) * τ * (nonIsolatedCount (G N i ω) : ℝ) +
          (Real.log (1 + TN))⁻¹ * (((nonIsolatedCount (G N i ω) : ℝ) *
            Real.log (1 + (nonIsolatedCount (G N i ω) : ℝ))) *
            (if TN < (nonIsolatedCount (G N i ω) : ℝ) then (1 : ℝ) else 0))) ∂(P N) at hI
        rwa [integral_add
          ((integrable_of_aemeasurable_simpleGraph (hG N i)
            fun H ↦ (nonIsolatedCount H : ℝ)).const_mul _)
          ((integrable_of_aemeasurable_simpleGraph (hG N i)
            fun H ↦ ((nonIsolatedCount H : ℝ) * Real.log (1 + (nonIsolatedCount H : ℝ))) *
              (if TN < (nonIsolatedCount H : ℝ) then (1 : ℝ) else 0)).const_mul _),
          integral_const_mul, integral_const_mul] at hI
      calc (m N : ℝ)⁻¹ * ∑ i : Fin (m N),
            ∫ ω, etaR (n N) r (nonIsolatedCount (G N i ω) : ℝ) ∂(P N)
          ≤ (m N : ℝ)⁻¹ * ∑ i : Fin (m N), _ := mul_le_mul_of_nonneg_left hsum_mono hm0
        _ = (3 / 2 : ℝ) * τ * κ + _ := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
            dsimp only [κ]; rw [kappaVal_def]; ring
    have hterm1 : (3 / 2 : ℝ) * τ * κ = 3 / (2 * Real.log (n N)) := by
      dsimp [τ]; field_simp [hκ_pos.ne', hlog_pos.ne']
    have havg_trunc := (truncXLogX_mono (hG N) hTN_t1).trans (ht₁ t₁ le_rfl N)
    have hterm2 : (Real.log (1 + TN))⁻¹ * ((m N : ℝ)⁻¹ * ∑ i : Fin (m N),
        ∫ ω, ((nonIsolatedCount (G N i ω) : ℝ) *
          Real.log (1 + (nonIsolatedCount (G N i ω) : ℝ))) *
          (if TN < (nonIsolatedCount (G N i ω) : ℝ) then (1 : ℝ) else 0) ∂(P N)) ≤
        1 / (2 * Real.log (n N)) := by
      calc (Real.log (1 + TN))⁻¹ * _
          ≤ (δ * Real.log (n N))⁻¹ * (δ / 2) := by
              refine mul_le_mul (inv_anti₀ (mul_pos hδ_pos hlog_pos) hlogTN) havg_trunc ?_ ?_
              · refine mul_nonneg hm0 (Finset.sum_nonneg fun i _ ↦ integral_nonneg fun ω ↦ ?_)
                split_ifs
                · have hX0 : (0 : ℝ) ≤ (nonIsolatedCount (G N i ω) : ℝ) := Nat.cast_nonneg _
                  rw [mul_one]; exact mul_nonneg hX0 (Real.log_nonneg (by linarith))
                · simp
              · exact inv_nonneg.mpr (mul_pos hδ_pos hlog_pos).le
        _ = 1 / (2 * Real.log (n N)) := by field_simp [hδ_pos.ne', hlog_pos.ne']
    have h2log : 3 / (2 * Real.log (n N)) + 1 / (2 * Real.log (n N)) = 2 / Real.log (n N) := by
      ring
    linarith

private lemma sq_integral_le_integral_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf1 : Integrable f P)
    (hf2 : Integrable (fun ω ↦ (f ω) ^ 2) P) :
    (∫ ω, f ω ∂P) ^ 2 ≤ ∫ ω, (f ω) ^ 2 ∂P := by
  let c : ℝ := ∫ ω, f ω ∂P
  let g₁ : Ω → ℝ := fun ω ↦ (f ω) ^ 2 - 2 * c * f ω
  have hg₁ : Integrable g₁ P := hf2.sub (hf1.const_mul (2 * c))
  have hnonneg : 0 ≤ ∫ ω, (g₁ ω + c ^ 2) ∂P :=
    integral_nonneg fun ω ↦ by
      have : g₁ ω + c ^ 2 = (f ω - c) ^ 2 := by dsimp [g₁]; ring
      rw [this]; exact sq_nonneg _
  rw [integral_add hg₁ (integrable_const (c ^ 2)),
    integral_sub hf2 (hf1.const_mul (2 * c)), integral_const_mul, integral_const, smul_eq_mul,
    probReal_univ, one_mul] at hnonneg
  change 0 ≤ (∫ ω, (f ω) ^ 2 ∂P) - 2 * c * c + c ^ 2 at hnonneg
  linarith

private lemma prod_qNonConnect_exp_le {n m r : ℕ} (hr1 : 1 ≤ r) (hr10 : 10 * r ≤ n)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Fin m → Ω → SimpleGraph (Fin n)}
    (hSymm : ∀ i (π : Equiv.Perm (Fin n)), IdentDistrib (fun ω ↦ (G i ω).comap π) (G i) P P)
    {S : Finset (Fin n)} (hS : S.card = r) (H : Finset (Fin m)) :
    ∏ i ∈ H, qNonConnect n P G S i ≤
      Real.exp (-((r : ℝ) / n) * (∑ i ∈ H, ∫ ω, (nonIsolatedCount (G i ω) : ℝ) ∂P) +
        ((r : ℝ) / n) * (∑ i ∈ H, ∫ ω, etaR n r (nonIsolatedCount (G i ω) : ℝ) ∂P)) := by
  have hq_exp : ∀ i : Fin m, qNonConnect n P G S i ≤
      Real.exp (-((r : ℝ) / n) * ∫ ω, (nonIsolatedCount (G i ω) : ℝ) ∂P +
        ((r : ℝ) / n) * ∫ ω, etaR n r (nonIsolatedCount (G i ω) : ℝ) ∂P) := fun i ↦ by
    have hrb := probReal_connectsSets_of_identDistrib_comap hr1 hr10 (hSymm i) hS
    have hq_le : qNonConnect n P G S i ≤
        (-((r : ℝ) / n) * ∫ ω, (nonIsolatedCount (G i ω) : ℝ) ∂P +
          ((r : ℝ) / n) * ∫ ω, etaR n r (nonIsolatedCount (G i ω) : ℝ) ∂P) + 1 := by
      rw [qNonConnect_def]; linarith
    exact hq_le.trans (Real.add_one_le_exp _)
  calc ∏ i ∈ H, qNonConnect n P G S i
      ≤ ∏ i ∈ H, Real.exp (-((r : ℝ) / n) * ∫ ω, (nonIsolatedCount (G i ω) : ℝ) ∂P +
          ((r : ℝ) / n) * ∫ ω, etaR n r (nonIsolatedCount (G i ω) : ℝ) ∂P) :=
        Finset.prod_le_prod₀ (fun i _ ↦ qNonConnect_nonneg n P G S i) (fun i _ ↦ hq_exp i)
    _ = Real.exp (∑ i ∈ H, (-((r : ℝ) / n) * ∫ ω, (nonIsolatedCount (G i ω) : ℝ) ∂P +
          ((r : ℝ) / n) * ∫ ω, etaR n r (nonIsolatedCount (G i ω) : ℝ) ∂P)) :=
        (Real.exp_sum _ _).symm
    _ = Real.exp _ := by
        congr 1; simp only [Finset.sum_add_distrib, ← Finset.mul_sum]

/-- Exponential upper bound on the product of non-connection probabilities `∏ i ∈ H, qNonConnect`
over any large community subset `H ⊆ Fin (m N)` with `(m N : ℝ) - (φ N) ^ (-1/4) ≤ H.card`. -/
theorem qBounds_subset {n m : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {G : ∀ N, Fin (m N) → Ω N → SimpleGraph (Fin (n N))}
    (hSymm : ∀ N i (π : Equiv.Perm (Fin (n N))),
      IdentDistrib (fun ω ↦ (G N i ω).comap π) (G N i) (P N) (P N))
    (hn : Tendsto n atTop atTop) (hm : Tendsto m atTop atTop)
    (hUI : UniformlyIntegrableXLogX n m P G)
    {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    {φ : ℕ → ℝ} (hφ_pos : ∀ N, 0 < φ N)
    (hφ_bound : ∀ᶠ N in atTop,
      (∑ i : Fin (m N), ∫ ω, (nonIsolatedCount (G N i ω) : ℝ) ^ 2 ∂(P N)) ≤
        (n N : ℝ) ^ 2 * φ N) :
    ∀ᶠ N in atTop, ∀ (r : ℕ), 1 ≤ r → (r : ℝ) ≤ (n N : ℝ) ^ β →
      ∀ (S : Finset (Fin (n N))), S.card = r →
      ∀ (H : Finset (Fin (m N))), (m N : ℝ) - (φ N) ^ (-(1 / 4 : ℝ)) ≤ (H.card : ℝ) →
      ∏ i ∈ H, qNonConnect (n N) (P N) (G N) S i ≤
        Real.exp (-(r : ℝ) * ((m N : ℝ) / n N) *
          (kappaVal (n N) (m N) (P N) (G N) - 2 / Real.log (n N)) +
            (r : ℝ) * (φ N) ^ (1 / 4 : ℝ)) := by
  have hG : ∀ N i, AEMeasurable (G N i) (P N) :=
    fun N i ↦ (hSymm N i (Equiv.refl _)).aemeasurable_snd
  have h1β : 0 < 1 - β := by linarith [(Set.mem_Ioo.mp hβ).2]
  have hpow : Tendsto (fun N ↦ (n N : ℝ) ^ (1 - β)) atTop atTop :=
    (tendsto_rpow_atTop h1β).comp (tendsto_natCast_atTop_atTop.comp hn)
  filter_upwards [hn.eventually_ge_atTop 2, hm.eventually_ge_atTop 1,
    etaR_expectation_le hG hn hUI hβ, hφ_bound, hpow.eventually_ge_atTop 10] with
    N hn2 hm1 hetaN hφN hpow10
  have hn_pos : (0 : ℝ) < n N := by exact_mod_cast (by omega : 0 < n N)
  have hm_pos : (0 : ℝ) < m N := by exact_mod_cast hm1
  intro r hr1 hrβ S hS H hH
  have hr10 : 10 * r ≤ n N := by
    have h1 : 10 * (r : ℝ) ≤ 10 * (n N : ℝ) ^ β := mul_le_mul_of_nonneg_left hrβ (by norm_num)
    have h2 : 10 * (n N : ℝ) ^ β ≤ (n N : ℝ) := by
      have := mul_le_mul_of_nonneg_right hpow10 (Real.rpow_pos_of_pos hn_pos β).le
      rwa [← Real.rpow_add hn_pos, sub_add_cancel, Real.rpow_one] at this
    exact_mod_cast h1.trans h2
  have hR_le : ∑ i ∈ H, ∫ ω, etaR (n N) r (nonIsolatedCount (G N i ω) : ℝ) ∂(P N) ≤
      (m N : ℝ) * (2 / Real.log (n N)) := by
    have hsub := Finset.sum_le_univ_sum_of_nonneg (s := H) fun i ↦
      show 0 ≤ ∫ ω, etaR (n N) r (nonIsolatedCount (G N i ω) : ℝ) ∂(P N) from
        integral_nonneg fun _ ↦ etaR_nonneg (Nat.cast_nonneg _)
    have hη := mul_le_mul_of_nonneg_left (hetaN r hr1 hrβ) hm_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hm_pos.ne', one_mul] at hη
    exact hsub.trans hη
  have hmax_exp : ∀ i : Fin (m N),
      ∫ ω, (nonIsolatedCount (G N i ω) : ℝ) ∂(P N) ≤ (n N : ℝ) * (φ N) ^ (1 / 2 : ℝ) := fun i ↦ by
    have hsq := sq_integral_le_integral_sq
      (integrable_of_aemeasurable_simpleGraph (hG N i) fun K ↦ (nonIsolatedCount K : ℝ))
      (integrable_of_aemeasurable_simpleGraph (hG N i) fun K ↦ (nonIsolatedCount K : ℝ) ^ 2)
    have hsingle : ∫ ω, (nonIsolatedCount (G N i ω) : ℝ) ^ 2 ∂(P N) ≤ (n N : ℝ) ^ 2 * φ N :=
      (Finset.single_le_sum (fun j _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
        (Finset.mem_univ i)).trans hφN
    have hsq_le : (∫ ω, (nonIsolatedCount (G N i ω) : ℝ) ∂(P N)) ^ 2 ≤
        ((n N : ℝ) * (φ N) ^ (1 / 2 : ℝ)) ^ 2 := by
      calc (∫ ω, (nonIsolatedCount (G N i ω) : ℝ) ∂(P N)) ^ 2 ≤ (n N : ℝ) ^ 2 * φ N :=
            hsq.trans hsingle
        _ = ((n N : ℝ) * (φ N) ^ (1 / 2 : ℝ)) ^ 2 := by
            rw [mul_pow, ← Real.rpow_natCast ((φ N) ^ (1 / 2 : ℝ)) 2,
              ← Real.rpow_mul (hφ_pos N).le]; norm_num
    exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0)
      (mul_nonneg hn_pos.le (Real.rpow_nonneg (hφ_pos N).le _)) hsq_le
  have hS_ge : (m N : ℝ) * kappaVal (n N) (m N) (P N) (G N) - (n N : ℝ) * (φ N) ^ (1 / 4 : ℝ) ≤
      ∑ i ∈ H, ∫ ω, (nonIsolatedCount (G N i ω) : ℝ) ∂(P N) := by
    have hsplit : ∑ i ∈ H, ∫ ω, (nonIsolatedCount (G N i ω) : ℝ) ∂(P N) +
        ∑ i ∈ Finset.univ \ H, ∫ ω, (nonIsolatedCount (G N i ω) : ℝ) ∂(P N) =
        (m N : ℝ) * kappaVal (n N) (m N) (P N) (G N) := by
      rw [add_comm, Finset.sum_sdiff (Finset.subset_univ H), kappaVal_def, ← mul_assoc,
        mul_inv_cancel₀ hm_pos.ne', one_mul]
    have hHc_card : ((Finset.univ \ H).card : ℝ) ≤ (φ N) ^ (-(1 / 4 : ℝ)) := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ H), Finset.card_univ, Fintype.card_fin,
        Nat.cast_sub (by simpa using H.card_le_univ)]
      linarith
    have hcomp_le : ∑ i ∈ Finset.univ \ H, ∫ ω, (nonIsolatedCount (G N i ω) : ℝ) ∂(P N) ≤
        (n N : ℝ) * (φ N) ^ (1 / 4 : ℝ) := by
      calc ∑ i ∈ Finset.univ \ H, ∫ ω, (nonIsolatedCount (G N i ω) : ℝ) ∂(P N)
          ≤ ∑ _ ∈ Finset.univ \ H, ((n N : ℝ) * (φ N) ^ (1 / 2 : ℝ)) :=
            Finset.sum_le_sum fun i _ ↦ hmax_exp i
        _ = ((Finset.univ \ H).card : ℝ) * ((n N : ℝ) * (φ N) ^ (1 / 2 : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (φ N) ^ (-(1 / 4 : ℝ)) * ((n N : ℝ) * (φ N) ^ (1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_right hHc_card
              (mul_nonneg hn_pos.le (Real.rpow_nonneg (hφ_pos N).le _))
        _ = (n N : ℝ) * ((φ N) ^ (-(1 / 4 : ℝ)) * (φ N) ^ (1 / 2 : ℝ)) := by ring
        _ = (n N : ℝ) * (φ N) ^ (1 / 4 : ℝ) := by
            rw [← Real.rpow_add (hφ_pos N)]; norm_num
    linarith
  refine (prod_qNonConnect_exp_le hr1 hr10 (hSymm N) hS H).trans (Real.exp_le_exp.mpr ?_)
  have hrn_nonneg : 0 ≤ (r : ℝ) / n N := by positivity
  have h1 := mul_le_mul_of_nonpos_left hS_ge (show -((r : ℝ) / n N) ≤ 0 by linarith)
  have h2 := mul_le_mul_of_nonneg_left hR_le hrn_nonneg
  have h3 : -((r : ℝ) / n N) * ((m N : ℝ) * kappaVal (n N) (m N) (P N) (G N) -
      (n N : ℝ) * (φ N) ^ (1 / 4 : ℝ)) + ((r : ℝ) / n N) * ((m N : ℝ) * (2 / Real.log (n N))) =
      -(r : ℝ) * ((m N : ℝ) / n N) * (kappaVal (n N) (m N) (P N) (G N) - 2 / Real.log (n N)) +
        (r : ℝ) * (φ N) ^ (1 / 4 : ℝ) := by
    field_simp [hn_pos.ne']; ring
  linarith

/-- Exponential upper bound on the product of non-connection probabilities `∏ i, qNonConnect`
across all `m N` communities for cuts of size `1 ≤ r ≤ (n N : ℝ) ^ β`. -/
theorem qBounds_univ {n m : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {G : ∀ N, Fin (m N) → Ω N → SimpleGraph (Fin (n N))}
    (hSymm : ∀ N i (π : Equiv.Perm (Fin (n N))),
      IdentDistrib (fun ω ↦ (G N i ω).comap π) (G N i) (P N) (P N))
    (hn : Tendsto n atTop atTop) (hm : Tendsto m atTop atTop)
    (hUI : UniformlyIntegrableXLogX n m P G)
    {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    ∀ᶠ N in atTop, ∀ (r : ℕ), 1 ≤ r → (r : ℝ) ≤ (n N : ℝ) ^ β →
      ∀ (S : Finset (Fin (n N))), S.card = r →
      ∏ i : Fin (m N), qNonConnect (n N) (P N) (G N) S i ≤
        Real.exp (-(r : ℝ) * ((m N : ℝ) / n N) *
          (kappaVal (n N) (m N) (P N) (G N) - 2 / Real.log (n N))) := by
  have hG : ∀ N i, AEMeasurable (G N i) (P N) :=
    fun N i ↦ (hSymm N i (Equiv.refl _)).aemeasurable_snd
  have h1β : 0 < 1 - β := by linarith [(Set.mem_Ioo.mp hβ).2]
  have hpow : Tendsto (fun N ↦ (n N : ℝ) ^ (1 - β)) atTop atTop :=
    (tendsto_rpow_atTop h1β).comp (tendsto_natCast_atTop_atTop.comp hn)
  filter_upwards [hn.eventually_ge_atTop 2, hm.eventually_ge_atTop 1,
    etaR_expectation_le hG hn hUI hβ, hpow.eventually_ge_atTop 10] with N hn2 hm1 hetaN hpow10
  have hn_pos : (0 : ℝ) < n N := by exact_mod_cast (by omega : 0 < n N)
  have hm_pos : (0 : ℝ) < m N := by exact_mod_cast hm1
  intro r hr1 hrβ S hS
  have hr10 : 10 * r ≤ n N := by
    have h1 : 10 * (r : ℝ) ≤ 10 * (n N : ℝ) ^ β := mul_le_mul_of_nonneg_left hrβ (by norm_num)
    have h2 : 10 * (n N : ℝ) ^ β ≤ (n N : ℝ) := by
      have := mul_le_mul_of_nonneg_right hpow10 (Real.rpow_pos_of_pos hn_pos β).le
      rwa [← Real.rpow_add hn_pos, sub_add_cancel, Real.rpow_one] at this
    exact_mod_cast h1.trans h2
  have hprod := prod_qNonConnect_exp_le hr1 hr10 (hSymm N) hS Finset.univ
  have hκ : ∑ i : Fin (m N), ∫ ω, (nonIsolatedCount (G N i ω) : ℝ) ∂(P N) =
      (m N : ℝ) * kappaVal (n N) (m N) (P N) (G N) := by
    rw [kappaVal_def, ← mul_assoc, mul_inv_cancel₀ hm_pos.ne', one_mul]
  have hη := mul_le_mul_of_nonneg_left (hetaN r hr1 hrβ) hm_pos.le
  rw [← mul_assoc, mul_inv_cancel₀ hm_pos.ne', one_mul] at hη
  refine hprod.trans (Real.exp_le_exp.mpr ?_)
  rw [hκ]
  have h2 := mul_le_mul_of_nonneg_left hη (show 0 ≤ (r : ℝ) / n N by positivity)
  have h3 : -((r : ℝ) / n N) * ((m N : ℝ) * kappaVal (n N) (m N) (P N) (G N)) +
      ((r : ℝ) / n N) * ((m N : ℝ) * (2 / Real.log (n N))) =
      -(r : ℝ) * ((m N : ℝ) / n N) * (kappaVal (n N) (m N) (P N) (G N) - 2 / Real.log (n N)) := by
    ring
  linarith

/-- Non-asymptotic exponential upper bound on `∏ i, qNonConnect n P G S i` in terms of `alphaVal`
for any vertex subset `S` of size `2 * r ≤ n` (`2 ≤ n`). -/
theorem qBounds_half {n m r : ℕ} (hn : 2 ≤ n) (hr2 : 2 * r ≤ n)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Fin m → Ω → SimpleGraph (Fin n)}
    (hSymm : ∀ i (π : Equiv.Perm (Fin n)), IdentDistrib (fun ω ↦ (G i ω).comap π) (G i) P P)
    {S : Finset (Fin n)} (hS : S.card = r) :
    ∏ i : Fin m, qNonConnect n P G S i ≤
      Real.exp (-2 * alphaVal n m P G * (r : ℝ) * ((m : ℝ) / n) *
        (((n : ℝ) - r) / ((n : ℝ) - 1))) := by
  rcases Nat.eq_or_lt_of_le (Nat.zero_le m) with h0 | hm_pos
  · subst h0; simp
  · have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
    have hq_exp : ∀ i : Fin m, qNonConnect n P G S i ≤
        Real.exp (-(2 * ((r : ℝ) * ((n : ℝ) - r) / ((n : ℝ) * ((n : ℝ) - 1))) *
          P.real {ω | 0 < nonIsolatedCount (G i ω)})) := fun i ↦ by
      have hrb := probReal_connectsSets_ge_singleEdge_of_identDistrib_comap hn (by omega)
        (hSymm i) hS
      have hq_le : qNonConnect n P G S i ≤
          -(2 * ((r : ℝ) * ((n : ℝ) - r) / ((n : ℝ) * ((n : ℝ) - 1))) *
            P.real {ω | 0 < nonIsolatedCount (G i ω)}) + 1 := by
        rw [qNonConnect_def]; linarith
      exact hq_le.trans (Real.add_one_le_exp _)
    calc ∏ i : Fin m, qNonConnect n P G S i
        ≤ ∏ i : Fin m, Real.exp (-(2 * ((r : ℝ) * ((n : ℝ) - r) / ((n : ℝ) * ((n : ℝ) - 1))) *
            P.real {ω | 0 < nonIsolatedCount (G i ω)})) :=
          Finset.prod_le_prod₀ (fun i _ ↦ qNonConnect_nonneg n P G S i) (fun i _ ↦ hq_exp i)
      _ = Real.exp (∑ i : Fin m, -(2 * ((r : ℝ) * ((n : ℝ) - r) / ((n : ℝ) * ((n : ℝ) - 1))) *
            P.real {ω | 0 < nonIsolatedCount (G i ω)})) := (Real.exp_sum _ _).symm
      _ = Real.exp (-2 * alphaVal n m P G * (r : ℝ) * ((m : ℝ) / n) *
            (((n : ℝ) - r) / ((n : ℝ) - 1))) := by
          congr 1; simp_rw [← neg_mul, ← Finset.mul_sum, alphaVal_def]
          field_simp [hm_ne]

end CutNonConnectionBounds

end Papers.arxiv_2602_02166

end

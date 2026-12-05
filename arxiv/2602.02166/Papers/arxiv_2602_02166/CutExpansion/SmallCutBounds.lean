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
public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2602_02166.Defs
public import Papers.arxiv_2602_02166.DegreeProbs.FactOne
public import Papers.arxiv_2602_02166.Expansion
public import Papers.arxiv_2602_02166.IsolatedPoisson

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Papers.arxiv_2602_02166.Connectivity.SmallComponents
import Papers.arxiv_2602_02166.Expansion.BasicSubgraphs
import Papers.arxiv_2602_02166.Expansion.PermBounds

/-!
# Mixture Moments, Minimal-Cut Reduction, and Small-Cut Probability Bounds

This module develops the mixture-moment uniform integrability criteria, disjoint-set single-edge
expansion lower bounds, minimal vertex-cut deterministic reduction, and individual small-cut
probability estimates used in the proof of the cut-expansion lemma in Section 2.3 of Mindaugas
Bloznelis, *On the strength of connectedness of unions of random graphs* (`arXiv:2602.02166`).

## Main declarations

* **Mixture moments and uniform integrability**: `momentVal`, `momentVal_def`,
  `momentVal_nonneg`, `momentVal_two_eq_secondMomentVal`, `momentVal_one_eq_kappaVal`,
  `momentVal_mono`, `secondMomentVal_le_momentVal`,
  `uniformlyIntegrableXLogX_of_secondMomentVal_bdd`, `uniformlyIntegrableXLogX_of_momentVal_bdd`.
* **Disjoint-set single-edge expansion and minimal cuts**:
  `probReal_connectsSets_ge_singleEdge_disjoint`, `MinCutPred`, `minCutPred_def`,
  `minCutPred_iff`, `exists_minimal_cutPair`.
* **Small-cut probability bounds**: `noCross_prod_bound`, `minCutPred_probReal_le`.

## Source correspondence

Source file: `connect_general_2026-02-11.tex`

* Section 2.3 (`Lemma \ref{L2.2}`, `\ref{2025-07-24+r}`, `\ref{2025-08-01+r}`,
  `\ref{2025-08-13+1+r}`, `\ref{2025-08-13+2+r}`, `\ref{2025-08-06+r}`, `\ref{2025-08-13+r}`,
  `\ref{2025-08-13+3+r}`): `momentVal`, `uniformlyIntegrableXLogX_of_momentVal_bdd`,
  `probReal_connectsSets_ge_singleEdge_disjoint`, `MinCutPred`, `exists_minimal_cutPair`,
  `noCross_prod_bound`, `minCutPred_probReal_le`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Finset Topology

namespace Papers.arxiv_2602_02166

/-! ### 1. Mixture Moments and Uniform Integrability -/

section MomentAndUniformIntegrability

/-- The `p`-th mixture moment `\mathbf{E}[X_{i_*}^p] = m⁻¹ ∑_{i=1}^m \mathbf{E}[X_i^p]`. -/
noncomputable def momentVal (n m : ℕ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (G : Fin m → Ω → SimpleGraph (Fin n)) (p : ℕ) : ℝ :=
  (m : ℝ)⁻¹ * ∑ i : Fin m, ∫ ω, (nonIsolatedCount (G i ω) : ℝ) ^ p ∂P

/-- Definitional unfolding of `momentVal`. -/
theorem momentVal_def (n m : ℕ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (G : Fin m → Ω → SimpleGraph (Fin n)) (p : ℕ) :
    momentVal n m P G p = (m : ℝ)⁻¹ * ∑ i : Fin m, ∫ ω, (nonIsolatedCount (G i ω) : ℝ) ^ p ∂P :=
  (rfl)

/-- `momentVal` is nonnegative. -/
theorem momentVal_nonneg (n m : ℕ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (G : Fin m → Ω → SimpleGraph (Fin n)) (p : ℕ) : 0 ≤ momentVal n m P G p := by
  rw [momentVal_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m))
    (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ pow_nonneg (Nat.cast_nonneg _) _)

/-- `momentVal n m P G 2` equals `secondMomentVal n m P G`. -/
theorem momentVal_two_eq_secondMomentVal (n m : ℕ) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (G : Fin m → Ω → SimpleGraph (Fin n)) :
    momentVal n m P G 2 = secondMomentVal n m P G := by
  rw [momentVal_def, secondMomentVal_def]

/-- `momentVal n m P G 1` equals `kappaVal n m P G`. -/
theorem momentVal_one_eq_kappaVal (n m : ℕ) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (G : Fin m → Ω → SimpleGraph (Fin n)) :
    momentVal n m P G 1 = kappaVal n m P G := by
  simp [momentVal_def, kappaVal_def]

/-- For `1 ≤ p₁ ≤ p₂`, `momentVal n m P G p₁ ≤ momentVal n m P G p₂`. -/
theorem momentVal_mono {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {G : Fin m → Ω → SimpleGraph (Fin n)} (hG : ∀ i, AEMeasurable (G i) P)
    {p₁ p₂ : ℕ} (hp₁ : 1 ≤ p₁) (hp : p₁ ≤ p₂) :
    momentVal n m P G p₁ ≤ momentVal n m P G p₂ := by
  rw [momentVal_def, momentVal_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
    (inv_nonneg.mpr (Nat.cast_nonneg m))
  refine integral_mono
    (integrable_of_aemeasurable_simpleGraph (hG i) fun H ↦ (nonIsolatedCount H : ℝ) ^ p₁)
    (integrable_of_aemeasurable_simpleGraph (hG i) fun H ↦ (nonIsolatedCount H : ℝ) ^ p₂)
    fun ω ↦ ?_
  rcases Nat.eq_zero_or_pos (nonIsolatedCount (G i ω)) with h0 | hpos
  · rw [h0, Nat.cast_zero, zero_pow (by omega), zero_pow (by omega)]
  · exact pow_le_pow_right₀ (by exact_mod_cast hpos) hp

/-- For `2 ≤ p`, `secondMomentVal n m P G ≤ momentVal n m P G p`. -/
theorem secondMomentVal_le_momentVal {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {G : Fin m → Ω → SimpleGraph (Fin n)} (hG : ∀ i, AEMeasurable (G i) P)
    {p : ℕ} (hp : 2 ≤ p) :
    secondMomentVal n m P G ≤ momentVal n m P G p := by
  rw [← momentVal_two_eq_secondMomentVal]
  exact momentVal_mono hG (by omega) hp

private lemma x_log_one_add_le_sqrt_mul {x t : ℝ} (ht : 1 ≤ t) (htx : t < x) :
    x * Real.log (1 + x) ≤ (2 / Real.sqrt t) * x ^ 2 := by
  have hx_pos : 0 < x := lt_of_le_of_lt (by linarith) htx
  have hs_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  have ht_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr (by linarith)
  have h1s : 1 + Real.sqrt x ≤ Real.exp (Real.sqrt x) :=
    (by linarith : 1 + Real.sqrt x ≤ Real.sqrt x + 1).trans (Real.add_one_le_exp _)
  have hexp_sq : (1 + Real.sqrt x) ^ 2 ≤ Real.exp (2 * Real.sqrt x) := by
    calc (1 + Real.sqrt x) ^ 2 ≤ (Real.exp (Real.sqrt x)) ^ 2 :=
          pow_le_pow_left₀ (by linarith) h1s 2
      _ = Real.exp (2 * Real.sqrt x) := by rw [← Real.exp_nat_mul]; ring_nf
  have h1x_le : 1 + x ≤ Real.exp (2 * Real.sqrt x) := by
    have hsq : x = Real.sqrt x ^ 2 := (Real.sq_sqrt hx_pos.le).symm
    have hpoly : 1 + x ≤ (1 + Real.sqrt x) ^ 2 := by
      conv_lhs => rw [hsq]
      nlinarith [hs_pos]
    exact hpoly.trans hexp_sq
  have hlog : Real.log (1 + x) ≤ 2 * Real.sqrt x := by
    calc Real.log (1 + x) ≤ Real.log (Real.exp (2 * Real.sqrt x)) :=
          Real.log_le_log (by linarith) h1x_le
      _ = 2 * Real.sqrt x := Real.log_exp _
  have hst : Real.sqrt t ≤ Real.sqrt x := Real.sqrt_le_sqrt htx.le
  have hsqrt_le : 2 * Real.sqrt x ≤ (2 / Real.sqrt t) * x := by
    rw [div_mul_eq_mul_div, le_div_iff₀ ht_pos]
    have hxx : Real.sqrt x * Real.sqrt t ≤ Real.sqrt x * Real.sqrt x :=
      mul_le_mul_of_nonneg_left hst hs_pos.le
    rw [Real.mul_self_sqrt hx_pos.le] at hxx
    linarith
  calc x * Real.log (1 + x) ≤ x * (2 * Real.sqrt x) :=
        mul_le_mul_of_nonneg_left hlog hx_pos.le
    _ ≤ x * ((2 / Real.sqrt t) * x) := mul_le_mul_of_nonneg_left hsqrt_le hx_pos.le
    _ = (2 / Real.sqrt t) * x ^ 2 := by ring

/-- Uniformly bounded second moments `secondMomentVal` imply `UniformlyIntegrableXLogX`. -/
theorem uniformlyIntegrableXLogX_of_secondMomentVal_bdd {n m : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {G : ∀ N, Fin (m N) → Ω N → SimpleGraph (Fin (n N))}
    (hG : ∀ N i, AEMeasurable (G N i) (P N))
    (hX2 : IsBoundedUnder (· ≤ ·) atTop (fun N ↦ secondMomentVal (n N) (m N) (P N) (G N))) :
    UniformlyIntegrableXLogX n m P G := by
  rw [uniformlyIntegrableXLogX_iff hG]
  obtain ⟨C, hC⟩ := hX2; rw [eventually_map, eventually_atTop] at hC; obtain ⟨N₀, hN₀⟩ := hC
  let C' : ℝ := max (max C 1) (∑ k ∈ Finset.range N₀, (n k : ℝ) ^ 2)
  have hC'_pos : 0 < C' := lt_of_lt_of_le (lt_max_of_lt_right zero_lt_one) (le_max_left _ _)
  have hbdd (N : ℕ) : secondMomentVal (n N) (m N) (P N) (G N) ≤ C' := by
    rcases le_or_gt N₀ N with hge | hlt
    · exact (hN₀ N hge).trans ((le_max_left C 1).trans (le_max_left _ _))
    · have hN_le : secondMomentVal (n N) (m N) (P N) (G N) ≤ (n N : ℝ) ^ 2 := by
        rw [secondMomentVal_def]
        rcases Nat.eq_zero_or_pos (m N) with hm0 | hmpos
        · simp [hm0]
        · have hint (i : Fin (m N)) :
              ∫ ω, (nonIsolatedCount (G N i ω) : ℝ) ^ 2 ∂(P N) ≤ (n N : ℝ) ^ 2 :=
            (integral_mono
              (integrable_of_aemeasurable_simpleGraph (hG N i)
                fun H ↦ (nonIsolatedCount H : ℝ) ^ 2)
              (integrable_const ((n N : ℝ) ^ 2)) fun ω ↦ pow_le_pow_left₀ (Nat.cast_nonneg _)
              (Nat.cast_le.mpr (by simpa only [Fintype.card_fin] using
                nonIsolatedCount_le_card (G N i ω))) 2).trans_eq (by simp [probReal_univ])
          have hmR : (0 : ℝ) < m N := Nat.cast_pos.mpr hmpos
          exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hint i)
            (inv_nonneg.mpr hmR.le)).trans_eq (by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                ← mul_assoc, inv_mul_cancel₀ hmR.ne', one_mul])
      exact (hN_le.trans (Finset.single_le_sum (f := fun k ↦ (n k : ℝ) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_range.mpr hlt))).trans (le_max_right _ _)
  intro ε hε; refine ⟨max 1 ((2 * C' / ε) ^ 2), fun t ht N ↦ ?_⟩
  have ht1 : 1 ≤ t := (le_max_left _ _).trans ht
  have hs_ge : 2 * C' / ε ≤ Real.sqrt t := by
    simpa only [Real.sqrt_sq (show 0 ≤ 2 * C' / ε by positivity)] using
      Real.sqrt_le_sqrt ((le_max_right _ _).trans ht)
  have hs_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr (by linarith)
  have havg_le : (m N : ℝ)⁻¹ * ∑ i : Fin (m N),
        ∫ ω, ((nonIsolatedCount (G N i ω) : ℝ) * Real.log (1 + (nonIsolatedCount (G N i ω) : ℝ))) *
          (if t < (nonIsolatedCount (G N i ω) : ℝ) then (1 : ℝ) else 0) ∂(P N) ≤
      (2 / Real.sqrt t) * secondMomentVal (n N) (m N) (P N) (G N) := by
    rw [secondMomentVal_def]
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ integral_mono
      (integrable_of_aemeasurable_simpleGraph (hG N i) fun H ↦
        ((nonIsolatedCount H : ℝ) * Real.log (1 + (nonIsolatedCount H : ℝ))) *
          (if t < (nonIsolatedCount H : ℝ) then (1 : ℝ) else 0))
      ((integrable_of_aemeasurable_simpleGraph (hG N i)
        fun H ↦ (nonIsolatedCount H : ℝ) ^ 2).const_mul (2 / Real.sqrt t)) fun ω ↦ by
          dsimp only
          split_ifs with hlt
          · rw [mul_one]; exact x_log_one_add_le_sqrt_mul ht1 hlt
          · rw [mul_zero]; positivity) (inv_nonneg.mpr (Nat.cast_nonneg (m N)))).trans_eq ?_
    simp_rw [integral_const_mul, ← Finset.mul_sum]; ring
  calc _ ≤ (2 / Real.sqrt t) * secondMomentVal (n N) (m N) (P N) (G N) := havg_le
    _ ≤ (2 / Real.sqrt t) * C' := mul_le_mul_of_nonneg_left (hbdd N) (by positivity)
    _ = (2 * C') / Real.sqrt t := by ring
    _ ≤ (2 * C') / (2 * C' / ε) := div_le_div_of_nonneg_left (by positivity) (by positivity) hs_ge
    _ = ε := by field_simp [hC'_pos.ne', hε.ne']

/-- Uniformly bounded `p`-th moments (`2 ≤ p`) imply `UniformlyIntegrableXLogX`. -/
theorem uniformlyIntegrableXLogX_of_momentVal_bdd {n m : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {G : ∀ N, Fin (m N) → Ω N → SimpleGraph (Fin (n N))}
    (hG : ∀ N i, AEMeasurable (G N i) (P N)) {p : ℕ} (hp : 2 ≤ p)
    (hmom : IsBoundedUnder (· ≤ ·) atTop (fun N ↦ momentVal (n N) (m N) (P N) (G N) p)) :
    UniformlyIntegrableXLogX n m P G := by
  apply uniformlyIntegrableXLogX_of_secondMomentVal_bdd hG
  obtain ⟨C, hC⟩ := hmom
  exact ⟨C, eventually_map.mpr ((eventually_map.mp hC).mono fun N hN ↦
    (secondMomentVal_le_momentVal (hG N) hp).trans hN)⟩

end MomentAndUniformIntegrability

/-! ### 2. Disjoint-Set Single-Edge Expansion and Minimal-Cut Deterministic Reduction -/

section DisjointExpansionAndMinimalCuts

private def isCrossAB {V : Type*} (A B : Finset V) (g : Fin 2 ↪ V) : Prop :=
  (g 0 ∈ A ∧ g 1 ∈ B) ∨ (g 1 ∈ A ∧ g 0 ∈ B)

private lemma card_isCrossAB {V : Type*} {A B : Finset V} (hAB : Disjoint A B) :
    Nat.card {g : Fin 2 ↪ V | isCrossAB A B g} = 2 * A.card * B.card := by
  classical
  let e : {g : Fin 2 ↪ V | isCrossAB A B g} ≃ (A × B) ⊕ (A × B) :=
    { toFun := fun ⟨g, hg⟩ ↦
        if h0 : g 0 ∈ A then
          Sum.inl (⟨g 0, h0⟩, ⟨g 1, by
            rcases hg with ⟨_, h1⟩ | ⟨h1, h0'⟩
            · exact h1
            · exact absurd h0 (Finset.disjoint_right.mp hAB h0')⟩)
        else
          Sum.inr (⟨g 1, by
            rcases hg with ⟨h0', _⟩ | ⟨h1, _⟩
            · exact (h0 h0').elim
            · exact h1⟩, ⟨g 0, by
            rcases hg with ⟨h0', _⟩ | ⟨_, h0'⟩
            · exact (h0 h0').elim
            · exact h0'⟩)
      invFun := Sum.elim
        (fun ⟨a, b⟩ ↦ ⟨⟨![a.1, b.1], fun i j hij ↦ by
          have hne : a.1 ≠ b.1 := Finset.disjoint_iff_ne.mp hAB a.1 a.2 b.1 b.2
          fin_cases i <;> fin_cases j <;> simp_all⟩, Or.inl ⟨a.2, b.2⟩⟩)
        (fun ⟨a, b⟩ ↦ ⟨⟨![b.1, a.1], fun i j hij ↦ by
          have hne : b.1 ≠ a.1 := (Finset.disjoint_iff_ne.mp hAB a.1 a.2 b.1 b.2).symm
          fin_cases i <;> fin_cases j <;> simp_all⟩, Or.inr ⟨a.2, b.2⟩⟩)
      left_inv := fun ⟨g, _⟩ ↦ by
        by_cases h0 : g 0 ∈ A <;>
          · simp only [h0, ↓reduceDIte, Sum.elim_inl, Sum.elim_inr]
            apply Subtype.ext; ext i; fin_cases i <;> rfl
      right_inv := fun x ↦ by
        rcases x with ⟨a, b⟩ | ⟨a, b⟩
        · dsimp; split_ifs with h0
          · rfl
          · exact (h0 a.2).elim
        · dsimp; split_ifs with h0
          · exact absurd h0 (Finset.disjoint_right.mp hAB b.2)
          · rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_coe, Fintype.card_coe]; ring

private lemma probReal_perm_connectsSets_ge_singleEdge_disjoint {n : ℕ} (hn : 2 ≤ n)
    (F : SimpleGraph (Fin n)) {A B : Finset (Fin n)} (hAB : Disjoint A B) :
    (permUniformMeasure n).real
        {π | ConnectsSets (F.comap π) (A : Set (Fin n)) (B : Set (Fin n))} ≥
      if 0 < nonIsolatedCount F then
        2 * ((A.card : ℝ) * (B.card : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)))
      else 0 := by
  split_ifs with hpos
  · obtain ⟨u, v, huv⟩ := nonIsolatedCount_pos_iff.mp hpos
    have hne : u ≠ v := F.ne_of_adj huv
    let e0 : Fin 2 ↪ Fin n := ⟨![u, v], fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> simp_all⟩
    have hsub : {π : Equiv.Perm (Fin n) | isCrossAB A B (e0.trans π.symm.toEmbedding)} ⊆
        {π : Equiv.Perm (Fin n) |
          ConnectsSets (F.comap π) (A : Set (Fin n)) (B : Set (Fin n))} := by
      intro π hπ
      rw [Set.mem_ofPred_eq, connectsSets_iff]
      rcases hπ with ⟨h0, h1⟩ | ⟨h1, h0⟩
      · exact ⟨_, h0, _, h1, by
          simp only [SimpleGraph.comap_adj, Function.Embedding.trans_apply,
            Equiv.toEmbedding_apply, e0, π.apply_symm_apply]; exact huv⟩
      · exact ⟨_, h1, _, h0, by
          simp only [SimpleGraph.comap_adj, Function.Embedding.trans_apply,
            Equiv.toEmbedding_apply, e0, π.apply_symm_apply]; exact huv.symm⟩
    have hprob : (permUniformMeasure n).real
        {π | isCrossAB A B (e0.trans π.symm.toEmbedding)} =
        2 * ((A.card : ℝ) * (B.card : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) := by
      rw [probReal_perm_comp_emb hn e0 (isCrossAB A B), card_isCrossAB hAB,
        Nat.descFactorial_succ, Nat.descFactorial_one]
      push_cast [Nat.cast_sub (by omega : 1 ≤ n)]; ring
    let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
    let _ : IsProbabilityMeasure (permUniformMeasure n) := permUniformMeasure_isProb n
    exact hprob ▸ measureReal_mono (μ := permUniformMeasure n) hsub (measure_ne_top _ _)
  · exact measureReal_nonneg

private lemma average_perm_connectsSets_sets {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {G : Ω → SimpleGraph (Fin n)}
    (hSymm : ∀ π : Equiv.Perm (Fin n), IdentDistrib (fun ω ↦ (G ω).comap π) G P P)
    (A B : Finset (Fin n)) :
    P.real {ω | ConnectsSets (G ω) (A : Set (Fin n)) (B : Set (Fin n))} =
      ∫ ω, (permUniformMeasure n).real
        {π | ConnectsSets ((G ω).comap π) (A : Set (Fin n)) (B : Set (Fin n))} ∂P := by
  classical
  have hG : AEMeasurable G P := (hSymm (Equiv.refl _)).aemeasurable_snd
  let E : Set (SimpleGraph (Fin n)) := {H | ConnectsSets H (A : Set (Fin n)) (B : Set (Fin n))}
  have heq_π (π : Equiv.Perm (Fin n)) :
      P.real {ω | (G ω).comap π ∈ E} = P.real {ω | G ω ∈ E} := by
    rw [measureReal_def, measureReal_def]; congr 1
    exact (hSymm π).measure_mem_eq (measurableSet_of_simpleGraph E)
  have hsum_P : (n.factorial : ℝ) * P.real {ω | G ω ∈ E} =
      ∑ π : Equiv.Perm (Fin n), P.real {ω | (G ω).comap π ∈ E} := by
    simp_rw [heq_π, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul]
  have hint_π (π : Equiv.Perm (Fin n)) :
      Integrable (fun ω ↦ E.indicator (fun _ ↦ (1 : ℝ)) ((G ω).comap π)) P :=
    integrable_of_aemeasurable_simpleGraph hG (fun H ↦ E.indicator (fun _ ↦ 1) (H.comap π))
  have hterm_π (π : Equiv.Perm (Fin n)) :
      P.real {ω | (G ω).comap π ∈ E} =
        ∫ ω, E.indicator (fun _ ↦ (1 : ℝ)) ((G ω).comap π) ∂P := by
    have hs : NullMeasurableSet {ω | (G ω).comap π ∈ E} P :=
      hG.nullMeasurableSet_preimage
        (measurableSet_of_simpleGraph {H : SimpleGraph (Fin n) | H.comap π ∈ E})
    have hind : (fun ω ↦ E.indicator (fun _ ↦ (1 : ℝ)) ((G ω).comap π)) =
        ({ω | (G ω).comap π ∈ E}).indicator (fun _ ↦ 1) := by
      ext ω; by_cases hω : (G ω).comap π ∈ E <;> simp only [Set.mem_ofPred_eq, hω,
        not_false_eq_true, Set.indicator_of_mem, Set.indicator_of_notMem]
    rw [hind, integral_indicator₀ hs, setIntegral_const, smul_eq_mul, mul_one]
  simp_rw [hterm_π] at hsum_P
  rw [← integral_finsetSum _ fun π _ ↦ hint_π π] at hsum_P
  have hdiv := eq_div_of_mul_eq (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
    ((mul_comm _ _).trans hsum_P)
  rw [div_eq_inv_mul, ← integral_const_mul] at hdiv
  refine (hdiv : P.real {ω | ConnectsSets (G ω) (A : Set (Fin n)) (B : Set (Fin n))} = _).trans
    (integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_))
  dsimp only
  rw [permUniformMeasure_real_apply, Nat.card_eq_fintype_card, Fintype.card_subtype,
    div_eq_inv_mul]
  congr 2; rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  by_cases hπ : ConnectsSets ((G ω).comap π) (A : Set (Fin n)) (B : Set (Fin n))
  · simp only [Set.indicator_of_mem (show (G ω).comap π ∈ E from hπ), Set.mem_ofPred_eq, hπ,
      ↓reduceIte, Nat.cast_one]
  · simp only [Set.indicator_of_notMem (show (G ω).comap π ∉ E from hπ), Set.mem_ofPred_eq, hπ,
      ↓reduceIte, Nat.cast_zero]

/-- Single-edge lower bound on the probability of connecting two disjoint vertex sets `A, B`
under vertex-exchangeability. -/
theorem probReal_connectsSets_ge_singleEdge_disjoint {n : ℕ} (hn : 2 ≤ n)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Ω → SimpleGraph (Fin n)}
    (hSymm : ∀ π : Equiv.Perm (Fin n), IdentDistrib (fun ω ↦ (G ω).comap π) G P P)
    {A B : Finset (Fin n)} (hAB : Disjoint A B) :
    P.real {ω | ConnectsSets (G ω) (A : Set (Fin n)) (B : Set (Fin n))} ≥
      2 * ((A.card : ℝ) * (B.card : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) *
        P.real {ω | 0 < nonIsolatedCount (G ω)} := by
  have hG : AEMeasurable G P := (hSymm (Equiv.refl _)).aemeasurable_snd
  let c : ℝ := 2 * ((A.card : ℝ) * (B.card : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)))
  let S₀ : Set Ω := {ω | 0 < nonIsolatedCount (G ω)}
  have hS₀ : NullMeasurableSet S₀ P :=
    hG.nullMeasurableSet_preimage
      (measurableSet_of_simpleGraph {H : SimpleGraph (Fin n) | 0 < nonIsolatedCount H})
  have hintL : Integrable (fun ω ↦ c * S₀.indicator (fun _ ↦ (1 : ℝ)) ω) P :=
    ((integrable_const (1 : ℝ)).indicator₀ hS₀).const_mul c
  have hintR : Integrable (fun ω ↦ (permUniformMeasure n).real
      {π | ConnectsSets ((G ω).comap π) (A : Set (Fin n)) (B : Set (Fin n))}) P :=
    integrable_of_aemeasurable_simpleGraph hG fun H ↦ (permUniformMeasure n).real
      {π | ConnectsSets (H.comap π) (A : Set (Fin n)) (B : Set (Fin n))}
  have hpt : ∀ ω, c * S₀.indicator (fun _ ↦ (1 : ℝ)) ω ≤ (permUniformMeasure n).real
      {π | ConnectsSets ((G ω).comap π) (A : Set (Fin n)) (B : Set (Fin n))} := fun ω ↦ by
    have hc := probReal_perm_connectsSets_ge_singleEdge_disjoint hn (G ω) hAB
    by_cases hω : ω ∈ S₀
    · have hpos : 0 < nonIsolatedCount (G ω) := hω
      rw [Set.indicator_of_mem hω, mul_one]
      rwa [ite_eq_left_iff.mpr fun h ↦ (h hpos).elim] at hc
    · rw [Set.indicator_of_notMem hω, mul_zero]
      exact measureReal_nonneg
  have hmono := integral_mono hintL hintR hpt
  rwa [integral_const_mul, integral_indicator₀ hS₀, setIntegral_const, smul_eq_mul, mul_one,
    ← average_perm_connectsSets_sets hSymm A B] at hmono

private noncomputable def cutSubFinset {n : ℕ} (S U : Finset (Fin n)) :
    Finset {x : Fin n // x ∈ ({y : Fin n | y ∉ S} : Set (Fin n))} :=
  U.preimage Subtype.val Subtype.val_injective.injOn

private lemma mem_cutSubFinset {n : ℕ} {S U : Finset (Fin n)}
    {x : {y : Fin n // y ∈ ({z : Fin n | z ∉ S} : Set (Fin n))}} :
    x ∈ cutSubFinset S U ↔ x.1 ∈ U :=
  Finset.mem_preimage

private def ValidCutPair {n : ℕ} (H : SimpleGraph (Fin n)) (k : ℕ)
    (S U : Finset (Fin n)) : Prop :=
  S.card ≤ k ∧ Disjoint S U ∧ 2 ≤ U.card ∧ 2 * U.card ≤ n - S.card ∧
    IsComponentSet (H.induce {x : Fin n | x ∉ S}) (cutSubFinset S U)

/-- Minimal-cut configuration predicate on `(S, U)`: `U` induces a connected subgraph of `H`, no
edge of `H` joins `U` to `(S ∪ U)ᶜ`, and every vertex of `S` has a neighbor in `U`. -/
def MinCutPred {n : ℕ} (H : SimpleGraph (Fin n)) (S U : Finset (Fin n)) : Prop :=
  (H.induce (U : Set (Fin n))).Connected ∧
    ¬ ConnectsSets H (U : Set (Fin n)) ((S ∪ U : Finset (Fin n)) : Set (Fin n))ᶜ ∧
    ∀ v ∈ S, ∃ u ∈ U, H.Adj v u

/-- Definitional unfolding of `MinCutPred`. -/
theorem minCutPred_def {n : ℕ} (H : SimpleGraph (Fin n)) (S U : Finset (Fin n)) :
    MinCutPred H S U =
      ((H.induce (U : Set (Fin n))).Connected ∧
        ¬ ConnectsSets H (U : Set (Fin n)) ((S ∪ U : Finset (Fin n)) : Set (Fin n))ᶜ ∧
        ∀ v ∈ S, ∃ u ∈ U, H.Adj v u) := (rfl)

/-- Logical characterization of `MinCutPred`. -/
@[simp]
theorem minCutPred_iff {n : ℕ} {H : SimpleGraph (Fin n)} {S U : Finset (Fin n)} :
    MinCutPred H S U ↔
      (H.induce (U : Set (Fin n))).Connected ∧
        ¬ ConnectsSets H (U : Set (Fin n)) ((S ∪ U : Finset (Fin n)) : Set (Fin n))ᶜ ∧
        ∀ v ∈ S, ∃ u ∈ U, H.Adj v u := (Iff.rfl)

private lemma walk_mem_of_closed_aux {V : Type*} {H : SimpleGraph V} {U : Finset V}
    (hclosed : ∀ u ∈ U, ∀ v, H.Adj u v → v ∈ U) {u v : V} (p : H.Walk u v) (hu : u ∈ U) :
    v ∈ U := by
  induction p with
  | nil => exact hu
  | @cons a b _ hab _ ih => exact ih (hclosed a hu b hab)

private noncomputable def induceSubtypeIso {n : ℕ} (H : SimpleGraph (Fin n)) {S U : Finset (Fin n)}
    (hSU : Disjoint S U) :
    H.induce (U : Set (Fin n)) ≃g
      (H.induce {x : Fin n | x ∉ S}).induce
        (cutSubFinset S U : Set {x : Fin n // x ∈ ({y : Fin n | y ∉ S} : Set (Fin n))}) :=
  { toFun := fun u ↦ ⟨⟨u.1, Finset.disjoint_right.mp hSU u.2⟩,
      Finset.mem_coe.mpr (mem_cutSubFinset.mpr u.2)⟩
    invFun := fun u ↦ ⟨u.1.1, mem_cutSubFinset.mp (Finset.mem_coe.mp u.2)⟩
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }

private lemma isComponentSet_erase_of_no_adj {n : ℕ} {H : SimpleGraph (Fin n)}
    {S U : Finset (Fin n)} {v : Fin n} (hSU : Disjoint S U) (hUpos : 0 < U.card)
    (hU_conn : (H.induce (U : Set (Fin n))).Connected)
    (hcomp : IsComponentSet (H.induce {x : Fin n | x ∉ S}) (cutSubFinset S U))
    (hno : ∀ u ∈ U, ¬ H.Adj v u) :
    IsComponentSet (H.induce {x : Fin n | x ∉ S.erase v}) (cutSubFinset (S.erase v) U) := by
  let S₁ : Finset (Fin n) := S.erase v
  have hdisj₁ : Disjoint S₁ U := hSU.mono_left (Finset.erase_subset v S)
  obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp hUpos
  have hne : (cutSubFinset S₁ U).Nonempty :=
    ⟨⟨u₀, Finset.disjoint_right.mp hdisj₁ hu₀⟩, mem_cutSubFinset.mpr hu₀⟩
  have hconn₁ := (induceSubtypeIso H hdisj₁).connected_iff.mp hU_conn
  refine isComponentSet_iff.mpr ⟨hne, hconn₁, ?_⟩
  rintro ⟨u, huS₁⟩ huU ⟨w, hwS₁⟩ huw
  have huU' : u ∈ U := mem_cutSubFinset.mp huU
  have hadj : H.Adj u w := huw
  have hne_v : w ≠ v := fun hwe ↦ hno u huU' (hwe ▸ hadj.symm)
  have hwS : w ∈ ({x : Fin n | x ∉ S} : Set _) :=
    fun hwS ↦ hwS₁ (Finset.mem_erase.mpr ⟨hne_v, hwS⟩)
  have huS : u ∈ ({x : Fin n | x ∉ S} : Set _) := Finset.disjoint_right.mp hSU huU'
  have hw_mem := (isComponentSet_iff.mp hcomp).2.2 ⟨u, huS⟩ (mem_cutSubFinset.mpr huU')
    ⟨w, hwS⟩ hadj
  exact mem_cutSubFinset.mpr ((mem_cutSubFinset (S := S)).mp hw_mem)

/-- Every connected graph `H` satisfying `HasCutMidComponent H k` admits a nonempty minimal vertex
cut `S` (`1 ≤ |S| ≤ k`) and a disjoint vertex subset `U` (`2 ≤ |U| ≤ (n - |S|) / 2`) satisfying
`MinCutPred H S U`. -/
theorem exists_minimal_cutPair {n k : ℕ} {H : SimpleGraph (Fin n)}
    (hconn : H.Connected) (hB : HasCutMidComponent H k) :
    ∃ S U : Finset (Fin n), 1 ≤ S.card ∧ S.card ≤ k ∧ Disjoint S U ∧
      2 ≤ U.card ∧ 2 * U.card ≤ n - S.card ∧ MinCutPred H S U := by
  let Pset : Set ℕ := {s | ∃ S U : Finset (Fin n), ValidCutPair H k S U ∧ S.card = s}
  have hex : Pset.Nonempty := by
    obtain ⟨S, hSk, r, hr2, hrn, hrpos⟩ := hasCutMidComponent_iff.mp hB
    rw [compCountOfSize_def, Nat.card_pos_iff] at hrpos
    obtain ⟨⟨U', hU'card, hU'comp⟩, _⟩ := hrpos
    let U : Finset (Fin n) := U'.map ⟨Subtype.val, Subtype.val_injective⟩
    have hdisj : Disjoint S U := Finset.disjoint_left.mpr fun x hxS hxU ↦ by
      obtain ⟨⟨y, hy⟩, _, rfl⟩ := Finset.mem_map.mp hxU; exact hy hxS
    have hUcard : U.card = r := by simpa [U] using hU'card
    have hsub_eq : cutSubFinset S U = U' := by
      ext ⟨x, hx⟩
      simp only [mem_cutSubFinset, U, Finset.mem_map, Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨⟨_, _⟩, hyU, hyx⟩ ↦ by cases hyx; exact hyU, fun h ↦ ⟨⟨x, hx⟩, h, rfl⟩⟩
    exact ⟨S.card, S, U, ⟨hSk, hdisj, by omega, by omega, hsub_eq ▸ hU'comp⟩, rfl⟩
  obtain ⟨s₀, ⟨S, U, ⟨hSk, hSU, hr2, hrn, hcomp⟩, hScard⟩, hmin_s₀⟩ :=
    Nat.lt_wfRel.wf.has_min Pset hex
  have hS1 : 1 ≤ S.card := by
    by_contra h0
    have hSe : S = ∅ := Finset.card_eq_zero.mp (by omega); subst hSe
    let U' := cutSubFinset (∅ : Finset (Fin n)) U
    have hU'card : U'.card = U.card := Finset.card_bij (fun x _ ↦ x.1)
      (fun _ hx ↦ mem_cutSubFinset.mp hx) (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun x hx ↦ ⟨⟨x, by simp⟩, mem_cutSubFinset.mpr hx, rfl⟩)
    obtain ⟨v₀, -, hv₀⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := U') (t := Finset.univ)
      (by simpa [hU'card] using (by omega : U.card < n))
    obtain ⟨u₀, hu₀⟩ := (isComponentSet_iff.mp hcomp).1
    let e : H.induce {x : Fin n | x ∉ (∅ : Finset (Fin n))} ≃g H :=
      { toFun := Subtype.val, invFun := fun x ↦ ⟨x, by simp⟩,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
    obtain ⟨p⟩ := (e.symm.connected_iff.mp hconn).preconnected u₀ v₀
    exact hv₀ (walk_mem_of_closed_aux (isComponentSet_iff.mp hcomp).2.2 p hu₀)
  have hU_conn : (H.induce (U : Set (Fin n))).Connected :=
    (induceSubtypeIso H hSU).symm.connected_iff.mp (isComponentSet_iff.mp hcomp).2.1
  have hno_cross :
      ¬ ConnectsSets H (U : Set (Fin n)) ((S ∪ U : Finset (Fin n)) : Set (Fin n))ᶜ := by
    intro hcross; obtain ⟨u, hu, w, hw, huw⟩ := connectsSets_iff.mp hcross
    rw [Finset.mem_coe] at hu
    simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_union, not_or] at hw
    have huS : u ∈ ({x : Fin n | x ∉ S} : Set _) := Finset.disjoint_right.mp hSU hu
    have hwS : w ∈ ({x : Fin n | x ∉ S} : Set _) := hw.1
    exact hw.2 (mem_cutSubFinset.mp ((isComponentSet_iff.mp hcomp).2.2
      ⟨u, huS⟩ (mem_cutSubFinset.mpr hu) ⟨w, hwS⟩ huw))
  have hadj : ∀ v ∈ S, ∃ u ∈ U, H.Adj v u := by
    intro v hvS; by_contra hno; push Not at hno
    have hcomp₁ := isComponentSet_erase_of_no_adj hSU (by omega) hU_conn hcomp hno
    have hS₁_card : (S.erase v).card = S.card - 1 := Finset.card_erase_of_mem hvS
    have hmem₁ : (S.erase v).card ∈ Pset :=
      ⟨S.erase v, U, ⟨by omega, hSU.mono_left (Finset.erase_subset v S), hr2,
        by omega, hcomp₁⟩, rfl⟩
    exact hmin_s₀ (S.erase v).card hmem₁ (show (S.erase v).card < s₀ by omega)
  exact ⟨S, U, hS1, hSk, hSU, hr2, hrn, hU_conn, hno_cross, hadj⟩

private lemma descFactorial_div_le_pow_div {X n a : ℕ} (hXn : X ≤ n) (han : a ≤ n) (hn : 1 ≤ n) :
    (X.descFactorial a : ℝ) / (n.descFactorial a : ℝ) ≤ ((X : ℝ) / (n : ℝ)) ^ a := by
  induction a with
  | zero => simp
  | succ b ih =>
    have hbn : b ≤ n := Nat.le_of_succ_le han
    have ihb := ih hbn
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_mul, pow_succ]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hnb_pos : (0 : ℝ) < ((n - b : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - b)
    by_cases hXb : X ≤ b
    · have hsub0 : X - b = 0 := Nat.sub_eq_zero_of_le hXb
      rw [hsub0, Nat.cast_zero, zero_mul, zero_div]
      exact mul_nonneg (pow_nonneg (div_nonneg (Nat.cast_nonneg _) hn_pos.le) b)
        (div_nonneg (Nat.cast_nonneg _) hn_pos.le)
    · have hXgt : b < X := Nat.lt_of_not_ge hXb
      have hdiv_eq : (((X - b : ℕ) : ℝ) * (X.descFactorial b : ℝ)) /
            (((n - b : ℕ) : ℝ) * (n.descFactorial b : ℝ)) =
          ((X.descFactorial b : ℝ) / (n.descFactorial b : ℝ)) *
            (((X - b : ℕ) : ℝ) / ((n - b : ℕ) : ℝ)) := by ring
      have hfactor : ((X - b : ℕ) : ℝ) / ((n - b : ℕ) : ℝ) ≤ (X : ℝ) / (n : ℝ) := by
        rw [div_le_div_iff₀ hnb_pos hn_pos, Nat.cast_sub hXgt.le, Nat.cast_sub hbn]
        have hb0 : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
        have hXnR : (X : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hXn
        nlinarith
      rw [hdiv_eq]
      exact mul_le_mul ihb hfactor (div_nonneg (Nat.cast_nonneg _) hnb_pos.le)
        (pow_nonneg (div_nonneg (Nat.cast_nonneg _) hn_pos.le) _)

end DisjointExpansionAndMinimalCuts

/-! ### 3. Small-Cut Probability Bounds (`S_1`) -/

section SmallCutBounds

private lemma probReal_connectsSets_pair_le {n : ℕ} (hn : 2 ≤ n) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Ω → SimpleGraph (Fin n)}
    (hSymm : ∀ π : Equiv.Perm (Fin n), IdentDistrib (fun ω ↦ (G ω).comap π) G P P)
    {S U : Finset (Fin n)} (hSU : Disjoint S U) :
    P.real {ω | ConnectsSets (G ω) (U : Set (Fin n)) (S : Set (Fin n))} ≤
      ((U.card : ℝ) * (S.card : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) *
        ∫ ω, (nonIsolatedCount (G ω) : ℝ) ^ 2 ∂P := by
  have hG : AEMeasurable G P := (hSymm (Equiv.refl _)).aemeasurable_snd
  have hsub : {ω | ConnectsSets (G ω) (U : Set (Fin n)) (S : Set (Fin n))} ⊆
      ⋃ p ∈ U ×ˢ S, {ω | ({p.1, p.2} : Finset (Fin n)) ⊆ nonIsolatedVerts (G ω)} := by
    intro ω hω
    obtain ⟨u, hu, v, hv, huv⟩ := connectsSets_iff.mp hω
    rw [Finset.mem_coe] at hu hv
    refine Set.mem_iUnion.mpr ⟨(u, v), Set.mem_iUnion.mpr ⟨Finset.mem_product.mpr ⟨hu, hv⟩, ?_⟩⟩
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact mem_nonIsolatedVerts.mpr (vertDeg_pos_iff.mpr ⟨v, huv⟩)
    · exact mem_nonIsolatedVerts.mpr (vertDeg_pos_iff.mpr ⟨u, huv.symm⟩)
  have hmeas := (measureReal_mono hsub (measure_ne_top P _)).trans
    (measureReal_biUnion_finset_le _ _)
  have hterm : ∀ p ∈ U ×ˢ S,
      P.real {ω | ({p.1, p.2} : Finset (Fin n)) ⊆ nonIsolatedVerts (G ω)} ≤
        (∫ ω, (nonIsolatedCount (G ω) : ℝ) ^ 2 ∂P) / ((n : ℝ) * ((n : ℝ) - 1)) := by
    rintro ⟨u, v⟩ hp
    rw [Finset.mem_product] at hp
    have huv_ne : u ≠ v := (Finset.disjoint_iff_ne.mp hSU v hp.2 u hp.1).symm
    rw [probReal_subset_nonIsolatedVerts_eq hSymm {u, v}, Finset.card_pair huv_ne]
    have hdesc_n : (n.descFactorial 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
      rw [Nat.descFactorial_succ, Nat.descFactorial_one, Nat.cast_mul, Nat.cast_sub (by omega),
        Nat.cast_one]
      ring
    rw [hdesc_n]
    have hden_pos : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
    refine div_le_div_of_nonneg_right ?_ hden_pos
    refine integral_mono
      (integrable_of_aemeasurable_simpleGraph hG
        fun H ↦ ((nonIsolatedCount H).descFactorial 2 : ℝ))
      (integrable_of_aemeasurable_simpleGraph hG fun H ↦ (nonIsolatedCount H : ℝ) ^ 2) fun ω ↦ ?_
    have hnat : (nonIsolatedCount (G ω)).descFactorial 2 ≤ (nonIsolatedCount (G ω)) ^ 2 := by
      rw [Nat.descFactorial_succ, Nat.descFactorial_one, sq]
      exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    exact_mod_cast hnat
  calc P.real {ω | ConnectsSets (G ω) (U : Set (Fin n)) (S : Set (Fin n))}
      ≤ ∑ p ∈ U ×ˢ S, P.real {ω | ({p.1, p.2} : Finset (Fin n)) ⊆ nonIsolatedVerts (G ω)} :=
        hmeas
    _ ≤ ∑ _ ∈ U ×ˢ S, (∫ ω, (nonIsolatedCount (G ω) : ℝ) ^ 2 ∂P) / ((n : ℝ) * ((n : ℝ) - 1)) :=
        Finset.sum_le_sum hterm
    _ = ((U.card : ℝ) * (S.card : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) *
          ∫ ω, (nonIsolatedCount (G ω) : ℝ) ^ 2 ∂P := by
        rw [Finset.sum_const, Finset.card_product, nsmul_eq_mul, Nat.cast_mul]; ring

/-- Exponential upper bound on the product of non-connection probabilities between `U` and
`(S ∪ U)ᶜ` over a subset `H` of communities when `1 ≤ r` and `10 * r ≤ n`. -/
theorem noCross_prod_bound {n m s r : ℕ} (hn10 : 10 ≤ n) (hr1 : 1 ≤ r) (hrn : 10 * r ≤ n)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Fin m → Ω → SimpleGraph (Fin n)}
    (hSymm : ∀ i (π : Equiv.Perm (Fin n)), IdentDistrib (fun ω ↦ (G i ω).comap π) (G i) P P)
    {S U : Finset (Fin n)} (hSU : Disjoint S U) (hS : S.card = s) (hU : U.card = r)
    (H : Finset (Fin m)) :
    ∏ i ∈ H, P.real {ω | ¬ ConnectsSets (G i ω) (U : Set (Fin n))
        ((S ∪ U : Finset (Fin n)) : Set (Fin n))ᶜ} ≤
      Real.exp (-(r : ℝ) * ((m : ℝ) / n) * kappaVal n m P G
        + ((r : ℝ) / n) * ∑ i ∈ Finset.univ \ H, ∫ ω, (nonIsolatedCount (G i ω) : ℝ) ∂P
        + ((r : ℝ) / n) * ∑ i : Fin m, ∫ ω, etaR n r (nonIsolatedCount (G i ω) : ℝ) ∂P
        + ((r : ℝ) * s / ((n : ℝ) * ((n : ℝ) - 1))) * ((m : ℝ) * secondMomentVal n m P G)) := by
  have hG : ∀ i, AEMeasurable (G i) P := fun i ↦ (hSymm i (Equiv.refl _)).aemeasurable_snd
  have hterm (i : Fin m) :
      P.real {ω | ¬ ConnectsSets (G i ω) (U : Set (Fin n))
          ((S ∪ U : Finset (Fin n)) : Set (Fin n))ᶜ} ≤
        Real.exp (-((r : ℝ) / n) * ∫ ω, (nonIsolatedCount (G i ω) : ℝ) ∂P
          + ((r : ℝ) / n) * ∫ ω, etaR n r (nonIsolatedCount (G i ω) : ℝ) ∂P
          + ((r : ℝ) * s / ((n : ℝ) * ((n : ℝ) - 1))) *
              ∫ ω, (nonIsolatedCount (G i ω) : ℝ) ^ 2 ∂P) := by
    have hnull : NullMeasurableSet {ω | ConnectsSets (G i ω) (U : Set (Fin n))
        ((S ∪ U : Finset (Fin n)) : Set (Fin n))ᶜ} P :=
      (hG i).nullMeasurableSet_preimage (measurableSet_of_simpleGraph
        {K : SimpleGraph (Fin n) | ConnectsSets K (U : Set (Fin n))
          ((S ∪ U : Finset (Fin n)) : Set (Fin n))ᶜ})
    rw [show {ω | ¬ ConnectsSets (G i ω) (U : Set (Fin n))
          ((S ∪ U : Finset (Fin n)) : Set (Fin n))ᶜ} =
        {ω | ConnectsSets (G i ω) (U : Set (Fin n))
          ((S ∪ U : Finset (Fin n)) : Set (Fin n))ᶜ}ᶜ from by ext; simp,
      measureReal_compl₀ hnull, probReal_univ]
    have hsub : {ω | ConnectsSets (G i ω) (U : Set (Fin n)) (U : Set (Fin n))ᶜ} ⊆
        {ω | ConnectsSets (G i ω) (U : Set (Fin n)) (S : Set (Fin n))} ∪
        {ω | ConnectsSets (G i ω) (U : Set (Fin n))
          ((S ∪ U : Finset (Fin n)) : Set (Fin n))ᶜ} := fun ω hω ↦ by
      obtain ⟨u, hu, w, hw, huw⟩ := connectsSets_iff.mp hω
      by_cases hwS : w ∈ (S : Set (Fin n))
      · exact Or.inl (connectsSets_iff.mpr ⟨u, hu, w, hwS, huw⟩)
      · exact Or.inr (connectsSets_iff.mpr ⟨u, hu, w, by
          simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_union, not_or] at hw ⊢
          exact ⟨hwS, hw⟩, huw⟩)
    have hunion := (measureReal_mono hsub (measure_ne_top P _)).trans (measureReal_union_le _ _)
    have hlow := probReal_connectsSets_of_identDistrib_comap hr1 hrn (hSymm i) hU
    have hpair := probReal_connectsSets_pair_le (by omega : 2 ≤ n) (hSymm i) hSU
    rw [hU, hS] at hpair
    exact (by linarith : 1 - P.real {ω | ConnectsSets (G i ω) (U : Set (Fin n))
        ((S ∪ U : Finset (Fin n)) : Set (Fin n))ᶜ} ≤ _ + 1).trans (Real.add_one_le_exp _)
  refine (Finset.prod_le_prod₀ (fun _ _ ↦ measureReal_nonneg) fun i _ ↦ hterm i).trans ?_
  rw [← Real.exp_sum]
  refine Real.exp_le_exp.mpr ?_
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsum1 : -((r : ℝ) / n) * ∑ i ∈ H, ∫ ω, (nonIsolatedCount (G i ω) : ℝ) ∂P =
      -(r : ℝ) * ((m : ℝ) / n) * kappaVal n m P G + ((r : ℝ) / n) *
        ∑ i ∈ Finset.univ \ H, ∫ ω, (nonIsolatedCount (G i ω) : ℝ) ∂P := by
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · rw [Finset.eq_empty_of_isEmpty H, Finset.eq_empty_of_isEmpty (Finset.univ \ ∅)]
      simp [kappaVal_def]
    · have hsplit : ∑ i ∈ H, ∫ ω, (nonIsolatedCount (G i ω) : ℝ) ∂P +
          ∑ i ∈ Finset.univ \ H, ∫ ω, (nonIsolatedCount (G i ω) : ℝ) ∂P =
          (m : ℝ) * kappaVal n m P G := by
        rw [add_comm, Finset.sum_sdiff (Finset.subset_univ H), kappaVal_def, ← mul_assoc,
          mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hmpos.ne'), one_mul]
      have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hsub : ∑ i ∈ H, ∫ ω, (nonIsolatedCount (G i ω) : ℝ) ∂P = (m : ℝ) * kappaVal n m P G -
          ∑ i ∈ Finset.univ \ H, ∫ ω, (nonIsolatedCount (G i ω) : ℝ) ∂P := by linarith
      rw [hsub]; field_simp [hnR.ne']; ring
  have hsum2 : ∑ i ∈ H, ∫ ω, etaR n r (nonIsolatedCount (G i ω) : ℝ) ∂P ≤
      ∑ i : Fin m, ∫ ω, etaR n r (nonIsolatedCount (G i ω) : ℝ) ∂P :=
    Finset.sum_le_univ_sum_of_nonneg fun i ↦ integral_nonneg fun _ ↦
      etaR_nonneg (Nat.cast_nonneg _)
  have hsum3 : ∑ i ∈ H, ∫ ω, (nonIsolatedCount (G i ω) : ℝ) ^ 2 ∂P ≤
      (m : ℝ) * secondMomentVal n m P G := by
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · rw [Finset.eq_empty_of_isEmpty H]; simp
    · have hsub := Finset.sum_le_univ_sum_of_nonneg (s := H) fun i ↦
        show 0 ≤ ∫ ω, (nonIsolatedCount (G i ω) : ℝ) ^ 2 ∂P from integral_nonneg fun _ ↦ sq_nonneg _
      rwa [secondMomentVal_def, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hmpos.ne'),
        one_mul]
  have hden0 : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) := by
    have : (10 : ℝ) ≤ n := by exact_mod_cast hn10
    nlinarith
  have h2 := mul_le_mul_of_nonneg_left hsum2 (show 0 ≤ (r : ℝ) / n by positivity)
  have h3 := mul_le_mul_of_nonneg_left hsum3
    (div_nonneg (mul_nonneg (Nat.cast_nonneg r) (Nat.cast_nonneg s)) hden0)
  linarith

private def cutFiber {n h : ℕ} (S : Finset (Fin n)) (ψ : ↥S → Fin h) (q : Fin h) :
    Finset (Fin n) :=
  (S.attach.filter fun v ↦ ψ v = q).map ⟨Subtype.val, Subtype.val_injective⟩

private lemma cutFiber_subset {n h : ℕ} (S : Finset (Fin n)) (ψ : ↥S → Fin h) (q : Fin h) :
    cutFiber S ψ q ⊆ S := by
  intro v hv
  simp only [cutFiber, Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
    Function.Embedding.coeFn_mk] at hv
  obtain ⟨⟨w, hw⟩, _, rfl⟩ := hv
  exact hw

private lemma sum_cutFiber_card {n h : ℕ} (S : Finset (Fin n)) (ψ : ↥S → Fin h) :
    ∑ q : Fin h, (cutFiber S ψ q).card = S.card := by
  have hterm : ∀ q : Fin h, (cutFiber S ψ q).card = (S.attach.filter fun v ↦ ψ v = q).card :=
    fun q ↦ Finset.card_map _
  simp_rw [hterm]
  have hfib := Finset.card_eq_sum_card_fiberwise (f := ψ) (s := S.attach)
    (t := (Finset.univ : Finset (Fin h))) fun _ _ ↦ Finset.mem_univ _
  rw [← hfib, Finset.card_attach]

private lemma probReal_exists_powersetCard_nonIsolatedVerts_le {n t p : ℕ}
    (ht1 : 1 ≤ t) (hp1 : 1 ≤ p) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {G : Ω → SimpleGraph (Fin n)}
    (hSymm : ∀ π : Equiv.Perm (Fin n), IdentDistrib (fun ω ↦ (G ω).comap π) G P P)
    {U B : Finset (Fin n)} (hBU : Disjoint B U) (hBn : B.card + t ≤ n)
    (hBp : B.card + t ≤ p) :
    P.real {ω | ∃ q ∈ U.powersetCard t, (B ∪ q) ⊆ nonIsolatedVerts (G ω)} ≤
      (U.card : ℝ) ^ t / (n : ℝ) ^ (B.card + t) *
        ∫ ω, (nonIsolatedCount (G ω) : ℝ) ^ p ∂P := by
  have hG : AEMeasurable G P := (hSymm (Equiv.refl _)).aemeasurable_snd
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hsub : {ω | ∃ q ∈ U.powersetCard t, (B ∪ q) ⊆ nonIsolatedVerts (G ω)} ⊆
      ⋃ q ∈ U.powersetCard t, {ω | (B ∪ q) ⊆ nonIsolatedVerts (G ω)} := fun _ ⟨q, hq, hs⟩ ↦
    Set.mem_iUnion.mpr ⟨q, Set.mem_iUnion.mpr ⟨hq, hs⟩⟩
  have hm_le := (measureReal_mono hsub (measure_ne_top P _)).trans
    (measureReal_biUnion_finset_le _ _)
  have hterm : ∀ q ∈ U.powersetCard t,
      P.real {ω | (B ∪ q) ⊆ nonIsolatedVerts (G ω)} ≤
        (∫ ω, (nonIsolatedCount (G ω) : ℝ) ^ p ∂P) / (n : ℝ) ^ (B.card + t) := by
    intro q hq
    obtain ⟨hqU, hqt⟩ := Finset.mem_powersetCard.mp hq
    have hcard_Bq : (B ∪ q).card = B.card + t := by
      rw [Finset.card_union_of_disjoint (hBU.mono_right hqU), hqt]
    rw [probReal_subset_nonIsolatedVerts_eq hSymm, hcard_Bq, ← integral_div, ← integral_div]
    refine integral_mono
      (integrable_of_aemeasurable_simpleGraph hG
        fun H ↦ ((nonIsolatedCount H).descFactorial (B.card + t) : ℝ) /
          (n.descFactorial (B.card + t) : ℝ))
      (integrable_of_aemeasurable_simpleGraph hG
        fun H ↦ (nonIsolatedCount H : ℝ) ^ p / (n : ℝ) ^ (B.card + t))
      fun ω ↦ ?_
    have hXn : nonIsolatedCount (G ω) ≤ n := by
      simpa only [Fintype.card_fin] using nonIsolatedCount_le_card (G ω)
    have h1 := descFactorial_div_le_pow_div hXn hBn hn1
    rw [div_pow] at h1
    refine h1.trans (div_le_div_of_nonneg_right ?_ (pow_nonneg hn_pos.le _))
    rcases Nat.eq_zero_or_pos (nonIsolatedCount (G ω)) with h0 | hpos
    · rw [h0, Nat.cast_zero, zero_pow (by omega), zero_pow (by omega)]
    · exact pow_le_pow_right₀ (by exact_mod_cast hpos) hBp
  have hch_le : ((U.powersetCard t).card : ℝ) ≤ (U.card : ℝ) ^ t := by
    rw [Finset.card_powersetCard]
    exact_mod_cast Nat.choose_le_pow U.card t
  calc P.real {ω | ∃ q ∈ U.powersetCard t, (B ∪ q) ⊆ nonIsolatedVerts (G ω)}
      ≤ ∑ _ ∈ U.powersetCard t,
          (∫ ω, (nonIsolatedCount (G ω) : ℝ) ^ p ∂P) / (n : ℝ) ^ (B.card + t) :=
        hm_le.trans (Finset.sum_le_sum hterm)
    _ = ((U.powersetCard t).card : ℝ) *
          ((∫ ω, (nonIsolatedCount (G ω) : ℝ) ^ p ∂P) / (n : ℝ) ^ (B.card + t)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (U.card : ℝ) ^ t *
          ((∫ ω, (nonIsolatedCount (G ω) : ℝ) ^ p ∂P) / (n : ℝ) ^ (B.card + t)) :=
        mul_le_mul_of_nonneg_right hch_le
          (div_nonneg (integral_nonneg fun _ ↦ pow_nonneg (Nat.cast_nonneg _) _)
            (pow_nonneg hn_pos.le _))
    _ = (U.card : ℝ) ^ t / (n : ℝ) ^ (B.card + t) *
          ∫ ω, (nonIsolatedCount (G ω) : ℝ) ^ p ∂P := by ring

private def cutEv1 {n m h : ℕ} {Ω : Type*} (G : Fin m → Ω → SimpleGraph (Fin n))
    (S U : Finset (Fin n)) (T : {T : Finset (Fin m) // T.card = h})
    (ψ : ↥S → Fin h) (q₀ : Fin h) : Set Ω :=
  {ω | (∃ p ∈ U.powersetCard 2, (cutFiber S ψ q₀ ∪ p) ⊆
        nonIsolatedVerts (G (T.1.orderIsoOfFin T.2 q₀).1 ω)) ∧
      (∀ q ∈ Finset.univ.erase q₀, ∃ p ∈ U.powersetCard 1, (cutFiber S ψ q ∪ p) ⊆
        nonIsolatedVerts (G (T.1.orderIsoOfFin T.2 q).1 ω)) ∧
      (∀ i ∈ Finset.univ \ T.1, ¬ ConnectsSets (G i ω) (U : Set (Fin n))
        ((S ∪ U : Finset (Fin n)) : Set (Fin n))ᶜ)}

private def cutEv2 {n m h : ℕ} {Ω : Type*} (G : Fin m → Ω → SimpleGraph (Fin n))
    (S U : Finset (Fin n)) (T : {T : Finset (Fin m) // T.card = h})
    (ψ : ↥S → Fin h) (j : Fin m) : Set Ω :=
  {ω | (∃ p ∈ U.powersetCard 2, (∅ ∪ p) ⊆ nonIsolatedVerts (G j ω)) ∧
      (∀ q : Fin h, ∃ p ∈ U.powersetCard 1, (cutFiber S ψ q ∪ p) ⊆
        nonIsolatedVerts (G (T.1.orderIsoOfFin T.2 q).1 ω)) ∧
      (∀ i ∈ Finset.univ \ insert j T.1, ¬ ConnectsSets (G i ω) (U : Set (Fin n))
        ((S ∪ U : Finset (Fin n)) : Set (Fin n))ᶜ)}

private lemma prod_T_reindex {m h : ℕ} (T : {T : Finset (Fin m) // T.card = h})
    {M : Type*} [CommMonoid M] (f : Fin m → M) :
    ∏ q : Fin h, f (T.1.orderIsoOfFin T.2 q).1 = ∏ i ∈ T.1, f i :=
  Finset.prod_bij (fun q _ ↦ (T.1.orderIsoOfFin T.2 q).1)
    (fun q _ ↦ (T.1.orderIsoOfFin T.2 q).2)
    (fun _ _ _ _ heq ↦ (T.1.orderIsoOfFin T.2).injective (Subtype.ext heq))
    (fun i hi ↦ ⟨(T.1.orderIsoOfFin T.2).symm ⟨i, hi⟩, Finset.mem_univ _,
      congrArg Subtype.val ((T.1.orderIsoOfFin T.2).apply_symm_apply ⟨i, hi⟩)⟩)
    (fun _ _ ↦ rfl)

private lemma probReal_cutEvGen_le {n m k : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Fin m → Ω → SimpleGraph (Fin n)}
    (hIndep : iIndepFun G P)
    (hSymm : ∀ i (π : Equiv.Perm (Fin n)), IdentDistrib (fun ω ↦ (G i ω).comap π) (G i) P P)
    {S U : Finset (Fin n)} {Q : ℝ} (hQ0 : 0 ≤ Q)
    (hQ_noCross : ∀ H : Finset (Fin m), (Finset.univ \ H).card ≤ k + 1 →
      ∏ i ∈ H, P.real {ω | ¬ ConnectsSets (G i ω) (U : Set (Fin n))
        ((S ∪ U : Finset (Fin n)) : Set (Fin n))ᶜ} ≤ Q)
    (Hset : Finset (Fin m)) (hHcard : Hset.card ≤ k + 1)
    (B : ↥Hset → Finset (Fin n)) (sz pexp : ↥Hset → ℕ)
    (hsz1 : ∀ x, 1 ≤ sz x) (hp1 : ∀ x, 1 ≤ pexp x)
    (hBU : ∀ x, Disjoint (B x) U) (hBn : ∀ x, (B x).card + sz x ≤ n)
    (hBp : ∀ x, (B x).card + sz x ≤ pexp x) :
    P.real {ω | (∀ x : ↥Hset, ∃ p ∈ U.powersetCard (sz x),
          (B x ∪ p) ⊆ nonIsolatedVerts (G x.1 ω)) ∧
        (∀ i ∈ Finset.univ \ Hset, ¬ ConnectsSets (G i ω) (U : Set (Fin n))
          ((S ∪ U : Finset (Fin n)) : Set (Fin n))ᶜ)} ≤
      Q * ∏ x ∈ Hset.attach, ((U.card : ℝ) ^ (sz x) / (n : ℝ) ^ ((B x).card + sz x) *
        ∫ ω, (nonIsolatedCount (G x.1 ω) : ℝ) ^ (pexp x) ∂P) := by
  classical
  let E : Fin m → Set (SimpleGraph (Fin n)) := fun i ↦
    if hi : i ∈ Hset then
      {H | ∃ p ∈ U.powersetCard (sz ⟨i, hi⟩), (B ⟨i, hi⟩ ∪ p) ⊆ nonIsolatedVerts H}
    else {H | ¬ ConnectsSets H (U : Set (Fin n)) ((S ∪ U : Finset (Fin n)) : Set (Fin n))ᶜ}
  have hev_inter : {ω | (∀ x : ↥Hset, ∃ p ∈ U.powersetCard (sz x),
        (B x ∪ p) ⊆ nonIsolatedVerts (G x.1 ω)) ∧
      (∀ i ∈ Finset.univ \ Hset, ¬ ConnectsSets (G i ω) (U : Set (Fin n))
        ((S ∪ U : Finset (Fin n)) : Set (Fin n))ᶜ)} = ⋂ i : Fin m, {ω | G i ω ∈ E i} := by
    ext ω; rw [Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · rintro ⟨h1, h2⟩ i; dsimp only [E]; rw [Set.mem_ofPred_eq]
      split_ifs with hi
      · exact h1 ⟨i, hi⟩
      · exact h2 i (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩)
    · intro hω; refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun i hi ↦ ?_⟩
      · have := hω i; dsimp only [E] at this
        rwa [Set.mem_ofPred_eq, dite_eq_left_of_eq_true (eq_true hi)] at this
      · have hnot : i ∉ Hset := (Finset.mem_sdiff.mp hi).2
        have := hω i; dsimp only [E] at this
        rwa [Set.mem_ofPred_eq, dite_eq_right_of_eq_false (eq_false hnot)] at this
  have hmeas_i (i : Fin m) :
      MeasurableSet[(inferInstance : MeasurableSpace (SimpleGraph (Fin n))).comap (G i)]
        {ω | G i ω ∈ E i} :=
    ⟨E i, measurableSet_of_simpleGraph (E i), rfl⟩
  have hprod_prob : P.real {ω | (∀ x : ↥Hset, ∃ p ∈ U.powersetCard (sz x),
        (B x ∪ p) ⊆ nonIsolatedVerts (G x.1 ω)) ∧
      (∀ i ∈ Finset.univ \ Hset, ¬ ConnectsSets (G i ω) (U : Set (Fin n))
        ((S ∪ U : Finset (Fin n)) : Set (Fin n))ᶜ)} =
      (∏ i ∈ Finset.univ \ Hset, P.real {ω | G i ω ∈ E i}) *
        ∏ i ∈ Hset, P.real {ω | G i ω ∈ E i} := by
    rw [hev_inter, measureReal_def, hIndep.meas_iInter hmeas_i, ENNReal.toReal_prod]
    exact (Finset.prod_sdiff (Finset.subset_univ Hset)).symm
  have hHc_le : ∏ i ∈ Finset.univ \ Hset, P.real {ω | G i ω ∈ E i} ≤ Q := by
    have heq : ∏ i ∈ Finset.univ \ Hset, P.real {ω | G i ω ∈ E i} =
        ∏ i ∈ Finset.univ \ Hset, P.real {ω | ¬ ConnectsSets (G i ω) (U : Set (Fin n))
          ((S ∪ U : Finset (Fin n)) : Set (Fin n))ᶜ} :=
      Finset.prod_congr rfl fun i hi ↦ by
        dsimp only [E]; rw [dite_eq_right_of_eq_false (eq_false (Finset.mem_sdiff.mp hi).2)]; rfl
    rw [heq]; refine hQ_noCross (Finset.univ \ Hset) ?_
    rwa [Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)]
  have hH_eq : ∏ i ∈ Hset, P.real {ω | G i ω ∈ E i} =
      ∏ x ∈ Hset.attach, P.real {ω | ∃ p ∈ U.powersetCard (sz x),
        (B x ∪ p) ⊆ nonIsolatedVerts (G x.1 ω)} := by
    rw [← Finset.prod_attach Hset (fun i ↦ P.real {ω | G i ω ∈ E i})]
    refine Finset.prod_congr rfl fun ⟨i, hi⟩ _ ↦ ?_
    dsimp only [E]; rw [dite_eq_left_of_eq_true (eq_true hi)]; rfl
  have hH_le : ∏ i ∈ Hset, P.real {ω | G i ω ∈ E i} ≤
      ∏ x ∈ Hset.attach, ((U.card : ℝ) ^ (sz x) / (n : ℝ) ^ ((B x).card + sz x) *
        ∫ ω, (nonIsolatedCount (G x.1 ω) : ℝ) ^ (pexp x) ∂P) := by
    rw [hH_eq]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ measureReal_nonneg) fun x _ ↦
      probReal_exists_powersetCard_nonIsolatedVerts_le (hsz1 x) (hp1 x) (hSymm x.1)
        (hBU x) (hBn x) (hBp x)
  rw [hprod_prob]
  exact mul_le_mul hHc_le hH_le (Finset.prod_nonneg fun _ _ ↦ measureReal_nonneg) hQ0

private lemma probReal_cutEv1_le {n m k s r h : ℕ} (hsk : s ≤ k) (hkn : k + 2 ≤ n)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Fin m → Ω → SimpleGraph (Fin n)} (hIndep : iIndepFun G P)
    (hSymm : ∀ i (π : Equiv.Perm (Fin n)), IdentDistrib (fun ω ↦ (G i ω).comap π) (G i) P P)
    {S U : Finset (Fin n)} (hSU : Disjoint S U) (hS : S.card = s) (hU : U.card = r)
    {Q : ℝ} (hQ0 : 0 ≤ Q)
    (hQ_noCross : ∀ H : Finset (Fin m), (Finset.univ \ H).card ≤ k + 1 →
      ∏ i ∈ H, P.real {ω | ¬ ConnectsSets (G i ω) (U : Set (Fin n))
        ((S ∪ U : Finset (Fin n)) : Set (Fin n))ᶜ} ≤ Q)
    (hhs : h ≤ s) (T : {T : Finset (Fin m) // T.card = h})
    (ψ : ↥S → Fin h) (q₀ : Fin h) :
    P.real (cutEv1 G S U T ψ q₀) ≤
      Q * ((r : ℝ) ^ (h + 1) / (n : ℝ) ^ (s + h + 1)) *
        ∏ i ∈ T.1, ∫ ω, (nonIsolatedCount (G i ω) : ℝ) ^ (s + 2) ∂P := by
  classical
  let eT := T.1.orderIsoOfFin T.2
  let B : ↥T.1 → Finset (Fin n) := fun x ↦ cutFiber S ψ (eT.symm x)
  let sz : ↥T.1 → ℕ := fun x ↦ if eT.symm x = q₀ then 2 else 1
  have hBcard (x : ↥T.1) : (B x).card ≤ s := hS ▸ Finset.card_le_card (cutFiber_subset S ψ _)
  have hsub : cutEv1 G S U T ψ q₀ ⊆ {ω | (∀ x : ↥T.1, ∃ p ∈ U.powersetCard (sz x),
        (B x ∪ p) ⊆ nonIsolatedVerts (G x.1 ω)) ∧
      (∀ i ∈ Finset.univ \ T.1, ¬ ConnectsSets (G i ω) (U : Set (Fin n))
        ((S ∪ U : Finset (Fin n)) : Set (Fin n))ᶜ)} := by
    intro ω ⟨h1, h2, h3⟩
    refine ⟨fun x ↦ ?_, h3⟩
    set q := eT.symm x
    have hxq : (T.1.orderIsoOfFin T.2 q).1 = x.1 := congrArg Subtype.val (eT.apply_symm_apply x)
    dsimp only [B, sz]; split_ifs with hqq
    · rw [← hqq, hxq] at h1; exact h1
    · have := h2 q (Finset.mem_erase.mpr ⟨hqq, Finset.mem_univ _⟩); rwa [hxq] at this
  have hgen := (measureReal_mono hsub (measure_ne_top P _)).trans
    (probReal_cutEvGen_le hIndep hSymm hQ0 hQ_noCross T.1 (by rw [T.2]; omega) B sz (fun _ ↦ s + 2)
      (fun x ↦ by dsimp [sz]; split_ifs <;> omega) (fun _ ↦ by omega)
      (fun x ↦ hSU.mono_left (cutFiber_subset S ψ _))
      (fun x ↦ by have := hBcard x; dsimp [sz]; split_ifs <;> omega)
      (fun x ↦ by have := hBcard x; dsimp [sz]; split_ifs <;> omega))
  refine hgen.trans_eq ?_
  have hbij : ∏ x ∈ T.1.attach, ((U.card : ℝ) ^ (sz x) / (n : ℝ) ^ ((B x).card + sz x) *
        ∫ ω, (nonIsolatedCount (G x.1 ω) : ℝ) ^ (s + 2) ∂P) =
      ∏ q : Fin h, ((r : ℝ) ^ (if q = q₀ then 2 else 1) /
        (n : ℝ) ^ ((cutFiber S ψ q).card + (if q = q₀ then 2 else 1)) *
        ∫ ω, (nonIsolatedCount (G (eT q).1 ω) : ℝ) ^ (s + 2) ∂P) := by
    refine Finset.prod_bij (fun x _ ↦ eT.symm x) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ heq ↦ eT.symm.injective heq)
      (fun q _ ↦ ⟨⟨(eT q).1, (eT q).2⟩, Finset.mem_attach _ _, eT.symm_apply_apply q⟩)
      fun x _ ↦ ?_
    have hxq : (eT (eT.symm x)).1 = x.1 := congrArg Subtype.val (eT.apply_symm_apply x)
    simp only [B, sz, hU, hxq]
  rw [hbij, Finset.prod_mul_distrib, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
  have hsum_r : ∑ q : Fin h, (if q = q₀ then 2 else 1) = h + 1 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ q₀)]
    have h0 : (if q₀ = q₀ then 2 else 1) = 2 := by simp
    have hrest : ∑ q ∈ Finset.univ.erase q₀, (if q = q₀ then 2 else 1) = h - 1 := by
      trans ∑ _ ∈ Finset.univ.erase q₀, 1
      · exact Finset.sum_congr rfl fun q hq ↦ by simp [(Finset.mem_erase.mp hq).1]
      · simp [Finset.card_erase_of_mem (Finset.mem_univ q₀)]
    have hh1 : 1 ≤ h := Nat.lt_of_lt_of_le (Fin.pos q₀) (le_refl h)
    rw [h0, hrest]; omega
  have hsum_n : ∑ q : Fin h, ((cutFiber S ψ q).card + (if q = q₀ then 2 else 1)) = s + h + 1 := by
    rw [Finset.sum_add_distrib, sum_cutFiber_card, hS, hsum_r]; omega
  rw [hsum_r, Finset.prod_pow_eq_pow_sum, hsum_n, prod_T_reindex T (fun i ↦
    ∫ ω, (nonIsolatedCount (G i ω) : ℝ) ^ (s + 2) ∂P)]; ring

private lemma probReal_cutEv2_le {n m k s r h : ℕ} (hsk : s ≤ k) (hkn : k + 2 ≤ n)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Fin m → Ω → SimpleGraph (Fin n)} (hIndep : iIndepFun G P)
    (hSymm : ∀ i (π : Equiv.Perm (Fin n)), IdentDistrib (fun ω ↦ (G i ω).comap π) (G i) P P)
    {S U : Finset (Fin n)} (hSU : Disjoint S U) (hS : S.card = s) (hU : U.card = r)
    {Q : ℝ} (hQ0 : 0 ≤ Q)
    (hQ_noCross : ∀ H : Finset (Fin m), (Finset.univ \ H).card ≤ k + 1 →
      ∏ i ∈ H, P.real {ω | ¬ ConnectsSets (G i ω) (U : Set (Fin n))
        ((S ∪ U : Finset (Fin n)) : Set (Fin n))ᶜ} ≤ Q)
    (hhs : h ≤ s) (T : {T : Finset (Fin m) // T.card = h})
    (ψ : ↥S → Fin h) (j : Fin m) (hj : j ∉ T.1) :
    P.real (cutEv2 G S U T ψ j) ≤
      Q * ((r : ℝ) ^ (h + 2) / (n : ℝ) ^ (s + h + 2)) *
        (∫ ω, (nonIsolatedCount (G j ω) : ℝ) ^ 2 ∂P) *
        ∏ i ∈ T.1, ∫ ω, (nonIsolatedCount (G i ω) : ℝ) ^ (s + 2) ∂P := by
  classical
  let eT := T.1.orderIsoOfFin T.2
  let Hset : Finset (Fin m) := insert j T.1
  let B : ↥Hset → Finset (Fin n) := fun x ↦
    if hx : x.1 ∈ T.1 then cutFiber S ψ (eT.symm ⟨x.1, hx⟩) else ∅
  let sz : ↥Hset → ℕ := fun x ↦ if x.1 = j then 2 else 1
  let pexp : ↥Hset → ℕ := fun x ↦ if x.1 = j then 2 else s + 2
  have hBcard (x : ↥Hset) : (B x).card ≤ s := by
    dsimp [B]; split_ifs
    · exact hS ▸ Finset.card_le_card (cutFiber_subset S ψ _)
    · simp
  have hsub : cutEv2 G S U T ψ j ⊆ {ω | (∀ x : ↥Hset, ∃ p ∈ U.powersetCard (sz x),
        (B x ∪ p) ⊆ nonIsolatedVerts (G x.1 ω)) ∧
      (∀ i ∈ Finset.univ \ Hset, ¬ ConnectsSets (G i ω) (U : Set (Fin n))
        ((S ∪ U : Finset (Fin n)) : Set (Fin n))ᶜ)} := by
    intro ω ⟨h1, h2, h3⟩
    refine ⟨fun ⟨i, hi⟩ ↦ ?_, h3⟩
    by_cases hij : i = j <;> by_cases hiT : i ∈ T.1
    · exact absurd hij fun h ↦ hj (h ▸ hiT)
    · subst hij; simpa only [B, sz, hiT, ↓reduceDIte, ↓reduceIte] using h1
    · have hxq : (T.1.orderIsoOfFin T.2 (eT.symm ⟨i, hiT⟩)).1 = i :=
        congrArg Subtype.val (eT.apply_symm_apply ⟨i, hiT⟩)
      have := h2 (eT.symm ⟨i, hiT⟩); rw [hxq] at this
      simpa only [B, sz, hiT, hij, ↓reduceDIte, ↓reduceIte] using this
    · exact absurd ((Finset.mem_insert.mp hi).resolve_left hij) hiT
  have hgen := (measureReal_mono hsub (measure_ne_top P _)).trans
    (probReal_cutEvGen_le hIndep hSymm hQ0 hQ_noCross Hset
      (by rw [Finset.card_insert_of_notMem hj, T.2]; omega) B sz pexp
      (fun x ↦ by dsimp [sz]; split_ifs <;> omega) (fun x ↦ by dsimp [pexp]; split_ifs <;> omega)
      (fun x ↦ by dsimp [B]; split_ifs; · exact hSU.mono_left (cutFiber_subset S ψ _)
                  · simp)
      (fun x ↦ by have := hBcard x; dsimp [sz]; split_ifs <;> omega)
      (fun x ↦ by
        by_cases hx : x.1 ∈ T.1 <;> by_cases hjx : x.1 = j
        · exact absurd hjx fun h ↦ hj (h ▸ hx)
        · have hcard : (cutFiber S ψ (eT.symm ⟨x.1, hx⟩)).card ≤ s :=
            hS ▸ Finset.card_le_card (cutFiber_subset S ψ _)
          simp only [B, sz, pexp, hx, hjx, ↓reduceDIte, ↓reduceIte]; omega
        · simp [B, sz, pexp, hjx, hj]
        · exact absurd ((Finset.mem_insert.mp x.2).resolve_left hjx) hx))
  refine hgen.trans_eq ?_
  have hj_mem : j ∈ Hset := Finset.mem_insert_self j T.1
  rw [← Finset.mul_prod_erase Hset.attach _ (Finset.mem_attach Hset ⟨j, hj_mem⟩)]
  have hj_term : ((U.card : ℝ) ^ (sz ⟨j, hj_mem⟩) /
        (n : ℝ) ^ ((B ⟨j, hj_mem⟩).card + sz ⟨j, hj_mem⟩) *
        ∫ ω, (nonIsolatedCount (G j ω) : ℝ) ^ (pexp ⟨j, hj_mem⟩) ∂P) =
      ((r : ℝ) ^ 2 / (n : ℝ) ^ 2 * ∫ ω, (nonIsolatedCount (G j ω) : ℝ) ^ 2 ∂P) := by
    simp [B, sz, pexp, hj, hU]
  have hbij : ∏ x ∈ Hset.attach.erase ⟨j, hj_mem⟩,
        ((U.card : ℝ) ^ (sz x) / (n : ℝ) ^ ((B x).card + sz x) *
          ∫ ω, (nonIsolatedCount (G x.1 ω) : ℝ) ^ (pexp x) ∂P) =
      ∏ q : Fin h, ((r : ℝ) / (n : ℝ) ^ ((cutFiber S ψ q).card + 1) *
        ∫ ω, (nonIsolatedCount (G (eT q).1 ω) : ℝ) ^ (s + 2) ∂P) := by
    refine Finset.prod_bij (fun x hx ↦ eT.symm ⟨x.1, by
        have hne : x.1 ≠ j := fun h ↦ (Finset.mem_erase.mp hx).1 (Subtype.ext h)
        exact (Finset.mem_insert.mp x.2).resolve_left hne⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ heq ↦ Subtype.ext
        (congrArg (Subtype.val : ↥T.1 → Fin m) (eT.symm.injective heq)))
      (fun q _ ↦ ⟨⟨(eT q).1, Finset.mem_insert_of_mem (eT q).2⟩,
        Finset.mem_erase.mpr ⟨fun h ↦ by
          have h1 : (eT q).1 = j := congrArg Subtype.val h
          exact hj (h1 ▸ (eT q).2), Finset.mem_attach _ _⟩, by simp⟩)
      fun x hx ↦ ?_
    have hxT : x.1 ∈ T.1 := (Finset.mem_insert.mp x.2).resolve_left
      fun h ↦ (Finset.mem_erase.mp hx).1 (Subtype.ext h)
    have hne : x.1 ≠ j := fun h ↦ hj (h ▸ hxT)
    have hxq : (eT (eT.symm ⟨x.1, hxT⟩)).1 = x.1 :=
      congrArg Subtype.val (eT.apply_symm_apply ⟨x.1, hxT⟩)
    simp only [B, sz, pexp, hxT, hne, ↓reduceDIte, ↓reduceIte, hU, pow_one, hxq]
  rw [hj_term, hbij, Finset.prod_mul_distrib, Finset.prod_div_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Finset.prod_pow_eq_pow_sum]
  have hsum_n : ∑ q : Fin h, ((cutFiber S ψ q).card + 1) = s + h := by
    rw [Finset.sum_add_distrib, sum_cutFiber_card, hS, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one]
  rw [hsum_n, prod_T_reindex T (fun i ↦ ∫ ω, (nonIsolatedCount (G i ω) : ℝ) ^ (s + 2) ∂P)]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow_r : (r : ℝ) ^ 2 * (r : ℝ) ^ h = (r : ℝ) ^ (h + 2) := by rw [← pow_add]; ring_nf
  have hpow_n : (n : ℝ) ^ 2 * (n : ℝ) ^ (s + h) = (n : ℝ) ^ (s + h + 2) := by
    rw [← pow_add]; ring_nf
  field_simp [hn_ne]; rw [← hpow_r, ← hpow_n]; ring

private lemma minCutPred_subset_union {n m s r : ℕ} (hs1 : 1 ≤ s) (hr2 : 2 ≤ r)
    (G : Fin m → SimpleGraph (Fin n)) {S U : Finset (Fin n)} (hS : S.card = s) (hU : U.card = r)
    (hmin : MinCutPred (unionGraph G) S U) :
    ∃ h ∈ Finset.Icc 1 s, ∃ T : {T : Finset (Fin m) // T.card = h},
      ∃ ψ : {ψ : ↥S → Fin h // Function.Surjective ψ},
        (∃ q₀ : Fin h,
          (∃ p ∈ U.powersetCard 2, (cutFiber S ψ.1 q₀ ∪ p) ⊆
            nonIsolatedVerts (G (T.1.orderIsoOfFin T.2 q₀).1)) ∧
          (∀ q ∈ Finset.univ.erase q₀, ∃ p ∈ U.powersetCard 1, (cutFiber S ψ.1 q ∪ p) ⊆
            nonIsolatedVerts (G (T.1.orderIsoOfFin T.2 q).1)) ∧
          (∀ i ∈ Finset.univ \ T.1, ¬ ConnectsSets (G i) (U : Set (Fin n))
            ((S ∪ U : Finset (Fin n)) : Set (Fin n))ᶜ)) ∨
        (∃ j ∈ Finset.univ \ T.1,
          (∃ p ∈ U.powersetCard 2, (∅ ∪ p) ⊆ nonIsolatedVerts (G j)) ∧
          (∀ q : Fin h, ∃ p ∈ U.powersetCard 1, (cutFiber S ψ.1 q ∪ p) ⊆
            nonIsolatedVerts (G (T.1.orderIsoOfFin T.2 q).1)) ∧
          (∀ i ∈ Finset.univ \ insert j T.1, ¬ ConnectsSets (G i) (U : Set (Fin n))
            ((S ∪ U : Finset (Fin n)) : Set (Fin n))ᶜ)) := by
  classical
  rcases hmin with ⟨hU_conn, hno_cross, hadj⟩
  have hex_map : ∀ v : ↥S, ∃ t : Fin m, ∃ u ∈ U, (G t).Adj v.1 u := fun v ↦ by
    obtain ⟨u, hu, huv⟩ := hadj v.1 v.2
    obtain ⟨t, ht⟩ := (unionGraph_adj G v.1 u).mp huv
    exact ⟨t, u, hu, ht⟩
  let φ : ↥S → Fin m := fun v ↦ (hex_map v).choose
  have hφ_spec : ∀ v : ↥S, ∃ u ∈ U, (G (φ v)).Adj v.1 u := fun v ↦ (hex_map v).choose_spec
  let T₀ : Finset (Fin m) := Finset.univ.image φ
  let h : ℕ := T₀.card
  have hh1 : 1 ≤ h := by
    obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    exact Finset.card_pos.mpr ⟨φ ⟨v₀, hv₀⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hhs : h ≤ s := (Finset.card_image_le).trans (by simp [hS])
  let T : {T : Finset (Fin m) // T.card = h} := ⟨T₀, rfl⟩
  let ψ₀ : ↥S → Fin h := fun v ↦
    (T.1.orderIsoOfFin T.2).symm ⟨φ v, Finset.mem_image_of_mem _ (Finset.mem_univ v)⟩
  have hψ₀ : Function.Surjective ψ₀ := fun q ↦ by
    obtain ⟨v, -, hv⟩ := Finset.mem_image.mp (T.1.orderIsoOfFin T.2 q).2
    refine ⟨v, ?_⟩
    have hsub : (⟨φ v, Finset.mem_image_of_mem _ (Finset.mem_univ v)⟩ : ↥T.1) =
        T.1.orderIsoOfFin T.2 q := Subtype.ext hv
    simp [ψ₀, hsub]
  have hfiber_sub : ∀ q : Fin h, ∃ u ∈ U, insert u (cutFiber S ψ₀ q) ⊆
      nonIsolatedVerts (G (T.1.orderIsoOfFin T.2 q).1) := fun q ↦ by
    obtain ⟨v₀, hv₀⟩ := hψ₀ q
    have hφ_eq : ∀ v : ↥S, ψ₀ v = q → φ v = (T.1.orderIsoOfFin T.2 q).1 := fun v hv ↦ by
      have h1 : T.1.orderIsoOfFin T.2 (ψ₀ v) = T.1.orderIsoOfFin T.2 q := by rw [hv]
      simpa [ψ₀] using congrArg Subtype.val h1
    obtain ⟨u₀, hu₀U, hu₀_adj⟩ := hφ_spec v₀
    rw [hφ_eq v₀ hv₀] at hu₀_adj
    refine ⟨u₀, hu₀U, fun x hx ↦ ?_⟩
    rw [Finset.mem_insert] at hx
    rcases hx with rfl | hxf
    · exact mem_nonIsolatedVerts.mpr (vertDeg_pos_iff.mpr ⟨v₀.1, hu₀_adj.symm⟩)
    · simp only [cutFiber, Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
        Function.Embedding.coeFn_mk] at hxf
      obtain ⟨v, hvq, rfl⟩ := hxf
      obtain ⟨u, _, huv_adj⟩ := hφ_spec v
      rw [hφ_eq v hvq] at huv_adj
      exact mem_nonIsolatedVerts.mpr (vertDeg_pos_iff.mpr ⟨u, huv_adj⟩)
  obtain ⟨u₁, hu₁, u₂, hu₂, hne12⟩ := Finset.one_lt_card.mp (by omega : 1 < U.card)
  obtain ⟨pU⟩ := hU_conn.preconnected ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩
  have hedgeU : ∃ v₂ ∈ U, u₁ ≠ v₂ ∧ (unionGraph G).Adj u₁ v₂ := by
    cases pU with
    | nil => exact (hne12 rfl).elim
    | @cons _ w _ huw _ => exact ⟨w.1, w.2, fun h ↦ huw.ne (Subtype.ext h), huw⟩
  obtain ⟨v₂, hv₂, hne_uv, hadj_uv⟩ := hedgeU
  obtain ⟨l, hl_adj⟩ := (unionGraph_adj G u₁ v₂).mp hadj_uv
  let p₂ : Finset (Fin n) := {u₁, v₂}
  have hp₂_mem : p₂ ∈ U.powersetCard 2 :=
    Finset.mem_powersetCard.mpr ⟨Finset.insert_subset_iff.mpr ⟨hu₁, Finset.singleton_subset_iff.mpr
      hv₂⟩, Finset.card_pair hne_uv⟩
  have hp₂_sub : p₂ ⊆ nonIsolatedVerts (G l) := fun x hx ↦ by
    simp only [p₂, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact mem_nonIsolatedVerts.mpr (vertDeg_pos_iff.mpr ⟨v₂, hl_adj⟩)
    · exact mem_nonIsolatedVerts.mpr (vertDeg_pos_iff.mpr ⟨u₁, hl_adj.symm⟩)
  have hno_i : ∀ i : Fin m, ¬ ConnectsSets (G i) (U : Set (Fin n))
      ((S ∪ U : Finset (Fin n)) : Set (Fin n))ᶜ := fun i hconn_i ↦
    hno_cross (connectsSets_mono (le_unionGraph G i) hconn_i)
  have hfib1 : ∀ q : Fin h, ∃ p ∈ U.powersetCard 1, (cutFiber S ψ₀ q ∪ p) ⊆
      nonIsolatedVerts (G (T.1.orderIsoOfFin T.2 q).1) := fun q ↦ by
    obtain ⟨u, huU, hsub⟩ := hfiber_sub q
    exact ⟨{u}, Finset.mem_powersetCard.mpr ⟨Finset.singleton_subset_iff.mpr huU,
      Finset.card_singleton u⟩, by simpa only [Finset.union_singleton] using hsub⟩
  refine ⟨h, Finset.mem_Icc.mpr ⟨hh1, hhs⟩, T, ⟨ψ₀, hψ₀⟩, ?_⟩
  by_cases hlT : l ∈ T.1
  · left
    let q₀ : Fin h := (T.1.orderIsoOfFin T.2).symm ⟨l, hlT⟩
    have hq₀ : (T.1.orderIsoOfFin T.2 q₀).1 = l :=
      congrArg Subtype.val ((T.1.orderIsoOfFin T.2).apply_symm_apply ⟨l, hlT⟩)
    refine ⟨q₀, ⟨p₂, hp₂_mem, ?_⟩, fun q _ ↦ hfib1 q, fun i _ ↦ hno_i i⟩
    obtain ⟨u, _, hfib⟩ := hfiber_sub q₀
    rw [hq₀] at hfib ⊢
    exact Finset.union_subset (fun x hx ↦ hfib (Finset.mem_insert_of_mem hx)) hp₂_sub
  · right
    exact ⟨l, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hlT⟩,
      ⟨p₂, hp₂_mem, by simpa only [Finset.empty_union] using hp₂_sub⟩,
      fun q ↦ hfib1 q, fun i _ ↦ hno_i i⟩

/-- Probability upper bound for a fixed disjoint minimal-cut pair `(S, U)` with `|S| = s` and
`|U| = r` under community independence, vertex-exchangeability, and bounded `(s + 2)`-th mixture
moment. -/
theorem minCutPred_probReal_le {n m k s r : ℕ} (hk : 1 ≤ k) (hs1 : 1 ≤ s) (hsk : s ≤ k)
    (hr2 : 2 ≤ r) (hkn : k + 2 ≤ n) (hm1 : 1 ≤ m)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Fin m → Ω → SimpleGraph (Fin n)} (hIndep : iIndepFun G P)
    (hSymm : ∀ i (π : Equiv.Perm (Fin n)), IdentDistrib (fun ω ↦ (G i ω).comap π) (G i) P P)
    {S U : Finset (Fin n)} (hSU : Disjoint S U) (hS : S.card = s) (hU : U.card = r)
    {M₀ Q : ℝ} (hM₀ : 1 ≤ M₀) (hQ0 : 0 ≤ Q)
    (hX2_le : secondMomentVal n m P G ≤ M₀) (hXs2_le : momentVal n m P G (s + 2) ≤ M₀)
    (hmn1 : 1 ≤ (m : ℝ) / n)
    (hQ_noCross : ∀ H : Finset (Fin m), (Finset.univ \ H).card ≤ k + 1 →
      ∏ i ∈ H, P.real {ω | ¬ ConnectsSets (G i ω) (U : Set (Fin n))
        ((S ∪ U : Finset (Fin n)) : Set (Fin n))ᶜ} ≤ Q) :
    P.real {ω | MinCutPred (unionGraph (G · ω)) S U} ≤
      ((k : ℝ) * (k + 1) * (k : ℝ) ^ k) * M₀ ^ (k + 1) * Q *
        ((r : ℝ) ^ (s + 2) / (n : ℝ) ^ (s + 1)) * ((m : ℝ) / n) ^ (s + 1) := by
  classical
  have hcover : {ω | MinCutPred (unionGraph (G · ω)) S U} ⊆
      ⋃ h ∈ Finset.Icc 1 s, ⋃ T : {T : Finset (Fin m) // T.card = h},
        ⋃ ψ : {ψ : ↥S → Fin h // Function.Surjective ψ},
          (⋃ q₀ : Fin h, cutEv1 G S U T ψ.1 q₀) ∪
            (⋃ j ∈ Finset.univ \ T.1, cutEv2 G S U T ψ.1 j) := by
    intro ω hω
    obtain ⟨h, hh, T, ψ, hdisj⟩ := minCutPred_subset_union hs1 hr2 (G · ω) hS hU hω
    refine Set.mem_iUnion.mpr ⟨h, Set.mem_iUnion.mpr ⟨hh, Set.mem_iUnion.mpr ⟨T,
      Set.mem_iUnion.mpr ⟨ψ, ?_⟩⟩⟩⟩
    rcases hdisj with ⟨q₀, h1⟩ | ⟨j, hj, h2⟩
    · exact Or.inl (Set.mem_iUnion.mpr ⟨q₀, h1⟩)
    · exact Or.inr (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hj, h2⟩⟩)
  have hunion_le : P.real {ω | MinCutPred (unionGraph (G · ω)) S U} ≤
      ∑ h ∈ Finset.Icc 1 s, ∑ T : {T : Finset (Fin m) // T.card = h},
        ∑ ψ : {ψ : ↥S → Fin h // Function.Surjective ψ},
          ((∑ q₀ : Fin h, P.real (cutEv1 G S U T ψ.1 q₀)) +
            ∑ j ∈ Finset.univ \ T.1, P.real (cutEv2 G S U T ψ.1 j)) :=
    (measureReal_mono hcover (measure_ne_top P _)).trans
      ((measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun _ _ ↦
        (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun _ _ ↦
          (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun _ _ ↦
            (measureReal_union_le _ _).trans (add_le_add (measureReal_iUnion_fintype_le _)
              (measureReal_biUnion_finset_le _ _))))))
  have hsum_h : ∀ h ∈ Finset.Icc 1 s,
      ∑ T : {T : Finset (Fin m) // T.card = h},
        ∑ ψ : {ψ : ↥S → Fin h // Function.Surjective ψ},
          ((∑ q₀ : Fin h, P.real (cutEv1 G S U T ψ.1 q₀)) +
            ∑ j ∈ Finset.univ \ T.1, P.real (cutEv2 G S U T ψ.1 j)) ≤
        ((k + 1 : ℕ) : ℝ) * (k : ℝ) ^ k * M₀ ^ (k + 1) * Q *
          ((r : ℝ) ^ (s + 2) / (n : ℝ) ^ (s + 1)) * ((m : ℝ) / n) ^ (s + 1) := by
    intro h hh
    obtain ⟨hh1, hhs⟩ := Finset.mem_Icc.mp hh
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
    have hpow_r1 : (r : ℝ) ^ (h + 1) ≤ (r : ℝ) ^ (s + 2) := pow_le_pow_right₀ hr1 (by omega)
    have hpow_r2 : (r : ℝ) ^ (h + 2) ≤ (r : ℝ) ^ (s + 2) := pow_le_pow_right₀ hr1 (by omega)
    have hψ_card : (Fintype.card {ψ : ↥S → Fin h // Function.Surjective ψ} : ℝ) ≤ (k : ℝ) ^ k := by
      have h2 : Fintype.card (↥S → Fin h) = h ^ s := by
        rw [Fintype.card_fun, Fintype.card_coe, hS, Fintype.card_fin]
      exact_mod_cast (Fintype.card_subtype_le _).trans
        (h2.symm ▸ (Nat.pow_le_pow_left (by omega : h ≤ k) s).trans (Nat.pow_le_pow_right hk hsk))
    have hT_sum : ∑ T : {T : Finset (Fin m) // T.card = h},
          ∏ i ∈ T.1, ∫ ω, (nonIsolatedCount (G i ω) : ℝ) ^ (s + 2) ∂P ≤ ((m : ℝ) * M₀) ^ h := by
      have hsum_eq : (∑ T : {T : Finset (Fin m) // T.card = h},
            ∏ i ∈ T.1, ∫ ω, (nonIsolatedCount (G i ω) : ℝ) ^ (s + 2) ∂P) =
          ∑ T ∈ (Finset.univ : Finset (Fin m)).powersetCard h,
            ∏ i ∈ T, ∫ ω, (nonIsolatedCount (G i ω) : ℝ) ^ (s + 2) ∂P :=
        Finset.sum_bij (fun T _ ↦ T.1)
          (fun T _ ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, T.2⟩)
          (fun _ _ _ _ heq ↦ Subtype.ext heq)
          (fun T hT ↦ ⟨⟨T, (Finset.mem_powersetCard.mp hT).2⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ ↦ rfl)
      rw [hsum_eq]
      have hfact := factorial_mul_sum_powersetCard_prod_le m h
        (a := fun i ↦ ∫ ω, (nonIsolatedCount (G i ω) : ℝ) ^ (s + 2) ∂P)
        (fun i ↦ integral_nonneg fun _ ↦ pow_nonneg (Nat.cast_nonneg _) _)
      have hsum_le := (le_mul_of_one_le_left (Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg
        fun _ _ ↦ integral_nonneg fun _ ↦ pow_nonneg (Nat.cast_nonneg _) _)
        (by exact_mod_cast Nat.factorial_pos h : (1 : ℝ) ≤ h.factorial)).trans hfact
      rw [show ∑ i : Fin m, ∫ ω, (nonIsolatedCount (G i ω) : ℝ) ^ (s + 2) ∂P =
          (m : ℝ) * momentVal n m P G (s + 2) from by
        rw [momentVal_def, ← mul_assoc, mul_inv_cancel₀ hm_pos.ne', one_mul]] at hsum_le
      exact hsum_le.trans (pow_le_pow_left₀ (mul_nonneg hm_pos.le (momentVal_nonneg _ _ _ _ _))
        (mul_le_mul_of_nonneg_left hXs2_le hm_pos.le) h)
    have hX2_sum (T : {T : Finset (Fin m) // T.card = h}) :
        ∑ j ∈ Finset.univ \ T.1, ∫ ω, (nonIsolatedCount (G j ω) : ℝ) ^ 2 ∂P ≤ (m : ℝ) * M₀ := by
      have h1 := Finset.sum_le_univ_sum_of_nonneg (s := Finset.univ \ T.1)
        fun j ↦ show 0 ≤ ∫ ω, (nonIsolatedCount (G j ω) : ℝ) ^ 2 ∂P from
          integral_nonneg fun _ ↦ sq_nonneg _
      rw [show ∑ j : Fin m, ∫ ω, (nonIsolatedCount (G j ω) : ℝ) ^ 2 ∂P =
          (m : ℝ) * secondMomentVal n m P G from by
        rw [secondMomentVal_def, ← mul_assoc, mul_inv_cancel₀ hm_pos.ne', one_mul]] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hX2_le hm_pos.le)
    let C₀ : ℝ := ((k + 1 : ℕ) : ℝ) * M₀ * Q *
      ((r : ℝ) ^ (s + 2) / (n : ℝ) ^ (s + h + 1)) * ((m : ℝ) / n)
    have hC₀ : 0 ≤ C₀ := by positivity
    have hterm_T (T : {T : Finset (Fin m) // T.card = h}) (ψ : ↥S → Fin h) :
        (∑ q₀ : Fin h, P.real (cutEv1 G S U T ψ q₀)) +
          ∑ j ∈ Finset.univ \ T.1, P.real (cutEv2 G S U T ψ j) ≤
          C₀ * (∏ i ∈ T.1, ∫ ω, (nonIsolatedCount (G i ω) : ℝ) ^ (s + 2) ∂P) := by
      let Pprod : ℝ := ∏ i ∈ T.1, ∫ ω, (nonIsolatedCount (G i ω) : ℝ) ^ (s + 2) ∂P
      have hPprod : 0 ≤ Pprod := Finset.prod_nonneg fun _ _ ↦
        integral_nonneg fun _ ↦ pow_nonneg (Nat.cast_nonneg _) _
      have h1 : ∑ q₀ : Fin h, P.real (cutEv1 G S U T ψ q₀) ≤
          (h : ℝ) * Q * ((r : ℝ) ^ (s + 2) / (n : ℝ) ^ (s + h + 1)) * Pprod :=
        (Finset.sum_le_sum fun q₀ _ ↦ probReal_cutEv1_le hsk hkn hIndep hSymm hSU hS hU hQ0
          hQ_noCross hhs T ψ q₀).trans (by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            have : (h : ℝ) * (Q * ((r : ℝ) ^ (h + 1) / (n : ℝ) ^ (s + h + 1)) * Pprod) ≤
                (h : ℝ) * (Q * ((r : ℝ) ^ (s + 2) / (n : ℝ) ^ (s + h + 1)) * Pprod) := by gcongr
            linarith)
      have h2 : ∑ j ∈ Finset.univ \ T.1, P.real (cutEv2 G S U T ψ j) ≤
          ((m : ℝ) / n) * M₀ * Q * ((r : ℝ) ^ (s + 2) / (n : ℝ) ^ (s + h + 1)) * Pprod := by
        have hs1 := Finset.sum_le_sum fun j (hj : j ∈ Finset.univ \ T.1) ↦
          probReal_cutEv2_le hsk hkn hIndep hSymm hSU hS hU hQ0 hQ_noCross hhs T ψ j
            (Finset.mem_sdiff.mp hj).2
        simp_rw [← Finset.sum_mul, ← Finset.mul_sum] at hs1
        have hs2 : Q * ((r : ℝ) ^ (h + 2) / (n : ℝ) ^ (s + h + 2)) *
              (∑ j ∈ Finset.univ \ T.1, ∫ ω, (nonIsolatedCount (G j ω) : ℝ) ^ 2 ∂P) * Pprod ≤
            Q * ((r : ℝ) ^ (s + 2) / (n : ℝ) ^ (s + h + 2)) * ((m : ℝ) * M₀) * Pprod := by
          have := hX2_sum T; gcongr
        refine hs1.trans (hs2.trans_eq ?_)
        rw [show s + h + 2 = (s + h + 1) + 1 by omega, pow_succ]; field_simp [hn_pos.ne']; ring
      have hkm : (h : ℝ) ≤ (k : ℝ) * M₀ :=
        ((by exact_mod_cast (by omega : h ≤ k) : (h : ℝ) ≤ k)).trans
          (le_mul_of_one_le_right (Nat.cast_nonneg _) hM₀)
      have hrest : 0 ≤ Q * ((r : ℝ) ^ (s + 2) / (n : ℝ) ^ (s + h + 1)) * Pprod := by positivity
      have h1' : (h : ℝ) * Q * ((r : ℝ) ^ (s + 2) / (n : ℝ) ^ (s + h + 1)) * Pprod ≤
          (k : ℝ) * M₀ * Q * ((r : ℝ) ^ (s + 2) / (n : ℝ) ^ (s + h + 1)) * Pprod := by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hkm hrest
      have hcoeff : (k : ℝ) + (m : ℝ) / n ≤ ((k + 1 : ℕ) : ℝ) * ((m : ℝ) / n) := by
        push_cast; nlinarith [(by exact_mod_cast hk : (1 : ℝ) ≤ k)]
      calc (∑ q₀ : Fin h, P.real (cutEv1 G S U T ψ q₀)) +
              ∑ j ∈ Finset.univ \ T.1, P.real (cutEv2 G S U T ψ j)
          ≤ ((k : ℝ) + (m : ℝ) / n) *
              (M₀ * (Q * ((r : ℝ) ^ (s + 2) / (n : ℝ) ^ (s + h + 1)) * Pprod)) := by linarith
        _ ≤ (((k + 1 : ℕ) : ℝ) * ((m : ℝ) / n)) *
              (M₀ * (Q * ((r : ℝ) ^ (s + 2) / (n : ℝ) ^ (s + h + 1)) * Pprod)) :=
            mul_le_mul_of_nonneg_right hcoeff (mul_nonneg (by linarith) hrest)
        _ = C₀ * Pprod := by dsimp only [C₀]; ring
    calc ∑ T : {T : Finset (Fin m) // T.card = h},
          ∑ ψ : {ψ : ↥S → Fin h // Function.Surjective ψ},
            ((∑ q₀ : Fin h, P.real (cutEv1 G S U T ψ.1 q₀)) +
              ∑ j ∈ Finset.univ \ T.1, P.real (cutEv2 G S U T ψ.1 j))
        ≤ ∑ T : {T : Finset (Fin m) // T.card = h},
            ∑ _ : {ψ : ↥S → Fin h // Function.Surjective ψ},
              C₀ * ∏ i ∈ T.1, ∫ ω, (nonIsolatedCount (G i ω) : ℝ) ^ (s + 2) ∂P :=
          Finset.sum_le_sum fun T _ ↦ Finset.sum_le_sum fun ψ _ ↦ hterm_T T ψ.1
      _ = (Fintype.card {ψ : ↥S → Fin h // Function.Surjective ψ} : ℝ) * C₀ *
            ∑ T : {T : Finset (Fin m) // T.card = h},
              ∏ i ∈ T.1, ∫ ω, (nonIsolatedCount (G i ω) : ℝ) ^ (s + 2) ∂P := by
          simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]; ring
      _ ≤ (k : ℝ) ^ k * C₀ * ((m : ℝ) * M₀) ^ h :=
          mul_le_mul (mul_le_mul_of_nonneg_right hψ_card hC₀) hT_sum (Finset.sum_nonneg fun _ _ ↦
            Finset.prod_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ pow_nonneg (Nat.cast_nonneg _) _)
            (by positivity)
      _ = ((k + 1 : ℕ) : ℝ) * (k : ℝ) ^ k * (M₀ * M₀ ^ h) * Q *
            ((r : ℝ) ^ (s + 2) / (n : ℝ) ^ (s + 1)) * ((m : ℝ) / n) ^ (h + 1) := by
          dsimp only [C₀]
          rw [mul_pow, show (n : ℝ) ^ (s + h + 1) = (n : ℝ) ^ (s + 1) * (n : ℝ) ^ h by
            rw [← pow_add]; congr 1; omega, pow_succ ((m : ℝ) / n) h, div_pow]
          field_simp [hn_pos.ne']
      _ ≤ ((k + 1 : ℕ) : ℝ) * (k : ℝ) ^ k * M₀ ^ (k + 1) * Q *
            ((r : ℝ) ^ (s + 2) / (n : ℝ) ^ (s + 1)) * ((m : ℝ) / n) ^ (s + 1) := by
          have hMpow : M₀ * M₀ ^ h ≤ M₀ ^ (k + 1) :=
            (pow_succ' M₀ h).symm ▸ pow_le_pow_right₀ hM₀ (by omega)
          have hmnpow : ((m : ℝ) / n) ^ (h + 1) ≤ ((m : ℝ) / n) ^ (s + 1) :=
            pow_le_pow_right₀ hmn1 (by omega)
          gcongr
  calc P.real {ω | MinCutPred (unionGraph (G · ω)) S U}
      ≤ ∑ h ∈ Finset.Icc 1 s,
          ((k + 1 : ℕ) : ℝ) * (k : ℝ) ^ k * M₀ ^ (k + 1) * Q *
            ((r : ℝ) ^ (s + 2) / (n : ℝ) ^ (s + 1)) * ((m : ℝ) / n) ^ (s + 1) :=
        hunion_le.trans (Finset.sum_le_sum hsum_h)
    _ = (s : ℝ) * (((k + 1 : ℕ) : ℝ) * (k : ℝ) ^ k * M₀ ^ (k + 1) * Q *
          ((r : ℝ) ^ (s + 2) / (n : ℝ) ^ (s + 1)) * ((m : ℝ) / n) ^ (s + 1)) := by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, show s + 1 - 1 = s by omega]
    _ ≤ (k : ℝ) * (((k + 1 : ℕ) : ℝ) * (k : ℝ) ^ k * M₀ ^ (k + 1) * Q *
          ((r : ℝ) ^ (s + 2) / (n : ℝ) ^ (s + 1)) * ((m : ℝ) / n) ^ (s + 1)) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hsk) (by positivity)
    _ = ((k : ℝ) * (k + 1) * (k : ℝ) ^ k) * M₀ ^ (k + 1) * Q *
          ((r : ℝ) ^ (s + 2) / (n : ℝ) ^ (s + 1)) * ((m : ℝ) / n) ^ (s + 1) := by
        push_cast; ring

end SmallCutBounds

end Papers.arxiv_2602_02166

end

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

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2602_02166.CutExpansion.SmallCutBounds
public import Papers.arxiv_2602_02166.Defs
public import Papers.arxiv_2602_02166.IsolatedPoisson

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Positivity
import Papers.arxiv_2602_02166.ActiveDegree
import Papers.arxiv_2602_02166.Connectivity
import Papers.arxiv_2602_02166.CutExpansion
import Papers.arxiv_2602_02166.Expansion.BasicSubgraphs

/-!
# Vertex-Connectivity Threshold for Unions of Random Graphs (`Theorem \ref{T2}`)

This module proves the vertex-connectivity threshold theorem (`Theorem \ref{T2}`) for unions of
independent vertex-exchangeable random graphs `G_{[n, m]}` from Sections 1 and 2.3 of Mindaugas
Bloznelis, *On the strength of connectedness of unions of random graphs* (`arXiv:2602.02166`).

Given integers `a ≥ 1` and `k ≥ 0`, when `n → ∞`, `m / n → ∞`, `m = O(n log n)`,
`\liminf_n \alpha_n > 0`, `\liminf_n \mathbf{E}[X_{n,i_*}(a)] > 0`,
`\mathbf{E}[X_{n,i_*}(t)] = 0` for `1 ≤ t < a`, and
`\limsup_n \mathbf{E}[X_{n,i_*}^{(k+1)a+1}] < ∞`, we establish:

1. **Subcritical `(k * a + 1)`-vertex-connectivity**: when `\lambda_n(k) → +∞`,
   `\mathbf{P}\{G_{[n, m]} \text{ is } (ka + 1)\text{-vertex-connected}\} → 0`.
2. **Supercritical `((k + 1) * a)`-vertex-connectivity**: when `\lambda_n(k) → -∞`,
   `\mathbf{P}\{G_{[n, m]} \text{ is } (k + 1)a\text{-vertex-connected}\} → 1`.
3. **Minimal degree in the intermediate window**: when
   `\ln n + k \ln(m/n) \prec \kappa (m/n) \prec \ln n + (k + 1) \ln(m/n)`,
   `\mathbf{P}\{\delta(G_{[n, m]}) = (k + 1)a\} → 1`.

We also construct an intended-domain family of unions of random scattered `(a + 1)`-cliques for
every `a ≥ 1` and `k ≥ 0` that jointly satisfies all standing hypotheses of `Theorem \ref{T1}` and
`Theorem \ref{T2}` together with the intermediate window condition, witnessing sharp
`((k + 1) * a)`-vertex-connectivity under standard Lean axioms.

## Main declarations

* `theorem2_not_vertexConnected_of_tendsto_atTop`: subcritical `(k * a + 1)`-connectivity tends to
  `0` when `λ_N(k) → +∞`.
* `theorem2_vertexConnected_of_tendsto_atBot_eventually`,
  `theorem2_vertexConnected_of_tendsto_atBot`: supercritical `((k + 1) * a)`-connectivity tends to
  `1` when `λ_N(k) → -∞` (under eventual or global vanishing of `kappaDegVal` below `a`).
* `theorem2_minDeg_of_window_eventually`, `theorem2_minDeg_of_window`: minimal degree equals
  `(k + 1) * a` with high probability in the `(k, k + 1)` window.
* `theorem2_eventually`, `theorem2`: full combined statement of the vertex-connectivity threshold.
* `exists_intended_model_satisfying_theorem2`: intended-domain joint non-vacuity witness for every
  `a ≥ 1` and `k ≥ 0`.

## Source correspondence

Source file: `connect_general_2026-02-11.tex`

* Section 1 (`Theorem \ref{T2}`, `\ref{2026-01-20+1}`, `\ref{2025-08-25+r}`, `\ref{2026-01-21}`,
  `\ref{degree}`) and Section 2.3 (lines 1683–1791): `theorem2`, `theorem2_eventually`,
  `theorem2_not_vertexConnected_of_tendsto_atTop`,
  `theorem2_vertexConnected_of_tendsto_atBot`, `theorem2_minDeg_of_window`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Asymptotics BigOperators Finset Topology

namespace Papers.arxiv_2602_02166

/-! ### 1. Deterministic Connectivity and Asymptotic Helpers -/

section Helpers

private lemma isLittleO_log_sq_of_isBigO_log {n m : ℕ → ℕ}
    (hn : Tendsto n atTop atTop)
    (hmO : (fun N ↦ (m N : ℝ)) =O[atTop] (fun N ↦ (n N : ℝ) * Real.log (n N))) :
    (fun N ↦ (m N : ℝ)) =o[atTop] (fun N ↦ (n N : ℝ) * Real.log (n N) ^ 2) := by
  obtain ⟨C, hC_pos, hCm⟩ := Asymptotics.isBigO_iff'.mp hmO
  have hlog : Tendsto (fun N ↦ Real.log (n N)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hn)
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [hCm, hn.eventually_ge_atTop 2, hlog.eventually_ge_atTop (C / ε)] with
    N hN hn2 hlogN
  have hn_pos : (0 : ℝ) < (n N : ℝ) := by exact_mod_cast (by omega : 0 < n N)
  have hlog_pos : 0 < Real.log (n N) := Real.log_pos (by exact_mod_cast (by omega : 1 < n N))
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (mul_nonneg hn_pos.le hlog_pos.le)] at hN
  have hC_le : C ≤ ε * Real.log (n N) := by linarith [(div_le_iff₀ hε).mp hlogN]
  calc ‖(m N : ℝ)‖
      = (m N : ℝ) := Real.norm_of_nonneg (Nat.cast_nonneg _)
    _ ≤ C * ((n N : ℝ) * Real.log (n N)) := hN
    _ ≤ (ε * Real.log (n N)) * ((n N : ℝ) * Real.log (n N)) :=
        mul_le_mul_of_nonneg_right hC_le (mul_nonneg hn_pos.le hlog_pos.le)
    _ = ε * ((n N : ℝ) * Real.log (n N) ^ 2) := by ring
    _ = ε * ‖(n N : ℝ) * Real.log (n N) ^ 2‖ := by
        rw [Real.norm_of_nonneg (mul_nonneg hn_pos.le (sq_nonneg _))]

private lemma aemeasurable_of_symm {n m : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)}
    {G : ∀ N, Fin (m N) → Ω N → SimpleGraph (Fin (n N))}
    (hSymm : ∀ N (i : Fin (m N)) (π : Equiv.Perm (Fin (n N))),
      IdentDistrib (fun ω ↦ (G N i ω).comap π) (G N i) (P N) (P N)) :
    ∀ N i, AEMeasurable (G N i) (P N) :=
  fun N i ↦ (hSymm N i (Equiv.refl _)).aemeasurable_snd

private lemma secondMomentVal_bdd_of_momentVal_bdd {n m : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {G : ∀ N, Fin (m N) → Ω N → SimpleGraph (Fin (n N))}
    (hG : ∀ N i, AEMeasurable (G N i) (P N)) {p : ℕ} (hp : 2 ≤ p)
    (hmom : IsBoundedUnder (· ≤ ·) atTop (fun N ↦ momentVal (n N) (m N) (P N) (G N) p)) :
    IsBoundedUnder (· ≤ ·) atTop (fun N ↦ secondMomentVal (n N) (m N) (P N) (G N)) := by
  obtain ⟨C, hC⟩ := hmom
  refine ⟨C, eventually_map.mpr ?_⟩
  filter_upwards [eventually_map.mp hC] with N hN
  exact (secondMomentVal_le_momentVal (hG N) hp).trans hN

private lemma secondMomentVal_bdd_of_symm {n m : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {G : ∀ N, Fin (m N) → Ω N → SimpleGraph (Fin (n N))} {a k : ℕ} (ha : 1 ≤ a)
    (hSymm : ∀ N (i : Fin (m N)) (π : Equiv.Perm (Fin (n N))),
      IdentDistrib (fun ω ↦ (G N i ω).comap π) (G N i) (P N) (P N))
    (hmom : IsBoundedUnder (· ≤ ·) atTop
      (fun N ↦ momentVal (n N) (m N) (P N) (G N) ((k + 1) * a + 1))) :
    IsBoundedUnder (· ≤ ·) atTop (fun N ↦ secondMomentVal (n N) (m N) (P N) (G N)) :=
  secondMomentVal_bdd_of_momentVal_bdd (aemeasurable_of_symm hSymm)
    (Nat.succ_le_succ (Nat.mul_pos (Nat.succ_pos k) ha)) hmom

private lemma nullMeasurableSet_unionGraph_pred {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {G : Fin m → Ω → SimpleGraph (Fin n)} (hG : ∀ i, AEMeasurable (G i) P)
    (Q : SimpleGraph (Fin n) → Prop) :
    NullMeasurableSet {ω | Q (unionGraph (G · ω))} P :=
  (aemeasurable_unionGraph hG).nullMeasurableSet_preimage
    (measurableSet_of_simpleGraph {H : SimpleGraph (Fin n) | Q H})

private lemma measureReal_biUnion_finset_le {α Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (s : Finset α) (E : α → Set Ω) :
    P.real (⋃ x ∈ s, E x) ≤ ∑ x ∈ s, P.real (E x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (measureReal_union_le _ _).trans (add_le_add le_rfl ih)

private lemma tendsto_finset_sum_zero {α : Type*} (s : Finset α) (f : α → ℕ → ℝ)
    (hf : ∀ x ∈ s, Tendsto (f x) atTop (𝓝 0)) :
    Tendsto (fun N ↦ ∑ x ∈ s, f x N) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    simpa only [add_zero] using (hf a (Finset.mem_insert_self a s)).add
      (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))

/-- If `w : Fin n` has `vertDeg H w ≤ r` and `r + 2 ≤ n`, removing `H.neighborFinset w` leaves `w`
isolated from another surviving vertex, so `H` is not `(r + 1)`-vertex-connected. -/
private lemma not_isVertexConnected_of_vertDeg_le {n r : ℕ} {H : SimpleGraph (Fin n)}
    {w : Fin n} (hdeg : vertDeg H w ≤ r) (hn : r + 2 ≤ n) :
    ¬ H.IsVertexConnected ((r + 1 : ℕ) : ℕ∞) := by
  classical
  intro hconn
  let S : Finset (Fin n) := H.neighborFinset w
  have hScard : S.card ≤ r := by
    rwa [SimpleGraph.card_neighborFinset_eq_degree, ← vertDeg_eq_degree]
  have hlt : (insert w S).card < (Finset.univ : Finset (Fin n)).card := by
    have hins : (insert w S).card ≤ S.card + 1 := Finset.card_insert_le w S
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨z, -, hz_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hzw : z ≠ w := fun h ↦ hz_not (by simp [h])
  have hzS : z ∉ (S : Set (Fin n)) := fun h ↦ hz_not (Finset.mem_insert_of_mem h)
  have hwS : w ∉ (S : Set (Fin n)) := by simp [S]
  have hencard : (S : Set (Fin n)).encard < ((r + 1 : ℕ) : ℕ∞) := by
    rw [Set.encard_coe_eq_coe_finsetCard]
    exact_mod_cast Nat.lt_succ_of_le hScard
  have hpre := (SimpleGraph.isVertexConnected_iff.mp hconn).2 hencard
  obtain ⟨p⟩ := hpre ⟨w, hwS⟩ ⟨z, hzS⟩
  cases p with
  | nil =>
    exact hzw rfl
  | @cons _ u _ hadj _ =>
    exact u.2 (by simpa [S, SimpleGraph.mem_neighborFinset] using hadj)

/-- On `Fin n` with `2 ≤ n`, any connected simple graph is `1`-vertex-connected. -/
private lemma isVertexConnected_one_of_connected {n : ℕ} (hn : 2 ≤ n)
    {H : SimpleGraph (Fin n)} (hconn : H.Connected) :
    H.IsVertexConnected (1 : ℕ∞) := by
  classical
  rw [SimpleGraph.isVertexConnected_iff]
  refine ⟨?_, fun s hs ↦ ?_⟩
  · rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    exact_mod_cast hn
  · let S : Finset (Fin n) := (Set.toFinite s).toFinset
    have hScard : S.card = 0 := by
      have hSc : (S : Set (Fin n)).encard = s.encard := by simp [S]
      rw [← hSc, Set.encard_coe_eq_coe_finsetCard] at hs
      exact Nat.lt_one_iff.mp (by exact_mod_cast hs)
    have hs_empty : s = ∅ := by
      have hSe : S = ∅ := Finset.card_eq_zero.mp hScard
      ext x
      rw [← (Set.toFinite s).mem_toFinset]
      change x ∈ S ↔ x ∈ (∅ : Set (Fin n))
      simp [hSe]
    rw [hs_empty, Set.compl_empty]
    let e : H.induce (Set.univ : Set (Fin n)) ≃g H :=
      { toFun := Subtype.val,
        invFun := fun x ↦ ⟨x, trivial⟩,
        left_inv := fun _ ↦ rfl,
        right_inv := fun _ ↦ rfl,
        map_rel_iff' := Iff.rfl }
    exact (e.symm.connected_iff.mp hconn).preconnected

private lemma tendsto_lambdaVal_atBot_of_le {n m : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)}
    {G : ∀ N, Fin (m N) → Ω N → SimpleGraph (Fin (n N))}
    (hm_div : Tendsto (fun N ↦ (m N : ℝ) / n N) atTop atTop)
    {r k : ℕ} (hrk : r ≤ k)
    (hlam : Tendsto (fun N ↦ lambdaVal (n N) (m N) (P N) (G N) k) atTop atBot) :
    Tendsto (fun N ↦ lambdaVal (n N) (m N) (P N) (G N) r) atTop atBot := by
  refine Filter.tendsto_atBot_mono' atTop ?_ hlam
  filter_upwards [hm_div.eventually_ge_atTop 1] with N hmn
  have hlog_nn : 0 ≤ Real.log ((m N : ℝ) / n N) := Real.log_nonneg hmn
  have hrkR : (r : ℝ) ≤ (k : ℝ) := by exact_mod_cast hrk
  rw [lambdaVal_def, lambdaVal_def]
  nlinarith

private lemma tendsto_lambdaVal_atTop_of_le {n m : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)}
    {G : ∀ N, Fin (m N) → Ω N → SimpleGraph (Fin (n N))}
    (hm_div : Tendsto (fun N ↦ (m N : ℝ) / n N) atTop atTop)
    {k r : ℕ} (hkr : k ≤ r)
    (hlam : Tendsto (fun N ↦ lambdaVal (n N) (m N) (P N) (G N) k) atTop atTop) :
    Tendsto (fun N ↦ lambdaVal (n N) (m N) (P N) (G N) r) atTop atTop := by
  refine Filter.tendsto_atTop_mono' atTop ?_ hlam
  filter_upwards [hm_div.eventually_ge_atTop 1] with N hmn
  have hlog_nn : 0 ≤ Real.log ((m N : ℝ) / n N) := Real.log_nonneg hmn
  have hkrR : (k : ℝ) ≤ (r : ℝ) := by exact_mod_cast hkr
  rw [lambdaVal_def, lambdaVal_def]
  nlinarith

private lemma probReal_exists_bad_vertDeg_eq_zero {n m a : ℕ} (hm : 1 ≤ m)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Fin m → Ω → SimpleGraph (Fin n)} (hG : ∀ i, AEMeasurable (G i) P)
    (hκ_zero : ∀ t, 1 ≤ t → t < a → kappaDegVal n m P G t = 0) :
    P.real {ω | ¬ ∀ i v, 0 < vertDeg (G i ω) v → a ≤ vertDeg (G i ω) v} = 0 := by
  let Bad : Set Ω := {ω | ¬ ∀ i v, 0 < vertDeg (G i ω) v → a ≤ vertDeg (G i ω) v}
  have hsub : Bad ⊆ ⋃ t ∈ Finset.Ico 1 a, ⋃ i ∈ (Finset.univ : Finset (Fin m)),
      {ω | 1 ≤ degCount (G i ω) t} := by
    intro ω hω
    dsimp only [Bad] at hω; rw [Set.mem_ofPred_eq] at hω; push Not at hω
    obtain ⟨i, v, hpos, hlt⟩ := hω
    refine Set.mem_iUnion₂.mpr ⟨vertDeg (G i ω) v, Finset.mem_Ico.mpr ⟨hpos, hlt⟩,
      Set.mem_iUnion₂.mpr ⟨i, Finset.mem_univ _, ?_⟩⟩
    rw [Set.mem_ofPred_eq, degCount_def, Finset.one_le_card]
    exact ⟨v, mem_degVerts.mpr rfl⟩
  have hzero : ∀ t ∈ Finset.Ico 1 a, ∀ i : Fin m,
      P.real {ω | 1 ≤ degCount (G i ω) t} = 0 := fun t ht i ↦ by
    obtain ⟨ht1, hta⟩ := Finset.mem_Ico.mp ht
    have hκ0 := hκ_zero t ht1 hta
    rw [kappaDegVal_def] at hκ0
    have hm_pos : (0 : ℝ) < (m : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast (by omega : 0 < m))
    have hsum0 : ∑ j : Fin m, ∫ ω, (degCount (G j ω) t : ℝ) ∂P = 0 :=
      (mul_eq_zero.mp hκ0).resolve_left hm_pos.ne'
    have hint0 : ∫ ω, (degCount (G i ω) t : ℝ) ∂P = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ integral_nonneg fun _ ↦
        Nat.cast_nonneg _).mp hsum0 i (Finset.mem_univ i)
    have hle := probReal_ge_one_le_integral_nat
      (integrable_of_aemeasurable_simpleGraph (hG i) fun H ↦ (degCount H t : ℝ))
      (nullMeasurableSet_pi_simpleGraph hG fun g ↦ 1 ≤ degCount (g i) t)
    rw [hint0] at hle
    exact le_antisymm hle measureReal_nonneg
  refine le_antisymm ?_ measureReal_nonneg
  calc P.real Bad
      ≤ P.real (⋃ t ∈ Finset.Ico 1 a, ⋃ i ∈ (Finset.univ : Finset (Fin m)),
          {ω | 1 ≤ degCount (G i ω) t}) := measureReal_mono hsub (measure_ne_top P _)
    _ ≤ ∑ t ∈ Finset.Ico 1 a, P.real (⋃ i ∈ (Finset.univ : Finset (Fin m)),
          {ω | 1 ≤ degCount (G i ω) t}) := measureReal_biUnion_finset_le P _ _
    _ ≤ ∑ t ∈ Finset.Ico 1 a, ∑ i ∈ (Finset.univ : Finset (Fin m)),
          P.real {ω | 1 ≤ degCount (G i ω) t} :=
        Finset.sum_le_sum fun _ _ ↦ measureReal_biUnion_finset_le P _ _
    _ = 0 := Finset.sum_eq_zero fun t ht ↦ Finset.sum_eq_zero fun i _ ↦ hzero t ht i

end Helpers

/-! ### 2. Subcritical, Supercritical, and Window Thresholds -/

section VertexConnectivityThreshold

/-- **Subcritical `(k * a + 1)`-vertex-connectivity**: when `λ_N(k) → +∞` (with `1 ≤ a`,
`n → ∞`, `m / n → ∞`, `m = O(n log n)`, `0 < liminf κ_a`, and bounded `((k + 1) * a + 1)`-th
moments), `P_N{G_{[n, m]} is (k * a + 1)-vertex-connected} → 0`. -/
theorem theorem2_not_vertexConnected_of_tendsto_atTop {n m : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {G : ∀ N, Fin (m N) → Ω N → SimpleGraph (Fin (n N))}
    {a k : ℕ} (ha : 1 ≤ a)
    (hn : Tendsto n atTop atTop)
    (hm_div : Tendsto (fun N ↦ (m N : ℝ) / n N) atTop atTop)
    (hmO : (fun N ↦ (m N : ℝ)) =O[atTop] (fun N ↦ (n N : ℝ) * Real.log (n N)))
    (hIndep : ∀ N, iIndepFun (G N) (P N))
    (hSymm : ∀ N (i : Fin (m N)) (π : Equiv.Perm (Fin (n N))),
      IdentDistrib (fun ω ↦ (G N i ω).comap π) (G N i) (P N) (P N))
    (hκa : 0 < Filter.liminf (fun N ↦ kappaDegVal (n N) (m N) (P N) (G N) a) atTop)
    (hmom : IsBoundedUnder (· ≤ ·) atTop
      (fun N ↦ momentVal (n N) (m N) (P N) (G N) ((k + 1) * a + 1)))
    (hlam : Tendsto (fun N ↦ lambdaVal (n N) (m N) (P N) (G N) k) atTop atTop) :
    Tendsto (fun N ↦ (P N).real {ω |
      (unionGraph (G N · ω)).IsVertexConnected ((k * a + 1 : ℕ) : ℕ∞)}) atTop (𝓝 0) := by
  have hL1 := lemmaL1 ha hn (isLittleO_log_sq_of_isBigO_log hn hmO) hm_div hIndep hSymm
    (secondMomentVal_bdd_of_symm ha hSymm hmom) hκa k
  have hstar1 : Tendsto (fun N ↦ (P N).real {ω | 1 ≤ NStarCount (G N · ω) a k}) atTop (𝓝 1) :=
    (hL1.2.2.2 hlam).2.2.2
  have hstar0 : Tendsto (fun N ↦ (P N).real {ω | NStarCount (G N · ω) a k = 0}) atTop (𝓝 0) := by
    have heq (N : ℕ) : (P N).real {ω | NStarCount (G N · ω) a k = 0} =
        1 - (P N).real {ω | 1 ≤ NStarCount (G N · ω) a k} := by
      have hnull := nullMeasurableSet_pi_simpleGraph (aemeasurable_of_symm hSymm N)
        (fun g ↦ 1 ≤ NStarCount g a k)
      rw [show {ω | NStarCount (G N · ω) a k = 0} = {ω | 1 ≤ NStarCount (G N · ω) a k}ᶜ by
          ext ω; simp,
        measureReal_compl₀ hnull, probReal_univ]
    simp_rw [heq]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hstar1
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hstar0
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [hn.eventually_ge_atTop 2] with N hn2
    refine measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top (P N) _)
    rw [Set.mem_ofPred_eq] at hω ⊢
    by_contra hpos
    have hN0 : 1 ≤ NCount (G N · ω) 0 := by
      rw [← NStarCount_zero_eq_NCount (G N · ω) ha]
      omega
    rw [NCount_def, Finset.one_le_card] at hN0
    obtain ⟨w, hw⟩ := hN0
    have hact0 : activeCommCount (G N · ω) w = 0 := (Finset.mem_filter.mp hw).2
    have hdeg0 : vertDeg (unionGraph (G N · ω)) w ≤ 0 * a := by
      have hz : vertDeg (unionGraph (G N · ω)) w = 0 := by
        rw [vertDeg_eq_zero_iff]
        intro u hadj
        rw [unionGraph_adj] at hadj
        obtain ⟨i, hi⟩ := hadj
        have hpos_i : 0 < vertDeg (G N i ω) w := vertDeg_pos_iff.mpr ⟨u, hi⟩
        have hact_pos : 0 < activeCommCount (G N · ω) w := by
          rw [activeCommCount_def, Finset.card_pos]
          exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos_i⟩⟩
        omega
      simp [hz]
    exact not_isVertexConnected_of_vertDeg_le hdeg0 (by simpa using hn2) hω
  · have hNp0 : Tendsto (fun N ↦ (P N).real {ω | 1 ≤ NPrimeCount (G N · ω) k}) atTop (𝓝 0) :=
      hL1.2.1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [add_zero] using hstar0.add hNp0)
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [hn.eventually_ge_atTop (k * a + 2)] with N hn_ge
    have hsub : {ω | (unionGraph (G N · ω)).IsVertexConnected ((k * a + 1 : ℕ) : ℕ∞)} ⊆
        {ω | NStarCount (G N · ω) a k = 0} ∪ {ω | 1 ≤ NPrimeCount (G N · ω) k} := by
      intro ω hω
      rw [Set.mem_ofPred_eq] at hω
      by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le, Nat.lt_one_iff] at hnot
      obtain ⟨hstar_ne, hNp_eq⟩ := hnot
      have hstar_pos : 0 < NStarCount (G N · ω) a k := Nat.pos_of_ne_zero hstar_ne
      rw [NStarCount_def, Finset.card_pos] at hstar_pos
      obtain ⟨w, hw⟩ := hstar_pos
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      have hdeg : vertDeg (unionGraph (G N · ω)) w = k * a :=
        vertDeg_unionGraph_eq_of_isBlossom ha hw.2 hw.1 hNp_eq
      exact not_isVertexConnected_of_vertDeg_le hdeg.le hn_ge hω
    exact (measureReal_mono hsub (measure_ne_top (P N) _)).trans (measureReal_union_le _ _)

/-- In the supercritical regime `λ_N(k) → -∞`, the minimal degree of `G_{[n, m]}` is at least
`(k + 1) * a` with probability tending to `1`. -/
private lemma tendsto_probReal_le_minDeg_of_lambda_atBot {n m : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {G : ∀ N, Fin (m N) → Ω N → SimpleGraph (Fin (n N))}
    {a k : ℕ} (ha : 1 ≤ a)
    (hn : Tendsto n atTop atTop)
    (hm_div : Tendsto (fun N ↦ (m N : ℝ) / n N) atTop atTop)
    (hmO : (fun N ↦ (m N : ℝ)) =O[atTop] (fun N ↦ (n N : ℝ) * Real.log (n N)))
    (hIndep : ∀ N, iIndepFun (G N) (P N))
    (hSymm : ∀ N (i : Fin (m N)) (π : Equiv.Perm (Fin (n N))),
      IdentDistrib (fun ω ↦ (G N i ω).comap π) (G N i) (P N) (P N))
    (hκa : 0 < Filter.liminf (fun N ↦ kappaDegVal (n N) (m N) (P N) (G N) a) atTop)
    (hκ_zero : ∀ᶠ N in atTop, ∀ t, 1 ≤ t → t < a → kappaDegVal (n N) (m N) (P N) (G N) t = 0)
    (hmom : IsBoundedUnder (· ≤ ·) atTop
      (fun N ↦ momentVal (n N) (m N) (P N) (G N) ((k + 1) * a + 1)))
    (hlam : Tendsto (fun N ↦ lambdaVal (n N) (m N) (P N) (G N) k) atTop atBot) :
    Tendsto (fun N ↦ (P N).real {ω | (k + 1) * a ≤ minDeg (unionGraph (G N · ω))})
      atTop (𝓝 1) := by
  have hG := aemeasurable_of_symm hSymm
  have hL1 := lemmaL1 ha hn (isLittleO_log_sq_of_isBigO_log hn hmO) hm_div hIndep hSymm
    (secondMomentVal_bdd_of_symm ha hSymm hmom) hκa
  have hN_zero : ∀ r < k + 1,
      Tendsto (fun N ↦ (P N).real {ω | 1 ≤ NCount (G N · ω) r}) atTop (𝓝 0) := fun r hr ↦
    ((hL1 r).2.2.1 (tendsto_lambdaVal_atBot_of_le hm_div (Nat.lt_succ_iff.mp hr) hlam)).2.2.1
  have hN_all : Tendsto (fun N ↦ (P N).real
      (⋃ r ∈ Finset.range (k + 1), {ω | 1 ≤ NCount (G N · ω) r})) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_finset_sum_zero (Finset.range (k + 1)) _ fun r hr ↦
        hN_zero r (Finset.mem_range.mp hr))
      (Eventually.of_forall fun _ ↦ measureReal_nonneg)
      (Eventually.of_forall fun N ↦ measureReal_biUnion_finset_le (P N) _ _)
  have hNp_all : Tendsto (fun N ↦ (P N).real
      (⋃ r ∈ Finset.Icc (k + 1) (2 * (k + 1)), {ω | 1 ≤ NPrimeCount (G N · ω) r})) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_finset_sum_zero (Finset.Icc (k + 1) (2 * (k + 1))) _ fun r _ ↦ (hL1 r).2.1)
      (Eventually.of_forall fun _ ↦ measureReal_nonneg)
      (Eventually.of_forall fun N ↦ measureReal_biUnion_finset_le (P N) _ _)
  have hA_zero : Tendsto (fun N ↦ (P N).real {ω | HasCommonPairGeThree (G N · ω)}) atTop (𝓝 0) :=
    (hL1 0).1
  have hbad_sum : Tendsto (fun N ↦
      (P N).real (⋃ r ∈ Finset.range (k + 1), {ω | 1 ≤ NCount (G N · ω) r}) +
      ((P N).real (⋃ r ∈ Finset.Icc (k + 1) (2 * (k + 1)), {ω | 1 ≤ NPrimeCount (G N · ω) r}) +
      (P N).real {ω | HasCommonPairGeThree (G N · ω)})) atTop (𝓝 0) := by
    have h23 := hNp_all.add hA_zero
    rw [add_zero] at h23
    have h123 := hN_all.add h23
    rwa [add_zero] at h123
  have hlt_zero : Tendsto (fun N ↦
      (P N).real {ω | ¬ (k + 1) * a ≤ minDeg (unionGraph (G N · ω))}) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbad_sum
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [hn.eventually_ge_atTop 1, hm_div.eventually_gt_atTop 0, hκ_zero] with
      N hNn hmn hκ0
    have hm1 : 1 ≤ m N := by
      by_contra hlt
      have hm0 : m N = 0 := by omega
      simp [hm0] at hmn
    have hbad_deg : (P N).real
        {ω | ¬ ∀ i v, 0 < vertDeg (G N i ω) v → a ≤ vertDeg (G N i ω) v} = 0 :=
      probReal_exists_bad_vertDeg_eq_zero hm1 (hG N) hκ0
    have hsub : {ω | ¬ (k + 1) * a ≤ minDeg (unionGraph (G N · ω))} ⊆
        (⋃ r ∈ Finset.range (k + 1), {ω | 1 ≤ NCount (G N · ω) r}) ∪
        ((⋃ r ∈ Finset.Icc (k + 1) (2 * (k + 1)), {ω | 1 ≤ NPrimeCount (G N · ω) r}) ∪
        ({ω | HasCommonPairGeThree (G N · ω)} ∪
          {ω | ¬ ∀ i v, 0 < vertDeg (G N i ω) v → a ≤ vertDeg (G N i ω) v})) := by
      intro ω hnot_le
      rw [Set.mem_ofPred_eq] at hnot_le
      by_contra hgood
      simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_range, Finset.mem_Icc,
        Set.mem_ofPred_eq, not_or, not_exists, not_le, not_not, Nat.lt_one_iff] at hgood
      rcases hgood with ⟨hN0, hNp0, hA0, hmin0⟩
      exact hnot_le (le_minDeg_of_blossom_and_minDeg hNn hN0
        (fun r hr1 hr2 ↦ hNp0 r ⟨hr1, hr2⟩) hA0 hmin0)
    calc (P N).real {ω | ¬ (k + 1) * a ≤ minDeg (unionGraph (G N · ω))}
        ≤ (P N).real _ := measureReal_mono hsub (measure_ne_top (P N) _)
      _ ≤ (P N).real (⋃ r ∈ Finset.range (k + 1), {ω | 1 ≤ NCount (G N · ω) r}) +
            ((P N).real (⋃ r ∈ Finset.Icc (k + 1) (2 * (k + 1)),
                {ω | 1 ≤ NPrimeCount (G N · ω) r}) +
              ((P N).real {ω | HasCommonPairGeThree (G N · ω)} +
                (P N).real {ω | ¬ ∀ i v, 0 < vertDeg (G N i ω) v → a ≤ vertDeg (G N i ω) v})) :=
          (measureReal_union_le _ _).trans (add_le_add le_rfl ((measureReal_union_le _ _).trans
            (add_le_add le_rfl (measureReal_union_le _ _))))
      _ = _ := by rw [hbad_deg, add_zero]
  have heq (N : ℕ) : (P N).real {ω | (k + 1) * a ≤ minDeg (unionGraph (G N · ω))} =
      1 - (P N).real {ω | ¬ (k + 1) * a ≤ minDeg (unionGraph (G N · ω))} := by
    have hnull := nullMeasurableSet_unionGraph_pred (hG N) (fun H ↦ ¬ (k + 1) * a ≤ minDeg H)
    rw [show {ω | (k + 1) * a ≤ minDeg (unionGraph (G N · ω))} =
        {ω | ¬ (k + 1) * a ≤ minDeg (unionGraph (G N · ω))}ᶜ by ext ω; simp,
      measureReal_compl₀ hnull, probReal_univ]
  simp_rw [heq]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hlt_zero

/-- **Supercritical `((k + 1) * a)`-vertex-connectivity** (under eventual degree vanishing below
`a`): when `λ_N(k) → -∞` (with `1 ≤ a`, `n → ∞`, `m / n → ∞`, `m = O(n log n)`, `0 < liminf α_N`,
`0 < liminf κ_a`, eventual `κ_t = 0` for `1 ≤ t < a`, and bounded `((k + 1) * a + 1)`-th moments),
`P_N{G_{[n, m]} is ((k + 1) * a)-vertex-connected} → 1`. -/
theorem theorem2_vertexConnected_of_tendsto_atBot_eventually {n m : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {G : ∀ N, Fin (m N) → Ω N → SimpleGraph (Fin (n N))}
    {a k : ℕ} (ha : 1 ≤ a)
    (hn : Tendsto n atTop atTop)
    (hm_div : Tendsto (fun N ↦ (m N : ℝ) / n N) atTop atTop)
    (hmO : (fun N ↦ (m N : ℝ)) =O[atTop] (fun N ↦ (n N : ℝ) * Real.log (n N)))
    (hIndep : ∀ N, iIndepFun (G N) (P N))
    (hSymm : ∀ N (i : Fin (m N)) (π : Equiv.Perm (Fin (n N))),
      IdentDistrib (fun ω ↦ (G N i ω).comap π) (G N i) (P N) (P N))
    (hα : 0 < Filter.liminf (fun N ↦ alphaVal (n N) (m N) (P N) (G N)) atTop)
    (hκa : 0 < Filter.liminf (fun N ↦ kappaDegVal (n N) (m N) (P N) (G N) a) atTop)
    (hκ_zero : ∀ᶠ N in atTop, ∀ t, 1 ≤ t → t < a → kappaDegVal (n N) (m N) (P N) (G N) t = 0)
    (hmom : IsBoundedUnder (· ≤ ·) atTop
      (fun N ↦ momentVal (n N) (m N) (P N) (G N) ((k + 1) * a + 1)))
    (hlam : Tendsto (fun N ↦ lambdaVal (n N) (m N) (P N) (G N) k) atTop atBot) :
    Tendsto (fun N ↦ (P N).real {ω |
      (unionGraph (G N · ω)).IsVertexConnected (((k + 1) * a : ℕ) : ℕ∞)}) atTop (𝓝 1) := by
  have hG := aemeasurable_of_symm hSymm
  have hlam0 : Tendsto (fun N ↦ lambdaVal (n N) (m N) (P N) (G N) 0) atTop atBot :=
    tendsto_lambdaVal_atBot_of_le hm_div (Nat.zero_le k) hlam
  have hUI : UniformlyIntegrableXLogX n m P G :=
    uniformlyIntegrableXLogX_of_momentVal_bdd hG
      (Nat.succ_le_succ (Nat.mul_pos (Nat.succ_pos k) ha)) hmom
  have hConn1 := theorem1_tendsto_one_of_tendsto_atBot hn hm_div hmO hIndep hSymm hUI hα hlam0
  have hDisc0 : Tendsto (fun N ↦ (P N).real {ω | ¬ (unionGraph (G N · ω)).Connected})
      atTop (𝓝 0) := by
    have heq (N : ℕ) : (P N).real {ω | ¬ (unionGraph (G N · ω)).Connected} =
        1 - (P N).real {ω | (unionGraph (G N · ω)).Connected} := by
      have hnull := nullMeasurableSet_unionGraph_pred (hG N) (fun H ↦ H.Connected)
      rw [show {ω | ¬ (unionGraph (G N · ω)).Connected} =
          {ω | (unionGraph (G N · ω)).Connected}ᶜ by ext ω; simp,
        measureReal_compl₀ hnull, probReal_univ]
    simp_rw [heq]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hConn1
  have hMin1 := tendsto_probReal_le_minDeg_of_lambda_atBot ha hn hm_div hmO hIndep hSymm hκa
    hκ_zero hmom hlam
  have hMin0 : Tendsto (fun N ↦
      (P N).real {ω | ¬ (k + 1) * a ≤ minDeg (unionGraph (G N · ω))}) atTop (𝓝 0) := by
    have heq (N : ℕ) : (P N).real {ω | ¬ (k + 1) * a ≤ minDeg (unionGraph (G N · ω))} =
        1 - (P N).real {ω | (k + 1) * a ≤ minDeg (unionGraph (G N · ω))} := by
      have hnull := nullMeasurableSet_unionGraph_pred (hG N) (fun H ↦ (k + 1) * a ≤ minDeg H)
      rw [show {ω | ¬ (k + 1) * a ≤ minDeg (unionGraph (G N · ω))} =
          {ω | (k + 1) * a ≤ minDeg (unionGraph (G N · ω))}ᶜ by ext ω; simp,
        measureReal_compl₀ hnull, probReal_univ]
    simp_rw [heq]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hMin1
  have hNotConn0 : Tendsto (fun N ↦ (P N).real {ω |
      ¬ (unionGraph (G N · ω)).IsVertexConnected (((k + 1) * a : ℕ) : ℕ∞)}) atTop (𝓝 0) := by
    rcases lt_or_ge ((k + 1) * a) 2 with hlt2 | hge2
    · have hka1 : (k + 1) * a = 1 := by
        have hpos : 1 ≤ (k + 1) * a := Nat.mul_pos (Nat.succ_pos k) ha
        omega
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hDisc0
        (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
      filter_upwards [hn.eventually_ge_atTop 2] with N hn2
      refine measureReal_mono (fun ω hnot hconn ↦ hnot ?_) (measure_ne_top (P N) _)
      rw [hka1, Nat.cast_one]
      exact isVertexConnected_one_of_connected hn2 hconn
    · let s_max : ℕ := (k + 1) * a - 1
      have hs1 : 1 ≤ s_max := by omega
      have hmom_s : IsBoundedUnder (· ≤ ·) atTop
          (fun N ↦ momentVal (n N) (m N) (P N) (G N) (s_max + 2)) := by
        simpa [show s_max + 2 = (k + 1) * a + 1 by omega] using hmom
      have hCut0 := lemmaL2_2_of_isBigO hs1 hn hm_div hmO hIndep hSymm hα hmom_s hlam0
      have hbad3 : Tendsto (fun N ↦
          (P N).real {ω | ¬ (unionGraph (G N · ω)).Connected} +
          ((P N).real {ω | ¬ (k + 1) * a ≤ minDeg (unionGraph (G N · ω))} +
            (P N).real {ω | HasCutMidComponent (unionGraph (G N · ω)) s_max ∧
              (unionGraph (G N · ω)).Connected ∧
              NoCutIsolated (unionGraph (G N · ω)) s_max})) atTop (𝓝 0) := by
        have h23 := hMin0.add hCut0
        rw [add_zero] at h23
        have h123 := hDisc0.add h23
        rwa [add_zero] at h123
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbad3
        (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
      filter_upwards [hn.eventually_ge_atTop (s_max + 2)] with N hn_ge
      have hsub : {ω | ¬ (unionGraph (G N · ω)).IsVertexConnected (((k + 1) * a : ℕ) : ℕ∞)} ⊆
          {ω | ¬ (unionGraph (G N · ω)).Connected} ∪
          ({ω | ¬ (k + 1) * a ≤ minDeg (unionGraph (G N · ω))} ∪
            {ω | HasCutMidComponent (unionGraph (G N · ω)) s_max ∧
              (unionGraph (G N · ω)).Connected ∧
              NoCutIsolated (unionGraph (G N · ω)) s_max}) := by
        intro ω hnot
        rw [Set.mem_ofPred_eq] at hnot
        by_cases hconn : (unionGraph (G N · ω)).Connected
        · by_cases hdeg : (k + 1) * a ≤ minDeg (unionGraph (G N · ω))
          · right; right
            have hno : NoCutIsolated (unionGraph (G N · ω)) s_max :=
              noCutIsolated_of_le_minDeg (by omega : s_max + 1 ≤ minDeg (unionGraph (G N · ω)))
            have hcast : (((k + 1) * a : ℕ) : ℕ∞) = (s_max : ℕ∞) + 1 := by
              exact_mod_cast (by omega : (k + 1) * a = s_max + 1)
            rw [hcast] at hnot
            exact ⟨(not_isVertexConnected_iff_of_noCutIsolated hno hn_ge).mp hnot, hconn, hno⟩
          · exact Or.inr (Or.inl hdeg)
        · exact Or.inl hconn
      exact (measureReal_mono hsub (measure_ne_top (P N) _)).trans
        ((measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_union_le _ _)))
  have heq (N : ℕ) : (P N).real {ω |
      (unionGraph (G N · ω)).IsVertexConnected (((k + 1) * a : ℕ) : ℕ∞)} =
      1 - (P N).real {ω |
        ¬ (unionGraph (G N · ω)).IsVertexConnected (((k + 1) * a : ℕ) : ℕ∞)} := by
    have hnull := nullMeasurableSet_unionGraph_pred (hG N)
      (fun H ↦ ¬ H.IsVertexConnected (((k + 1) * a : ℕ) : ℕ∞))
    rw [show {ω | (unionGraph (G N · ω)).IsVertexConnected (((k + 1) * a : ℕ) : ℕ∞)} =
        {ω | ¬ (unionGraph (G N · ω)).IsVertexConnected (((k + 1) * a : ℕ) : ℕ∞)}ᶜ by ext ω; simp,
      measureReal_compl₀ hnull, probReal_univ]
  simp_rw [heq]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hNotConn0

/-- **Supercritical `((k + 1) * a)`-vertex-connectivity**: when `λ_N(k) → -∞` (with `1 ≤ a`,
`n → ∞`, `m / n → ∞`, `m = O(n log n)`, `0 < liminf α_N`, `0 < liminf κ_a`, `κ_t = 0` for
`1 ≤ t < a`, and bounded `((k + 1) * a + 1)`-th moments),
`P_N{G_{[n, m]} is ((k + 1) * a)-vertex-connected} → 1`. -/
theorem theorem2_vertexConnected_of_tendsto_atBot {n m : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {G : ∀ N, Fin (m N) → Ω N → SimpleGraph (Fin (n N))}
    {a k : ℕ} (ha : 1 ≤ a)
    (hn : Tendsto n atTop atTop)
    (hm_div : Tendsto (fun N ↦ (m N : ℝ) / n N) atTop atTop)
    (hmO : (fun N ↦ (m N : ℝ)) =O[atTop] (fun N ↦ (n N : ℝ) * Real.log (n N)))
    (hIndep : ∀ N, iIndepFun (G N) (P N))
    (hSymm : ∀ N (i : Fin (m N)) (π : Equiv.Perm (Fin (n N))),
      IdentDistrib (fun ω ↦ (G N i ω).comap π) (G N i) (P N) (P N))
    (hα : 0 < Filter.liminf (fun N ↦ alphaVal (n N) (m N) (P N) (G N)) atTop)
    (hκa : 0 < Filter.liminf (fun N ↦ kappaDegVal (n N) (m N) (P N) (G N) a) atTop)
    (hκ_zero : ∀ N t, 1 ≤ t → t < a → kappaDegVal (n N) (m N) (P N) (G N) t = 0)
    (hmom : IsBoundedUnder (· ≤ ·) atTop
      (fun N ↦ momentVal (n N) (m N) (P N) (G N) ((k + 1) * a + 1)))
    (hlam : Tendsto (fun N ↦ lambdaVal (n N) (m N) (P N) (G N) k) atTop atBot) :
    Tendsto (fun N ↦ (P N).real {ω |
      (unionGraph (G N · ω)).IsVertexConnected (((k + 1) * a : ℕ) : ℕ∞)}) atTop (𝓝 1) :=
  theorem2_vertexConnected_of_tendsto_atBot_eventually ha hn hm_div hmO hIndep hSymm hα hκa
    (Eventually.of_forall hκ_zero) hmom hlam

/-- **Minimal degree in the `(k, k + 1)` window** (under eventual degree vanishing below `a`):
when `ln n + k ln(m/n) ≺ κ (m/n) ≺ ln n + (k + 1) ln(m/n)`,
`P_N{minDeg G_{[n, m]} = (k + 1) * a} → 1`. -/
theorem theorem2_minDeg_of_window_eventually {n m : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {G : ∀ N, Fin (m N) → Ω N → SimpleGraph (Fin (n N))}
    {a k : ℕ} (ha : 1 ≤ a)
    (hn : Tendsto n atTop atTop)
    (hm_div : Tendsto (fun N ↦ (m N : ℝ) / n N) atTop atTop)
    (hmO : (fun N ↦ (m N : ℝ)) =O[atTop] (fun N ↦ (n N : ℝ) * Real.log (n N)))
    (hIndep : ∀ N, iIndepFun (G N) (P N))
    (hSymm : ∀ N (i : Fin (m N)) (π : Equiv.Perm (Fin (n N))),
      IdentDistrib (fun ω ↦ (G N i ω).comap π) (G N i) (P N) (P N))
    (hκa : 0 < Filter.liminf (fun N ↦ kappaDegVal (n N) (m N) (P N) (G N) a) atTop)
    (hκ_zero : ∀ᶠ N in atTop, ∀ t, 1 ≤ t → t < a → kappaDegVal (n N) (m N) (P N) (G N) t = 0)
    (hmom : IsBoundedUnder (· ≤ ·) atTop
      (fun N ↦ momentVal (n N) (m N) (P N) (G N) ((k + 1) * a + 1)))
    (hwin_lower : Tendsto (fun N ↦ kappaVal (n N) (m N) (P N) (G N) * ((m N : ℝ) / n N) -
      (Real.log (n N) + (k : ℝ) * Real.log ((m N : ℝ) / n N))) atTop atTop)
    (hwin_upper : Tendsto (fun N ↦
      (Real.log (n N) + ((k : ℝ) + 1) * Real.log ((m N : ℝ) / n N)) -
        kappaVal (n N) (m N) (P N) (G N) * ((m N : ℝ) / n N)) atTop atTop) :
    Tendsto (fun N ↦ (P N).real {ω | minDeg (unionGraph (G N · ω)) = (k + 1) * a})
      atTop (𝓝 1) := by
  have hm_upper := isLittleO_log_sq_of_isBigO_log hn hmO
  have hX2 := secondMomentVal_bdd_of_symm ha hSymm hmom
  have hlam_k : Tendsto (fun N ↦ lambdaVal (n N) (m N) (P N) (G N) k) atTop atBot := by
    have hneg : Tendsto (fun N ↦ -(kappaVal (n N) (m N) (P N) (G N) * ((m N : ℝ) / n N) -
        (Real.log (n N) + (k : ℝ) * Real.log ((m N : ℝ) / n N)))) atTop atBot :=
      tendsto_neg_atTop_atBot.comp hwin_lower
    refine hneg.congr fun N ↦ ?_
    rw [lambdaVal_def]; ring
  have hlam_k1 : Tendsto (fun N ↦ lambdaVal (n N) (m N) (P N) (G N) (k + 1)) atTop atTop := by
    refine hwin_upper.congr fun N ↦ ?_
    rw [lambdaVal_def, Nat.cast_add, Nat.cast_one]; ring
  exact (corollary2_of_lambda ha hn hm_upper hm_div hIndep hSymm hX2 hκa hκ_zero
    (fun r hr ↦ tendsto_lambdaVal_atBot_of_le hm_div (Nat.lt_succ_iff.mp hr) hlam_k)
    (fun r hr ↦ tendsto_lambdaVal_atTop_of_le hm_div hr hlam_k1)).2.2

/-- **Minimal degree in the `(k, k + 1)` window**: when
`ln n + k ln(m/n) ≺ κ (m/n) ≺ ln n + (k + 1) ln(m/n)`,
`P_N{minDeg G_{[n, m]} = (k + 1) * a} → 1`. -/
theorem theorem2_minDeg_of_window {n m : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {G : ∀ N, Fin (m N) → Ω N → SimpleGraph (Fin (n N))}
    {a k : ℕ} (ha : 1 ≤ a)
    (hn : Tendsto n atTop atTop)
    (hm_div : Tendsto (fun N ↦ (m N : ℝ) / n N) atTop atTop)
    (hmO : (fun N ↦ (m N : ℝ)) =O[atTop] (fun N ↦ (n N : ℝ) * Real.log (n N)))
    (hIndep : ∀ N, iIndepFun (G N) (P N))
    (hSymm : ∀ N (i : Fin (m N)) (π : Equiv.Perm (Fin (n N))),
      IdentDistrib (fun ω ↦ (G N i ω).comap π) (G N i) (P N) (P N))
    (hκa : 0 < Filter.liminf (fun N ↦ kappaDegVal (n N) (m N) (P N) (G N) a) atTop)
    (hκ_zero : ∀ N t, 1 ≤ t → t < a → kappaDegVal (n N) (m N) (P N) (G N) t = 0)
    (hmom : IsBoundedUnder (· ≤ ·) atTop
      (fun N ↦ momentVal (n N) (m N) (P N) (G N) ((k + 1) * a + 1)))
    (hwin_lower : Tendsto (fun N ↦ kappaVal (n N) (m N) (P N) (G N) * ((m N : ℝ) / n N) -
      (Real.log (n N) + (k : ℝ) * Real.log ((m N : ℝ) / n N))) atTop atTop)
    (hwin_upper : Tendsto (fun N ↦
      (Real.log (n N) + ((k : ℝ) + 1) * Real.log ((m N : ℝ) / n N)) -
        kappaVal (n N) (m N) (P N) (G N) * ((m N : ℝ) / n N)) atTop atTop) :
    Tendsto (fun N ↦ (P N).real {ω | minDeg (unionGraph (G N · ω)) = (k + 1) * a})
      atTop (𝓝 1) :=
  theorem2_minDeg_of_window_eventually ha hn hm_div hmO hIndep hSymm hκa
    (Eventually.of_forall hκ_zero) hmom hwin_lower hwin_upper

/-- **Full vertex-connectivity threshold** (under eventual degree vanishing below `a`): combines
the subcritical `(k * a + 1)`-connectivity regime, the supercritical `((k + 1) * a)`-connectivity
regime, and the intermediate minimal-degree window. -/
theorem theorem2_eventually {n m : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {G : ∀ N, Fin (m N) → Ω N → SimpleGraph (Fin (n N))}
    {a k : ℕ} (ha : 1 ≤ a)
    (hn : Tendsto n atTop atTop)
    (hm_div : Tendsto (fun N ↦ (m N : ℝ) / n N) atTop atTop)
    (hmO : (fun N ↦ (m N : ℝ)) =O[atTop] (fun N ↦ (n N : ℝ) * Real.log (n N)))
    (hIndep : ∀ N, iIndepFun (G N) (P N))
    (hSymm : ∀ N (i : Fin (m N)) (π : Equiv.Perm (Fin (n N))),
      IdentDistrib (fun ω ↦ (G N i ω).comap π) (G N i) (P N) (P N))
    (hα : 0 < Filter.liminf (fun N ↦ alphaVal (n N) (m N) (P N) (G N)) atTop)
    (hκa : 0 < Filter.liminf (fun N ↦ kappaDegVal (n N) (m N) (P N) (G N) a) atTop)
    (hκ_zero : ∀ᶠ N in atTop, ∀ t, 1 ≤ t → t < a → kappaDegVal (n N) (m N) (P N) (G N) t = 0)
    (hmom : IsBoundedUnder (· ≤ ·) atTop
      (fun N ↦ momentVal (n N) (m N) (P N) (G N) ((k + 1) * a + 1))) :
    (Tendsto (fun N ↦ lambdaVal (n N) (m N) (P N) (G N) k) atTop atTop →
      Tendsto (fun N ↦ (P N).real {ω |
        (unionGraph (G N · ω)).IsVertexConnected ((k * a + 1 : ℕ) : ℕ∞)}) atTop (𝓝 0)) ∧
    (Tendsto (fun N ↦ lambdaVal (n N) (m N) (P N) (G N) k) atTop atBot →
      Tendsto (fun N ↦ (P N).real {ω |
        (unionGraph (G N · ω)).IsVertexConnected (((k + 1) * a : ℕ) : ℕ∞)}) atTop (𝓝 1)) ∧
    (Tendsto (fun N ↦ kappaVal (n N) (m N) (P N) (G N) * ((m N : ℝ) / n N) -
        (Real.log (n N) + (k : ℝ) * Real.log ((m N : ℝ) / n N))) atTop atTop →
      Tendsto (fun N ↦
        (Real.log (n N) + ((k : ℝ) + 1) * Real.log ((m N : ℝ) / n N)) -
          kappaVal (n N) (m N) (P N) (G N) * ((m N : ℝ) / n N)) atTop atTop →
      Tendsto (fun N ↦ (P N).real {ω | minDeg (unionGraph (G N · ω)) = (k + 1) * a})
        atTop (𝓝 1)) :=
  ⟨theorem2_not_vertexConnected_of_tendsto_atTop ha hn hm_div hmO hIndep hSymm hκa hmom,
   theorem2_vertexConnected_of_tendsto_atBot_eventually ha hn hm_div hmO hIndep hSymm hα hκa
     hκ_zero hmom,
   theorem2_minDeg_of_window_eventually ha hn hm_div hmO hIndep hSymm hκa hκ_zero hmom⟩

/-- **Full vertex-connectivity threshold**: combines the subcritical `(k * a + 1)`-connectivity
regime, the supercritical `((k + 1) * a)`-connectivity regime, and the intermediate minimal-degree
window under the standing assumptions of the vertex-connectivity threshold theorem. -/
theorem theorem2 {n m : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {G : ∀ N, Fin (m N) → Ω N → SimpleGraph (Fin (n N))}
    {a k : ℕ} (ha : 1 ≤ a)
    (hn : Tendsto n atTop atTop)
    (hm_div : Tendsto (fun N ↦ (m N : ℝ) / n N) atTop atTop)
    (hmO : (fun N ↦ (m N : ℝ)) =O[atTop] (fun N ↦ (n N : ℝ) * Real.log (n N)))
    (hIndep : ∀ N, iIndepFun (G N) (P N))
    (hSymm : ∀ N (i : Fin (m N)) (π : Equiv.Perm (Fin (n N))),
      IdentDistrib (fun ω ↦ (G N i ω).comap π) (G N i) (P N) (P N))
    (hα : 0 < Filter.liminf (fun N ↦ alphaVal (n N) (m N) (P N) (G N)) atTop)
    (hκa : 0 < Filter.liminf (fun N ↦ kappaDegVal (n N) (m N) (P N) (G N) a) atTop)
    (hκ_zero : ∀ N t, 1 ≤ t → t < a → kappaDegVal (n N) (m N) (P N) (G N) t = 0)
    (hmom : IsBoundedUnder (· ≤ ·) atTop
      (fun N ↦ momentVal (n N) (m N) (P N) (G N) ((k + 1) * a + 1))) :
    (Tendsto (fun N ↦ lambdaVal (n N) (m N) (P N) (G N) k) atTop atTop →
      Tendsto (fun N ↦ (P N).real {ω |
        (unionGraph (G N · ω)).IsVertexConnected ((k * a + 1 : ℕ) : ℕ∞)}) atTop (𝓝 0)) ∧
    (Tendsto (fun N ↦ lambdaVal (n N) (m N) (P N) (G N) k) atTop atBot →
      Tendsto (fun N ↦ (P N).real {ω |
        (unionGraph (G N · ω)).IsVertexConnected (((k + 1) * a : ℕ) : ℕ∞)}) atTop (𝓝 1)) ∧
    (Tendsto (fun N ↦ kappaVal (n N) (m N) (P N) (G N) * ((m N : ℝ) / n N) -
        (Real.log (n N) + (k : ℝ) * Real.log ((m N : ℝ) / n N))) atTop atTop →
      Tendsto (fun N ↦
        (Real.log (n N) + ((k : ℝ) + 1) * Real.log ((m N : ℝ) / n N)) -
          kappaVal (n N) (m N) (P N) (G N) * ((m N : ℝ) / n N)) atTop atTop →
      Tendsto (fun N ↦ (P N).real {ω | minDeg (unionGraph (G N · ω)) = (k + 1) * a})
        atTop (𝓝 1)) :=
  theorem2_eventually ha hn hm_div hmO hIndep hSymm hα hκa (Eventually.of_forall hκ_zero) hmom

end VertexConnectivityThreshold

/-! ### 3. Intended-Domain Joint Non-Vacuity Witness -/

section NonVacuity

private lemma card_filter_val_lt {n r : ℕ} (hr : r ≤ n) :
    (Finset.univ.filter fun v : Fin n ↦ (v : ℕ) < r).card = r := by
  let f : Fin r ↪ Fin n := ⟨fun j ↦ ⟨j.1, lt_of_lt_of_le j.2 hr⟩, fun a b h ↦ by
    ext; exact Fin.mk.inj h⟩
  have himg : Finset.univ.filter (fun v : Fin n ↦ (v : ℕ) < r) = Finset.univ.map f := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, f]
    exact ⟨fun hv ↦ ⟨⟨v.1, hv⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.2⟩
  rw [himg, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private def cliqueSubgraph (n r : ℕ) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ (u : ℕ) < r ∧ (v : ℕ) < r
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private lemma measurable_permTop {n : ℕ} {β : Type*} [MeasurableSpace β]
    (f : Equiv.Perm (Fin n) → β) : @Measurable (Equiv.Perm (Fin n)) β ⊤ _ f :=
  fun _ _ ↦ trivial

private lemma cliqueSubgraph_vertDeg_lt {n r : ℕ} (hr : r ≤ n) {u : Fin n} (hu : (u : ℕ) < r) :
    vertDeg (cliqueSubgraph n r) u = r - 1 := by
  classical
  rw [vertDeg_def]
  have hset : (cliqueSubgraph n r).neighborSet u =
      ↑((Finset.univ.filter fun v : Fin n ↦ (v : ℕ) < r).erase u) := by
    ext v
    simp only [SimpleGraph.mem_neighborSet, Finset.mem_coe, Finset.mem_erase, ne_eq,
      Finset.mem_filter, Finset.mem_univ, true_and, cliqueSubgraph]
    exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨Ne.symm h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨Ne.symm h1, hu, h3⟩⟩
  have hu_mem : u ∈ Finset.univ.filter fun v : Fin n ↦ (v : ℕ) < r := by simpa using hu
  rw [hset, Set.ncard_coe_finset, Finset.card_erase_of_mem hu_mem, card_filter_val_lt hr]

private lemma cliqueSubgraph_vertDeg_ge {n r : ℕ} {u : Fin n} (hu : r ≤ (u : ℕ)) :
    vertDeg (cliqueSubgraph n r) u = 0 := by
  rw [vertDeg_eq_zero_iff]; intro w h; exact absurd h.2.1 (by omega)

private lemma nonIsolatedCount_cliqueSubgraph {n r : ℕ} (hr2 : 2 ≤ r) (hrn : r ≤ n) :
    nonIsolatedCount (cliqueSubgraph n r) = r := by
  have hset : nonIsolatedVerts (cliqueSubgraph n r) =
      Finset.univ.filter fun u : Fin n ↦ (u : ℕ) < r := by
    ext u; simp only [mem_nonIsolatedVerts, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h; by_contra hge; push Not at hge
      rw [cliqueSubgraph_vertDeg_ge hge] at h; exact Nat.lt_irrefl 0 h
    · intro hu; rw [cliqueSubgraph_vertDeg_lt hrn hu]; omega
  rw [nonIsolatedCount_def, hset, card_filter_val_lt hrn]

private lemma degCount_cliqueSubgraph_eq {n r : ℕ} (hr2 : 2 ≤ r) (hrn : r ≤ n) :
    degCount (cliqueSubgraph n r) (r - 1) = r := by
  have hset : degVerts (cliqueSubgraph n r) (r - 1) =
      Finset.univ.filter fun u : Fin n ↦ (u : ℕ) < r := by
    ext u; simp only [mem_degVerts, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h; by_contra hge; push Not at hge
      rw [cliqueSubgraph_vertDeg_ge hge] at h; omega
    · intro hu; exact cliqueSubgraph_vertDeg_lt hrn hu
  rw [degCount_def, hset, card_filter_val_lt hrn]

private lemma degCount_cliqueSubgraph_ne_zero {n r t : ℕ} (hrn : r ≤ n)
    (ht : 1 ≤ t) (hne : r - 1 ≠ t) :
    degCount (cliqueSubgraph n r) t = 0 := by
  rw [degCount_def, Finset.card_eq_zero, degVerts_def, Finset.filter_eq_empty_iff]
  intro u _; by_cases hu : (u : ℕ) < r
  · rw [cliqueSubgraph_vertDeg_lt hrn hu]; exact hne
  · rw [cliqueSubgraph_vertDeg_ge (by omega)]; omega

private lemma identDistrib_comap_permPi {n m : ℕ} (F : Fin m → SimpleGraph (Fin n))
    (i : Fin m) (π : Equiv.Perm (Fin n)) :
    let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
    IdentDistrib (fun ω : Fin m → Equiv.Perm (Fin n) ↦ ((F i).comap (ω i)).comap π)
      (fun ω : Fin m → Equiv.Perm (Fin n) ↦ (F i).comap (ω i))
      (Measure.pi fun _ : Fin m ↦ permUniformMeasure n)
      (Measure.pi fun _ : Fin m ↦ permUniformMeasure n) := by
  let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  let _ : IsProbabilityMeasure (permUniformMeasure n) := permUniformMeasure_isProb n
  have hmeas_eval : Measurable (fun ω : Fin m → Equiv.Perm (Fin n) ↦ ω i) := measurable_pi_apply i
  have hm1 : Measurable (fun σ : Equiv.Perm (Fin n) ↦ ((F i).comap σ).comap π) :=
    measurable_permTop _
  have hm2 : Measurable (fun σ : Equiv.Perm (Fin n) ↦ (F i).comap σ) :=
    measurable_permTop _
  have hmeas1 : Measurable (fun ω : Fin m → Equiv.Perm (Fin n) ↦ ((F i).comap (ω i)).comap π) :=
    hm1.comp hmeas_eval
  have hmeas2 : Measurable (fun ω : Fin m → Equiv.Perm (Fin n) ↦ (F i).comap (ω i)) :=
    hm2.comp hmeas_eval
  refine ⟨hmeas1.aemeasurable, hmeas2.aemeasurable, ?_⟩
  ext A hA
  rw [Measure.map_apply hmeas1 hA, Measure.map_apply hmeas2 hA]
  have hmp := measurePreserving_eval (fun _ : Fin m ↦ permUniformMeasure n) i
  have hpre1 : (fun ω : Fin m → Equiv.Perm (Fin n) ↦ ((F i).comap (ω i)).comap π) ⁻¹' A =
      (fun ω ↦ ω i) ⁻¹' ((Equiv.mulRight π) ⁻¹' {σ : Equiv.Perm (Fin n) | (F i).comap σ ∈ A}) := by
    ext ω; rfl
  have hpre2 : (fun ω : Fin m → Equiv.Perm (Fin n) ↦ (F i).comap (ω i)) ⁻¹' A =
      (fun ω ↦ ω i) ⁻¹' {σ : Equiv.Perm (Fin n) | (F i).comap σ ∈ A} := rfl
  have hms : ∀ s : Set (Equiv.Perm (Fin n)), MeasurableSet s := fun _ ↦
    (by change True; trivial : @MeasurableSet _ ⊤ _)
  rw [hpre1, hpre2, hmp.measure_preimage (hms _).nullMeasurableSet,
    hmp.measure_preimage (hms _).nullMeasurableSet]
  have hmul : permUniformMeasure n
      ((Equiv.mulRight π) ⁻¹' {σ : Equiv.Perm (Fin n) | (F i).comap σ ∈ A}) =
      permUniformMeasure n {σ : Equiv.Perm (Fin n) | (F i).comap σ ∈ A} := by
    have hr := congrArg ENNReal.ofReal (by
      rw [permUniformMeasure_real_apply, permUniformMeasure_real_apply]
      have hcard : Nat.card ↥((Equiv.mulRight π) ⁻¹'
            {σ : Equiv.Perm (Fin n) | (F i).comap σ ∈ A}) =
          Nat.card ↥{σ : Equiv.Perm (Fin n) | (F i).comap σ ∈ A} :=
        Nat.card_congr ((Equiv.mulRight π).subtypeEquiv fun _ ↦ Iff.rfl)
      rw [hcard] :
      (permUniformMeasure n).real ((Equiv.mulRight π) ⁻¹'
        {σ : Equiv.Perm (Fin n) | (F i).comap σ ∈ A}) =
        (permUniformMeasure n).real {σ : Equiv.Perm (Fin n) | (F i).comap σ ∈ A})
    simpa [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] using hr
  exact hmul

/-- **Intended-domain joint non-vacuity witness**: for every integer `a ≥ 1` and `k ≥ 0`, a
sequence of independent uniformly permuted `(a + 1)`-cliques on `Fin (N + a + 2)` with
`m N = max 1 ⌊(n N / (a + 1)) * (log (n N) + (k + 1 / 2) * log (log (n N)))⌋₊` simultaneously
satisfies all standing hypotheses of the connectivity and vertex-connectivity threshold theorems
together with the intermediate `(k, k + 1)` window condition, witnessing sharp
`((k + 1) * a)`-vertex-connectivity and minimal degree `(k + 1) * a` with high probability while
failing `((k + 1) * a + 1)`-vertex-connectivity with high probability. -/
theorem exists_intended_model_satisfying_theorem2 {a : ℕ} (ha : 1 ≤ a) (k : ℕ) :
    ∃ (n m : ℕ → ℕ) (Ω : ℕ → Type) (_ : ∀ N, MeasurableSpace (Ω N))
      (P : ∀ N, Measure (Ω N)) (_ : ∀ N, IsProbabilityMeasure (P N))
      (G : ∀ N, Fin (m N) → Ω N → SimpleGraph (Fin (n N))),
      Tendsto n atTop atTop ∧
      Tendsto (fun N ↦ (m N : ℝ) / n N) atTop atTop ∧
      (fun N ↦ (m N : ℝ)) =O[atTop] (fun N ↦ (n N : ℝ) * Real.log (n N)) ∧
      (∀ N, iIndepFun (G N) (P N)) ∧
      (∀ N (i : Fin (m N)) (π : Equiv.Perm (Fin (n N))),
        IdentDistrib (fun ω ↦ (G N i ω).comap π) (G N i) (P N) (P N)) ∧
      UniformlyIntegrableXLogX n m P G ∧
      0 < Filter.liminf (fun N ↦ alphaVal (n N) (m N) (P N) (G N)) atTop ∧
      0 < Filter.liminf (fun N ↦ kappaDegVal (n N) (m N) (P N) (G N) a) atTop ∧
      (∀ N t, 1 ≤ t → t < a → kappaDegVal (n N) (m N) (P N) (G N) t = 0) ∧
      (∀ p, IsBoundedUnder (· ≤ ·) atTop (fun N ↦ momentVal (n N) (m N) (P N) (G N) p)) ∧
      Tendsto (fun N ↦ kappaVal (n N) (m N) (P N) (G N) * ((m N : ℝ) / n N) -
        (Real.log (n N) + (k : ℝ) * Real.log ((m N : ℝ) / n N))) atTop atTop ∧
      Tendsto (fun N ↦
        (Real.log (n N) + ((k : ℝ) + 1) * Real.log ((m N : ℝ) / n N)) -
          kappaVal (n N) (m N) (P N) (G N) * ((m N : ℝ) / n N)) atTop atTop ∧
      Tendsto (fun N ↦ (P N).real {ω |
        (unionGraph (G N · ω)).IsVertexConnected (((k + 1) * a : ℕ) : ℕ∞)}) atTop (𝓝 1) ∧
      Tendsto (fun N ↦ (P N).real {ω |
        (unionGraph (G N · ω)).IsVertexConnected ((((k + 1) * a + 1 : ℕ) : ℕ∞))}) atTop (𝓝 0) ∧
      Tendsto (fun N ↦ (P N).real {ω | minDeg (unionGraph (G N · ω)) = (k + 1) * a})
        atTop (𝓝 1) := by
  let n : ℕ → ℕ := fun N ↦ N + a + 2
  let X : ℕ → ℝ := fun N ↦ ((n N : ℝ) / (a + 1 : ℝ)) *
    (Real.log (n N) + ((k : ℝ) + 1 / 2) * Real.log (Real.log (n N)))
  let m : ℕ → ℕ := fun N ↦ max 1 (Nat.floor (X N))
  let _ (r : ℕ) : MeasurableSpace (Equiv.Perm (Fin r)) := ⊤
  let _ (r : ℕ) : IsProbabilityMeasure (permUniformMeasure r) := permUniformMeasure_isProb r
  let Ω : ℕ → Type := fun N ↦ Fin (m N) → Equiv.Perm (Fin (n N))
  let P : ∀ N, Measure (Ω N) := fun N ↦ Measure.pi fun _ ↦ permUniformMeasure (n N)
  let F : ∀ N, Fin (m N) → SimpleGraph (Fin (n N)) := fun N _ ↦ cliqueSubgraph (n N) (a + 1)
  let G : ∀ N, Fin (m N) → Ω N → SimpleGraph (Fin (n N)) := fun N i ω ↦ (F N i).comap (ω i)
  have hn : Tendsto n atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun N hN ↦ by dsimp only [n]; omega⟩
  have hm_pos : ∀ N, 0 < m N := fun N ↦ lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hr2 : 2 ≤ a + 1 := by omega
  have hrn : ∀ N, a + 1 ≤ n N := fun N ↦ by dsimp only [n]; omega
  have hIndep : ∀ N, iIndepFun (G N) (P N) := fun N ↦
    iIndepFun_pi (X := fun (i : Fin (m N)) (σ : Equiv.Perm (Fin (n N))) ↦ (F N i).comap σ)
      fun _ ↦ Measurable.aemeasurable (measurable_permTop _)
  have hSymm : ∀ N (i : Fin (m N)) (π : Equiv.Perm (Fin (n N))),
      IdentDistrib (fun ω ↦ (G N i ω).comap π) (G N i) (P N) (P N) :=
    fun N i π ↦ identDistrib_comap_permPi (F N) i π
  have hG : ∀ N i, AEMeasurable (G N i) (P N) :=
    fun N i ↦ (hSymm N i (Equiv.refl _)).aemeasurable_snd
  have hX_eq : ∀ N i ω, nonIsolatedCount (G N i ω) = a + 1 := fun N i ω ↦ by
    dsimp only [G, F]
    rw [nonIsolatedCount_comap, nonIsolatedCount_cliqueSubgraph hr2 (hrn N)]
  have hα_eq : ∀ N, alphaVal (n N) (m N) (P N) (G N) = 1 := fun N ↦ by
    rw [alphaVal_def]
    have hprob : ∀ i : Fin (m N), (P N).real {ω | 0 < nonIsolatedCount (G N i ω)} = 1 := fun i ↦ by
      have huniv : {ω : Ω N | 0 < nonIsolatedCount (G N i ω)} = Set.univ := by
        ext ω; simp [hX_eq N i ω]
      rw [huniv, probReal_univ]
    have hm0 : (m N : ℝ) ≠ 0 := by exact_mod_cast (hm_pos N).ne'
    simp [hprob, nsmul_eq_mul, hm0]
  have hκ_eq : ∀ N, kappaVal (n N) (m N) (P N) (G N) = (a + 1 : ℝ) := fun N ↦ by
    rw [kappaVal_def]
    have hint : ∀ i : Fin (m N), ∫ ω, (nonIsolatedCount (G N i ω) : ℝ) ∂(P N) = (a + 1 : ℝ) :=
      fun i ↦ by
        have heq : ∀ ω, (nonIsolatedCount (G N i ω) : ℝ) = (a + 1 : ℝ) := fun ω ↦ by
          exact_mod_cast hX_eq N i ω
        simp_rw [heq, integral_const, probReal_univ, smul_eq_mul, one_mul]
    have hm0 : (m N : ℝ) ≠ 0 := by exact_mod_cast (hm_pos N).ne'
    simp_rw [hint, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact inv_mul_cancel_left₀ hm0 (a + 1 : ℝ)
  have hκa_eq : ∀ N, kappaDegVal (n N) (m N) (P N) (G N) a = (a + 1 : ℝ) := fun N ↦ by
    rw [kappaDegVal_def]
    have hint : ∀ i : Fin (m N), ∫ ω, (degCount (G N i ω) a : ℝ) ∂(P N) = (a + 1 : ℝ) :=
      fun i ↦ by
        have heq : ∀ ω, (degCount (G N i ω) a : ℝ) = (a + 1 : ℝ) := fun ω ↦ by
          dsimp only [G, F]
          rw [degCount_comap]
          exact_mod_cast (show degCount (cliqueSubgraph (n N) (a + 1)) (a + 1 - 1) = a + 1 from
            degCount_cliqueSubgraph_eq hr2 (hrn N))
        simp_rw [heq, integral_const, probReal_univ, smul_eq_mul, one_mul]
    have hm0 : (m N : ℝ) ≠ 0 := by exact_mod_cast (hm_pos N).ne'
    simp_rw [hint, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact inv_mul_cancel_left₀ hm0 (a + 1 : ℝ)
  have hκ_zero : ∀ N t, 1 ≤ t → t < a → kappaDegVal (n N) (m N) (P N) (G N) t = 0 :=
    fun N t ht1 hta ↦ by
      rw [kappaDegVal_def]
      have h0 : ∀ i : Fin (m N), ∫ ω, (degCount (G N i ω) t : ℝ) ∂(P N) = 0 := fun i ↦ by
        have heq : ∀ ω, (degCount (G N i ω) t : ℝ) = 0 := fun ω ↦ by
          dsimp only [G, F]
          rw [degCount_comap, degCount_cliqueSubgraph_ne_zero (hrn N) ht1 (by omega),
            Nat.cast_zero]
        simp_rw [heq, integral_const, smul_eq_mul, mul_zero]
      simp [h0]
  have hmom : ∀ p,
      IsBoundedUnder (· ≤ ·) atTop (fun N ↦ momentVal (n N) (m N) (P N) (G N) p) := fun p ↦ by
    refine ⟨(a + 1 : ℝ) ^ p, eventually_map.mpr (Eventually.of_forall fun N ↦ ?_)⟩
    rw [momentVal_def]
    have hint : ∀ i : Fin (m N),
        ∫ ω, (nonIsolatedCount (G N i ω) : ℝ) ^ p ∂(P N) = (a + 1 : ℝ) ^ p := fun i ↦ by
      have heq : ∀ ω, (nonIsolatedCount (G N i ω) : ℝ) ^ p = (a + 1 : ℝ) ^ p := fun ω ↦ by
        have h1 : (nonIsolatedCount (G N i ω) : ℝ) = (a + 1 : ℝ) := by exact_mod_cast hX_eq N i ω
        rw [h1]
      simp_rw [heq, integral_const, probReal_univ, smul_eq_mul, one_mul]
    have hm0 : (m N : ℝ) ≠ 0 := by exact_mod_cast (hm_pos N).ne'
    simp_rw [hint, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      inv_mul_cancel_left₀ hm0]
    exact le_rfl
  have hUI : UniformlyIntegrableXLogX n m P G :=
    uniformlyIntegrableXLogX_of_momentVal_bdd hG (le_rfl : 2 ≤ 2) (hmom 2)
  have hα : 0 < Filter.liminf (fun N ↦ alphaVal (n N) (m N) (P N) (G N)) atTop := by
    simp_rw [hα_eq, Filter.liminf_const]; exact zero_lt_one
  have hκa : 0 < Filter.liminf (fun N ↦ kappaDegVal (n N) (m N) (P N) (G N) a) atTop := by
    simp_rw [hκa_eq, Filter.liminf_const]; positivity
  have ha1_pos : (0 : ℝ) < (a + 1 : ℝ) := by positivity
  have hL_top : Tendsto (fun N ↦ Real.log (n N)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hn)
  have hLL_top : Tendsto (fun N ↦ Real.log (Real.log (n N))) atTop atTop :=
    Real.tendsto_log_atTop.comp hL_top
  have hLL_o : (fun N ↦ Real.log (Real.log (n N))) =o[atTop] (fun N ↦ Real.log (n N)) := by
    have h1 : (fun x : ℝ ↦ Real.log x) =o[atTop] fun x : ℝ ↦ x ^ (1 : ℝ) :=
      isLittleO_log_rpow_atTop zero_lt_one
    simpa only [Real.rpow_one, Function.comp_def] using h1.comp_tendsto hL_top
  have hk_half_pos : (0 : ℝ) < (k : ℝ) + 1 / 2 := by positivity
  have hLL_le_L :
      ∀ᶠ N in atTop, ((k : ℝ) + 1 / 2) * Real.log (Real.log (n N)) ≤ Real.log (n N) := by
    filter_upwards [Asymptotics.isLittleO_iff.mp hLL_o (inv_pos.mpr hk_half_pos),
      hL_top.eventually_gt_atTop 1, hLL_top.eventually_ge_atTop 0] with N hN hL1 hLL0
    rw [Real.norm_of_nonneg hLL0, Real.norm_of_nonneg (zero_lt_one.trans hL1).le] at hN
    have hmul := mul_le_mul_of_nonneg_left hN hk_half_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hk_half_pos.ne', one_mul] at hmul
    exact hmul
  have hbounds : ∀ᶠ N in atTop,
      X N - 1 < (m N : ℝ) ∧ (m N : ℝ) ≤ X N ∧
      (1 / (2 * (a + 1 : ℝ))) * Real.log (n N) ≤ (m N : ℝ) / n N ∧
      (m N : ℝ) / n N ≤ (2 / (a + 1 : ℝ)) * Real.log (n N) := by
    filter_upwards [hL_top.eventually_ge_atTop 2, hLL_top.eventually_ge_atTop 0, hLL_le_L] with
      N hL2 hLL0 hLL_le
    have hn_ge : (a + 1 : ℝ) ≤ (n N : ℝ) := by
      have : a + 1 ≤ n N := hrn N
      exact_mod_cast this
    have hn_pos : (0 : ℝ) < (n N : ℝ) := lt_of_lt_of_le ha1_pos hn_ge
    have hdiv_ge1 : (1 : ℝ) ≤ (n N : ℝ) / (a + 1 : ℝ) := (one_le_div ha1_pos).mpr hn_ge
    have hX_ge2 : 2 ≤ X N := by
      dsimp only [X]
      have hterm_nn : 0 ≤ ((k : ℝ) + 1 / 2) * Real.log (Real.log (n N)) :=
        mul_nonneg hk_half_pos.le hLL0
      nlinarith
    have hfloor_ge1 : 1 ≤ Nat.floor (X N) :=
      Nat.le_floor (by norm_num; linarith)
    have hm_floor : m N = Nat.floor (X N) := max_eq_right hfloor_ge1
    have hm_le : (m N : ℝ) ≤ X N := by
      rw [hm_floor]; exact Nat.floor_le (by linarith)
    have hm_gt : X N - 1 < (m N : ℝ) := by
      rw [hm_floor]
      have hlt := Nat.lt_floor_add_one (X N)
      linarith
    have hX_half : (1 / 2 : ℝ) * X N ≤ X N - 1 := by linarith
    have hlow : (1 / (2 * (a + 1 : ℝ))) * Real.log (n N) ≤ (m N : ℝ) / n N := by
      have hX_low : ((n N : ℝ) / (a + 1 : ℝ)) * Real.log (n N) ≤ X N := by
        dsimp only [X]
        have hterm_nn : 0 ≤ ((k : ℝ) + 1 / 2) * Real.log (Real.log (n N)) :=
          mul_nonneg hk_half_pos.le hLL0
        exact mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hn_pos.le ha1_pos.le)
      calc (1 / (2 * (a + 1 : ℝ))) * Real.log (n N)
          = ((1 / 2 : ℝ) * (((n N : ℝ) / (a + 1 : ℝ)) * Real.log (n N))) / (n N : ℝ) := by
              field_simp [hn_pos.ne', ha1_pos.ne']
        _ ≤ ((1 / 2 : ℝ) * X N) / (n N : ℝ) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hX_low (by positivity))
                hn_pos.le
        _ ≤ (m N : ℝ) / n N :=
              div_le_div_of_nonneg_right (hX_half.trans hm_gt.le) hn_pos.le
    have hupp : (m N : ℝ) / n N ≤ (2 / (a + 1 : ℝ)) * Real.log (n N) := by
      calc (m N : ℝ) / n N
          ≤ X N / (n N : ℝ) := div_le_div_of_nonneg_right hm_le hn_pos.le
        _ = (Real.log (n N) + ((k : ℝ) + 1 / 2) * Real.log (Real.log (n N))) / (a + 1 : ℝ) := by
              dsimp only [X]; field_simp [hn_pos.ne', ha1_pos.ne']
        _ ≤ (2 * Real.log (n N)) / (a + 1 : ℝ) :=
              div_le_div_of_nonneg_right (by linarith) ha1_pos.le
        _ = (2 / (a + 1 : ℝ)) * Real.log (n N) := by ring
    exact ⟨hm_gt, hm_le, hlow, hupp⟩
  have hm_div : Tendsto (fun N ↦ (m N : ℝ) / n N) atTop atTop := by
    refine Filter.tendsto_atTop_mono' atTop (hbounds.mono fun N h ↦ h.2.2.1) ?_
    exact hL_top.const_mul_atTop (by positivity : (0 : ℝ) < 1 / (2 * (a + 1 : ℝ)))
  have hmO : (fun N ↦ (m N : ℝ)) =O[atTop] (fun N ↦ (n N : ℝ) * Real.log (n N)) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨2 / (a + 1 : ℝ), ?_⟩
    filter_upwards [hbounds, hL_top.eventually_ge_atTop 0] with N hN hL0
    have hn_pos : (0 : ℝ) < (n N : ℝ) := by dsimp only [n]; positivity
    have hle := (div_le_iff₀ hn_pos).mp hN.2.2.2
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (mul_nonneg hn_pos.le hL0)]
    linarith [show 2 / (a + 1 : ℝ) * Real.log (n N) * (n N : ℝ) =
      2 / (a + 1 : ℝ) * ((n N : ℝ) * Real.log (n N)) by ring]
  let c₁ : ℝ := Real.log (1 / (2 * (a + 1 : ℝ)))
  let c₂ : ℝ := Real.log (2 / (a + 1 : ℝ))
  have hwin_lower : Tendsto (fun N ↦ kappaVal (n N) (m N) (P N) (G N) * ((m N : ℝ) / n N) -
      (Real.log (n N) + (k : ℝ) * Real.log ((m N : ℝ) / n N))) atTop atTop := by
    have hbase : Tendsto (fun N ↦
        (1 / 2 : ℝ) * Real.log (Real.log (n N)) - ((k : ℝ) * c₂ + 1)) atTop atTop :=
      (hLL_top.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)).atTop_add tendsto_const_nhds
    refine Filter.tendsto_atTop_mono' atTop ?_ hbase
    filter_upwards [hbounds, hL_top.eventually_gt_atTop 0] with N hN hL_pos
    have hn_ge : (a + 1 : ℝ) ≤ (n N : ℝ) := by exact_mod_cast hrn N
    have hn_pos : (0 : ℝ) < (n N : ℝ) := lt_of_lt_of_le ha1_pos hn_ge
    have hmn_pos : 0 < (m N : ℝ) / n N :=
      lt_of_lt_of_le (mul_pos (by positivity) hL_pos) hN.2.2.1
    have hlog_upp : Real.log ((m N : ℝ) / n N) ≤ c₂ + Real.log (Real.log (n N)) := by
      have h1 := Real.log_le_log hmn_pos hN.2.2.2
      rwa [Real.log_mul (by positivity) hL_pos.ne'] at h1
    have hκm_gt : Real.log (n N) + ((k : ℝ) + 1 / 2) * Real.log (Real.log (n N)) - 1 ≤
        kappaVal (n N) (m N) (P N) (G N) * ((m N : ℝ) / n N) := by
      rw [hκ_eq N]
      have hdiv_le1 : (a + 1 : ℝ) / (n N : ℝ) ≤ 1 := (div_le_one hn_pos).mpr hn_ge
      have hgt : (a + 1 : ℝ) * ((X N - 1) / (n N : ℝ)) ≤
          (a + 1 : ℝ) * ((m N : ℝ) / n N) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hN.1.le hn_pos.le) ha1_pos.le
      have hrew : (a + 1 : ℝ) * ((X N - 1) / (n N : ℝ)) =
          Real.log (n N) + ((k : ℝ) + 1 / 2) * Real.log (Real.log (n N)) -
            (a + 1 : ℝ) / (n N : ℝ) := by
        dsimp only [X]; field_simp [hn_pos.ne', ha1_pos.ne']
      linarith
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hk_log : (k : ℝ) * Real.log ((m N : ℝ) / n N) ≤
        (k : ℝ) * (c₂ + Real.log (Real.log (n N))) :=
      mul_le_mul_of_nonneg_left hlog_upp hk_nn
    linarith
  have hwin_upper : Tendsto (fun N ↦
      (Real.log (n N) + ((k : ℝ) + 1) * Real.log ((m N : ℝ) / n N)) -
        kappaVal (n N) (m N) (P N) (G N) * ((m N : ℝ) / n N)) atTop atTop := by
    have hbase : Tendsto (fun N ↦
        (1 / 2 : ℝ) * Real.log (Real.log (n N)) + ((k : ℝ) + 1) * c₁) atTop atTop :=
      (hLL_top.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)).atTop_add tendsto_const_nhds
    refine Filter.tendsto_atTop_mono' atTop ?_ hbase
    filter_upwards [hbounds, hL_top.eventually_gt_atTop 0] with N hN hL_pos
    have hn_pos : (0 : ℝ) < (n N : ℝ) := lt_of_lt_of_le ha1_pos (by exact_mod_cast hrn N)
    have hlow_pos : 0 < (1 / (2 * (a + 1 : ℝ))) * Real.log (n N) :=
      mul_pos (by positivity) hL_pos
    have hlog_low : c₁ + Real.log (Real.log (n N)) ≤ Real.log ((m N : ℝ) / n N) := by
      have h1 := Real.log_le_log hlow_pos hN.2.2.1
      rwa [Real.log_mul (by positivity) hL_pos.ne'] at h1
    have hκm_le : kappaVal (n N) (m N) (P N) (G N) * ((m N : ℝ) / n N) ≤
        Real.log (n N) + ((k : ℝ) + 1 / 2) * Real.log (Real.log (n N)) := by
      rw [hκ_eq N]
      calc (a + 1 : ℝ) * ((m N : ℝ) / n N)
          ≤ (a + 1 : ℝ) * (X N / (n N : ℝ)) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hN.2.1 hn_pos.le) ha1_pos.le
        _ = Real.log (n N) + ((k : ℝ) + 1 / 2) * Real.log (Real.log (n N)) := by
              dsimp only [X]; field_simp [hn_pos.ne', ha1_pos.ne']
    have hk1_log : ((k : ℝ) + 1) * (c₁ + Real.log (Real.log (n N))) ≤
        ((k : ℝ) + 1) * Real.log ((m N : ℝ) / n N) :=
      mul_le_mul_of_nonneg_left hlog_low (by positivity)
    linarith
  have hlam_k : Tendsto (fun N ↦ lambdaVal (n N) (m N) (P N) (G N) k) atTop atBot := by
    have hneg := tendsto_neg_atTop_atBot.comp hwin_lower
    refine hneg.congr fun N ↦ ?_
    dsimp only [Function.comp_def]
    rw [lambdaVal_def]; ring
  have hlam_k1 : Tendsto (fun N ↦ lambdaVal (n N) (m N) (P N) (G N) (k + 1)) atTop atTop := by
    refine hwin_upper.congr fun N ↦ ?_
    rw [lambdaVal_def]; push_cast; ring
  have hT2 := theorem2 ha hn hm_div hmO hIndep hSymm hα hκa hκ_zero (hmom ((k + 1) * a + 1))
  have hSub := theorem2_not_vertexConnected_of_tendsto_atTop ha hn hm_div hmO hIndep hSymm hκa
    (hmom ((k + 1 + 1) * a + 1)) hlam_k1
  exact ⟨n, m, Ω, inferInstance, P, inferInstance, G, hn, hm_div, hmO, hIndep, hSymm, hUI, hα,
    hκa, hκ_zero, hmom, hwin_lower, hwin_upper, hT2.2.1 hlam_k, hSub,
    hT2.2.2 hwin_lower hwin_upper⟩

end NonVacuity

end Papers.arxiv_2602_02166

end

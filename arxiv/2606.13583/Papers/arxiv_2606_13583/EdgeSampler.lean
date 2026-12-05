module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yumou Fei, Ronitt Rubinfeld, "Testing
   Bipartiteness in Logarithmic Rounds", arXiv:2606.13583, https://arxiv.org/abs/2606.13583.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.StatisticalDistance
public import Papers.arxiv_2606_13583.AdjacencyListModel
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Near-Uniform Degree-Proportional Vertex Sampling in the Adjacency-List Model

This module gives a self-contained, unconditional `O_\eta(\sqrt{n})`-query algorithm
(`sampleNearUniformVertex`) in the adjacency-list model that samples a vertex within total
variation distance `2\eta` of the degree-proportional stationary distribution `\mu` on any
`n`-vertex simple graph without isolated vertices, replacing the external Eden–Rosenbaum edge
sampler citation in the proof of Theorem 1.3 (`thm:main_informal`) of Fei and Rubinfeld,
*"Testing Bipartiteness in Logarithmic Rounds"* (`arXiv:2606.13583`), strictly under standard Lean
axioms.

## Main definitions

- `sampleLightAttempt`, `repeatOption`, `runScaleList`, `sampleNearUniformVertex`: multi-scale
  light-edge rejection sampler with geometric degree thresholds `T_j = ⌈n / 2^j⌉₊`.

## Main results

- `sampleNearUniformVertex_queryBounded`: worst-case query bound
  `6 ⌈64 log(1/\eta) / \eta⌉₊ ⌈\sqrt{n}⌉₊` on every execution path.
- `sampleNearUniformVertex_dist_le`: total variation distance at most `2\eta` to
  `stationaryDist (simpleGraphAdj G) hE` under any valid adversarial adjacency-list oracle.
-/

public section

namespace Papers.arxiv_2606_13583

open Finset BigOperators
open Cslib Cslib.WeightedCut Cslib.Probability.PMF

private theorem pmf_map_toReal_adj {α β : Type*} [Fintype α] [DecidableEq β]
    (p : PMF α) (f : α → β) (b : β) :
    (p.map f b).toReal = ∑ a : α, if b = f a then (p a).toReal else 0 := by
  rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun a _ ↦ by
    split_ifs
    · exact PMF.apply_ne_top p a
    · exact ENNReal.zero_ne_top)]
  refine sum_congr rfl fun a _ ↦ ?_
  split_ifs <;> simp

private theorem pmf_bind_toReal_adj {α β : Type*} [Fintype α] (p : PMF α) (f : α → PMF β)
    (b : β) : (p.bind f b).toReal = ∑ a : α, (p a).toReal * (f a b).toReal := by
  rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum
    (fun a _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top p a) (PMF.apply_ne_top (f a) b))]
  exact sum_congr rfl fun a _ ↦ ENNReal.toReal_mul

private theorem pmf_ofReal_eq_adj {α : Type*} {p q : PMF α}
    (h : ∀ a, (p a).toReal = (q a).toReal) : p = q := by
  ext a
  exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top p a) (PMF.apply_ne_top q a)).mp (h a)

/-! ### Self-Contained Multi-Scale Near-Uniform Vertex Sampler (`O_η(√n)` queries) -/

section NearUniformSampler

/-- Inner body of `sampleLightAttempt` starting from a fixed vertex `u`. -/
private def sampleLightFrom (n T : ℕ) (u : Fin n) :
    ProbOracleComp (adjListSpec n) (Option (Fin n)) := do
  let du : ℕ ← ProbOracleComp.query (Sum.inl u)
  if 0 < du ∧ du ≤ T then
    let x ← ProbOracleComp.sample (ProbComp.unifFin (T - 1))
    if x.val < du then
      let mv : Option (Fin n) ← ProbOracleComp.query (Sum.inr (u, (x.val : ℤ) + 1))
      match mv with
      | none => pure none
      | some v =>
          let dv : ℕ ← ProbOracleComp.query (Sum.inl v)
          let coin ← ProbOracleComp.sample (ProbComp.unifFin 1)
          let side ← ProbOracleComp.sample (ProbComp.unifFin 1)
          if dv ≤ T ∧ coin.val = 1 then
            pure none
          else
            pure (some (if side.val = 0 then u else v))
    else
      pure none
  else
    pure none

/-- One rejection-sampling attempt at degree threshold `T ≥ 1` (`≤ 3` oracle queries):
samples a uniform vertex `u`, rejects if `deg(u) > T`, picks a uniform index in `1..T`, queries the
neighbor `v`, queries `deg(v)`, keeps light-light edges with probability `1/2` and light-heavy
edges with probability `1`, and returns a uniform endpoint of the kept edge. -/
def sampleLightAttempt (n : ℕ) (hn : 0 < n) (T : ℕ) :
    ProbOracleComp (adjListSpec n) (Option (Fin n)) := do
  let u ← ProbOracleComp.sample (ProbComp.unifFin (n - 1))
  sampleLightFrom n T (Fin.cast (Nat.sub_add_cancel hn) u)

private theorem sampleLightFrom_queryBounded (n T : ℕ) (u : Fin n) :
    (sampleLightFrom n T u).IsQueryBounded 3 := by
  unfold sampleLightFrom
  refine ((ProbOracleComp.IsQueryBounded.query _).bind (m := 2) fun du ↦ ?_).mono (by omega)
  by_cases hdu : 0 < du ∧ du ≤ T
  · rw [ite_eq_left hdu]
    refine ((ProbOracleComp.IsQueryBounded.sample _).bind (m := 2) fun x ↦ ?_).mono (by omega)
    by_cases hx : x.val < du
    · rw [ite_eq_left hx]
      refine ((ProbOracleComp.IsQueryBounded.query _).bind (m := 1) fun mv ↦ ?_).mono (by omega)
      cases mv with
      | none => exact .pure none 1
      | some v =>
          refine ((ProbOracleComp.IsQueryBounded.query _).bind (m := 0) fun dv ↦ ?_).mono
            (by omega)
          refine ((ProbOracleComp.IsQueryBounded.sample _).bind (m := 0) fun coin ↦ ?_).mono
            (by omega)
          refine ((ProbOracleComp.IsQueryBounded.sample _).bind (m := 0) fun side ↦ ?_).mono
            (by omega)
          split_ifs <;> exact .pure _ 0
    · rw [ite_eq_right hx]; exact .pure none 2
  · rw [ite_eq_right hdu]; exact .pure none 2

private theorem sampleLightAttempt_queryBounded (n : ℕ) (hn : 0 < n) (T : ℕ) :
    (sampleLightAttempt n hn T).IsQueryBounded 3 := by
  unfold sampleLightAttempt
  exact ((ProbOracleComp.IsQueryBounded.sample _).bind (m := 3)
    fun u ↦ sampleLightFrom_queryBounded n T _).mono (by omega)

/-- Number of neighbors `u` of `w` such that at least one of `w, u` has degree `≤ T`. -/
private def lightDeg {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T : ℕ) (w : Fin n) :
    ℕ :=
  (Finset.univ.filter fun u : Fin n ↦ G.Adj w u ∧ (G.degree w ≤ T ∨ G.degree u ≤ T)).card

private theorem lightDeg_le_degree {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (T : ℕ) (w : Fin n) : lightDeg G T w ≤ G.degree w := by
  rw [← rowDeg_simpleGraphAdj G w]
  unfold lightDeg rowDeg
  have hrow : ∑ u : Fin n, simpleGraphAdj G w u = (Finset.univ.filter fun u ↦ G.Adj w u).card := by
    simp only [simpleGraphAdj_apply, ← sum_filter, sum_const, smul_eq_mul, mul_one]
  rw [hrow]
  exact Finset.card_le_card fun u hu ↦ by simp_all

private theorem lightDeg_eq_degree_of_ge {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {T : ℕ} (hT : n ≤ T) (w : Fin n) : lightDeg G T w = G.degree w := by
  rw [← rowDeg_simpleGraphAdj G w]
  unfold lightDeg rowDeg
  have hrow : ∑ u : Fin n, simpleGraphAdj G w u = (Finset.univ.filter fun u ↦ G.Adj w u).card := by
    simp only [simpleGraphAdj_apply, ← sum_filter, sum_const, smul_eq_mul, mul_one]
  rw [hrow]
  congr 1
  ext u
  have hdw : G.degree w ≤ T := (G.degree_lt_card_verts w).le.trans (by simpa using hT)
  simp [hdw]

private theorem sum_degree_sub_lightDeg_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {T : ℕ} (hT : 1 ≤ T) :
    (∑ w : Fin n, (G.degree w - lightDeg G T w) : ℝ) ≤
      (2 * (G.edgeFinset.card : ℝ)) ^ 2 / (T : ℝ) ^ 2 := by
  let H : Finset (Fin n) := Finset.univ.filter fun u ↦ T < G.degree u
  have hH_bound : (H.card : ℝ) * (T : ℝ) ≤ 2 * (G.edgeFinset.card : ℝ) := by
    have hnat : H.card * T ≤ ∑ u : Fin n, G.degree u := by
      calc H.card * T = ∑ _u ∈ H, T := by rw [sum_const, smul_eq_mul]
        _ ≤ ∑ u ∈ H, G.degree u := sum_le_sum fun u hu ↦ by
            simp only [H, mem_filter, Finset.mem_univ, true_and] at hu; omega
        _ ≤ ∑ u : Fin n, G.degree u := sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    rw [SimpleGraph.sum_degrees_eq_twice_card_edges] at hnat
    exact_mod_cast hnat
  have hdiff_nat : ∀ w : Fin n, G.degree w - lightDeg G T w =
      if w ∈ H then (Finset.univ.filter fun u : Fin n ↦ G.Adj w u ∧ u ∈ H).card else 0 := by
    intro w
    have hrow : G.degree w = (Finset.univ.filter fun u : Fin n ↦ G.Adj w u).card := by
      rw [← rowDeg_simpleGraphAdj G w]
      simp only [rowDeg, simpleGraphAdj_apply, ← sum_filter, sum_const, smul_eq_mul, mul_one]
    have hsub : Finset.univ.filter (fun u : Fin n ↦ G.Adj w u ∧ (G.degree w ≤ T ∨ G.degree u ≤ T)) ⊆
        Finset.univ.filter (fun u : Fin n ↦ G.Adj w u) := fun u hu ↦ by simp_all
    rw [hrow, lightDeg, ← Finset.card_sdiff_of_subset hsub]
    by_cases hw : w ∈ H
    · rw [ite_eq_left hw]
      congr 1; ext u
      simp only [H, mem_sdiff, mem_filter, Finset.mem_univ, true_and] at hw ⊢
      constructor
      · rintro ⟨hadj, hnot⟩
        refine ⟨hadj, ?_⟩
        by_contra hle; exact hnot ⟨hadj, Or.inr (by omega)⟩
      · rintro ⟨hadj, huH⟩
        exact ⟨hadj, fun h ↦ by rcases h.2 with h1 | h2 <;> omega⟩
    · rw [ite_eq_right hw]
      have hw_le : G.degree w ≤ T := by
        simp only [H, mem_filter, Finset.mem_univ, true_and] at hw; omega
      have hemp : (Finset.univ.filter fun u : Fin n ↦ G.Adj w u) \
          (Finset.univ.filter fun u : Fin n ↦ G.Adj w u ∧ (G.degree w ≤ T ∨ G.degree u ≤ T)) =
          ∅ := by
        ext u; simp [hw_le]
      rw [hemp, card_empty]
  have hsum_le_H2 : ∑ w : Fin n, (G.degree w - lightDeg G T w) ≤ H.card * H.card := by
    calc ∑ w : Fin n, (G.degree w - lightDeg G T w)
        = ∑ w ∈ H, (Finset.univ.filter fun u : Fin n ↦ G.Adj w u ∧ u ∈ H).card := by
          simp_rw [hdiff_nat, ← sum_filter]
          congr 1; ext w; simp
      _ ≤ ∑ _w ∈ H, H.card := by
          refine sum_le_sum fun w _ ↦ Finset.card_le_card fun u hu ↦ by
            simp only [mem_filter, Finset.mem_univ, true_and] at hu
            exact hu.2
      _ = H.card * H.card := by rw [sum_const, smul_eq_mul]
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hreal_le : (∑ w : Fin n, ((G.degree w - lightDeg G T w : ℕ) : ℝ)) ≤
      ((H.card : ℝ) * (H.card : ℝ)) := by
    exact_mod_cast hsum_le_H2
  have hcast_eq : (∑ w : Fin n, ((G.degree w : ℝ) - (lightDeg G T w : ℝ))) =
      (∑ w : Fin n, ((G.degree w - lightDeg G T w : ℕ) : ℝ)) :=
    sum_congr rfl fun w _ ↦ (Nat.cast_sub (lightDeg_le_degree G T w)).symm
  rw [hcast_eq, le_div_iff₀ (sq_pos_of_pos hTpos)]
  have hsq : ((H.card : ℝ) * (T : ℝ)) ^ 2 ≤ (2 * (G.edgeFinset.card : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hH_bound 2
  nlinarith

/-- Exact output probability of `sampleLightAttempt`: every vertex `w` is returned with probability
`lightDeg G T w / (2 n T)` under ANY valid adversarial adjacency-list oracle `O`. -/
private theorem evalAdjList_sampleLightAttempt_some {n : ℕ} (hn : 0 < n)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {O : (q : AdjListQuery n) → adjListSpec n q} (hO : IsValidAdjListOracle G O)
    {T : ℕ} (hT : 1 ≤ T) (w : Fin n) :
    (evalAdjList O (sampleLightAttempt n hn T) (some w)).toReal =
      (lightDeg G T w : ℝ) / (2 * (n : ℝ) * (T : ℝ)) := by
  have hn_eq : n - 1 + 1 = n := Nat.sub_add_cancel hn
  have hT_eq : T - 1 + 1 = T := Nat.sub_add_cancel hT
  unfold sampleLightAttempt
  rw [evalAdjList_bind, evalAdjList_sample, ProbComp.eval_unifFin,
    pmf_bind_toReal_adj]
  have hu_prob : ∀ u : Fin (n - 1 + 1),
      (uniformOfFintype (Fin (n - 1 + 1)) u).toReal = (n : ℝ)⁻¹ := fun u ↦ by
    rw [uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      Fintype.card_fin, hn_eq]
  simp_rw [hu_prob]
  let e_n : Fin (n - 1 + 1) ≃ Fin n := finCongr hn_eq
  have hinner : ∀ u : Fin n,
      (evalAdjList O (sampleLightFrom n T u) (some w)).toReal =
      if G.degree u ≤ T then
        (T : ℝ)⁻¹ * ∑ v : Fin n,
          if G.Adj u v then
            (if G.degree v ≤ T then (1 / 2 : ℝ) else 1) *
            ((if u = w then (1 / 2 : ℝ) else 0) + (if v = w then (1 / 2 : ℝ) else 0))
          else 0
      else 0 := by
    intro u
    unfold sampleLightFrom
    rw [evalAdjList_bind, evalAdjList_query, PMF.pure_bind, hO.deg_eq u]
    by_cases hdu : 0 < G.degree u ∧ G.degree u ≤ T
    · rw [ite_eq_left hdu, ite_eq_left hdu.2, evalAdjList_bind, evalAdjList_sample,
        ProbComp.eval_unifFin, pmf_bind_toReal_adj]
      obtain ⟨e, he⟩ := hO.nbr_bijection u
      have hx_prob : ∀ x : Fin (T - 1 + 1),
          (uniformOfFintype (Fin (T - 1 + 1)) x).toReal = (T : ℝ)⁻¹ := fun x ↦ by
        rw [uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
          Fintype.card_fin, hT_eq]
      simp_rw [hx_prob, ← mul_sum]
      congr 1
      trans ∑ x : Fin (T - 1 + 1),
          if hx : x.val < G.degree u then
            (if G.degree (e ⟨x.val, hx⟩).val ≤ T then (1 / 2 : ℝ) else 1) *
            ((if u = w then (1 / 2 : ℝ) else 0) +
              (if (e ⟨x.val, hx⟩).val = w then (1 / 2 : ℝ) else 0))
          else 0
      · refine sum_congr rfl fun x _ ↦ ?_
        by_cases hx : x.val < G.degree u
        · rw [ite_eq_left hx, dite_eq_left hx, evalAdjList_bind, evalAdjList_query,
            PMF.pure_bind, he ⟨x.val, hx⟩]
          dsimp only
          set v := (e ⟨x.val, hx⟩).val
          rw [evalAdjList_bind, evalAdjList_query, PMF.pure_bind, hO.deg_eq v,
            evalAdjList_bind, evalAdjList_sample, ProbComp.eval_unifFin,
            pmf_bind_toReal_adj, Fin.sum_univ_two]
          have hc2 : ∀ b : Fin 2, (uniformOfFintype (Fin 2) b).toReal = 1 / 2 := fun b ↦ by
            rw [uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
              Fintype.card_fin]
            norm_num
          rw [hc2 0, hc2 1]
          have hside : (evalAdjList O (ProbOracleComp.sample (ProbComp.unifFin 1) >>= fun side ↦
              pure (some (if side.val = 0 then u else v))) (some w)).toReal =
              (if u = w then (1 / 2 : ℝ) else 0) + (if v = w then (1 / 2 : ℝ) else 0) := by
            rw [evalAdjList_bind, evalAdjList_sample, ProbComp.eval_unifFin,
              pmf_bind_toReal_adj, Fin.sum_univ_two, hc2 0, hc2 1]
            simp only [evalAdjList_pure, Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero,
              PMF.pure_apply, Option.some.injEq]
            by_cases huw : u = w <;> by_cases hvw : v = w
            · simp [huw, hvw]
            · simp [huw, hvw, Ne.symm hvw]
            · simp [huw, hvw, Ne.symm huw]
            · simp [huw, hvw, Ne.symm huw, Ne.symm hvw]
          have h0 : (evalAdjList O (ProbOracleComp.sample (ProbComp.unifFin 1) >>= fun side ↦
              if G.degree v ≤ T ∧ (0 : Fin 2).val = 1 then pure none
              else pure (some (if side.val = 0 then u else v))) (some w)).toReal =
              (if u = w then (1 / 2 : ℝ) else 0) + (if v = w then (1 / 2 : ℝ) else 0) := by
            simpa using hside
          have h1 : (evalAdjList O (ProbOracleComp.sample (ProbComp.unifFin 1) >>= fun side ↦
              if G.degree v ≤ T ∧ (1 : Fin 2).val = 1 then pure none
              else pure (some (if side.val = 0 then u else v))) (some w)).toReal =
              if G.degree v ≤ T then 0
              else (if u = w then (1 / 2 : ℝ) else 0) + (if v = w then (1 / 2 : ℝ) else 0) := by
            by_cases hdv : G.degree v ≤ T
            · simp only [hdv, Fin.val_one, and_self, ↓reduceIte, evalAdjList_bind,
                evalAdjList_sample, ProbComp.eval_unifFin,
                evalAdjList_pure, pmf_bind_toReal_adj, PMF.pure_apply, reduceCtorEq,
                ENNReal.toReal_zero, mul_zero, sum_const_zero]
            · simp only [hdv, false_and, ↓reduceIte]
              exact hside
          rw [h0, h1]
          by_cases hdv : G.degree v ≤ T
          · simp [hdv]
          · simp [hdv]; ring
        · rw [ite_eq_right hx, dite_eq_right hx, evalAdjList_pure, PMF.pure_apply]
          simp only [reduceCtorEq, ↓reduceIte, ENNReal.toReal_zero]
      trans ∑ j : Fin (G.degree u),
          (if G.degree (e j).val ≤ T then (1 / 2 : ℝ) else 1) *
          ((if u = w then (1 / 2 : ℝ) else 0) + (if (e j).val = w then (1 / 2 : ℝ) else 0))
      · rw [← sum_filter_of_ne (p := fun x : Fin (T - 1 + 1) ↦ x.val < G.degree u)
          (fun x _ hne ↦ by by_contra h; exact hne (dite_eq_right h))]
        refine Finset.sum_bij (fun x hx ↦ ⟨x.val, (mem_filter.mp hx).2⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro a _ b _ h; exact Fin.ext (Fin.mk.inj h)
        · intro j _
          refine ⟨⟨j.val, by have := j.isLt; omega⟩, by simp [j.isLt], by ext; rfl⟩
        · intro x hx
          have hx' : x.val < G.degree u := (mem_filter.mp hx).2
          rw [dite_eq_left hx']
      rw [← sum_filter]
      refine Finset.sum_bij (fun j _ ↦ (e j).val) ?_ ?_ ?_ ?_
      · intro j _; exact mem_filter.mpr ⟨Finset.mem_univ _, (e j).property⟩
      · intro j₁ _ j₂ _ h; exact e.injective (Subtype.ext h)
      · intro v hv
        simp only [mem_filter, Finset.mem_univ, true_and] at hv
        exact ⟨e.symm ⟨v, hv⟩, Finset.mem_univ _, congrArg Subtype.val (e.apply_symm_apply ⟨v, hv⟩)⟩
      · intro _ _; rfl
    · rw [ite_eq_right hdu, evalAdjList_pure, PMF.pure_apply]
      simp only [reduceCtorEq, ↓reduceIte, ENNReal.toReal_zero]
      by_cases hle : G.degree u ≤ T
      · rw [ite_eq_left hle]
        have hd0 : G.degree u = 0 := by omega
        have hno : ∀ v : Fin n, ¬G.Adj u v := fun v hadj ↦ by
          have : 0 < G.degree u := by
            rw [← rowDeg_simpleGraphAdj G u]
            exact lt_of_lt_of_le (by simp [simpleGraphAdj_apply, hadj])
              (Finset.single_le_sum (f := fun j ↦ simpleGraphAdj G u j) (fun _ _ ↦ Nat.zero_le _)
                (Finset.mem_univ v))
          omega
        simp [hno]
      · rw [ite_eq_right hle]
  have hreidx : ∑ u : Fin (n - 1 + 1), (n : ℝ)⁻¹ *
      (evalAdjList O (sampleLightFrom n T (Fin.cast (Nat.sub_add_cancel hn) u)) (some w)).toReal =
      ∑ u : Fin n, (n : ℝ)⁻¹ *
        (if G.degree u ≤ T then
          (T : ℝ)⁻¹ * ∑ v : Fin n,
            if G.Adj u v then
              (if G.degree v ≤ T then (1 / 2 : ℝ) else 1) *
              ((if u = w then (1 / 2 : ℝ) else 0) + (if v = w then (1 / 2 : ℝ) else 0))
            else 0
        else 0) := by
    rw [← Equiv.sum_comp e_n.symm]
    refine sum_congr rfl fun u _ ↦ ?_
    have hcast : Fin.cast (Nat.sub_add_cancel hn) (e_n.symm u) = u := by ext; rfl
    rw [hcast, hinner u]
  rw [hreidx]
  have hfactor : ∑ u : Fin n, (n : ℝ)⁻¹ *
      (if G.degree u ≤ T then
        (T : ℝ)⁻¹ * ∑ v : Fin n,
          if G.Adj u v then
            (if G.degree v ≤ T then (1 / 2 : ℝ) else 1) *
            ((if u = w then (1 / 2 : ℝ) else 0) + (if v = w then (1 / 2 : ℝ) else 0))
          else 0
      else 0) =
      (2 * (n : ℝ) * (T : ℝ))⁻¹ * ∑ u : Fin n, ∑ v : Fin n,
        if G.Adj u v ∧ G.degree u ≤ T then
          (if G.degree v ≤ T then (1 : ℝ) else 2) *
          ((if u = w then (1 : ℝ) else 0) + (if v = w then (1 : ℝ) else 0)) / 2
        else 0 := by
    rw [mul_sum]
    refine sum_congr rfl fun u _ ↦ ?_
    by_cases hu : G.degree u ≤ T
    · simp only [hu, and_true, ↓reduceIte, mul_sum]
      refine sum_congr rfl fun v _ ↦ ?_
      by_cases hadj : G.Adj u v
      · simp only [hadj, ↓reduceIte]
        by_cases hv : G.degree v ≤ T <;> by_cases huw : u = w <;> by_cases hvw : v = w <;>
          simp [hv, huw, hvw] <;> ring
      · simp [hadj]
    · simp [hu]
  rw [hfactor, div_eq_inv_mul]
  congr 1
  have hsplit : ∑ u : Fin n, ∑ v : Fin n,
      (if G.Adj u v ∧ G.degree u ≤ T then
        (if G.degree v ≤ T then (1 : ℝ) else 2) *
        ((if u = w then (1 : ℝ) else 0) + (if v = w then (1 : ℝ) else 0)) / 2
      else 0) =
      (∑ v : Fin n, if G.Adj w v ∧ G.degree w ≤ T then
        (if G.degree v ≤ T then (1 / 2 : ℝ) else 1) else 0) +
      (∑ u : Fin n, if G.Adj u w ∧ G.degree u ≤ T then
        (if G.degree w ≤ T then (1 / 2 : ℝ) else 1) else 0) := by
    have hpair : ∀ u v : Fin n,
        (if G.Adj u v ∧ G.degree u ≤ T then
          (if G.degree v ≤ T then (1 : ℝ) else 2) *
          ((if u = w then (1 : ℝ) else 0) + (if v = w then (1 : ℝ) else 0)) / 2
        else 0) =
        (if u = w then (if G.Adj w v ∧ G.degree w ≤ T then
          (if G.degree v ≤ T then (1 / 2 : ℝ) else 1) else 0) else 0) +
        (if v = w then (if G.Adj u w ∧ G.degree u ≤ T then
          (if G.degree w ≤ T then (1 / 2 : ℝ) else 1) else 0) else 0) := by
      intro u v
      by_cases huw : u = w <;> by_cases hvw : v = w
      · subst huw; subst hvw; simp
      · subst huw
        by_cases hadj : G.Adj u v <;> by_cases hdu : G.degree u ≤ T <;>
          by_cases hdv : G.degree v ≤ T <;> simp [hadj, hdu, hdv, hvw]
      · subst hvw
        by_cases hadj : G.Adj u v <;> by_cases hdu : G.degree u ≤ T <;>
          by_cases hdv : G.degree v ≤ T <;> simp [hadj, hdu, hdv, huw]
      · simp [huw, hvw]
    simp_rw [hpair, sum_add_distrib]
    congr 1
    · rw [sum_eq_single w (fun u _ hu ↦ by simp [hu]) (fun h ↦ absurd (Finset.mem_univ w) h)]
      simp
    · refine sum_congr rfl fun u _ ↦ ?_
      rw [sum_eq_single w (fun v _ hv ↦ by simp [hv]) (fun h ↦ absurd (Finset.mem_univ w) h)]
      simp
  rw [hsplit]
  have hcomb : (∑ v : Fin n, if G.Adj w v ∧ G.degree w ≤ T then
        (if G.degree v ≤ T then (1 / 2 : ℝ) else 1) else 0) +
      (∑ u : Fin n, if G.Adj u w ∧ G.degree u ≤ T then
        (if G.degree w ≤ T then (1 / 2 : ℝ) else 1) else 0) =
      ∑ u : Fin n, if G.Adj w u ∧ (G.degree w ≤ T ∨ G.degree u ≤ T) then (1 : ℝ) else 0 := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun u _ ↦ ?_
    simp only [G.adj_comm u w]
    by_cases hadj : G.Adj w u <;> by_cases hdw : G.degree w ≤ T <;>
      by_cases hdu : G.degree u ≤ T <;> simp [hadj, hdw, hdu]
    norm_num
  rw [hcomb, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  rfl

/-- Repeat an `Option`-returning oracle program up to `K` times, returning the first `some w`. -/
def repeatOption {n : ℕ} (prog : ProbOracleComp (adjListSpec n) (Option (Fin n))) :
    ℕ → ProbOracleComp (adjListSpec n) (Option (Fin n))
  | 0 => pure none
  | K + 1 => do
      let r ← prog
      match r with
      | some w => pure (some w)
      | none => repeatOption prog K

private theorem repeatOption_queryBounded {n Q : ℕ}
    {prog : ProbOracleComp (adjListSpec n) (Option (Fin n))} (hprog : prog.IsQueryBounded Q)
    (K : ℕ) : (repeatOption prog K).IsQueryBounded (K * Q) := by
  induction K with
  | zero => exact (OracleComp.IsCostBounded.pure none 0).mono (by omega)
  | succ K ih =>
    refine (hprog.bind (m := K * Q) fun r ↦ ?_).mono (by ring_nf; omega)
    cases r with
    | some w => exact .pure (some w) (K * Q)
    | none => exact ih

private theorem evalAdjList_repeatOption {n : ℕ} (O : (q : AdjListQuery n) → adjListSpec n q)
    (prog : ProbOracleComp (adjListSpec n) (Option (Fin n))) (K : ℕ) :
    let p := evalAdjList O prog
    (evalAdjList O (repeatOption prog K) none).toReal = (p none).toReal ^ K ∧
      ∀ w : Fin n, (1 - (p none).toReal) * (evalAdjList O (repeatOption prog K) (some w)).toReal =
        (1 - (p none).toReal ^ K) * (p (some w)).toReal := by
  intro p
  induction K with
  | zero =>
    refine ⟨by simp [repeatOption, evalAdjList_pure], fun w ↦ by
      simp [repeatOption, evalAdjList_pure, PMF.pure_apply]⟩
  | succ K ih =>
    have hnone_rec : (evalAdjList O (repeatOption prog (K + 1)) none).toReal =
        (p none).toReal * (evalAdjList O (repeatOption prog K) none).toReal := by
      simp only [repeatOption, evalAdjList_bind]
      rw [pmf_bind_toReal_adj, Fintype.sum_option]
      have h0 : ∑ w : Fin n, (p (some w)).toReal * (evalAdjList O (pure (some w)) none).toReal =
          0 := sum_eq_zero fun w _ ↦ by simp [evalAdjList_pure, PMF.pure_apply]
      rw [h0, add_zero]
    have hsome_rec : ∀ w : Fin n, (evalAdjList O (repeatOption prog (K + 1)) (some w)).toReal =
        (p (some w)).toReal +
        (p none).toReal * (evalAdjList O (repeatOption prog K) (some w)).toReal := by
      intro w
      simp only [repeatOption, evalAdjList_bind]
      rw [pmf_bind_toReal_adj, Fintype.sum_option, add_comm]
      congr 1
      rw [sum_eq_single w]
      · simp [evalAdjList_pure, p]
      · intro u _ hu; simp [evalAdjList_pure, PMF.pure_apply, hu.symm]
      · intro h; exact absurd (Finset.mem_univ w) h
    refine ⟨?_, fun w ↦ ?_⟩
    · rw [hnone_rec, ih.1, pow_succ']
    · rw [hsome_rec w, mul_add, ← mul_assoc, mul_comm (1 - (p none).toReal) (p none).toReal,
        mul_assoc, ih.2 w]
      ring

/-- Execute a list of `(T, K)` rejection-sampling scales in sequence, returning the first
`some w`. -/
def runScaleList (n : ℕ) (hn : 0 < n) :
    List (ℕ × ℕ) → ProbOracleComp (adjListSpec n) (Option (Fin n))
  | [] => pure none
  | (T, K) :: rest => do
      let r ← repeatOption (sampleLightAttempt n hn T) K
      match r with
      | some w => pure (some w)
      | none => runScaleList n hn rest

private theorem runScaleList_queryBounded (n : ℕ) (hn : 0 < n) (scales : List (ℕ × ℕ)) :
    (runScaleList n hn scales).IsQueryBounded (3 * (scales.map Prod.snd).sum) := by
  induction scales with
  | nil => exact (OracleComp.IsCostBounded.pure none 0).mono (by simp)
  | cons hd tl ih =>
    rcases hd with ⟨T, K⟩
    simp only [runScaleList, List.map_cons, List.sum_cons]
    refine ((repeatOption_queryBounded (sampleLightAttempt_queryBounded n hn T) K).bind
      (m := 3 * (tl.map Prod.snd).sum) fun r ↦ ?_).mono (by ring_nf; omega)
    cases r with
    | some w => exact .pure (some w) (3 * (tl.map Prod.snd).sum)
    | none => exact ih

private theorem evalAdjList_runScaleList_append (n : ℕ) (hn : 0 < n)
    (O : (q : AdjListQuery n) → adjListSpec n q) (L₁ L₂ : List (ℕ × ℕ)) :
    let p₁ := evalAdjList O (runScaleList n hn L₁)
    let p₂ := evalAdjList O (runScaleList n hn L₂)
    (evalAdjList O (runScaleList n hn (L₁ ++ L₂)) none).toReal =
      (p₁ none).toReal * (p₂ none).toReal ∧
    ∀ w : Fin n, (evalAdjList O (runScaleList n hn (L₁ ++ L₂)) (some w)).toReal =
      (p₁ (some w)).toReal + (p₁ none).toReal * (p₂ (some w)).toReal := by
  induction L₁ with
  | nil =>
    refine ⟨by simp [runScaleList, evalAdjList_pure],
      fun w ↦ by simp [runScaleList, evalAdjList_pure, PMF.pure_apply]⟩
  | cons hd tl ih =>
    rcases hd with ⟨T, K⟩
    intro p₁ p₂
    set q := evalAdjList O (repeatOption (sampleLightAttempt n hn T) K)
    have hstep_none : ∀ L : List (ℕ × ℕ),
        (evalAdjList O (runScaleList n hn ((T, K) :: L)) none).toReal =
        (q none).toReal * (evalAdjList O (runScaleList n hn L) none).toReal := fun L ↦ by
      simp only [runScaleList, evalAdjList_bind]
      rw [pmf_bind_toReal_adj, Fintype.sum_option]
      have h0 : ∑ w : Fin n, (q (some w)).toReal * (evalAdjList O (pure (some w)) none).toReal =
          0 := sum_eq_zero fun w _ ↦ by simp [evalAdjList_pure, PMF.pure_apply]
      rw [h0, add_zero]
    have hstep_some : ∀ (L : List (ℕ × ℕ)) (w : Fin n),
        (evalAdjList O (runScaleList n hn ((T, K) :: L)) (some w)).toReal =
        (q (some w)).toReal +
        (q none).toReal * (evalAdjList O (runScaleList n hn L) (some w)).toReal := fun L w ↦ by
      simp only [runScaleList, evalAdjList_bind]
      rw [pmf_bind_toReal_adj, Fintype.sum_option, add_comm]
      congr 1
      rw [sum_eq_single w]
      · simp [evalAdjList_pure, q]
      · intro u _ hu; simp [evalAdjList_pure, PMF.pure_apply, hu.symm]
      · intro h; exact absurd (Finset.mem_univ w) h
    refine ⟨?_, fun w ↦ ?_⟩
    · change (evalAdjList O (runScaleList n hn ((T, K) :: (tl ++ L₂))) none).toReal = _
      rw [hstep_none (tl ++ L₂), ih.1, hstep_none tl]
      ring
    · change (evalAdjList O (runScaleList n hn ((T, K) :: (tl ++ L₂))) (some w)).toReal = _
      rw [hstep_some (tl ++ L₂) w, ih.2 w, hstep_some tl w, hstep_none tl]
      ring

/-- Sub-distribution `\eta`-accuracy invariant for `Option (Fin n)` samplers. -/
private def IsEtaGood {n : ℕ} (p : PMF (Option (Fin n))) (μ : PMF (Fin n)) (η : ℝ) : Prop :=
  ∑ w : Fin n, |(p (some w)).toReal - (1 - (p none).toReal) * (μ w).toReal| ≤
    2 * η * (1 - (p none).toReal)

private theorem isEtaGood_single_scale {n : ℕ} (hn : 0 < n)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hE : 0 < G.edgeFinset.card)
    {O : (q : AdjListQuery n) → adjListSpec n q} (hO : IsValidAdjListOracle G O)
    {T : ℕ} (hT : 1 ≤ T) (K : ℕ) {η : ℝ}
    (hheavy : (∑ w : Fin n, ((G.degree w : ℝ) - (lightDeg G T w : ℝ))) ≤
      η * (2 * (G.edgeFinset.card : ℝ))) :
    let hEdbl : 0 < totalDoubledWeight (simpleGraphAdj G) := by
      rw [totalDoubledWeight_simpleGraphAdj]; omega
    IsEtaGood (evalAdjList O (repeatOption (sampleLightAttempt n hn T) K))
      (stationaryDist (simpleGraphAdj G) hEdbl) η := by
  intro hEdbl
  set p := evalAdjList O (sampleLightAttempt n hn T)
  set r := evalAdjList O (repeatOption (sampleLightAttempt n hn T) K)
  set μ := stationaryDist (simpleGraphAdj G) hEdbl
  have hrep := evalAdjList_repeatOption O (sampleLightAttempt n hn T) K
  have hp_sum : ∑ w : Fin n, (p (some w)).toReal = 1 - (p none).toReal := by
    have h := p.tsum_coe
    rw [tsum_fintype, Fintype.sum_option] at h
    have h1 := congrArg ENNReal.toReal h
    rw [ENNReal.toReal_add (PMF.apply_ne_top _ _)
      (ENNReal.sum_ne_top.mpr fun w _ ↦ PMF.apply_ne_top _ _),
      ENNReal.toReal_sum (fun w _ ↦ PMF.apply_ne_top _ _), ENNReal.toReal_one] at h1
    linarith
  have hp_nonneg : 0 ≤ 1 - (p none).toReal := by
    rw [← hp_sum]; exact sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
  have hr_none_le : (r none).toReal ≤ 1 := by
    rw [hrep.1]
    exact pow_le_one₀ ENNReal.toReal_nonneg (by linarith)
  have hS_eq : ∑ w : Fin n, (lightDeg G T w : ℝ) =
      (2 * (n : ℝ) * (T : ℝ)) * (1 - (p none).toReal) := by
    rw [← hp_sum, mul_sum]
    refine sum_congr rfl fun w _ ↦ ?_
    rw [evalAdjList_sampleLightAttempt_some hn hO hT w]
    have hden : (2 * (n : ℝ) * (T : ℝ)) ≠ 0 := by positivity
    field_simp [hden]
  have hD_eq : ∑ w : Fin n, (G.degree w : ℝ) = 2 * (G.edgeFinset.card : ℝ) := by
    exact_mod_cast SimpleGraph.sum_degrees_eq_twice_card_edges G
  have hDpos : (0 : ℝ) < 2 * (G.edgeFinset.card : ℝ) := by positivity
  by_cases hsucc0 : 1 - (p none).toReal = 0
  · have hpn1 : (p none).toReal = 1 := by linarith
    have hrn1 : (r none).toReal = 1 := by rw [hrep.1, hpn1, one_pow]
    have hr_some0 : ∀ w : Fin n, (r (some w)).toReal = 0 := by
      have htot : (r none).toReal + ∑ w : Fin n, (r (some w)).toReal = 1 := by
        have h := r.tsum_coe
        rw [tsum_fintype, Fintype.sum_option] at h
        have h1 := congrArg ENNReal.toReal h
        rwa [ENNReal.toReal_add (PMF.apply_ne_top _ _)
          (ENNReal.sum_ne_top.mpr fun w _ ↦ PMF.apply_ne_top _ _),
          ENNReal.toReal_sum (fun w _ ↦ PMF.apply_ne_top _ _), ENNReal.toReal_one] at h1
      have hsum0 : ∑ w : Fin n, (r (some w)).toReal = 0 := by linarith
      intro w
      exact (sum_eq_zero_iff_of_nonneg fun _ _ ↦ ENNReal.toReal_nonneg).mp
        hsum0 w (Finset.mem_univ w)
    unfold IsEtaGood
    simp [hrn1, hr_some0]
  · have hsucc_pos : 0 < 1 - (p none).toReal := lt_of_le_of_ne hp_nonneg (Ne.symm hsucc0)
    have hS_pos : 0 < ∑ w : Fin n, (lightDeg G T w : ℝ) := by rw [hS_eq]; positivity
    have hS_le_D : ∑ w : Fin n, (lightDeg G T w : ℝ) ≤ 2 * (G.edgeFinset.card : ℝ) := by
      rw [← hD_eq]
      exact sum_le_sum fun w _ ↦ by exact_mod_cast lightDeg_le_degree G T w
    set S := ∑ w : Fin n, (lightDeg G T w : ℝ)
    set D := 2 * (G.edgeFinset.card : ℝ)
    have hr_some : ∀ w : Fin n,
        (r (some w)).toReal = (1 - (r none).toReal) * ((lightDeg G T w : ℝ) / S) := by
      intro w
      have h1 := hrep.2 w
      rw [← hrep.1, evalAdjList_sampleLightAttempt_some hn hO hT w] at h1
      have h2 : (lightDeg G T w : ℝ) / (2 * (n : ℝ) * (T : ℝ)) =
          (1 - (p none).toReal) * ((lightDeg G T w : ℝ) / S) := by
        have hden : (2 * (n : ℝ) * (T : ℝ)) ≠ 0 := by positivity
        have hS_ne : S ≠ 0 := hS_pos.ne'
        rw [show S = 2 * (n : ℝ) * (T : ℝ) * (1 - (p none).toReal) from hS_eq]
        field_simp [hden, hsucc_pos.ne']
      rw [h2] at h1
      have h3 : (1 - (p none).toReal) * (r (some w)).toReal =
          (1 - (p none).toReal) * ((1 - (r none).toReal) * ((lightDeg G T w : ℝ) / S)) := by
        linarith
      exact mul_left_cancel₀ hsucc_pos.ne' h3
    have hμ_eq : ∀ w : Fin n, (μ w).toReal = (G.degree w : ℝ) / D := fun w ↦ by
      simp only [μ, stationaryDist_toReal, degWeight_eq, rowDeg_simpleGraphAdj,
        totalDoubledWeight_simpleGraphAdj, D]
      push_cast; rfl
    have hcond_l1 : ∑ w : Fin n, |(lightDeg G T w : ℝ) / S - (G.degree w : ℝ) / D| ≤ 2 * η := by
      have hpt : ∀ w : Fin n,
          |(lightDeg G T w : ℝ) / S - (G.degree w : ℝ) / D| ≤
          (lightDeg G T w : ℝ) * (1 / S - 1 / D) +
            ((G.degree w : ℝ) - (lightDeg G T w : ℝ)) / D := by
        intro w
        have hrew : (lightDeg G T w : ℝ) / S - (G.degree w : ℝ) / D =
            (lightDeg G T w : ℝ) * (1 / S - 1 / D) -
              ((G.degree w : ℝ) - (lightDeg G T w : ℝ)) / D := by ring
        rw [hrew]
        have ha : 0 ≤ (lightDeg G T w : ℝ) * (1 / S - 1 / D) := by
          refine mul_nonneg (Nat.cast_nonneg _) ?_
          rw [sub_nonneg]
          exact one_div_le_one_div_of_le hS_pos hS_le_D
        have hb : 0 ≤ ((G.degree w : ℝ) - (lightDeg G T w : ℝ)) / D := by
          refine div_nonneg ?_ hDpos.le
          have hle : (lightDeg G T w : ℝ) ≤ (G.degree w : ℝ) := by
            exact_mod_cast lightDeg_le_degree G T w
          linarith
        exact (abs_sub _ _).trans (by rw [abs_of_nonneg ha, abs_of_nonneg hb])
      calc ∑ w : Fin n, |(lightDeg G T w : ℝ) / S - (G.degree w : ℝ) / D|
          ≤ ∑ w : Fin n, ((lightDeg G T w : ℝ) * (1 / S - 1 / D) +
              ((G.degree w : ℝ) - (lightDeg G T w : ℝ)) / D) := sum_le_sum fun w _ ↦ hpt w
        _ = S * (1 / S - 1 / D) +
              (∑ w : Fin n, ((G.degree w : ℝ) - (lightDeg G T w : ℝ))) / D := by
            rw [sum_add_distrib, ← sum_mul, ← sum_div]
        _ = 2 * ((D - S) / D) := by
            have hsub : ∑ w : Fin n, ((G.degree w : ℝ) - (lightDeg G T w : ℝ)) = D - S := by
              rw [sum_sub_distrib, hD_eq]
            rw [hsub]
            field_simp [hS_pos.ne', hDpos.ne']
            ring
        _ ≤ 2 * η := by
            have hsub : D - S = ∑ w : Fin n, ((G.degree w : ℝ) - (lightDeg G T w : ℝ)) := by
              rw [sum_sub_distrib, hD_eq]
            rw [hsub, mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 2), div_le_iff₀ hDpos]
            exact hheavy
    unfold IsEtaGood
    have hpull : ∑ w : Fin n, |(r (some w)).toReal - (1 - (r none).toReal) * (μ w).toReal| =
        (1 - (r none).toReal) *
          ∑ w : Fin n, |(lightDeg G T w : ℝ) / S - (G.degree w : ℝ) / D| := by
      rw [mul_sum]
      refine sum_congr rfl fun w _ ↦ ?_
      rw [hr_some w, hμ_eq w, ← mul_sub, abs_mul, abs_of_nonneg (by linarith)]
    rw [hpull]
    have hnn : 0 ≤ 1 - (r none).toReal := by linarith
    nlinarith

private theorem isEtaGood_runScaleList {n : ℕ} (hn : 0 < n)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hE : 0 < G.edgeFinset.card)
    {O : (q : AdjListQuery n) → adjListSpec n q} (hO : IsValidAdjListOracle G O)
    {η : ℝ} (scales : List (ℕ × ℕ))
    (hscales : ∀ p ∈ scales, 1 ≤ p.1 ∧
      (∑ w : Fin n, ((G.degree w : ℝ) - (lightDeg G p.1 w : ℝ))) ≤
        η * (2 * (G.edgeFinset.card : ℝ))) :
    let hEdbl : 0 < totalDoubledWeight (simpleGraphAdj G) := by
      rw [totalDoubledWeight_simpleGraphAdj]; omega
    IsEtaGood (evalAdjList O (runScaleList n hn scales))
      (stationaryDist (simpleGraphAdj G) hEdbl) η := by
  intro hEdbl
  set μ := stationaryDist (simpleGraphAdj G) hEdbl
  induction scales with
  | nil =>
    unfold IsEtaGood
    simp [runScaleList, evalAdjList_pure, PMF.pure_apply]
  | cons hd tl ih =>
    rcases hd with ⟨T, K⟩
    have hhd := hscales (T, K) (List.mem_cons_self ..)
    have htl := ih fun p hp ↦ hscales p (List.mem_cons_of_mem _ hp)
    have h1 := isEtaGood_single_scale hn hE hO hhd.1 K hhd.2
    have hcomp := evalAdjList_runScaleList_append n hn O [(T, K)] tl
    have hsingle_eq : evalAdjList O (runScaleList n hn [(T, K)]) =
        evalAdjList O (repeatOption (sampleLightAttempt n hn T) K) := by
      simp only [runScaleList, evalAdjList_bind]
      refine pmf_ofReal_eq_adj fun z ↦ ?_
      rw [pmf_bind_toReal_adj, Fintype.sum_option]
      cases z with
      | none =>
        have h0 : ∑ w : Fin n, (evalAdjList O (repeatOption (sampleLightAttempt n hn T) K)
            (some w)).toReal * (evalAdjList O (pure (some w)) none).toReal = 0 :=
          sum_eq_zero fun w _ ↦ by simp [evalAdjList_pure, PMF.pure_apply]
        rw [h0, add_zero, evalAdjList_pure]
        simp
      | some w =>
        have hnone0 : (evalAdjList O (pure none : ProbOracleComp (adjListSpec n) (Option (Fin n)))
            (some w)).toReal = 0 := by simp [evalAdjList_pure, PMF.pure_apply]
        rw [hnone0, mul_zero, zero_add, sum_eq_single w]
        · simp [evalAdjList_pure]
        · intro u _ hu; simp [evalAdjList_pure, PMF.pure_apply, hu.symm]
        · intro h; exact absurd (Finset.mem_univ w) h
    set p₁ := evalAdjList O (repeatOption (sampleLightAttempt n hn T) K)
    set p₂ := evalAdjList O (runScaleList n hn tl)
    have happ_none : (evalAdjList O (runScaleList n hn ((T, K) :: tl)) none).toReal =
        (p₁ none).toReal * (p₂ none).toReal := by
      simpa [hsingle_eq] using hcomp.1
    have happ_some : ∀ w : Fin n,
        (evalAdjList O (runScaleList n hn ((T, K) :: tl)) (some w)).toReal =
        (p₁ (some w)).toReal + (p₁ none).toReal * (p₂ (some w)).toReal := fun w ↦ by
      simpa [hsingle_eq] using hcomp.2 w
    unfold IsEtaGood at h1 htl ⊢
    rw [happ_none]
    have htri : ∑ w : Fin n,
        |(evalAdjList O (runScaleList n hn ((T, K) :: tl)) (some w)).toReal -
          (1 - (p₁ none).toReal * (p₂ none).toReal) * (μ w).toReal| ≤
        (∑ w : Fin n, |(p₁ (some w)).toReal - (1 - (p₁ none).toReal) * (μ w).toReal|) +
        (p₁ none).toReal *
          ∑ w : Fin n, |(p₂ (some w)).toReal - (1 - (p₂ none).toReal) * (μ w).toReal| := by
      rw [mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun w _ ↦ ?_
      rw [happ_some w]
      have hrew : (p₁ (some w)).toReal + (p₁ none).toReal * (p₂ (some w)).toReal -
          (1 - (p₁ none).toReal * (p₂ none).toReal) * (μ w).toReal =
          ((p₁ (some w)).toReal - (1 - (p₁ none).toReal) * (μ w).toReal) +
          (p₁ none).toReal * ((p₂ (some w)).toReal - (1 - (p₂ none).toReal) * (μ w).toReal) := by
        ring
      rw [hrew]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    have hmul : (p₁ none).toReal *
        ∑ w : Fin n, |(p₂ (some w)).toReal - (1 - (p₂ none).toReal) * (μ w).toReal| ≤
        (p₁ none).toReal * (2 * η * (1 - (p₂ none).toReal)) :=
      mul_le_mul_of_nonneg_left htl ENNReal.toReal_nonneg
    nlinarith

/-- Number of geometric scales `J = ⌊log₂ √(n η)⌋₊` (or `0` when `n η < 1`). -/
noncomputable def samplerMaxScale (n : ℕ) (η : ℝ) : ℕ :=
  if 1 ≤ (n : ℝ) * η then ⌊Real.logb 2 (Real.sqrt ((n : ℝ) * η))⌋₊ else 0

/-- Degree threshold `T_j = ⌈n / 2^j⌉₊` at scale `j`. -/
noncomputable def samplerThreshold (n j : ℕ) : ℕ :=
  ⌈(n : ℝ) / (2 : ℝ) ^ j⌉₊

/-- Attempt count `K_j = ⌈64 log(1/η) / η⌉₊ * 2^j` at scale `j`. -/
noncomputable def samplerAttempts (η : ℝ) (j : ℕ) : ℕ :=
  ⌈(64 : ℝ) * Real.log (1 / η) / η⌉₊ * 2 ^ j

/-- The full schedule of `(T_j, K_j)` scales for `j = 0, ..., J`. -/
noncomputable def samplerScales (n : ℕ) (η : ℝ) : List (ℕ × ℕ) :=
  (List.range (samplerMaxScale n η + 1)).map fun j ↦ (samplerThreshold n j, samplerAttempts η j)

/-- Multi-scale near-uniform degree-proportional vertex sampler (`O_η(√n)` queries):
runs `samplerScales n η` and falls back to `⟨0, hn⟩` if all scales return `none`. -/
noncomputable def sampleNearUniformVertex (n : ℕ) (hn : 0 < n) (η : ℝ) :
    ProbOracleComp (adjListSpec n) (Fin n) := do
  let r ← runScaleList n hn (samplerScales n η)
  pure (r.getD ⟨0, hn⟩)

theorem sampleNearUniformVertex_queryBounded (n : ℕ) (hn : 0 < n) {η : ℝ} (hη0 : 0 < η)
    (hη1 : η ≤ 1 / 2) :
    (sampleNearUniformVertex n hn η).IsQueryBounded
      (6 * ⌈(64 : ℝ) * Real.log (1 / η) / η⌉₊ * ⌈Real.sqrt n⌉₊) := by
  unfold sampleNearUniformVertex
  have hsum_pow : ∀ J : ℕ, ((List.range (J + 1)).map (fun j ↦ 2 ^ j)).sum = 2 ^ (J + 1) - 1 := by
    intro J
    induction J with
    | zero => simp
    | succ J ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      have h1 : 1 ≤ 2 ^ (J + 1) := Nat.one_le_two_pow
      rw [pow_succ]; omega
  have hscale_sum : ((samplerScales n η).map Prod.snd).sum =
      ⌈(64 : ℝ) * Real.log (1 / η) / η⌉₊ * (2 ^ (samplerMaxScale n η + 1) - 1) := by
    unfold samplerScales samplerAttempts
    rw [List.map_map]
    have hmap_mul : ∀ (c : ℕ) (l : List ℕ),
        (l.map fun j ↦ c * 2 ^ j).sum = c * (l.map fun j ↦ 2 ^ j).sum := by
      intro c l
      induction l with
      | nil => simp
      | cons a tl ih => simp [ih, mul_add]
    exact (hmap_mul _ _).trans (by rw [hsum_pow])
  have hpow_le : 2 ^ (samplerMaxScale n η + 1) - 1 ≤ 2 * ⌈Real.sqrt n⌉₊ := by
    have hsqn : 1 ≤ ⌈Real.sqrt n⌉₊ := Nat.ceil_pos.mpr (Real.sqrt_pos.mpr (by exact_mod_cast hn))
    unfold samplerMaxScale
    split_ifs with h1
    · have hlog_nn : 0 ≤ Real.logb 2 (Real.sqrt ((n : ℝ) * η)) :=
        Real.logb_nonneg (by norm_num) (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt h1)
      have hfl : (⌊Real.logb 2 (Real.sqrt ((n : ℝ) * η))⌋₊ : ℝ) ≤
          Real.logb 2 (Real.sqrt ((n : ℝ) * η)) := Nat.floor_le hlog_nn
      have h2J : ((2 ^ ⌊Real.logb 2 (Real.sqrt ((n : ℝ) * η))⌋₊ : ℕ) : ℝ) ≤ Real.sqrt n := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
        calc (2 : ℝ) ^ (⌊Real.logb 2 (Real.sqrt ((n : ℝ) * η))⌋₊ : ℝ)
            ≤ (2 : ℝ) ^ Real.logb 2 (Real.sqrt ((n : ℝ) * η)) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hfl
          _ = Real.sqrt ((n : ℝ) * η) :=
              Real.rpow_logb (by norm_num) (by norm_num) (Real.sqrt_pos.mpr (by positivity))
          _ ≤ Real.sqrt n := Real.sqrt_le_sqrt (by nlinarith)
      have h2J_le : 2 ^ ⌊Real.logb 2 (Real.sqrt ((n : ℝ) * η))⌋₊ ≤ ⌈Real.sqrt n⌉₊ :=
        Nat.le_ceil _ |> fun h ↦ by exact_mod_cast h2J.trans h
      rw [pow_succ]; omega
    · simp; omega
  refine ((runScaleList_queryBounded n hn (samplerScales n η)).bind fun _ ↦ .pure _ 0).mono ?_
  rw [add_zero, hscale_sum]
  calc 3 * (⌈(64 : ℝ) * Real.log (1 / η) / η⌉₊ * (2 ^ (samplerMaxScale n η + 1) - 1))
      ≤ 3 * (⌈(64 : ℝ) * Real.log (1 / η) / η⌉₊ * (2 * ⌈Real.sqrt n⌉₊)) := by gcongr
    _ = 6 * ⌈(64 : ℝ) * Real.log (1 / η) / η⌉₊ * ⌈Real.sqrt n⌉₊ := by ring

/-- **Accuracy theorem for `sampleNearUniformVertex`**: on any simple graph `G` on `Fin n` (`n ≥ 2`)
without isolated vertices, and against any valid adversarial adjacency-list oracle `O`, the output
distribution is within total variation distance `2 η` of `stationaryDist (simpleGraphAdj G) hE`. -/
theorem sampleNearUniformVertex_dist_le {n : ℕ} (hn : 2 ≤ n)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hnoiso : ∀ v : Fin n, 0 < G.degree v)
    {O : (q : AdjListQuery n) → adjListSpec n q} (hO : IsValidAdjListOracle G O)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 2) :
    let hn0 : 0 < n := by omega
    let hEdbl : 0 < totalDoubledWeight (simpleGraphAdj G) := by
      rw [totalDoubledWeight_simpleGraphAdj]
      have hsum : n ≤ ∑ v : Fin n, G.degree v := by
        calc n = ∑ _v : Fin n, 1 := by simp
          _ ≤ ∑ v : Fin n, G.degree v := sum_le_sum fun v _ ↦ hnoiso v
      rw [SimpleGraph.sum_degrees_eq_twice_card_edges] at hsum; omega
    dist (evalAdjList O (sampleNearUniformVertex n hn0 η))
      (stationaryDist (simpleGraphAdj G) hEdbl) ≤ 2 * η := by
  intro hn0 hEdbl
  set m := G.edgeFinset.card
  have hm_ge : n ≤ 2 * m := by
    have hsum : n ≤ ∑ v : Fin n, G.degree v := by
      calc n = ∑ _v : Fin n, 1 := by simp
        _ ≤ ∑ v : Fin n, G.degree v := sum_le_sum fun v _ ↦ hnoiso v
    rwa [SimpleGraph.sum_degrees_eq_twice_card_edges] at hsum
  have hm_pos : 0 < m := by omega
  set J := samplerMaxScale n η
  set μ := stationaryDist (simpleGraphAdj G) hEdbl
  -- Find largest j* ≤ J with j* = 0 ∨ √(2m / η) ≤ samplerThreshold n j*
  let goodSet : Finset ℕ := (range (J + 1)).filter fun j ↦
    j = 0 ∨ Real.sqrt (2 * (m : ℝ) / η) ≤ (samplerThreshold n j : ℝ)
  have h0_mem : 0 ∈ goodSet := by simp [goodSet]
  set jstar := goodSet.max' ⟨0, h0_mem⟩
  have hjstar_mem : jstar ∈ goodSet := Finset.max'_mem goodSet ⟨0, h0_mem⟩
  have hjstar_le_J : jstar ≤ J := by
    have := (mem_filter.mp hjstar_mem).1; simp only [Finset.mem_range] at this; omega
  have hT_pos : ∀ j : ℕ, 1 ≤ samplerThreshold n j := fun j ↦
    Nat.ceil_pos.mpr (by positivity)
  have hT_anti : ∀ {j₁ j₂ : ℕ}, j₁ ≤ j₂ → samplerThreshold n j₂ ≤ samplerThreshold n j₁ := by
    intro j₁ j₂ hle
    exact Nat.ceil_mono (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ (by norm_num) hle))
  have hheavy_le : ∀ j ≤ jstar,
      (∑ w : Fin n, ((G.degree w : ℝ) - (lightDeg G (samplerThreshold n j) w : ℝ))) ≤
        η * (2 * (m : ℝ)) := by
    intro j hj
    by_cases hj0 : j = 0
    · subst hj0
      have hT0 : n ≤ samplerThreshold n 0 := by simp [samplerThreshold]
      have hzero : ∑ w : Fin n, ((G.degree w : ℝ) - (lightDeg G (samplerThreshold n 0) w : ℝ)) =
          0 := sum_eq_zero fun w _ ↦ by rw [lightDeg_eq_degree_of_ge G hT0 w, sub_self]
      rw [hzero]; positivity
    · have hjstar_ne0 : jstar ≠ 0 := by omega
      have hge_star : Real.sqrt (2 * (m : ℝ) / η) ≤ (samplerThreshold n jstar : ℝ) :=
        ((mem_filter.mp hjstar_mem).2).resolve_left hjstar_ne0
      have hge_j : Real.sqrt (2 * (m : ℝ) / η) ≤ (samplerThreshold n j : ℝ) :=
        hge_star.trans (by exact_mod_cast hT_anti hj)
      have hsq : 2 * (m : ℝ) / η ≤ (samplerThreshold n j : ℝ) ^ 2 := by
        have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hge_j 2
        rwa [Real.sq_sqrt (by positivity)] at this
      have hstep := sum_degree_sub_lightDeg_le G (hT_pos j)
      refine hstep.trans ?_
      have hTpos : (0 : ℝ) < (samplerThreshold n j : ℝ) ^ 2 := by
        have := hT_pos j; positivity
      rw [div_le_iff₀ hTpos]
      have hmul : 2 * (m : ℝ) ≤ η * (samplerThreshold n j : ℝ) ^ 2 := by
        linarith [(div_le_iff₀ hη0).mp hsq]
      nlinarith
  -- Split scales into prefix (0..jstar) and suffix (jstar+1..J)
  let pref := (List.range (jstar + 1)).map fun j ↦ (samplerThreshold n j, samplerAttempts η j)
  let suff := ((List.range (J - jstar)).map (· + (jstar + 1))).map
    fun j ↦ (samplerThreshold n j, samplerAttempts η j)
  have hsplit_scales : samplerScales n η = pref ++ suff := by
    unfold samplerScales pref suff
    rw [← List.map_append]
    congr 1
    have hrange : List.range (J + 1) =
        List.range (jstar + 1) ++ (List.range (J - jstar)).map (· + (jstar + 1)) := by
      have heq : J + 1 = (jstar + 1) + (J - jstar) := by omega
      rw [heq, List.range_add]
      congr 1; simp [add_comm]
    exact hrange
  have hpref_good : IsEtaGood (evalAdjList O (runScaleList n hn0 pref)) μ η := by
    refine isEtaGood_runScaleList hn0 hm_pos hO pref ?_
    intro p hp
    rw [List.mem_map] at hp
    obtain ⟨j, hj, rfl⟩ := hp
    rw [List.mem_range] at hj
    exact ⟨hT_pos j, hheavy_le j (by omega)⟩
  -- Bound failure probability of prefix by η via the single scale jstar
  have hfail_pref : (evalAdjList O (runScaleList n hn0 pref) none).toReal ≤ η := by
    have hpref_split : pref =
        ((List.range jstar).map fun j ↦ (samplerThreshold n j, samplerAttempts η j)) ++
        [(samplerThreshold n jstar, samplerAttempts η jstar)] := by
      unfold pref
      rw [List.range_succ, List.map_append]
      rfl
    rw [hpref_split]
    have happ := evalAdjList_runScaleList_append n hn0 O
      ((List.range jstar).map fun j ↦ (samplerThreshold n j, samplerAttempts η j))
      [(samplerThreshold n jstar, samplerAttempts η jstar)]
    rw [happ.1]
    have hle1 : (evalAdjList O (runScaleList n hn0 ((List.range jstar).map
        fun j ↦ (samplerThreshold n j, samplerAttempts η j))) none).toReal ≤ 1 := by
      have h := PMF.coe_le_one (evalAdjList O (runScaleList n hn0 ((List.range jstar).map
        fun j ↦ (samplerThreshold n j, samplerAttempts η j)))) none
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using h)
    have hsingle_none : (evalAdjList O (runScaleList n hn0
        [(samplerThreshold n jstar, samplerAttempts η jstar)]) none).toReal =
        (evalAdjList O (sampleLightAttempt n hn0 (samplerThreshold n jstar)) none).toReal ^
          (samplerAttempts η jstar) := by
      have h1 : (evalAdjList O (runScaleList n hn0
          [(samplerThreshold n jstar, samplerAttempts η jstar)]) none).toReal =
          (evalAdjList O (repeatOption (sampleLightAttempt n hn0 (samplerThreshold n jstar))
            (samplerAttempts η jstar)) none).toReal := by
        simp only [runScaleList, evalAdjList_bind]
        rw [pmf_bind_toReal_adj, Fintype.sum_option]
        have h0 : ∑ w : Fin n,
            (evalAdjList O (repeatOption (sampleLightAttempt n hn0 (samplerThreshold n jstar))
              (samplerAttempts η jstar)) (some w)).toReal *
              (evalAdjList O (pure (some w)) none).toReal = 0 :=
          sum_eq_zero fun w _ ↦ by simp [evalAdjList_pure, PMF.pure_apply]
        rw [h0, add_zero, evalAdjList_pure]
        simp
      rw [h1]
      exact (evalAdjList_repeatOption O (sampleLightAttempt n hn0 (samplerThreshold n jstar))
        (samplerAttempts η jstar)).1
    have hfail_star : (evalAdjList O (sampleLightAttempt n hn0 (samplerThreshold n jstar))
        none).toReal ^ (samplerAttempts η jstar) ≤ η := by
      set T := samplerThreshold n jstar
      set K := samplerAttempts η jstar
      set p := evalAdjList O (sampleLightAttempt n hn0 T)
      have hp_succ : (1 - η) * (m : ℝ) / ((n : ℝ) * (T : ℝ)) ≤ 1 - (p none).toReal := by
        have hsum : 1 - (p none).toReal = ∑ w : Fin n, (p (some w)).toReal := by
          have h := p.tsum_coe
          rw [tsum_fintype, Fintype.sum_option] at h
          have h1 := congrArg ENNReal.toReal h
          rw [ENNReal.toReal_add (PMF.apply_ne_top _ _)
            (ENNReal.sum_ne_top.mpr fun w _ ↦ PMF.apply_ne_top _ _),
            ENNReal.toReal_sum (fun w _ ↦ PMF.apply_ne_top _ _), ENNReal.toReal_one] at h1
          linarith
        rw [hsum]
        have heq : ∑ w : Fin n, (p (some w)).toReal =
            (∑ w : Fin n, (lightDeg G T w : ℝ)) / (2 * (n : ℝ) * (T : ℝ)) := by
          rw [sum_div]
          exact sum_congr rfl fun w _ ↦ evalAdjList_sampleLightAttempt_some hn0 hO (hT_pos jstar) w
        rw [heq]
        have hD_eq : ∑ w : Fin n, (G.degree w : ℝ) = 2 * (m : ℝ) := by
          exact_mod_cast SimpleGraph.sum_degrees_eq_twice_card_edges G
        have hlight_lb : (1 - η) * (2 * (m : ℝ)) ≤ ∑ w : Fin n, (lightDeg G T w : ℝ) := by
          have hh := hheavy_le jstar le_rfl
          rw [sum_sub_distrib, hD_eq] at hh
          linarith
        have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT_pos jstar
        have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn0
        calc (1 - η) * (m : ℝ) / ((n : ℝ) * (T : ℝ))
            = (1 - η) * (2 * (m : ℝ)) / (2 * (n : ℝ) * (T : ℝ)) := by ring
          _ ≤ (∑ w : Fin n, (lightDeg G T w : ℝ)) / (2 * (n : ℝ) * (T : ℝ)) :=
              div_le_div_of_nonneg_right hlight_lb (by positivity)
      have h2j_le_n : (2 : ℝ) ^ jstar ≤ (n : ℝ) := by
        have h2J_le_n : (2 : ℝ) ^ J ≤ (n : ℝ) := by
          unfold J samplerMaxScale
          split_ifs with h1
          · have hlog_nn : 0 ≤ Real.logb 2 (Real.sqrt ((n : ℝ) * η)) :=
              Real.logb_nonneg (by norm_num) (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt h1)
            have hfl := Nat.floor_le hlog_nn
            rw [← Real.rpow_natCast]
            calc (2 : ℝ) ^ (⌊Real.logb 2 (Real.sqrt ((n : ℝ) * η))⌋₊ : ℝ)
                ≤ (2 : ℝ) ^ Real.logb 2 (Real.sqrt ((n : ℝ) * η)) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) hfl
              _ = Real.sqrt ((n : ℝ) * η) :=
                  Real.rpow_logb (by norm_num) (by norm_num) (Real.sqrt_pos.mpr (by positivity))
              _ ≤ (n : ℝ) := by
                  have hsq : Real.sqrt ((n : ℝ) * η) ≤ Real.sqrt ((n : ℝ) ^ 2) :=
                    Real.sqrt_le_sqrt (by nlinarith)
                  rwa [Real.sqrt_sq (by positivity)] at hsq
          · simp only [pow_zero, Nat.one_le_cast]; exact hn0
        exact (pow_le_pow_right₀ (by norm_num) hjstar_le_J).trans h2J_le_n
      have hT_le : (T : ℝ) ≤ 2 * (n : ℝ) / (2 : ℝ) ^ jstar := by
        have h1 : (T : ℝ) < (n : ℝ) / (2 : ℝ) ^ jstar + 1 :=
          Nat.ceil_lt_add_one (by positivity)
        have h2 : (1 : ℝ) ≤ (n : ℝ) / (2 : ℝ) ^ jstar :=
          (one_le_div (by positivity)).mpr h2j_le_n
        have h3 : (n : ℝ) / (2 : ℝ) ^ jstar + (n : ℝ) / (2 : ℝ) ^ jstar =
            2 * (n : ℝ) / (2 : ℝ) ^ jstar := by ring
        linarith
      have hratio : η / 16 ≤ (2 : ℝ) ^ jstar * ((m : ℝ) / ((n : ℝ) * (T : ℝ))) := by
        have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT_pos jstar
        have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn0
        have hbase : ((2 : ℝ) ^ jstar) ^ 2 * (m : ℝ) / (2 * (n : ℝ) ^ 2) ≤
            (2 : ℝ) ^ jstar * ((m : ℝ) / ((n : ℝ) * (T : ℝ))) := by
          have h1 : (n : ℝ) * (T : ℝ) ≤ (n : ℝ) * (2 * (n : ℝ) / (2 : ℝ) ^ jstar) :=
            mul_le_mul_of_nonneg_left hT_le hnpos.le
          have h2 : (m : ℝ) / ((n : ℝ) * (2 * (n : ℝ) / (2 : ℝ) ^ jstar)) ≤
              (m : ℝ) / ((n : ℝ) * (T : ℝ)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) h1
          have h3 : (2 : ℝ) ^ jstar * ((m : ℝ) / ((n : ℝ) * (2 * (n : ℝ) / (2 : ℝ) ^ jstar))) =
              ((2 : ℝ) ^ jstar) ^ 2 * (m : ℝ) / (2 * (n : ℝ) ^ 2) := by
            have h2ne : (2 : ℝ) ^ jstar ≠ 0 := by positivity
            field_simp [hnpos.ne', h2ne]
          calc ((2 : ℝ) ^ jstar) ^ 2 * (m : ℝ) / (2 * (n : ℝ) ^ 2)
              = (2 : ℝ) ^ jstar * ((m : ℝ) / ((n : ℝ) * (2 * (n : ℝ) / (2 : ℝ) ^ jstar))) := h3.symm
            _ ≤ (2 : ℝ) ^ jstar * ((m : ℝ) / ((n : ℝ) * (T : ℝ))) :=
                mul_le_mul_of_nonneg_left h2 (by positivity)
        by_cases hlt : jstar < J
        · have hnot_mem : jstar + 1 ∉ goodSet := fun hmem ↦ by
            have hle := Finset.le_max' goodSet (jstar + 1) hmem
            omega
          have hT_next_lt : (samplerThreshold n (jstar + 1) : ℝ) < Real.sqrt (2 * (m : ℝ) / η) := by
            by_contra hge
            push Not at hge
            apply hnot_mem
            simp only [goodSet, mem_filter, Finset.mem_range]
            exact ⟨by omega, Or.inr hge⟩
          have hdiv_lt : (n : ℝ) / (2 : ℝ) ^ (jstar + 1) < Real.sqrt (2 * (m : ℝ) / η) :=
            lt_of_le_of_lt (Nat.le_ceil _) hT_next_lt
          have hsq_lt : ((n : ℝ) / (2 : ℝ) ^ (jstar + 1)) ^ 2 < 2 * (m : ℝ) / η := by
            have := pow_lt_pow_left₀ hdiv_lt (by positivity) (by norm_num : 2 ≠ 0)
            rwa [Real.sq_sqrt (by positivity)] at this
          have hpow_gt : (n : ℝ) ^ 2 * η / (8 * (m : ℝ)) ≤ ((2 : ℝ) ^ jstar) ^ 2 := by
            rw [div_pow, pow_succ (2 : ℝ) jstar, mul_pow] at hsq_lt
            have hden : (0 : ℝ) < ((2 : ℝ) ^ jstar) ^ 2 * (2 : ℝ) ^ 2 := by positivity
            have h1 := (div_lt_iff₀ hden).mp hsq_lt
            rw [div_le_iff₀ (by positivity : (0 : ℝ) < 8 * (m : ℝ))]
            have h2 := mul_lt_mul_of_pos_right h1 hη0
            have hcancel : 2 * (m : ℝ) / η * (((2 : ℝ) ^ jstar) ^ 2 * (2 : ℝ) ^ 2) * η =
                8 * (m : ℝ) * ((2 : ℝ) ^ jstar) ^ 2 := by field_simp [hη0.ne']; ring
            linarith
          have hstep : η / 16 ≤ ((2 : ℝ) ^ jstar) ^ 2 * (m : ℝ) / (2 * (n : ℝ) ^ 2) := by
            rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 16) (by positivity)]
            have hmul := mul_le_mul_of_nonneg_right hpow_gt (by positivity : (0 : ℝ) ≤ 16 * (m : ℝ))
            have hcancel : (n : ℝ) ^ 2 * η / (8 * (m : ℝ)) * (16 * (m : ℝ)) =
                η * (2 * (n : ℝ) ^ 2) := by
              have hmne : (m : ℝ) ≠ 0 := by exact_mod_cast hm_pos.ne'
              field_simp [hmne]; ring
            linarith
          exact hstep.trans hbase
        · have hjstar_eq : jstar = J := by omega
          rw [hjstar_eq] at hbase ⊢
          have hm_real : (n : ℝ) / 2 ≤ (m : ℝ) := by
            have : (n : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hm_ge
            linarith
          by_cases h1 : 1 ≤ (n : ℝ) * η
          · have hJ_eq : J = ⌊Real.logb 2 (Real.sqrt ((n : ℝ) * η))⌋₊ := by
              simp [J, samplerMaxScale, h1]
            have hlt_fl : Real.logb 2 (Real.sqrt ((n : ℝ) * η)) < (J : ℝ) + 1 := by
              rw [hJ_eq]; exact Nat.lt_floor_add_one _
            have h2J_gt : Real.sqrt ((n : ℝ) * η) / 2 ≤ (2 : ℝ) ^ J := by
              have hpow : Real.sqrt ((n : ℝ) * η) < (2 : ℝ) ^ ((J : ℝ) + 1) := by
                rw [← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num)
                  (Real.sqrt_pos.mpr (by positivity))]
                exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hlt_fl
              rw [Real.rpow_add (by norm_num), Real.rpow_natCast, Real.rpow_one] at hpow
              linarith
            have h2J_sq : (n : ℝ) * η / 4 ≤ ((2 : ℝ) ^ J) ^ 2 := by
              have := pow_le_pow_left₀ (by positivity) h2J_gt 2
              rw [div_pow, Real.sq_sqrt (by positivity)] at this
              linarith
            have hstep : η / 16 ≤ ((2 : ℝ) ^ J) ^ 2 * (m : ℝ) / (2 * (n : ℝ) ^ 2) := by
              rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 16) (by positivity)]
              have hmul : ((n : ℝ) * η / 4) * ((n : ℝ) / 2) ≤ ((2 : ℝ) ^ J) ^ 2 * (m : ℝ) :=
                mul_le_mul h2J_sq hm_real (by positivity) (by positivity)
              linarith
            exact hstep.trans hbase
          · push Not at h1
            have hJ0 : J = 0 := by simp [J, samplerMaxScale, not_le.mpr h1]
            rw [hJ0] at hbase ⊢
            have hstep : η / 16 ≤ ((2 : ℝ) ^ 0) ^ 2 * (m : ℝ) / (2 * (n : ℝ) ^ 2) := by
              rw [pow_zero, one_pow, one_mul,
                div_le_div_iff₀ (by norm_num : (0 : ℝ) < 16) (by positivity)]
              nlinarith
            exact hstep.trans hbase
      have hK_prod : 2 * Real.log (1 / η) ≤ (K : ℝ) * (1 - (p none).toReal) := by
        have hlog_pos : 0 < Real.log (1 / η) := Real.log_pos (by rw [one_lt_div hη0]; linarith)
        have hC_ge : 64 * Real.log (1 / η) / η ≤ (⌈(64 : ℝ) * Real.log (1 / η) / η⌉₊ : ℝ) :=
          Nat.le_ceil _
        have hK_cast : (K : ℝ) = (⌈(64 : ℝ) * Real.log (1 / η) / η⌉₊ : ℝ) * (2 : ℝ) ^ jstar := by
          simp [K, samplerAttempts]
        have hp_half : (1 / 2 : ℝ) * ((m : ℝ) / ((n : ℝ) * (T : ℝ))) ≤ 1 - (p none).toReal := by
          have h12 : (1 / 2 : ℝ) ≤ 1 - η := by linarith
          calc (1 / 2 : ℝ) * ((m : ℝ) / ((n : ℝ) * (T : ℝ)))
              = (1 / 2 : ℝ) * (m : ℝ) / ((n : ℝ) * (T : ℝ)) := by ring
            _ ≤ (1 - η) * (m : ℝ) / ((n : ℝ) * (T : ℝ)) := by gcongr
            _ ≤ 1 - (p none).toReal := hp_succ
        have h2j_p : η / 32 ≤ (2 : ℝ) ^ jstar * (1 - (p none).toReal) := by
          have hmul := mul_le_mul_of_nonneg_left hp_half (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ jstar)
          linarith
        rw [hK_cast, mul_assoc]
        calc 2 * Real.log (1 / η)
            = (64 * Real.log (1 / η) / η) * (η / 32) := by field_simp [hη0.ne']; ring
          _ ≤ (⌈(64 : ℝ) * Real.log (1 / η) / η⌉₊ : ℝ) *
                ((2 : ℝ) ^ jstar * (1 - (p none).toReal)) :=
              mul_le_mul hC_ge h2j_p (by positivity) (by positivity)
      have hexp1 : (p none).toReal ≤ Real.exp (-(1 - (p none).toReal)) := by
        linarith [Real.add_one_le_exp (-(1 - (p none).toReal))]
      have hexp_pow : (p none).toReal ^ K ≤ Real.exp (-((K : ℝ) * (1 - (p none).toReal))) := by
        calc (p none).toReal ^ K
            ≤ (Real.exp (-(1 - (p none).toReal))) ^ K :=
              pow_le_pow_left₀ ENNReal.toReal_nonneg hexp1 K
          _ = Real.exp (-((K : ℝ) * (1 - (p none).toReal))) := by
              rw [← Real.exp_nat_mul]; congr 1; ring
      calc (p none).toReal ^ K
          ≤ Real.exp (-((K : ℝ) * (1 - (p none).toReal))) := hexp_pow
        _ ≤ Real.exp (-(2 * Real.log (1 / η))) := Real.exp_le_exp.mpr (by linarith)
        _ = η ^ 2 := by
            rw [one_div, Real.log_inv, mul_neg, neg_neg, show (2 : ℝ) * Real.log η =
              Real.log (η ^ 2) by rw [Real.log_pow]; ring, Real.exp_log (sq_pos_of_pos hη0)]
        _ ≤ η := by nlinarith
    rw [hsingle_none]
    exact (mul_le_of_le_one_left (by positivity) hle1).trans hfail_star
  -- Combine prefix + suffix + fallback to bound total variation distance ≤ 2η
  set pPref := evalAdjList O (runScaleList n hn0 pref)
  set pSuff := evalAdjList O (runScaleList n hn0 suff)
  set out := evalAdjList O (sampleNearUniformVertex n hn0 η)
  let tailPMF : PMF (Fin n) := pSuff.map fun r ↦ r.getD ⟨0, hn0⟩
  have hout_eq : ∀ w : Fin n,
      (out w).toReal = (pPref (some w)).toReal + (pPref none).toReal * (tailPMF w).toReal := by
    intro w
    have h1 : out = (evalAdjList O (runScaleList n hn0 (pref ++ suff))).map
        fun r ↦ r.getD ⟨0, hn0⟩ := by
      unfold out sampleNearUniformVertex
      rw [hsplit_scales, evalAdjList_bind]
      simp only [evalAdjList_pure]
      rfl
    have happ := evalAdjList_runScaleList_append n hn0 O pref suff
    rw [h1, pmf_map_toReal_adj, Fintype.sum_option]
    have htail : (tailPMF w).toReal =
        (if w = ⟨0, hn0⟩ then (pSuff none).toReal else 0) + (pSuff (some w)).toReal := by
      rw [pmf_map_toReal_adj, Fintype.sum_option]
      simp only [Option.getD_none, Option.getD_some]
      congr 1
      rw [sum_eq_single w (fun u _ hu ↦ by simp [hu.symm]) (fun h ↦ absurd (Finset.mem_univ w) h)]
      simp
    simp only [Option.getD_none, Option.getD_some]
    rw [sum_eq_single w (fun u _ hu ↦ by simp [hu.symm]) (fun h ↦ absurd (Finset.mem_univ w) h)]
    simp only [↓reduceIte, happ.1, happ.2 w, htail]
    split_ifs <;> ring
  have hsum_tail : ∑ w : Fin n, (tailPMF w).toReal = 1 := by
    have h := tailPMF.tsum_coe
    rw [tsum_fintype] at h
    have h1 := congrArg ENNReal.toReal h
    rwa [ENNReal.toReal_sum (fun _ _ ↦ PMF.apply_ne_top _ _), ENNReal.toReal_one] at h1
  have hsum_μ : ∑ w : Fin n, (μ w).toReal = 1 := by
    have h := μ.tsum_coe
    rw [tsum_fintype] at h
    have h1 := congrArg ENNReal.toReal h
    rwa [ENNReal.toReal_sum (fun _ _ ↦ PMF.apply_ne_top _ _), ENNReal.toReal_one] at h1
  rw [Cslib.Probability.PMF.dist_eq]
  have hl1 : ∑ w : Fin n, |(out w).toReal - (μ w).toReal| ≤ 4 * η := by
    have htri : ∑ w : Fin n, |(out w).toReal - (μ w).toReal| ≤
        (∑ w : Fin n, |(pPref (some w)).toReal - (1 - (pPref none).toReal) * (μ w).toReal|) +
        (pPref none).toReal * ∑ w : Fin n, |(tailPMF w).toReal - (μ w).toReal| := by
      rw [mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun w _ ↦ ?_
      rw [hout_eq w]
      have hrew : (pPref (some w)).toReal + (pPref none).toReal * (tailPMF w).toReal -
          (μ w).toReal =
          ((pPref (some w)).toReal - (1 - (pPref none).toReal) * (μ w).toReal) +
          (pPref none).toReal * ((tailPMF w).toReal - (μ w).toReal) := by ring
      rw [hrew]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    have htail_l1 : ∑ w : Fin n, |(tailPMF w).toReal - (μ w).toReal| ≤ 2 := by
      calc ∑ w : Fin n, |(tailPMF w).toReal - (μ w).toReal|
          ≤ ∑ w : Fin n, ((tailPMF w).toReal + (μ w).toReal) :=
            sum_le_sum fun w _ ↦ (abs_sub _ _).trans (by
              rw [abs_of_nonneg ENNReal.toReal_nonneg, abs_of_nonneg ENNReal.toReal_nonneg])
        _ = 2 := by rw [sum_add_distrib, hsum_tail, hsum_μ]; norm_num
    have hpref_l1 : ∑ w : Fin n,
        |(pPref (some w)).toReal - (1 - (pPref none).toReal) * (μ w).toReal| ≤ 2 * η := by
      have h1 : 1 - (pPref none).toReal ≤ 1 := by linarith [ENNReal.toReal_nonneg (a := pPref none)]
      exact hpref_good.trans (by nlinarith)
    have hmul : (pPref none).toReal * ∑ w : Fin n, |(tailPMF w).toReal - (μ w).toReal| ≤
        2 * η := by
      have h1 : (pPref none).toReal * ∑ w : Fin n, |(tailPMF w).toReal - (μ w).toReal| ≤
          (pPref none).toReal * 2 :=
        mul_le_mul_of_nonneg_left htail_l1 ENNReal.toReal_nonneg
      linarith
    linarith
  linarith

end NearUniformSampler

end Papers.arxiv_2606_13583

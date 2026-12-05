module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huanyi Zhou, "Asymptotic Rank of Weighted
   Graph Tensors via Completely Positive Bounds", arXiv:2610.34273,
   https://arxiv.org/abs/2610.34273. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Papers.arxiv_2610_34273.Multipartite
public import Papers.arxiv_2610_34273.CompleteGraph

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 6.5–6.6: Split Graphs and Wheel Graphs

This module formalizes Subsections 6.5 and 6.6 (`subsec:split-cp`, `subsec:wheel-cp`) of Huanyi
Zhou, *Asymptotic Rank of Weighted Graph Tensors via Completely Positive Bounds*
(`arXiv:2610.34273`):

- **Section 6.5**: Definition 6.11 (`def:split-graphs`: `IsSplitGraphWith`, `IsSplitGraph`,
  `completeSplitGraph`) and Theorem 6.12 (`thm:split-cp`: `thm_split_cp`).
- **Section 6.6**: Definition 6.13 (`def:wheel-family`: `wheelGraph`) and Theorem 6.14
  (`thm:wheel-cp`: `thm_wheel_cp` and `graphMaxCut_wheelGraph`).
-/

public section

namespace Papers.arxiv_2610_34273

open PaperLib Matrix

/-! ### Section 6.5: Split Graphs and Complete Split Graphs -/

/-- **Definition 6.11 (`def:split-graphs`)**: `G` is a split graph with specified clique `C` and
independent set `I` partitioning `Fin n`. -/
@[expose] def IsSplitGraphWith {n : ℕ} (G : _root_.SimpleGraph (Fin n)) (C I : Finset (Fin n))
  : Prop :=
  Disjoint C I ∧ C ∪ I = Finset.univ ∧ G.IsClique (C : Set (Fin n)) ∧ G.IsIndepSet (I : Set (Fin n))

/-- **Definition 6.11 (`def:split-graphs`)**: a *split graph* admits a partition into a clique and
an independent set. -/
@[expose] def IsSplitGraph {n : ℕ} (G : _root_.SimpleGraph (Fin n)) : Prop :=
  ∃ C I : Finset (Fin n), IsSplitGraphWith G C I

/-- **Definition 6.11 (`def:split-graphs`)**: the *complete split graph* `J_{a, b} = K_a ∨ K̄_b` on
`Fin (a + b)`, where `0 .. a - 1` form a clique, `a .. a + b - 1` form an independent set, and all
edges between the two parts are present. -/
@[expose] def completeSplitGraph (a b : ℕ) : _root_.SimpleGraph (Fin (a + b)) where
  Adj u v := u ≠ v ∧ (u.1 < a ∨ v.1 < a)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- **Theorem 6.12 (`thm:split-cp`)**: exact and almost-exact tensor exponents and completely
positive values for complete split graphs `J_{a, b}` (`a, b ≥ 1`) and general split graphs. -/
theorem thm_split_cp (F : Type*) [Field F] :
    (∀ {a b : ℕ} (_ : 1 ≤ a) (_ : 1 ≤ b),
      have : Fact (2 ≤ a + b) := ⟨by omega⟩
      (a ≤ b →
        graphExponent F (completeSplitGraph a b) = uCpDeltaGraph (completeSplitGraph a b) ∧
        uCpDeltaGraph (completeSplitGraph a b) = uCpGraph (completeSplitGraph a b) ∧
        uCpGraph (completeSplitGraph a b) = (a : ℝ) * (b : ℝ) ∧
        (a : ℝ) * (b : ℝ) = graphMaxCut (completeSplitGraph a b)) ∧
      (b < a →
        (((a + b) ^ 2 / 4 : ℕ) : ℝ) ≤ graphExponent F (completeSplitGraph a b) ∧
        graphExponent F (completeSplitGraph a b) ≤ ((a + b : ℕ) : ℝ) ^ 2 / 4 ∧
        (Even (a + b) →
          graphExponent F (completeSplitGraph a b) = ((a + b : ℕ) : ℝ) ^ 2 / 4))) ∧
    (∀ {n : ℕ} [Fact (2 ≤ n)] {G : _root_.SimpleGraph (Fin n)} {C I : Finset (Fin n)},
      IsSplitGraphWith G C I → 1 ≤ C.card → 1 ≤ I.card →
      graphExponent F G ≤
        if C.card ≤ I.card then (C.card : ℝ) * (I.card : ℝ)
        else ((C.card + I.card : ℕ) : ℝ) ^ 2 / 4) := by
  -- Helper: general split graph upper bound (also gives upper bound for J_{a, b}!)
  have hsplit_up : ∀ {n : ℕ} [Fact (2 ≤ n)] {G : _root_.SimpleGraph (Fin n)}
      {C I : Finset (Fin n)},
      IsSplitGraphWith G C I → 1 ≤ C.card → 1 ≤ I.card →
      uCpGraph G ≤
        (if C.card ≤ I.card then (C.card : ℝ) * (I.card : ℝ)
         else ((C.card + I.card : ℕ) : ℝ) ^ 2 / 4) := by
    intro n _ G C I ⟨hdisj, hunion, _, hI_ind⟩ hC1 hI1
    have hWG := isWeightMatrix_graphWeightMatrix G
    have hcard_sum : C.card + I.card = n := by
      have := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_fin] at this
      exact this.symm
    by_cases hle : C.card ≤ I.card
    · rw [ifPos hle]
      set aR : ℝ := (C.card : ℝ)
      set bR : ℝ := (I.card : ℝ)
      have ha_pos : 0 < aR := by dsimp [aR]; exact_mod_cast hC1
      have hb_pos : 0 < bR := by dsimp [bR]; exact_mod_cast hI1
      have hab : aR ≤ bR := by dsimp [aR, bR]; exact_mod_cast hle
      let w : Fin n → ℝ := fun u ↦
        if u ∈ C then Real.sqrt (bR / aR) else Real.sqrt (aR / bR)
      have hw_nn : ∀ u, 0 ≤ w u := fun u ↦ by dsimp [w]; split_ifs <;> positivity
      have hw_cov : ∀ u v : Fin n, u < v → graphWeightMatrix G u v ≤ w u * w v := by
        intro u v huv
        classical
        rw [graphWeightMatrix_apply]
        by_cases hadj : G.Adj u v
        · rw [ifPos hadj]
          dsimp [w]
          by_cases hu : u ∈ C <;> by_cases hv : v ∈ C
          · simp only [hu, hv, ↓reduceIte]
            rw [← Real.sqrt_mul (by positivity), Real.sqrt_mul_self (by positivity)]
            exact (one_le_div ha_pos).mpr hab
          · simp only [hu, hv, ↓reduceIte]
            rw [← Real.sqrt_mul (by positivity), div_mul_div_cancel₀ ha_pos.ne',
              div_self hb_pos.ne', Real.sqrt_one]
          · simp only [hu, hv, ↓reduceIte]
            rw [← Real.sqrt_mul (by positivity), mul_comm, div_mul_div_cancel₀ ha_pos.ne',
              div_self hb_pos.ne', Real.sqrt_one]
          · exfalso
            have huI : u ∈ I := by
              have : u ∈ C ∪ I := hunion ▸ Finset.mem_univ u
              exact (Finset.mem_union.mp this).resolve_left hu
            have hvI : v ∈ I := by
              have : v ∈ C ∪ I := hunion ▸ Finset.mem_univ v
              exact (Finset.mem_union.mp this).resolve_left hv
            exact hI_ind huI hvI huv.ne hadj
        · rw [ifNeg hadj]; exact mul_nonneg (hw_nn u) (hw_nn v)
      have hsum_w : (∑ u : Fin n, w u) ^ 2 / 4 = aR * bR := by
        have hsplit : ∑ u : Fin n, w u = (∑ u ∈ C, w u) + (∑ u ∈ I, w u) := by
          rw [← Finset.sum_union hdisj, hunion]
        have hC_sum : ∑ u ∈ C, w u = aR * Real.sqrt (bR / aR) := by
          have : ∀ u ∈ C, w u = Real.sqrt (bR / aR) := fun u hu ↦ ifPos hu
          rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
        have hI_sum : ∑ u ∈ I, w u = bR * Real.sqrt (aR / bR) := by
          have : ∀ u ∈ I, w u = Real.sqrt (aR / bR) := fun u hu ↦
            ifNeg (Finset.disjoint_right.mp hdisj hu)
          rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
        rw [hsplit, hC_sum, hI_sum]
        set r1 := Real.sqrt (bR / aR)
        set r2 := Real.sqrt (aR / bR)
        have hr1_sq : r1 ^ 2 = bR / aR := Real.sq_sqrt (by positivity)
        have hr2_sq : r2 ^ 2 = aR / bR := Real.sq_sqrt (by positivity)
        have hr12 : r1 * r2 = 1 := by
          dsimp [r1, r2]
          rw [← Real.sqrt_mul (by positivity), div_mul_div_cancel₀ ha_pos.ne',
            div_self hb_pos.ne', Real.sqrt_one]
        have hexp : (aR * r1 + bR * r2) ^ 2 =
            aR ^ 2 * r1 ^ 2 + bR ^ 2 * r2 ^ 2 + 2 * aR * bR * (r1 * r2) := by ring
        rw [hexp, hr1_sq, hr2_sq, hr12]
        field_simp [ha_pos.ne', hb_pos.ne']; ring
      exact (uCp_le_of_rank_one_cover hWG hw_nn hw_cov).trans_eq hsum_w
    · rw [ifNeg hle, hcard_sum]
      have hw_cov : ∀ u v : Fin n, u < v → graphWeightMatrix G u v ≤ (1 : ℝ) * 1 := by
        intro u v _; classical rw [graphWeightMatrix_apply]; split_ifs <;> norm_num
      simpa [uCpGraph_eq_uCp] using uCp_le_of_rank_one_cover hWG (b := fun _ ↦ 1)
        (fun _ ↦ zero_le_one) hw_cov
  refine ⟨fun {a b} ha hb ↦ ?_, fun {n} _ {G C I} hsp hC1 hI1 ↦ ?_⟩
  · have : Fact (2 ≤ a + b) := ⟨by omega⟩
    have : NeZero (a + b) := ⟨by omega⟩
    set J := completeSplitGraph a b
    have hWJ := isWeightMatrix_graphWeightMatrix J
    let C₀ : Finset (Fin (a + b)) := Finset.univ.filter fun u : Fin (a + b) ↦ u.1 < a
    let I₀ : Finset (Fin (a + b)) := Finset.univ.filter fun u : Fin (a + b) ↦ a ≤ u.1
    have hC₀_card : C₀.card = a := by
      have himg : C₀ = (Finset.univ : Finset (Fin a)).map
          ⟨fun x : Fin a ↦ ⟨x.1, by omega⟩, fun x y h ↦ Fin.ext (Fin.mk.inj h)⟩ := by
        ext u; simp only [C₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        exact ⟨fun hu ↦ ⟨⟨u.1, hu⟩, rfl⟩, by rintro ⟨x, rfl⟩; exact x.2⟩
      rw [himg, Finset.card_map, Finset.card_fin]
    have hI₀_card : I₀.card = b := by
      let f : Fin b ↪ Fin (a + b) :=
        ⟨fun x ↦ ⟨a + x.1, by omega⟩,
         fun x y h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
      have hf : ∀ x : Fin b, (f x).1 = a + x.1 := fun _ ↦ rfl
      have himg : I₀ = (Finset.univ : Finset (Fin b)).map f := by
        ext u; simp only [I₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        exact ⟨fun hu ↦ ⟨⟨u.1 - a, by have := u.2; omega⟩,
            Fin.ext (by rw [hf]; dsimp; omega)⟩,
          by rintro ⟨x, rfl⟩; rw [hf]; omega⟩
      rw [himg, Finset.card_map, Finset.card_fin]
    have hJ_split : IsSplitGraphWith J C₀ I₀ := by
      refine ⟨Finset.disjoint_left.mpr fun u h1 h2 ↦ ?_, ?_, ?_, ?_⟩
      · have h1' := (Finset.mem_filter.mp h1).2
        have h2' := (Finset.mem_filter.mp h2).2
        omega
      · ext u
        simp only [Finset.mem_union, C₀, I₀, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        omega
      · intro u hu v hv huv
        have hu_lt : u.1 < a := (Finset.mem_filter.mp hu).2
        exact ⟨huv, .inl hu_lt⟩
      · intro u hu v hv _ hadj
        have hu_ge : a ≤ u.1 := (Finset.mem_filter.mp hu).2
        have hv_ge : a ≤ v.1 := (Finset.mem_filter.mp hv).2
        rcases hadj.2 with h | h <;> omega
    -- Helper: cutWeight of S_x = {u : Fin (a + b) | u.1 < x} for 1 ≤ x ≤ a equals x * (a + b - x)!
    have hcut_prefix : ∀ {x : ℕ} (hx1 : 1 ≤ x) (hxa : x ≤ a),
        ((x * (a + b - x) : ℕ) : ℝ) ≤ graphMaxCut J := by
      intro x hx1 hxa
      let Sx : Finset (Fin (a + b)) := Finset.univ.filter fun u : Fin (a + b) ↦ u.1 < x
      have hSx_mem : Sx ∈ properCuts (a + b) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨⟨0, by omega⟩, by simp [Sx]; omega⟩, ?_⟩
        intro huniv
        have hlast : (⟨a, by omega⟩ : Fin (a + b)) ∈ Sx := huniv ▸ Finset.mem_univ _
        have hlast' : a < x := (Finset.mem_filter.mp hlast).2
        omega
      have hcut_eq : cutWeight (graphWeightMatrix J) Sx = ((x * (a + b - x) : ℕ) : ℝ) := by
        classical
        rw [cutWeight_eq_sum]
        have hfilt : (upperPairs (a + b)).filter
            (fun p ↦ (p.1 ∈ Sx ∧ p.2 ∉ Sx) ∨ (p.1 ∉ Sx ∧ p.2 ∈ Sx)) =
            (Finset.univ : Finset (Fin x × Fin (a + b - x))).image
              (fun q ↦ (⟨q.1.1, by omega⟩, ⟨x + q.2.1, by omega⟩)) := by
          ext ⟨u, v⟩
          simp only [Finset.mem_filter, mem_upperPairs, Sx, Finset.mem_univ, true_and, not_lt,
            Finset.mem_image, Prod.mk.injEq]
          constructor
          · rintro ⟨hlt, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
            · exact ⟨(⟨u.1, hu⟩, ⟨v.1 - x, by have := v.2; omega⟩),
                Fin.ext rfl, Fin.ext (by dsimp; omega)⟩
            · exfalso; have : u.1 < v.1 := hlt; omega
          · rintro ⟨⟨qx, qy⟩, rfl, rfl⟩
            exact ⟨by change qx.1 < x + qy.1; omega, .inl ⟨qx.2, by dsimp; omega⟩⟩
        rw [hfilt, Finset.sum_image (by
          rintro ⟨q1, r1⟩ _ ⟨q2, r2⟩ _ heq
          obtain ⟨h1, h2⟩ := Prod.mk.inj heq
          exact Prod.ext (Fin.ext (Fin.mk.inj h1)) (Fin.ext (by have := Fin.mk.inj h2; omega)))]
        have h1_all : ∀ q : Fin x × Fin (a + b - x),
            graphWeightMatrix J ⟨q.1.1, by omega⟩ ⟨x + q.2.1, by omega⟩ = 1 := fun q ↦ by
          have hadj : J.Adj ⟨q.1.1, by omega⟩ ⟨x + q.2.1, by omega⟩ :=
            ⟨fun h ↦ by have := Fin.mk.inj h; omega, .inl (by dsimp; omega)⟩
          exact graphWeightMatrix_apply_of_adj hadj
        rw [Finset.sum_congr rfl fun q _ ↦ h1_all q, Finset.sum_const, Finset.card_univ,
          Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, mul_one]
      rw [← hcut_eq]
      exact Finset.le_sup' (cutWeight (graphWeightMatrix J)) hSx_mem
    have hchain := (thm_weighted_cp F).2.1 hWJ
    refine ⟨fun hab ↦ ?_, fun hlt ↦ ?_⟩
    · have hcut_ab : (a : ℝ) * (b : ℝ) ≤ graphMaxCut J := by
        simpa [Nat.add_sub_cancel_left] using hcut_prefix ha le_rfl
      have hcp_ab : uCpGraph J ≤ (a : ℝ) * (b : ℝ) := by
        have h1 := hsplit_up hJ_split (by omega) (by omega)
        rwa [hC₀_card, hI₀_card, ifPos hab] at h1
      simp only [graphMaxCut_eq_maxCut, graphExponent_eq_weightedGraphExponent,
        uCpDeltaGraph_eq_uCpDelta, uCpGraph_eq_uCp] at *
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · set x := (a + b) / 2
      have hx1 : 1 ≤ x := by omega
      have hxa : x ≤ a := by omega
      have hx_prod : x * (a + b - x) = (a + b) ^ 2 / 4 := by
        have hmod := Nat.div_add_mod (a + b) 2
        rcases Nat.mod_two_eq_zero_or_one (a + b) with h0 | h1 <;>
          (have heq : a + b = 2 * x + (a + b) % 2 := hmod.symm)
        · rw [h0] at heq
          have hsq : (a + b) ^ 2 = 4 * (x * (a + b - x)) := by
            rw [show a + b - x = x by omega, heq]; ring
          rw [hsq, Nat.mul_div_right _ (by decide)]
        · rw [h1] at heq
          have hsq : (a + b) ^ 2 = 4 * (x * (a + b - x)) + 1 := by
            rw [show a + b - x = x + 1 by omega, heq]; ring
          rw [hsq]; omega
      have hlow : (((a + b) ^ 2 / 4 : ℕ) : ℝ) ≤ graphExponent F J := by
        calc (((a + b) ^ 2 / 4 : ℕ) : ℝ)
            = ((x * (a + b - x) : ℕ) : ℝ) := by rw [hx_prod]
          _ ≤ graphMaxCut J := hcut_prefix hx1 hxa
          _ ≤ graphExponent F J := hchain.1
      -- Upper bound via J ≤ ⊤ and thm_complete_graph_bound!
      have hup : graphExponent F J ≤ ((a + b : ℕ) : ℝ) ^ 2 / 4 := by
        have hmono : graphExponent F J ≤
          graphExponent F (⊤ : _root_.SimpleGraph (Fin (a + b))) := by
          refine (lem_weighted_spectral_formula F).2.2.1 fun u v huv ↦ ?_
          classical
          rw [graphWeightMatrix_apply, graphWeightMatrix_apply]
          have htop : (⊤ : _root_.SimpleGraph (Fin (a + b))).Adj u v := huv.ne
          rw [ifPos htop]
          split_ifs <;> norm_num
        rw [(lem_weighted_spectral_formula F).2.1 ⊤] at hmono
        exact hmono.trans (thm_complete_graph_bound F (n := a + b)).2
      refine ⟨hlow, hup, fun hev ↦ ?_⟩
      obtain ⟨q, hq⟩ := hev
      have hdiv_exact : (((a + b) ^ 2 / 4 : ℕ) : ℝ) = ((a + b : ℕ) : ℝ) ^ 2 / 4 := by
        have hsq : (a + b) ^ 2 = 4 * q ^ 2 := by rw [hq]; ring
        rw [hsq, Nat.mul_div_right _ (by decide), hq]
        push_cast; ring
      linarith
  · have hWG := isWeightMatrix_graphWeightMatrix G
    have hchain := (thm_weighted_cp F).2.1 hWG
    exact (hchain.2.1.trans hchain.2.2.1).trans (hsplit_up hsp hC1 hI1)

/-! ### Section 6.6: Wheel Graphs -/

/-- **Definition 6.13 (`def:wheel-family`)**: the *wheel graph* `W_m = K_1 ∨ C_m` on `Fin (m + 1)`,
with hub `0` joined to every rim vertex `1 .. m` and rim `1 .. m` carrying `cycleGraph m`. -/
@[expose] def wheelGraph (m : ℕ) : _root_.SimpleGraph (Fin (m + 1)) where
  Adj u v :=
    if hu : u = 0 then v ≠ 0
    else if hv : v = 0 then True
    else (cycleGraph m).Adj (u.pred hu) (v.pred hv)
  symm := ⟨fun u v h ↦ by
    by_cases hu : u = 0 <;> by_cases hv : v = 0
    · subst hu hv; simp at h
    · subst hu; simp [hv]
    · subst hv; simp [hu]
    · simp only [difNeg hu, difNeg hv] at h ⊢
      exact (cycleGraph m).adj_symm h⟩
  loopless := ⟨fun u h ↦ by
    by_cases hu : u = 0
    · subst hu; simp at h
    · simp only [difNeg hu] at h
      exact (cycleGraph m).loopless.irrefl _ h⟩

/-- Partition of `upperPairs (m + 1)` edges of `wheelGraph m` (`3 ≤ m`) into `m` spokes
`(0, i.succ)` and `m` rim edges `(e.1.succ, e.2.succ)`. -/
private theorem sum_wheelGraph_edges {m : ℕ} (_hm : 3 ≤ m)
    (f : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    ∑ p ∈ upperPairs (m + 1), graphWeightMatrix (wheelGraph m) p.1 p.2 * f p.1 p.2 =
      (∑ i : Fin m, f 0 i.succ) +
      ∑ p ∈ upperPairs m, graphWeightMatrix (cycleGraph m) p.1 p.2 * f p.1.succ p.2.succ := by
  classical
  -- Split upperPairs (m + 1) by whether p.1 = 0!
  rw [← Finset.sum_filter_add_sum_filter_not (upperPairs (m + 1)) (fun p ↦ p.1 = 0)]
  congr 1
  · -- Spoke part: p.1 = 0, p.2 = i.succ for i : Fin m!
    have himg : (upperPairs (m + 1)).filter (fun p ↦ p.1 = 0) =
        (Finset.univ : Finset (Fin m)).image (fun i ↦ (0, i.succ)) := by
      ext ⟨u, v⟩
      simp only [Finset.mem_filter, mem_upperPairs, Finset.mem_image, Finset.mem_univ, true_and,
        Prod.mk.injEq]
      constructor
      · rintro ⟨hlt, rfl⟩
        have hv0 : v ≠ 0 := hlt.ne'
        exact ⟨v.pred hv0, rfl, Fin.succ_pred v hv0⟩
      · rintro ⟨i, rfl, rfl⟩
        exact ⟨Fin.succ_pos i, rfl⟩
    rw [himg, Finset.sum_image (fun i _ j _ h ↦ Fin.succ_inj.mp (Prod.mk.inj h).2)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hadj : (wheelGraph m).Adj 0 i.succ := by simp [wheelGraph, Fin.succ_ne_zero]
    rw [graphWeightMatrix_apply_of_adj hadj, one_mul]
  · -- Rim part: p.1 ≠ 0 (and p.1 < p.2 implies p.2 ≠ 0), bijecting with upperPairs m!
    have himg : (upperPairs (m + 1)).filter (fun p ↦ ¬ p.1 = 0) =
        (upperPairs m).image (fun p ↦ (p.1.succ, p.2.succ)) := by
      ext ⟨u, v⟩
      simp only [Finset.mem_filter, mem_upperPairs, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨hlt, hu0⟩
        have hv0 : v ≠ 0 := by intro hv; subst hv; exact not_lt_zero hlt
        refine ⟨(u.pred hu0, v.pred hv0), ?_, Fin.succ_pred u hu0, Fin.succ_pred v hv0⟩
        rw [← Fin.succ_lt_succ_iff, Fin.succ_pred, Fin.succ_pred]
        exact hlt
      · rintro ⟨⟨a, b⟩, hab, rfl, rfl⟩
        exact ⟨Fin.succ_lt_succ_iff.mpr hab, Fin.succ_ne_zero a⟩
    rw [himg, Finset.sum_image (fun ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h ↦
      Prod.ext (Fin.succ_inj.mp (Prod.mk.inj h).1) (Fin.succ_inj.mp (Prod.mk.inj h).2))]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hadj_iff : (wheelGraph m).Adj p.1.succ p.2.succ ↔ (cycleGraph m).Adj p.1 p.2 := by
      simp [wheelGraph, Fin.succ_ne_zero]
    by_cases hadj : (cycleGraph m).Adj p.1 p.2
    · rw [graphWeightMatrix_apply_of_adj (hadj_iff.mpr hadj), graphWeightMatrix_apply_of_adj hadj]
    · rw [graphWeightMatrix_apply_of_not_adj (mt hadj_iff.mp hadj),
        graphWeightMatrix_apply_of_not_adj hadj]

/-- Exact maximum-cut formula `MaxCut(W_m) = ⌊3m / 2⌋` (`3 ≤ m`). -/
theorem graphMaxCut_wheelGraph {m : ℕ} (hm : 3 ≤ m) :
    have : Fact (2 ≤ m + 1) := ⟨by omega⟩
    graphMaxCut (wheelGraph m) = ((3 * m / 2 : ℕ) : ℝ) := by
  have : Fact (2 ≤ m + 1) := ⟨by omega⟩
  have hm1 : 1 ≤ m := by omega
  -- Helper: cutWeight of S when 0 ∉ S equals k + #(cut rim edges), bounded by k + min (2k)
  -- (2(m-k))!
  have hcut_no_hub : ∀ S : Finset (Fin (m + 1)), (0 : Fin (m + 1)) ∉ S →
      cutWeight (graphWeightMatrix (wheelGraph m)) S ≤ ((3 * m / 2 : ℕ) : ℝ) := by
    intro S h0_not
    classical
    -- Rewrite cutWeight as sum over upperPairs (m + 1) of graphWeightMatrix * cutSemimetric!
    let P_S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.of fun u v ↦
      if (u ∈ S ∧ v ∉ S) ∨ (u ∉ S ∧ v ∈ S) then 1 else 0
    have hcut_eq : cutWeight (graphWeightMatrix (wheelGraph m)) S =
        ∑ p ∈ upperPairs (m + 1), graphWeightMatrix (wheelGraph m) p.1 p.2 * P_S p.1 p.2 := by
      rw [cutWeight_eq_sum]
      dsimp [P_S]
      rw [← Finset.sum_filter_add_sum_filter_not (upperPairs (m + 1))
        (fun p ↦ (p.1 ∈ S ∧ p.2 ∉ S) ∨ (p.1 ∉ S ∧ p.2 ∈ S))]
      have h0 : ∑ p ∈ (upperPairs (m + 1)).filter
          (fun p ↦ ¬ ((p.1 ∈ S ∧ p.2 ∉ S) ∨ (p.1 ∉ S ∧ p.2 ∈ S))),
          graphWeightMatrix (wheelGraph m) p.1 p.2 *
            (if (p.1 ∈ S ∧ p.2 ∉ S) ∨ (p.1 ∉ S ∧ p.2 ∈ S) then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun p hp ↦ by simp [(Finset.mem_filter.mp hp).2]
      rw [h0, add_zero]
      exact Finset.sum_congr rfl fun p hp ↦ by simp [(Finset.mem_filter.mp hp).2]
    rw [hcut_eq, sum_wheelGraph_edges hm]
    let S_rim : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ i.succ ∈ S
    set k := S_rim.card
    -- Spoke sum = k:
    have hspoke : ∑ i : Fin m, P_S 0 i.succ = (k : ℝ) := by
      have h1 : ∀ i : Fin m, P_S 0 i.succ = if i ∈ S_rim then 1 else 0 := fun i ↦ by
        dsimp [P_S, S_rim]; simp [h0_not]
      simp_rw [h1]
      simp [k]
    -- Rim sum = card of {r : Fin m | r ∈ S_rim ↔ cycFin (r + 1) ∉ S_rim}!
    let nextV (r : Fin m) : Fin m := cycFin hm1 (r.1 + 1)
    have nextV_bij : Function.Bijective nextV := by
      refine (Fintype.bijective_iff_injective_and_card nextV).mpr ⟨fun r₁ r₂ heq ↦ ?_, rfl⟩
      have hmod : (r₁.1 + 1) % m = (r₂.1 + 1) % m := congrArg Fin.val heq
      by_cases c1 : r₁.1 + 1 < m <;> by_cases c2 : r₂.1 + 1 < m
      · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at hmod; exact Fin.ext (by omega)
      · have h2 : r₂.1 + 1 = m := by have := r₂.2; omega
        rw [Nat.mod_eq_of_lt c1, h2, Nat.mod_self] at hmod; omega
      · have h1 : r₁.1 + 1 = m := by have := r₁.2; omega
        rw [h1, Nat.mod_self, Nat.mod_eq_of_lt c2] at hmod; omega
      · exact Fin.ext (by have := r₁.2; have := r₂.2; omega)
    let cutRim := Finset.univ.filter
      (fun r : Fin m ↦ (r ∈ S_rim ∧ nextV r ∉ S_rim) ∨ (r ∉ S_rim ∧ nextV r ∈ S_rim))
    have hrim_eq : ∑ p ∈ upperPairs m,
        graphWeightMatrix (cycleGraph m) p.1 p.2 * P_S p.1.succ p.2.succ =
        (cutRim.card : ℝ) := by
      rw [← Finset.sum_filter_add_sum_filter_not (upperPairs m)
        (fun p ↦ (cycleGraph m).Adj p.1 p.2)]
      have h0 : ∑ p ∈ (upperPairs m).filter (fun p ↦ ¬ (cycleGraph m).Adj p.1 p.2),
          graphWeightMatrix (cycleGraph m) p.1 p.2 * P_S p.1.succ p.2.succ = 0 :=
        Finset.sum_eq_zero fun p hp ↦ by
          rw [graphWeightMatrix_apply_of_not_adj (Finset.mem_filter.mp hp).2, zero_mul]
      rw [h0, add_zero, upperPairs_filter_cycleGraph hm,
        Finset.sum_image (fun _ _ _ _ h ↦ cycleUpperEdge_injective hm h)]
      have hterm : ∀ r : Fin m,
          graphWeightMatrix (cycleGraph m) (cycleUpperEdge hm r).1 (cycleUpperEdge hm r).2 *
            P_S (cycleUpperEdge hm r).1.succ (cycleUpperEdge hm r).2.succ =
          if r ∈ cutRim then 1 else 0 := fun r ↦ by
        have hmem : cycleUpperEdge hm r ∈ (upperPairs m).filter
            (fun p ↦ (cycleGraph m).Adj p.1 p.2) := by
          rw [upperPairs_filter_cycleGraph hm]
          exact Finset.mem_image_of_mem _ (Finset.mem_univ r)
        rw [graphWeightMatrix_apply_of_adj (Finset.mem_filter.mp hmem).2, one_mul]
        have he_eq :
            ((cycleUpperEdge hm r).1 = r ∧ (cycleUpperEdge hm r).2 = nextV r) ∨
            ((cycleUpperEdge hm r).1 = nextV r ∧ (cycleUpperEdge hm r).2 = r) := by
          by_cases hr : r.1 + 1 < m
          · rw [cycleUpperEdge_of_lt hm hr]
            exact .inl ⟨rfl, Fin.ext (by simp [nextV, Nat.mod_eq_of_lt hr])⟩
          · rw [cycleUpperEdge_of_not_lt hm hr]
            exact .inr ⟨Fin.ext (by
              have : r.1 + 1 = m := by have := r.2; omega
              simp [nextV, this]), rfl⟩
        dsimp only [P_S, Matrix.of_apply]
        refine if_congr ?_ rfl rfl
        simp only [cutRim, Finset.mem_filter, Finset.mem_univ, true_and, S_rim]
        rcases he_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]
        · rw [h1, h2]; tauto
      simp_rw [hterm]
      simp
    -- Bound cutRim.card ≤ 2 * k and cutRim.card ≤ 2 * (m - k)!
    have hrim_le_2k : cutRim.card ≤ 2 * k := by
      let A1 := Finset.univ.filter (fun r : Fin m ↦ r ∈ S_rim)
      let A2 := Finset.univ.filter (fun r : Fin m ↦ nextV r ∈ S_rim)
      have hsub : cutRim ⊆ A1 ∪ A2 := fun r hr ↦ by
        rcases (Finset.mem_filter.mp hr).2 with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
      have hc1 : A1.card = k := by
        have : A1 = S_rim := by ext r; simp [A1]
        rw [this]
      have hc2 : A2.card = k := by
        have himg : A2.image nextV = S_rim := by
          ext u; simp only [Finset.mem_image, A2, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨by rintro ⟨r, hr, rfl⟩; exact hr,
            fun hu ↦ let ⟨r, hr⟩ := nextV_bij.2 u; ⟨r, hr.symm ▸ hu, hr⟩⟩
        calc A2.card = (A2.image nextV).card :=
              (Finset.card_image_of_injective _ nextV_bij.1).symm
          _ = k := by rw [himg]
      calc cutRim.card ≤ (A1 ∪ A2).card := Finset.card_le_card hsub
        _ ≤ A1.card + A2.card := Finset.card_union_le _ _
        _ = 2 * k := by rw [hc1, hc2]; ring
    have hrim_le_2mk : cutRim.card ≤ 2 * (m - k) := by
      let B1 := Finset.univ.filter (fun r : Fin m ↦ r ∉ S_rim)
      let B2 := Finset.univ.filter (fun r : Fin m ↦ nextV r ∉ S_rim)
      have hsub : cutRim ⊆ B1 ∪ B2 := fun r hr ↦ by
        rcases (Finset.mem_filter.mp hr).2 with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
      have hc1 : B1.card = m - k := by
        have hcompl : B1 = S_rimᶜ := by ext r; simp [B1]
        rw [hcompl, Finset.card_compl, Fintype.card_fin]
      have hc2 : B2.card = m - k := by
        have himg : B2.image nextV = B1 := by
          ext u; simp only [Finset.mem_image, B2, B1, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨by rintro ⟨r, hr, rfl⟩; exact hr,
            fun hu ↦ let ⟨r, hr⟩ := nextV_bij.2 u; ⟨r, hr.symm ▸ hu, hr⟩⟩
        calc B2.card = (B2.image nextV).card :=
              (Finset.card_image_of_injective _ nextV_bij.1).symm
          _ = m - k := by rw [himg, hc1]
      calc cutRim.card ≤ (B1 ∪ B2).card := Finset.card_le_card hsub
        _ ≤ B1.card + B2.card := Finset.card_union_le _ _
        _ = 2 * (m - k) := by rw [hc1, hc2]; ring
    have hk_le_m : k ≤ m :=
      (Finset.card_le_card (Finset.subset_univ _)).trans_eq (Fintype.card_fin m)
    have hnat_bound : k + cutRim.card ≤ 3 * m / 2 := by omega
    rw [hspoke, hrim_eq, ← Nat.cast_add]
    exact_mod_cast hnat_bound
  refine le_antisymm ?_ ?_
  · rw [graphMaxCut_eq_maxCut, maxCut_eq_sup']
    refine Finset.sup'_le properCuts_nonempty _ fun S _ ↦ ?_
    by_cases h0 : (0 : Fin (m + 1)) ∈ S
    · -- Replace S by Finset.univ \ S (same cutWeight, and 0 ∉ Finset.univ \ S)!
      let Sc : Finset (Fin (m + 1)) := Finset.univ \ S
      have h0_not : (0 : Fin (m + 1)) ∉ Sc := by simp [Sc, h0]
      have hsym_cut : cutWeight (graphWeightMatrix (wheelGraph m)) S =
          cutWeight (graphWeightMatrix (wheelGraph m)) Sc := by
        rw [cutWeight_eq_sum, cutWeight_eq_sum]
        congr 1; ext p; simp [Sc]; tauto
      rw [hsym_cut]
      exact hcut_no_hub Sc h0_not
    · exact hcut_no_hub S h0
  · -- Alternating rim cut S_alt = {i.succ | Even i.1} attains ⌊3m / 2⌋ for both even and odd m!
    let S_alt : Finset (Fin (m + 1)) :=
      (Finset.univ.filter fun i : Fin m ↦ Even i.1).image Fin.succ
    have hS_mem : S_alt ∈ properCuts (m + 1) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨(⟨0, by omega⟩ : Fin m).succ, Finset.mem_image_of_mem _ (by simp)⟩, ?_⟩
      intro huniv
      have h0 : (0 : Fin (m + 1)) ∈ S_alt := huniv ▸ Finset.mem_univ 0
      simp [S_alt, Fin.succ_ne_zero] at h0
    have hcut_alt : cutWeight (graphWeightMatrix (wheelGraph m)) S_alt = ((3 * m / 2 : ℕ) : ℝ) := by
      classical
      let P_S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.of fun u v ↦
        if (u ∈ S_alt ∧ v ∉ S_alt) ∨ (u ∉ S_alt ∧ v ∈ S_alt) then 1 else 0
      have hcut_eq : cutWeight (graphWeightMatrix (wheelGraph m)) S_alt =
          ∑ p ∈ upperPairs (m + 1), graphWeightMatrix (wheelGraph m) p.1 p.2 * P_S p.1 p.2 := by
        rw [cutWeight_eq_sum]
        dsimp [P_S]
        rw [← Finset.sum_filter_add_sum_filter_not (upperPairs (m + 1))
          (fun p ↦ (p.1 ∈ S_alt ∧ p.2 ∉ S_alt) ∨ (p.1 ∉ S_alt ∧ p.2 ∈ S_alt))]
        have h0 : ∑ p ∈ (upperPairs (m + 1)).filter
            (fun p ↦ ¬ ((p.1 ∈ S_alt ∧ p.2 ∉ S_alt) ∨ (p.1 ∉ S_alt ∧ p.2 ∈ S_alt))),
            graphWeightMatrix (wheelGraph m) p.1 p.2 *
              (if (p.1 ∈ S_alt ∧ p.2 ∉ S_alt) ∨ (p.1 ∉ S_alt ∧ p.2 ∈ S_alt) then 1 else 0) = 0 :=
          Finset.sum_eq_zero fun p hp ↦ by simp [(Finset.mem_filter.mp hp).2]
        rw [h0, add_zero]
        exact Finset.sum_congr rfl fun p hp ↦ by simp [(Finset.mem_filter.mp hp).2]
      rw [hcut_eq, sum_wheelGraph_edges hm]
      have h0_not : (0 : Fin (m + 1)) ∉ S_alt := by simp [S_alt, Fin.succ_ne_zero]
      have hsucc_mem : ∀ i : Fin m, i.succ ∈ S_alt ↔ Even i.1 := fun i ↦ by
        simp [S_alt, Fin.succ_inj]
      -- Count Even i.1 in Fin m: (m + 1) / 2!
      have hcard_even : (Finset.univ.filter fun i : Fin m ↦ Even i.1).card = (m + 1) / 2 := by
        have h1 : (Finset.univ.filter fun i : Fin m ↦ Even i.1).card =
            ((Finset.range m).filter Even).card := by
          refine Finset.card_bij (fun i _ ↦ i.1)
            (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.2,
              (Finset.mem_filter.mp hi).2⟩)
            (fun _ _ _ _ h ↦ Fin.ext h)
            (fun k hk ↦ ⟨⟨k, Finset.mem_range.mp (Finset.mem_filter.mp hk).1⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩, rfl⟩)
        have hrange : ∀ n : ℕ, ((Finset.range n).filter Even).card = (n + 1) / 2 := by
          intro n
          induction n with
          | zero => simp
          | succ n ih =>
            rw [Finset.range_add_one, Finset.filter_insert]
            rcases Nat.even_or_odd n with ⟨q, rfl⟩ | ⟨q, rfl⟩
            · have hev : Even (q + q) := ⟨q, rfl⟩
              rw [ifPos hev, Finset.card_insert_of_notMem (by simp), ih]; omega
            · have hnot : ¬ Even (2 * q + 1) := by simp
              rw [ifNeg hnot, ih]; omega
        rw [h1, hrange]
      have hspoke : ∑ i : Fin m, P_S 0 i.succ = (((m + 1) / 2 : ℕ) : ℝ) := by
        have h1 : ∀ i : Fin m, P_S 0 i.succ = if Even i.1 then 1 else 0 := fun i ↦ by
          dsimp [P_S]; simp [h0_not, hsucc_mem]
        simp_rw [h1]
        rw [Finset.sum_boole, hcard_even]
      -- Rim sum: if Even m, all m edges cut; if Odd m, m - 1 edges cut!
      rcases Nat.even_or_odd m with hev_m | hodd_m
      · have hrim_even : ∑ p ∈ upperPairs m,
            graphWeightMatrix (cycleGraph m) p.1 p.2 * P_S p.1.succ p.2.succ = (m : ℝ) := by
          rw [← sum_upperPairs_cycleGraph hm]
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          by_cases hadj : (cycleGraph m).Adj p.1 p.2
          · have hflip : (Even p.1.1 ∧ ¬ Even p.2.1) ∨ (¬ Even p.1.1 ∧ Even p.2.1) := by
              obtain ⟨q, hq_eq⟩ := hev_m
              rcases hadj.2 with hmod | hmod
              · by_cases hp1 : p.1.1 + 1 < m
                · rw [Nat.mod_eq_of_lt hp1] at hmod; rw [← hmod]
                  by_cases he : Even p.1.1
                  · exact .inl ⟨he, by simpa [Nat.even_add_one] using he⟩
                  · exact .inr ⟨he, Nat.even_add_one.mpr he⟩
                · have hp1_eq : p.1.1 = m - 1 := by have := p.1.2; omega
                  rw [show p.1.1 + 1 = m by omega, Nat.mod_self] at hmod
                  have hp2_0 : p.2.1 = 0 := hmod.symm
                  have hp1_odd : ¬ Even p.1.1 := by rintro ⟨t, ht⟩; omega
                  exact .inr ⟨hp1_odd, by rw [hp2_0]; exact ⟨0, rfl⟩⟩
              · by_cases hp2 : p.2.1 + 1 < m
                · rw [Nat.mod_eq_of_lt hp2] at hmod; rw [← hmod]
                  by_cases he : Even p.2.1
                  · exact .inr ⟨by simpa [Nat.even_add_one] using he, he⟩
                  · exact .inl ⟨Nat.even_add_one.mpr he, he⟩
                · have hp2_eq : p.2.1 = m - 1 := by have := p.2.2; omega
                  rw [show p.2.1 + 1 = m by omega, Nat.mod_self] at hmod
                  have hp2_odd : ¬ Even p.2.1 := by rintro ⟨t, ht⟩; omega
                  exact .inl ⟨by rw [← hmod]; exact ⟨0, rfl⟩, hp2_odd⟩
            have hPS1 : P_S p.1.succ p.2.succ = 1 := by
              dsimp [P_S]; rw [ifPos]; simp only [hsucc_mem]; exact hflip
            rw [hPS1, mul_one]
          · rw [graphWeightMatrix_apply_of_not_adj hadj, zero_mul]
        obtain ⟨q, rfl⟩ := hev_m
        rw [hspoke, hrim_even]
        have h1 : (q + q + 1) / 2 = q := by omega
        have h2 : 3 * (q + q) / 2 = 3 * q := by omega
        rw [h1, h2]; push_cast; ring
      · -- Odd m: rim sum equals cutWeight of S₀ on C_m = m - 1!
        let S₀ : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ Even i.1
        have hrim_odd : ∑ p ∈ upperPairs m,
            graphWeightMatrix (cycleGraph m) p.1 p.2 * P_S p.1.succ p.2.succ =
            cutWeight (graphWeightMatrix (cycleGraph m)) S₀ := by
          rw [cutWeight_eq_sum]
          rw [← Finset.sum_filter_add_sum_filter_not (upperPairs m)
            (fun p ↦ (p.1 ∈ S₀ ∧ p.2 ∉ S₀) ∨ (p.1 ∉ S₀ ∧ p.2 ∈ S₀))]
          have h0 : ∑ p ∈ (upperPairs m).filter
              (fun p ↦ ¬ ((p.1 ∈ S₀ ∧ p.2 ∉ S₀) ∨ (p.1 ∉ S₀ ∧ p.2 ∈ S₀))),
              graphWeightMatrix (cycleGraph m) p.1 p.2 * P_S p.1.succ p.2.succ = 0 :=
            Finset.sum_eq_zero fun p hp ↦ by
              have hn := (Finset.mem_filter.mp hp).2
              dsimp [P_S]
              simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and] at hn
              have hn' : ¬ ((p.1.succ ∈ S_alt ∧ p.2.succ ∉ S_alt) ∨
                  (p.1.succ ∉ S_alt ∧ p.2.succ ∈ S_alt)) := by
                simpa only [hsucc_mem] using hn
              rw [ifNeg hn', mul_zero]
          rw [h0, add_zero]
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          have hc := (Finset.mem_filter.mp hp).2
          dsimp [P_S]
          simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and] at hc
          rw [ifPos (by simpa [hsucc_mem] using hc), mul_one]
        -- We already proved cutWeight S₀ ≤ graphMaxCut (cycleGraph m) = m - 1, and Let's compute
        -- directly:
        -- Actually, S₀ cuts all m - 1 edges except (0, m - 1)!
        have hcut_S0 : cutWeight (graphWeightMatrix (cycleGraph m)) S₀ = (m : ℝ) - 1 := by
          rw [cutWeight_eq_sum]
          rw [← Finset.sum_filter_add_sum_filter_not
            ((upperPairs m).filter fun p ↦ (p.1 ∈ S₀ ∧ p.2 ∉ S₀) ∨ (p.1 ∉ S₀ ∧ p.2 ∈ S₀))
            (fun p ↦ (cycleGraph m).Adj p.1 p.2)]
          have h0 : ∑ p ∈ ((upperPairs m).filter
              fun p ↦ (p.1 ∈ S₀ ∧ p.2 ∉ S₀) ∨ (p.1 ∉ S₀ ∧ p.2 ∈ S₀)).filter
              (fun p ↦ ¬ (cycleGraph m).Adj p.1 p.2),
              graphWeightMatrix (cycleGraph m) p.1 p.2 = 0 :=
            Finset.sum_eq_zero fun p hp ↦
              graphWeightMatrix_apply_of_not_adj (Finset.mem_filter.mp hp).2
          rw [h0, add_zero, Finset.filter_comm, upperPairs_filter_cycleGraph hm]
          obtain ⟨q, hq_eq⟩ := hodd_m
          have hfilt_img : (Finset.univ.image (cycleUpperEdge hm)).filter
              (fun p ↦ (p.1 ∈ S₀ ∧ p.2 ∉ S₀) ∨ (p.1 ∉ S₀ ∧ p.2 ∈ S₀)) =
              (Finset.univ.erase (⟨m - 1, by omega⟩ : Fin m)).image (cycleUpperEdge hm) := by
            ext p
            simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, and_true,
              Finset.mem_erase]
            constructor
            · rintro ⟨⟨k, rfl⟩, hcross⟩
              refine ⟨k, ⟨fun hk_last ↦ ?_, rfl⟩⟩
              subst hk_last
              rw [cycleUpperEdge_of_not_lt hm (by change ¬ (m - 1 + 1 < m); omega)] at hcross
              have h0_in : (⟨0, by omega⟩ : Fin m) ∈ S₀ := by simp [S₀]
              have hm1_in : (⟨m - 1, by omega⟩ : Fin m) ∈ S₀ := by
                simp [S₀, show Even (m - 1) from ⟨q, by omega⟩]
              tauto
            · rintro ⟨k, ⟨hk_ne, rfl⟩⟩
              refine ⟨⟨k, rfl⟩, ?_⟩
              have hk_lt : k.1 + 1 < m := by
                have := k.2; have : k.1 ≠ m - 1 := fun h ↦ hk_ne (Fin.ext h); omega
              rw [cycleUpperEdge_of_lt hm hk_lt]
              by_cases hev : Even k.1
              · exact .inl ⟨by simp [S₀, hev], by simp [S₀, show ¬ Even (k.1 +
                1) by simpa [Nat.even_add_one] using hev]⟩
              · exact .inr ⟨by simp [S₀, hev], by simp [S₀, Nat.even_add_one.mpr hev]⟩
          rw [hfilt_img, Finset.sum_image (fun _ _ _ _ h ↦ cycleUpperEdge_injective hm h)]
          have h1_all : ∀ k ∈ Finset.univ.erase (⟨m - 1, by omega⟩ : Fin m),
              graphWeightMatrix (cycleGraph m) (cycleUpperEdge hm k).1 (cycleUpperEdge hm k).2 =
                1 := by
            intro k _
            have hmem : cycleUpperEdge hm k ∈ (upperPairs m).filter
                (fun p ↦ (cycleGraph m).Adj p.1 p.2) := by
              rw [upperPairs_filter_cycleGraph hm]
              exact Finset.mem_image_of_mem _ (Finset.mem_univ k)
            exact graphWeightMatrix_apply_of_adj (Finset.mem_filter.mp hmem).2
          rw [Finset.sum_congr rfl h1_all, Finset.sum_const,
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin, nsmul_eq_mul, mul_one,
            Nat.cast_sub hm1, Nat.cast_one]
        obtain ⟨q, rfl⟩ := hodd_m
        rw [hspoke, hrim_odd, hcut_S0]
        have h1 : (2 * q + 1 + 1) / 2 = q + 1 := by omega
        have h2 : 3 * (2 * q + 1) / 2 = 3 * q + 1 := by omega
        rw [h1, h2]; push_cast; ring
    rw [← hcut_alt]
    exact Finset.le_sup' (cutWeight (graphWeightMatrix (wheelGraph m))) hS_mem

private theorem wheel_even_uCp_le {m : ℕ} (hm : 3 ≤ m) :
    have : Fact (2 ≤ m + 1) := ⟨by omega⟩
    uCpGraph (wheelGraph m) ≤ 25 * (m : ℝ) / 16 := by
  have : Fact (2 ≤ m + 1) := ⟨by omega⟩
  have hm1 : 1 ≤ m := by omega
  have hWW := isWeightMatrix_graphWeightMatrix (wheelGraph m)
  let b_fac (e : Fin m) : Fin (m + 1) → ℝ := fun u ↦
    if u = 0 then 1 / 2
    else if u = e.succ ∨ u = (cycFin hm1 (e.1 + 1)).succ then 1
    else 0
  let Z : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    ∑ e : Fin m, Matrix.vecMulVec (b_fac e) (b_fac e)
  have hb_nn : ∀ (e : Fin m) (u : Fin (m + 1)), 0 ≤ b_fac e u := fun e u ↦ by
    dsimp [b_fac]; split_ifs <;> norm_num
  have hZ_cp : Z.IsCompletelyPositiveMatrix := by
    have hfin : ∀ s : Finset (Fin m),
        (∑ e ∈ s, Matrix.vecMulVec (b_fac e) (b_fac e)).IsCompletelyPositiveMatrix := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty =>
        rw [Finset.sum_empty]
        have h0 : (0 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) =
            Matrix.vecMulVec (fun _ ↦ 0) (fun _ ↦ 0) := by
          ext i j; simp [Matrix.vecMulVec_apply]
        rw [h0]
        exact Matrix.isCompletelyPositiveMatrix_vecMulVec_self (fun _ ↦ le_rfl)
      | insert e s he ih =>
        rw [Finset.sum_insert he]
        exact (Matrix.isCompletelyPositiveMatrix_vecMulVec_self (hb_nn e)).add ih
    exact hfin Finset.univ
  have hZ_cov : ∀ u v : Fin (m + 1), u < v →
      graphWeightMatrix (wheelGraph m) u v ≤ Z u v := by
    intro u v huv
    classical
    rw [graphWeightMatrix_apply]
    by_cases hadj : (wheelGraph m).Adj u v
    · rw [ifPos hadj]
      by_cases hu0 : u = 0
      · subst hu0
        have hv0 : v ≠ 0 := huv.ne'
        set i : Fin m := v.pred hv0
        have hvi : i.succ = v := Fin.succ_pred v hv0
        rw [← hvi]
        let e_prev : Fin m := cycFin hm1 (i.1 + (m - 1))
        have he_prev_next : cycFin hm1 (e_prev.1 + 1) = i := Fin.ext <| by
          simp only [e_prev, cycFin_val]
          calc ((i.1 + (m - 1)) % m + 1) % m
              = (i.1 + (m - 1) + 1) % m := Nat.mod_add_mod _ _ _
            _ = (i.1 + m) % m := by congr 1; omega
            _ = i.1 := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
        have he_ne : i ≠ e_prev := fun heq ↦ by
          have hmod : i.1 = (i.1 + (m - 1)) % m := congrArg Fin.val heq
          by_cases hi0 : i.1 = 0
          · rw [hi0, zero_add, Nat.mod_eq_of_lt (by omega)] at hmod; omega
          · have h1 : (i.1 + (m - 1)) % m = i.1 - 1 := by
              rw [show i.1 + (m - 1) = (i.1 - 1) + m by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by have := i.2; omega)]
            rw [h1] at hmod; omega
        have hsub : ({i, e_prev} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
        have hge := Finset.sum_le_sum_of_subset_of_nonneg hsub
          (f := fun e ↦ Matrix.vecMulVec (b_fac e) (b_fac e) 0 i.succ)
          (fun e _ _ ↦ mul_nonneg (hb_nn e 0) (hb_nn e i.succ))
        rw [Finset.sum_pair he_ne] at hge
        have hi_val : Matrix.vecMulVec (b_fac i) (b_fac i) 0 i.succ = 1 / 2 := by
          simp [Matrix.vecMulVec_apply, b_fac, Fin.succ_ne_zero]
        have hp_val : Matrix.vecMulVec (b_fac e_prev) (b_fac e_prev) 0 i.succ = 1 / 2 := by
          simp [Matrix.vecMulVec_apply, b_fac, Fin.succ_ne_zero, he_prev_next]
        dsimp [Z]; simp only [Matrix.sum_apply]; linarith
      · have hv0 : v ≠ 0 := by intro h; subst h; exact not_lt_zero huv
        set i := u.pred hu0; set j := v.pred hv0
        have hui : i.succ = u := Fin.succ_pred u hu0
        have hvj : j.succ = v := Fin.succ_pred v hv0
        dsimp [wheelGraph] at hadj
        simp only [difNeg hu0, difNeg hv0] at hadj
        rw [← hui, ← hvj]
        rcases hadj.2 with hmod | hmod
        · have hge := Finset.single_le_sum
            (f := fun e : Fin m ↦ Matrix.vecMulVec (b_fac e) (b_fac e) i.succ j.succ)
            (fun e _ ↦ mul_nonneg (hb_nn e _) (hb_nn e _)) (Finset.mem_univ i)
          have hc : cycFin hm1 (i.1 + 1) = j := Fin.ext hmod
          have h1 : Matrix.vecMulVec (b_fac i) (b_fac i) i.succ j.succ = 1 := by
            simp [Matrix.vecMulVec_apply, b_fac, Fin.succ_ne_zero, hc]
          dsimp [Z]; simp only [Matrix.sum_apply]; linarith
        · have hge := Finset.single_le_sum
            (f := fun e : Fin m ↦ Matrix.vecMulVec (b_fac e) (b_fac e) i.succ j.succ)
            (fun e _ ↦ mul_nonneg (hb_nn e _) (hb_nn e _)) (Finset.mem_univ j)
          have hc : cycFin hm1 (j.1 + 1) = i := Fin.ext hmod
          have h1 : Matrix.vecMulVec (b_fac j) (b_fac j) i.succ j.succ = 1 := by
            simp [Matrix.vecMulVec_apply, b_fac, Fin.succ_ne_zero, hc]
          dsimp [Z]; simp only [Matrix.sum_apply]; linarith
    · rw [ifNeg hadj]
      dsimp [Z]; simp only [Matrix.sum_apply]
      exact Finset.sum_nonneg fun e _ ↦ mul_nonneg (hb_nn e u) (hb_nn e v)
  have hZ_cost : (1 / 4 : ℝ) * ∑ u : Fin (m + 1), ∑ v : Fin (m + 1), Z u v =
      25 * (m : ℝ) / 16 := by
    have hswap : (∑ u : Fin (m + 1), ∑ v : Fin (m + 1), Z u v) =
        ∑ e : Fin m, (∑ u : Fin (m + 1), b_fac e u) ^ 2 := by
      simp only [Z, Matrix.sum_apply, Matrix.vecMulVec_apply]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext v; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      simp [← Finset.mul_sum, ← Finset.sum_mul, sq]
    have hb_sum : ∀ e : Fin m, ∑ u : Fin (m + 1), b_fac e u = 5 / 2 := fun e ↦ by
      rw [Fin.sum_univ_succ]
      have hne_next : e ≠ cycFin hm1 (e.1 + 1) := fun h ↦ by
        have hmod : e.1 = (e.1 + 1) % m := congrArg Fin.val h
        by_cases he1 : e.1 + 1 < m
        · rw [Nat.mod_eq_of_lt he1] at hmod; omega
        · rw [show e.1 + 1 = m by have := e.2; omega, Nat.mod_self] at hmod; omega
      have hrim_b : ∑ i : Fin m, b_fac e i.succ = 2 := by
        have h1 : ∀ i : Fin m, b_fac e i.succ =
            if i ∈ ({e, cycFin hm1 (e.1 + 1)} : Finset (Fin m)) then 1 else 0 := fun i ↦ by
          simp [b_fac, Fin.succ_ne_zero, Fin.succ_inj]
        simp_rw [h1]
        rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter,
          Finset.card_pair hne_next]
        norm_num
      have h0_b : b_fac e 0 = 1 / 2 := by simp [b_fac]
      rw [h0_b, hrim_b]; norm_num
    rw [hswap]
    simp_rw [hb_sum]
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
  rw [uCpGraph_eq_uCp, ← hZ_cost]
  exact (prop_cp_duality hWW).1.2 ⟨Z, ⟨hZ_cp, hZ_cov⟩, rfl⟩

private theorem wheel_even_uSdpDelta_ge {m : ℕ} (hm : 3 ≤ m) (hev_m : Even m) :
    have : Fact (2 ≤ m + 1) := ⟨by omega⟩
    25 * (m : ℝ) / 16 ≤ uSdpDeltaGraph (wheelGraph m) := by
  have : Fact (2 ≤ m + 1) := ⟨by omega⟩
  have : Fact (2 ≤ m) := ⟨by omega⟩
  let v_alt : Fin m → ℝ := fun i ↦ if Even i.1 then 1 else -1
  have hv_pm : ∀ i : Fin m, v_alt i = 1 ∨ v_alt i = -1 := fun i ↦ by
    dsimp [v_alt]; split_ifs <;> simp
  let P : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.of fun u w ↦
    if hu : u = 0 then (if w = 0 then 0 else 5 / 8)
    else if hw : w = 0 then 5 / 8
    else (15 / 16 : ℝ) * (1 - v_alt (u.pred hu) * v_alt (w.pred hw)) / 2
  have hPsym : P.IsSymm := by
    ext u w
    by_cases hu : u = 0 <;> by_cases hw : w = 0
    · subst hu hw; rfl
    · subst hu; simp [P, hw]
    · subst hw; simp [P, hu]
    · simp only [Matrix.transpose_apply, P, Matrix.of_apply, difNeg hu, difNeg hw]; ring
  have hPdiag : ∀ u, P u u = 0 := fun u ↦ by
    by_cases hu : u = 0
    · subst hu; simp [P]
    · dsimp [P]; rw [difNeg hu, difNeg hu]
      rcases hv_pm (u.pred hu) with h | h <;> rw [h] <;> norm_num
  have hP_psd : (allOnesMatrix (m + 1) - (2 : ℝ) • P).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      ((allOnesMatrix_isSymm (m + 1)).sub (hPsym.smul 2)) fun w ↦ ?_
    simp only [star_trivial]
    have hsos : w ⬝ᵥ ((allOnesMatrix (m + 1) - (2 : ℝ) • P) *ᵥ w) =
        (w 0 - (1 / 4 : ℝ) * ∑ i : Fin m, w i.succ) ^ 2 +
        (15 / 16 : ℝ) * (∑ i : Fin m, v_alt i * w i.succ) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_succ]
      have hrow0 : (allOnesMatrix (m + 1) - (2 : ℝ) • P) 0 0 * w 0 +
          ∑ j : Fin m, (allOnesMatrix (m + 1) - (2 : ℝ) • P) 0 j.succ * w j.succ =
          w 0 - (1 / 4 : ℝ) * ∑ j : Fin m, w j.succ := by
        have h00 : (allOnesMatrix (m + 1) - (2 : ℝ) • P) 0 0 = 1 := by simp [P]
        have h0j : ∀ j : Fin m, (allOnesMatrix (m + 1) - (2 : ℝ) • P) 0 j.succ = -1 / 4 :=
          fun j ↦ by simp [P, Fin.succ_ne_zero]; norm_num
        rw [h00]; simp_rw [h0j, ← Finset.mul_sum]; ring
      have hrow_i : ∀ i : Fin m,
          (allOnesMatrix (m + 1) - (2 : ℝ) • P) i.succ 0 * w 0 +
          ∑ j : Fin m, (allOnesMatrix (m + 1) - (2 : ℝ) • P) i.succ j.succ * w j.succ =
          -(1 / 4 : ℝ) * w 0 + (1 / 16 : ℝ) * (∑ j : Fin m, w j.succ) +
          (15 / 16 : ℝ) * v_alt i * ∑ j : Fin m, v_alt j * w j.succ := fun i ↦ by
        have hi0 : (allOnesMatrix (m + 1) - (2 : ℝ) • P) i.succ 0 = -1 / 4 := by
          simp [P, Fin.succ_ne_zero]; norm_num
        have hij : ∀ j : Fin m, (allOnesMatrix (m + 1) - (2 : ℝ) • P) i.succ j.succ =
            1 / 16 + (15 / 16 : ℝ) * v_alt i * v_alt j := fun j ↦ by
          simp [P, Fin.succ_ne_zero]; ring
        rw [hi0]
        simp_rw [hij, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc,
          ← Finset.mul_sum]
        ring
      rw [hrow0]
      simp_rw [hrow_i]
      have hsum_i : ∑ i : Fin m, w i.succ *
          (-(1 / 4 : ℝ) * w 0 + (1 / 16 : ℝ) * (∑ j : Fin m, w j.succ) +
            (15 / 16 : ℝ) * v_alt i * ∑ j : Fin m, v_alt j * w j.succ) =
          -(1 / 4 : ℝ) * w 0 * (∑ i : Fin m, w i.succ) +
          (1 / 16 : ℝ) * (∑ i : Fin m, w i.succ) ^ 2 +
          (15 / 16 : ℝ) * (∑ i : Fin m, v_alt i * w i.succ) ^ 2 := by
        simp only [mul_add, Finset.sum_add_distrib]
        congr 1
        · congr 1
          · rw [← Finset.sum_mul]; ring
          · rw [← Finset.sum_mul, sq]; ring
        · rw [sq, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hsum_i]; ring
    rw [hsos]; positivity
  have hP_tri : SatisfiesPathIneq P := by
    have hP0L : ∀ {x : Fin (m + 1)}, x ≠ 0 → P 0 x = 5 / 8 := fun hx ↦ by simp [P, hx]
    have hP0R : ∀ {x : Fin (m + 1)}, x ≠ 0 → P x 0 = 5 / 8 := fun hx ↦ by simp [P, hx]
    have hPrim : ∀ {x y : Fin (m + 1)} (hx : x ≠ 0) (hy : y ≠ 0),
        P x y = (15 / 16 : ℝ) * (1 - v_alt (x.pred hx) * v_alt (y.pred hy)) / 2 :=
      fun hx hy ↦ by simp [P, hx, hy]
    intro u v w huv huw hvw
    by_cases hu0 : u = 0
    · subst hu0
      have hv0 : v ≠ 0 := huv.symm
      have hw0 : w ≠ 0 := huw.symm
      rw [hP0L hv0, hP0L hw0, hPrim hw0 hv0]
      rcases hv_pm (w.pred hw0) with hw | hw <;> rcases hv_pm (v.pred hv0) with hv | hv <;>
        rw [hw, hv] <;> norm_num
    · by_cases hv0 : v = 0
      · subst hv0
        have hw0 : w ≠ 0 := hvw.symm
        rw [hP0R hu0, hPrim hu0 hw0, hP0R hw0]
        rcases hv_pm (u.pred hu0) with hu | hu <;> rcases hv_pm (w.pred hw0) with hw | hw <;>
          rw [hu, hw] <;> norm_num
      · by_cases hw0 : w = 0
        · subst hw0
          rw [hPrim hu0 hv0, hP0R hu0, hP0L hv0]
          rcases hv_pm (u.pred hu0) with hu | hu <;> rcases hv_pm (v.pred hv0) with hv | hv <;>
            rw [hu, hv] <;> norm_num
        · rw [hPrim hu0 hv0, hPrim hu0 hw0, hPrim hw0 hv0]
          rcases hv_pm (u.pred hu0) with hu | hu <;> rcases hv_pm (v.pred hv0) with hv | hv <;>
            rcases hv_pm (w.pred hw0) with hw | hw <;> rw [hu, hv, hw] <;> norm_num
  have hP_obj : ∑ p ∈ upperPairs (m + 1),
      graphWeightMatrix (wheelGraph m) p.1 p.2 * P p.1 p.2 = 25 * (m : ℝ) / 16 := by
    rw [sum_wheelGraph_edges hm]
    have hspoke : ∑ i : Fin m, P 0 i.succ = (5 / 8 : ℝ) * (m : ℝ) := by
      simp [P, Fin.succ_ne_zero]; ring
    have hrim : ∑ p ∈ upperPairs m,
        graphWeightMatrix (cycleGraph m) p.1 p.2 * P p.1.succ p.2.succ =
        (15 / 16 : ℝ) * (m : ℝ) := by
      rw [← mul_comm (m : ℝ), ← sum_upperPairs_cycleGraph hm, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      classical
      by_cases hadj : (cycleGraph m).Adj p.1 p.2
      · obtain ⟨q, hq_eq⟩ := hev_m
        have hprod_neg : v_alt p.1 * v_alt p.2 = -1 := by
          rcases hadj.2 with hmod | hmod
          · by_cases hp1 : p.1.1 + 1 < m
            · rw [Nat.mod_eq_of_lt hp1] at hmod
              by_cases he : Even p.1.1
              · have hn : ¬ Even p.2.1 := by rw [← hmod]; simpa [Nat.even_add_one] using he
                simp [v_alt, he, hn]
              · have he2 : Even p.2.1 := by rw [← hmod]; exact Nat.even_add_one.mpr he
                simp [v_alt, he, he2]
            · rw [show p.1.1 + 1 = m by have := p.1.2; omega, Nat.mod_self] at hmod
              have hp1_eq : p.1.1 = m - 1 := by have := p.1.2; omega
              have hp1_odd : ¬ Even p.1.1 := by rintro ⟨t, ht⟩; omega
              have hp2_ev : Even p.2.1 := by rw [← hmod]; exact ⟨0, rfl⟩
              simp [v_alt, hp1_odd, hp2_ev]
          · by_cases hp2 : p.2.1 + 1 < m
            · rw [Nat.mod_eq_of_lt hp2] at hmod
              by_cases he : Even p.2.1
              · have hn : ¬ Even p.1.1 := by rw [← hmod]; simpa [Nat.even_add_one] using he
                simp [v_alt, he, hn]
              · have he1 : Even p.1.1 := by rw [← hmod]; exact Nat.even_add_one.mpr he
                simp [v_alt, he, he1]
            · rw [show p.2.1 + 1 = m by have := p.2.2; omega, Nat.mod_self] at hmod
              have hp2_eq : p.2.1 = m - 1 := by have := p.2.2; omega
              have hp2_odd : ¬ Even p.2.1 := by rintro ⟨t, ht⟩; omega
              have hp1_ev : Even p.1.1 := by rw [← hmod]; exact ⟨0, rfl⟩
              simp [v_alt, hp1_ev, hp2_odd]
        rw [graphWeightMatrix_apply_of_adj hadj]
        simp [P, Fin.succ_ne_zero, hprod_neg]; norm_num
      · rw [graphWeightMatrix_apply_of_not_adj hadj, zero_mul, zero_mul]
    rw [hspoke, hrim]; ring
  rw [uSdpDeltaGraph_eq_uSdpDelta, ← hP_obj]
  exact (isGreatest_uSdpDelta _).2 ⟨P, ⟨⟨hPsym, hPdiag, hP_psd⟩, hP_tri⟩, rfl⟩

private theorem wheel_odd_uCpDelta_le {m : ℕ} (hm : 3 ≤ m) (hodd_m : Odd m) :
    have : Fact (2 ≤ m + 1) := ⟨by omega⟩
    uCpDeltaGraph (wheelGraph m) ≤ (5 * (m : ℝ) + 1) ^ 2 / (16 * ((m : ℝ) + 1)) := by
  have : Fact (2 ≤ m + 1) := ⟨by omega⟩
  have hm1 : 1 ≤ m := by omega
  have hmR_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  obtain ⟨⟨P, ⟨⟨hPW, hPcop⟩, hPtri⟩, hPval⟩, _⟩ :=
    isGreatest_uCpDelta (graphWeightMatrix (wheelGraph m))
  dsimp only at hPval
  rw [uCpDeltaGraph_eq_uCpDelta, ← hPval, sum_wheelGraph_edges hm]
  let P_rim : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j ↦ P i.succ j.succ
  have hPrim_sym : P_rim.IsSymm := by
    ext i j
    simp only [Matrix.transpose_apply, P_rim, Matrix.of_apply]
    exact Matrix.IsSymm.ext_iff.mp hPW.symm i.succ j.succ
  have hPrim_diag : ∀ i, P_rim i i = 0 := fun i ↦ hPW.diag_zero i.succ
  have hPrim_tri : SatisfiesPathIneq P_rim := fun i j k hij hik hjk ↦
    hPtri i.succ j.succ k.succ (Fin.succ_inj.ne.mpr hij) (Fin.succ_inj.ne.mpr hik)
      (Fin.succ_inj.ne.mpr hjk)
  have hchord := odd_cycle_chord_pairing hm hodd_m hPrim_sym hPrim_diag hPrim_tri
  set x : ℝ := ((m : ℝ) + 1) / 4
  let w : Fin (m + 1) → ℝ := fun u ↦ if u = 0 then x else 1
  have hw_nn : ∀ u, 0 ≤ w u := fun u ↦ by dsimp [w, x]; split_ifs <;> positivity
  have hcop_w := hPcop w hw_nn
  rw [quadForm_allOnes_sub_two hPW.symm hPW.diag_zero w] at hcop_w
  have hw_sum : ∑ u : Fin (m + 1), w u = x + (m : ℝ) := by
    rw [Fin.sum_univ_succ]; simp [w, Fin.succ_ne_zero]
  have hw_pairs : ∑ p ∈ upperPairs (m + 1), w p.1 * w p.2 * P p.1 p.2 =
      x * (∑ i : Fin m, P 0 i.succ) + ∑ p ∈ upperPairs m, P_rim p.1 p.2 := by
    classical
    rw [← Finset.sum_filter_add_sum_filter_not (upperPairs (m + 1)) (fun p ↦ p.1 = 0)]
    congr 1
    · have himg : (upperPairs (m + 1)).filter (fun p ↦ p.1 = 0) =
          (Finset.univ : Finset (Fin m)).image (fun i ↦ (0, i.succ)) := by
        ext ⟨u, v⟩
        simp only [Finset.mem_filter, mem_upperPairs, Finset.mem_image, Finset.mem_univ,
          true_and, Prod.mk.injEq]
        exact ⟨by rintro ⟨hlt, rfl⟩; exact ⟨v.pred hlt.ne', rfl, Fin.succ_pred v hlt.ne'⟩,
          by rintro ⟨i, rfl, rfl⟩; exact ⟨Fin.succ_pos i, rfl⟩⟩
      rw [himg, Finset.sum_image (fun i _ j _ h ↦ Fin.succ_inj.mp (Prod.mk.inj h).2),
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [w, Fin.succ_ne_zero]
    · have himg : (upperPairs (m + 1)).filter (fun p ↦ ¬ p.1 = 0) =
          (upperPairs m).image (fun p ↦ (p.1.succ, p.2.succ)) := by
        ext ⟨u, v⟩
        simp only [Finset.mem_filter, mem_upperPairs, Finset.mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨hlt, hu0⟩
          have hv0 : v ≠ 0 := by intro h; subst h; exact not_lt_zero hlt
          refine ⟨(u.pred hu0, v.pred hv0), ?_, Fin.succ_pred u hu0, Fin.succ_pred v hv0⟩
          rw [← Fin.succ_lt_succ_iff, Fin.succ_pred, Fin.succ_pred]; exact hlt
        · rintro ⟨⟨a, b⟩, hab, rfl, rfl⟩
          exact ⟨Fin.succ_lt_succ_iff.mpr hab, Fin.succ_ne_zero a⟩
      rw [himg, Finset.sum_image (fun ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h ↦
        Prod.ext (Fin.succ_inj.mp (Prod.mk.inj h).1) (Fin.succ_inj.mp (Prod.mk.inj h).2))]
      exact Finset.sum_congr rfl fun p _ ↦ by simp [w, Fin.succ_ne_zero, P_rim]
  rw [hw_sum, hw_pairs] at hcop_w
  have h4x : 4 * x = (m : ℝ) + 1 := by dsimp [x]; ring
  have hsum_le : ((m : ℝ) + 1) *
      ((∑ i : Fin m, P 0 i.succ) +
       ∑ p ∈ upperPairs m, graphWeightMatrix (cycleGraph m) p.1 p.2 * P p.1.succ p.2.succ) ≤
      (x + (m : ℝ)) ^ 2 := by
    dsimp [P_rim] at hchord hcop_w
    have h4xB : 4 * (x * ∑ i : Fin m, P 0 i.succ) =
        ((m : ℝ) + 1) * ∑ i : Fin m, P 0 i.succ := by
      rw [← mul_assoc, h4x]
    linarith [hcop_w, hchord, h4xB]
  rw [le_div_iff₀ (by positivity)]
  have hxm_sq : 16 * (x + (m : ℝ)) ^ 2 = (5 * (m : ℝ) + 1) ^ 2 := by dsimp [x]; ring
  nlinarith

private theorem wheel_odd_uSdpDelta_ge {m : ℕ} (hm : 3 ≤ m) (hodd_m : Odd m) :
    have : Fact (2 ≤ m + 1) := ⟨by omega⟩
    (5 * (m : ℝ) + 1) ^ 2 / (16 * ((m : ℝ) + 1)) ≤ uSdpDeltaGraph (wheelGraph m) := by
  have : Fact (2 ≤ m + 1) := ⟨by omega⟩
  have hm1 : 1 ≤ m := by omega
  have hmR_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hmR_ge3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  obtain ⟨hsq, hsum_i, hsum_h, hedge_cut⟩ := oddCycleSign_properties hm hodd_m
  have hs_pm : ∀ (h i : Fin m), oddCycleSign h i = 1 ∨ oddCycleSign h i = -1 := fun h i ↦ by
    rw [oddCycleSign_apply]; split_ifs <;> simp
  set x : ℝ := ((m : ℝ) + 1) / 4
  set s_sp : ℝ := (1 + x / (m : ℝ)) / 2
  set c : ℝ := ((m : ℝ) ^ 2 - x ^ 2) / ((m : ℝ) ^ 2 - 1)
  have hx_ge1 : 1 ≤ x := by dsimp [x]; linarith
  have hx_le_m : x ≤ (m : ℝ) := by dsimp [x]; linarith
  have hc_nn : 0 ≤ c := div_nonneg (by nlinarith) (by nlinarith)
  have hc_le1 : c ≤ 1 := (div_le_one (by nlinarith)).mpr (by nlinarith)
  let P_h (h : Fin m) : Matrix (Fin m) (Fin m) ℝ :=
    Matrix.of fun i j ↦ (1 - oddCycleSign h i * oddCycleSign h j) / 2
  let P : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.of fun u w ↦
    if hu : u = 0 then (if w = 0 then 0 else s_sp)
    else if hw : w = 0 then s_sp
    else (c / (m : ℝ)) * ∑ h : Fin m, P_h h (u.pred hu) (w.pred hw)
  have hPsym : P.IsSymm := by
    ext u w
    by_cases hu : u = 0 <;> by_cases hw : w = 0
    · subst hu hw; rfl
    · subst hu; simp [P, hw]
    · subst hw; simp [P, hu]
    · simp only [Matrix.transpose_apply, P, Matrix.of_apply, difNeg hu, difNeg hw, P_h]
      congr 1; refine Finset.sum_congr rfl fun h _ ↦ by rw [mul_comm]
  have hPdiag : ∀ u, P u u = 0 := fun u ↦ by
    by_cases hu : u = 0
    · subst hu; simp [P]
    · simp [P, hu, P_h, ← sq, hsq]
  have hP_psd : (allOnesMatrix (m + 1) - (2 : ℝ) • P).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      ((allOnesMatrix_isSymm (m + 1)).sub (hPsym.smul 2)) fun w ↦ ?_
    simp only [star_trivial]
    set W_rim := ∑ i : Fin m, w i.succ
    let A_h : Fin m → ℝ := fun h ↦ ∑ i : Fin m, oddCycleSign h i * w i.succ
    have hsum_Ah : ∑ h : Fin m, A_h h = W_rim := by
      dsimp [A_h, W_rim]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_mul, hsum_h i, one_mul]
    have hsos : w ⬝ᵥ ((allOnesMatrix (m + 1) - (2 : ℝ) • P) *ᵥ w) =
        (w 0 - (x / (m : ℝ)) * W_rim) ^ 2 +
        (c / (m : ℝ)) * ∑ h : Fin m, (A_h h - W_rim / (m : ℝ)) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_succ]
      have h00 : (allOnesMatrix (m + 1) - (2 : ℝ) • P) 0 0 = 1 := by simp [P]
      have h0j : ∀ j : Fin m, (allOnesMatrix (m + 1) - (2 : ℝ) • P) 0 j.succ = -(x / (m : ℝ)) :=
        fun j ↦ by simp [P, Fin.succ_ne_zero, s_sp]; ring
      have hi0 : ∀ i : Fin m, (allOnesMatrix (m + 1) - (2 : ℝ) • P) i.succ 0 = -(x / (m : ℝ)) :=
        fun i ↦ by simp [P, Fin.succ_ne_zero, s_sp]; ring
      have hij : ∀ i j : Fin m, (allOnesMatrix (m + 1) - (2 : ℝ) • P) i.succ j.succ =
          (1 - c) + (c / (m : ℝ)) * ∑ h : Fin m, oddCycleSign h i * oddCycleSign h j := by
        intro i j
        simp only [allOnesMatrix_apply, P, Fin.succ_ne_zero, ↓reduceDIte,
          Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Fin.pred_succ,
          P_h]
        have hsum_sub : ∑ h : Fin m, (1 - oddCycleSign h i * oddCycleSign h j) / 2 =
            ((m : ℝ) - ∑ h : Fin m, oddCycleSign h i * oddCycleSign h j) / 2 := by
          simp only [sub_div, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const,
            Finset.card_fin, nsmul_eq_mul, mul_one]
        rw [hsum_sub]; field_simp [hmR_pos.ne']; ring
      rw [h00]; simp_rw [h0j, hi0, hij]
      have hrim_quad : ∑ i : Fin m, w i.succ *
          (-(x / (m : ℝ)) * w 0 + ∑ j : Fin m,
            ((1 - c) + (c / (m : ℝ)) * ∑ h : Fin m, oddCycleSign h i * oddCycleSign h j) *
              w j.succ) =
          -(x / (m : ℝ)) * w 0 * W_rim + (1 - c) * W_rim ^ 2 +
            (c / (m : ℝ)) * ∑ h : Fin m, (A_h h) ^ 2 := by
        simp only [mul_add, add_mul, Finset.sum_add_distrib, ← add_assoc]
        congr 1
        · congr 1
          · dsimp [W_rim]; rw [← Finset.sum_mul]; ring
          · dsimp [W_rim]; simp only [← Finset.mul_sum, ← Finset.sum_mul, sq]; ring
        · simp only [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun h _ ↦ ?_
          dsimp [A_h]; rw [sq, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [← Finset.mul_sum, hrim_quad]
      have hAh_sos : ∑ h : Fin m, (A_h h - W_rim / (m : ℝ)) ^ 2 =
          (∑ h : Fin m, (A_h h) ^ 2) - W_rim ^ 2 / (m : ℝ) := by
        have h1 : ∀ h : Fin m, (A_h h - W_rim / (m : ℝ)) ^ 2 =
            (A_h h) ^ 2 - 2 * (W_rim / (m : ℝ)) * A_h h + (W_rim / (m : ℝ)) ^ 2 :=
          fun _ ↦ by ring
        simp_rw [h1]
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_Ah,
          Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        field_simp [hmR_pos.ne']; ring
      rw [hAh_sos]
      have hc_id : 1 - c + c / (m : ℝ) ^ 2 = (x / (m : ℝ)) ^ 2 := by
        dsimp [c]
        have hm2_ne : (m : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
        field_simp [hmR_pos.ne', hm2_ne]; ring
      have hrem : (1 - c) * W_rim ^ 2 + (c / (m : ℝ)) * (W_rim ^ 2 / (m : ℝ)) =
          (x / (m : ℝ)) ^ 2 * W_rim ^ 2 := by
        have hmul := congrArg (· * W_rim ^ 2) hc_id
        have hre : (1 - c) * W_rim ^ 2 + (c / (m : ℝ)) * (W_rim ^ 2 / (m : ℝ)) =
            (1 - c + c / (m : ℝ) ^ 2) * W_rim ^ 2 := by ring
        linarith
      linarith
    rw [hsos]
    exact add_nonneg (sq_nonneg _)
      (mul_nonneg (div_nonneg hc_nn hmR_pos.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  have hP_tri : SatisfiesPathIneq P := by
    have hP0L : ∀ {u : Fin (m + 1)}, u ≠ 0 → P 0 u = s_sp := fun hu ↦ by simp [P, hu]
    have hP0R : ∀ {u : Fin (m + 1)}, u ≠ 0 → P u 0 = s_sp := fun hu ↦ by simp [P, hu]
    have hPrim : ∀ {u v : Fin (m + 1)} (hu : u ≠ 0) (hv : v ≠ 0),
        P u v = (c / (m : ℝ)) * ∑ h : Fin m, P_h h (u.pred hu) (v.pred hv) :=
      fun hu hv ↦ by simp [P, hu, hv]
    have hrim_bounds : ∀ i j : Fin m,
        0 ≤ (c / (m : ℝ)) * ∑ h : Fin m, P_h h i j ∧
        (c / (m : ℝ)) * ∑ h : Fin m, P_h h i j ≤ 1 := fun i j ↦ by
      have hp_01 : ∀ h : Fin m, 0 ≤ P_h h i j ∧ P_h h i j ≤ 1 := fun h ↦ by
        rcases hs_pm h i with hi | hi <;> rcases hs_pm h j with hj | hj <;>
          simp only [P_h, Matrix.of_apply, hi, hj] <;> norm_num
      have hsum_0 : 0 ≤ ∑ h : Fin m, P_h h i j := Finset.sum_nonneg fun h _ ↦ (hp_01 h).1
      have hsum_m : ∑ h : Fin m, P_h h i j ≤ (m : ℝ) := by
        calc ∑ h : Fin m, P_h h i j ≤ ∑ _ : Fin m, (1 : ℝ) :=
              Finset.sum_le_sum fun h _ ↦ (hp_01 h).2
          _ = (m : ℝ) := by simp
      refine ⟨mul_nonneg (div_nonneg hc_nn hmR_pos.le) hsum_0, ?_⟩
      calc (c / (m : ℝ)) * ∑ h : Fin m, P_h h i j
          ≤ (c / (m : ℝ)) * (m : ℝ) :=
            mul_le_mul_of_nonneg_left hsum_m (div_nonneg hc_nn hmR_pos.le)
        _ = c := div_mul_cancel₀ c hmR_pos.ne'
        _ ≤ 1 := hc_le1
    have hs_half : (1 / 2 : ℝ) ≤ s_sp := by
      dsimp [s_sp]
      have : 0 ≤ x / (m : ℝ) := by positivity
      linarith
    intro u v w huv huw hvw
    by_cases hu0 : u = 0
    · subst hu0
      have hv0 : v ≠ 0 := huv.symm; have hw0 : w ≠ 0 := huw.symm
      rw [hP0L hv0, hP0L hw0, hPrim hw0 hv0]
      linarith [(hrim_bounds (w.pred hw0) (v.pred hv0)).1]
    · by_cases hv0 : v = 0
      · subst hv0
        have hw0 : w ≠ 0 := hvw.symm
        rw [hP0R hu0, hPrim hu0 hw0, hP0R hw0]
        linarith [(hrim_bounds (u.pred hu0) (w.pred hw0)).1]
      · by_cases hw0 : w = 0
        · subst hw0
          rw [hPrim hu0 hv0, hP0R hu0, hP0L hv0]
          linarith [(hrim_bounds (u.pred hu0) (v.pred hv0)).2]
        · rw [hPrim hu0 hv0, hPrim hu0 hw0, hPrim hw0 hv0, ← mul_add, ← Finset.sum_add_distrib]
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h _ ↦ ?_)
            (div_nonneg hc_nn hmR_pos.le)
          rcases hs_pm h (u.pred hu0) with hu | hu <;>
            rcases hs_pm h (v.pred hv0) with hv | hv <;>
            rcases hs_pm h (w.pred hw0) with hw | hw <;>
            simp only [P_h, Matrix.of_apply, hu, hv, hw] <;> norm_num
  have hP_obj : ∑ p ∈ upperPairs (m + 1),
      graphWeightMatrix (wheelGraph m) p.1 p.2 * P p.1 p.2 =
      (5 * (m : ℝ) + 1) ^ 2 / (16 * ((m : ℝ) + 1)) := by
    rw [sum_wheelGraph_edges hm]
    have hspoke : ∑ i : Fin m, P 0 i.succ = (m : ℝ) * s_sp := by
      simp [P, Fin.succ_ne_zero]
    have hrim : ∑ p ∈ upperPairs m,
        graphWeightMatrix (cycleGraph m) p.1 p.2 * P p.1.succ p.2.succ =
        c * ((m : ℝ) - 1) := by
      classical
      rw [← Finset.sum_filter_add_sum_filter_not (upperPairs m)
        (fun p ↦ (cycleGraph m).Adj p.1 p.2)]
      have h0 : ∑ p ∈ (upperPairs m).filter (fun p ↦ ¬ (cycleGraph m).Adj p.1 p.2),
          graphWeightMatrix (cycleGraph m) p.1 p.2 * P p.1.succ p.2.succ = 0 :=
        Finset.sum_eq_zero fun p hp ↦ by
          rw [graphWeightMatrix_apply_of_not_adj (Finset.mem_filter.mp hp).2, zero_mul]
      rw [h0, add_zero]
      have hconst : ∀ p ∈ (upperPairs m).filter (fun p ↦ (cycleGraph m).Adj p.1 p.2),
          graphWeightMatrix (cycleGraph m) p.1 p.2 * P p.1.succ p.2.succ =
            (c / (m : ℝ)) * ((m : ℝ) - 1) := by
        intro p hp
        obtain ⟨hp_up, hadj⟩ := Finset.mem_filter.mp hp
        rw [graphWeightMatrix_apply_of_adj hadj, one_mul]
        simp only [P, Matrix.of_apply, Fin.succ_ne_zero, ↓reduceDIte, Fin.pred_succ, P_h]
        rw [hedge_cut p hp_up hadj]
      have hcard : ((upperPairs m).filter (fun p ↦ (cycleGraph m).Adj p.1 p.2)).card = m := by
        rw [upperPairs_filter_cycleGraph hm,
          Finset.card_image_of_injective _ (cycleUpperEdge_injective hm), Finset.card_fin]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, hcard, nsmul_eq_mul]
      field_simp [hmR_pos.ne']
    rw [hspoke, hrim]
    dsimp [s_sp, c, x]
    have hm1_ne : (m : ℝ) + 1 ≠ 0 := by linarith
    have hm2_ne : (m : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
    field_simp [hmR_pos.ne', hm1_ne, hm2_ne]; ring
  rw [uSdpDeltaGraph_eq_uSdpDelta, ← hP_obj]
  exact (isGreatest_uSdpDelta _).2 ⟨P, ⟨⟨hPsym, hPdiag, hP_psd⟩, hP_tri⟩, rfl⟩

/-- **Theorem 6.14 (`thm:wheel-cp`)**: maximum-cut lower bound and exact strengthened conic bounds
for wheel graphs `W_m` (`m ≥ 3`), for both even and odd rim sizes `m`. -/
theorem thm_wheel_cp (F : Type*) [Field F] {m : ℕ} (hm : 3 ≤ m) :
    let val : ℝ := if Even m then 25 * (m : ℝ) / 16 else (5 * (m : ℝ) + 1) ^ 2 / (16 * ((m : ℝ) +
      1))
    (((3 * m / 2 : ℕ) : ℝ) ≤ graphExponent F (wheelGraph m)) ∧
    graphExponent F (wheelGraph m) ≤ uCpDeltaGraph (wheelGraph m) ∧
    uCpDeltaGraph (wheelGraph m) = uSdpDeltaGraph (wheelGraph m) ∧
    uSdpDeltaGraph (wheelGraph m) = val ∧
    (Even m → uCpGraph (wheelGraph m) = 25 * (m : ℝ) / 16) := by
  have : Fact (2 ≤ m + 1) := ⟨by omega⟩
  intro val
  have hWW := isWeightMatrix_graphWeightMatrix (wheelGraph m)
  have hchain := (thm_weighted_cp F).2.1 hWW
  have hlow_cut : (((3 * m / 2 : ℕ) : ℝ) ≤ graphExponent F (wheelGraph m)) := by
    rw [← graphMaxCut_wheelGraph hm]; exact hchain.1
  have hsdpD_le_cpD : uSdpDeltaGraph (wheelGraph m) ≤ uCpDeltaGraph (wheelGraph m) :=
    (sdp_triangle_comparison hWW).2.trans (min_le_right _ _)
  by_cases hev_m : Even m
  · have hval_ev : val = 25 * (m : ℝ) / 16 := ifPos hev_m
    have hcp_le := wheel_even_uCp_le hm
    have hsdpD_ge := wheel_even_uSdpDelta_ge hm hev_m
    rw [hval_ev]
    simp only [uCpDeltaGraph_eq_uCpDelta, uSdpDeltaGraph_eq_uSdpDelta, uCpGraph_eq_uCp,
      graphExponent_eq_weightedGraphExponent] at *
    exact ⟨hlow_cut, hchain.2.1, by linarith [hchain.2.2.1], by linarith [hchain.2.2.1],
      fun _ ↦ by linarith [hchain.2.2.1]⟩
  · have hodd_m : Odd m := Nat.not_even_iff_odd.mp hev_m
    have hval_odd : val = (5 * (m : ℝ) + 1) ^ 2 / (16 * ((m : ℝ) + 1)) := ifNeg hev_m
    have hcpD_le := wheel_odd_uCpDelta_le hm hodd_m
    have hsdpD_ge := wheel_odd_uSdpDelta_ge hm hodd_m
    rw [hval_odd]
    simp only [uCpDeltaGraph_eq_uCpDelta, uSdpDeltaGraph_eq_uSdpDelta,
      graphExponent_eq_weightedGraphExponent] at *
    exact ⟨hlow_cut, hchain.2.1, by linarith, by linarith, fun h ↦ absurd h hev_m⟩

end Papers.arxiv_2610_34273

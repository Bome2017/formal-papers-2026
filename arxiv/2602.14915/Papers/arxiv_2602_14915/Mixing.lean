module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Jerrum, "The antiferromagnetic Ising
   model beyond line graphs", arXiv:2602.14915, https://arxiv.org/abs/2602.14915. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_14915.DagGadget
public import Papers.arxiv_2602_14915.GraphClasses
public import Papers.arxiv_2602_14915.Ising
public import Papers.arxiv_2602_14915.Magnifier
public import Papers.arxiv_2602_14915.StarGadget
import CslibFrontier.Probability.StatisticalDistance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential-time mixing of Glauber dynamics (Theorem 4 and Corollary 5)

This module proves:
- A general stationary-bottleneck mixing-time lower bound (`mixingTime_ge_of_bottleneck`).
- **Theorem 4 (`thm:torpid`, `exists_torpid_quasiLine_family`)**: there exist `μ > 1` (`μ = 2^152`)
  and a family `(G_n : n ∈ ℕ)` of quasi-line graphs on `18 n` vertices of maximum degree at most `8`
  whose Glauber dynamics mixing time is `≥ 2^(n - 2) = Ω(2^n)` for all sufficiently large `n`.
- **Corollary 5 (mixing part, `exists_torpid_lineSubgraph_family`)**: the same exponential mixing
  time lower bound for a family of subgraphs of line graphs of maximum degree at most `6` on `12 n`
  vertices (via `G_n†`).
-/

public section

open scoped BigOperators ENNReal Cslib.Probability.PMF
open Finset SimpleGraph Cslib.Probability

namespace Papers.arxiv_2602_14915

/-! ### General bottleneck lower bound on Markov-chain mixing time -/

/-- For any two distributions `p, q : PMF S` and event `A : Finset S`,
`|p(A) - q(A)| ≤ dist p q`. -/
theorem abs_sum_sub_le_dist {S : Type*} [Fintype S] (p q : PMF S) (A : Finset S) :
    |(∑ x ∈ A, (p x).toReal) - (∑ x ∈ A, (q x).toReal)| ≤ dist p q := by
  classical
  have h1 : (∑ x ∈ A, (p x).toReal) + (∑ x ∈ Aᶜ, (p x).toReal) = 1 := by
    rw [Finset.sum_add_sum_compl, PMF.sum_toReal]
  have h2 : (∑ x ∈ A, (q x).toReal) + (∑ x ∈ Aᶜ, (q x).toReal) = 1 := by
    rw [Finset.sum_add_sum_compl, PMF.sum_toReal]
  have hcompl : (∑ x ∈ Aᶜ, ((p x).toReal - (q x).toReal)) =
      -(∑ x ∈ A, ((p x).toReal - (q x).toReal)) := by
    simp only [Finset.sum_sub_distrib]; linarith
  have hA : |∑ x ∈ A, ((p x).toReal - (q x).toReal)| ≤
      ∑ x ∈ A, |(p x).toReal - (q x).toReal| := Finset.abs_sum_le_sum_abs _ _
  have hAc : |∑ x ∈ Aᶜ, ((p x).toReal - (q x).toReal)| ≤
      ∑ x ∈ Aᶜ, |(p x).toReal - (q x).toReal| := Finset.abs_sum_le_sum_abs _ _
  rw [hcompl, abs_neg] at hAc
  have htot : (∑ x ∈ A, |(p x).toReal - (q x).toReal|) +
      (∑ x ∈ Aᶜ, |(p x).toReal - (q x).toReal|) = ∑ x : S, |(p x).toReal - (q x).toReal| :=
    Finset.sum_add_sum_compl A _
  rw [PMF.dist_eq, ← Finset.sum_sub_distrib]
  linarith

/-- Stationary bottleneck mixing-time lower bound: if `A` and `M` are disjoint sets with
`π(A) ≤ 1/2`, no single transition jumps directly from `A` to `(A ∪ M)ᶜ`, and
`T * π(M) < (1/4) * π(A)`, then `t_mix(1/4) ≥ T + 1`. -/
theorem mixingTime_ge_of_bottleneck {S : Type*} [Fintype S]
    {P : MarkovChain S} {π : PMF S} (hπ : P.IsStationary π)
    {A M : Finset S} (hAM : Disjoint A M)
    (hstep : ∀ x ∈ A, ∀ y, y ∉ A → y ∉ M → P x y = 0)
    (hπA_pos : 0 < ∑ x ∈ A, (π x).toReal)
    (hπA_le : ∑ x ∈ A, (π x).toReal ≤ 1 / 2)
    {T : ℕ} (hT : (T : ℝ) * (∑ y ∈ M, (π y).toReal) < (1 / 4) * (∑ x ∈ A, (π x).toReal)) :
    ((T + 1 : ℕ) : ℕ∞) ≤ P.mixingTime π (1 / 4) := by
  classical
  set pA : ℝ := ∑ x ∈ A, (π x).toReal
  set pM : ℝ := ∑ y ∈ M, (π y).toReal
  -- Conditioned stationary distribution `μ₀` supported on `A`.
  let w : S → ℝ≥0∞ := fun x => if x ∈ A then ENNReal.ofReal ((π x).toReal / pA) else 0
  have hw_sum : ∑ x : S, w x = 1 := by
    have h1 : ∑ x : S, w x = ∑ x ∈ A, ENNReal.ofReal ((π x).toReal / pA) := by
      simp only [w, Finset.sum_ite, Finset.sum_const_zero, add_zero]
      congr 1; ext x; simp
    rw [h1, ← ENNReal.ofReal_sum_of_nonneg (fun x _ => div_nonneg ENNReal.toReal_nonneg hπA_pos.le),
      ← Finset.sum_div, div_self hπA_pos.ne', ENNReal.ofReal_one]
  let μ₀ : PMF S := PMF.ofFintype w hw_sum
  have hμ₀_toReal : ∀ x : S, (μ₀ x).toReal = if x ∈ A then (π x).toReal / pA else 0 := by
    intro x
    change (w x).toReal = _
    by_cases hx : x ∈ A
    · simp only [w, hx, ↓reduceIte,
        ENNReal.toReal_ofReal (div_nonneg ENNReal.toReal_nonneg hπA_pos.le)]
    · simp [w, hx]
  let μ : ℕ → PMF S := fun t => μ₀.bind fun x => (P ^ t) x
  have hμ_succ : ∀ t, μ (t + 1) = (μ t).bind P := by
    intro t
    change μ₀.bind (fun x => (P ^ (t + 1)) x) = (μ₀.bind fun x => (P ^ t) x).bind P
    rw [PMF.bind_bind]
    rfl
  have hπ_bind : ∀ y : S, ∑ x : S, (π x).toReal * (P x y).toReal = (π y).toReal := by
    intro y
    have h := congrFun (congrArg DFunLike.coe hπ) y
    have h' : ((π.bind P) y).toReal = (π y).toReal := congrArg ENNReal.toReal h
    rwa [PMF.bind_apply_toReal] at h'
  -- Invariant (a): `μ t y ≤ π y / pA` for all `t` and `y`.
  have hμ_le : ∀ t (y : S), (μ t y).toReal ≤ (π y).toReal / pA := by
    intro t
    induction t with
    | zero =>
      intro y
      have h0 : μ 0 = μ₀ := by
        change μ₀.bind (fun x => (P ^ 0) x) = μ₀
        simp
      rw [h0, hμ₀_toReal]
      split_ifs
      · exact le_rfl
      · exact div_nonneg ENNReal.toReal_nonneg hπA_pos.le
    | succ t ih =>
      intro y
      rw [hμ_succ, PMF.bind_apply_toReal]
      calc ∑ x : S, (μ t x).toReal * (P x y).toReal
          ≤ ∑ x : S, ((π x).toReal / pA) * (P x y).toReal :=
            Finset.sum_le_sum fun x _ =>
              mul_le_mul_of_nonneg_right (ih x) ENNReal.toReal_nonneg
        _ = (∑ x : S, (π x).toReal * (P x y).toReal) / pA := by
            rw [Finset.sum_div]; refine Finset.sum_congr rfl fun x _ => by ring
        _ = (π y).toReal / pA := by rw [hπ_bind]
  -- Invariant (b): `μ t (Aᶜ) ≤ t * (pM / pA)` for all `t`.
  have hμ_esc : ∀ t, ∑ y ∈ Aᶜ, (μ t y).toReal ≤ (t : ℝ) * (pM / pA) := by
    intro t
    induction t with
    | zero =>
      have h0 : μ 0 = μ₀ := by
        change μ₀.bind (fun x => (P ^ 0) x) = μ₀
        simp
      rw [h0]
      have hzero : ∑ y ∈ Aᶜ, (μ₀ y).toReal = 0 :=
        Finset.sum_eq_zero fun y hy => by
          have hy' : y ∉ A := Finset.mem_compl.1 hy
          simp only [hμ₀_toReal, hy', ↓reduceIte]
      simp [hzero]
    | succ t ih =>
      rw [hμ_succ]
      simp_rw [PMF.bind_apply_toReal]
      rw [Finset.sum_comm, ← Finset.sum_add_sum_compl A]
      have hpartA : ∑ x ∈ A, ∑ y ∈ Aᶜ, (μ t x).toReal * (P x y).toReal ≤ pM / pA := by
        have hsub : ∀ x ∈ A, ∑ y ∈ Aᶜ, (μ t x).toReal * (P x y).toReal =
            ∑ y ∈ M, (μ t x).toReal * (P x y).toReal := by
          intro x hx
          have hMAc : M ⊆ Aᶜ := Finset.subset_compl_iff_disjoint_left.2 hAM
          symm
          refine Finset.sum_subset hMAc fun y hyAc hyM => ?_
          rw [hstep x hx y (Finset.mem_compl.1 hyAc) hyM, ENNReal.toReal_zero, mul_zero]
        rw [Finset.sum_congr rfl hsub]
        calc ∑ x ∈ A, ∑ y ∈ M, (μ t x).toReal * (P x y).toReal
            ≤ ∑ x : S, ∑ y ∈ M, (μ t x).toReal * (P x y).toReal :=
              Finset.sum_le_univ_sum_of_nonneg fun x =>
                Finset.sum_nonneg fun y _ => by positivity
          _ ≤ ∑ x : S, ∑ y ∈ M, ((π x).toReal / pA) * (P x y).toReal :=
              Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
                mul_le_mul_of_nonneg_right (hμ_le t x) ENNReal.toReal_nonneg
          _ = ∑ y ∈ M, (∑ x : S, (π x).toReal * (P x y).toReal) / pA := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun y _ => ?_
              rw [Finset.sum_div]; refine Finset.sum_congr rfl fun x _ => by ring
          _ = ∑ y ∈ M, (π y).toReal / pA := Finset.sum_congr rfl fun y _ => by rw [hπ_bind]
          _ = pM / pA := by rw [← Finset.sum_div]
      have hpartAc : ∑ x ∈ Aᶜ, ∑ y ∈ Aᶜ, (μ t x).toReal * (P x y).toReal ≤
          (t : ℝ) * (pM / pA) := by
        have h1 : ∀ x ∈ Aᶜ, ∑ y ∈ Aᶜ, (μ t x).toReal * (P x y).toReal ≤ (μ t x).toReal := by
          intro x _
          rw [← Finset.mul_sum]
          have hle1 : ∑ y ∈ Aᶜ, (P x y).toReal ≤ 1 := by
            rw [← PMF.sum_toReal (P x)]
            exact Finset.sum_le_univ_sum_of_nonneg fun _ => ENNReal.toReal_nonneg
          nlinarith [ENNReal.toReal_nonneg (a := μ t x)]
        exact (Finset.sum_le_sum h1).trans ih
      push_cast; linarith
  -- At time `T`, `μ T (A) > 3/4`, hence some `x₀ ∈ A` satisfies `P^T(x₀, A) > 3/4`.
  have hμT_A : 3 / 4 < ∑ y ∈ A, (μ T y).toReal := by
    have hsum1 : (∑ y ∈ A, (μ T y).toReal) + (∑ y ∈ Aᶜ, (μ T y).toReal) = 1 := by
      rw [Finset.sum_add_sum_compl, PMF.sum_toReal]
    have hbound : (T : ℝ) * (pM / pA) < 1 / 4 := by
      rw [show (T : ℝ) * (pM / pA) = ((T : ℝ) * pM) / pA by ring, div_lt_iff₀ hπA_pos]
      linarith
    linarith [hμ_esc T]
  have hex : ∃ x₀ ∈ A, 3 / 4 < ∑ y ∈ A, ((P ^ T) x₀ y).toReal := by
    by_contra hno
    push Not at hno
    have hμT_eq : ∑ y ∈ A, (μ T y).toReal =
        ∑ x ∈ A, (μ₀ x).toReal * ∑ y ∈ A, ((P ^ T) x y).toReal := by
      have h1 : ∑ y ∈ A, (μ T y).toReal =
          ∑ x : S, (μ₀ x).toReal * ∑ y ∈ A, ((P ^ T) x y).toReal := by
        simp_rw [μ, PMF.bind_apply_toReal, Finset.mul_sum]
        exact Finset.sum_comm
      rw [h1]
      symm
      refine Finset.sum_subset (Finset.subset_univ A) fun x _ hxA => ?_
      simp only [hμ₀_toReal, hxA, ↓reduceIte, zero_mul]
    have hsum_μ₀ : ∑ x ∈ A, (μ₀ x).toReal = 1 := by
      calc ∑ x ∈ A, (μ₀ x).toReal = ∑ x ∈ A, (π x).toReal / pA :=
            Finset.sum_congr rfl fun x hx => by simp only [hμ₀_toReal, hx, ↓reduceIte]
        _ = pA / pA := by rw [← Finset.sum_div]
        _ = 1 := div_self hπA_pos.ne'
    have hle : ∑ y ∈ A, (μ T y).toReal ≤ 3 / 4 := by
      rw [hμT_eq]
      calc ∑ x ∈ A, (μ₀ x).toReal * ∑ y ∈ A, ((P ^ T) x y).toReal
          ≤ ∑ x ∈ A, (μ₀ x).toReal * (3 / 4) :=
            Finset.sum_le_sum fun x hx =>
              mul_le_mul_of_nonneg_left (hno x hx) ENNReal.toReal_nonneg
        _ = (∑ x ∈ A, (μ₀ x).toReal) * (3 / 4) := by rw [← Finset.sum_mul]
        _ = 3 / 4 := by rw [hsum_μ₀, one_mul]
    linarith
  obtain ⟨x₀, _, hx₀⟩ := hex
  have hdist_gt : (1 / 4 : ℝ) < P.distToStationary π T := by
    have h1 : (1 / 4 : ℝ) < dist ((P ^ T) x₀) π := by
      have habs := abs_sum_sub_le_dist ((P ^ T) x₀) π A
      have hpos : (1 / 4 : ℝ) < (∑ y ∈ A, ((P ^ T) x₀ y).toReal) - pA := by linarith
      exact hpos.trans_le ((le_abs_self _).trans habs)
    exact h1.trans_le (P.dist_le_distToStationary π T x₀)
  -- Since `distToStationary π T > 1/4`, `mixingTime π (1/4) > T`, i.e., `T + 1 ≤ mixingTime`.
  have hnotle : ¬ P.mixingTime π (1 / 4) ≤ T := by
    rw [hπ.mixingTime_le_iff]
    exact not_le_of_gt hdist_gt
  have hlt : (T : ℕ∞) < P.mixingTime π (1 / 4) := lt_of_not_ge hnotle
  simpa [Order.succ_eq_add_one, Nat.cast_add] using Order.succ_le_of_lt hlt

/-! ### Bipartite cubic magnifier cut-defect lemma -/

/-- Canonical 2-coloring of `Fin n ⊕ Fin n`: `true` on `inl`, `false` on `inr`. -/
private def canonColor {n : ℕ} : Fin n ⊕ Fin n → Bool := Sum.isLeft

/-- Agreement set of `σ` with `canonColor`. -/
private def agreeSet {n : ℕ} (σ : Fin n ⊕ Fin n → Bool) : Finset (Fin n ⊕ Fin n) :=
  Finset.univ.filter fun v => σ v = canonColor v

private theorem card_edgeFinset_bipartiteOfPerms {n : ℕ} {π₁ π₂ π₃ : Equiv.Perm (Fin n)}
    (hcubic : (bipartiteOfPerms π₁ π₂ π₃).IsRegularOfDegree 3) :
    (bipartiteOfPerms π₁ π₂ π₃).edgeFinset.card = 3 * n := by
  have hhand := (bipartiteOfPerms π₁ π₂ π₃).sum_degrees_eq_twice_card_edges
  have hsum : ∑ v : Fin n ⊕ Fin n, (bipartiteOfPerms π₁ π₂ π₃).degree v = 6 * n := by
    simp only [hcubic _, Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin,
      smul_eq_mul]
    ring
  omega

private theorem cutSize_bipartiteOfPerms_canon {n : ℕ} {π₁ π₂ π₃ : Equiv.Perm (Fin n)}
    (hcubic : (bipartiteOfPerms π₁ π₂ π₃).IsRegularOfDegree 3) :
    cutSize (bipartiteOfPerms π₁ π₂ π₃) canonColor = 3 * n := by
  rw [← card_edgeFinset_bipartiteOfPerms hcubic, cutSize_eq]
  congr 1
  ext e
  refine Sym2.ind (fun u v => ?_) e
  rw [mem_cutEdges_mk, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
  refine ⟨fun h => h.1, fun hadj => ⟨hadj, ?_⟩⟩
  rcases u with i | j <;> rcases v with k | l
  · exact absurd hadj (by simp [bipartiteOfPerms_adj_inl_inl])
  · simp [canonColor]
  · simp [canonColor]
  · exact absurd hadj (by simp [bipartiteOfPerms_adj_inr_inr])

/-- If `H = bipartiteOfPerms π₁ π₂ π₃` is cubic and a `(1 / 8)`-magnifier, then any coloring `σ`
with `|agreeSet σ| = n` leaves at least `n / 8` edges uncut: `8 * cutSize H σ + n ≤ 24 * n`. -/
private theorem cutSize_le_of_agreeSet_eq {n : ℕ} {π₁ π₂ π₃ : Equiv.Perm (Fin n)}
    (hcubic : (bipartiteOfPerms π₁ π₂ π₃).IsRegularOfDegree 3)
    (hmag : IsMagnifier (bipartiteOfPerms π₁ π₂ π₃) (1 / 8))
    {σ : Fin n ⊕ Fin n → Bool} (hcard : (agreeSet σ).card = n) :
    8 * cutSize (bipartiteOfPerms π₁ π₂ π₃) σ + n ≤ 24 * n := by
  classical
  let H := bipartiteOfPerms π₁ π₂ π₃
  let S := agreeSet σ
  have h2S : 2 * S.card ≤ Fintype.card (Fin n ⊕ Fin n) := by
    simp only [S, hcard, Fintype.card_sum, Fintype.card_fin]; omega
  have hexp := hmag S h2S
  rw [show (S.card : ℝ) = (n : ℝ) by exact_mod_cast hcard] at hexp
  set extN : Finset (Fin n ⊕ Fin n) :=
    Finset.univ.filter fun w => w ∉ S ∧ ∃ v ∈ S, H.Adj v w
  have hext_ge : (n : ℝ) / 8 ≤ (extN.card : ℝ) := by
    refine le_trans (by linarith : (n : ℝ) / 8 ≤ (1 / 8 : ℝ) * n) (hexp.trans_eq ?_)
    congr 1; congr 1; ext w; simp [extN, H]
  have hext_nat : n ≤ 8 * extN.card := by
    have : (n : ℝ) ≤ 8 * (extN.card : ℝ) := by linarith
    exact_mod_cast this
  -- Inject `extN` into `H.edgeFinset \ cutEdges H σ`.
  have hinj_le : extN.card ≤ (H.edgeFinset \ cutEdges H σ).card := by
    have hpick : ∀ w ∈ extN, ∃ v ∈ S, H.Adj v w := fun w hw => by
      have : w ∉ S ∧ ∃ v ∈ S, H.Adj v w := (Finset.mem_filter.1 hw).2
      exact this.2
    let f : (Fin n ⊕ Fin n) → Sym2 (Fin n ⊕ Fin n) := fun w =>
      if hw : w ∈ extN then s((hpick w hw).choose, w) else s(w, w)
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro w hw
      have hw' : w ∈ extN := hw
      simp only [Finset.mem_coe, f, hw', ↓reduceDIte, Finset.mem_sdiff, SimpleGraph.mem_edgeFinset,
        SimpleGraph.mem_edgeSet, mem_cutEdges_mk, not_and, not_not]
      obtain ⟨hvS, hadj⟩ := (hpick w hw').choose_spec
      have hwNotS : w ∉ S := ((Finset.mem_filter.1 hw').2).1
      refine ⟨hadj, fun _ => ?_⟩
      have hv_eq : σ (hpick w hw').choose = canonColor (hpick w hw').choose :=
        (Finset.mem_filter.1 hvS).2
      have hw_ne : σ w ≠ canonColor w := fun h =>
        hwNotS (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
      have hcan_ne : canonColor (hpick w hw').choose ≠ canonColor w := by
        rcases h1 : (hpick w hw').choose with i | j <;> rcases w with k | l
        · rw [h1] at hadj; exact absurd hadj (by simp [H, bipartiteOfPerms_adj_inl_inl])
        · simp [canonColor]
        · simp [canonColor]
        · rw [h1] at hadj; exact absurd hadj (by simp [H, bipartiteOfPerms_adj_inr_inr])
      cases hc1 : canonColor (hpick w hw').choose <;> cases hc2 : canonColor w <;>
        cases hσw : σ w <;> simp_all
    · intro w₁ hw₁ w₂ hw₂ heq
      have hw₁' : w₁ ∈ extN := hw₁
      have hw₂' : w₂ ∈ extN := hw₂
      simp only [f, hw₁', hw₂', ↓reduceDIte, Sym2.eq_iff] at heq
      rcases heq with ⟨-, h⟩ | ⟨h, -⟩
      · exact h
      · have hv₁S : (hpick w₁ hw₁').choose ∈ S := (hpick w₁ hw₁').choose_spec.1
        have hw₂NotS : w₂ ∉ S := ((Finset.mem_filter.1 hw₂').2).1
        exact absurd (h ▸ hv₁S) hw₂NotS
  have hsub : cutEdges H σ ⊆ H.edgeFinset := by
    intro e he
    refine Sym2.ind (fun u v => ?_) e he
    intro huv
    rw [mem_cutEdges_mk] at huv
    exact SimpleGraph.mem_edgeFinset.2 huv.1
  have hdiff : (H.edgeFinset \ cutEdges H σ).card = 3 * n - cutSize H σ := by
    rw [Finset.card_sdiff_of_subset hsub, card_edgeFinset_bipartiteOfPerms hcubic, cutSize_eq]
  have hle : cutSize H σ ≤ 3 * n := by
    rw [cutSize_eq, ← card_edgeFinset_bipartiteOfPerms hcubic]
    exact Finset.card_le_card hsub
  dsimp only [H] at hdiff hle hinj_le
  omega

/-! ### Transporting graph properties and Ising cut sizes along an equivalence -/

private theorem cutSize_comap {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (e : V ≃ W)
    [DecidableRel (G.comap e).Adj] (σ : V → Bool) :
    cutSize (G.comap e) σ = cutSize G (σ ∘ e.symm) := by
  classical
  simp only [cutSize_eq]
  refine Finset.card_bij (fun f _ => Sym2.map e f) ?_ ?_ ?_
  · intro f hf
    refine Sym2.ind (fun u v => ?_) f hf
    intro huv
    simp only [mem_cutEdges_mk, SimpleGraph.comap_adj] at huv
    simp only [Sym2.map_mk, mem_cutEdges_mk, Function.comp_apply, Equiv.symm_apply_apply]
    exact huv
  · intro f₁ _ f₂ _ h
    exact Sym2.map.injective e.injective h
  · intro f hf
    refine Sym2.ind (fun u v => ?_) f hf
    intro huv
    simp only [mem_cutEdges_mk, Function.comp_apply] at huv
    refine ⟨s(e.symm u, e.symm v), ?_, by simp⟩
    simp only [mem_cutEdges_mk, SimpleGraph.comap_adj, Equiv.apply_symm_apply]
    exact huv

private theorem isSubgraphOfLineGraphMaxDeg_of_iso.{u} {V W : Type u} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {d : ℕ}
    (hH : IsSubgraphOfLineGraphMaxDeg H d) : IsSubgraphOfLineGraphMaxDeg G d := by
  classical
  obtain ⟨L, _, hGL, hLline, hLdeg⟩ := hH
  refine ⟨L.comap e, Classical.decRel _, ?_, ?_, ?_⟩
  · intro u v huv
    exact hGL (e.map_rel_iff.2 huv)
  · obtain ⟨U, B, ⟨iso⟩⟩ := hLline
    refine ⟨U, B, ⟨⟨e.toEquiv.trans iso.toEquiv, ?_⟩⟩⟩
    intro u v
    simp only [Equiv.trans_apply, SimpleGraph.comap_adj]
    exact iso.map_rel_iff
  · intro v
    refine le_trans (le_of_eq ?_) (hLdeg (e v))
    simp only [SimpleGraph.degree]
    refine Finset.card_bij (fun u _ => e u) ?_ (fun _ _ _ _ h => e.injective h) ?_
    · intro u hu
      simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.comap_adj] at hu ⊢
      exact hu
    · intro w hw
      simp only [SimpleGraph.mem_neighborFinset] at hw
      exact ⟨e.symm w, by simp [SimpleGraph.mem_neighborFinset, SimpleGraph.comap_adj, hw],
        e.apply_symm_apply w⟩

/-! ### Helper for flipping spins and majority projection -/

private theorem starProj_flip {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hcubic : G.IsRegularOfDegree 3) (σ' : StarVertex G → Bool) :
    starProj G (fun x => !σ' x) = fun v => !(starProj G σ' v) := by
  classical
  ext v
  have hdeg : Fintype.card {w : V // G.Adj v w} = 3 := by
    rw [← hcubic v, SimpleGraph.degree, ← Fintype.card_coe]
    exact Fintype.card_congr
      { toFun := fun w => ⟨w.1, (G.mem_neighborFinset _ w.1).2 w.2⟩
        invFun := fun w => ⟨w.1, (G.mem_neighborFinset _ w.1).1 w.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  let Ft := Finset.univ.filter fun w : {w : V // G.Adj v w} => σ' ⟨v, .inl w⟩ = true
  let Ff := Finset.univ.filter fun w : {w : V // G.Adj v w} => (!σ' ⟨v, .inl w⟩) = true
  have htot : Ft.card + Ff.card = 3 := by
    rw [← hdeg, ← Finset.card_union_of_disjoint]
    · congr 1; ext w; cases σ' ⟨v, .inl w⟩ <;> simp [Ft, Ff]
    · rw [Finset.disjoint_left]; intro w h1 h2
      simp only [Ft, Ff, Finset.mem_filter] at h1 h2
      rw [h1.2] at h2; cases h2.2
  change decide (2 ≤ Ff.card) = !decide (2 ≤ Ft.card)
  by_cases h : 2 ≤ Ft.card
  · have hlt : ¬ (2 ≤ Ff.card) := by omega
    simp [h, hlt]
  · have hge : 2 ≤ Ff.card := by omega
    simp [h, hge]

private theorem dagProj_flip {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hcubic : G.IsRegularOfDegree 3) (σ' : DagVertex G → Bool) :
    dagProj G (fun x => !σ' x) = fun v => !(dagProj G σ' v) := by
  classical
  ext v
  have hdeg : Fintype.card {w : V // G.Adj v w} = 3 := by
    rw [← hcubic v, SimpleGraph.degree, ← Fintype.card_coe]
    exact Fintype.card_congr
      { toFun := fun w => ⟨w.1, (G.mem_neighborFinset _ w.1).2 w.2⟩
        invFun := fun w => ⟨w.1, (G.mem_neighborFinset _ w.1).1 w.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  let Ft := Finset.univ.filter fun w : {w : V // G.Adj v w} => σ' ⟨v, .inl w⟩ = true
  let Ff := Finset.univ.filter fun w : {w : V // G.Adj v w} => (!σ' ⟨v, .inl w⟩) = true
  have htot : Ft.card + Ff.card = 3 := by
    rw [← hdeg, ← Finset.card_union_of_disjoint]
    · congr 1; ext w; cases σ' ⟨v, .inl w⟩ <;> simp [Ft, Ff]
    · rw [Finset.disjoint_left]; intro w h1 h2
      simp only [Ft, Ff, Finset.mem_filter] at h1 h2
      rw [h1.2] at h2; cases h2.2
  change decide (2 ≤ Ff.card) = !decide (2 ≤ Ft.card)
  by_cases h : 2 ≤ Ft.card
  · have hlt : ¬ (2 ≤ Ff.card) := by omega
    simp [h, hlt]
  · have hge : 2 ≤ Ff.card := by omega
    simp [h, hge]

private theorem cutSize_flip {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (σ : V → Bool) :
    cutSize G (fun v => !σ v) = cutSize G σ := by
  classical
  rw [cutSize_eq, cutSize_eq]
  congr 1; ext e
  refine Sym2.ind (fun u v => ?_) e
  simp only [mem_cutEdges_mk]
  cases σ u <;> cases σ v <;> simp

private theorem agreeSet_flip_card {n : ℕ} (σ : Fin n ⊕ Fin n → Bool) :
    (agreeSet (fun v => !σ v)).card + (agreeSet σ).card = 2 * n := by
  have hunion : agreeSet (fun v => !σ v) ∪ agreeSet σ = Finset.univ := by
    ext v; simp only [agreeSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases σ v <;> cases canonColor v <;> simp
  have hdisj : Disjoint (agreeSet (fun v => !σ v)) (agreeSet σ) := by
    rw [Finset.disjoint_left]; intro v h1 h2
    simp only [agreeSet, Finset.mem_filter] at h1 h2
    rw [h2.2] at h1; cases canonColor v <;> simp at h1
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_sum,
    Fintype.card_fin]
  omega

private theorem agreeSet_card_diff_le_one {n : ℕ} {σ τ : Fin n ⊕ Fin n → Bool}
    {v₀ : Fin n ⊕ Fin n} (hdiff : ∀ v, v ≠ v₀ → σ v = τ v) :
    (agreeSet τ).card ≤ (agreeSet σ).card + 1 := by
  have hsub : agreeSet τ ⊆ insert v₀ (agreeSet σ) := by
    intro v hv
    by_cases h : v = v₀
    · exact Finset.mem_insert.2 (Or.inl h)
    · refine Finset.mem_insert.2 (Or.inr ?_)
      simp only [agreeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      rw [hdiff v h]; exact hv
  exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)

/-! ### Theorem 4 (`thm:torpid`): Exponential mixing time on quasi-line graphs -/

/-- **Theorem 4 (`thm:torpid`, arXiv:2602.14915)**: There exist a universal constant `μ > 1`
(`μ = 2^152`) and a family `(G_n : n ∈ ℕ)` of quasi-line graphs of maximum degree at most `8`
with `|V(G_n)| = 18 n` such that the mixing time of Glauber dynamics on `(G_n, μ)` is
`≥ 2^(n - 2) = Ω(2^n)` for all sufficiently large `n`. -/
theorem exists_torpid_quasiLine_family :
    ∃ (μ : ℝ) (hμ : 1 < μ) (G : ∀ n : ℕ, SimpleGraph (Fin (18 * n)))
      (_ : ∀ n, DecidableRel (G n).Adj) (n₀ : ℕ) (hn₀ : 1 ≤ n₀),
      (∀ n, IsQuasiLine (G n)) ∧
      (∀ n (v : Fin (18 * n)), (G n).degree v ≤ 8) ∧
      (∀ n (hn : n ≥ n₀),
        have : Nonempty (Fin (18 * n)) := ⟨⟨0, by omega⟩⟩
        ((2 ^ (n - 2) : ℕ) : ℕ∞) ≤
          (glauberChain (G n) (by linarith : (0 : ℝ) < μ)).mixingTime
            (gibbsPMF (G n) (by linarith : (0 : ℝ) < μ)) (1 / 4)) := by
  classical
  obtain ⟨n₁, hmag_all⟩ := exists_cubic_bipartite_magnifier
  let n₀ : ℕ := max n₁ 2
  have hn₀_ge : 1 ≤ n₀ := by omega
  have hgraph : ∀ n : ℕ, ∃ (Gn : SimpleGraph (Fin (18 * n))),
      IsQuasiLine Gn ∧ (∀ v : Fin (18 * n), Gn.degree v ≤ 8) ∧
      (∀ (hn : n ≥ n₀),
        have : Nonempty (Fin (18 * n)) := ⟨⟨0, by omega⟩⟩
        ((2 ^ (n - 2) : ℕ) : ℕ∞) ≤
          (glauberChain Gn (by positivity : (0 : ℝ) < (2 : ℝ) ^ 152)).mixingTime
            (gibbsPMF Gn (by positivity : (0 : ℝ) < (2 : ℝ) ^ 152)) (1 / 4)) := by
    intro n
    by_cases hn : n ≥ n₀
    · obtain ⟨π₁, π₂, π₃, hcubic, hmag⟩ := hmag_all n (le_trans (le_max_left _ _) hn)
      let H := bipartiteOfPerms π₁ π₂ π₃
      have hcard : Fintype.card (StarVertex H) = 18 * n := by
        rw [card_starVertex H hcubic, Fintype.card_sum, Fintype.card_fin]; omega
      let e : Fin (18 * n) ≃ StarVertex H :=
        (Fintype.equivFinOfCardEq hcard).symm
      let Gn : SimpleGraph (Fin (18 * n)) := (starGraph H).comap e
      have hiso : Gn ≃g starGraph H :=
        { toEquiv := e
          map_rel_iff' := fun {_ _} => Iff.rfl }
      refine ⟨Gn, IsQuasiLine.of_iso hiso (isQuasiLine_starGraph H), ?_, ?_⟩
      · intro v
        refine le_trans (le_of_eq ?_) (degree_starGraph_le_eight H hcubic (e v))
        simp only [SimpleGraph.degree]
        refine Finset.card_bij (fun u _ => e u) ?_ (fun _ _ _ _ h => e.injective h) ?_
        · intro u hu; simpa [SimpleGraph.mem_neighborFinset, Gn] using hu
        · intro w hw
          simp only [SimpleGraph.mem_neighborFinset] at hw
          exact ⟨e.symm w, by simp [SimpleGraph.mem_neighborFinset, Gn, hw], e.apply_symm_apply w⟩
      · intro _
        have : Nonempty (Fin (18 * n)) := ⟨⟨0, by omega⟩⟩
        set μ : ℝ := (2 : ℝ) ^ 152
        have hμ : 0 < μ := by positivity
        let proj : (Fin (18 * n) → Bool) → (Fin n ⊕ Fin n → Bool) :=
          fun σ => starProj H (σ ∘ e.symm)
        let A : Finset (Fin (18 * n) → Bool) :=
          Finset.univ.filter fun σ => (agreeSet (proj σ)).card < n
        let M : Finset (Fin (18 * n) → Bool) :=
          Finset.univ.filter fun σ => (agreeSet (proj σ)).card = n
        let B : Finset (Fin (18 * n) → Bool) :=
          Finset.univ.filter fun σ => n < (agreeSet (proj σ)).card
        have hAM : Disjoint A M := by
          rw [Finset.disjoint_left]; intro σ h1 h2
          simp only [A, M, Finset.mem_filter] at h1 h2; omega
        have hstep : ∀ σ ∈ A, ∀ τ, τ ∉ A → τ ∉ M → glauberChain Gn hμ σ τ = 0 := by
          intro σ hσ τ hτA hτM
          have hσlt : (agreeSet (proj σ)).card < n := (Finset.mem_filter.1 hσ).2
          have hτgt : n < (agreeSet (proj τ)).card := by
            have h1 : ¬ (agreeSet (proj τ)).card < n := fun h =>
              hτA (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
            have h2 : (agreeSet (proj τ)).card ≠ n := fun h =>
              hτM (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
            omega
          -- `σ` and `τ` must differ at two distinct vertices of `Fin (18 * n)`!
          have htwo : ∃ u v : Fin (18 * n), u ≠ v ∧ σ u ≠ τ u ∧ σ v ≠ τ v := by
            by_contra hno
            push Not at hno
            by_cases hex : ∃ u, σ u ≠ τ u
            · obtain ⟨u, hu⟩ := hex
              have hagree : ∀ w, w ≠ (e u).1 → proj σ w = proj τ w := by
                intro w hw
                change decide _ = decide _
                congr 1; congr 1; congr 1; ext nb
                have hne : e.symm ⟨w, .inl nb⟩ ≠ u := fun heq => by
                  have := congrArg (fun x => (e x).1) heq
                  simp only [Equiv.apply_symm_apply] at this
                  exact hw this
                have heq' : σ (e.symm ⟨w, .inl nb⟩) = τ (e.symm ⟨w, .inl nb⟩) :=
                  hno u (e.symm ⟨w, .inl nb⟩) hne.symm hu
                simp [heq']
              have hle := agreeSet_card_diff_le_one hagree
              omega
            · push Not at hex
              have hst : σ = τ := funext hex
              rw [hst] at hσlt; omega
          obtain ⟨u, v, huv, hu, hv⟩ := htwo
          exact glauberChain_apply_eq_zero_of_two_diff Gn hμ huv hu hv
        -- Weight of any `σ` equals `isingWeight (starGraph H) μ (σ ∘ e.symm)`.
        have hwt_eq : ∀ σ : Fin (18 * n) → Bool,
            isingWeight Gn μ σ = isingWeight (starGraph H) μ (σ ∘ e.symm) := by
          intro σ; simp only [isingWeight_eq, Gn, cutSize_comap]
        -- Lower bound on `∑_{σ ∈ A} isingWeight Gn μ σ`: `perfectStarLift H (!canonColor) ∘ e ∈ A`.
        let σA : Fin (18 * n) → Bool := fun x => perfectStarLift H (fun v => !canonColor v) (e x)
        have hσA_mem : σA ∈ A := by
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
          have hcomp : σA ∘ e.symm = perfectStarLift H (fun v => !canonColor v) := by
            ext x; simp [σA]
          have hpr : proj σA = fun v => !canonColor v := by
            simp only [proj, hcomp, starProj_perfectStarLift H hcubic]
          rw [hpr]
          have hemp : agreeSet (fun v : Fin n ⊕ Fin n => !canonColor v) = ∅ := by
            ext v; simp only [agreeSet, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.notMem_empty, iff_false]
            cases canonColor v <;> decide
          rw [hemp, Finset.card_empty]
          omega
        have hσA_wt : isingWeight Gn μ σA = μ ^ (39 * n) := by
          rw [hwt_eq]
          have hcomp : σA ∘ e.symm = perfectStarLift H (fun v => !canonColor v) := by
            ext x; simp [σA]
          rw [hcomp, isingWeight_eq, cutSize_starGraph_perfectLift H hcubic, cutSize_flip,
            cutSize_bipartiteOfPerms_canon hcubic, Fintype.card_sum, Fintype.card_fin]
          congr 1; omega
        have hZ_pos : 0 < isingPartition Gn μ := isingPartition_pos Gn hμ
        have hsumA_ge : μ ^ (39 * n) ≤ ∑ σ ∈ A, isingWeight Gn μ σ := by
          rw [← hσA_wt]
          exact Finset.single_le_sum (fun σ _ => (isingWeight_pos Gn hμ σ).le) hσA_mem
        have hπA_eq : ∑ σ ∈ A, (gibbsPMF Gn hμ σ).toReal =
            (∑ σ ∈ A, isingWeight Gn μ σ) / isingPartition Gn μ := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [gibbsPMF_apply,
            ENNReal.toReal_ofReal (div_nonneg (isingWeight_pos Gn hμ σ).le hZ_pos.le)]
        have hπM_eq : ∑ σ ∈ M, (gibbsPMF Gn hμ σ).toReal =
            (∑ σ ∈ M, isingWeight Gn μ σ) / isingPartition Gn μ := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [gibbsPMF_apply,
            ENNReal.toReal_ofReal (div_nonneg (isingWeight_pos Gn hμ σ).le hZ_pos.le)]
        have hπA_pos : 0 < ∑ σ ∈ A, (gibbsPMF Gn hμ σ).toReal := by
          rw [hπA_eq]; exact div_pos (lt_of_lt_of_le (pow_pos hμ _) hsumA_ge) hZ_pos
        -- Symmetry `π(A) = π(B)` via spin flip, hence `π(A) ≤ 1/2`.
        have hπA_le : ∑ σ ∈ A, (gibbsPMF Gn hμ σ).toReal ≤ 1 / 2 := by
          have hAB : Disjoint A B := by
            rw [Finset.disjoint_left]; intro σ h1 h2
            simp only [A, B, Finset.mem_filter] at h1 h2; omega
          have heqAB : ∑ σ ∈ A, (gibbsPMF Gn hμ σ).toReal =
              ∑ σ ∈ B, (gibbsPMF Gn hμ σ).toReal := by
            refine Finset.sum_bij (fun σ _ => fun x => !σ x) ?_ ?_ ?_ ?_
            · intro σ hσ
              simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
              have hfl : proj (fun x => !σ x) = fun v => !(proj σ v) := by
                change starProj H (fun x => !(σ ∘ e.symm) x) = _
                exact starProj_flip H hcubic (σ ∘ e.symm)
              rw [hfl]
              have := agreeSet_flip_card (proj σ)
              omega
            · intro a _ b _ h; ext x; exact Bool.not_inj (congrFun h x)
            · intro τ hτ
              refine ⟨fun x => !τ x, ?_, by ext x; simp⟩
              simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
              have hfl : proj (fun x => !τ x) = fun v => !(proj τ v) := by
                change starProj H (fun x => !(τ ∘ e.symm) x) = _
                exact starProj_flip H hcubic (τ ∘ e.symm)
              rw [hfl]
              have := agreeSet_flip_card (proj τ)
              omega
            · intro σ _
              simp only [gibbsPMF_apply, isingWeight_eq, cutSize_flip]
          have hle1 : (∑ σ ∈ A, (gibbsPMF Gn hμ σ).toReal) +
              (∑ σ ∈ B, (gibbsPMF Gn hμ σ).toReal) ≤ 1 := by
            rw [← Finset.sum_union hAB, ← PMF.sum_toReal (gibbsPMF Gn hμ)]
            exact Finset.sum_le_univ_sum_of_nonneg fun _ => ENNReal.toReal_nonneg
          have hle2 : 2 * ∑ σ ∈ A, (gibbsPMF Gn hμ σ).toReal ≤ 1 := by
            rw [two_mul]; exact (le_of_eq (congrArg _ heqAB)).trans hle1
          calc ∑ σ ∈ A, (gibbsPMF Gn hμ σ).toReal
              = (2 * ∑ σ ∈ A, (gibbsPMF Gn hμ σ).toReal) / 2 := by ring
            _ ≤ 1 / 2 := div_le_div_of_nonneg_right hle2 (by norm_num)
        -- Upper bound on `∑_{σ ∈ M} isingWeight Gn μ σ`: `≤ μ^(39*n) / 2^n`.
        have hsumM_le : ∑ σ ∈ M, isingWeight Gn μ σ ≤ μ ^ (39 * n) / (2 : ℝ) ^ n := by
          have hterm : ∀ σ ∈ M, isingWeight Gn μ σ ≤ μ ^ (39 * n) / (2 : ℝ) ^ (19 * n) := by
            intro σ hσ
            have hcardM : (agreeSet (proj σ)).card = n := (Finset.mem_filter.1 hσ).2
            have hdef := cutSize_le_of_agreeSet_eq hcubic hmag hcardM
            have hdom := cutSize_starGraph_le_perfectLift H hcubic (σ ∘ e.symm)
            rw [cutSize_starGraph_perfectLift H hcubic, Fintype.card_sum, Fintype.card_fin] at hdom
            have h8c : 8 * cutSize (starGraph H) (σ ∘ e.symm) + n ≤ 8 * (39 * n) := by
              dsimp only [H, proj] at hdef hdom ⊢; omega
            have h19 : (2 : ℝ) ^ 19 ≥ 1 := by norm_num
            rw [hwt_eq, isingWeight_eq, le_div_iff₀ (by positivity)]
            have hμ19 : μ = ((2 : ℝ) ^ 19) ^ 8 := by simp only [μ]; norm_num
            calc μ ^ cutSize (starGraph H) (σ ∘ e.symm) * (2 : ℝ) ^ (19 * n)
                = ((2 : ℝ) ^ 19) ^ (8 * cutSize (starGraph H) (σ ∘ e.symm)) *
                    ((2 : ℝ) ^ 19) ^ n := by
                  rw [hμ19, ← pow_mul ((2 : ℝ) ^ 19) 8, pow_mul (2 : ℝ) 19 n]
              _ = ((2 : ℝ) ^ 19) ^ (8 * cutSize (starGraph H) (σ ∘ e.symm) + n) := by
                  rw [← pow_add]
              _ ≤ ((2 : ℝ) ^ 19) ^ (8 * (39 * n)) := pow_le_pow_right₀ h19 h8c
              _ = μ ^ (39 * n) := by rw [hμ19, ← pow_mul ((2 : ℝ) ^ 19) 8]
          have hM_card : (M.card : ℝ) ≤ (2 : ℝ) ^ (18 * n) := by
            have : M.card ≤ 2 ^ (18 * n) := by
              calc M.card ≤ Fintype.card (Fin (18 * n) → Bool) := Finset.card_le_univ _
                _ = 2 ^ (18 * n) := by simp
            exact_mod_cast this
          calc ∑ σ ∈ M, isingWeight Gn μ σ
              ≤ ∑ _σ ∈ M, (μ ^ (39 * n) / (2 : ℝ) ^ (19 * n)) := Finset.sum_le_sum hterm
            _ = (M.card : ℝ) * (μ ^ (39 * n) / (2 : ℝ) ^ (19 * n)) := by simp
            _ ≤ (2 : ℝ) ^ (18 * n) * (μ ^ (39 * n) / (2 : ℝ) ^ (19 * n)) := by gcongr
            _ = μ ^ (39 * n) / (2 : ℝ) ^ n := by
                have : (2 : ℝ) ^ (19 * n) = (2 : ℝ) ^ (18 * n) * (2 : ℝ) ^ n := by
                  rw [← pow_add]; congr 1; omega
                rw [this]; field_simp
        -- Apply `mixingTime_ge_of_bottleneck` with `T = 2^(n - 2) - 1`.
        have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
        have h2pow_pos : 1 ≤ 2 ^ (n - 2) := Nat.one_le_two_pow
        have hT : (((2 ^ (n - 2) - 1 : ℕ) : ℝ)) * (∑ σ ∈ M, (gibbsPMF Gn hμ σ).toReal) <
            (1 / 4) * (∑ σ ∈ A, (gibbsPMF Gn hμ σ).toReal) := by
          rw [hπM_eq, hπA_eq]
          have hlt_T : (((2 ^ (n - 2) - 1 : ℕ) : ℝ)) < (2 : ℝ) ^ (n - 2) := by
            have : 2 ^ (n - 2) - 1 < 2 ^ (n - 2) := by omega
            exact_mod_cast this
          have h4 : (2 : ℝ) ^ (n - 2) / (2 : ℝ) ^ n = 1 / 4 := by
            have : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - 2) * 4 := by
              rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_add]; congr 1; omega
            rw [this]; field_simp
          have hM_le_A : (∑ σ ∈ M, isingWeight Gn μ σ) / isingPartition Gn μ ≤
              ((∑ σ ∈ A, isingWeight Gn μ σ) / isingPartition Gn μ) / (2 : ℝ) ^ n := by
            rw [div_div, div_le_div_iff₀ hZ_pos (by positivity)]
            have h1 : (∑ σ ∈ M, isingWeight Gn μ σ) * (2 : ℝ) ^ n ≤ μ ^ (39 * n) :=
              (le_div_iff₀ (by positivity)).1 hsumM_le
            have h2 := h1.trans hsumA_ge
            nlinarith
          have hA_pos' : 0 < (∑ σ ∈ A, isingWeight Gn μ σ) / isingPartition Gn μ := by
            rw [← hπA_eq]; exact hπA_pos
          calc (((2 ^ (n - 2) - 1 : ℕ) : ℝ)) *
                ((∑ σ ∈ M, isingWeight Gn μ σ) / isingPartition Gn μ)
              ≤ (((2 ^ (n - 2) - 1 : ℕ) : ℝ)) *
                (((∑ σ ∈ A, isingWeight Gn μ σ) / isingPartition Gn μ) / (2 : ℝ) ^ n) :=
                mul_le_mul_of_nonneg_left hM_le_A (Nat.cast_nonneg _)
            _ < (2 : ℝ) ^ (n - 2) *
                (((∑ σ ∈ A, isingWeight Gn μ σ) / isingPartition Gn μ) / (2 : ℝ) ^ n) :=
                mul_lt_mul_of_pos_right hlt_T (div_pos hA_pos' (by positivity))
            _ = ((2 : ℝ) ^ (n - 2) / (2 : ℝ) ^ n) *
                ((∑ σ ∈ A, isingWeight Gn μ σ) / isingPartition Gn μ) := by ring
            _ = (1 / 4) * ((∑ σ ∈ A, isingWeight Gn μ σ) / isingPartition Gn μ) := by rw [h4]
        have hmix := mixingTime_ge_of_bottleneck (isStationary_glauberChain Gn hμ) hAM hstep
          hπA_pos hπA_le hT
        have hsucc : (2 ^ (n - 2) - 1) + 1 = 2 ^ (n - 2) := by omega
        rwa [hsucc] at hmix
    · refine ⟨⊥, ?_, ?_, fun h => absurd h hn⟩
      · intro v; refine ⟨∅, ∅, by simp, by ext x; simp, by simp, by simp⟩
      · intro v; simp
  refine ⟨(2 : ℝ) ^ 152, by norm_num, fun n => (hgraph n).choose,
    fun _ => Classical.decRel _, n₀, hn₀_ge,
    fun n => (hgraph n).choose_spec.1,
    fun n => (hgraph n).choose_spec.2.1,
    fun n hn => ?_⟩
  have hspec := (hgraph n).choose_spec.2.2 hn
  convert hspec

/-! ### Corollary 5 (mixing part): Exponential mixing time on subgraphs of line graphs -/

/-- **Corollary 5 (mixing part, arXiv:2602.14915)**: Theorem 4 also holds with "quasi-line graphs
of degree at most `8`" replaced by "subgraphs of line graphs of maximum degree at most `6`" (with
`12 n` vertices via `G_n†`). -/
theorem exists_torpid_lineSubgraph_family :
    ∃ (μ : ℝ) (hμ : 1 < μ) (G : ∀ n : ℕ, SimpleGraph (Fin (12 * n)))
      (_ : ∀ n, DecidableRel (G n).Adj) (n₀ : ℕ) (hn₀ : 1 ≤ n₀),
      (∀ n, IsSubgraphOfLineGraphMaxDeg (G n) 6) ∧
      (∀ n (hn : n ≥ n₀),
        have : Nonempty (Fin (12 * n)) := ⟨⟨0, by omega⟩⟩
        ((2 ^ (n - 2) : ℕ) : ℕ∞) ≤
          (glauberChain (G n) (by linarith : (0 : ℝ) < μ)).mixingTime
            (gibbsPMF (G n) (by linarith : (0 : ℝ) < μ)) (1 / 4)) := by
  classical
  obtain ⟨n₁, hmag_all⟩ := exists_cubic_bipartite_magnifier
  let n₀ : ℕ := max n₁ 2
  have hn₀_ge : 1 ≤ n₀ := by omega
  have hgraph : ∀ n : ℕ, ∃ (Gn : SimpleGraph (Fin (12 * n))),
      IsSubgraphOfLineGraphMaxDeg Gn 6 ∧
      (∀ (hn : n ≥ n₀),
        have : Nonempty (Fin (12 * n)) := ⟨⟨0, by omega⟩⟩
        ((2 ^ (n - 2) : ℕ) : ℕ∞) ≤
          (glauberChain Gn (by positivity : (0 : ℝ) < (2 : ℝ) ^ 152)).mixingTime
            (gibbsPMF Gn (by positivity : (0 : ℝ) < (2 : ℝ) ^ 152)) (1 / 4)) := by
    intro n
    by_cases hn : n ≥ n₀
    · obtain ⟨π₁, π₂, π₃, hcubic, hmag⟩ := hmag_all n (le_trans (le_max_left _ _) hn)
      let H := bipartiteOfPerms π₁ π₂ π₃
      have hcard : Fintype.card (DagVertex H) = 12 * n := by
        rw [card_dagVertex H hcubic, Fintype.card_sum, Fintype.card_fin]; omega
      let e : Fin (12 * n) ≃ DagVertex H :=
        (Fintype.equivFinOfCardEq hcard).symm
      let Gn : SimpleGraph (Fin (12 * n)) := (dagGraph H).comap e
      have hiso : Gn ≃g dagGraph H :=
        { toEquiv := e
          map_rel_iff' := fun {_ _} => Iff.rfl }
      refine ⟨Gn, isSubgraphOfLineGraphMaxDeg_of_iso hiso
        (isSubgraphOfLineGraphMaxDeg_dagGraph H hcubic), ?_⟩
      intro _
      have : Nonempty (Fin (12 * n)) := ⟨⟨0, by omega⟩⟩
      set μ : ℝ := (2 : ℝ) ^ 152
      have hμ : 0 < μ := by positivity
      let proj : (Fin (12 * n) → Bool) → (Fin n ⊕ Fin n → Bool) :=
        fun σ => dagProj H (σ ∘ e.symm)
      let A : Finset (Fin (12 * n) → Bool) :=
        Finset.univ.filter fun σ => (agreeSet (proj σ)).card < n
      let M : Finset (Fin (12 * n) → Bool) :=
        Finset.univ.filter fun σ => (agreeSet (proj σ)).card = n
      let B : Finset (Fin (12 * n) → Bool) :=
        Finset.univ.filter fun σ => n < (agreeSet (proj σ)).card
      have hAM : Disjoint A M := by
        rw [Finset.disjoint_left]; intro σ h1 h2
        simp only [A, M, Finset.mem_filter] at h1 h2; omega
      have hstep : ∀ σ ∈ A, ∀ τ, τ ∉ A → τ ∉ M → glauberChain Gn hμ σ τ = 0 := by
        intro σ hσ τ hτA hτM
        have hσlt : (agreeSet (proj σ)).card < n := (Finset.mem_filter.1 hσ).2
        have hτgt : n < (agreeSet (proj τ)).card := by
          have h1 : ¬ (agreeSet (proj τ)).card < n := fun h =>
            hτA (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
          have h2 : (agreeSet (proj τ)).card ≠ n := fun h =>
            hτM (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
          omega
        have htwo : ∃ u v : Fin (12 * n), u ≠ v ∧ σ u ≠ τ u ∧ σ v ≠ τ v := by
          by_contra hno
          push Not at hno
          by_cases hex : ∃ u, σ u ≠ τ u
          · obtain ⟨u, hu⟩ := hex
            have hagree : ∀ w, w ≠ (e u).1 → proj σ w = proj τ w := by
              intro w hw
              change decide _ = decide _
              congr 1; congr 1; congr 1; ext nb
              have hne : e.symm ⟨w, .inl nb⟩ ≠ u := fun heq => by
                have := congrArg (fun x => (e x).1) heq
                simp only [Equiv.apply_symm_apply] at this
                exact hw this
              have heq' : σ (e.symm ⟨w, .inl nb⟩) = τ (e.symm ⟨w, .inl nb⟩) :=
                hno u (e.symm ⟨w, .inl nb⟩) hne.symm hu
              simp [heq']
            have hle := agreeSet_card_diff_le_one hagree
            omega
          · push Not at hex
            have hst : σ = τ := funext hex
            rw [hst] at hσlt; omega
        obtain ⟨u, v, huv, hu, hv⟩ := htwo
        exact glauberChain_apply_eq_zero_of_two_diff Gn hμ huv hu hv
      have hwt_eq : ∀ σ : Fin (12 * n) → Bool,
          isingWeight Gn μ σ = isingWeight (dagGraph H) μ (σ ∘ e.symm) := by
        intro σ; simp only [isingWeight_eq, Gn, cutSize_comap]
      let σA : Fin (12 * n) → Bool := fun x => perfectDagLift H (fun v => !canonColor v) (e x)
      have hσA_mem : σA ∈ A := by
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
        have hcomp : σA ∘ e.symm = perfectDagLift H (fun v => !canonColor v) := by
          ext x; simp [σA]
        have hpr : proj σA = fun v => !canonColor v := by
          simp only [proj, hcomp, dagProj_perfectDagLift H hcubic]
        rw [hpr]
        have hemp : agreeSet (fun v : Fin n ⊕ Fin n => !canonColor v) = ∅ := by
          ext v; simp only [agreeSet, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.notMem_empty, iff_false]
          cases canonColor v <;> decide
        rw [hemp, Finset.card_empty]
        omega
      have hσA_wt : isingWeight Gn μ σA = μ ^ (21 * n) := by
        rw [hwt_eq]
        have hcomp : σA ∘ e.symm = perfectDagLift H (fun v => !canonColor v) := by
          ext x; simp [σA]
        rw [hcomp, isingWeight_eq, cutSize_dagGraph_perfectLift H hcubic, cutSize_flip,
          cutSize_bipartiteOfPerms_canon hcubic, Fintype.card_sum, Fintype.card_fin]
        congr 1; omega
      have hZ_pos : 0 < isingPartition Gn μ := isingPartition_pos Gn hμ
      have hsumA_ge : μ ^ (21 * n) ≤ ∑ σ ∈ A, isingWeight Gn μ σ := by
        rw [← hσA_wt]
        exact Finset.single_le_sum (fun σ _ => (isingWeight_pos Gn hμ σ).le) hσA_mem
      have hπA_eq : ∑ σ ∈ A, (gibbsPMF Gn hμ σ).toReal =
          (∑ σ ∈ A, isingWeight Gn μ σ) / isingPartition Gn μ := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [gibbsPMF_apply,
          ENNReal.toReal_ofReal (div_nonneg (isingWeight_pos Gn hμ σ).le hZ_pos.le)]
      have hπM_eq : ∑ σ ∈ M, (gibbsPMF Gn hμ σ).toReal =
          (∑ σ ∈ M, isingWeight Gn μ σ) / isingPartition Gn μ := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [gibbsPMF_apply,
          ENNReal.toReal_ofReal (div_nonneg (isingWeight_pos Gn hμ σ).le hZ_pos.le)]
      have hπA_pos : 0 < ∑ σ ∈ A, (gibbsPMF Gn hμ σ).toReal := by
        rw [hπA_eq]; exact div_pos (lt_of_lt_of_le (pow_pos hμ _) hsumA_ge) hZ_pos
      have hπA_le : ∑ σ ∈ A, (gibbsPMF Gn hμ σ).toReal ≤ 1 / 2 := by
        have hAB : Disjoint A B := by
          rw [Finset.disjoint_left]; intro σ h1 h2
          simp only [A, B, Finset.mem_filter] at h1 h2; omega
        have heqAB : ∑ σ ∈ A, (gibbsPMF Gn hμ σ).toReal =
            ∑ σ ∈ B, (gibbsPMF Gn hμ σ).toReal := by
          refine Finset.sum_bij (fun σ _ => fun x => !σ x) ?_ ?_ ?_ ?_
          · intro σ hσ
            simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
            have hfl : proj (fun x => !σ x) = fun v => !(proj σ v) := by
              change dagProj H (fun x => !(σ ∘ e.symm) x) = _
              exact dagProj_flip H hcubic (σ ∘ e.symm)
            rw [hfl]
            have := agreeSet_flip_card (proj σ)
            omega
          · intro a _ b _ h; ext x; exact Bool.not_inj (congrFun h x)
          · intro τ hτ
            refine ⟨fun x => !τ x, ?_, by ext x; simp⟩
            simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
            have hfl : proj (fun x => !τ x) = fun v => !(proj τ v) := by
              change dagProj H (fun x => !(τ ∘ e.symm) x) = _
              exact dagProj_flip H hcubic (τ ∘ e.symm)
            rw [hfl]
            have := agreeSet_flip_card (proj τ)
            omega
          · intro σ _
            simp only [gibbsPMF_apply, isingWeight_eq, cutSize_flip]
        have hle1 : (∑ σ ∈ A, (gibbsPMF Gn hμ σ).toReal) +
            (∑ σ ∈ B, (gibbsPMF Gn hμ σ).toReal) ≤ 1 := by
          rw [← Finset.sum_union hAB, ← PMF.sum_toReal (gibbsPMF Gn hμ)]
          exact Finset.sum_le_univ_sum_of_nonneg fun _ => ENNReal.toReal_nonneg
        have hle2 : 2 * ∑ σ ∈ A, (gibbsPMF Gn hμ σ).toReal ≤ 1 := by
          rw [two_mul]; exact (le_of_eq (congrArg _ heqAB)).trans hle1
        calc ∑ σ ∈ A, (gibbsPMF Gn hμ σ).toReal
            = (2 * ∑ σ ∈ A, (gibbsPMF Gn hμ σ).toReal) / 2 := by ring
          _ ≤ 1 / 2 := div_le_div_of_nonneg_right hle2 (by norm_num)
      have hsumM_le : ∑ σ ∈ M, isingWeight Gn μ σ ≤ μ ^ (21 * n) / (2 : ℝ) ^ n := by
        have hterm : ∀ σ ∈ M, isingWeight Gn μ σ ≤ μ ^ (21 * n) / (2 : ℝ) ^ (19 * n) := by
          intro σ hσ
          have hcardM : (agreeSet (proj σ)).card = n := (Finset.mem_filter.1 hσ).2
          have hdef := cutSize_le_of_agreeSet_eq hcubic hmag hcardM
          have hdom := cutSize_dagGraph_le_perfectLift H hcubic (σ ∘ e.symm)
          rw [cutSize_dagGraph_perfectLift H hcubic, Fintype.card_sum, Fintype.card_fin] at hdom
          have h8c : 8 * cutSize (dagGraph H) (σ ∘ e.symm) + n ≤ 8 * (21 * n) := by
            dsimp only [H, proj] at hdef hdom ⊢; omega
          have h19 : (2 : ℝ) ^ 19 ≥ 1 := by norm_num
          rw [hwt_eq, isingWeight_eq, le_div_iff₀ (by positivity)]
          have hμ19 : μ = ((2 : ℝ) ^ 19) ^ 8 := by simp only [μ]; norm_num
          calc μ ^ cutSize (dagGraph H) (σ ∘ e.symm) * (2 : ℝ) ^ (19 * n)
              = ((2 : ℝ) ^ 19) ^ (8 * cutSize (dagGraph H) (σ ∘ e.symm)) *
                  ((2 : ℝ) ^ 19) ^ n := by
                rw [hμ19, ← pow_mul ((2 : ℝ) ^ 19) 8, pow_mul (2 : ℝ) 19 n]
            _ = ((2 : ℝ) ^ 19) ^ (8 * cutSize (dagGraph H) (σ ∘ e.symm) + n) := by
                rw [← pow_add]
            _ ≤ ((2 : ℝ) ^ 19) ^ (8 * (21 * n)) := pow_le_pow_right₀ h19 h8c
            _ = μ ^ (21 * n) := by rw [hμ19, ← pow_mul ((2 : ℝ) ^ 19) 8]
        have hM_card : (M.card : ℝ) ≤ (2 : ℝ) ^ (12 * n) := by
          have : M.card ≤ 2 ^ (12 * n) := by
            calc M.card ≤ Fintype.card (Fin (12 * n) → Bool) := Finset.card_le_univ _
              _ = 2 ^ (12 * n) := by simp
          exact_mod_cast this
        calc ∑ σ ∈ M, isingWeight Gn μ σ
            ≤ ∑ _σ ∈ M, (μ ^ (21 * n) / (2 : ℝ) ^ (19 * n)) := Finset.sum_le_sum hterm
          _ = (M.card : ℝ) * (μ ^ (21 * n) / (2 : ℝ) ^ (19 * n)) := by simp
          _ ≤ (2 : ℝ) ^ (12 * n) * (μ ^ (21 * n) / (2 : ℝ) ^ (19 * n)) := by gcongr
          _ ≤ (2 : ℝ) ^ (18 * n) * (μ ^ (21 * n) / (2 : ℝ) ^ (19 * n)) := by
              gcongr
              · norm_num
              · omega
          _ = μ ^ (21 * n) / (2 : ℝ) ^ n := by
              have : (2 : ℝ) ^ (19 * n) = (2 : ℝ) ^ (18 * n) * (2 : ℝ) ^ n := by
                rw [← pow_add]; congr 1; omega
              rw [this]; field_simp
      have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
      have h2pow_pos : 1 ≤ 2 ^ (n - 2) := Nat.one_le_two_pow
      have hT : (((2 ^ (n - 2) - 1 : ℕ) : ℝ)) * (∑ σ ∈ M, (gibbsPMF Gn hμ σ).toReal) <
          (1 / 4) * (∑ σ ∈ A, (gibbsPMF Gn hμ σ).toReal) := by
        rw [hπM_eq, hπA_eq]
        have hlt_T : (((2 ^ (n - 2) - 1 : ℕ) : ℝ)) < (2 : ℝ) ^ (n - 2) := by
          have : 2 ^ (n - 2) - 1 < 2 ^ (n - 2) := by omega
          exact_mod_cast this
        have h4 : (2 : ℝ) ^ (n - 2) / (2 : ℝ) ^ n = 1 / 4 := by
          have : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - 2) * 4 := by
            rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_add]; congr 1; omega
          rw [this]; field_simp
        have hM_le_A : (∑ σ ∈ M, isingWeight Gn μ σ) / isingPartition Gn μ ≤
            ((∑ σ ∈ A, isingWeight Gn μ σ) / isingPartition Gn μ) / (2 : ℝ) ^ n := by
          rw [div_div, div_le_div_iff₀ hZ_pos (by positivity)]
          have h1 : (∑ σ ∈ M, isingWeight Gn μ σ) * (2 : ℝ) ^ n ≤ μ ^ (21 * n) :=
            (le_div_iff₀ (by positivity)).1 hsumM_le
          have h2 := h1.trans hsumA_ge
          nlinarith
        have hA_pos' : 0 < (∑ σ ∈ A, isingWeight Gn μ σ) / isingPartition Gn μ := by
          rw [← hπA_eq]; exact hπA_pos
        calc (((2 ^ (n - 2) - 1 : ℕ) : ℝ)) *
              ((∑ σ ∈ M, isingWeight Gn μ σ) / isingPartition Gn μ)
            ≤ (((2 ^ (n - 2) - 1 : ℕ) : ℝ)) *
              (((∑ σ ∈ A, isingWeight Gn μ σ) / isingPartition Gn μ) / (2 : ℝ) ^ n) :=
              mul_le_mul_of_nonneg_left hM_le_A (Nat.cast_nonneg _)
          _ < (2 : ℝ) ^ (n - 2) *
              (((∑ σ ∈ A, isingWeight Gn μ σ) / isingPartition Gn μ) / (2 : ℝ) ^ n) :=
              mul_lt_mul_of_pos_right hlt_T (div_pos hA_pos' (by positivity))
          _ = ((2 : ℝ) ^ (n - 2) / (2 : ℝ) ^ n) *
              ((∑ σ ∈ A, isingWeight Gn μ σ) / isingPartition Gn μ) := by ring
          _ = (1 / 4) * ((∑ σ ∈ A, isingWeight Gn μ σ) / isingPartition Gn μ) := by rw [h4]
      have hmix := mixingTime_ge_of_bottleneck (isStationary_glauberChain Gn hμ) hAM hstep
        hπA_pos hπA_le hT
      have hsucc : (2 ^ (n - 2) - 1) + 1 = 2 ^ (n - 2) := by omega
      rwa [hsucc] at hmix
    · -- For `n < n₀`, the empty graph `⊥` on `Fin (12 * n)` is a line graph of a matching of
      -- `12 * n` disjoint edges (hence max degree `0 ≤ 6`).
      refine ⟨⊥, ?_, fun h => absurd h hn⟩
      refine ⟨⊥, Classical.decRel _, le_rfl, ?_, fun v => by simp⟩
      let B : SimpleGraph (Fin (12 * n) × Bool) :=
        { Adj := fun a b => a.1 = b.1 ∧ a.2 ≠ b.2
          symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
          loopless := ⟨fun _ ⟨_, h⟩ => h rfl⟩ }
      refine ⟨Fin (12 * n) × Bool, B, ⟨⟨?_, ?_⟩⟩⟩
      · refine Equiv.ofBijective
          (fun i : Fin (12 * n) =>
            (⟨s((i, false), (i, true)), by simp [B]⟩ : B.edgeSet))
          ⟨?_, ?_⟩
        · intro i j h
          have hval := congrArg Subtype.val h
          simpa using hval
        · rintro ⟨e, he⟩
          refine Sym2.ind (fun ⟨i, b₁⟩ ⟨j, b₂⟩ => ?_) e he
          rintro ⟨hij, hne⟩
          dsimp only at hij hne
          subst hij
          refine ⟨i, Subtype.ext ?_⟩
          cases b₁ <;> cases b₂
          · exact absurd rfl hne
          · rfl
          · exact Sym2.eq_swap
          · exact absurd rfl hne
      · intro i j
        simp only [SimpleGraph.bot_adj, iff_false]
        intro hadj
        rw [SimpleGraph.lineGraph_adj_iff_exists] at hadj
        obtain ⟨hne, x, hx1, hx2⟩ := hadj
        change x ∈ s((i, false), (i, true)) at hx1
        change x ∈ s((j, false), (j, true)) at hx2
        simp only [Sym2.mem_iff] at hx1 hx2
        rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
        · have hij := (Prod.mk.inj h).1; subst hij; exact hne rfl
        · exact Bool.noConfusion (Prod.mk.inj h).2
        · exact Bool.noConfusion (Prod.mk.inj h).2
        · have hij := (Prod.mk.inj h).1; subst hij; exact hne rfl
  refine ⟨(2 : ℝ) ^ 152, by norm_num, fun n => (hgraph n).choose,
    fun _ => Classical.decRel _, n₀, hn₀_ge,
    fun n => (hgraph n).choose_spec.1,
    fun n hn => ?_⟩
  have hspec := (hgraph n).choose_spec.2 hn
  convert hspec

end Papers.arxiv_2602_14915

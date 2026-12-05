module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiting Wang, "On the hitting time of
   Hamiltonicity in bipartite Dirac graphs", arXiv:2606.11992v1, https://arxiv.org/abs/2606.11992.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_11992.RandomModels

import PaperLib.Probability.Concentration.MultiplicativeChernoff
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Chebyshev Window Transfer from `G_m` to `G_p`

This module formalizes Proposition 2.2 of arXiv:2606.11992v1 (*On the
hitting time of Hamiltonicity in bipartite Dirac graphs*, Yiting Wang), establishing the
finite-sample Chebyshev concentration bound `binomial_not_mem_le_chebyshev_window` and its
asymptotic `whp` consequence `whp_binomial_of_whp_uniform_window`.

## Main declarations

* `Papers.«arxiv-2606.11992».binomial_not_mem_le_chebyshev_window`: finite-sample Chebyshev window
  transfer `ℙ(G_p ∉ Q) ≤ 1 / c^2 + η`.
* `Papers.«arxiv-2606.11992».whp_binomial_of_whp_uniform_window`: asymptotic `G_m → G_p` transfer
  across `m = e(G) p + O(√(e(G) p (1 - p)))`.

## Source correspondence

* `arxiv__1_.tex`: Proposition 2.2 (lines 290–292).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_11992

open Filter Finset MeasureTheory ProbabilityTheory Real SimpleGraph
open scoped ENNReal NNReal ProbabilityTheory Topology

section ChebyshevTransfer

variable {V : Type*} [Fintype V]

/-- Exact binomial variance sum
`∑_{k ≤ N} (k - Np)^2 * \binom{N}{k} p^k (1 - p)^{N - k} = Np(1-p)`. -/
private lemma binomial_variance_sum (N : ℕ) (p : unitInterval) :
    ∑ k ∈ Finset.Iic N,
        ((k : ℝ) - (N : ℝ) * (p : ℝ)) ^ 2 *
          ((N.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (N - k)) =
      (N : ℝ) * (p : ℝ) * (1 - (p : ℝ)) := by
  induction N with
  | zero =>
    have hIic0 : (Finset.Iic 0 : Finset ℕ) = {0} := by decide
    rw [hIic0, Finset.sum_singleton]
    simp
  | succ N ih =>
    let w : ℕ → ℕ → ℝ := fun M k ↦ (M.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (M - k)
    have hsplit : ∀ f : ℕ → ℝ,
        ∑ k ∈ Finset.range (N + 2), f k * w (N + 1) k =
          (1 - (p : ℝ)) * (∑ k ∈ Finset.range (N + 1), f k * w N k) +
            (p : ℝ) * (∑ k ∈ Finset.range (N + 1), f (k + 1) * w N k) := by
      intro f
      rw [Finset.sum_range_succ']
      have hmid : ∑ k ∈ Finset.range (N + 1), f (k + 1) * w (N + 1) (k + 1) =
          (∑ k ∈ Finset.range (N + 1), f (k + 1) * ((1 - (p : ℝ)) * w N (k + 1))) +
            (∑ k ∈ Finset.range (N + 1), f (k + 1) * ((p : ℝ) * w N k)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        dsimp only [w]
        rw [Nat.choose_succ_succ, Nat.cast_add, pow_succ', show N + 1 - (k + 1) = N - k by omega]
        by_cases hk_eq : k = N
        · subst hk_eq
          simp
        · have hsub : N - k = (N - (k + 1)) + 1 := by omega
          rw [hsub, pow_succ']
          ring
      have hshift :
          (∑ k ∈ Finset.range (N + 1), f (k + 1) * ((1 - (p : ℝ)) * w N (k + 1))) +
            f 0 * w (N + 1) 0 =
          (1 - (p : ℝ)) * ∑ k ∈ Finset.range (N + 1), f k * w N k := by
        have hw0 : w (N + 1) 0 = (1 - (p : ℝ)) * w N 0 := by
          simp only [w, Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, tsub_zero,
            pow_succ']
        have hsum_succ : ∑ k ∈ Finset.range (N + 1), f k * w N k =
            (∑ k ∈ Finset.range (N + 1), f (k + 1) * w N (k + 1)) + f 0 * w N 0 := by
          have h1 := Finset.sum_range_succ' (fun k ↦ f k * w N k) (N + 1)
          have h2 := Finset.sum_range_succ (fun k ↦ f k * w N k) (N + 1)
          have hzero_term : f (N + 1) * w N (N + 1) = 0 := by simp [w]
          linarith
        rw [hw0, hsum_succ, mul_add, Finset.mul_sum]
        have hcongr : ∑ k ∈ Finset.range (N + 1), (1 - (p : ℝ)) * (f (k + 1) * w N (k + 1)) =
            ∑ k ∈ Finset.range (N + 1), f (k + 1) * ((1 - (p : ℝ)) * w N (k + 1)) :=
          Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hcongr]
        ring
      rw [hmid, add_right_comm, hshift]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ ↦ by ring
    change ∑ k ∈ Finset.Iic (N + 1),
        ((k : ℝ) - ((N + 1 : ℕ) : ℝ) * (p : ℝ)) ^ 2 * w (N + 1) k = _
    rw [← Nat.range_succ_eq_Iic, hsplit (fun k ↦ ((k : ℝ) - ((N + 1 : ℕ) : ℝ) * (p : ℝ)) ^ 2)]
    have hcomb : (1 - (p : ℝ)) * (∑ k ∈ Finset.range (N + 1),
          ((k : ℝ) - ((N + 1 : ℕ) : ℝ) * (p : ℝ)) ^ 2 * w N k) +
        (p : ℝ) * (∑ k ∈ Finset.range (N + 1),
          (((k + 1 : ℕ) : ℝ) - ((N + 1 : ℕ) : ℝ) * (p : ℝ)) ^ 2 * w N k) =
        (∑ k ∈ Finset.range (N + 1), ((k : ℝ) - (N : ℝ) * (p : ℝ)) ^ 2 * w N k) +
          (p : ℝ) * (1 - (p : ℝ)) * (∑ k ∈ Finset.range (N + 1), w N k) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      push_cast
      ring
    rw [hcomb, Nat.range_succ_eq_Iic, ih, binomial_pmf_sum_one N p]
    push_cast
    ring

/-- Chebyshev tail bound for `Bin(N, p)`: `ℙ(|X - Np| > c √(Np(1-p))) ≤ 1 / c^2`. -/
private lemma binomial_real_abs_sub_mul_gt_le_chebyshev (N : ℕ) (p : unitInterval)
    {c : ℝ} (hc : 0 < c) :
    Bin(N, p).real
        {k : ℕ | c * Real.sqrt ((N : ℝ) * (p : ℝ) * (1 - (p : ℝ))) <
          |(k : ℝ) - (N : ℝ) * (p : ℝ)|} ≤
      1 / c ^ 2 := by
  let μ : ℝ := (N : ℝ) * (p : ℝ)
  let v : ℝ := (N : ℝ) * (p : ℝ) * (1 - (p : ℝ))
  let w : ℕ → ℝ := fun k ↦ (N.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (N - k)
  let S : Finset ℕ := (Finset.Iic N).filter fun k ↦ c * Real.sqrt v < |(k : ℝ) - μ|
  have hp_nn : 0 ≤ (p : ℝ) := p.2.1
  have hq_nn : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
  have hv_nn : 0 ≤ v := by positivity
  have hw_nn : ∀ k : ℕ, 0 ≤ w k := fun k ↦ by positivity
  have hmeas_eq : Bin(N, p).real {k : ℕ | c * Real.sqrt v < |(k : ℝ) - μ|} =
      ∑ k ∈ S, w k := by
    have hsub : Bin(N, p).real {k : ℕ | c * Real.sqrt v < |(k : ℝ) - μ|} =
        Bin(N, p).real (S : Set ℕ) := by
      have hsupp : Bin(N, p).real (Set.Iic N) = 1 := by
        rw [binomial_real_Iic_eq_sum N N p, Nat.range_succ_eq_Iic]
        exact binomial_pmf_sum_one N p
      have hdiff : Bin(N, p).real (Set.Iic N)ᶜ = 0 := by
        rw [probReal_compl_eq_one_sub measurableSet_Iic, hsupp, sub_self]
      have hinter : (S : Set ℕ) =
          {k : ℕ | c * Real.sqrt v < |(k : ℝ) - μ|} ∩ Set.Iic N := by
        ext k; simp [S, and_comm]
      have hle1 : Bin(N, p).real (S : Set ℕ) ≤
          Bin(N, p).real {k : ℕ | c * Real.sqrt v < |(k : ℝ) - μ|} := by
        rw [hinter]; exact measureReal_mono Set.inter_subset_left (measure_ne_top _ _)
      have hle2 : Bin(N, p).real {k : ℕ | c * Real.sqrt v < |(k : ℝ) - μ|} ≤
          Bin(N, p).real (S : Set ℕ) := by
        calc
          Bin(N, p).real {k : ℕ | c * Real.sqrt v < |(k : ℝ) - μ|}
              ≤ Bin(N, p).real ((S : Set ℕ) ∪ (Set.Iic N)ᶜ) :=
                measureReal_mono (fun k hk ↦ by
                  by_cases hkN : k ≤ N
                  · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_filter.mpr
                      ⟨Finset.mem_Iic.mpr hkN, hk⟩))
                  · exact Or.inr hkN) (measure_ne_top _ _)
          _ ≤ Bin(N, p).real (S : Set ℕ) + Bin(N, p).real (Set.Iic N)ᶜ :=
                measureReal_union_le _ _
          _ = Bin(N, p).real (S : Set ℕ) := by rw [hdiff, add_zero]
      exact le_antisymm hle2 hle1
    rw [hsub]
    have hfinset : ∀ F : Finset ℕ, F ⊆ Finset.Iic N →
        Bin(N, p).real (F : Set ℕ) = ∑ k ∈ F, w k := by
      intro F hF
      induction F using Finset.induction_on with
      | empty => simp
      | @insert a F' ha ih =>
        have hF' : F' ⊆ Finset.Iic N := fun x hx ↦ hF (Finset.mem_insert_of_mem hx)
        have hdisj : Disjoint ({a} : Set ℕ) (F' : Set ℕ) :=
          Set.disjoint_singleton_left.mpr ha
        rw [Finset.coe_insert, ← Set.singleton_union,
          measureReal_union hdisj (Set.toFinite _).measurableSet,
          Finset.sum_insert ha, ih hF']
        congr 1
        by_cases ha0 : a = 0
        · subst ha0
          have h0 : ({0} : Set ℕ) = Set.Iic 0 := by ext x; simp
          rw [h0, binomial_real_Iic_eq_sum N 0 p]
          simp [w]
        · have h1 : ({a} : Set ℕ) = Set.Iic a \ Set.Iic (a - 1) := by
            ext x
            simp only [Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_Iic]
            omega
          rw [h1, measureReal_sdiff (Set.Iic_subset_Iic.mpr (Nat.sub_le a 1))
            measurableSet_Iic (measure_ne_top _ _),
            binomial_real_Iic_eq_sum N a p, binomial_real_Iic_eq_sum N (a - 1) p,
            show a + 1 = (a - 1 + 1) + 1 by omega, Finset.sum_range_succ,
            show a - 1 + 1 = a by omega]
          dsimp only [w]
          ring
    exact hfinset S (Finset.filter_subset _ _)
  by_cases hv0 : v = 0
  · have hzero : ∀ k ∈ S, w k = 0 := by
      intro k hk
      have hgt : 0 < |(k : ℝ) - μ| := by
        have := (Finset.mem_filter.mp hk).2
        simpa [hv0] using this
      have hk_ne : (k : ℝ) ≠ μ := fun h ↦ by simp [h] at hgt
      have hcases : (N : ℝ) = 0 ∨ (p : ℝ) = 0 ∨ 1 - (p : ℝ) = 0 := by
        have : ((N : ℝ) * (p : ℝ)) * (1 - (p : ℝ)) = 0 := hv0
        rcases mul_eq_zero.mp this with h1 | h2
        · rcases mul_eq_zero.mp h1 with hN | hp
          · exact Or.inl hN
          · exact Or.inr (Or.inl hp)
        · exact Or.inr (Or.inr h2)
      rcases hcases with hN | hp | hq
      · have hN0 : N = 0 := Nat.cast_eq_zero.mp hN
        have hk0 : k = 0 := by have := Finset.mem_Iic.mp (Finset.mem_filter.mp hk).1; omega
        exfalso; apply hk_ne; simp [μ, hN0, hk0]
      · have hk_pos : 0 < k := by
          by_contra hk0
          have : k = 0 := by omega
          apply hk_ne; simp [μ, hp, this]
        simp [w, hp, Nat.ne_of_gt hk_pos]
      · have hp1 : (p : ℝ) = 1 := by linarith
        have hkN : k ≤ N := Finset.mem_Iic.mp (Finset.mem_filter.mp hk).1
        have hk_lt : k < N := by
          by_contra hge
          have : k = N := by omega
          apply hk_ne; simp [μ, hp1, this]
        simp [w, hq, show N - k ≠ 0 by omega]
    rw [hmeas_eq, Finset.sum_eq_zero hzero]
    positivity
  · have hv_pos : 0 < v := lt_of_le_of_ne hv_nn (Ne.symm hv0)
    have hcheb : (c ^ 2 * v) * ∑ k ∈ S, w k ≤ v := by
      rw [Finset.mul_sum]
      calc
        ∑ k ∈ S, (c ^ 2 * v) * w k
            ≤ ∑ k ∈ S, ((k : ℝ) - μ) ^ 2 * w k := by
              refine Finset.sum_le_sum fun k hk ↦ ?_
              have hgt := (Finset.mem_filter.mp hk).2
              have hsq : c ^ 2 * v ≤ ((k : ℝ) - μ) ^ 2 := by
                have h1 : (c * Real.sqrt v) ^ 2 ≤ (|(k : ℝ) - μ|) ^ 2 := by
                  gcongr
                rw [mul_pow, Real.sq_sqrt hv_nn, sq_abs] at h1
                exact h1
              exact mul_le_mul_of_nonneg_right hsq (hw_nn k)
        _ ≤ ∑ k ∈ Finset.Iic N, ((k : ℝ) - μ) ^ 2 * w k :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                fun k _ _ ↦ mul_nonneg (sq_nonneg _) (hw_nn k)
        _ = v := binomial_variance_sum N p
    rw [hmeas_eq, le_div_iff₀ (sq_pos_of_pos hc)]
    have hmul : (∑ k ∈ S, w k) * c ^ 2 * v ≤ 1 * v := by linarith
    exact le_of_mul_le_mul_right hmul hv_pos

/-- Finite-sample Chebyshev window bound (`Proposition 2.2` quantitative form): if `G_m ∉ Q` has
probability at most `η` for every `m ≤ e(G)` within `c √(e(G) p (1 - p))` of `e(G) p`, then
`ℙ(G_p ∉ Q) ≤ 1 / c^2 + η`. -/
theorem binomial_not_mem_le_chebyshev_window (G : SimpleGraph V) (p : unitInterval)
    {c η : ℝ} (hc : 0 < c) (hη : 0 ≤ η) (Q : SimpleGraph V → Prop)
    (hwin : ∀ m : ℕ, m ≤ edgeCount G →
      |(m : ℝ) - (edgeCount G : ℝ) * (p : ℝ)| ≤
        c * Real.sqrt ((edgeCount G : ℝ) * (p : ℝ) * (1 - (p : ℝ))) →
      (subgraphUniform G m).real {H : SimpleGraph V | ¬ Q H} ≤ η) :
    (subgraphBinomial G p).real {H : SimpleGraph V | ¬ Q H} ≤ 1 / c ^ 2 + η := by
  classical
  have _ := isProbabilityMeasure_subgraphBinomial G p
  have : Countable V := inferInstance
  let μ := (edgeCount G : ℝ) * (p : ℝ)
  let σ := Real.sqrt ((edgeCount G : ℝ) * (p : ℝ) * (1 - (p : ℝ)))
  let badIn : Finset (SimpleGraph V) :=
    (Finset.univ : Finset (SimpleGraph V)).filter fun H ↦
      H ≤ G ∧ ¬ Q H ∧ |(edgeCount H : ℝ) - μ| ≤ c * σ
  let badOut : Finset (SimpleGraph V) :=
    (Finset.univ : Finset (SimpleGraph V)).filter fun H ↦
      H ≤ G ∧ ¬ Q H ∧ c * σ < |(edgeCount H : ℝ) - μ|
  have h_in_le : (subgraphBinomial G p).real (badIn : Set (SimpleGraph V)) ≤ η := by
    rw [subgraphBinomial_real_eq_sum G p badIn
      (fun H hH ↦ (Finset.mem_filter.mp hH).2.1)]
    let W : Finset ℕ := (Finset.Iic (edgeCount G)).filter fun k ↦ |(k : ℝ) - μ| ≤ c * σ
    have hfib := Finset.sum_fiberwise_of_maps_to (s := badIn) (t := W) (g := edgeCount)
      (fun H hH ↦ by
        rcases Finset.mem_filter.mp hH with ⟨_, hHG, _, hwinH⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (edgeCount_mono hHG), hwinH⟩)
      (fun H ↦ (p : ℝ) ^ edgeCount H * (1 - (p : ℝ)) ^ (edgeCount G - edgeCount H))
    rw [← hfib]
    calc
      ∑ k ∈ W, ∑ H ∈ badIn with edgeCount H = k,
          (p : ℝ) ^ edgeCount H * (1 - (p : ℝ)) ^ (edgeCount G - edgeCount H)
          ≤ ∑ k ∈ W, η *
              (((edgeCount G).choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (edgeCount G - k)) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            rcases Finset.mem_filter.mp hk with ⟨hkG_mem, hwin_k⟩
            have hkG : k ≤ edgeCount G := Finset.mem_Iic.mp hkG_mem
            have hconst : ∀ H ∈ badIn.filter (fun H ↦ edgeCount H = k),
                (p : ℝ) ^ edgeCount H * (1 - (p : ℝ)) ^ (edgeCount G - edgeCount H) =
                  (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (edgeCount G - k) := fun H hH ↦ by
              rw [(Finset.mem_filter.mp hH).2]
            have hsub_card : #(badIn.filter fun H ↦ edgeCount H = k) ≤
                #((Finset.univ : Finset (SimpleGraph V)).filter fun H ↦
                  H ≤ G ∧ edgeCount H = k ∧ ¬ Q H) := by
              refine Finset.card_le_card fun H hH ↦ ?_
              rcases Finset.mem_filter.mp hH with ⟨hH_in, hHk⟩
              rcases Finset.mem_filter.mp hH_in with ⟨_, hHG, hnotQ, _⟩
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ H, hHG, hHk, hnotQ⟩
            have hch_pos : (0 : ℝ) < ((edgeCount G).choose k : ℝ) :=
              Nat.cast_pos.mpr (Nat.choose_pos hkG)
            have hη_k : (#((Finset.univ : Finset (SimpleGraph V)).filter fun H ↦
                H ≤ G ∧ edgeCount H = k ∧ ¬ Q H) : ℝ) ≤
                η * ((edgeCount G).choose k : ℝ) := by
              have hu := hwin k hkG hwin_k
              rw [subgraphUniform_real_eq_card_div G (fun H ↦ ¬ Q H),
                div_le_iff₀ hch_pos] at hu
              convert hu
            rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
            have hp_nn : 0 ≤ (p : ℝ) := p.2.1
            have hq_nn : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
            have hcard_le_real : (#(badIn.filter fun H ↦ edgeCount H = k) : ℝ) ≤
                η * ((edgeCount G).choose k : ℝ) :=
              (Nat.cast_le.mpr hsub_card).trans hη_k
            calc
              (#(badIn.filter fun H ↦ edgeCount H = k) : ℝ) *
                  ((p : ℝ) ^ k * (1 - (p : ℝ)) ^ (edgeCount G - k))
                  ≤ (η * ((edgeCount G).choose k : ℝ)) *
                      ((p : ℝ) ^ k * (1 - (p : ℝ)) ^ (edgeCount G - k)) :=
                    mul_le_mul_of_nonneg_right hcard_le_real (by positivity)
              _ = η * (((edgeCount G).choose k : ℝ) *
                    (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (edgeCount G - k)) := by ring
      _ ≤ η * ∑ k ∈ Finset.Iic (edgeCount G),
            ((edgeCount G).choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (edgeCount G - k) := by
            rw [← Finset.mul_sum]
            refine mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k _ _ ↦ ?_) hη
            have hp_nn : 0 ≤ (p : ℝ) := p.2.1
            have hq_nn : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
            positivity
      _ = η := by rw [binomial_pmf_sum_one (edgeCount G) p, mul_one]
  have h_out_le : (subgraphBinomial G p).real (badOut : Set (SimpleGraph V)) ≤ 1 / c ^ 2 := by
    rw [subgraphBinomial_real_eq_sum G p badOut
      (fun H hH ↦ (Finset.mem_filter.mp hH).2.1)]
    let Wout : Finset ℕ := (Finset.Iic (edgeCount G)).filter fun k ↦ c * σ < |(k : ℝ) - μ|
    have hfib := Finset.sum_fiberwise_of_maps_to (s := badOut) (t := Wout) (g := edgeCount)
      (fun H hH ↦ by
        rcases Finset.mem_filter.mp hH with ⟨_, hHG, _, houtH⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (edgeCount_mono hHG), houtH⟩)
      (fun H ↦ (p : ℝ) ^ edgeCount H * (1 - (p : ℝ)) ^ (edgeCount G - edgeCount H))
    rw [← hfib]
    have hsum_cheb : ∑ k ∈ Wout,
        ((edgeCount G).choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (edgeCount G - k) ≤
        1 / c ^ 2 := by
      have hle_tail : Bin(edgeCount G, p).real
          {k : ℕ | c * σ < |(k : ℝ) - μ|} ≤ 1 / c ^ 2 :=
        binomial_real_abs_sub_mul_gt_le_chebyshev (edgeCount G) p hc
      refine le_trans ?_ hle_tail
      have hWout_sub : (Wout : Set ℕ) ⊆ {k : ℕ | c * σ < |(k : ℝ) - μ|} := fun k hk ↦
        (Finset.mem_filter.mp (Finset.mem_coe.mp hk)).2
      have hmeas_Wout : Bin(edgeCount G, p).real (Wout : Set ℕ) =
          ∑ k ∈ Wout,
            ((edgeCount G).choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (edgeCount G - k) := by
        -- Prove for any `F ⊆ Finset.Iic (edgeCount G)` by induction on `F`
        have hall_F : ∀ F : Finset ℕ, F ⊆ Finset.Iic (edgeCount G) →
            Bin(edgeCount G, p).real (F : Set ℕ) = ∑ k ∈ F,
              ((edgeCount G).choose k : ℝ) * (p : ℝ) ^ k *
                (1 - (p : ℝ)) ^ (edgeCount G - k) := by
          intro F hF
          induction F using Finset.induction_on with
          | empty => simp
          | @insert a F' ha ih =>
            have hF' : F' ⊆ Finset.Iic (edgeCount G) := fun x hx ↦ hF (Finset.mem_insert_of_mem hx)
            have hdisj : Disjoint ({a} : Set ℕ) (F' : Set ℕ) :=
              Set.disjoint_singleton_left.mpr ha
            rw [Finset.coe_insert, ← Set.singleton_union,
              measureReal_union hdisj (Set.toFinite _).measurableSet,
              Finset.sum_insert ha, ih hF']
            congr 1
            by_cases ha0 : a = 0
            · subst ha0
              have h0 : ({0} : Set ℕ) = Set.Iic 0 := by ext x; simp
              rw [h0, binomial_real_Iic_eq_sum (edgeCount G) 0 p]
              simp
            · have h1 : ({a} : Set ℕ) = Set.Iic a \ Set.Iic (a - 1) := by
                ext x
                simp only [Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_Iic]
                omega
              rw [h1, measureReal_sdiff (Set.Iic_subset_Iic.mpr (Nat.sub_le a 1))
                measurableSet_Iic (measure_ne_top _ _),
                binomial_real_Iic_eq_sum (edgeCount G) a p,
                binomial_real_Iic_eq_sum (edgeCount G) (a - 1) p,
                show a + 1 = (a - 1 + 1) + 1 by omega, Finset.sum_range_succ,
                show a - 1 + 1 = a by omega]
              ring
        exact hall_F Wout (Finset.filter_subset _ _)
      rw [← hmeas_Wout]
      exact measureReal_mono hWout_sub (measure_ne_top _ _)
    refine le_trans ?_ hsum_cheb
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hkG : k ≤ edgeCount G := Finset.mem_Iic.mp (Finset.mem_filter.mp hk).1
    have hconst : ∀ H ∈ badOut.filter (fun H ↦ edgeCount H = k),
        (p : ℝ) ^ edgeCount H * (1 - (p : ℝ)) ^ (edgeCount G - edgeCount H) =
          (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (edgeCount G - k) := fun H hH ↦ by
      rw [(Finset.mem_filter.mp hH).2]
    have hsub_card : #(badOut.filter fun H ↦ edgeCount H = k) ≤ (edgeCount G).choose k := by
      let toE : SimpleGraph V → Finset (Sym2 V) := edgeFin
      have himg : (badOut.filter fun H ↦ edgeCount H = k).image toE ⊆
          (edgeFin G).powersetCard k := by
        intro E hE
        rcases Finset.mem_image.mp hE with ⟨H, hH, rfl⟩
        rcases Finset.mem_filter.mp hH with ⟨hH_out, hHk⟩
        have hHG := (Finset.mem_filter.mp hH_out).2.1
        exact Finset.mem_powersetCard.mpr ⟨edgeFin_mono hHG, hHk⟩
      have hinj : Set.InjOn toE (badOut.filter fun H ↦ edgeCount H = k) := by
        intro H₁ _ H₂ _ h; ext u v
        have h1 : s(u, v) ∈ edgeFin H₁ ↔ s(u, v) ∈ edgeFin H₂ := by
          rw [show edgeFin H₁ = edgeFin H₂ from h]
        simpa [mem_edgeFin_iff, mem_edgeSet] using h1
      calc
        #(badOut.filter fun H ↦ edgeCount H = k)
            = #((badOut.filter fun H ↦ edgeCount H = k).image toE) :=
              (Finset.card_image_of_injOn hinj).symm
        _ ≤ #((edgeFin G).powersetCard k) := Finset.card_le_card himg
        _ = (edgeCount G).choose k := by rw [Finset.card_powersetCard, ← edgeCount]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    have hp_nn : 0 ≤ (p : ℝ) := p.2.1
    have hq_nn : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).mpr hsub_card) (by positivity)).trans_eq
      (by ring)
  have hsupp_sub : (subgraphBinomial G p).real {H : SimpleGraph V | H ≤ G ∧ ¬ Q H} =
      (subgraphBinomial G p).real {H : SimpleGraph V | ¬ Q H} := by
    have hsupp_one : (subgraphBinomial G p).real {H : SimpleGraph V | H ≤ G} = 1 := by
      let allSub := (Finset.univ : Finset (SimpleGraph V)).filter fun H ↦ H ≤ G
      have hset : {H : SimpleGraph V | H ≤ G} = (allSub : Set (SimpleGraph V)) := by
        ext H; simp [allSub]
      rw [hset, subgraphBinomial_real_eq_sum G p allSub (fun H hH ↦ (Finset.mem_filter.mp hH).2)]
      have hfib := Finset.sum_fiberwise_of_maps_to (s := allSub) (t := Finset.Iic (edgeCount G))
        (g := edgeCount) (fun H hH ↦ Finset.mem_Iic.mpr
          (edgeCount_mono (Finset.mem_filter.mp hH).2))
        (fun H ↦ (p : ℝ) ^ edgeCount H * (1 - (p : ℝ)) ^ (edgeCount G - edgeCount H))
      rw [← hfib]
      have hcongr : ∑ k ∈ Finset.Iic (edgeCount G),
          ∑ H ∈ allSub with edgeCount H = k,
            (p : ℝ) ^ edgeCount H * (1 - (p : ℝ)) ^ (edgeCount G - edgeCount H) =
          ∑ k ∈ Finset.Iic (edgeCount G),
            ((edgeCount G).choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (edgeCount G - k) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hconst : ∀ H ∈ allSub.filter (fun H ↦ edgeCount H = k),
            (p : ℝ) ^ edgeCount H * (1 - (p : ℝ)) ^ (edgeCount G - edgeCount H) =
              (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (edgeCount G - k) := fun H hH ↦ by
          rw [(Finset.mem_filter.mp hH).2]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
        have hcard_fib : #(allSub.filter fun H ↦ edgeCount H = k) = (edgeCount G).choose k := by
          let toE : SimpleGraph V → Finset (Sym2 V) := edgeFin
          have himg : (allSub.filter fun H ↦ edgeCount H = k).image toE =
              (edgeFin G).powersetCard k := by
            ext E
            simp only [Finset.mem_image, Finset.mem_filter, allSub, Finset.mem_univ, true_and,
              Finset.mem_powersetCard, toE]
            refine ⟨fun ⟨H, ⟨hHG, hHk⟩, hHE⟩ ↦ ⟨hHE ▸ edgeFin_mono hHG, hHE ▸ hHk⟩,
              fun ⟨hEG, hEk⟩ ↦ ⟨SimpleGraph.fromEdgeSet (E : Set (Sym2 V)), ⟨?_, ?_⟩, ?_⟩⟩
            · intro u v hadj; rw [fromEdgeSet_adj] at hadj
              exact mem_edgeFin_iff.mp (hEG hadj.1)
            · rw [edgeCount_eq_ncard, edgeSet_fromEdgeSet]
              have hdisj : Disjoint (E : Set (Sym2 V)) Sym2.diagSet := by
                rw [Set.disjoint_left]; intro e he
                exact G.not_isDiag_of_mem_edgeSet (mem_edgeFin_iff.mp (hEG he))
              rw [hdisj.sdiff_eq_left, Set.ncard_coe_finset, hEk]
            · ext e; simp only [mem_edgeFin_iff, edgeSet_fromEdgeSet, Set.mem_sdiff, Finset.mem_coe]
              exact ⟨fun h ↦ h.1,
                fun he ↦ ⟨he, G.not_isDiag_of_mem_edgeSet (mem_edgeFin_iff.mp (hEG he))⟩⟩
          rw [← Finset.card_image_of_injOn (f := toE)
              (s := allSub.filter fun H ↦ edgeCount H = k),
            himg, Finset.card_powersetCard, ← edgeCount]
          intro H₁ _ H₂ _ h; ext u v
          have h1 : s(u, v) ∈ edgeFin H₁ ↔ s(u, v) ∈ edgeFin H₂ := by
            rw [show edgeFin H₁ = edgeFin H₂ from h]
          simpa [mem_edgeFin_iff, mem_edgeSet] using h1
        rw [hcard_fib]; ring
      rw [hcongr]
      exact binomial_pmf_sum_one (edgeCount G) p
    have hdiff : (subgraphBinomial G p).real {H : SimpleGraph V | H ≤ G}ᶜ = 0 := by
      rw [probReal_compl_eq_one_sub (Set.toFinite _).measurableSet, hsupp_one, sub_self]
    have hle1 : (subgraphBinomial G p).real {H : SimpleGraph V | H ≤ G ∧ ¬ Q H} ≤
        (subgraphBinomial G p).real {H : SimpleGraph V | ¬ Q H} :=
      measureReal_mono (fun _ h ↦ h.2) (measure_ne_top _ _)
    have hle2 : (subgraphBinomial G p).real {H : SimpleGraph V | ¬ Q H} ≤
        (subgraphBinomial G p).real {H : SimpleGraph V | H ≤ G ∧ ¬ Q H} := by
      calc
        (subgraphBinomial G p).real {H : SimpleGraph V | ¬ Q H}
            ≤ (subgraphBinomial G p).real
                ({H : SimpleGraph V | H ≤ G ∧ ¬ Q H} ∪ {H : SimpleGraph V | H ≤ G}ᶜ) :=
              measureReal_mono (fun H hQ ↦ by
                by_cases hHG : H ≤ G
                · exact Or.inl ⟨hHG, hQ⟩
                · exact Or.inr hHG) (measure_ne_top _ _)
        _ ≤ (subgraphBinomial G p).real {H : SimpleGraph V | H ≤ G ∧ ¬ Q H} +
              (subgraphBinomial G p).real {H : SimpleGraph V | H ≤ G}ᶜ :=
              measureReal_union_le _ _
        _ = (subgraphBinomial G p).real {H : SimpleGraph V | H ≤ G ∧ ¬ Q H} := by
              rw [hdiff, add_zero]
    exact le_antisymm hle1 hle2
  have hunion : {H : SimpleGraph V | H ≤ G ∧ ¬ Q H} ⊆
      (badIn : Set (SimpleGraph V)) ∪ (badOut : Set (SimpleGraph V)) := by
    intro H ⟨hHG, hnotQ⟩
    by_cases hle : |(edgeCount H : ℝ) - μ| ≤ c * σ
    · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_univ H, hHG, hnotQ, hle⟩))
    · push Not at hle
      exact Or.inr (Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_univ H, hHG, hnotQ, hle⟩))
  calc
    (subgraphBinomial G p).real {H : SimpleGraph V | ¬ Q H}
        = (subgraphBinomial G p).real {H : SimpleGraph V | H ≤ G ∧ ¬ Q H} := hsupp_sub.symm
    _ ≤ (subgraphBinomial G p).real
          ((badIn : Set (SimpleGraph V)) ∪ (badOut : Set (SimpleGraph V))) :=
          measureReal_mono hunion (measure_ne_top _ _)
    _ ≤ (subgraphBinomial G p).real (badIn : Set (SimpleGraph V)) +
          (subgraphBinomial G p).real (badOut : Set (SimpleGraph V)) :=
          measureReal_union_le _ _
    _ ≤ η + 1 / c ^ 2 := add_le_add h_in_le h_out_le
    _ = 1 / c ^ 2 + η := add_comm _ _

private lemma chebyshev_window_nonempty
    (G : SimpleGraph V) (p : unitInterval) {C : ℝ} (hC : 2 ≤ C) :
    ((Finset.Iic (edgeCount G)).filter fun k : ℕ ↦
      |(k : ℝ) - (edgeCount G : ℝ) * (p : ℝ)| ≤
        C * Real.sqrt ((edgeCount G : ℝ) * (p : ℝ) * (1 - (p : ℝ)))).Nonempty := by
  let μ : ℝ := (edgeCount G : ℝ) * (p : ℝ)
  let σ : ℝ := Real.sqrt ((edgeCount G : ℝ) * (p : ℝ) * (1 - (p : ℝ)))
  have hp0 : 0 ≤ (p : ℝ) := p.2.1
  have hp1 : (p : ℝ) ≤ 1 := p.2.2
  have hq0 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr hp1
  have hN0 : (0 : ℝ) ≤ (edgeCount G : ℝ) := Nat.cast_nonneg _
  have hμ_nn : 0 ≤ μ := mul_nonneg hN0 hp0
  have hμ_le : μ ≤ (edgeCount G : ℝ) := by dsimp only [μ]; nlinarith
  have hσ_nn : 0 ≤ σ := Real.sqrt_nonneg _
  have h1_le_C : 1 ≤ C := by linarith
  by_cases hlow : μ ≤ 1 / 2
  · refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (Nat.zero_le _), ?_⟩⟩
    rw [Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg hμ_nn]
    have hsq_le : μ ^ 2 ≤ (edgeCount G : ℝ) * (p : ℝ) * (1 - (p : ℝ)) := by
      by_cases hN0_eq : edgeCount G = 0
      · simp [μ, hN0_eq]
      · have hN1 : (1 : ℝ) ≤ (edgeCount G : ℝ) :=
          Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hN0_eq)
        have hp_half : (p : ℝ) ≤ 1 / 2 := by nlinarith [show μ = _ from rfl]
        calc μ ^ 2 = μ * μ := sq _
          _ ≤ μ * (1 / 2) := mul_le_mul_of_nonneg_left hlow hμ_nn
          _ ≤ μ * (1 - (p : ℝ)) := mul_le_mul_of_nonneg_left (by linarith) hμ_nn
          _ = (edgeCount G : ℝ) * (p : ℝ) * (1 - (p : ℝ)) := rfl
    have hle_σ : μ ≤ σ := by
      rw [← Real.sqrt_sq hμ_nn]
      exact Real.sqrt_le_sqrt hsq_le
    calc μ ≤ σ := hle_σ
      _ ≤ C * σ := le_mul_of_one_le_left hσ_nn h1_le_C
  · by_cases hhigh : (edgeCount G : ℝ) - μ ≤ 1 / 2
    · refine ⟨edgeCount G, Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr le_rfl, ?_⟩⟩
      have hrem_nn : 0 ≤ (edgeCount G : ℝ) - μ := sub_nonneg.mpr hμ_le
      rw [abs_of_nonneg hrem_nn]
      have hrem_eq : (edgeCount G : ℝ) - μ = (edgeCount G : ℝ) * (1 - (p : ℝ)) := by
        dsimp only [μ]; ring
      have hsq_le : ((edgeCount G : ℝ) - μ) ^ 2 ≤
          (edgeCount G : ℝ) * (p : ℝ) * (1 - (p : ℝ)) := by
        by_cases hN0_eq : edgeCount G = 0
        · simp [μ, hN0_eq]
        · have hN1 : (1 : ℝ) ≤ (edgeCount G : ℝ) :=
            Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hN0_eq)
          have hq_half : 1 - (p : ℝ) ≤ 1 / 2 := by nlinarith
          calc ((edgeCount G : ℝ) - μ) ^ 2
              = ((edgeCount G : ℝ) - μ) * ((edgeCount G : ℝ) - μ) := sq _
            _ ≤ ((edgeCount G : ℝ) - μ) * (1 / 2) := mul_le_mul_of_nonneg_left hhigh hrem_nn
            _ ≤ ((edgeCount G : ℝ) - μ) * (p : ℝ) := mul_le_mul_of_nonneg_left (by linarith) hrem_nn
            _ = (edgeCount G : ℝ) * (p : ℝ) * (1 - (p : ℝ)) := by rw [hrem_eq]; ring
      have hle_σ : (edgeCount G : ℝ) - μ ≤ σ := by
        rw [← Real.sqrt_sq hrem_nn]
        exact Real.sqrt_le_sqrt hsq_le
      calc (edgeCount G : ℝ) - μ ≤ σ := hle_σ
        _ ≤ C * σ := le_mul_of_one_le_left hσ_nn h1_le_C
    · push Not at hlow hhigh
      let k₀ := ⌊μ⌋₊
      have hk₀_le_μ : (k₀ : ℝ) ≤ μ := Nat.floor_le hμ_nn
      have hk₀_le_G : k₀ ≤ edgeCount G := Nat.cast_le.mp (hk₀_le_μ.trans hμ_le)
      have hdist : |(k₀ : ℝ) - μ| ≤ 1 := by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hk₀_le_μ)]
        linarith [Nat.lt_floor_add_one μ]
      have hvar_ge : (1 / 4 : ℝ) ≤ (edgeCount G : ℝ) * (p : ℝ) * (1 - (p : ℝ)) := by
        rcases le_total (p : ℝ) (1 / 2) with hp_half | hp_half
        · have hq_ge : (1 / 2 : ℝ) ≤ 1 - (p : ℝ) := by linarith
          calc (1 / 4 : ℝ) = (1 / 2 : ℝ) * (1 / 2 : ℝ) := by norm_num
            _ ≤ μ * (1 - (p : ℝ)) := mul_le_mul hlow.le hq_ge (by norm_num) hμ_nn
            _ = (edgeCount G : ℝ) * (p : ℝ) * (1 - (p : ℝ)) := rfl
        · have hrem_eq : (edgeCount G : ℝ) * (1 - (p : ℝ)) = (edgeCount G : ℝ) - μ := by
            dsimp only [μ]; ring
          calc (1 / 4 : ℝ) = (1 / 2 : ℝ) * (1 / 2 : ℝ) := by norm_num
            _ ≤ (p : ℝ) * ((edgeCount G : ℝ) - μ) := mul_le_mul hp_half hhigh.le (by norm_num) hp0
            _ = (edgeCount G : ℝ) * (p : ℝ) * (1 - (p : ℝ)) := by rw [← hrem_eq]; ring
      have hσ_ge : (1 / 2 : ℝ) ≤ σ := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        exact Real.sqrt_le_sqrt (by linarith)
      have h1_le_Cσ : 1 ≤ C * σ := by nlinarith
      exact ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr hk₀_le_G, hdist.trans h1_le_Cσ⟩⟩

/-- **Proposition 2.2 (`G_m → G_p` diverging-window transfer)**: If `c_n → ∞` and for every
sequence `m_n` in the Chebyshev window `|m_n - e(G_n) p_n| ≤ c_n √(e(G_n) p_n (1 - p_n))` we have
`G_{m_n} ∈ Q_n` whp, then `G_{p_n} ∈ Q_n` whp. -/
theorem whp_binomial_of_whp_uniform_window {V : ℕ → Type*} [∀ n, Fintype (V n)]
    (G : ∀ n, SimpleGraph (V n)) (p : ℕ → unitInterval)
    (Q : ∀ n, SimpleGraph (V n) → Prop) (c : ℕ → ℝ) (hc : Tendsto c atTop atTop)
    (hwin : ∀ m : ℕ → ℕ,
      (∀ᶠ n in atTop, m n ≤ edgeCount (G n) ∧
        |(m n : ℝ) - (edgeCount (G n) : ℝ) * (p n : ℝ)| ≤
          c n * Real.sqrt ((edgeCount (G n) : ℝ) * (p n : ℝ) * (1 - (p n : ℝ)))) →
      Whp (fun n ↦ subgraphUniform (G n) (m n)) (fun n ↦ {H : SimpleGraph (V n) | Q n H})) :
    Whp (fun n ↦ subgraphBinomial (G n) (p n)) (fun n ↦ {H : SimpleGraph (V n) | Q n H}) := by
  classical
  let μ : ℕ → ℝ := fun n ↦ (edgeCount (G n) : ℝ) * (p n : ℝ)
  let σ : ℕ → ℝ := fun n ↦ Real.sqrt ((edgeCount (G n) : ℝ) * (p n : ℝ) * (1 - (p n : ℝ)))
  let W : ∀ n, Finset ℕ := fun n ↦
    (Finset.Iic (edgeCount (G n))).filter fun k ↦ |(k : ℝ) - μ n| ≤ c n * σ n
  let mStar : ℕ → ℕ := fun n ↦
    if hW : (W n).Nonempty then
      (Finset.exists_max_image (W n)
        (fun k ↦ (subgraphUniform (G n) k).real {H | ¬ Q n H}) hW).choose
    else 0
  have hmStar_prop : ∀ᶠ n in atTop, mStar n ≤ edgeCount (G n) ∧
      |(mStar n : ℝ) - μ n| ≤ c n * σ n ∧
      ∀ k ∈ W n, (subgraphUniform (G n) k).real {H | ¬ Q n H} ≤
        (subgraphUniform (G n) (mStar n)).real {H | ¬ Q n H} := by
    filter_upwards [hc.eventually (eventually_ge_atTop (2 : ℝ))] with n hcn
    have hW_ne : (W n).Nonempty := chebyshev_window_nonempty (G n) (p n) hcn
    have hspec := (Finset.exists_max_image (W n)
      (fun k ↦ (subgraphUniform (G n) k).real {H | ¬ Q n H}) hW_ne).choose_spec
    have hm_eq : mStar n = (Finset.exists_max_image (W n)
        (fun k ↦ (subgraphUniform (G n) k).real {H | ¬ Q n H}) hW_ne).choose := by
      simp only [mStar, hW_ne, ↓reduceDIte]
    rw [hm_eq]
    exact ⟨Finset.mem_Iic.mp (Finset.mem_filter.mp hspec.1).1,
      (Finset.mem_filter.mp hspec.1).2, hspec.2⟩
  have hmStar_whp : Whp (fun n ↦ subgraphUniform (G n) (mStar n))
      (fun n ↦ {H : SimpleGraph (V n) | Q n H}) :=
    hwin mStar (hmStar_prop.mono fun _ h ↦ ⟨h.1, h.2.1⟩)
  have hmStar_notQ : Tendsto
      (fun n ↦ (subgraphUniform (G n) (mStar n)).real {H : SimpleGraph (V n) | ¬ Q n H})
      atTop (nhds 0) := by
    have hev : ∀ᶠ n in atTop,
        (subgraphUniform (G n) (mStar n)).real {H : SimpleGraph (V n) | ¬ Q n H} =
          1 - (subgraphUniform (G n) (mStar n)).real {H : SimpleGraph (V n) | Q n H} := by
      filter_upwards [hmStar_prop] with n hn
      have _ := isProbabilityMeasure_subgraphUniform hn.1
      have : Countable (V n) := inferInstance
      have hcompl : {H : SimpleGraph (V n) | ¬ Q n H} =
          {H : SimpleGraph (V n) | Q n H}ᶜ := rfl
      rw [hcompl, probReal_compl_eq_one_sub (Set.toFinite _).measurableSet]
    have h1 : Tendsto
        (fun n ↦ 1 - (subgraphUniform (G n) (mStar n)).real {H : SimpleGraph (V n) | Q n H})
        atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hmStar_whp
    exact h1.congr' (hev.mono fun _ h ↦ h.symm)
  have hbin_notQ : Tendsto
      (fun n ↦ (subgraphBinomial (G n) (p n)).real {H : SimpleGraph (V n) | ¬ Q n H})
      atTop (nhds 0) := by
    have hinv_c : Tendsto (fun n ↦ 1 / (c n) ^ 2) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hc)
    have hupper : Tendsto
        (fun n ↦ 1 / (c n) ^ 2 +
          (subgraphUniform (G n) (mStar n)).real {H : SimpleGraph (V n) | ¬ Q n H})
        atTop (nhds 0) := by
      simpa using hinv_c.add hmStar_notQ
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [hc.eventually (eventually_gt_atTop (0 : ℝ)), hmStar_prop] with n hcn hn
    exact binomial_not_mem_le_chebyshev_window (G n) (p n) hcn measureReal_nonneg (Q n)
      (fun k hkG hwin_k ↦ hn.2.2 k (Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr hkG, hwin_k⟩))
  have hev_bin : ∀ᶠ n in atTop,
      (subgraphBinomial (G n) (p n)).real {H : SimpleGraph (V n) | Q n H} =
        1 - (subgraphBinomial (G n) (p n)).real {H : SimpleGraph (V n) | ¬ Q n H} := by
    refine Eventually.of_forall fun n ↦ ?_
    have _ := isProbabilityMeasure_subgraphBinomial (G n) (p n)
    have : Countable (V n) := inferInstance
    have hcompl : {H : SimpleGraph (V n) | Q n H} =
        {H : SimpleGraph (V n) | ¬ Q n H}ᶜ := by ext H; simp
    rw [hcompl, probReal_compl_eq_one_sub (Set.toFinite _).measurableSet]
  have h1 : Tendsto
      (fun n ↦ 1 - (subgraphBinomial (G n) (p n)).real {H : SimpleGraph (V n) | ¬ Q n H})
      atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hbin_notQ
  exact h1.congr' (hev_bin.mono fun _ h ↦ h.symm)

/-- **Proposition 2.2 (exact `O(√(e(G) p (1 - p)))` form)**:
If for every constant `C > 0` and every sequence `m_n ≤ e(G_n)` with
`|m_n - e(G_n) p_n| ≤ C √(e(G_n) p_n (1 - p_n))` eventually we have `G_{m_n} ∈ Q_n` whp, then
`G_{p_n} ∈ Q_n` whp. -/
theorem whp_binomial_of_whp_uniform_O {V : ℕ → Type*} [∀ n, Fintype (V n)]
    (G : ∀ n, SimpleGraph (V n)) (p : ℕ → unitInterval)
    (Q : ∀ n, SimpleGraph (V n) → Prop)
    (hwin : ∀ C : ℝ, 0 < C → ∀ m : ℕ → ℕ,
      (∀ᶠ n in atTop, m n ≤ edgeCount (G n) ∧
        |(m n : ℝ) - (edgeCount (G n) : ℝ) * (p n : ℝ)| ≤
          C * Real.sqrt ((edgeCount (G n) : ℝ) * (p n : ℝ) * (1 - (p n : ℝ)))) →
      Whp (fun n ↦ subgraphUniform (G n) (m n)) (fun n ↦ {H : SimpleGraph (V n) | Q n H})) :
    Whp (fun n ↦ subgraphBinomial (G n) (p n)) (fun n ↦ {H : SimpleGraph (V n) | Q n H}) := by
  classical
  rw [whp_def, Metric.tendsto_atTop]
  intro ε hε
  let C : ℝ := max 2 (Real.sqrt (2 / ε) + 1)
  have hC_ge2 : 2 ≤ C := le_max_left _ _
  have hC_pos : 0 < C := by linarith
  have hC_inv : 1 / C ^ 2 < ε / 2 := by
    have hs : Real.sqrt (2 / ε) < C :=
      lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
    have hsq : 2 / ε < C ^ 2 := by
      have h1 := pow_lt_pow_left₀ hs (Real.sqrt_nonneg _) (by decide : 2 ≠ 0)
      rwa [Real.sq_sqrt (by positivity)] at h1
    rw [div_lt_div_iff₀ (sq_pos_of_pos hC_pos) (by norm_num)]
    have h2 : 2 < C ^ 2 * ε := (div_lt_iff₀ hε).mp hsq
    linarith
  let μ : ℕ → ℝ := fun n ↦ (edgeCount (G n) : ℝ) * (p n : ℝ)
  let σ : ℕ → ℝ := fun n ↦ Real.sqrt ((edgeCount (G n) : ℝ) * (p n : ℝ) * (1 - (p n : ℝ)))
  let W : ∀ n, Finset ℕ := fun n ↦
    (Finset.Iic (edgeCount (G n))).filter fun k ↦ |(k : ℝ) - μ n| ≤ C * σ n
  let mStar : ℕ → ℕ := fun n ↦
    let hW := chebyshev_window_nonempty (G n) (p n) hC_ge2
    (Finset.exists_max_image (W n)
      (fun k ↦ (subgraphUniform (G n) k).real {H | ¬ Q n H}) hW).choose
  have hmStar_prop : ∀ n, mStar n ≤ edgeCount (G n) ∧
      |(mStar n : ℝ) - μ n| ≤ C * σ n ∧
      ∀ k ∈ W n, (subgraphUniform (G n) k).real {H | ¬ Q n H} ≤
        (subgraphUniform (G n) (mStar n)).real {H | ¬ Q n H} := fun n ↦ by
    have hW := chebyshev_window_nonempty (G n) (p n) hC_ge2
    have hspec := (Finset.exists_max_image (W n)
      (fun k ↦ (subgraphUniform (G n) k).real {H | ¬ Q n H}) hW).choose_spec
    exact ⟨Finset.mem_Iic.mp (Finset.mem_filter.mp hspec.1).1,
      (Finset.mem_filter.mp hspec.1).2, hspec.2⟩
  have hmStar_whp : Whp (fun n ↦ subgraphUniform (G n) (mStar n))
      (fun n ↦ {H : SimpleGraph (V n) | Q n H}) :=
    hwin C hC_pos mStar (Eventually.of_forall fun n ↦ ⟨(hmStar_prop n).1, (hmStar_prop n).2.1⟩)
  have hmStar_notQ : Tendsto
      (fun n ↦ (subgraphUniform (G n) (mStar n)).real {H : SimpleGraph (V n) | ¬ Q n H})
      atTop (nhds 0) := by
    have hev : ∀ n,
        (subgraphUniform (G n) (mStar n)).real {H : SimpleGraph (V n) | ¬ Q n H} =
          1 - (subgraphUniform (G n) (mStar n)).real {H : SimpleGraph (V n) | Q n H} := fun n ↦ by
      have _ := isProbabilityMeasure_subgraphUniform (hmStar_prop n).1
      have : Countable (V n) := inferInstance
      have hcompl : {H : SimpleGraph (V n) | ¬ Q n H} =
          {H : SimpleGraph (V n) | Q n H}ᶜ := rfl
      rw [hcompl, probReal_compl_eq_one_sub (Set.toFinite _).measurableSet]
    have h1 : Tendsto
        (fun n ↦ 1 - (subgraphUniform (G n) (mStar n)).real {H : SimpleGraph (V n) | Q n H})
        atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hmStar_whp
    exact h1.congr fun n ↦ (hev n).symm
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hmStar_notQ.eventually (gt_mem_nhds (half_pos hε)))
  refine ⟨N, fun n hn ↦ ?_⟩
  have _ := isProbabilityMeasure_subgraphBinomial (G n) (p n)
  have : Countable (V n) := inferInstance
  have hcompl : (subgraphBinomial (G n) (p n)).real {H : SimpleGraph (V n) | Q n H} =
      1 - (subgraphBinomial (G n) (p n)).real {H : SimpleGraph (V n) | ¬ Q n H} := by
    have heq : {H : SimpleGraph (V n) | Q n H} = {H : SimpleGraph (V n) | ¬ Q n H}ᶜ := by
      ext H; simp
    rw [heq, probReal_compl_eq_one_sub (Set.toFinite _).measurableSet]
  have hcheb := binomial_not_mem_le_chebyshev_window (G n) (p n) hC_pos measureReal_nonneg (Q n)
    (fun k hkG hwin_k ↦
      (hmStar_prop n).2.2 k (Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr hkG, hwin_k⟩))
  have hnotQ_lt : (subgraphBinomial (G n) (p n)).real {H : SimpleGraph (V n) | ¬ Q n H} < ε :=
    (lt_of_le_of_lt hcheb (add_lt_add hC_inv (hN n hn))).trans_eq (add_halves ε)
  have hnotQ_nn : 0 ≤ (subgraphBinomial (G n) (p n)).real {H : SimpleGraph (V n) | ¬ Q n H} :=
    measureReal_nonneg
  rw [Real.dist_eq, hcompl, show (1 - (subgraphBinomial (G n) (p n)).real
      {H : SimpleGraph (V n) | ¬ Q n H}) - 1 =
      -(subgraphBinomial (G n) (p n)).real {H : SimpleGraph (V n) | ¬ Q n H} by ring,
    abs_neg, abs_of_nonneg hnotQ_nn]
  exact hnotQ_lt

end ChebyshevTransfer

end Papers.arxiv_2606_11992

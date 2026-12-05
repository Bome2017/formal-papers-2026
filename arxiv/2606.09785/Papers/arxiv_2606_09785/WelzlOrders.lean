module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean Cardinal, Rose McCarty, Yelena
   Yuditsky, "Biclique decompositions from Welzl orders", arXiv:2606.09785,
   https://arxiv.org/abs/2606.09785. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_09785.ContiguityDecomp
public import Papers.arxiv_2606_09785.TreeOrder

import CslibFrontier.MachineLearning.PACLearning.HausslerPacking
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Welzl Orders and Existential Biclique Decomposition Bounds

Unconditional formalization under standard Lean axioms of Section 2.2 (`main.tex:377-399`) and
the existential biclique decomposition bounds (`main.tex:195-202, 213-220, 250`) of
Jean Cardinal, Rose McCarty, and Yelena Yuditsky,
*Biclique decompositions from Welzl orders* (`arXiv:2606.09785`):

- **Weighted Haussler packing for polynomial neighborhood complexity**
  (`weighted_haussler_packing_of_poly`), proved directly from
  `Cslib.MachineLearning.PACLearning.mul_sub_expect_card_image_le` (`CslibFrontier`) via
  coordinate duplication.
- **Weight-doubling spanning tree construction** (`exists_lowCrossing_spanningTree_of_poly`):
  constructs a spanning tree `T` with per-vertex crossing number
  `O(n^{1 - 1/d})` (for `d > 1`) and `O(log n)` (for `d = 1`).
- **Theorem `thm:VCalt`** (`contiguity_le_of_polyNeighborhoodComplexity`, `main.tex:384-388`):
  for `c > 0` and `d > 1`, `η_G(m) ≤ c m^d` implies `contiguity G ≤ c' * n^{1 - 1/d}`.
- **Theorem `thm:widthcont`** (`contiguity_le_of_linearNeighborhoodComplexity`, `main.tex:393-396`):
  for `c > 0`, `η_G(m) ≤ c m` implies `contiguity G ≤ c' * log n`.
- **Existential biclique decomposition corollaries**:
  - `exists_bicliqueDecomp_of_polyNeighborhoodComplexity` (`O(n^{2 - 1/d} log n)`),
  - `exists_bicliqueDecomp_of_linearNeighborhoodComplexity` (`O(n log² n)`),
  - `exists_bicliqueDecomp_of_almostLinearNeighborhoodComplexity` (`m^{1 + o(1)} → n^{1 + o(1)}`),
  - `exists_bicliqueDecomp_of_polylogContiguity` (`O(log² n)` contiguity → `O(n log³ n)` size,
    `main.tex:250`).
-/

public section

namespace Papers.arxiv_2606_09785

open Finset Cslib.MachineLearning.PACLearning

/-! ### 1. Shattering Bound and Weighted Haussler Packing -/

section WeightedPacking

variable {V : Type*}

private lemma exists_shattered_bound_nat (c d : ℝ) (hc : 0 < c) :
    ∃ d₀ : ℕ, 1 ≤ d₀ ∧ ∀ k : ℕ, d₀ < k → c * (k : ℝ) ^ d < (2 : ℝ) ^ k := by
  let D : ℕ := Nat.ceil d
  have hdD : d ≤ (D : ℝ) := Nat.le_ceil d
  have htend := tendsto_pow_const_div_const_pow_of_one_lt D (by norm_num : (1 : ℝ) < 2)
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨N, hN⟩ := htend (1 / c) (by positivity)
  refine ⟨max N 1, le_max_right _ _, fun k hk ↦ ?_⟩
  have hkN : N ≤ k := le_of_lt (lt_of_le_of_lt (le_max_left N 1) hk)
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (lt_of_le_of_lt (le_max_right N 1) hk).le
  have hdist := hN k hkN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
  have hpow : (k : ℝ) ^ d ≤ (k : ℝ) ^ D := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hk1 hdD
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hlt : c * (k : ℝ) ^ D < (2 : ℝ) ^ k := by
    rw [div_lt_iff₀ h2pos] at hdist
    have hmul := mul_lt_mul_of_pos_left hdist hc
    have hc_ne : c ≠ 0 := hc.ne'
    field_simp at hmul
    linarith
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hpow hc.le) hlt

private lemma setShatters_nbhd_card_le [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {c d : ℝ} (hpoly : HasPolyNeighborhoodComplexity G c d)
    {d₀ : ℕ} (hd₀ : ∀ k : ℕ, d₀ < k → c * (k : ℝ) ^ d < (2 : ℝ) ^ k)
    (W : Finset V) (hW : SetShatters (Set.range fun u : V ↦ fun v : V ↦ decide (G.Adj u v)) ↑W) :
    W.card ≤ d₀ := by
  by_contra hgt
  push Not at hgt
  have hW_pos : 1 ≤ W.card := by omega
  have hW_le : W.card ≤ Fintype.card V := by
    simpa using Finset.card_le_univ W
  -- Every subset `T ⊆ W` appears in `openNeighborhoodTrace G W`.
  have hpow_sub : W.powerset ⊆ openNeighborhoodTrace G W := by
    intro T hT
    rw [Finset.mem_powerset] at hT
    obtain ⟨f, ⟨u, rfl⟩, hfT⟩ := hW (T : Set V) (Finset.coe_subset.mpr hT)
    refine (mem_openNeighborhoodTrace G W T).mpr ⟨u, fun v ↦ ?_⟩
    have hv := Set.ext_iff.mp hfT v
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, decide_eq_true_eq,
      Finset.mem_coe] at hv
    exact ⟨fun hvT ↦ ⟨(hv.mpr hvT).2, (hv.mpr hvT).1⟩, fun ⟨hvW, hadj⟩ ↦ hv.mp ⟨hadj, hvW⟩⟩
  have h2le : 2 ^ W.card ≤ openNeighborhoodComplexity G W.card := by
    calc 2 ^ W.card = W.powerset.card := (Finset.card_powerset W).symm
      _ ≤ (openNeighborhoodTrace G W).card := Finset.card_le_card hpow_sub
      _ = openNeighborhoodComplexityOn G W :=
          (openNeighborhoodComplexityOn_eq_card_trace G W).symm
      _ ≤ openNeighborhoodComplexity G W.card := openNeighborhoodComplexityOn_le G W
  have h2leR : (2 : ℝ) ^ W.card ≤ (openNeighborhoodComplexity G W.card : ℝ) := by
    exact_mod_cast h2le
  have hpolyW := (hasPolyNeighborhoodComplexity_iff G c d).mp hpoly W.card hW_pos hW_le
  have hlt := hd₀ W.card hgt
  linarith

/-- **Weighted Haussler packing for polynomial neighborhood complexity**:
for any `c > 0` and `d ≥ 1`, there exists `C₁ > 0` depending only on `(c, d)` such that for every
finite graph `G` with `η_G(m) ≤ c m^d`, every positive integer vertex weighting `w : V → ℕ` with
total weight `W = ∑ v, w v`, and every subset `X ⊆ V` of size `k ≥ 2`, there exist distinct
vertices `x, y ∈ X` whose `w`-weighted neighborhood Hamming distance is at most
`C₁ * W * k ^ (-1 / d)`. -/
theorem weighted_haussler_packing_of_poly {c d : ℝ} (hc : 0 < c) (hd : 1 ≤ d) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj], HasPolyNeighborhoodComplexity G c d →
      ∀ (w : V → ℕ), (∀ v : V, 1 ≤ w v) →
      ∀ (X : Finset V), 2 ≤ X.card →
        ∃ x ∈ X, ∃ y ∈ X, x ≠ y ∧
          ((∑ v : V, if G.Adj x v ↔ ¬ G.Adj y v then w v else 0 : ℕ) : ℝ) ≤
            C₁ * ((∑ v : V, w v : ℕ) : ℝ) * (X.card : ℝ) ^ (-1 / d) := by
  obtain ⟨d₀, hd₀_pos, hd₀⟩ := exists_shattered_bound_nat c d hc
  let C₁ : ℝ := (4 * c + 1) ^ (1 / d) * (4 * (d₀ : ℝ) + 1)
  have hC₁_pos : 0 < C₁ := by positivity
  refine ⟨C₁, hC₁_pos, fun {V} _ _ G _ hpoly w hw X hX ↦ ?_⟩
  classical
  have hd_pos : 0 < d := lt_of_lt_of_le zero_lt_one hd
  -- Case 1: two distinct vertices in `X` share the exact same open neighborhood.
  let nbhd : V → (V → Bool) := fun u v ↦ decide (G.Adj u v)
  by_cases hinj : Set.InjOn nbhd X
  · -- Case 2: all `x ∈ X` have pairwise distinct neighborhood vectors.
    let W : ℕ := ∑ v : V, w v
    have hXne : X.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x₀, hx₀⟩ := hXne
    have hW_pos : 0 < W := by
      have h1 : w x₀ ≤ W := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ x₀)
      have := hw x₀
      omega
    have hWR_pos : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hW_pos
    let ε : ℝ := C₁ * (X.card : ℝ) ^ (-1 / d)
    have hε_pos : 0 < ε := by
      have hX_pos : (0 : ℝ) < (X.card : ℝ) := by exact_mod_cast (by omega : 0 < X.card)
      positivity
    -- If `1 ≤ ε`, any two distinct `x, y ∈ X` satisfy `weightedDist ≤ W ≤ ε * W`!
    by_cases hε1 : 1 ≤ ε
    · obtain ⟨x, hx, y, hy, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < X.card)
      refine ⟨x, hx, y, hy, hne, ?_⟩
      have hleW : (∑ v : V, if G.Adj x v ↔ ¬ G.Adj y v then w v else 0) ≤ W :=
        Finset.sum_le_sum fun v _ ↦ by split_ifs <;> omega
      have hleWR : ((∑ v : V, if G.Adj x v ↔ ¬ G.Adj y v then w v else 0 : ℕ) : ℝ) ≤ (W : ℝ) := by
        exact_mod_cast hleW
      have hmul : (W : ℝ) ≤ C₁ * (W : ℝ) * (X.card : ℝ) ^ (-1 / d) := by
        have h1 : (W : ℝ) ≤ ε * (W : ℝ) := by nlinarith
        have h2 : ε * (W : ℝ) = C₁ * (W : ℝ) * (X.card : ℝ) ^ (-1 / d) := by simp only [ε]; ring
        linarith
      exact hleWR.trans hmul
    · push Not at hε1
      -- Suppose for contradiction that every distinct pair in `X` has weighted distance `> ε * W`.
      by_contra hcontra
      push Not at hcontra
      -- Coordinate duplication: `Σ v : V, Fin (w v)` has cardinality `W`.
      have hcard_sig : Fintype.card (Σ v : V, Fin (w v)) = W := by
        simp [W, Fintype.card_sigma]
      let eW : Fin W ≃ Σ v : V, Fin (w v) :=
        (finCongr hcard_sig.symm).trans (Fintype.equivFin (Σ v : V, Fin (w v))).symm
      let dup : Fin W → V := fun i ↦ (eW i).1
      have hdup_surj : Function.Surjective dup := fun v ↦
        ⟨eW.symm ⟨v, ⟨0, hw v⟩⟩, by simp [dup]⟩
      have hham_eq : ∀ x y : V,
          hammingDist (nbhd x ∘ dup) (nbhd y ∘ dup) =
            ∑ v : V, if G.Adj x v ↔ ¬ G.Adj y v then w v else 0 := by
        intro x y
        rw [hammingDist, Finset.card_filter]
        rw [Fintype.sum_equiv eW _ (fun p : Σ v : V, Fin (w v) ↦
          if nbhd x p.1 ≠ nbhd y p.1 then 1 else 0) (fun i ↦ by simp [dup])]
        rw [Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        have hiff : nbhd x v ≠ nbhd y v ↔ (G.Adj x v ↔ ¬ G.Adj y v) := by
          simp only [nbhd, ne_eq, decide_eq_decide]; tauto
        by_cases h : G.Adj x v ↔ ¬ G.Adj y v
        · have h' : nbhd x v ≠ nbhd y v := hiff.mpr h
          simp [h, h']
        · have h' : ¬ nbhd x v ≠ nbhd y v := mt hiff.mp h
          simp [h, h']
      let P : Finset (Fin W → Bool) := X.image (fun x ↦ nbhd x ∘ dup)
      have hP_card : P.card = X.card := by
        refine Finset.card_image_of_injOn fun x hx y hy hEq ↦ hinj hx hy ?_
        funext v
        obtain ⟨i, rfl⟩ := hdup_surj v
        exact congrFun hEq i
      have hP_sep : ∀ u ∈ P, ∀ v ∈ P, u ≠ v → ε * (W : ℝ) ≤ (hammingDist u v : ℝ) := by
        intro u hu v hv huv
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
        have hxy : x ≠ y := fun hEq ↦ huv (hEq ▸ rfl)
        rw [hham_eq x y]
        have hgt := hcontra x hx y hy hxy
        have : ε * (W : ℝ) = C₁ * (W : ℝ) * (X.card : ℝ) ^ (-1 / d) := by
          simp only [ε]; ring
        linarith
      have hP_sh : ∀ S : Finset (Fin W),
          SetShatters (P : Set (Fin W → Bool)) ↑S → S.card ≤ d₀ := by
        intro S hS
        have hsub : (P : Set (Fin W → Bool)) ⊆
            (fun g : V → Bool ↦ g ∘ dup) '' Set.range nbhd := by
          intro f hf
          rw [Finset.mem_coe] at hf
          obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hf
          exact ⟨nbhd x, ⟨x, rfl⟩, rfl⟩
        exact (hS.superset hsub).card_le_of_comp (fun T hT ↦
          setShatters_nbhd_card_le G hpoly hd₀ T hT)
      -- Apply Haussler's random-projection fiber gap with `r = ⌊4 * d₀ / ε⌋₊ + 1`.
      let r : ℕ := Nat.floor (4 * (d₀ : ℝ) / ε) + 1
      have hr_pos : 1 ≤ r := Nat.le_add_left 1 _
      have hr_gt : 4 * (d₀ : ℝ) / ε < (r : ℝ) := by
        simpa [r] using Nat.lt_floor_add_one (4 * (d₀ : ℝ) / ε)
      have hr_le : (r : ℝ) ≤ (4 * (d₀ : ℝ) + 1) / ε := by
        have hfl : (Nat.floor (4 * (d₀ : ℝ) / ε) : ℝ) ≤ 4 * (d₀ : ℝ) / ε :=
          Nat.floor_le (by positivity)
        have h1 : (1 : ℝ) ≤ 1 / ε := by rw [le_div_iff₀ hε_pos]; linarith
        have hcast : (r : ℝ) = (Nat.floor (4 * (d₀ : ℝ) / ε) : ℝ) + 1 := by simp [r]
        rw [hcast, add_div]
        linarith
      have hgap := mul_sub_expect_card_image_le hW_pos hP_sh hP_sep r
      -- Bound every `r`-projection uniformly by `c * r ^ d`.
      have hproj_le : ∀ s : Fin r → Fin W,
          ((P.image (fun u ↦ u ∘ s)).card : ℝ) ≤ c * (r : ℝ) ^ d := by
        intro s
        let C : Finset V := Finset.univ.image (fun j : Fin r ↦ dup (s j))
        have hC_pos : 1 ≤ C.card := Finset.card_pos.mpr
          ⟨dup (s ⟨0, hr_pos⟩), Finset.mem_image.mpr ⟨⟨0, hr_pos⟩, Finset.mem_univ _, rfl⟩⟩
        have hC_le_r : C.card ≤ r := by
          calc C.card ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_image_le
            _ = r := by simp
        have hC_le_V : C.card ≤ Fintype.card V := by simpa using Finset.card_le_univ C
        have hcard_le : (P.image (fun u ↦ u ∘ s)).card ≤ openNeighborhoodComplexityOn G C := by
          rw [openNeighborhoodComplexityOn_eq_card_trace]
          refine Finset.card_le_card_of_injOn
            (fun f : Fin r → Bool ↦ C.filter fun v : V ↦ ∃ j : Fin r, dup (s j) = v ∧ f j = true)
            ?_ ?_
          · intro f hf
            rw [Finset.mem_coe] at hf ⊢
            obtain ⟨u, huP, rfl⟩ := Finset.mem_image.mp hf
            obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp huP
            refine (mem_openNeighborhoodTrace G C _).mpr ⟨x, fun v ↦ ?_⟩
            simp only [Finset.mem_filter, Function.comp_apply, nbhd, decide_eq_true_eq]
            constructor
            · rintro ⟨hvC, j, rfl, hadj⟩
              exact ⟨hvC, hadj⟩
            · rintro ⟨hvC, hadj⟩
              obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hvC
              exact ⟨hvC, j, rfl, hadj⟩
          · intro f₁ hf₁ f₂ hf₂ hEq
            rw [Finset.mem_coe] at hf₁ hf₂
            obtain ⟨u₁, hu₁P, rfl⟩ := Finset.mem_image.mp hf₁
            obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp hu₁P
            obtain ⟨u₂, hu₂P, rfl⟩ := Finset.mem_image.mp hf₂
            obtain ⟨x₂, _, rfl⟩ := Finset.mem_image.mp hu₂P
            funext j
            have hvC : dup (s j) ∈ C := Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
            have hmem := Finset.ext_iff.mp hEq (dup (s j))
            simp only [Finset.mem_filter, hvC, true_and, Function.comp_apply, nbhd,
              decide_eq_true_eq] at hmem
            have h1 : (∃ k : Fin r, dup (s k) = dup (s j) ∧ G.Adj x₁ (dup (s k))) ↔
                G.Adj x₁ (dup (s j)) :=
              ⟨fun ⟨k, hk, ha⟩ ↦ hk ▸ ha, fun ha ↦ ⟨j, rfl, ha⟩⟩
            have h2 : (∃ k : Fin r, dup (s k) = dup (s j) ∧ G.Adj x₂ (dup (s k))) ↔
                G.Adj x₂ (dup (s j)) :=
              ⟨fun ⟨k, hk, ha⟩ ↦ hk ▸ ha, fun ha ↦ ⟨j, rfl, ha⟩⟩
            rw [h1, h2] at hmem
            simp only [Function.comp_apply, nbhd, hmem]
        have hle1 : ((P.image (fun u ↦ u ∘ s)).card : ℝ) ≤
            (openNeighborhoodComplexity G C.card : ℝ) := by
          exact_mod_cast hcard_le.trans (openNeighborhoodComplexityOn_le G C)
        have hle2 := (hasPolyNeighborhoodComplexity_iff G c d).mp hpoly C.card hC_pos hC_le_V
        have hle3 : c * (C.card : ℝ) ^ d ≤ c * (r : ℝ) ^ d :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hC_le_r) hd_pos.le) hc.le
        exact hle1.trans (hle2.trans hle3)
      have hexp_le :
          ((∑ s : Fin r → Fin W, ((P.image (fun u ↦ u ∘ s)).card : ℝ)) / (W : ℝ) ^ r) ≤
            c * (r : ℝ) ^ d := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < (W : ℝ) ^ r)]
        calc ∑ s : Fin r → Fin W, ((P.image (fun u ↦ u ∘ s)).card : ℝ)
            ≤ ∑ _s : Fin r → Fin W, c * (r : ℝ) ^ d := Finset.sum_le_sum fun s _ ↦ hproj_le s
          _ = c * (r : ℝ) ^ d * (W : ℝ) ^ r := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
                Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, mul_comm]
      have hfactor_pos : 0 < ((r : ℝ) + 1) * ε := by positivity
      have hlhs_ge : (((r : ℝ) + 1) * ε / 2) * (P.card : ℝ) ≤
          (((r : ℝ) + 1) * ε - 2 * (d₀ : ℝ)) * (P.card : ℝ) := by
        refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
        have hmul : 4 * (d₀ : ℝ) < (r : ℝ) * ε := by rwa [div_lt_iff₀ hε_pos] at hr_gt
        linarith
      have hP_le : (P.card : ℝ) ≤ 2 * c * (r : ℝ) ^ d := by
        have h1 : (((r : ℝ) + 1) * ε / 2) * (P.card : ℝ) ≤
            ((r : ℝ) + 1) * ε * (c * (r : ℝ) ^ d) :=
          hlhs_ge.trans (hgap.trans (mul_le_mul_of_nonneg_left hexp_le hfactor_pos.le))
        nlinarith
      -- Substitute `r ≤ (4 d₀ + 1) / ε` and `ε = C₁ * k ^ (-1 / d)` to get a contradiction!
      have hpow_r : (r : ℝ) ^ d ≤ ((4 * (d₀ : ℝ) + 1) / ε) ^ d :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hr_le hd_pos.le
      have hX_pos : (0 : ℝ) < (X.card : ℝ) := by exact_mod_cast (by omega : 0 < X.card)
      have hε_pow : ε ^ d = (4 * c + 1) * (4 * (d₀ : ℝ) + 1) ^ d / (X.card : ℝ) := by
        have hC1_pow : C₁ ^ d = (4 * c + 1) * (4 * (d₀ : ℝ) + 1) ^ d := by
          simp only [C₁]
          rw [Real.mul_rpow (by positivity) (by positivity),
            ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 4 * c + 1), one_div_mul_cancel hd_pos.ne',
            Real.rpow_one]
        simp only [ε]
        rw [Real.mul_rpow hC₁_pos.le (by positivity), hC1_pow,
          ← Real.rpow_mul hX_pos.le, neg_div, one_div, neg_mul, inv_mul_cancel₀ hd_pos.ne',
          Real.rpow_neg_one, div_eq_mul_inv]
      have hdiv_pow : ((4 * (d₀ : ℝ) + 1) / ε) ^ d = (X.card : ℝ) / (4 * c + 1) := by
        rw [Real.div_rpow (by positivity) hε_pos.le, hε_pow]
        have h4d_pos : (0 : ℝ) < (4 * (d₀ : ℝ) + 1) ^ d := by positivity
        have h4c_pos : (0 : ℝ) < 4 * c + 1 := by positivity
        field_simp
      have hfinal : (X.card : ℝ) ≤ (2 * c / (4 * c + 1)) * (X.card : ℝ) := by
        calc (X.card : ℝ) = (P.card : ℝ) := by rw [hP_card]
          _ ≤ 2 * c * (r : ℝ) ^ d := hP_le
          _ ≤ 2 * c * ((4 * (d₀ : ℝ) + 1) / ε) ^ d :=
              mul_le_mul_of_nonneg_left hpow_r (by positivity)
          _ = 2 * c * ((X.card : ℝ) / (4 * c + 1)) := by rw [hdiv_pow]
          _ = (2 * c / (4 * c + 1)) * (X.card : ℝ) := by ring
      have h4c_pos : (0 : ℝ) < 4 * c + 1 := by positivity
      have hfrac : 2 * c / (4 * c + 1) < 1 := by
        rw [div_lt_one h4c_pos]; linarith
      nlinarith
  · -- Not injective on `X`: pick distinct `x, y ∈ X` with `nbhd x = nbhd y` (weighted dist = 0!).
    simp only [Set.InjOn, Finset.mem_coe, not_forall] at hinj
    obtain ⟨x, hx, y, hy, hEq, hne⟩ := hinj
    refine ⟨x, hx, y, hy, hne, ?_⟩
    have hzero : (∑ v : V, if G.Adj x v ↔ ¬ G.Adj y v then w v else 0) = 0 := by
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      have hv : decide (G.Adj x v) = decide (G.Adj y v) := congrFun hEq v
      have hiff : G.Adj x v ↔ G.Adj y v := by simpa using hv
      have hnot : ¬ (G.Adj x v ↔ ¬ G.Adj y v) := by tauto
      simp [hnot]
    rw [hzero, Nat.cast_zero]
    positivity

end WeightedPacking

/-! ### 2. Weight-Doubling Spanning Tree Construction -/

section WeightDoublingTree

variable {V : Type*}

private lemma walk_avoiding_edge_to_base {F : SimpleGraph V} {x y a b : V}
    (p : (F ⊔ SimpleGraph.fromEdgeSet {s(x, y)}).Walk a b)
    (hnot : s(x, y) ∉ p.edges) : F.Reachable a b := by
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons u v w huv q ih =>
    simp only [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or] at hnot
    have hFuv : F.Adj u v := by
      rcases huv with hF | hE
      · exact hF
      · exact absurd (Set.mem_singleton_iff.mp hE.1).symm hnot.1
    exact hFuv.reachable.trans (ih hnot.2)

private lemma walk_using_edge_prefix_reachable {F : SimpleGraph V} {x y a b : V}
    (p : (F ⊔ SimpleGraph.fromEdgeSet {s(x, y)}).Walk a b)
    (hmem : s(x, y) ∈ p.edges) : F.Reachable a x ∨ F.Reachable a y := by
  induction p with
  | nil => simp at hmem
  | @cons u v w huv q ih =>
    simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at hmem
    rcases hmem with hEq | hq
    · rcases Sym2.eq_iff.mp hEq.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl (SimpleGraph.Reachable.refl _)
      · exact Or.inr (SimpleGraph.Reachable.refl _)
    · by_cases hEq : s(u, v) = s(x, y)
      · rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl (SimpleGraph.Reachable.refl _)
        · exact Or.inr (SimpleGraph.Reachable.refl _)
      · have hFuv : F.Adj u v := by
          rcases huv with hF | hE
          · exact hF
          · exact absurd (Set.mem_singleton_iff.mp hE.1) hEq
        rcases ih hq with hx | hy
        · exact Or.inl (hFuv.reachable.trans hx)
        · exact Or.inr (hFuv.reachable.trans hy)

private def walkToBaseGraph {F : SimpleGraph V} {x y : V} :
    ∀ {a b : V} (p : (F ⊔ SimpleGraph.fromEdgeSet {s(x, y)}).Walk a b),
      s(x, y) ∉ p.edges → F.Walk a b
  | _, _, .nil, _ => .nil
  | _, _, .cons huv q, hnot =>
      have hnot' : s(x, y) ≠ s(_, _) ∧ s(x, y) ∉ q.edges := by
        simpa [SimpleGraph.Walk.edges_cons] using hnot
      have hFuv : F.Adj _ _ := by
        rcases huv with hF | hE
        · exact hF
        · exact absurd (Set.mem_singleton_iff.mp hE.1).symm hnot'.1
      .cons hFuv (walkToBaseGraph q hnot'.2)

private lemma walkToBaseGraph_support {F : SimpleGraph V} {x y a b : V}
    (p : (F ⊔ SimpleGraph.fromEdgeSet {s(x, y)}).Walk a b) (hnot : s(x, y) ∉ p.edges) :
    (walkToBaseGraph p hnot).support = p.support := by
  induction p with
  | nil => rfl
  | cons _ q ih => simp [walkToBaseGraph, ih]

private lemma walkToBaseGraph_edges {F : SimpleGraph V} {x y a b : V}
    (p : (F ⊔ SimpleGraph.fromEdgeSet {s(x, y)}).Walk a b) (hnot : s(x, y) ∉ p.edges) :
    (walkToBaseGraph p hnot).edges = p.edges := by
  induction p with
  | nil => rfl
  | cons _ q ih => simp [walkToBaseGraph, ih]

private lemma split_walk_at_edge {H : SimpleGraph V} {x y : V} :
    ∀ {a b : V} (p : H.Walk a b), s(x, y) ∈ p.edges →
      ∃ (u v : V) (p₁ : H.Walk a u) (_ : H.Adj u v) (p₂ : H.Walk v b),
        s(u, v) = s(x, y) ∧ p.edges = p₁.edges ++ s(u, v) :: p₂.edges
  | _, _, .nil, hmem => by simp at hmem
  | a, b, .cons (v := v) hav q, hmem => by
      simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at hmem
      rcases hmem with hEq | hq
      · exact ⟨a, v, .nil, hav, q, hEq.symm, by simp⟩
      · obtain ⟨u, w, p₁, huw, p₂, hEq, hedges⟩ := split_walk_at_edge q hq
        exact ⟨u, w, .cons hav p₁, huw, p₂, hEq, by simp [hedges]⟩

private lemma isAcyclic_sup_edge_of_not_reachable {F : SimpleGraph V} (hF : F.IsAcyclic)
    {x y : V} (hnot : ¬ F.Reachable x y) :
    (F ⊔ SimpleGraph.fromEdgeSet {s(x, y)}).IsAcyclic := by
  intro u c hc
  by_cases hmem : s(x, y) ∈ c.edges
  · obtain ⟨a, b, p₁, _, p₂, hEq, hedges⟩ := split_walk_at_edge c hmem
    have hnd : (p₁.edges ++ s(a, b) :: p₂.edges).Nodup := hedges ▸ hc.edges_nodup
    have hnot12 : s(x, y) ∉ (p₂.append p₁).edges := by
      rw [SimpleGraph.Walk.edges_append, List.mem_append]
      rw [List.nodup_append] at hnd
      have hnd2 := List.nodup_cons.mp hnd.2.1
      rintro (h2 | h1)
      · exact hnd2.1 (by rw [hEq]; exact h2)
      · exact hnd.2.2 s(x, y) h1 s(a, b) (List.mem_cons_self ..) hEq.symm
    have hreach_ba : F.Reachable b a := walk_avoiding_edge_to_base (p₂.append p₁) hnot12
    rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hnot hreach_ba.symm
    · exact hnot hreach_ba
  · let cF : F.Walk u u := walkToBaseGraph c hmem
    have hcF : cF.IsCycle := by
      refine ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
      · rw [walkToBaseGraph_edges]; exact hc.edges_nodup
      · intro hnil
        have hlen := congrArg List.length (walkToBaseGraph_edges c hmem)
        simp only [cF, hnil, SimpleGraph.Walk.edges_nil, List.length_nil] at hlen
        have := hc.ne_nil
        cases c with
        | nil => exact absurd rfl this
        | cons _ _ => simp at hlen
      · rw [walkToBaseGraph_support]; exact hc.support_nodup
    exact hF cF hcF

private lemma crossCount_sup_edge [Finite V] (G F : SimpleGraph V)
    [DecidableRel G.Adj] {x y : V} (hxy : x ≠ y) (hnot : ¬ F.Adj x y) (v : V) :
    let F' : SimpleGraph V := F ⊔ SimpleGraph.fromEdgeSet {s(x, y)}
    ({e ∈ F'.edgeSet |
      Sym2.lift ⟨fun a b ↦ G.Adj v a ↔ ¬ G.Adj v b, fun _ _ ↦ propext (by tauto)⟩ e}).ncard =
      ({e ∈ F.edgeSet |
        Sym2.lift ⟨fun a b ↦ G.Adj v a ↔ ¬ G.Adj v b, fun _ _ ↦ propext (by tauto)⟩ e}).ncard +
        if G.Adj v x ↔ ¬ G.Adj v y then 1 else 0 := by
  dsimp only
  let F' : SimpleGraph V := F ⊔ SimpleGraph.fromEdgeSet {s(x, y)}
  let P : Sym2 V → Prop := fun e ↦
    Sym2.lift ⟨fun a b ↦ G.Adj v a ↔ ¬ G.Adj v b, fun _ _ ↦ propext (by tauto)⟩ e
  have hedges : F'.edgeSet = insert s(x, y) F.edgeSet := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [F', Set.mem_insert_iff]
      change (F.Adj a b ∨ (s(a, b) = s(x, y) ∧ a ≠ b)) ↔ s(a, b) = s(x, y) ∨ F.Adj a b
      constructor
      · rintro (hF | ⟨hEq, _⟩)
        · exact Or.inr hF
        · exact Or.inl hEq
      · rintro (hEq | hF)
        · refine Or.inr ⟨hEq, fun hab ↦ ?_⟩
          rw [hab] at hEq
          rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hxy (h1.symm.trans h2)
          · exact hxy (h2.symm.trans h1)
        · exact Or.inl hF
  have hnot_mem : s(x, y) ∉ F.edgeSet := hnot
  change ({e ∈ F'.edgeSet | P e}).ncard = ({e ∈ F.edgeSet | P e}).ncard + _
  by_cases h : G.Adj v x ↔ ¬ G.Adj v y
  · have hs : P s(x, y) := h
    have hset : {e ∈ F'.edgeSet | P e} = insert s(x, y) {e ∈ F.edgeSet | P e} := by
      ext e
      simp only [hedges, Set.mem_ofPred_eq, Set.mem_insert_iff]
      constructor
      · rintro ⟨rfl | hF, hP⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hF, hP⟩
      · rintro (rfl | ⟨hF, hP⟩)
        · exact ⟨Or.inl rfl, hs⟩
        · exact ⟨Or.inr hF, hP⟩
    have hnotS : s(x, y) ∉ {e ∈ F.edgeSet | P e} := fun hm ↦ hnot_mem hm.1
    rw [hset, Set.ncard_insert_of_notMem hnotS (Set.toFinite _)]
    simp [h]
  · have hs : ¬ P s(x, y) := h
    have hset : {e ∈ F'.edgeSet | P e} = {e ∈ F.edgeSet | P e} := by
      ext e
      simp only [hedges, Set.mem_ofPred_eq, Set.mem_insert_iff]
      constructor
      · rintro ⟨rfl | hF, hP⟩
        · exact absurd hP hs
        · exact ⟨hF, hP⟩
      · rintro ⟨hF, hP⟩
        exact ⟨Or.inr hF, hP⟩
    rw [hset]
    simp [h]

/-- **Weight-doubling spanning tree lemma** (Welzl 1988; Matoušek–Welzl–Wernisch 1993):
for `c > 0`, `d ≥ 1`, there exists `C₁ > 0` depending only on `(c, d)` such that every `n`-vertex
graph `G` (`n ≥ 2`) with `η_G(m) ≤ c m^d` admits a spanning tree `T` whose per-vertex crossing
numbers `cross_T(v)` satisfy
`2 ^ cross_T(v) ≤ n * exp (C₁ * ∑_{k=2}^n k ^ (-1 / d))`. -/
theorem exists_lowCrossing_spanningTree_of_poly {c d : ℝ} (hc : 0 < c) (hd : 1 ≤ d) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ {V : Type*} [Fintype V] (G : SimpleGraph V),
      2 ≤ Fintype.card V → HasPolyNeighborhoodComplexity G c d →
      ∃ T : SimpleGraph V, T.IsTree ∧
        ∀ v : V,
          (2 : ℝ) ^ ({e ∈ T.edgeSet |
            Sym2.lift ⟨fun a b ↦ G.Adj v a ↔ ¬ G.Adj v b,
              fun _ _ ↦ propext (by tauto)⟩ e}).ncard ≤
            (Fintype.card V : ℝ) *
              Real.exp (C₁ * ∑ k ∈ Finset.Icc 2 (Fintype.card V), (k : ℝ) ^ (-1 / d)) := by
  obtain ⟨C₁, hC₁_pos, hpack⟩ := weighted_haussler_packing_of_poly hc hd
  refine ⟨C₁, hC₁_pos, fun {V} _ G hn hpoly ↦ ?_⟩
  classical
  let cross (F : SimpleGraph V) (v : V) : ℕ :=
    ({e ∈ F.edgeSet |
      Sym2.lift ⟨fun a b ↦ G.Adj v a ↔ ¬ G.Adj v b, fun _ _ ↦ propext (by tauto)⟩ e}).ncard
  -- Inductive forest invariant over number of merges `j ≤ n - 1`:
  -- we maintain acyclic `F` and component representatives `R` with `R.card = n - j`.
  have hforest : ∀ j : ℕ, j ≤ Fintype.card V - 1 →
      ∃ (F : SimpleGraph V) (R : Finset V),
        F.IsAcyclic ∧
        R.card = Fintype.card V - j ∧
        (∀ u ∈ R, ∀ w ∈ R, u ≠ w → ¬ F.Reachable u w) ∧
        (∀ v : V, ∃ r ∈ R, F.Reachable v r) ∧
        ((∑ v : V, 2 ^ cross F v : ℕ) : ℝ) ≤
          (Fintype.card V : ℝ) *
            Real.exp (C₁ * ∑ k ∈ Finset.Icc (Fintype.card V - j + 1) (Fintype.card V),
              (k : ℝ) ^ (-1 / d)) := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨⊥, Finset.univ, ?_, by simp, ?_, fun v ↦ ⟨v, Finset.mem_univ v, .refl v⟩, ?_⟩
      · intro u p hp
        cases p with
        | nil => exact hp.ne_nil rfl
        | cons h _ => exact h
      · intro u _ w _ hne hreach
        obtain ⟨p⟩ := hreach
        cases p with
        | nil => exact hne rfl
        | cons h _ => exact h
      · have hcross0 : ∀ v : V, cross ⊥ v = 0 := fun v ↦ by
          simp [cross]
        simp [hcross0]
    | succ j ih =>
      intro hj
      obtain ⟨F, R, hFacyc, hRcard, hRind, hRcov, hWbound⟩ := ih (by omega)
      have hR2 : 2 ≤ R.card := by omega
      let w : V → ℕ := fun v ↦ 2 ^ cross F v
      have hw_pos : ∀ v : V, 1 ≤ w v := fun v ↦ Nat.one_le_pow _ _ (by omega)
      obtain ⟨x, hxR, y, hyR, hxy, hdist⟩ := hpack G hpoly w hw_pos R hR2
      have hnot_reach : ¬ F.Reachable x y := hRind x hxR y hyR hxy
      have hnot_adj : ¬ F.Adj x y := fun hadj ↦ hnot_reach hadj.reachable
      let F' : SimpleGraph V := F ⊔ SimpleGraph.fromEdgeSet {s(x, y)}
      let R' : Finset V := R.erase y
      have hF'_acyc : F'.IsAcyclic := isAcyclic_sup_edge_of_not_reachable hFacyc hnot_reach
      have hR'_card : R'.card = Fintype.card V - (j + 1) := by
        rw [Finset.card_erase_of_mem hyR, hRcard]; omega
      have hR'_ind : ∀ u ∈ R', ∀ z ∈ R', u ≠ z → ¬ F'.Reachable u z := by
        intro u hu z hz huz hreach
        have huR : u ∈ R := Finset.mem_of_mem_erase hu
        have huy : u ≠ y := Finset.ne_of_mem_erase hu
        have hzR : z ∈ R := Finset.mem_of_mem_erase hz
        have hzy : z ≠ y := Finset.ne_of_mem_erase hz
        obtain ⟨p⟩ := hreach
        by_cases hmem : s(x, y) ∈ p.edges
        · have hux : u = x := by
            rcases walk_using_edge_prefix_reachable p hmem with h1 | h2
            · by_contra hne; exact hRind u huR x hxR hne h1
            · exact absurd h2 (hRind u huR y hyR huy)
          have hzx : z = x := by
            have hmem' : s(x, y) ∈ p.reverse.edges := by
              rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse]; exact hmem
            rcases walk_using_edge_prefix_reachable p.reverse hmem' with h1 | h2
            · by_contra hne; exact hRind z hzR x hxR hne h1
            · exact absurd h2 (hRind z hzR y hyR hzy)
          exact huz (hux.trans hzx.symm)
        · exact hRind u huR z hzR huz (walk_avoiding_edge_to_base p hmem)
      have hR'_cov : ∀ v : V, ∃ r ∈ R', F'.Reachable v r := by
        intro v
        obtain ⟨r, hrR, hvr⟩ := hRcov v
        have hvr' : F'.Reachable v r := hvr.mono le_sup_left
        by_cases hry : r = y
        · rw [hry] at hvr'
          have hyx : F'.Adj y x := Or.inr ⟨by simp [Sym2.eq_swap], hxy.symm⟩
          exact ⟨x, Finset.mem_erase.mpr ⟨hxy, hxR⟩, hvr'.trans hyx.reachable⟩
        · exact ⟨r, Finset.mem_erase.mpr ⟨hry, hrR⟩, hvr'⟩
      have hW_update : (∑ v : V, 2 ^ cross F' v) =
          (∑ v : V, w v) + ∑ v : V, if G.Adj x v ↔ ¬ G.Adj y v then w v else 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        have hcv : cross F' v = cross F v + if G.Adj v x ↔ ¬ G.Adj v y then 1 else 0 := by
          convert crossCount_sup_edge G F hxy hnot_adj v
        have hsym : (G.Adj v x ↔ ¬ G.Adj v y) ↔ (G.Adj x v ↔ ¬ G.Adj y v) := by
          rw [G.adj_comm v x, G.adj_comm v y]
        rw [hcv]
        by_cases h : G.Adj x v ↔ ¬ G.Adj y v
        · have h' : G.Adj v x ↔ ¬ G.Adj v y := hsym.mpr h
          simp only [h, h', ↓reduceIte, w, pow_succ]
          omega
        · have h' : ¬ (G.Adj v x ↔ ¬ G.Adj v y) := mt hsym.mp h
          simp only [h, h', ↓reduceIte, Nat.add_zero, w]
      have hW_step : ((∑ v : V, 2 ^ cross F' v : ℕ) : ℝ) ≤
          ((∑ v : V, w v : ℕ) : ℝ) * Real.exp (C₁ * (R.card : ℝ) ^ (-1 / d)) := by
        have h1 : ((∑ v : V, 2 ^ cross F' v : ℕ) : ℝ) =
            ((∑ v : V, w v : ℕ) : ℝ) +
              ((∑ v : V, if G.Adj x v ↔ ¬ G.Adj y v then w v else 0 : ℕ) : ℝ) := by
          exact_mod_cast hW_update
        have h2 : ((∑ v : V, 2 ^ cross F' v : ℕ) : ℝ) ≤
            ((∑ v : V, w v : ℕ) : ℝ) * (1 + C₁ * (R.card : ℝ) ^ (-1 / d)) := by
          rw [h1]; linarith
        have hexp : 1 + C₁ * (R.card : ℝ) ^ (-1 / d) ≤ Real.exp (C₁ * (R.card : ℝ) ^ (-1 / d)) := by
          linarith [Real.add_one_le_exp (C₁ * (R.card : ℝ) ^ (-1 / d))]
        exact h2.trans (mul_le_mul_of_nonneg_left hexp (Nat.cast_nonneg _))
      have hsum_Icc :
          (∑ k ∈ Finset.Icc (Fintype.card V - (j + 1) + 1) (Fintype.card V), (k : ℝ) ^ (-1 / d)) =
            (R.card : ℝ) ^ (-1 / d) +
              ∑ k ∈ Finset.Icc (Fintype.card V - j + 1) (Fintype.card V), (k : ℝ) ^ (-1 / d) := by
        have hstart : Fintype.card V - (j + 1) + 1 = R.card := by omega
        have hnext : R.card + 1 = Fintype.card V - j + 1 := by omega
        have hle_end : R.card ≤ Fintype.card V := by omega
        rw [hstart, ← hnext]
        have hins : Finset.Icc R.card (Fintype.card V) =
            insert R.card (Finset.Icc (R.card + 1) (Fintype.card V)) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hins, Finset.sum_insert (by simp)]
      refine ⟨F', R', hF'_acyc, hR'_card, hR'_ind, hR'_cov, ?_⟩
      calc ((∑ v : V, 2 ^ cross F' v : ℕ) : ℝ)
          ≤ ((∑ v : V, w v : ℕ) : ℝ) * Real.exp (C₁ * (R.card : ℝ) ^ (-1 / d)) := hW_step
        _ ≤ (Fintype.card V : ℝ) *
              Real.exp (C₁ * ∑ k ∈ Finset.Icc (Fintype.card V - j + 1) (Fintype.card V),
                (k : ℝ) ^ (-1 / d)) *
              Real.exp (C₁ * (R.card : ℝ) ^ (-1 / d)) :=
            mul_le_mul_of_nonneg_right hWbound (Real.exp_pos _).le
        _ = (Fintype.card V : ℝ) *
              Real.exp (C₁ * ∑ k ∈ Finset.Icc (Fintype.card V - (j + 1) + 1) (Fintype.card V),
                (k : ℝ) ^ (-1 / d)) := by
            rw [mul_assoc, ← Real.exp_add, hsum_Icc]; congr 2; ring
  obtain ⟨T, R, hTacyc, hRcard, _, hRcov, hWbound⟩ := hforest (Fintype.card V - 1) le_rfl
  have hR1 : R.card = 1 := by omega
  obtain ⟨r₀, rfl⟩ := Finset.card_eq_one.mp hR1
  have : Nonempty V := ⟨r₀⟩
  have hTconn : T.Connected := by
    refine SimpleGraph.Connected.mk fun u w ↦ ?_
    obtain ⟨ru, hru, hur⟩ := hRcov u
    obtain ⟨rw_, hrw, hwr⟩ := hRcov w
    rw [Finset.mem_singleton] at hru hrw
    subst hru; subst hrw
    exact hur.trans hwr.symm
  have hIcc2 : Finset.Icc (Fintype.card V - (Fintype.card V - 1) + 1) (Fintype.card V) =
      Finset.Icc 2 (Fintype.card V) := by congr 1; omega
  rw [hIcc2] at hWbound
  refine ⟨T, ⟨hTconn, hTacyc⟩, fun v ↦ ?_⟩
  have hv_le : (2 ^ cross T v : ℕ) ≤ ∑ u : V, 2 ^ cross T u :=
    Finset.single_le_sum (f := fun u : V ↦ 2 ^ cross T u) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ v)
  have hv_leR : (2 : ℝ) ^ cross T v ≤ ((∑ u : V, 2 ^ cross T u : ℕ) : ℝ) := by
    exact_mod_cast hv_le
  exact hv_leR.trans hWbound

end WeightDoublingTree

/-! ### 3. Analytic Sum Bounds and Theorems `thm:VCalt` & `thm:widthcont` -/

section WelzlTheorems

private lemma sum_rpow_neg_inv_le {d : ℝ} (hd : 1 < d) (n : ℕ) :
    (∑ k ∈ Finset.Icc 2 n, (k : ℝ) ^ (-1 / d)) ≤ (d / (d - 1)) * (n : ℝ) ^ (1 - 1 / d) := by
  have hd_pos : 0 < d := by linarith
  have hα_pos : 0 < 1 - 1 / d := by rw [sub_pos, div_lt_one hd_pos]; exact hd
  have hstep : ∀ k : ℕ, 2 ≤ k →
      (1 - 1 / d) * (k : ℝ) ^ (-1 / d) ≤
        (k : ℝ) ^ (1 - 1 / d) - ((k - 1 : ℕ) : ℝ) ^ (1 - 1 / d) := by
    intro k hk
    have hk1 : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
    have hlt : ((k - 1 : ℕ) : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : k - 1 < k)
    have hsub : (k : ℝ) - ((k - 1 : ℕ) : ℝ) = 1 := by
      have : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ k)]; simp
      linarith
    have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (1 - 1 / d)) (Set.Icc ((k - 1 : ℕ) : ℝ) (k : ℝ)) :=
      fun t ht ↦ (Real.continuousAt_rpow_const t (1 - 1 / d)
        (Or.inl (lt_of_lt_of_le hk1 ht.1).ne')).continuousWithinAt
    have hderiv : ∀ t ∈ Set.Ioo ((k - 1 : ℕ) : ℝ) (k : ℝ),
        HasDerivAt (fun x : ℝ ↦ x ^ (1 - 1 / d)) ((1 - 1 / d) * t ^ (-1 / d)) t := fun t ht ↦ by
      have ht_pos : 0 < t := lt_trans hk1 ht.1
      have h := Real.hasDerivAt_rpow_const (p := 1 - 1 / d) (Or.inl ht_pos.ne')
      convert h using 1
      ring_nf
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ (1 - 1 / d))
      (fun t ↦ (1 - 1 / d) * t ^ (-1 / d)) hlt hcont hderiv
    rw [hsub, div_one] at hslope
    rw [← hslope]
    refine mul_le_mul_of_nonneg_left ?_ hα_pos.le
    exact Real.rpow_le_rpow_of_nonpos (lt_trans hk1 hξ.1) hξ.2.le
      (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
  have htel : ∀ m : ℕ, 1 ≤ m →
      (1 - 1 / d) * (∑ k ∈ Finset.Icc 2 m, (k : ℝ) ^ (-1 / d)) ≤ (m : ℝ) ^ (1 - 1 / d) - 1 := by
    intro m
    induction m with
    | zero => intro h; omega
    | succ m ih =>
      intro _
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp
      · have hm2 : 2 ≤ m + 1 := by omega
        have hIcc : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp), mul_add]
        have h1 := ih hm
        have h2 := hstep (m + 1) hm2
        simp only [Nat.add_sub_cancel] at h2
        linarith
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [show Finset.Icc 2 0 = ∅ from rfl, Finset.sum_empty, Nat.cast_zero]
    positivity
  · have h1 := htel n hn
    have hinv : (1 - 1 / d)⁻¹ = d / (d - 1) := by field_simp
    have h2 : (∑ k ∈ Finset.Icc 2 n, (k : ℝ) ^ (-1 / d)) ≤
        (d / (d - 1)) * ((n : ℝ) ^ (1 - 1 / d) - 1) := by
      rw [← hinv, ← div_eq_inv_mul, le_div_iff₀' hα_pos]
      exact h1
    have hcoeff : 0 < d / (d - 1) := div_pos hd_pos (by linarith)
    nlinarith

private lemma sum_inv_Icc_le_log (n : ℕ) (hn : 1 ≤ n) :
    (∑ k ∈ Finset.Icc 2 n, (k : ℝ) ^ (-1 / (1 : ℝ))) ≤ Real.log (n : ℝ) := by
  have hstep : ∀ k : ℕ, 2 ≤ k →
      (k : ℝ) ^ (-1 / (1 : ℝ)) ≤ Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ) := by
    intro k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
    have hratio : ((k - 1 : ℕ) : ℝ) / (k : ℝ) = 1 - 1 / (k : ℝ) := by
      have hsub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ k)]; simp
      rw [hsub]; field_simp
    have hlog := Real.log_le_sub_one_of_pos (div_pos hk1_pos hk_pos)
    rw [Real.log_div hk1_pos.ne' hk_pos.ne', hratio] at hlog
    rw [show (-1 / (1 : ℝ)) = (-1 : ℝ) by norm_num, Real.rpow_neg_one, ← one_div]
    linarith
  induction n with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · have hIcc : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have h1 := ih hm
      have h2 := hstep (m + 1) (by omega)
      simp only [Nat.add_sub_cancel] at h2
      linarith

private lemma log_le_inv_mul_rpow {α x : ℝ} (hα : 0 < α) (hx : 1 ≤ x) :
    Real.log x ≤ (1 / α) * x ^ α := by
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have h1 : Real.log (x ^ α) ≤ x ^ α - 1 := Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_rpow hx_pos] at h1
  have h2 : α * Real.log x ≤ x ^ α := by linarith
  rw [one_div, ← div_eq_inv_mul, le_div_iff₀' hα]
  exact h2

/-- **Theorem `thm:VCalt` (Welzl orders, `main.tex:384-388`)**:
for any real numbers `c > 0` and `d > 1`, there exists `c' > 0` depending only on `(c, d)` such
that every `n`-vertex graph `G` (`n ≥ 1`) with neighborhood complexity `η_G(m) ≤ c * m ^ d` has
`contiguity G ≤ c' * n ^ (1 - 1 / d)`. -/
theorem contiguity_le_of_polyNeighborhoodComplexity {c d : ℝ} (hc : 0 < c) (hd : 1 < d) :
    ∃ c' : ℝ, 0 < c' ∧ ∀ {V : Type*} [Fintype V] (G : SimpleGraph V),
      1 ≤ Fintype.card V → HasPolyNeighborhoodComplexity G c d →
      (contiguity G : ℝ) ≤ c' * (Fintype.card V : ℝ) ^ (1 - 1 / d) := by
  obtain ⟨C₁, hC₁_pos, htree⟩ := exists_lowCrossing_spanningTree_of_poly hc hd.le
  let c' : ℝ := 2 * (d / (d - 1)) * (1 + C₁) + 1
  have hc'_pos : 0 < c' := by
    have : 0 < d / (d - 1) := div_pos (by linarith) (by linarith)
    positivity
  refine ⟨c', hc'_pos, fun {V} _ G hn hpoly ↦ ?_⟩
  classical
  by_cases hn2 : 2 ≤ Fintype.card V
  · obtain ⟨T, hT, hcross⟩ := htree G hn2 hpoly
    obtain ⟨σ, hσ⟩ := exists_ordering_of_isTree_perVertex G T hT
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hα_pos : 0 < 1 - 1 / d := by rw [sub_pos, div_lt_one (by linarith)]; exact hd
    have hinv : 1 / (1 - 1 / d) = d / (d - 1) := by field_simp
    have hcross_le : ∀ v : V,
        ((T.edgeFinset.filter fun e ↦
          Sym2.lift ⟨fun a b ↦ G.Adj v a ↔ ¬ G.Adj v b,
            fun _ _ ↦ propext (by tauto)⟩ e).card : ℝ) ≤
          2 * (d / (d - 1)) * (1 + C₁) * (Fintype.card V : ℝ) ^ (1 - 1 / d) := by
      intro v
      set k := (T.edgeFinset.filter fun e ↦
        Sym2.lift ⟨fun a b ↦ G.Adj v a ↔ ¬ G.Adj v b,
          fun _ _ ↦ propext (by tauto)⟩ e).card
      have hk : (2 : ℝ) ^ k ≤ (Fintype.card V : ℝ) *
          Real.exp (C₁ * ∑ m ∈ Finset.Icc 2 (Fintype.card V), (m : ℝ) ^ (-1 / d)) := by
        have hkEq : k = ({e ∈ T.edgeSet |
            Sym2.lift ⟨fun a b ↦ G.Adj v a ↔ ¬ G.Adj v b,
              fun _ _ ↦ propext (by tauto)⟩ e}).ncard := by
          dsimp only [k]; rw [← Set.ncard_coe_finset]; congr 1; ext e; simp
        rw [hkEq]; exact hcross v
      have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
        exact_mod_cast (by omega : 0 < Fintype.card V)
      have hlog_ineq : (k : ℝ) * Real.log 2 ≤
          Real.log (Fintype.card V : ℝ) +
            C₁ * ∑ m ∈ Finset.Icc 2 (Fintype.card V), (m : ℝ) ^ (-1 / d) := by
        have h := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ k) hk
        rw [Real.log_pow, Real.log_mul hn_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at h
        exact h
      have hsum := sum_rpow_neg_inv_le hd (Fintype.card V)
      have hlogn : Real.log (Fintype.card V : ℝ) ≤
          (d / (d - 1)) * (Fintype.card V : ℝ) ^ (1 - 1 / d) := by
        rw [← hinv]
        exact log_le_inv_mul_rpow hα_pos (by exact_mod_cast hn)
      have hhalf : (k : ℝ) / 2 ≤ (k : ℝ) * Real.log 2 := by
        have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
        nlinarith
      nlinarith
    have hbound_nat : contiguity G ≤
        Nat.floor (c' * (Fintype.card V : ℝ) ^ (1 - 1 / d)) := by
      rw [contiguity_le_iff_exists_ordering]
      refine ⟨σ, fun v ↦ ?_⟩
      refine Nat.le_floor ?_
      have hv1 : (intervalCount G σ v : ℝ) ≤
          ((T.edgeFinset.filter fun e ↦
            Sym2.lift ⟨fun a b ↦ G.Adj v a ↔ ¬ G.Adj v b,
              fun _ _ ↦ propext (by tauto)⟩ e).card : ℝ) + 1 := by exact_mod_cast hσ v
      have hpow1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) ^ (1 - 1 / d) :=
        Real.one_le_rpow (by exact_mod_cast hn) hα_pos.le
      have hv2 := hcross_le v
      have : 2 * (d / (d - 1)) * (1 + C₁) * (Fintype.card V : ℝ) ^ (1 - 1 / d) + 1 ≤
          c' * (Fintype.card V : ℝ) ^ (1 - 1 / d) := by
        simp only [c']; nlinarith
      linarith
    exact (Nat.cast_le.mpr hbound_nat).trans (Nat.floor_le (by positivity))
  · -- `Fintype.card V = 1`: `G` is loopless hence edgeless, so `contiguity G = 0`.
    have h0 : contiguity G = 0 := by
      apply Nat.eq_zero_of_le_zero
      rw [contiguity_le_iff_exists_ordering]
      refine ⟨(Fintype.equivFin V).symm, fun v ↦ ?_⟩
      rw [intervalCount_eq_zero_of_isolated]
      intro u huv
      exact G.ne_of_adj huv (Fintype.card_le_one_iff.mp (by omega) v u)
    rw [h0, Nat.cast_zero]
    positivity

/-- **Theorem `thm:widthcont` (`main.tex:393-396`)**:
for any real number `c > 0`, there exists `c' > 0` depending only on `c` such that every
`n`-vertex graph `G` (`n ≥ 2`) with linear neighborhood complexity `η_G(m) ≤ c * m` has
`contiguity G ≤ c' * log n`. -/
theorem contiguity_le_of_linearNeighborhoodComplexity {c : ℝ} (hc : 0 < c) :
    ∃ c' : ℝ, 0 < c' ∧ ∀ {V : Type*} [Fintype V] (G : SimpleGraph V),
      2 ≤ Fintype.card V → HasLinearNeighborhoodComplexity G c →
      (contiguity G : ℝ) ≤ c' * Real.log (Fintype.card V : ℝ) := by
  obtain ⟨C₁, hC₁_pos, htree⟩ := exists_lowCrossing_spanningTree_of_poly hc (le_refl 1)
  let c' : ℝ := 2 * (1 + C₁) + 2
  refine ⟨c', by positivity, fun {V} _ G hn hlin ↦ ?_⟩
  classical
  have hpoly : HasPolyNeighborhoodComplexity G c 1 :=
    (hasLinearNeighborhoodComplexity_iff_poly_one G c).mp hlin
  obtain ⟨T, hT, hcross⟩ := htree G hn hpoly
  obtain ⟨σ, hσ⟩ := exists_ordering_of_isTree_perVertex G T hT
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogn_gt : (1 / 2 : ℝ) < Real.log (Fintype.card V : ℝ) :=
    lt_of_lt_of_le hlog2 (Real.log_le_log (by positivity) (by exact_mod_cast hn))
  have hbound_nat : contiguity G ≤ Nat.floor (c' * Real.log (Fintype.card V : ℝ)) := by
    rw [contiguity_le_iff_exists_ordering]
    refine ⟨σ, fun v ↦ ?_⟩
    refine Nat.le_floor ?_
    set k := (T.edgeFinset.filter fun e ↦
      Sym2.lift ⟨fun a b ↦ G.Adj v a ↔ ¬ G.Adj v b,
        fun _ _ ↦ propext (by tauto)⟩ e).card
    have hk : (2 : ℝ) ^ k ≤ (Fintype.card V : ℝ) *
        Real.exp (C₁ * ∑ m ∈ Finset.Icc 2 (Fintype.card V), (m : ℝ) ^ (-1 / (1 : ℝ))) := by
      have hkEq : k = ({e ∈ T.edgeSet |
          Sym2.lift ⟨fun a b ↦ G.Adj v a ↔ ¬ G.Adj v b,
            fun _ _ ↦ propext (by tauto)⟩ e}).ncard := by
        dsimp only [k]; rw [← Set.ncard_coe_finset]; congr 1; ext e; simp
      rw [hkEq]; exact hcross v
    have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
      exact_mod_cast (by omega : 0 < Fintype.card V)
    have hlog_ineq : (k : ℝ) * Real.log 2 ≤
        Real.log (Fintype.card V : ℝ) +
          C₁ * ∑ m ∈ Finset.Icc 2 (Fintype.card V), (m : ℝ) ^ (-1 / (1 : ℝ)) := by
      have h := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ k) hk
      rw [Real.log_pow, Real.log_mul hn_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at h
      exact h
    have hsum := sum_inv_Icc_le_log (Fintype.card V) (by omega)
    have hv1 : (intervalCount G σ v : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast hσ v
    have hhalf : (k : ℝ) / 2 ≤ (k : ℝ) * Real.log 2 := by
      have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
      nlinarith
    have h1 : (k : ℝ) ≤ 2 * (1 + C₁) * Real.log (Fintype.card V : ℝ) := by nlinarith
    simp only [c']
    nlinarith
  exact (Nat.cast_le.mpr hbound_nat).trans (Nat.floor_le (by positivity))

/-! ### 4. Existential Biclique Decomposition Corollaries -/

private lemma bicliqueCoverSize_le_four_mul_log {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hn : 2 ≤ Fintype.card V) {ℬ : List (Biclique G)}
    (hv : ∀ v : V, bicliqueVertexCount ℬ v ≤
      (2 * contiguity G + 1) * Nat.clog 2 (Fintype.card V)) :
    (bicliqueCoverSize ℬ : ℝ) ≤
      (Fintype.card V : ℝ) *
        ((2 * (contiguity G : ℝ) + 1) * (4 * Real.log (Fintype.card V : ℝ))) := by
  have hsize := bicliqueCoverSize_le_of_vertexCount_le hv
  have hsizeR : (bicliqueCoverSize ℬ : ℝ) ≤
      (Fintype.card V : ℝ) * ((2 * (contiguity G : ℝ) + 1) *
        (Nat.clog 2 (Fintype.card V) : ℝ)) := by exact_mod_cast hsize
  have hcl := nat_clog_two_le_four_mul_log hn
  exact hsizeR.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hcl (by positivity)) (Nat.cast_nonneg _))

/-- Existential biclique decomposition bound for polynomial neighborhood complexity (`d > 1`,
`main.tex:217, 398`): size `O(n ^ (2 - 1 / d) * log n)` with `≤ 2 * n` bicliques. -/
theorem exists_bicliqueDecomp_of_polyNeighborhoodComplexity {c d : ℝ} (hc : 0 < c) (hd : 1 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      2 ≤ Fintype.card V → HasPolyNeighborhoodComplexity G c d →
      ∃ ℬ : List (Biclique G),
        IsBicliqueDecomposition ℬ ∧
        ℬ.length ≤ 2 * Fintype.card V ∧
        (bicliqueCoverSize ℬ : ℝ) ≤
          C * (Fintype.card V : ℝ) ^ (2 - 1 / d) * Real.log (Fintype.card V : ℝ) := by
  obtain ⟨c', hc'_pos, hcont⟩ := contiguity_le_of_polyNeighborhoodComplexity hc hd
  refine ⟨4 * (2 * c' + 1), by positivity, fun {V} _ _ G hn hpoly ↦ ?_⟩
  obtain ⟨ℬ, hdecomp, hlen, hv⟩ := bicliqueDecomp_of_contiguity G
  refine ⟨ℬ, hdecomp, hlen, ?_⟩
  have hbase := bicliqueCoverSize_le_four_mul_log hn hv
  have hℓ := hcont G (by omega) hpoly
  have hn1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast (by omega : 1 ≤ Fintype.card V)
  have hα_pos : 0 < 1 - 1 / d := by rw [sub_pos, div_lt_one (by linarith)]; exact hd
  have hpow1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) ^ (1 - 1 / d) := Real.one_le_rpow hn1 hα_pos.le
  have hlog_pos : 0 ≤ Real.log (Fintype.card V : ℝ) := Real.log_nonneg hn1
  have hmul_pow : (Fintype.card V : ℝ) * (Fintype.card V : ℝ) ^ (1 - 1 / d) =
      (Fintype.card V : ℝ) ^ (2 - 1 / d) := by
    have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by linarith
    calc (Fintype.card V : ℝ) * (Fintype.card V : ℝ) ^ (1 - 1 / d)
        = (Fintype.card V : ℝ) ^ (1 : ℝ) * (Fintype.card V : ℝ) ^ (1 - 1 / d) := by
          rw [Real.rpow_one]
      _ = (Fintype.card V : ℝ) ^ (1 + (1 - 1 / d)) := (Real.rpow_add hn_pos _ _).symm
      _ = (Fintype.card V : ℝ) ^ (2 - 1 / d) := by ring_nf
  have h2l : 2 * (contiguity G : ℝ) + 1 ≤ (2 * c' + 1) * (Fintype.card V : ℝ) ^ (1 - 1 / d) := by
    nlinarith
  have hstep1 := mul_le_mul_of_nonneg_right h2l
    (by positivity : 0 ≤ 4 * Real.log (Fintype.card V : ℝ))
  have hstep2 := mul_le_mul_of_nonneg_left hstep1 (Nat.cast_nonneg (Fintype.card V))
  calc (bicliqueCoverSize ℬ : ℝ)
      ≤ (Fintype.card V : ℝ) *
          ((2 * c' + 1) * (Fintype.card V : ℝ) ^ (1 - 1 / d) *
            (4 * Real.log (Fintype.card V : ℝ))) := hbase.trans hstep2
    _ = 4 * (2 * c' + 1) * ((Fintype.card V : ℝ) * (Fintype.card V : ℝ) ^ (1 - 1 / d)) *
          Real.log (Fintype.card V : ℝ) := by ring
    _ = 4 * (2 * c' + 1) * (Fintype.card V : ℝ) ^ (2 - 1 / d) *
          Real.log (Fintype.card V : ℝ) := by rw [hmul_pow]

/-- Existential biclique decomposition bound for linear neighborhood complexity (`d = 1`,
`main.tex:218, 398`): size `O(n * (log n)^2)` with `≤ 2 * n` bicliques. -/
theorem exists_bicliqueDecomp_of_linearNeighborhoodComplexity {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      2 ≤ Fintype.card V → HasLinearNeighborhoodComplexity G c →
      ∃ ℬ : List (Biclique G),
        IsBicliqueDecomposition ℬ ∧
        ℬ.length ≤ 2 * Fintype.card V ∧
        (bicliqueCoverSize ℬ : ℝ) ≤
          C * (Fintype.card V : ℝ) * (Real.log (Fintype.card V : ℝ)) ^ 2 := by
  obtain ⟨c', hc'_pos, hcont⟩ := contiguity_le_of_linearNeighborhoodComplexity hc
  refine ⟨8 * (c' + 1), by positivity, fun {V} _ _ G hn hlin ↦ ?_⟩
  obtain ⟨ℬ, hdecomp, hlen, hv⟩ := bicliqueDecomp_of_contiguity G
  refine ⟨ℬ, hdecomp, hlen, ?_⟩
  have hbase := bicliqueCoverSize_le_four_mul_log hn hv
  have hℓ := hcont G hn hlin
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogn : (1 / 2 : ℝ) < Real.log (Fintype.card V : ℝ) :=
    lt_of_lt_of_le hlog2 (Real.log_le_log (by positivity) (by exact_mod_cast hn))
  have h2l : 2 * (contiguity G : ℝ) + 1 ≤ 2 * (c' + 1) * Real.log (Fintype.card V : ℝ) := by
    nlinarith
  have hstep1 := mul_le_mul_of_nonneg_right h2l
    (by positivity : 0 ≤ 4 * Real.log (Fintype.card V : ℝ))
  have hstep2 := mul_le_mul_of_nonneg_left hstep1 (Nat.cast_nonneg (Fintype.card V))
  have hrhs : (Fintype.card V : ℝ) *
      (2 * (c' + 1) * Real.log (Fintype.card V : ℝ) * (4 * Real.log (Fintype.card V : ℝ))) =
      8 * (c' + 1) * (Fintype.card V : ℝ) * (Real.log (Fintype.card V : ℝ)) ^ 2 := by ring
  exact hbase.trans (hstep2.trans_eq hrhs)

/-- Almost-linear neighborhood complexity (`m ^ (1 + o(1))`) yields `n ^ (1 + o(1))` biclique
decompositions (`main.tex:241, 245`, used for monadically dependent graph classes in
`cor:width`): for every `ε > 0`, if every `G` in a class satisfies `η_G(m) ≤ c * m ^ (1 + δ)` for
a sufficiently small `δ > 0`, then every `n`-vertex graph in the class has a biclique
decomposition of size `O(n ^ (1 + ε))`. -/
theorem exists_bicliqueDecomp_of_almostLinearNeighborhoodComplexity
    {P : ∀ {V : Type} [Fintype V], SimpleGraph V → Prop}
    (halm : ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧
      ∀ {V : Type} [Fintype V] (G : SimpleGraph V), P G →
        HasPolyNeighborhoodComplexity G c (1 + δ)) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
        P G → 2 ≤ Fintype.card V →
        ∃ ℬ : List (Biclique G),
          IsBicliqueDecomposition ℬ ∧
          (bicliqueCoverSize ℬ : ℝ) ≤ C * (Fintype.card V : ℝ) ^ (1 + ε) := by
  intro ε hε
  let δ : ℝ := ε / 2
  have hδ : 0 < δ := half_pos hε
  obtain ⟨c, hc, hP⟩ := halm δ hδ
  obtain ⟨C₀, hC₀, hdec⟩ :=
    exists_bicliqueDecomp_of_polyNeighborhoodComplexity hc (by linarith : 1 < 1 + δ)
  let α : ℝ := ε - (1 - 1 / (1 + δ))
  have hα_pos : 0 < α := by
    have h1 : 1 - 1 / (1 + δ) = δ / (1 + δ) := by field_simp; ring
    have h2 : δ / (1 + δ) < δ := by
      rw [div_lt_iff₀ (by linarith : 0 < 1 + δ)]
      nlinarith
    simp only [α, h1]
    linarith [show δ = ε / 2 from rfl]
  refine ⟨C₀ * (1 / α), by positivity, fun {V} _ _ G hPG hn ↦ ?_⟩
  obtain ⟨ℬ, hdecomp, _, hsize⟩ := hdec G hn (hP G hPG)
  refine ⟨ℬ, hdecomp, ?_⟩
  have hn1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast (by omega : 1 ≤ Fintype.card V)
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by linarith
  have hlog : Real.log (Fintype.card V : ℝ) ≤ (1 / α) * (Fintype.card V : ℝ) ^ α :=
    log_le_inv_mul_rpow hα_pos hn1
  have hmul : (Fintype.card V : ℝ) ^ (2 - 1 / (1 + δ)) * (Fintype.card V : ℝ) ^ α =
      (Fintype.card V : ℝ) ^ (1 + ε) := by
    rw [← Real.rpow_add hn_pos]
    congr 1
    simp only [α]
    ring
  calc (bicliqueCoverSize ℬ : ℝ)
      ≤ C₀ * (Fintype.card V : ℝ) ^ (2 - 1 / (1 + δ)) * Real.log (Fintype.card V : ℝ) := hsize
    _ ≤ C₀ * (Fintype.card V : ℝ) ^ (2 - 1 / (1 + δ)) * ((1 / α) * (Fintype.card V : ℝ) ^ α) :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = C₀ * (1 / α) *
          ((Fintype.card V : ℝ) ^ (2 - 1 / (1 + δ)) * (Fintype.card V : ℝ) ^ α) := by ring
    _ = C₀ * (1 / α) * (Fintype.card V : ℝ) ^ (1 + ε) := by rw [hmul]

/-- Graphs with `O((log n)^2)` contiguity (such as hereditary small classes via
Bonnet–Duron–Sylvester–Zamaraev, `main.tex:250`) have biclique decompositions of size
`O(n * (log n)^3)`. -/
theorem exists_bicliqueDecomp_of_sqLogContiguity {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      2 ≤ Fintype.card V → (contiguity G : ℝ) ≤ c * (Real.log (Fintype.card V : ℝ)) ^ 2 →
      ∃ ℬ : List (Biclique G),
        IsBicliqueDecomposition ℬ ∧
        (bicliqueCoverSize ℬ : ℝ) ≤
          C * (Fintype.card V : ℝ) * (Real.log (Fintype.card V : ℝ)) ^ 3 := by
  refine ⟨8 * (c + 2), by positivity, fun {V} _ _ G hn hcont ↦ ?_⟩
  obtain ⟨ℬ, hdecomp, _, hv⟩ := bicliqueDecomp_of_contiguity G
  refine ⟨ℬ, hdecomp, ?_⟩
  have hbase := bicliqueCoverSize_le_four_mul_log hn hv
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogn : (1 / 2 : ℝ) < Real.log (Fintype.card V : ℝ) :=
    lt_of_lt_of_le hlog2 (Real.log_le_log (by positivity) (by exact_mod_cast hn))
  have h1_le : (1 : ℝ) ≤ 4 * (Real.log (Fintype.card V : ℝ)) ^ 2 := by nlinarith
  have h2l : 2 * (contiguity G : ℝ) + 1 ≤ 2 * (c + 2) * (Real.log (Fintype.card V : ℝ)) ^ 2 := by
    nlinarith
  have hstep1 := mul_le_mul_of_nonneg_right h2l
    (by positivity : 0 ≤ 4 * Real.log (Fintype.card V : ℝ))
  have hstep2 := mul_le_mul_of_nonneg_left hstep1 (Nat.cast_nonneg (Fintype.card V))
  have hrhs : (Fintype.card V : ℝ) *
      (2 * (c + 2) * (Real.log (Fintype.card V : ℝ)) ^ 2 *
        (4 * Real.log (Fintype.card V : ℝ))) =
      8 * (c + 2) * (Fintype.card V : ℝ) * (Real.log (Fintype.card V : ℝ)) ^ 3 := by ring
  exact hbase.trans (hstep2.trans_eq hrhs)

end WelzlTheorems

end Papers.arxiv_2606_09785

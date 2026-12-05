module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Robles, "Effective estimates for
   exponential sums with multiplicative coefficients", arXiv:2609.11070v1,
   https://arxiv.org/abs/2609.11070v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Totient
public import Papers.arxiv_2609_11070.Defs

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2609_11070.MontgomeryVaughanFejer
import Papers.arxiv_2609_11070.MontgomeryVaughanSieve

/-!
# Whitney Binary-Tree Decomposition and Fejér-Smoothed Level Bounds

Whitney binary-tree decomposition of hyperbolic prime-integer summation regions and Fejér-smoothed
Cauchy–Schwarz level estimates under standard Lean axioms for Nicolas Robles, *Effective estimates
for exponential sums with multiplicative coefficients* (`arXiv:2609.11070`):

- Unified Fejér-smoothed prime-pair bound (`sum_disjoint_prime_fejerCap_le`) canceling
  $(\log(2P))^2$ against `sum_disjoint_prime_pairs_le` and applying `sum_totient_fejerCap_rat_le`.
- Exact finite binary-tree partition (`whitney_decomp`) of the hyperbolic summation region
  $\{(p, n) : 2^k < p \le 2^{k+1},\; 1 \le n \le \lfloor t / p \rfloor\}$ into a common base
  rectangle, refinement rectangles `whitneyPrimeSet k j m × whitneyIntSet k j m t`
  ($1 \le j \le J$, $0 \le m < 2^{j-1}$) with pairwise disjoint prime intervals and pairwise
  disjoint integer intervals, and residual cells `whitneyRemSum`.
- Level-wise Cauchy–Schwarz Fejér bound (`whitney_level_cs_fejer`) for arbitrary families of
  disjoint prime and integer intervals.

## Main declarations

- `Papers.«arxiv-2609.11070».whitneyStep`, `Papers.«arxiv-2609.11070».whitneyPrimeSet`,
  `Papers.«arxiv-2609.11070».whitneyIntSet`, `Papers.«arxiv-2609.11070».whitneyRemSum`
- `Papers.«arxiv-2609.11070».whitney_decomp`
- `Papers.«arxiv-2609.11070».whitneyPrimeSet_subset`,
  `Papers.«arxiv-2609.11070».whitneyPrimeSet_pairwiseDisjoint`,
  `Papers.«arxiv-2609.11070».whitneyIntSet_subset`,
  `Papers.«arxiv-2609.11070».whitneyIntSet_pairwiseDisjoint`,
  `Papers.«arxiv-2609.11070».card_whitneyIntSet_le`
- `Papers.«arxiv-2609.11070».whitney_level_cs_fejer`

## Source correspondence

`mv_bachman_exp_sum.tex`:
- `\label{prop:MV}`, `\label{eq:MV-input}` (Whitney binary-tree decomposition and Fejér-smoothed
  bilinear level inequality at a rational phase): `whitney_decomp`, `whitney_level_cs_fejer`.

-/

public section

namespace Papers.arxiv_2609_11070

open scoped Finset

/-! ### Disjoint prime-interval Fejér bilinear estimate -/

private lemma sum_prod_fejerCap_split (S : Finset ℕ) (g : ℕ → ℕ → ℝ)
    (hg_sym : ∀ x y, g x y = g y x) :
    ∑ p₁ ∈ S, ∑ p₂ ∈ S, g p₁ p₂ =
      (∑ p ∈ S, g p p) +
        2 * ∑ q ∈ (S ×ˢ S).filter (fun q : ℕ × ℕ ↦ q.2 < q.1), g q.1 q.2 := by
  classical
  rw [← Finset.sum_product']
  have hpart : S ×ˢ S =
      (S ×ˢ S).filter (fun q : ℕ × ℕ ↦ q.1 = q.2) ∪
        ((S ×ˢ S).filter (fun q : ℕ × ℕ ↦ q.2 < q.1) ∪
          (S ×ˢ S).filter (fun q : ℕ × ℕ ↦ q.1 < q.2)) := by
    ext q
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product]
    rcases lt_trichotomy q.1 q.2 with hlt | heq | hgt <;> tauto
  have hd1 : Disjoint ((S ×ˢ S).filter (fun q : ℕ × ℕ ↦ q.1 = q.2))
      ((S ×ˢ S).filter (fun q : ℕ × ℕ ↦ q.2 < q.1) ∪
        (S ×ˢ S).filter (fun q : ℕ × ℕ ↦ q.1 < q.2)) := by
    rw [Finset.disjoint_left]
    intro q h1 h2
    simp only [Finset.mem_filter, Finset.mem_union] at h1 h2
    omega
  have hd2 : Disjoint ((S ×ˢ S).filter (fun q : ℕ × ℕ ↦ q.2 < q.1))
      ((S ×ˢ S).filter (fun q : ℕ × ℕ ↦ q.1 < q.2)) := by
    rw [Finset.disjoint_left]
    intro q h1 h2
    simp only [Finset.mem_filter] at h1 h2
    omega
  have heq_diag : ∑ q ∈ (S ×ˢ S).filter (fun q : ℕ × ℕ ↦ q.1 = q.2), g q.1 q.2 =
      ∑ p ∈ S, g p p :=
    Finset.sum_nbij' Prod.fst (fun p ↦ (p, p))
      (fun q hq ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).1)
      (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hp⟩, rfl⟩)
      (fun q hq ↦ Prod.ext rfl (Finset.mem_filter.mp hq).2)
      (fun _ _ ↦ rfl)
      (fun q hq ↦ by rw [(Finset.mem_filter.mp hq).2])
  have heq_lt : ∑ q ∈ (S ×ˢ S).filter (fun q : ℕ × ℕ ↦ q.1 < q.2), g q.1 q.2 =
      ∑ q ∈ (S ×ˢ S).filter (fun q : ℕ × ℕ ↦ q.2 < q.1), g q.1 q.2 :=
    Finset.sum_nbij' Prod.swap Prod.swap
      (fun q hq ↦ by
        obtain ⟨hp, hlt⟩ := Finset.mem_filter.mp hq
        obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, hlt⟩)
      (fun q hq ↦ by
        obtain ⟨hp, hlt⟩ := Finset.mem_filter.mp hq
        obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, hlt⟩)
      (fun _ _ ↦ Prod.swap_swap _) (fun _ _ ↦ Prod.swap_swap _)
      (fun q _ ↦ hg_sym q.1 q.2)
  conv_lhs => rw [hpart, Finset.sum_union hd1, Finset.sum_union hd2, heq_diag, heq_lt]
  ring

private lemma sum_disjoint_prime_fejerCap_le {A : ℝ} {f : ℕ → ℂ} {P X q : ℕ} {a : ℤ} {Y : ℝ}
    (hf : IsMontgomeryVaughanClass A f) (hP : 16 ≤ P) (hX : 1 ≤ X) (hq : 1 ≤ q) (hY : 1 ≤ Y)
    (hcop : IsCoprime a (q : ℤ)) {I : Finset ℕ} {S : ℕ → Finset ℕ}
    (hsub : ∀ i ∈ I, S i ⊆ (Finset.Ioc P (2 * P)).filter Nat.Prime)
    (hdisj : (I : Set ℕ).PairwiseDisjoint S)
    (hdiam : ∀ i ∈ I, ∀ p₁ ∈ S i, ∀ p₂ ∈ S i, p₂ < p₁ → p₁ - p₂ ≤ X) :
    ∑ i ∈ I, ∑ p₁ ∈ S i, ∑ p₂ ∈ S i,
      ‖f p₁ * (Real.log (p₁ : ℝ) : ℂ)‖ * ‖f p₂ * (Real.log (p₂ : ℝ) : ℂ)‖ *
        fejerCap Y ((p₁ : ℝ) * ((a : ℝ) / (q : ℝ)) - (p₂ : ℝ) * ((a : ℝ) / (q : ℝ))) ≤
      4 * A ^ 2 * (P : ℝ) * Y * Real.log (2 * (P : ℝ)) +
        2 ^ 28 * A ^ 2 * (P : ℝ) *
          ((X : ℝ) * Y / (q.totient : ℝ) + (X : ℝ) +
            (q : ℝ) * Real.log (2 + (X : ℝ) * Y / (q : ℝ))) := by
  classical
  have hP_pos : (0 : ℝ) < P := Nat.cast_pos.mpr (by omega)
  have hlog2P_pos : 0 < Real.log (2 * (P : ℝ)) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < 2 * P))
  let g : ℕ → ℕ → ℝ := fun p₁ p₂ ↦
    ‖f p₁ * (Real.log (p₁ : ℝ) : ℂ)‖ * ‖f p₂ * (Real.log (p₂ : ℝ) : ℂ)‖ *
      fejerCap Y ((p₁ : ℝ) * ((a : ℝ) / (q : ℝ)) - (p₂ : ℝ) * ((a : ℝ) / (q : ℝ)))
  have hg_sym : ∀ x y, g x y = g y x := fun x y ↦ by
    dsimp [g]
    have hneg : (x : ℝ) * ((a : ℝ) / (q : ℝ)) - (y : ℝ) * ((a : ℝ) / (q : ℝ)) =
        -((y : ℝ) * ((a : ℝ) / (q : ℝ)) - (x : ℝ) * ((a : ℝ) / (q : ℝ))) := by ring
    rw [hneg, fejerCap_neg]
    ring
  have hsplit : ∑ i ∈ I, ∑ p₁ ∈ S i, ∑ p₂ ∈ S i, g p₁ p₂ =
      (∑ i ∈ I, ∑ p ∈ S i, g p p) +
        2 * ∑ i ∈ I,
          ∑ uv ∈ (S i ×ˢ S i).filter (fun uv : ℕ × ℕ ↦ uv.2 < uv.1), g uv.1 uv.2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ sum_prod_fejerCap_split (S i) g hg_sym
  have hnorm_p : ∀ i ∈ I, ∀ p ∈ S i,
      ‖f p * (Real.log (p : ℝ) : ℂ)‖ ≤ A * Real.log (2 * (P : ℝ)) := fun i hi p hp ↦ by
    have hp_mem := Finset.mem_filter.mp (hsub i hi hp)
    have hp_prime : p.Prime := hp_mem.2
    have hp_hi : p ≤ 2 * P := (Finset.mem_Ioc.mp hp_mem.1).2
    have hfp := hf.norm_prime_le hp_prime
    have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp_prime.one_le)
    have hlogp_le : Real.log (p : ℝ) ≤ Real.log (2 * (P : ℝ)) :=
      Real.log_le_log (Nat.cast_pos.mpr hp_prime.pos) (by exact_mod_cast hp_hi)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlogp_nn]
    exact mul_le_mul hfp hlogp_le hlogp_nn (hf.pos.le)
  have hdiag : ∑ i ∈ I, ∑ p ∈ S i, g p p ≤ 4 * A ^ 2 * (P : ℝ) * Y * Real.log (2 * (P : ℝ)) := by
    have hpt : ∀ i ∈ I, ∀ p ∈ S i,
        g p p ≤ A ^ 2 * Real.log (2 * (P : ℝ)) * Y * Real.log (p : ℝ) := fun i hi p hp ↦ by
      have hp_mem := Finset.mem_filter.mp (hsub i hi hp)
      have hp_prime : p.Prime := hp_mem.2
      have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp_prime.one_le)
      have hfp := hf.norm_prime_le hp_prime
      have hnp := hnorm_p i hi p hp
      have hcap0 :
          fejerCap Y ((p : ℝ) * ((a : ℝ) / (q : ℝ)) - (p : ℝ) * ((a : ℝ) / (q : ℝ))) = Y := by
        rw [sub_self, fejerCap_zero]
      dsimp [g]
      rw [hcap0]
      have hmul1 : ‖f p * (Real.log (p : ℝ) : ℂ)‖ * ‖f p * (Real.log (p : ℝ) : ℂ)‖ ≤
          (A * Real.log (2 * (P : ℝ))) * (A * Real.log (p : ℝ)) := by
        have h2 : ‖f p * (Real.log (p : ℝ) : ℂ)‖ = ‖f p‖ * Real.log (p : ℝ) := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlogp_nn]
        refine mul_le_mul hnp ?_ (norm_nonneg _) (mul_nonneg hf.pos.le hlog2P_pos.le)
        rw [h2]; exact mul_le_mul_of_nonneg_right hfp hlogp_nn
      calc ‖f p * (Real.log (p : ℝ) : ℂ)‖ * ‖f p * (Real.log (p : ℝ) : ℂ)‖ * Y
          ≤ (A * Real.log (2 * (P : ℝ))) * (A * Real.log (p : ℝ)) * Y :=
            mul_le_mul_of_nonneg_right hmul1 (by linarith)
        _ = A ^ 2 * Real.log (2 * (P : ℝ)) * Y * Real.log (p : ℝ) := by ring
    calc ∑ i ∈ I, ∑ p ∈ S i, g p p
        ≤ ∑ i ∈ I, ∑ p ∈ S i, A ^ 2 * Real.log (2 * (P : ℝ)) * Y * Real.log (p : ℝ) :=
          Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun p hp ↦ hpt i hi p hp
      _ = ∑ p ∈ I.biUnion S, A ^ 2 * Real.log (2 * (P : ℝ)) * Y * Real.log (p : ℝ) :=
          (Finset.sum_biUnion hdisj).symm
      _ ≤ ∑ p ∈ (Finset.Icc 1 ⌊2 * (P : ℝ)⌋₊).filter Nat.Prime,
            A ^ 2 * Real.log (2 * (P : ℝ)) * Y * Real.log (p : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun p hp ↦ by
              obtain ⟨i, hi, hpi⟩ := Finset.mem_biUnion.mp hp
              have hm := Finset.mem_filter.mp (hsub i hi hpi)
              exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm.2.one_le, Nat.le_floor
                (by exact_mod_cast (Finset.mem_Ioc.mp hm.1).2)⟩, hm.2⟩)
            (fun p _ _ ↦ mul_nonneg (by positivity) (Real.log_natCast_nonneg p))
      _ = A ^ 2 * Real.log (2 * (P : ℝ)) * Y *
            ∑ p ∈ (Finset.Icc 1 ⌊2 * (P : ℝ)⌋₊).filter Nat.Prime, Real.log (p : ℝ) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ A ^ 2 * Real.log (2 * (P : ℝ)) * Y * (2 * (2 * (P : ℝ))) :=
          mul_le_mul_of_nonneg_left (sum_prime_log_le_two_mul (by positivity)) (by positivity)
      _ = 4 * A ^ 2 * (P : ℝ) * Y * Real.log (2 * (P : ℝ)) := by ring
  have hoff :
      2 * ∑ i ∈ I, ∑ uv ∈ (S i ×ˢ S i).filter (fun uv : ℕ × ℕ ↦ uv.2 < uv.1), g uv.1 uv.2 ≤
        2 ^ 28 * A ^ 2 * (P : ℝ) *
          ((X : ℝ) * Y / (q.totient : ℝ) + (X : ℝ) +
            (q : ℝ) * Real.log (2 + (X : ℝ) * Y / (q : ℝ))) := by
    have hmap : ∀ i ∈ I, ∀ uv ∈ (S i ×ˢ S i).filter (fun uv : ℕ × ℕ ↦ uv.2 < uv.1),
        uv.1 - uv.2 ∈ Finset.Icc 1 X := fun i hi uv huv ↦ by
      obtain ⟨hprod, hlt⟩ := Finset.mem_filter.mp huv
      obtain ⟨hu1, hu2⟩ := Finset.mem_product.mp hprod
      exact Finset.mem_Icc.mpr ⟨by omega, hdiam i hi uv.1 hu1 uv.2 hu2 hlt⟩
    have hpair_bd : ∀ i ∈ I, ∀ h ∈ Finset.Icc 1 X,
        ∑ uv ∈ ((S i ×ˢ S i).filter (fun uv : ℕ × ℕ ↦ uv.2 < uv.1)).filter
            (fun uv ↦ uv.1 - uv.2 = h), g uv.1 uv.2 ≤
          A ^ 2 * Real.log (2 * (P : ℝ)) ^ 2 * fejerCap Y ((h : ℝ) * (a : ℝ) / (q : ℝ)) *
            (((S i ×ˢ S i).filter (fun uv : ℕ × ℕ ↦ uv.2 + h = uv.1)).card : ℝ) := by
      intro i hi h hh
      have hh1 : 1 ≤ h := (Finset.mem_Icc.mp hh).1
      have hflt_eq : ((S i ×ˢ S i).filter (fun uv : ℕ × ℕ ↦ uv.2 < uv.1)).filter
            (fun uv ↦ uv.1 - uv.2 = h) =
          (S i ×ˢ S i).filter (fun uv : ℕ × ℕ ↦ uv.2 + h = uv.1) := by
        ext ⟨u, v⟩; simp only [Finset.mem_filter]
        exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, by omega⟩,
          fun ⟨h1, h2⟩ ↦ ⟨⟨h1, by omega⟩, by omega⟩⟩
      rw [hflt_eq]
      calc ∑ uv ∈ (S i ×ˢ S i).filter (fun uv : ℕ × ℕ ↦ uv.2 + h = uv.1), g uv.1 uv.2
          ≤ ∑ _uv ∈ (S i ×ˢ S i).filter (fun uv : ℕ × ℕ ↦ uv.2 + h = uv.1),
              A ^ 2 * Real.log (2 * (P : ℝ)) ^ 2 *
                fejerCap Y ((h : ℝ) * (a : ℝ) / (q : ℝ)) := by
            refine Finset.sum_le_sum fun uv huv ↦ ?_
            obtain ⟨hprod, hadd⟩ := Finset.mem_filter.mp huv
            obtain ⟨h1, h2⟩ := Finset.mem_product.mp hprod
            have hcap : fejerCap Y ((uv.1 : ℝ) * ((a : ℝ) / (q : ℝ)) -
                  (uv.2 : ℝ) * ((a : ℝ) / (q : ℝ))) =
                fejerCap Y ((h : ℝ) * (a : ℝ) / (q : ℝ)) := by
              congr 1
              have hcast : (uv.2 : ℝ) + (h : ℝ) = (uv.1 : ℝ) := by exact_mod_cast hadd
              linear_combination (a : ℝ) / (q : ℝ) * (by linarith : (uv.1 : ℝ) - uv.2 = h)
            dsimp [g]
            rw [hcap]
            have hnorm_prod : ‖f uv.1 * (Real.log (uv.1 : ℝ) : ℂ)‖ *
                  ‖f uv.2 * (Real.log (uv.2 : ℝ) : ℂ)‖ ≤
                A ^ 2 * Real.log (2 * (P : ℝ)) ^ 2 :=
              (mul_le_mul (hnorm_p i hi uv.1 h1) (hnorm_p i hi uv.2 h2)
                (norm_nonneg _) (mul_nonneg hf.pos.le hlog2P_pos.le)).trans_eq (by ring)
            exact mul_le_mul_of_nonneg_right hnorm_prod (fejerCap_nonneg (by positivity) _)
        _ = A ^ 2 * Real.log (2 * (P : ℝ)) ^ 2 * fejerCap Y ((h : ℝ) * (a : ℝ) / (q : ℝ)) *
              (((S i ×ˢ S i).filter (fun uv : ℕ × ℕ ↦ uv.2 + h = uv.1)).card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    calc 2 * ∑ i ∈ I, ∑ uv ∈ (S i ×ˢ S i).filter (fun uv : ℕ × ℕ ↦ uv.2 < uv.1), g uv.1 uv.2
        = 2 * ∑ i ∈ I, ∑ h ∈ Finset.Icc 1 X,
            ∑ uv ∈ ((S i ×ˢ S i).filter (fun uv : ℕ × ℕ ↦ uv.2 < uv.1)).filter
              (fun uv ↦ uv.1 - uv.2 = h), g uv.1 uv.2 := by
          congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
          exact (Finset.sum_fiberwise_of_maps_to (hmap i hi) _).symm
      _ ≤ 2 * ∑ i ∈ I, ∑ h ∈ Finset.Icc 1 X,
            A ^ 2 * Real.log (2 * (P : ℝ)) ^ 2 * fejerCap Y ((h : ℝ) * (a : ℝ) / (q : ℝ)) *
              (((S i ×ˢ S i).filter (fun uv : ℕ × ℕ ↦ uv.2 + h = uv.1)).card : ℝ) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi ↦
            Finset.sum_le_sum fun h hh ↦ hpair_bd i hi h hh) two_pos.le
      _ = 2 * A ^ 2 * Real.log (2 * (P : ℝ)) ^ 2 * ∑ h ∈ Finset.Icc 1 X,
            fejerCap Y ((h : ℝ) * (a : ℝ) / (q : ℝ)) *
              ∑ i ∈ I, (((S i ×ˢ S i).filter (fun uv : ℕ × ℕ ↦ uv.2 + h = uv.1)).card : ℝ) := by
          rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun h _ ↦ ?_
          rw [Finset.mul_sum, ← mul_assoc, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ ≤ 2 * A ^ 2 * Real.log (2 * (P : ℝ)) ^ 2 * ∑ h ∈ Finset.Icc 1 X,
            fejerCap Y ((h : ℝ) * (a : ℝ) / (q : ℝ)) *
              ((2 : ℝ) ^ 18 * (((2 * h : ℕ) : ℝ) / (2 * h).totient) *
                ((P : ℝ) / Real.log (2 * (P : ℝ)) ^ 2)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h hh ↦ ?_) (by positivity)
          exact mul_le_mul_of_nonneg_left
            (sum_disjoint_prime_pairs_le hP (Finset.mem_Icc.mp hh).1 hsub hdisj)
            (fejerCap_nonneg (by positivity) _)
      _ = 2 ^ 19 * A ^ 2 * (P : ℝ) * ∑ h ∈ Finset.Icc 1 X,
            (((2 * h : ℕ) : ℝ) / (2 * h).totient) *
              fejerCap Y ((h : ℝ) * (a : ℝ) / (q : ℝ)) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun h _ ↦ ?_
          field_simp [hlog2P_pos.ne']
      _ ≤ 2 ^ 19 * A ^ 2 * (P : ℝ) *
            (512 * ((X : ℝ) * Y / (q.totient : ℝ) + (X : ℝ) +
              (q : ℝ) * Real.log (2 + (X : ℝ) * Y / (q : ℝ)))) :=
          mul_le_mul_of_nonneg_left (sum_totient_fejerCap_rat_le hX hq hY hcop) (by positivity)
      _ = 2 ^ 28 * A ^ 2 * (P : ℝ) *
            ((X : ℝ) * Y / (q.totient : ℝ) + (X : ℝ) +
              (q : ℝ) * Real.log (2 + (X : ℝ) * Y / (q : ℝ))) := by ring
  linarith

/-! ### Whitney binary-tree partition -/

/-- Step length $2^{k - j}$ at depth $j$ of the Whitney binary-tree partition on $(2^k, 2^{k+1}]$.
-/
def whitneyStep (k j : ℕ) : ℕ := 2 ^ (k - j)

/-- Definitional equality for `whitneyStep`. -/
theorem whitneyStep_def (k j : ℕ) : whitneyStep k j = 2 ^ (k - j) := by rfl

/-- The $m$-th prime interval $S_{j, m}$ at level $j$ of the Whitney partition on
$(2^k, 2^{k+1}]$. -/
def whitneyPrimeSet (k j m : ℕ) : Finset ℕ :=
  (Finset.Ioc (2 ^ k + 2 * m * whitneyStep k j)
    (2 ^ k + (2 * m + 1) * whitneyStep k j)).filter Nat.Prime

/-- Definitional equality for `whitneyPrimeSet`. -/
theorem whitneyPrimeSet_def (k j m : ℕ) :
    whitneyPrimeSet k j m =
      (Finset.Ioc (2 ^ k + 2 * m * whitneyStep k j)
        (2 ^ k + (2 * m + 1) * whitneyStep k j)).filter Nat.Prime := by rfl

/-- The $m$-th integer interval $K_{j, m}$ at level $j$ of the Whitney partition for upper limit
$t$. -/
def whitneyIntSet (k j m t : ℕ) : Finset ℕ :=
  Finset.Ioc (t / (2 ^ k + (2 * m + 2) * whitneyStep k j))
    (t / (2 ^ k + (2 * m + 1) * whitneyStep k j))

/-- Definitional equality for `whitneyIntSet`. -/
theorem whitneyIntSet_def (k j m t : ℕ) :
    whitneyIntSet k j m t =
      Finset.Ioc (t / (2 ^ k + (2 * m + 2) * whitneyStep k j))
        (t / (2 ^ k + (2 * m + 1) * whitneyStep k j)) := by rfl

/-- The $r$-th residual cell sum at depth $j$ of the Whitney partition on $(2^k, 2^{k+1}]$. -/
def whitneyRemSum (k j r t : ℕ) (G : ℕ → ℕ → ℂ) : ℂ :=
  ∑ p ∈ (Finset.Ioc (2 ^ k + r * whitneyStep k j)
      (2 ^ k + (r + 1) * whitneyStep k j)).filter Nat.Prime,
    ∑ n ∈ Finset.Ioc (t / (2 ^ k + (r + 1) * whitneyStep k j)) (t / p), G p n

/-- Definitional equality for `whitneyRemSum`. -/
theorem whitneyRemSum_def (k j r t : ℕ) (G : ℕ → ℕ → ℂ) :
    whitneyRemSum k j r t G =
      ∑ p ∈ (Finset.Ioc (2 ^ k + r * whitneyStep k j)
          (2 ^ k + (r + 1) * whitneyStep k j)).filter Nat.Prime,
        ∑ n ∈ Finset.Ioc (t / (2 ^ k + (r + 1) * whitneyStep k j)) (t / p), G p n := by rfl

private lemma whitney_base_split (k t : ℕ) (G : ℕ → ℕ → ℂ) :
    ∑ p ∈ (Finset.Ioc (2 ^ k) (2 * 2 ^ k)).filter Nat.Prime,
        ∑ n ∈ Finset.Ioc 0 (t / p), G p n =
      (∑ p ∈ (Finset.Ioc (2 ^ k) (2 * 2 ^ k)).filter Nat.Prime,
          ∑ n ∈ Finset.Ioc 0 (t / (2 * 2 ^ k)), G p n) +
        whitneyRemSum k 0 0 t G := by
  have hstep0 : whitneyStep k 0 = 2 ^ k := by rw [whitneyStep_def, Nat.sub_zero]
  have hinterval : Finset.Ioc (2 ^ k + 0 * whitneyStep k 0)
      (2 ^ k + (0 + 1) * whitneyStep k 0) = Finset.Ioc (2 ^ k) (2 * 2 ^ k) := by
    rw [hstep0]; ring_nf
  have hden : 2 ^ k + (0 + 1) * whitneyStep k 0 = 2 * 2 ^ k := by rw [hstep0]; ring
  rw [whitneyRemSum_def, hinterval, hden, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp_le : p ≤ 2 * 2 ^ k := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2
  have hp_pos : 0 < p := (Finset.mem_filter.mp hp).2.pos
  have hdiv_le : t / (2 * 2 ^ k) ≤ t / p := Nat.div_le_div_left hp_le hp_pos
  have hIoc : Finset.Ioc 0 (t / p) =
      Finset.Ioc 0 (t / (2 * 2 ^ k)) ∪ Finset.Ioc (t / (2 * 2 ^ k)) (t / p) := by
    ext n; simp only [Finset.mem_Ioc, Finset.mem_union]
    exact ⟨fun ⟨h0, hb⟩ ↦ by
      rcases le_or_gt n (t / (2 * 2 ^ k)) with hle | hgt
      · exact Or.inl ⟨h0, hle⟩
      · exact Or.inr ⟨hgt, hb⟩,
      fun h ↦ by
      rcases h with ⟨h0, ha⟩ | ⟨ha, hb⟩
      · exact ⟨h0, ha.trans hdiv_le⟩
      · exact ⟨(Nat.zero_le _).trans_lt ha, hb⟩⟩
  have hdisj : Disjoint (Finset.Ioc 0 (t / (2 * 2 ^ k)))
      (Finset.Ioc (t / (2 * 2 ^ k)) (t / p)) := by
    rw [Finset.disjoint_left]
    intro n h1 h2
    simp only [Finset.mem_Ioc] at h1 h2
    exact absurd h2.1 (not_lt.mpr h1.2)
  rw [hIoc, Finset.sum_union hdisj]

private lemma whitney_rem_step (k j t : ℕ) (hj : j < k) (G : ℕ → ℕ → ℂ) :
    ∑ r ∈ Finset.range (2 ^ j), whitneyRemSum k j r t G =
      (∑ m ∈ Finset.range (2 ^ j),
          ∑ p ∈ whitneyPrimeSet k (j + 1) m,
            ∑ n ∈ whitneyIntSet k (j + 1) m t, G p n) +
        ∑ r ∈ Finset.range (2 ^ (j + 1)), whitneyRemSum k (j + 1) r t G := by
  have hs_eq : whitneyStep k j = 2 * whitneyStep k (j + 1) := by
    rw [whitneyStep_def, whitneyStep_def, show k - j = (k - (j + 1)) + 1 by omega, pow_succ']
  have hsplit_r : ∀ r : ℕ, whitneyRemSum k j r t G =
      (∑ p ∈ whitneyPrimeSet k (j + 1) r, ∑ n ∈ whitneyIntSet k (j + 1) r t, G p n) +
        whitneyRemSum k (j + 1) (2 * r) t G +
        whitneyRemSum k (j + 1) (2 * r + 1) t G := fun r ↦ by
    let P := 2 ^ k
    let s := whitneyStep k (j + 1)
    let A₀ := P + 2 * r * s
    let B₀ := P + (2 * r + 1) * s
    let C₀ := P + (2 * r + 2) * s
    have hAB : A₀ ≤ B₀ := Nat.add_le_add_left (Nat.mul_le_mul_right s (by omega)) P
    have hBC : B₀ ≤ C₀ := Nat.add_le_add_left (Nat.mul_le_mul_right s (by omega)) P
    have hB_pos : 0 < B₀ := by dsimp [B₀, P]; positivity
    have hA_eq : 2 ^ k + r * whitneyStep k j = A₀ := by
      dsimp [A₀, P, s]; rw [hs_eq]; ring
    have hC_eq : 2 ^ k + (r + 1) * whitneyStep k j = C₀ := by
      dsimp [C₀, P, s]; rw [hs_eq]; ring
    have hIoc_split : Finset.Ioc A₀ C₀ = Finset.Ioc A₀ B₀ ∪ Finset.Ioc B₀ C₀ := by
      ext p; simp only [Finset.mem_Ioc, Finset.mem_union]; omega
    have hIoc_disj : Disjoint ((Finset.Ioc A₀ B₀).filter Nat.Prime)
        ((Finset.Ioc B₀ C₀).filter Nat.Prime) := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      simp only [Finset.mem_filter, Finset.mem_Ioc] at h1 h2
      omega
    have hrem_eq : whitneyRemSum k j r t G =
        (∑ p ∈ (Finset.Ioc A₀ B₀).filter Nat.Prime, ∑ n ∈ Finset.Ioc (t / C₀) (t / p), G p n) +
          ∑ p ∈ (Finset.Ioc B₀ C₀).filter Nat.Prime,
            ∑ n ∈ Finset.Ioc (t / C₀) (t / p), G p n := by
      rw [whitneyRemSum_def, hA_eq, hC_eq, hIoc_split, Finset.filter_union,
        Finset.sum_union hIoc_disj]
    have hleft_eq :
        ∑ p ∈ (Finset.Ioc A₀ B₀).filter Nat.Prime, ∑ n ∈ Finset.Ioc (t / C₀) (t / p), G p n =
        (∑ p ∈ whitneyPrimeSet k (j + 1) r, ∑ n ∈ whitneyIntSet k (j + 1) r t, G p n) +
          whitneyRemSum k (j + 1) (2 * r) t G := by
      rw [whitneyRemSum_def, whitneyPrimeSet_def]
      change ∑ p ∈ (Finset.Ioc A₀ B₀).filter Nat.Prime,
            ∑ n ∈ Finset.Ioc (t / C₀) (t / p), G p n =
          (∑ p ∈ (Finset.Ioc A₀ B₀).filter Nat.Prime,
            ∑ n ∈ whitneyIntSet k (j + 1) r t, G p n) +
          ∑ p ∈ (Finset.Ioc A₀ B₀).filter Nat.Prime,
            ∑ n ∈ Finset.Ioc (t / B₀) (t / p), G p n
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hp_pos : 0 < p := (Finset.mem_filter.mp hp).2.pos
      have hp_le : p ≤ B₀ := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2
      set c₀ := t / C₀
      set b₀ := t / B₀
      set p₀ := t / p
      have hdiv1 : c₀ ≤ b₀ := Nat.div_le_div_left hBC hB_pos
      have hdiv2 : b₀ ≤ p₀ := Nat.div_le_div_left hp_le hp_pos
      have hIoc_n : Finset.Ioc c₀ p₀ = Finset.Ioc c₀ b₀ ∪ Finset.Ioc b₀ p₀ := by
        ext n; simp only [Finset.mem_Ioc, Finset.mem_union]; omega
      have hdisj_n : Disjoint (Finset.Ioc c₀ b₀) (Finset.Ioc b₀ p₀) := by
        rw [Finset.disjoint_left]; intro n h1 h2
        simp only [Finset.mem_Ioc] at h1 h2; omega
      rw [hIoc_n, Finset.sum_union hdisj_n, whitneyIntSet_def]
    have hright_eq :
        ∑ p ∈ (Finset.Ioc B₀ C₀).filter Nat.Prime, ∑ n ∈ Finset.Ioc (t / C₀) (t / p), G p n =
          whitneyRemSum k (j + 1) (2 * r + 1) t G := by
      rw [whitneyRemSum_def]
    rw [hrem_eq, hleft_eq, hright_eq]
  have hsum_even_odd : ∑ r ∈ Finset.range (2 ^ (j + 1)), whitneyRemSum k (j + 1) r t G =
      ∑ r ∈ Finset.range (2 ^ j),
        (whitneyRemSum k (j + 1) (2 * r) t G + whitneyRemSum k (j + 1) (2 * r + 1) t G) := by
    rw [pow_succ']
    induction (2 ^ j) with
    | zero => simp
    | succ M ih =>
      rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]
      ring
  simp_rw [hsplit_r]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsum_even_odd, Finset.sum_add_distrib]
  ring

private lemma whitney_rem_self (k r t : ℕ) (G : ℕ → ℕ → ℂ) :
    whitneyRemSum k k r t G = 0 := by
  rw [whitneyRemSum_def]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  obtain ⟨hp_lo, hp_hi⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
  have hs : whitneyStep k k = 1 := by rw [whitneyStep_def, Nat.sub_self, pow_zero]
  rw [hs, mul_one] at hp_lo hp_hi
  have hp_eq : p = 2 ^ k + (r + 1) := by omega
  rw [hs, mul_one, hp_eq, Finset.Ioc_self, Finset.sum_empty]

/-- Exact finite binary-tree decomposition of the hyperbolic dyadic prime-integer sum
$\sum_{2^k < p \le 2 \cdot 2^k} \sum_{1 \le n \le \lfloor t / p \rfloor} G(p, n)$ at depth
$J \le k$ into the common base rectangle, pairwise disjoint refinement rectangles, and depth-$J$
residual cells. -/
theorem whitney_decomp (k J t : ℕ) (hJk : J ≤ k) (G : ℕ → ℕ → ℂ) :
    ∑ p ∈ (Finset.Ioc (2 ^ k) (2 * 2 ^ k)).filter Nat.Prime,
        ∑ n ∈ Finset.Ioc 0 (t / p), G p n =
      (∑ p ∈ (Finset.Ioc (2 ^ k) (2 * 2 ^ k)).filter Nat.Prime,
          ∑ n ∈ Finset.Ioc 0 (t / (2 * 2 ^ k)), G p n) +
        (∑ j ∈ Finset.Icc 1 J, ∑ m ∈ Finset.range (2 ^ (j - 1)),
          ∑ p ∈ whitneyPrimeSet k j m, ∑ n ∈ whitneyIntSet k j m t, G p n) +
        (if J < k then ∑ r ∈ Finset.range (2 ^ J), whitneyRemSum k J r t G else 0) := by
  induction J with
  | zero =>
    have hrem : (∑ r ∈ Finset.range (2 ^ 0), whitneyRemSum k 0 r t G) =
        whitneyRemSum k 0 0 t G := by simp
    rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, add_zero]
    rcases eq_or_lt_of_le hJk with hEq | hk0
    · rw [← hEq, ite_eq_right (lt_irrefl _), add_zero, whitney_base_split,
        whitney_rem_self, add_zero]
    · rw [ite_eq_left hk0, hrem, whitney_base_split]
  | succ J ih =>
    have hJk' : J < k := hJk
    have ih' := ih hJk'.le
    rw [ite_eq_left hJk'] at ih'
    have hstep := whitney_rem_step k J t hJk' G
    have hIcc : Finset.Icc 1 (J + 1) = insert (J + 1) (Finset.Icc 1 J) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [ih', hstep, hIcc, Finset.sum_insert (by simp)]
    simp only [Nat.add_sub_cancel]
    rcases eq_or_lt_of_le hJk with hEq | hJ1_lt
    · have hzero : ∑ r ∈ Finset.range (2 ^ (J + 1)), whitneyRemSum k (J + 1) r t G = 0 :=
        Finset.sum_eq_zero fun r _ ↦ by rw [← hEq]; exact whitney_rem_self _ r t G
      rw [ite_eq_right (by omega), add_zero, hzero, add_zero]; ring
    · rw [ite_eq_left hJ1_lt]; ring

/-! ### Disjointness and cardinality of Whitney cells -/

/-- Every refinement prime interval `whitneyPrimeSet k j m` ($1 \le j \le k$, $m < 2^{j-1}$) is
contained in the dyadic prime block $(2^k, 2 \cdot 2^k]$. -/
theorem whitneyPrimeSet_subset {k j m : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k)
    (hm : m < 2 ^ (j - 1)) :
    whitneyPrimeSet k j m ⊆ (Finset.Ioc (2 ^ k) (2 * 2 ^ k)).filter Nat.Prime := by
  intro p hp
  rw [whitneyPrimeSet_def] at hp
  obtain ⟨hI, hpr⟩ := Finset.mem_filter.mp hp
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hI
  refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, hpr⟩
  · omega
  · have hm_le : 2 * m + 1 ≤ 2 ^ j := by
      have : 2 ^ j = 2 * 2 ^ (j - 1) := by
        conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ']
      omega
    have hstep_eq : 2 ^ j * whitneyStep k j = 2 ^ k := by
      rw [whitneyStep_def, ← pow_add, Nat.add_sub_cancel' hjk]
    nlinarith

/-- The refinement prime intervals `whitneyPrimeSet k j m` are pairwise disjoint across
$m < 2^{j - 1}$. -/
theorem whitneyPrimeSet_pairwiseDisjoint (k j : ℕ) :
    ((Finset.range (2 ^ (j - 1)) : Finset ℕ) : Set ℕ).PairwiseDisjoint (whitneyPrimeSet k j) := by
  intro m₁ _ m₂ _ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro p hp₁ hp₂
  rw [whitneyPrimeSet_def] at hp₁ hp₂
  have h1 := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp₁).1
  have h2 := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp₂).1
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have : (2 * m₁ + 1) * whitneyStep k j ≤ (2 * m₂) * whitneyStep k j :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  · have : (2 * m₂ + 1) * whitneyStep k j ≤ (2 * m₁) * whitneyStep k j :=
      Nat.mul_le_mul_right _ (by omega)
    omega

/-- Every refinement integer interval `whitneyIntSet k j m t` is contained in $[1, \lfloor t / 2^k
\rfloor]$. -/
theorem whitneyIntSet_subset {k j m t : ℕ} :
    whitneyIntSet k j m t ⊆ Finset.Icc 1 (t / 2 ^ k) := by
  intro n hn
  rw [whitneyIntSet_def] at hn
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hn
  have hdiv : t / (2 ^ k + (2 * m + 1) * whitneyStep k j) ≤ t / 2 ^ k :=
    Nat.div_le_div_left (Nat.le_add_right _ _) (by positivity)
  exact Finset.mem_Icc.mpr ⟨(Nat.zero_le _).trans_lt hlo, hhi.trans hdiv⟩

/-- The refinement integer intervals `whitneyIntSet k j m t` are pairwise disjoint across
$m < 2^{j - 1}$. -/
theorem whitneyIntSet_pairwiseDisjoint (k j t : ℕ) :
    ((Finset.range (2 ^ (j - 1)) : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun m ↦ whitneyIntSet k j m t) := by
  intro m₁ _ m₂ _ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro n hn₁ hn₂
  rw [whitneyIntSet_def] at hn₁ hn₂
  have h1 := Finset.mem_Ioc.mp hn₁
  have h2 := Finset.mem_Ioc.mp hn₂
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hstep_le : (2 * m₁ + 2) * whitneyStep k j ≤ (2 * m₂ + 1) * whitneyStep k j :=
      Nat.mul_le_mul_right _ (by omega)
    have hdiv : t / (2 ^ k + (2 * m₂ + 1) * whitneyStep k j) ≤
        t / (2 ^ k + (2 * m₁ + 2) * whitneyStep k j) :=
      Nat.div_le_div_left (Nat.add_le_add_left hstep_le _) (by positivity)
    omega
  · have hstep_le : (2 * m₂ + 2) * whitneyStep k j ≤ (2 * m₁ + 1) * whitneyStep k j :=
      Nat.mul_le_mul_right _ (by omega)
    have hdiv : t / (2 ^ k + (2 * m₁ + 1) * whitneyStep k j) ≤
        t / (2 ^ k + (2 * m₂ + 2) * whitneyStep k j) :=
      Nat.div_le_div_left (Nat.add_le_add_left hstep_le _) (by positivity)
    omega

/-- Cardinality bound $|K_{j, m}| \le \lfloor t / (2^j 2^k) \rfloor + 1$ for $j \le k$. -/
theorem card_whitneyIntSet_le {k j m t : ℕ} (hjk : j ≤ k) :
    (whitneyIntSet k j m t).card ≤ t / (2 ^ j * 2 ^ k) + 1 := by
  rw [whitneyIntSet_def, Nat.card_Ioc]
  set P : ℕ := 2 ^ k
  set s : ℕ := whitneyStep k j
  set b : ℕ := P + (2 * m + 1) * s
  set c : ℕ := P + (2 * m + 2) * s
  rcases le_or_gt (t / b) (t / c) with hle | hgt
  · rw [Nat.sub_eq_zero_of_le hle]; exact Nat.zero_le _
  · have hP_pos_nat : 0 < P := by dsimp [P]; positivity
    have hc_pos_nat : 0 < c := by dsimp [c]; omega
    have hden_pos_nat : 0 < 2 ^ j * 2 ^ k := by positivity
    have hb_pos : (0 : ℝ) < b := by dsimp [b, P]; positivity
    have hc_pos : (0 : ℝ) < c := Nat.cast_pos.mpr hc_pos_nat
    have hP_pos : (0 : ℝ) < P := Nat.cast_pos.mpr hP_pos_nat
    have hs_pos : (0 : ℝ) < s := by
      rw [show s = whitneyStep k j from rfl, whitneyStep_def]
      positivity
    have h_ub : ((t / b : ℕ) : ℝ) ≤ (t : ℝ) / (b : ℝ) := Nat.cast_div_le
    have h_lb : (t : ℝ) / (c : ℝ) - 1 < ((t / c : ℕ) : ℝ) := by
      have hlt_nat : t < (t / c + 1) * c :=
        (Nat.lt_mul_div_succ t hc_pos_nat).trans_eq (mul_comm _ _)
      have hlt_real : (t : ℝ) < (((t / c : ℕ) : ℝ) + 1) * (c : ℝ) := by exact_mod_cast hlt_nat
      have := (div_lt_iff₀ hc_pos).mpr hlt_real
      linarith
    have hcb : (c : ℝ) - (b : ℝ) = (s : ℝ) := by dsimp [c, b]; push_cast; ring
    have hPb : (P : ℝ) ≤ b := by dsimp [b]; exact_mod_cast Nat.le_add_right P _
    have hPc : (P : ℝ) ≤ c := by dsimp [c]; exact_mod_cast Nat.le_add_right P _
    have hsP_eq : (P : ℝ) ^ 2 / (s : ℝ) = ((2 ^ j * 2 ^ k : ℕ) : ℝ) := by
      have heq_nat : 2 ^ j * whitneyStep k j = P := by
        rw [whitneyStep_def, ← pow_add, Nat.add_sub_cancel' hjk]
      have h1 : (s : ℝ) * ((2 ^ j * 2 ^ k : ℕ) : ℝ) = (P : ℝ) ^ 2 := by
        dsimp [s, P]; exact_mod_cast (by
          calc whitneyStep k j * (2 ^ j * 2 ^ k) = (2 ^ j * whitneyStep k j) * 2 ^ k := by ring
            _ = 2 ^ k * 2 ^ k := by rw [heq_nat]
            _ = (2 ^ k) ^ 2 := by ring)
      rw [div_eq_iff hs_pos.ne']; linarith
    have hdiff_lt : ((t / b - t / c : ℕ) : ℝ) < (t : ℝ) / ((2 ^ j * 2 ^ k : ℕ) : ℝ) + 1 := by
      rw [Nat.cast_sub hgt.le]
      have h1 : (t : ℝ) / (b : ℝ) - (t : ℝ) / (c : ℝ) =
          (t : ℝ) * (s : ℝ) / ((b : ℝ) * (c : ℝ)) := by
        rw [div_sub_div _ _ hb_pos.ne' hc_pos.ne',
          show (t : ℝ) * (c : ℝ) - (b : ℝ) * (t : ℝ) = (t : ℝ) * ((c : ℝ) - (b : ℝ)) by ring, hcb]
      have h2 : (t : ℝ) * (s : ℝ) / ((b : ℝ) * (c : ℝ)) ≤
          (t : ℝ) * (s : ℝ) / ((P : ℝ) ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) (pow_pos hP_pos 2)
          (by rw [sq]; exact mul_le_mul hPb hPc hP_pos.le hb_pos.le)
      have h3 : (t : ℝ) * (s : ℝ) / ((P : ℝ) ^ 2) = (t : ℝ) / ((2 ^ j * 2 ^ k : ℕ) : ℝ) := by
        rw [← hsP_eq]; field_simp [hP_pos.ne', hs_pos.ne']
      linarith
    have hfl_lt :
        (t : ℝ) / ((2 ^ j * 2 ^ k : ℕ) : ℝ) < ((t / (2 ^ j * 2 ^ k) : ℕ) : ℝ) + 1 := by
      have hlt_nat : t < (t / (2 ^ j * 2 ^ k) + 1) * (2 ^ j * 2 ^ k) :=
        (Nat.lt_mul_div_succ t hden_pos_nat).trans_eq (mul_comm _ _)
      have hlt_real : (t : ℝ) < (((t / (2 ^ j * 2 ^ k) : ℕ) : ℝ) + 1) *
          ((2 ^ j * 2 ^ k : ℕ) : ℝ) := by exact_mod_cast hlt_nat
      exact (div_lt_iff₀ (by exact_mod_cast hden_pos_nat :
        (0 : ℝ) < ((2 ^ j * 2 ^ k : ℕ) : ℝ))).mpr hlt_real
    have hlt_nat : ((t / b - t / c : ℕ) : ℝ) < ((t / (2 ^ j * 2 ^ k) + 2 : ℕ) : ℝ) := by
      push_cast; linarith
    have hlt_card : t / b - t / c < t / (2 ^ j * 2 ^ k) + 2 := by exact_mod_cast hlt_nat
    exact Nat.le_of_lt_succ hlt_card

/-! ### Level-wise Fejér-smoothed Cauchy–Schwarz estimate -/

/-- Level-wise Fejér-smoothed Cauchy–Schwarz bilinear bound for any disjoint collection of prime
intervals $S_i \subseteq (P, 2P]$ of diameter at most $X$ and disjoint integer intervals
$K_i \subseteq [1, \lfloor t / P \rfloor]$ of length at most $Y$ at rational phase $a / q$. -/
theorem whitney_level_cs_fejer {A : ℝ} {f : ℕ → ℂ} {P X Y q t : ℕ} {a : ℤ}
    (hf : IsMontgomeryVaughanClass A f) (hP : 16 ≤ P) (hX : 1 ≤ X) (hY : 1 ≤ Y) (hq : 1 ≤ q)
    (hcop : IsCoprime a (q : ℤ)) (hPt : P ≤ t) {I : Finset ℕ} {S K : ℕ → Finset ℕ}
    (hsub_S : ∀ i ∈ I, S i ⊆ (Finset.Ioc P (2 * P)).filter Nat.Prime)
    (hdisj_S : (I : Set ℕ).PairwiseDisjoint S)
    (hdiam_S : ∀ i ∈ I, ∀ p₁ ∈ S i, ∀ p₂ ∈ S i, p₂ < p₁ → p₁ - p₂ ≤ X)
    (hsub_K : ∀ i ∈ I, K i ⊆ Finset.Icc 1 (t / P))
    (hdisj_K : (I : Set ℕ).PairwiseDisjoint K)
    (hK_Ioc : ∀ i ∈ I, ∃ a₀ b₀ : ℕ, K i = Finset.Ioc a₀ b₀ ∧ b₀ - a₀ ≤ Y) :
    ‖∑ i ∈ I, ∑ p ∈ S i, f p * (Real.log (p : ℝ) : ℂ) *
        ∑ n ∈ K i, f n * CircleMethod.stdExp ((p : ℝ) * (n : ℝ) * ((a : ℝ) / (q : ℝ)))‖ ^ 2 ≤
      A ^ 2 * ((t : ℝ) / (P : ℝ)) *
        (16 * A ^ 2 * (P : ℝ) * (Y : ℝ) * Real.log (2 * (P : ℝ)) +
          4 * 2 ^ 28 * A ^ 2 * (P : ℝ) *
            ((X : ℝ) * (Y : ℝ) / (q.totient : ℝ) + (X : ℝ) +
              (q : ℝ) * Real.log (2 + (X : ℝ) * (Y : ℝ) / (q : ℝ)))) := by
  classical
  have hP_pos : (0 : ℝ) < P := Nat.cast_pos.mpr (by omega)
  have htp1 : 1 ≤ t / P := Nat.div_pos hPt (by omega)
  let inner : ℕ → ℕ → ℂ := fun i n ↦
    ∑ p ∈ S i, (f p * (Real.log (p : ℝ) : ℂ)) *
      CircleMethod.stdExp ((n : ℝ) * ((p : ℝ) * ((a : ℝ) / (q : ℝ))))
  have hrew : ∑ i ∈ I, ∑ p ∈ S i, f p * (Real.log (p : ℝ) : ℂ) *
        ∑ n ∈ K i, f n * CircleMethod.stdExp ((p : ℝ) * (n : ℝ) * ((a : ℝ) / (q : ℝ))) =
      ∑ x ∈ I.sigma K, f x.2 * inner x.1 x.2 := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    calc ∑ p ∈ S i, f p * (Real.log (p : ℝ) : ℂ) *
            ∑ n ∈ K i, f n * CircleMethod.stdExp ((p : ℝ) * (n : ℝ) * ((a : ℝ) / (q : ℝ)))
        = ∑ p ∈ S i, ∑ n ∈ K i, f n *
            (f p * (Real.log (p : ℝ) : ℂ) *
              CircleMethod.stdExp ((n : ℝ) * ((p : ℝ) * ((a : ℝ) / (q : ℝ))))) := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [show (p : ℝ) * (n : ℝ) * ((a : ℝ) / (q : ℝ)) =
            (n : ℝ) * ((p : ℝ) * ((a : ℝ) / (q : ℝ))) by ring]
          ring
      _ = ∑ n ∈ K i, ∑ p ∈ S i, f n *
            (f p * (Real.log (p : ℝ) : ℂ) *
              CircleMethod.stdExp ((n : ℝ) * ((p : ℝ) * ((a : ℝ) / (q : ℝ))))) := Finset.sum_comm
      _ = ∑ n ∈ K i, f n * inner i n := by
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          dsimp [inner]; rw [Finset.mul_sum]
  have hcs : ‖∑ x ∈ I.sigma K, f x.2 * inner x.1 x.2‖ ^ 2 ≤
      (∑ x ∈ I.sigma K, ‖f x.2‖ ^ 2) * (∑ x ∈ I.sigma K, ‖inner x.1 x.2‖ ^ 2) := by
    have htri : ‖∑ x ∈ I.sigma K, f x.2 * inner x.1 x.2‖ ≤
        ∑ x ∈ I.sigma K, ‖f x.2‖ * ‖inner x.1 x.2‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ ↦ (norm_mul _ _).le)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    exact hsq.trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
  have hf_sq : ∑ x ∈ I.sigma K, ‖f x.2‖ ^ 2 ≤ A ^ 2 * ((t : ℝ) / (P : ℝ)) := by
    rw [Finset.sum_sigma]
    dsimp only
    rw [← Finset.sum_biUnion hdisj_K]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.biUnion_subset.mpr hsub_K)
      fun _ _ _ ↦ sq_nonneg _).trans ?_
    have hfl : ⌊((t / P : ℕ) : ℝ)⌋₊ = t / P := Nat.floor_natCast _
    calc ∑ n ∈ Finset.Icc 1 (t / P), ‖f n‖ ^ 2
        ≤ A ^ 2 * ((t / P : ℕ) : ℝ) := by
          have := hf.sum_norm_sq_le (x := ((t / P : ℕ) : ℝ)) (by exact_mod_cast htp1)
          rwa [hfl] at this
      _ ≤ A ^ 2 * ((t : ℝ) / (P : ℝ)) :=
          mul_le_mul_of_nonneg_left Nat.cast_div_le (sq_nonneg A)
  have hinner_sq : ∑ x ∈ I.sigma K, ‖inner x.1 x.2‖ ^ 2 ≤
      16 * A ^ 2 * (P : ℝ) * (Y : ℝ) * Real.log (2 * (P : ℝ)) +
        4 * 2 ^ 28 * A ^ 2 * (P : ℝ) *
          ((X : ℝ) * (Y : ℝ) / (q.totient : ℝ) + (X : ℝ) +
            (q : ℝ) * Real.log (2 + (X : ℝ) * (Y : ℝ) / (q : ℝ))) := by
    rw [Finset.sum_sigma]
    have hpt : ∀ i ∈ I, ∑ n ∈ K i, ‖inner i n‖ ^ 2 ≤
        4 * ∑ p₁ ∈ S i, ∑ p₂ ∈ S i,
          ‖f p₁ * (Real.log (p₁ : ℝ) : ℂ)‖ * ‖f p₂ * (Real.log (p₂ : ℝ) : ℂ)‖ *
            fejerCap (Y : ℝ) ((p₁ : ℝ) * ((a : ℝ) / (q : ℝ)) -
              (p₂ : ℝ) * ((a : ℝ) / (q : ℝ))) := fun i hi ↦ by
      obtain ⟨a₀, b₀, hK_eq, hK_len⟩ := hK_Ioc i hi
      rw [hK_eq]
      exact sum_Ioc_fejer_quad_le hY hK_len (S i) (fun p ↦ f p * (Real.log (p : ℝ) : ℂ))
        (fun p ↦ (p : ℝ) * ((a : ℝ) / (q : ℝ)))
    calc ∑ i ∈ I, ∑ n ∈ K i, ‖inner i n‖ ^ 2
        ≤ 4 * ∑ i ∈ I, ∑ p₁ ∈ S i, ∑ p₂ ∈ S i,
            ‖f p₁ * (Real.log (p₁ : ℝ) : ℂ)‖ * ‖f p₂ * (Real.log (p₂ : ℝ) : ℂ)‖ *
              fejerCap (Y : ℝ) ((p₁ : ℝ) * ((a : ℝ) / (q : ℝ)) -
                (p₂ : ℝ) * ((a : ℝ) / (q : ℝ))) := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum hpt
      _ ≤ 4 * (4 * A ^ 2 * (P : ℝ) * (Y : ℝ) * Real.log (2 * (P : ℝ)) +
            2 ^ 28 * A ^ 2 * (P : ℝ) *
              ((X : ℝ) * (Y : ℝ) / (q.totient : ℝ) + (X : ℝ) +
                (q : ℝ) * Real.log (2 + (X : ℝ) * (Y : ℝ) / (q : ℝ)))) :=
          mul_le_mul_of_nonneg_left
            (sum_disjoint_prime_fejerCap_le hf hP hX hq (by exact_mod_cast hY) hcop
              hsub_S hdisj_S hdiam_S) (by norm_num)
      _ = _ := by ring
  rw [hrew]
  exact hcs.trans (mul_le_mul hf_sq hinner_sq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (by positivity))

end Papers.arxiv_2609_11070

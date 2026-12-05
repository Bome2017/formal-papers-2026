module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Veronica Bitonti, Emma Hogan, and Tommy Walker
Mackay, "Sharp bounds for covering with large cliques and independent sets", arXiv:2604.20962v1,
https://arxiv.org/abs/2604.20962v1. Original paper copyright (c) 2026 Veronica Bitonti, Emma Hogan,
and Tommy Walker Mackay, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Algebra.Field.ZMod
public import Papers.arxiv_2604_20962.CliqueOptimization
public import Papers.arxiv_2604_20962.Defs

/-!
# Multicolor Clique-Enabling Bounds and Extremal Constructions

This module formalizes the multicolor extremal bounds and explicit edge-coloring constructions from
Sections 1, 3, and 4 of Veronica Bitonti, Emma Hogan, and Tommy Walker Mackay,
*Sharp bounds for covering with large cliques and independent sets* (`arXiv:2604.20962v1`).

Given $r, k \ge 2$, we establish the two-sided bounds
$$2rk - 2r(r - 1) \le n_r(k) \le 2r(k - 1)$$
on the minimum order $n_r(k)$ of an $r$-edge-colored complete graph in which every vertex belongs
to a monochromatic $k$-clique of every color. The lower bound combines pairwise subadditivity of
minimax clique masses across color classes, linear-programming dual vertex loads, and the
multilinear unit-cube inequality. The upper bound is achieved by an explicit $(k - 1)$-biregular
complete edge-labeling on `Fin r × Bool × Fin (k - 1)`. Finally, an affine-plane slope coloring on
`ZMod p × ZMod p` for prime $p$ shows $n_{p + 1}(p) \le p^2 < 2(p + 1)(p - 1)$, proving that the
threshold $k_0$ in the asymptotic tightness conjecture cannot be chosen uniformly or below $p + 1$.

## Main declarations

* `Papers.arxiv_2604_20962.two_mul_le_sum_inv_minimaxCliqueMass`: Inverse minimax clique-mass
  sum bound $2r \le \sum_{i = 1}^r \delta_i^{-1}$ for vertex-covering monochromatic $k$-clique
  families.
* `Papers.arxiv_2604_20962.TopEdgeLabeling.IsMulticolorEnabling.two_mul_sub_le_card`,
  `Papers.arxiv_2604_20962.two_mul_sub_le_multicolorEnablingOrder`,
  `Papers.arxiv_2604_20962.two_mul_sub_le_multicolorEnablingOrder_nat`: Multicolor lower bound
  $2rk - 2r(r - 1) \le n_r(k)$ in $\mathbb{Z}$ and its $\mathbb{N}$ specialization for
  $r - 1 \le k$.
* `Papers.arxiv_2604_20962.biregularMulticolorLabeling`,
  `Papers.arxiv_2604_20962.isMulticolorEnabling_biregularMulticolorLabeling`,
  `Papers.arxiv_2604_20962.multicolorEnablingOrder_le_two_mul_mul_sub_one`: Explicit
  $(k - 1)$-biregular $r$-edge-labeling on $2r(k - 1)$ vertices and upper bound
  $n_r(k) \le 2r(k - 1)$.
* `Papers.arxiv_2604_20962.multicolorEnablingOrder_bounds`: Combined two-sided bounds
  $2rk - 2r(r - 1) \le n_r(k) \le 2r(k - 1)$ for $r, k \ge 2$.
* `Papers.arxiv_2604_20962.affineSlopeLabeling`,
  `Papers.arxiv_2604_20962.isMulticolorEnabling_affineSlopeLabeling`,
  `Papers.arxiv_2604_20962.multicolorEnablingOrder_succ_le_sq_of_prime`,
  `Papers.arxiv_2604_20962.multicolorEnablingOrder_succ_lt_of_prime`,
  `Papers.arxiv_2604_20962.infinite_multicolorEnablingOrder_succ_lt`: Projective-slope
  $(p + 1)$-edge-labeling on $\mathbb{Z}_p \times \mathbb{Z}_p$ proving
  $n_{p + 1}(p) \le p^2 < 2(p + 1)(p - 1)$ for infinitely many $k = p$.
* `Papers.arxiv_2604_20962.lt_threshold_of_prime_of_forall_multicolorEnablingOrder_eq`,
  `Papers.arxiv_2604_20962.not_exists_uniform_threshold_multicolorEnablingOrder`: Threshold
  necessity for the asymptotic multicolor conjecture.
* `Papers.arxiv_2604_20962.multicolorEnablingOrder_three_three_bounds`,
  `Papers.arxiv_2604_20962.multicolorEnablingOrder_four_three_le_nine`: Concrete small-parameter
  witnesses matching Figures 2 and 3 ($r = 3, k = 3$ and $r = 4, k = 3$).

## Source correspondence

* Theorem 1.3 (`\label{thm:multicol}`, `main.tex` lines 133–135 and 389–392):
  `Papers.arxiv_2604_20962.multicolorEnablingOrder_bounds`.
* Section 3, Lemma 3.2 (`\label{lem:alpha_bar_bound}`, `main.tex` lines 418–430):
  `Papers.arxiv_2604_20962.two_mul_le_sum_inv_minimaxCliqueMass`.
* Section 3, Lemma 3.3 (`\label{lem:multicol_lb}`, `main.tex` lines 434–483):
  `Papers.arxiv_2604_20962.TopEdgeLabeling.IsMulticolorEnabling.two_mul_sub_le_card`,
  `Papers.arxiv_2604_20962.two_mul_sub_le_multicolorEnablingOrder`,
  `Papers.arxiv_2604_20962.two_mul_sub_le_multicolorEnablingOrder_nat`.
* Section 3, Lemma 3.4 and Figure 2 (`\label{lem:conj_extrem}`,
  `\label{fig:multi_colour_construction1}`, `main.tex` lines 487–501 and `example2.tex`):
  `Papers.arxiv_2604_20962.biregularMulticolorLabeling`,
  `Papers.arxiv_2604_20962.isMulticolorEnabling_biregularMulticolorLabeling`,
  `Papers.arxiv_2604_20962.multicolorEnablingOrder_le_two_mul_mul_sub_one`,
  `Papers.arxiv_2604_20962.multicolorEnablingOrder_three_three_bounds`.
* Section 4, Conjecture 1.4 threshold remark, Lemma 4.1, and Figure 3 (`main.tex` lines 508–528,
  `\label{lem:example2}`, `\label{fig:multi_colour_construction2}`, and `example3.tex`):
  `Papers.arxiv_2604_20962.affineSlopeLabeling`,
  `Papers.arxiv_2604_20962.isMulticolorEnabling_affineSlopeLabeling`,
  `Papers.arxiv_2604_20962.multicolorEnablingOrder_succ_le_sq_of_prime`,
  `Papers.arxiv_2604_20962.multicolorEnablingOrder_succ_lt_of_prime`,
  `Papers.arxiv_2604_20962.infinite_multicolorEnablingOrder_succ_lt`,
  `Papers.arxiv_2604_20962.lt_threshold_of_prime_of_forall_multicolorEnablingOrder_eq`,
  `Papers.arxiv_2604_20962.not_exists_uniform_threshold_multicolorEnablingOrder`,
  `Papers.arxiv_2604_20962.multicolorEnablingOrder_four_three_le_nine`.
-/

public section

open SimpleGraph
open scoped BigOperators

namespace Papers.arxiv_2604_20962

/-! ### 1. Inverse minimax clique-mass sum and multicolor lower bound -/

section LowerBound

private lemma four_le_inv_add_inv_of_add_le_one {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hxy : x + y ≤ 1) :
    4 ≤ x⁻¹ + y⁻¹ := by
  have hprod : 0 < x * y := mul_pos hx hy
  have hmul : (x⁻¹ + y⁻¹) * (x * y) = x + y := by
    calc
      (x⁻¹ + y⁻¹) * (x * y) = x⁻¹ * x * y + y⁻¹ * y * x := by ring
      _ = x + y := by
        rw [inv_mul_cancel₀ hx.ne', inv_mul_cancel₀ hy.ne']
        ring
  have h4 : 4 * (x * y) ≤ x + y := by
    nlinarith [sq_nonneg (x - y), sq_nonneg (x + y)]
  exact le_of_mul_le_mul_right (hmul ▸ h4) hprod

/-- For $r, k \ge 2$ and any $r$-edge-labeling $C$ of the complete graph on a nonempty finite
vertex type $V$ in which each color $i$ covers every vertex $v$ with a monochromatic $k$-clique
$S_i(v)$, the minimax clique masses $\delta_i$ of $\mathcal{C}_i = \{S_i(v) : v \in V\}$ satisfy
$2r \le \sum_{i = 1}^r \delta_i^{-1}$. -/
theorem two_mul_le_sum_inv_minimaxCliqueMass {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {r k : ℕ} (hr : 2 ≤ r) (hk : 2 ≤ k) {C : TopEdgeLabeling V (Fin r)}
    {S : Fin r → V → Finset V}
    (hS : ∀ i v, v ∈ S i v ∧ (C.labelGraph i).IsNClique k (S i v)) :
    2 * (r : ℝ) ≤
      ∑ i : Fin r,
        (minimaxCliqueMass (Finset.univ.image (S i)) (Finset.univ_nonempty.image (S i)))⁻¹ := by
  let δ : Fin r → ℝ := fun i ↦
    minimaxCliqueMass (Finset.univ.image (S i)) (Finset.univ_nonempty.image (S i))
  have hk1 : 1 ≤ k := by omega
  have hδ_pos : ∀ i : Fin r, 0 < δ i := fun i ↦ by
    refine minimaxCliqueMass_pos (Finset.univ_nonempty.image (S i)) hk1 fun X hX ↦ ?_
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hX
    exact (hS i v).2.card_eq
  have hpair : ∀ i j : Fin r,
      (if i = j then (0 : ℝ) else 4) ≤ if i = j then 0 else (δ i)⁻¹ + (δ j)⁻¹ := fun i j ↦ by
    by_cases hij : i = j
    · simp [hij]
    · simp only [hij, ↓reduceIte]
      have hdisj : Disjoint (C.labelGraph i) (C.labelGraph j) :=
        EdgeLabeling.pairwise_disjoint_labelGraph hij
      have hsum : δ i + δ j ≤ 1 :=
        minimaxCliqueMass_add_le_one_of_disjoint hdisj hk hk (hS i) (hS j)
      exact four_le_inv_add_inv_of_add_le_one (hδ_pos i) (hδ_pos j) hsum
  have hdouble :
      (∑ i : Fin r, ∑ j : Fin r, (if i = j then (0 : ℝ) else 4)) ≤
        ∑ i : Fin r, ∑ j : Fin r, (if i = j then (0 : ℝ) else (δ i)⁻¹ + (δ j)⁻¹) :=
    Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hpair i j
  have hlhs :
      (∑ i : Fin r, ∑ j : Fin r, (if i = j then (0 : ℝ) else 4)) =
        4 * (r : ℝ) * ((r : ℝ) - 1) := by
    have hrow : ∀ i : Fin r, (∑ j : Fin r, (if i = j then (0 : ℝ) else 4)) = 4 * ((r : ℝ) - 1) :=
      fun i ↦ by
        have hpt : ∀ j : Fin r,
            (if i = j then (0 : ℝ) else 4) = 4 - if i = j then (4 : ℝ) else 0 := fun j ↦ by
          by_cases hij : i = j <;> simp [hij]
        simp_rw [hpt, Finset.sum_sub_distrib]
        simp
        ring
    simp_rw [hrow]
    simp
    ring
  have hrhs :
      (∑ i : Fin r, ∑ j : Fin r, (if i = j then (0 : ℝ) else (δ i)⁻¹ + (δ j)⁻¹)) =
        2 * ((r : ℝ) - 1) * ∑ i : Fin r, (δ i)⁻¹ := by
    have hpt : ∀ i j : Fin r,
        (if i = j then (0 : ℝ) else (δ i)⁻¹ + (δ j)⁻¹) =
          (δ i)⁻¹ + (δ j)⁻¹ - if i = j then 2 * (δ i)⁻¹ else 0 := fun i j ↦ by
      by_cases hij : i = j
      · subst hij
        simp
        ring
      · simp [hij]
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    ring
  rw [hlhs, hrhs] at hdouble
  have hr_gt_one : (1 : ℝ) < r := by exact_mod_cast (show 1 < r by omega)
  nlinarith

private lemma two_mul_r_mul_sum_lt_le {r : ℕ} (α : Fin r → ℝ) :
    2 * (r : ℝ) *
        (∑ q ∈ Finset.univ.filter (fun q : Fin r × Fin r ↦ q.1 < q.2), α q.1 * α q.2) ≤
      ((r : ℝ) - 1) * (∑ i : Fin r, α i) ^ 2 := by
  let Sα : ℝ := ∑ i : Fin r, α i
  have hswap :
      (∑ q ∈ Finset.univ.filter (fun q : Fin r × Fin r ↦ q.2 < q.1), α q.1 * α q.2) =
        ∑ q ∈ Finset.univ.filter (fun q : Fin r × Fin r ↦ q.1 < q.2), α q.1 * α q.2 := by
    refine Finset.sum_equiv (Equiv.prodComm (Fin r) (Fin r)) (fun q ↦ by simp) fun q _ ↦ ?_
    exact mul_comm (α q.1) (α q.2)
  have hsq_decomp :
      Sα ^ 2 =
        2 * (∑ q ∈ Finset.univ.filter (fun q : Fin r × Fin r ↦ q.1 < q.2), α q.1 * α q.2) +
          ∑ i : Fin r, α i ^ 2 := by
    have hprod_sum : Sα ^ 2 = ∑ q : Fin r × Fin r, α q.1 * α q.2 := by
      dsimp only [Sα]
      rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
      rfl
    have hsplit : ∀ q : Fin r × Fin r,
        α q.1 * α q.2 =
          (if q.1 < q.2 then α q.1 * α q.2 else 0) +
            (if q.2 < q.1 then α q.1 * α q.2 else 0) +
            (if q.1 = q.2 then α q.1 * α q.2 else 0) := fun q ↦ by
      rcases lt_trichotomy q.1 q.2 with hlt | heq | hgt
      · simp [hlt, hlt.ne, asymm hlt]
      · simp [heq]
      · simp [hgt, hgt.ne', asymm hgt]
    have hdiag :
        (∑ q : Fin r × Fin r, if q.1 = q.2 then α q.1 * α q.2 else 0) =
          ∑ i : Fin r, α i ^ 2 := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [sq]
    rw [hprod_sum, Finset.sum_congr rfl fun q _ ↦ hsplit q, Finset.sum_add_distrib,
      Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter, hswap, hdiag]
    ring
  have hcs : Sα ^ 2 ≤ (r : ℝ) * ∑ i : Fin r, α i ^ 2 := by
    rcases eq_or_ne r 0 with rfl | hr0
    · simp [Sα]
    · have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr0)
      have hvar_nonneg : 0 ≤ ∑ i : Fin r, ((r : ℝ) * α i - Sα) ^ 2 :=
        Finset.sum_nonneg fun i _ ↦ sq_nonneg _
      have hvar_eq :
          (∑ i : Fin r, ((r : ℝ) * α i - Sα) ^ 2) =
            (r : ℝ) * ((r : ℝ) * (∑ i : Fin r, α i ^ 2) - Sα ^ 2) := by
        have hpt : ∀ i : Fin r,
            ((r : ℝ) * α i - Sα) ^ 2 =
              (r : ℝ) ^ 2 * α i ^ 2 - 2 * (r : ℝ) * Sα * α i + Sα ^ 2 := fun _ ↦ by ring
        simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        dsimp only [Sα]
        ring
      rw [hvar_eq] at hvar_nonneg
      nlinarith
  nlinarith

/-- Any multicolor $k$-enabling `Fin r`-edge-labeling on a finite vertex type $V$ with $r, k \ge 2$
satisfies $2rk - 2r(r - 1) \le |V|$ in $\mathbb{Z}$. -/
theorem TopEdgeLabeling.IsMulticolorEnabling.two_mul_sub_le_card {V : Type*} [Fintype V]
    {r k : ℕ} (hr : 2 ≤ r) (hk : 2 ≤ k) {C : TopEdgeLabeling V (Fin r)}
    (hC : TopEdgeLabeling.IsMulticolorEnabling C k) :
    2 * (r : ℤ) * (k : ℤ) - 2 * (r : ℤ) * ((r : ℤ) - 1) ≤ (Fintype.card V : ℤ) := by
  classical
  have : Nonempty V := hC.nonempty
  have hk1 : 1 ≤ k := by omega
  choose S hS using fun i : Fin r ↦ fun v : V ↦ hC.exists_isNClique i v
  let 𝓒 : Fin r → Finset (Finset V) := fun i ↦ Finset.univ.image (S i)
  have h𝓒_ne : ∀ i : Fin r, (𝓒 i).Nonempty := fun i ↦ Finset.univ_nonempty.image (S i)
  have hcard : ∀ (i : Fin r), ∀ X ∈ 𝓒 i, X.card = k := fun i X hX ↦ by
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hX
    exact (hS i v).2.card_eq
  have hcliq : ∀ (i : Fin r), ∀ X ∈ 𝓒 i, (C.labelGraph i).IsClique X := fun i X hX ↦ by
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hX
    exact (hS i v).2.isClique
  have hmem_ne : ∀ (i : Fin r), ∀ X ∈ 𝓒 i, X.Nonempty := fun i X hX ↦
    Finset.card_pos.mp (by rw [hcard i X hX]; omega)
  let δ : Fin r → ℝ := fun i ↦ minimaxCliqueMass (𝓒 i) (h𝓒_ne i)
  let α : Fin r → ℝ := fun i ↦ (δ i)⁻¹
  have hδ_pos : ∀ i : Fin r, 0 < δ i := fun i ↦
    minimaxCliqueMass_pos (h𝓒_ne i) hk1 (hcard i)
  have hα_pos : ∀ i : Fin r, 0 < α i := fun i ↦ inv_pos.mpr (hδ_pos i)
  choose μ hμ hload using fun i : Fin r ↦
    exists_isProbDist_vertexCliqueLoad_le_minimaxCliqueMass (h𝓒_ne i) (hmem_ne i)
  let Y : Fin r → V → ℝ := fun i v ↦ α i * vertexCliqueLoad (μ i) v
  have hY_nonneg : ∀ (i : Fin r) (v : V), 0 ≤ Y i v := fun i v ↦
    mul_nonneg (hα_pos i).le (vertexCliqueLoad_nonneg (hμ i).nonneg v)
  have hY_le_one : ∀ (i : Fin r) (v : V), Y i v ≤ 1 := fun i v ↦ by
    calc
      Y i v ≤ α i * δ i := mul_le_mul_of_nonneg_left (hload i v) (hα_pos i).le
      _ = 1 := inv_mul_cancel₀ (hδ_pos i).ne'
  let Sα : ℝ := ∑ i : Fin r, α i
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hsum_α : 2 * (r : ℝ) ≤ Sα := two_mul_le_sum_inv_minimaxCliqueMass hr hk hS
  have hSα_pos : 0 < Sα := (mul_pos zero_lt_two hr_pos).trans_le hsum_α
  let p : ℝ := 2 * (r : ℝ) / Sα
  have hp_pos : 0 < p := div_pos (mul_pos zero_lt_two hr_pos) hSα_pos
  have hp_le_one : p ≤ 1 := (div_le_one hSα_pos).mpr hsum_α
  have hp_mul_Sα : p * Sα = 2 * (r : ℝ) := div_mul_cancel₀ (2 * (r : ℝ)) hSα_pos.ne'
  let P : Finset (Fin r × Fin r) := Finset.univ.filter (fun q : Fin r × Fin r ↦ q.1 < q.2)
  have hv_ineq : ∀ v : V,
      0 ≤ (∑ q ∈ P, (p * Y q.1 v) * (p * Y q.2 v)) - (∑ i : Fin r, p * Y i v) + 1 := fun v ↦
    sum_lt_mul_sub_sum_add_one_nonneg fun i ↦
      ⟨mul_nonneg hp_pos.le (hY_nonneg i v),
        (mul_le_mul hp_le_one (hY_le_one i v) (hY_nonneg i v) zero_le_one).trans_eq (one_mul 1)⟩
  have hsum_v : 0 ≤ ∑ v : V,
      ((∑ q ∈ P, (p * Y q.1 v) * (p * Y q.2 v)) - (∑ i : Fin r, p * Y i v) + 1) :=
    Finset.sum_nonneg fun v _ ↦ hv_ineq v
  have hsum_first :
      (∑ v : V, ∑ i : Fin r, p * Y i v) = 2 * (r : ℝ) * (k : ℝ) := by
    rw [Finset.sum_comm]
    have hcol : ∀ i : Fin r, (∑ v : V, p * Y i v) = p * (k : ℝ) * α i := fun i ↦ by
      dsimp only [Y]
      simp_rw [← mul_assoc, ← Finset.mul_sum, sum_vertexCliqueLoad_eq (hμ i) (hcard i)]
      ring
    simp_rw [hcol, ← Finset.mul_sum]
    change p * (k : ℝ) * Sα = 2 * (r : ℝ) * (k : ℝ)
    calc
      p * (k : ℝ) * Sα = (p * Sα) * (k : ℝ) := by ring
      _ = 2 * (r : ℝ) * (k : ℝ) := by rw [hp_mul_Sα]
  have hsum_second :
      (∑ v : V, ∑ q ∈ P, (p * Y q.1 v) * (p * Y q.2 v)) ≤
        p ^ 2 * ∑ q ∈ P, α q.1 * α q.2 := by
    rw [Finset.sum_comm]
    have hpair_le : ∀ q ∈ P,
        (∑ v : V, (p * Y q.1 v) * (p * Y q.2 v)) ≤ p ^ 2 * (α q.1 * α q.2) := fun q hq ↦ by
      have hne : q.1 ≠ q.2 := (Finset.mem_filter.mp hq).2.ne
      have hdisj : Disjoint (C.labelGraph q.1) (C.labelGraph q.2) :=
        EdgeLabeling.pairwise_disjoint_labelGraph hne
      have hpt : ∀ v : V,
          (p * Y q.1 v) * (p * Y q.2 v) =
            (p ^ 2 * (α q.1 * α q.2)) *
              (vertexCliqueLoad (μ q.1) v * vertexCliqueLoad (μ q.2) v) := fun _ ↦ by
        dsimp only [Y]
        ring
      simp_rw [hpt, ← Finset.mul_sum]
      have hinner := sum_mul_vertexCliqueLoad_le_one_of_disjoint hdisj
        (hcliq q.1) (hcliq q.2) (hμ q.1) (hμ q.2)
      have hcoeff_nonneg : 0 ≤ p ^ 2 * (α q.1 * α q.2) :=
        mul_nonneg (sq_nonneg p) (mul_nonneg (hα_pos q.1).le (hα_pos q.2).le)
      calc
        (p ^ 2 * (α q.1 * α q.2)) *
            (∑ v : V, vertexCliqueLoad (μ q.1) v * vertexCliqueLoad (μ q.2) v)
            ≤ (p ^ 2 * (α q.1 * α q.2)) * 1 :=
              mul_le_mul_of_nonneg_left hinner hcoeff_nonneg
        _ = p ^ 2 * (α q.1 * α q.2) := mul_one _
    calc
      (∑ q ∈ P, ∑ v : V, (p * Y q.1 v) * (p * Y q.2 v))
          ≤ ∑ q ∈ P, p ^ 2 * (α q.1 * α q.2) := Finset.sum_le_sum hpair_le
      _ = p ^ 2 * ∑ q ∈ P, α q.1 * α q.2 := (Finset.mul_sum _ _ _).symm
  have hquad_bound : p ^ 2 * (∑ q ∈ P, α q.1 * α q.2) ≤ 2 * (r : ℝ) * ((r : ℝ) - 1) := by
    have hcs := two_mul_r_mul_sum_lt_le α
    have hmul :
        2 * (r : ℝ) * (p ^ 2 * ∑ q ∈ P, α q.1 * α q.2) ≤
          ((r : ℝ) - 1) * (p * Sα) ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hcs (sq_nonneg p)
      dsimp only [P, Sα] at h1 ⊢
      linarith [show p ^ 2 * (((r : ℝ) - 1) * Sα ^ 2) = ((r : ℝ) - 1) * (p * Sα) ^ 2 by ring,
        show p ^ 2 * (2 * (r : ℝ) * ∑ q ∈ P, α q.1 * α q.2) =
          2 * (r : ℝ) * (p ^ 2 * ∑ q ∈ P, α q.1 * α q.2) by ring]
    rw [hp_mul_Sα] at hmul
    nlinarith
  have hreal :
      2 * (r : ℝ) * (k : ℝ) - 2 * (r : ℝ) * ((r : ℝ) - 1) ≤ (Fintype.card V : ℝ) := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one] at hsum_v
    linarith
  exact_mod_cast hreal

/-- For all $r, k \ge 2$, the minimum order of an $r$-edge-colored $k$-enabling complete graph
satisfies $2rk - 2r(r - 1) \le \mathrm{multicolorEnablingOrder}(r, k)$ in $\mathbb{Z}$. -/
theorem two_mul_sub_le_multicolorEnablingOrder {r k : ℕ} (hr : 2 ≤ r) (hk : 2 ≤ k) :
    2 * (r : ℤ) * (k : ℤ) - 2 * (r : ℤ) * ((r : ℤ) - 1) ≤
      (multicolorEnablingOrder r k : ℤ) := by
  obtain ⟨C, hC⟩ :=
    exists_isMulticolorEnabling_multicolorEnablingOrder (r := r) (k := k) (by omega) (by omega)
  simpa using hC.two_mul_sub_le_card hr hk

/-- Natural-number specialization of `two_mul_sub_le_multicolorEnablingOrder` when $r - 1 \le k$
(so the subtraction $2rk - 2r(r - 1)$ is non-truncating in $\mathbb{N}$). -/
theorem two_mul_sub_le_multicolorEnablingOrder_nat {r k : ℕ} (hr : 2 ≤ r) (hk : 2 ≤ k)
    (hrk : r - 1 ≤ k) :
    2 * r * k - 2 * r * (r - 1) ≤ multicolorEnablingOrder r k := by
  have h := two_mul_sub_le_multicolorEnablingOrder hr hk
  have hle : 2 * r * (r - 1) ≤ 2 * r * k := Nat.mul_le_mul_left (2 * r) hrk
  have hr1 : 1 ≤ r := by omega
  zify [hle, hr1]
  exact h

end LowerBound

/-! ### 2. Biregular construction, multicolor upper bound, and two-sided theorem -/

section UpperBound

/-- Explicit $(k - 1)$-biregular `Fin r`-edge-labeling of the complete graph on
`Fin r × Bool × Fin (k - 1)` ($2r(k - 1)$ vertices): edges within the $i$-th block
`{i} × Bool × Fin (k - 1)` receive color $i$, while edges between distinct blocks $i \ne j$ receive
color $\min(i, j)$ when their `Bool` coordinates agree and $\max(i, j)$ when they differ. -/
def biregularMulticolorLabeling (r k : ℕ) :
    TopEdgeLabeling (Fin r × Bool × Fin (k - 1)) (Fin r) :=
  EdgeLabeling.mk
    (fun u w _ ↦
      if u.1 = w.1 then u.1
      else if u.2.1 = w.2.1 then min u.1 w.1
      else max u.1 w.1)
    (fun u w _ ↦ by
      by_cases h1 : w.1 = u.1
      · simp [h1]
      · have h1' : u.1 ≠ w.1 := Ne.symm h1
        by_cases h2 : w.2.1 = u.2.1
        · simp [h1, h1', h2, min_comm]
        · have h2' : u.2.1 ≠ w.2.1 := Ne.symm h2
          simp [h1, h1', h2, h2', max_comm])

/-- Definitional unfolding of `Papers.arxiv_2604_20962.biregularMulticolorLabeling`. -/
theorem biregularMulticolorLabeling_def (r k : ℕ) :
    biregularMulticolorLabeling r k =
      EdgeLabeling.mk
        (fun u w _ ↦
          if u.1 = w.1 then u.1
          else if u.2.1 = w.2.1 then min u.1 w.1
          else max u.1 w.1)
        (fun u w _ ↦ by
          by_cases h1 : w.1 = u.1
          · simp [h1]
          · have h1' : u.1 ≠ w.1 := Ne.symm h1
            by_cases h2 : w.2.1 = u.2.1
            · simp [h1, h1', h2, min_comm]
            · have h2' : u.2.1 ≠ w.2.1 := Ne.symm h2
              simp [h1, h1', h2, h2', max_comm]) := by
  rfl

@[simp, grind =]
theorem biregularMulticolorLabeling_get {r k : ℕ}
    (u w : Fin r × Bool × Fin (k - 1)) (h : u ≠ w) :
    (biregularMulticolorLabeling r k).get u w h =
      if u.1 = w.1 then u.1
      else if u.2.1 = w.2.1 then min u.1 w.1
      else max u.1 w.1 := by
  exact EdgeLabeling.get_mk _ _ u w h

/-- For all $r, k \ge 2$, the $(k - 1)$-biregular complete edge-labeling
`biregularMulticolorLabeling r k` on $2r(k - 1)$ vertices is multicolor $k$-enabling. -/
theorem isMulticolorEnabling_biregularMulticolorLabeling {r k : ℕ} (hr : 2 ≤ r) (hk : 2 ≤ k) :
    TopEdgeLabeling.IsMulticolorEnabling (biregularMulticolorLabeling r k) k := by
  rw [TopEdgeLabeling.isMulticolorEnabling_iff]
  refine ⟨⟨(⟨0, Nat.zero_lt_of_lt hr⟩, false, ⟨0, by omega⟩)⟩, fun c ⟨i, b₁, x₁⟩ ↦ ?_⟩
  let b₂ : Bool := if c < i then b₁ else !b₁
  let emb : Fin (k - 1) ↪ Fin r × Bool × Fin (k - 1) :=
    ⟨fun x ↦ (c, b₂, x), fun x y h ↦ congrArg (fun z ↦ z.2.2) h⟩
  have hemb : ∀ x : Fin (k - 1), emb x = (c, b₂, x) := fun _ ↦ rfl
  have hu_notMem : (i, b₁, x₁) ∉ Finset.univ.map emb := by
    intro hmem
    rcases Finset.mem_map.mp hmem with ⟨x, -, heq⟩
    rw [hemb] at heq
    have hi : c = i := congrArg Prod.fst heq
    have hb : b₂ = b₁ := congrArg (fun z ↦ z.2.1) heq
    subst hi
    dsimp only [b₂] at hb
    simp at hb
  have hedge : ∀ x : Fin (k - 1), ∀ hne : (i, b₁, x₁) ≠ emb x,
      (biregularMulticolorLabeling r k).get (i, b₁, x₁) (emb x) hne = c := fun x hne ↦ by
    rw [biregularMulticolorLabeling_get]
    simp only [hemb]
    rcases lt_trichotomy c i with hlt | rfl | hgt
    · have hne_ci : i ≠ c := hlt.ne'
      simp [hne_ci, b₂, hlt, min_eq_right hlt.le]
    · simp
    · have hne_ci : i ≠ c := hgt.ne
      have hnot_lt : ¬ c < i := asymm hgt
      have hb_ne : b₁ ≠ !b₁ := by cases b₁ <;> decide
      simp [hne_ci, b₂, hnot_lt, hb_ne, max_eq_right hgt.le]
  refine ⟨insert (i, b₁, x₁) (Finset.univ.map emb), Finset.mem_insert_self _ _, ?_, ?_⟩
  · intro z₁ hz₁ z₂ hz₂ hne
    rw [TopEdgeLabeling.labelGraph_adj]
    refine ⟨hne, ?_⟩
    rcases Finset.mem_insert.mp hz₁ with rfl | hz₁_map <;>
      rcases Finset.mem_insert.mp hz₂ with rfl | hz₂_map
    · exact False.elim (hne rfl)
    · rcases Finset.mem_map.mp hz₂_map with ⟨x, -, rfl⟩
      exact hedge x hne
    · rcases Finset.mem_map.mp hz₁_map with ⟨x, -, rfl⟩
      rw [EdgeLabeling.get_comm]
      exact hedge x hne.symm
    · rcases Finset.mem_map.mp hz₁_map with ⟨x, -, rfl⟩
      rcases Finset.mem_map.mp hz₂_map with ⟨y, -, rfl⟩
      rw [biregularMulticolorLabeling_get]
      simp [hemb]
  · rw [Finset.card_insert_of_notMem hu_notMem, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    omega

/-- For all $r, k \ge 2$, the minimum order of an $r$-edge-colored $k$-enabling complete graph
satisfies $\mathrm{multicolorEnablingOrder}(r, k) \le 2r(k - 1)$. -/
theorem multicolorEnablingOrder_le_two_mul_mul_sub_one {r k : ℕ} (hr : 2 ≤ r) (hk : 2 ≤ k) :
    multicolorEnablingOrder r k ≤ 2 * r * (k - 1) := by
  have hle :=
    (isMulticolorEnabling_biregularMulticolorLabeling hr hk).multicolorEnablingOrder_le_card
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at hle
  linarith

/-- For all integers $r, k \ge 2$, the minimum order $\mathrm{multicolorEnablingOrder}(r, k)$ of
an $r$-edge-colored $k$-enabling complete graph satisfies
$2rk - 2r(r - 1) \le \mathrm{multicolorEnablingOrder}(r, k) \le 2r(k - 1)$. -/
theorem multicolorEnablingOrder_bounds {r k : ℕ} (hr : 2 ≤ r) (hk : 2 ≤ k) :
    2 * (r : ℤ) * (k : ℤ) - 2 * (r : ℤ) * ((r : ℤ) - 1) ≤
      (multicolorEnablingOrder r k : ℤ) ∧
    (multicolorEnablingOrder r k : ℤ) ≤ 2 * (r : ℤ) * ((k : ℤ) - 1) := by
  refine ⟨two_mul_sub_le_multicolorEnablingOrder hr hk, ?_⟩
  have hle := multicolorEnablingOrder_le_two_mul_mul_sub_one hr hk
  have hk1 : 1 ≤ k := by omega
  zify [hk1] at hle
  exact hle

end UpperBound

/-! ### 3. Affine-plane slope construction, threshold necessity, and concrete witnesses -/

section AffinePlane

/-- Affine-plane projective-slope edge-labeling of the complete graph on `ZMod p × ZMod p` with
palette `Option (ZMod p)` ($p + 1$ colors): horizontal pairs $u_2 = w_2$ receive color `none`
(slope $\infty$), and non-horizontal pairs receive `some ((u.1 - w.1) / (u.2 - w.2))`. -/
noncomputable def affineSlopeLabeling (p : ℕ) [Fact p.Prime] :
    TopEdgeLabeling (ZMod p × ZMod p) (Option (ZMod p)) :=
  EdgeLabeling.mk
    (fun u w _ ↦ if u.2 = w.2 then none else some ((u.1 - w.1) / (u.2 - w.2)))
    (fun u w _ ↦ by
      by_cases h : w.2 = u.2
      · simp [h]
      · have h' : u.2 ≠ w.2 := Ne.symm h
        simp only [h, h', ↓reduceIte, Option.some.injEq]
        have hnum : w.1 - u.1 = -(u.1 - w.1) := (neg_sub u.1 w.1).symm
        have hden : w.2 - u.2 = -(u.2 - w.2) := (neg_sub u.2 w.2).symm
        rw [hnum, hden, neg_div_neg_eq])

/-- Definitional unfolding of `Papers.arxiv_2604_20962.affineSlopeLabeling`. -/
theorem affineSlopeLabeling_def (p : ℕ) [Fact p.Prime] :
    affineSlopeLabeling p =
      EdgeLabeling.mk
        (fun u w _ ↦ if u.2 = w.2 then none else some ((u.1 - w.1) / (u.2 - w.2)))
        (fun u w _ ↦ by
          by_cases h : w.2 = u.2
          · simp [h]
          · have h' : u.2 ≠ w.2 := Ne.symm h
            simp only [h, h', ↓reduceIte, Option.some.injEq]
            have hnum : w.1 - u.1 = -(u.1 - w.1) := (neg_sub u.1 w.1).symm
            have hden : w.2 - u.2 = -(u.2 - w.2) := (neg_sub u.2 w.2).symm
            rw [hnum, hden, neg_div_neg_eq]) := by
  rfl

@[simp, grind =]
theorem affineSlopeLabeling_get (p : ℕ) [Fact p.Prime]
    (u w : ZMod p × ZMod p) (h : u ≠ w) :
    (affineSlopeLabeling p).get u w h =
      if u.2 = w.2 then none else some ((u.1 - w.1) / (u.2 - w.2)) := by
  exact EdgeLabeling.get_mk _ _ u w h

/-- For every prime $p$, the $(p + 1)$-color affine-plane slope labeling on `ZMod p × ZMod p` is
multicolor $p$-enabling, with affine lines supplying the monochromatic $p$-cliques through every
point in every slope direction. -/
theorem isMulticolorEnabling_affineSlopeLabeling (p : ℕ) [Fact p.Prime] :
    TopEdgeLabeling.IsMulticolorEnabling (affineSlopeLabeling p) p := by
  rw [TopEdgeLabeling.isMulticolorEnabling_iff]
  refine ⟨⟨(0, 0)⟩, fun c ⟨x, y⟩ ↦ ?_⟩
  cases c with
  | none =>
    let emb : ZMod p ↪ ZMod p × ZMod p :=
      ⟨fun n ↦ (x + n, y), fun n₁ n₂ h ↦ add_left_cancel (congrArg Prod.fst h)⟩
    have hemb : ∀ n : ZMod p, emb n = (x + n, y) := fun _ ↦ rfl
    refine ⟨Finset.univ.map emb, ?_, ?_, ?_⟩
    · refine Finset.mem_map.mpr ⟨0, Finset.mem_univ 0, ?_⟩
      simp [hemb]
    · intro z₁ hz₁ z₂ hz₂ hne
      rcases Finset.mem_map.mp hz₁ with ⟨n₁, -, rfl⟩
      rcases Finset.mem_map.mp hz₂ with ⟨n₂, -, rfl⟩
      rw [TopEdgeLabeling.labelGraph_adj]
      refine ⟨hne, ?_⟩
      rw [affineSlopeLabeling_get]
      simp [hemb]
    · simp [ZMod.card p]
  | some m =>
    let emb : ZMod p ↪ ZMod p × ZMod p :=
      ⟨fun n ↦ (x + m * n, y + n), fun n₁ n₂ h ↦ add_left_cancel (congrArg Prod.snd h)⟩
    have hemb : ∀ n : ZMod p, emb n = (x + m * n, y + n) := fun _ ↦ rfl
    refine ⟨Finset.univ.map emb, ?_, ?_, ?_⟩
    · refine Finset.mem_map.mpr ⟨0, Finset.mem_univ 0, ?_⟩
      simp [hemb]
    · intro z₁ hz₁ z₂ hz₂ hne
      rcases Finset.mem_map.mp hz₁ with ⟨n₁, -, rfl⟩
      rcases Finset.mem_map.mp hz₂ with ⟨n₂, -, rfl⟩
      have hn : n₁ ≠ n₂ := fun h ↦ hne (congrArg emb h)
      have hy_ne : y + n₁ ≠ y + n₂ := fun h ↦ hn (add_left_cancel h)
      have hsub_ne : n₁ - n₂ ≠ 0 := sub_ne_zero.mpr hn
      rw [TopEdgeLabeling.labelGraph_adj]
      refine ⟨hne, ?_⟩
      rw [affineSlopeLabeling_get]
      simp only [hemb, hy_ne, ↓reduceIte, Option.some.injEq]
      have hnum : (x + m * n₁) - (x + m * n₂) = m * (n₁ - n₂) := by ring
      have hden : (y + n₁) - (y + n₂) = n₁ - n₂ := by ring
      rw [hnum, hden, mul_div_cancel_right₀ m hsub_ne]
    · simp [ZMod.card p]

/-- For every prime $p$, the affine-plane slope coloring yields
$\mathrm{multicolorEnablingOrder}(p + 1, p) \le p^2$. -/
theorem multicolorEnablingOrder_succ_le_sq_of_prime {p : ℕ} (hp : p.Prime) :
    multicolorEnablingOrder (p + 1) p ≤ p ^ 2 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hle :=
    (@isMulticolorEnabling_affineSlopeLabeling p ⟨hp⟩).multicolorEnablingOrder_le_card
  simpa [sq, ZMod.card p, Nat.add_comm] using hle

/-- For every prime $p$, $\mathrm{multicolorEnablingOrder}(p + 1, p)$ is strictly smaller than the
biregular upper bound $2(p + 1)(p - 1)$. -/
theorem multicolorEnablingOrder_succ_lt_of_prime {p : ℕ} (hp : p.Prime) :
    multicolorEnablingOrder (p + 1) p < 2 * (p + 1) * (p - 1) := by
  have hle := multicolorEnablingOrder_succ_le_sq_of_prime hp
  have hp2 : 2 ≤ p := hp.two_le
  have hlt : p ^ 2 < 2 * (p + 1) * (p - 1) := by
    zify [show 1 ≤ p by omega]
    nlinarith
  exact hle.trans_lt hlt

/-- There are infinitely many positive integers $k$ for which
$\mathrm{multicolorEnablingOrder}(k + 1, k) < 2(k + 1)(k - 1)$. -/
theorem infinite_multicolorEnablingOrder_succ_lt :
    {k : ℕ | multicolorEnablingOrder (k + 1) k < 2 * (k + 1) * (k - 1)}.Infinite :=
  Nat.infinite_setOfPred_prime.mono fun _ hp ↦ multicolorEnablingOrder_succ_lt_of_prime hp

/-- If $p$ is prime and $\mathrm{multicolorEnablingOrder}(p + 1, k) = 2(p + 1)(k - 1)$ holds for
all $k \ge k_0$, then the threshold $k_0$ must satisfy $p < k_0$ (i.e. $k_0 \ge p + 1$). -/
theorem lt_threshold_of_prime_of_forall_multicolorEnablingOrder_eq {p k₀ : ℕ} (hp : p.Prime)
    (h : ∀ k ≥ k₀, multicolorEnablingOrder (p + 1) k = 2 * (p + 1) * (k - 1)) :
    p < k₀ := by
  by_contra! hle
  exact (multicolorEnablingOrder_succ_lt_of_prime hp).ne (h p hle)

/-- No single uniform threshold $k_0$ independent of the palette size $r$ can make
$\mathrm{multicolorEnablingOrder}(r, k) = 2r(k - 1)$ hold for all $r \ge 2$ and all $k \ge k_0$. -/
theorem not_exists_uniform_threshold_multicolorEnablingOrder :
    ¬ ∃ k₀ : ℕ, ∀ r ≥ 2, ∀ k ≥ k₀, multicolorEnablingOrder r k = 2 * r * (k - 1) := by
  rintro ⟨k₀, hk₀⟩
  obtain ⟨p, hp_ge, hp⟩ := Nat.exists_infinite_primes k₀
  have hr : p + 1 ≥ 2 := by
    have := hp.two_le
    omega
  have hlt := lt_threshold_of_prime_of_forall_multicolorEnablingOrder_eq hp (hk₀ (p + 1) hr)
  omega

/-- Concrete bounds $7 \le n_3(3) \le 12$ at $(r, k) = (3, 3)$, combining the trivial disjoint-star
lower bound $3(3 - 1) + 1 = 7$ with the $2$-biregular $12$-vertex construction. -/
theorem multicolorEnablingOrder_three_three_bounds :
    7 ≤ multicolorEnablingOrder 3 3 ∧ multicolorEnablingOrder 3 3 ≤ 12 := by
  refine ⟨?_, ?_⟩
  · simpa using trivial_multicolorEnablingOrder_lower_bound (r := 3) (k := 3) (by decide)
      (by decide)
  · simpa using multicolorEnablingOrder_le_two_mul_mul_sub_one (r := 3) (k := 3) (by decide)
      (by decide)

/-- Concrete affine-plane bound $n_4(3) \le 9 < 16$ at $(r, k) = (4, 3)$ on
$\mathbb{Z}_3 \times \mathbb{Z}_3$, strictly beating the $16$-vertex biregular construction. -/
theorem multicolorEnablingOrder_four_three_le_nine :
    multicolorEnablingOrder 4 3 ≤ 9 ∧ multicolorEnablingOrder 4 3 < 16 := by
  refine ⟨?_, ?_⟩
  · simpa using multicolorEnablingOrder_succ_le_sq_of_prime Nat.prime_three
  · simpa using multicolorEnablingOrder_succ_lt_of_prime Nat.prime_three

end AffinePlane

end Papers.arxiv_2604_20962

end

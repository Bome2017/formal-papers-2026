module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiawen Zhang, Jingming Zhu, "Quantitative
   decomposition and approximation for quasi-local operators", arXiv:2609.23004,
   https://arxiv.org/abs/2609.23004. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_23004/README.md.
-/

public import Papers.arxiv_2609_23004.Basic
public import Papers.arxiv_2609_23004.Operators
public import Papers.arxiv_2609_23004.MarkovKernel
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Finset.Sort

/-!
# Discrete Lawler–Sokal Cheeger Inequality and Lazy Markov Contraction

This module formalizes the discrete Lawler–Sokal Cheeger inequality relating the Cheeger
isoperimetric constant $\kappa$ of a reversible finite-support Markov kernel to the spectral gap
$\kappa^2 / 2$, the lazy Markov operator contraction estimate, and finite-propagation bounds for
its powers. All results are proved under standard Lean axioms.

## Main definitions and results

* `Papers.arxiv_2609_23004.ReversibleMarkovKernel.dirichlet_ge_cheeger_sq_finset`,
  `Papers.arxiv_2609_23004.ReversibleMarkovKernel.dirichlet_eq_inner_real`,
  `Papers.arxiv_2609_23004.ReversibleMarkovKernel.dirichlet_ge_cheeger_sq`,
  `Papers.arxiv_2609_23004.ReversibleMarkovKernel.spectral_gap_cheeger`:
  the discrete Lawler–Sokal Cheeger inequality and spectral gap bound.
* `Papers.arxiv_2609_23004.ReversibleMarkovKernel.lazyMarkovOp`,
  `Papers.arxiv_2609_23004.ReversibleMarkovKernel.adjoint_lazyMarkovOp`,
  `Papers.arxiv_2609_23004.ReversibleMarkovKernel.norm_lazyMarkovOp_comp_sub_stationaryProj_le`,
  `Papers.arxiv_2609_23004.ReversibleMarkovKernel.norm_lazyMarkovOp_pow_sub_stationaryProj_le`:
  lazy Markov operator contraction estimates.
* `Papers.arxiv_2609_23004.hasPropagationLE_id`,
  `Papers.arxiv_2609_23004.HasPropagationLE.comp`,
  `Papers.arxiv_2609_23004.HasPropagationLE.pow`,
  `Papers.arxiv_2609_23004.ReversibleMarkovKernel.hasPropagationLE_symMarkovOp`,
  `Papers.arxiv_2609_23004.ReversibleMarkovKernel.hasPropagationLE_lazyMarkovOp`,
  `Papers.arxiv_2609_23004.ReversibleMarkovKernel.hasPropagationLE_lazyMarkovOp_pow`:
  finite-propagation bounds for compositions and powers of lazy Markov operators.
-/

public section

open scoped ENNReal InnerProductSpace lp

namespace Papers.arxiv_2609_23004

universe u v

private theorem summable_of_finite_support {α β : Type*} [AddCommMonoid β] [TopologicalSpace β]
    {f : α → β} (hf : (Function.support f).Finite) : Summable f :=
  summable_of_ne_finset_zero (s := hf.toFinset) fun x hx ↦ by
    by_contra hne
    exact hx (hf.mem_toFinset.mpr hne)

namespace ReversibleMarkovKernel

variable {Y : Type u} (K : ReversibleMarkovKernel Y)

/-! ## Section 1: Discrete Lawler–Sokal Cheeger Inequality -/

private theorem fin_sum_indicator_sub {m : ℕ} (val : Fin (m + 1) → ℝ) (i : Fin (m + 1)) :
    (∑ k : Fin m, if (k : ℕ) < (i : ℕ) then val k.succ - val k.castSucc else 0) =
      val i - val 0 := by
  rcases i with ⟨n, hn⟩
  induction n with
  | zero =>
    simp
  | succ n ih =>
    have hn' : n < m := Nat.lt_of_succ_lt_succ hn
    have hsplit : ∀ k : Fin m,
        (if (k : ℕ) < n + 1 then val k.succ - val k.castSucc else 0) =
          (if (k : ℕ) < n then val k.succ - val k.castSucc else 0) +
            (if k = ⟨n, hn'⟩ then val ⟨n + 1, hn⟩ - val ⟨n, Nat.lt_succ_of_lt hn'⟩ else 0) := by
      intro k
      by_cases hlt : (k : ℕ) < n
      · have hne : k ≠ ⟨n, hn'⟩ := fun h ↦ by simp [h] at hlt
        simp [hlt, Nat.lt_succ_of_lt hlt, hne]
      · by_cases heq : k = ⟨n, hn'⟩
        · subst heq
          simp
        · have hne_nat : (k : ℕ) ≠ n := fun h ↦ heq (Fin.ext h)
          have hnot : ¬ (k : ℕ) < n + 1 := by omega
          simp [hlt, heq, hnot]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, ih (Nat.lt_succ_of_lt hn'), Finset.sum_ite_eq']
    simp

private theorem fin_sum_interval_sub {m : ℕ} (val : Fin (m + 1) → ℝ)
    (i j : Fin (m + 1)) :
    (∑ k : Fin m,
      if (j : ℕ) ≤ (k : ℕ) ∧ (k : ℕ) < (i : ℕ) then val k.succ - val k.castSucc else 0) =
      if (j : ℕ) < (i : ℕ) then val i - val j else 0 := by
  by_cases hji : (j : ℕ) < (i : ℕ)
  · simp only [hji, ↓reduceIte]
    have hadd : (∑ k : Fin m, if (k : ℕ) < (j : ℕ) then val k.succ - val k.castSucc else 0) +
        (∑ k : Fin m, if (j : ℕ) ≤ (k : ℕ) ∧ (k : ℕ) < (i : ℕ)
          then val k.succ - val k.castSucc else 0) =
        ∑ k : Fin m, if (k : ℕ) < (i : ℕ) then val k.succ - val k.castSucc else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hkj : (k : ℕ) < (j : ℕ)
      · have hki : (k : ℕ) < (i : ℕ) := hkj.trans hji
        have hnot : ¬ (j : ℕ) ≤ (k : ℕ) := not_le.mpr hkj
        simp [hkj, hki, hnot]
      · have hjk : (j : ℕ) ≤ (k : ℕ) := not_lt.mp hkj
        by_cases hki : (k : ℕ) < (i : ℕ) <;> simp [hkj, hjk, hki]
    have h1 := fin_sum_indicator_sub val j
    have h2 := fin_sum_indicator_sub val i
    linarith
  · simp only [hji, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hnot : ¬ ((j : ℕ) ≤ (k : ℕ) ∧ (k : ℕ) < (i : ℕ)) := by omega
    simp [hnot]

/-- Finite-support discrete Lawler–Sokal Cheeger inequality: for a nonnegative function
$h : Y \to \mathbb{R}$ supported on a finite set $S$ with $\nu(\{h > 0\}) \le \frac{1}{2} \nu(Y)$,
$$\frac{\kappa^2}{2} \sum_{x \in S} \nu(x) h(x)^2
  \le \frac{1}{2} \sum_{x, y} w(x, y) (h(x) - h(y))^2.$$ -/
theorem dirichlet_ge_cheeger_sq_finset {κ : ℝ} (hκ : K.HasCheegerLowerBound κ)
    (S : Finset Y) (h : Y → ℝ) (hnn : ∀ x, 0 ≤ h x) (hsupp : ∀ x, x ∉ S → h x = 0)
    (hhalf : K.nuSet {x : Y | 0 < h x} ≤ (1 / 2) * K.nuSet Set.univ) :
    (κ ^ 2 / 2) * (∑ x ∈ S, K.nu x * h x ^ 2) ≤
      (1 / 2) * ∑' x : Y, ∑' y : Y, K.edgeWeight x y * (h x - h y) ^ 2 := by
  classical
  let ϕ : Y → ℝ := fun x ↦ h x ^ 2
  have hϕ_nn : ∀ x, 0 ≤ ϕ x := fun x ↦ sq_nonneg (h x)
  have hϕ_supp : ∀ x, x ∉ S → ϕ x = 0 := fun x hx ↦ by simp [ϕ, hsupp x hx]
  let V : Finset ℝ := insert 0 (S.image ϕ)
  have h0V : (0 : ℝ) ∈ V := Finset.mem_insert_self 0 _
  have hV_pos : 0 < V.card := Finset.card_pos.mpr ⟨0, h0V⟩
  let m : ℕ := V.card - 1
  have hm : m + 1 = V.card := Nat.sub_add_cancel hV_pos
  let val : Fin (m + 1) ↪o ℝ := V.orderEmbOfFin hm.symm
  have hval_mem : ∀ i : Fin (m + 1), val i ∈ V := fun i ↦ Finset.orderEmbOfFin_mem V hm.symm i
  have hval_zero : val 0 = 0 := by
    have hge : 0 ≤ val 0 := by
      rcases Finset.mem_insert.mp (hval_mem 0) with h0 | himg
      · exact h0.symm.le
      · rcases Finset.mem_image.mp himg with ⟨x, -, hx⟩
        rw [← hx]
        exact hϕ_nn x
    have hle : val 0 ≤ 0 := by
      have hrange : (0 : ℝ) ∈ Set.range val := by
        rw [Finset.range_orderEmbOfFin]
        exact h0V
      rcases hrange with ⟨i, hi⟩
      rw [← hi]
      exact val.monotone (Fin.zero_le i)
    exact le_antisymm hle hge
  have hϕ_mem : ∀ x : Y, ϕ x ∈ V := fun x ↦ by
    by_cases hx : x ∈ S
    · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem ϕ hx)
    · rw [hϕ_supp x hx]; exact h0V
  have hidx_exists : ∀ x : Y, ∃ i : Fin (m + 1), val i = ϕ x := fun x ↦ by
    have : ϕ x ∈ Set.range val := by
      rw [Finset.range_orderEmbOfFin]
      exact hϕ_mem x
    exact this
  let idx : Y → Fin (m + 1) := fun x ↦ (hidx_exists x).choose
  have hidx : ∀ x : Y, val (idx x) = ϕ x := fun x ↦ (hidx_exists x).choose_spec
  let A : Fin m → Set Y := fun k ↦ {x : Y | val k.succ ≤ ϕ x}
  let Δ : Fin m → ℝ := fun k ↦ val k.succ - val k.castSucc
  have hΔ_pos : ∀ k : Fin m, 0 < Δ k := fun k ↦ sub_pos.mpr (val.strictMono k.castSucc_lt_succ)
  have hA_iff : ∀ k : Fin m, ∀ x : Y, x ∈ A k ↔ (k : ℕ) < (idx x : ℕ) := fun k x ↦ by
    change val k.succ ≤ ϕ x ↔ (k : ℕ) < (idx x : ℕ)
    rw [← hidx x, val.le_iff_le]
    exact ⟨fun h ↦ Nat.lt_of_succ_le h, fun h ↦ Nat.succ_le_of_lt h⟩
  have hA_half : ∀ k : Fin m, K.nuSet (A k) ≤ (1 / 2) * K.nuSet Set.univ := fun k ↦ by
    refine (K.nuSet_mono ?_).trans hhalf
    intro x hx
    have hpos : 0 < ϕ x := lt_of_lt_of_le
      (by rw [← hval_zero]; exact val.strictMono (Fin.succ_pos k)) hx
    have hne : h x ≠ 0 := fun h0 ↦ by simp [ϕ, h0] at hpos
    exact lt_of_le_of_ne (hnn x) hne.symm
  -- Layer-cake identity for M := ∑ x ∈ S, K.nu x * h x ^ 2
  let M : ℝ := ∑ x ∈ S, K.nu x * h x ^ 2
  have hM_eq : M = ∑ k : Fin m, Δ k * K.nuSet (A k) := by
    have hM_tsum : M = ∑' x : Y, K.nu x * ϕ x :=
      (tsum_eq_sum (s := S) fun x hx ↦ by rw [hsupp x hx]; ring).symm
    rw [hM_tsum]
    have hpoint : ∀ x : Y, K.nu x * ϕ x =
        ∑ k : Fin m, if x ∈ A k then Δ k * K.nu x else 0 := fun x ↦ by
      have h1 := fin_sum_indicator_sub val (idx x)
      rw [hidx x, hval_zero, sub_zero] at h1
      conv_lhs => rw [← h1]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hx : x ∈ A k
      · have hlt := (hA_iff k x).mp hx
        simp only [hx, hlt, ↓reduceIte, Δ]
        ring
      · have hnot : ¬ (k : ℕ) < (idx x : ℕ) := fun h ↦ hx ((hA_iff k x).mpr h)
        simp only [hx, hnot, ↓reduceIte, mul_zero]
    simp_rw [hpoint]
    rw [Summable.tsum_finsetSum (fun k _ ↦
      ((K.summable_nu_indicator (A k)).mul_left (Δ k)).congr fun x ↦ by
        by_cases hx : x ∈ A k
        · simp [hx]
        · simp [hx])]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [K.nuSet_def, ← tsum_mul_left]
    refine tsum_congr fun x ↦ ?_
    by_cases hx : x ∈ A k
    · simp [hx]
    · simp [hx]
  -- Finite box T containing all active edges
  let T : Finset Y := S ∪ S.biUnion (fun x ↦ (K.edgeWeight_finite_support x).toFinset)
  have hbox_zero : ∀ x y : Y, (x, y) ∉ T ×ˢ T →
      K.edgeWeight x y * |h x - h y| = 0 := fun x y hxy ↦ by
    by_contra hne
    have hw : K.edgeWeight x y ≠ 0 := fun h0 ↦ hne (by rw [h0, zero_mul])
    have hd : h x ≠ h y := fun heq ↦ hne (by simp [heq])
    have hxT : x ∈ T := by
      by_cases hxS : x ∈ S
      · exact Finset.mem_union_left _ hxS
      · have hyS : y ∈ S := by
          by_contra hyS
          exact hd (by rw [hsupp x hxS, hsupp y hyS])
        refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨y, hyS, ?_⟩)
        rw [Set.Finite.mem_toFinset, Function.mem_support, K.edgeWeight_symm y x]
        exact hw
    have hyT : y ∈ T := by
      by_cases hyS : y ∈ S
      · exact Finset.mem_union_left _ hyS
      · have hxS : x ∈ S := by
          by_contra hxS
          exact hd (by rw [hsupp x hxS, hsupp y hyS])
        refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x, hxS, ?_⟩)
        rw [Set.Finite.mem_toFinset, Function.mem_support]
        exact hw
    exact hxy (Finset.mem_product.mpr ⟨hxT, hyT⟩)
  -- Coarea identity for Q := (1 / 2) * ∑ p ∈ T ×ˢ T, w(p.1, p.2) * |ϕ p.1 - ϕ p.2|
  let Q : ℝ := (1 / 2) * ∑ p ∈ T ×ˢ T, K.edgeWeight p.1 p.2 * |ϕ p.1 - ϕ p.2|
  have hQ_eq : Q = ∑ k : Fin m, Δ k * K.edgeBoundary (A k) := by
    have hpos_part : ∀ x y : Y,
        K.edgeWeight x y * (if ϕ y < ϕ x then ϕ x - ϕ y else 0) =
          ∑ k : Fin m, if x ∈ A k ∧ y ∉ A k then Δ k * K.edgeWeight x y else 0 := fun x y ↦ by
      have h1 := fin_sum_interval_sub val (idx x) (idx y)
      have hlt : ((idx y : ℕ) < (idx x : ℕ)) ↔ ϕ y < ϕ x := by
        rw [← hidx x, ← hidx y, val.lt_iff_lt]
        rfl
      rw [hidx x, hidx y] at h1
      have h1' : (∑ k : Fin m,
          if x ∈ A k ∧ y ∉ A k then Δ k else 0) =
            if ϕ y < ϕ x then ϕ x - ϕ y else 0 := by
        have hcond : ∀ k : Fin m, (x ∈ A k ∧ y ∉ A k) ↔
            ((idx y : ℕ) ≤ (k : ℕ) ∧ (k : ℕ) < (idx x : ℕ)) := fun k ↦ by
          rw [hA_iff k x, hA_iff k y, not_lt, and_comm]
        have hif : (if (idx y : ℕ) < (idx x : ℕ) then ϕ x - ϕ y else 0) =
            if ϕ y < ϕ x then ϕ x - ϕ y else 0 := if_congr hlt rfl rfl
        rw [← hif, ← h1]
        refine Finset.sum_congr rfl fun k _ ↦ if_congr (hcond k) rfl rfl
      rw [← h1', Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs <;> ring
    have hcoarea_tsum : (∑' p : Y × Y,
        K.edgeWeight p.1 p.2 * (if ϕ p.2 < ϕ p.1 then ϕ p.1 - ϕ p.2 else 0)) =
        ∑ k : Fin m, Δ k * K.edgeBoundary (A k) := by
      simp_rw [hpos_part]
      rw [Summable.tsum_finsetSum (fun k _ ↦
        ((K.summable_edgeBoundary_prod (A k)).mul_left (Δ k)).congr fun p ↦ by
          by_cases hp : p.1 ∈ A k ∧ p.2 ∉ A k
          · simp [hp]
          · simp [hp])]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [K.edgeBoundary_eq_tsum_prod, ← tsum_mul_left]
      refine tsum_congr fun p ↦ ?_
      by_cases hp : p.1 ∈ A k ∧ p.2 ∉ A k
      · simp [hp]
      · simp [hp]
    have hbox_pos : (∑' p : Y × Y,
        K.edgeWeight p.1 p.2 * (if ϕ p.2 < ϕ p.1 then ϕ p.1 - ϕ p.2 else 0)) =
        ∑ p ∈ T ×ˢ T, K.edgeWeight p.1 p.2 * (if ϕ p.2 < ϕ p.1 then ϕ p.1 - ϕ p.2 else 0) := by
      refine tsum_eq_sum fun ⟨x, y⟩ hnot ↦ ?_
      have h0 := hbox_zero x y hnot
      have hϕ0 : K.edgeWeight x y * |ϕ x - ϕ y| = 0 := by
        have : |ϕ x - ϕ y| = |h x - h y| * (h x + h y) := by
          dsimp [ϕ]
          rw [show h x ^ 2 - h y ^ 2 = (h x - h y) * (h x + h y) by ring, abs_mul,
            abs_of_nonneg (add_nonneg (hnn x) (hnn y))]
        rw [this, ← mul_assoc, h0, zero_mul]
      by_cases hlt : ϕ y < ϕ x
      · simp only [hlt, ↓reduceIte]
        have : |ϕ x - ϕ y| = ϕ x - ϕ y := abs_of_pos (sub_pos.mpr hlt)
        rwa [this] at hϕ0
      · simp [hlt]
    have hsymm_sum : (∑ p ∈ T ×ˢ T,
        K.edgeWeight p.1 p.2 * (if ϕ p.2 < ϕ p.1 then ϕ p.1 - ϕ p.2 else 0)) =
        ∑ p ∈ T ×ˢ T, K.edgeWeight p.1 p.2 * (if ϕ p.1 < ϕ p.2 then ϕ p.2 - ϕ p.1 else 0) := by
      refine Finset.sum_nbij Prod.swap (fun ⟨x, y⟩ h ↦ ?_) (fun _ _ _ _ h ↦ Prod.swap_injective h)
        (fun ⟨x, y⟩ h ↦ ⟨(y, x), ?_, rfl⟩) (fun ⟨x, y⟩ _ ↦ ?_)
      · rcases Finset.mem_product.mp h with ⟨hx, hy⟩
        exact Finset.mem_product.mpr ⟨hy, hx⟩
      · rcases Finset.mem_product.mp h with ⟨hx, hy⟩
        exact Finset.mem_product.mpr ⟨hy, hx⟩
      · dsimp only [Prod.swap]
        rw [K.edgeWeight_symm x y]
    have habs_split : ∑ p ∈ T ×ˢ T, K.edgeWeight p.1 p.2 * |ϕ p.1 - ϕ p.2| =
        (∑ p ∈ T ×ˢ T, K.edgeWeight p.1 p.2 * (if ϕ p.2 < ϕ p.1 then ϕ p.1 - ϕ p.2 else 0)) +
          ∑ p ∈ T ×ˢ T, K.edgeWeight p.1 p.2 * (if ϕ p.1 < ϕ p.2 then ϕ p.2 - ϕ p.1 else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ⟨x, y⟩ _ ↦ ?_
      rcases lt_trichotomy (ϕ y) (ϕ x) with hlt | heq | hgt
      · simp only [hlt, not_lt.mpr hlt.le, ↓reduceIte, abs_of_pos (sub_pos.mpr hlt)]
        ring
      · simp only [heq, sub_self, abs_zero, lt_irrefl, ↓reduceIte]
        ring
      · simp only [not_lt.mpr hgt.le, hgt, ↓reduceIte, abs_of_neg (sub_neg.mpr hgt)]
        ring
    rw [← hcoarea_tsum, hbox_pos]
    dsimp only [Q]
    rw [habs_split, ← hsymm_sum]
    ring
  -- Cheeger lower bound: κ * M ≤ Q
  have hκM_le_Q : κ * M ≤ Q := by
    rw [hM_eq, hQ_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hck : κ * K.nuSet (A k) ≤ K.edgeBoundary (A k) := hκ.le_edgeBoundary (hA_half k)
    have := mul_le_mul_of_nonneg_left hck (hΔ_pos k).le
    linarith
  -- Dirichlet energy E as a finite sum over T ×ˢ T
  let E : ℝ := (1 / 2) * ∑' x : Y, ∑' y : Y, K.edgeWeight x y * (h x - h y) ^ 2
  have hE_eq : 2 * E = ∑ p ∈ T ×ˢ T, K.edgeWeight p.1 p.2 * (h p.1 - h p.2) ^ 2 := by
    have hsumm_E : Summable (fun p : Y × Y ↦ K.edgeWeight p.1 p.2 * (h p.1 - h p.2) ^ 2) := by
      refine summable_of_finite_support ((T ×ˢ T).finite_toSet.subset fun ⟨x, y⟩ hp ↦ ?_)
      by_contra hnot
      have h0 := hbox_zero x y hnot
      apply hp
      have : K.edgeWeight x y * (h x - h y) ^ 2 =
          (K.edgeWeight x y * |h x - h y|) * |h x - h y| := by
        rw [mul_assoc, ← sq, sq_abs]
      dsimp only
      rw [this, h0, zero_mul]
    have htsum_eq : (∑' x : Y, ∑' y : Y, K.edgeWeight x y * (h x - h y) ^ 2) =
        ∑ p ∈ T ×ˢ T, K.edgeWeight p.1 p.2 * (h p.1 - h p.2) ^ 2 := by
      rw [← hsumm_E.tsum_prod]
      refine tsum_eq_sum fun ⟨x, y⟩ hnot ↦ ?_
      have h0 := hbox_zero x y hnot
      have : K.edgeWeight x y * (h x - h y) ^ 2 =
          (K.edgeWeight x y * |h x - h y|) * |h x - h y| := by
        rw [mul_assoc, ← sq, sq_abs]
      rw [this, h0, zero_mul]
    dsimp only [E]
    rw [htsum_eq]
    ring
  -- Cauchy–Schwarz: (2 Q)^2 ≤ (2 E) * (4 M)
  have hQ_sq : Q ^ 2 ≤ 2 * E * M := by
    have h2Q : 2 * Q = ∑ p ∈ T ×ˢ T,
        (Real.sqrt (K.edgeWeight p.1 p.2) * |h p.1 - h p.2|) *
          (Real.sqrt (K.edgeWeight p.1 p.2) * (h p.1 + h p.2)) := by
      dsimp only [Q]
      rw [show 2 * ((1 / 2 : ℝ) * ∑ p ∈ T ×ˢ T, K.edgeWeight p.1 p.2 * |ϕ p.1 - ϕ p.2|) =
          ∑ p ∈ T ×ˢ T, K.edgeWeight p.1 p.2 * |ϕ p.1 - ϕ p.2| by ring]
      refine Finset.sum_congr rfl fun ⟨x, y⟩ _ ↦ ?_
      have habs : |ϕ x - ϕ y| = |h x - h y| * (h x + h y) := by
        dsimp [ϕ]
        rw [show h x ^ 2 - h y ^ 2 = (h x - h y) * (h x + h y) by ring, abs_mul,
          abs_of_nonneg (add_nonneg (hnn x) (hnn y))]
      rw [habs]
      have hsq : Real.sqrt (K.edgeWeight x y) * Real.sqrt (K.edgeWeight x y) = K.edgeWeight x y :=
        Real.mul_self_sqrt (K.edgeWeight_nonneg x y)
      calc
        K.edgeWeight x y * (|h x - h y| * (h x + h y))
            = (Real.sqrt (K.edgeWeight x y) * Real.sqrt (K.edgeWeight x y)) *
                (|h x - h y| * (h x + h y)) := by rw [hsq]
        _ = (Real.sqrt (K.edgeWeight x y) * |h x - h y|) *
              (Real.sqrt (K.edgeWeight x y) * (h x + h y)) := by ring
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (T ×ˢ T)
      (fun p ↦ Real.sqrt (K.edgeWeight p.1 p.2) * |h p.1 - h p.2|)
      (fun p ↦ Real.sqrt (K.edgeWeight p.1 p.2) * (h p.1 + h p.2))
    rw [← h2Q] at hcs
    have hfac1 : (∑ p ∈ T ×ˢ T, (Real.sqrt (K.edgeWeight p.1 p.2) * |h p.1 - h p.2|) ^ 2) =
        2 * E := by
      rw [hE_eq]
      refine Finset.sum_congr rfl fun ⟨x, y⟩ _ ↦ ?_
      rw [mul_pow, Real.sq_sqrt (K.edgeWeight_nonneg x y), sq_abs]
    have hfac2 : (∑ p ∈ T ×ˢ T, (Real.sqrt (K.edgeWeight p.1 p.2) * (h p.1 + h p.2)) ^ 2) ≤
        4 * M := by
      have hstep : (∑ p ∈ T ×ˢ T, (Real.sqrt (K.edgeWeight p.1 p.2) * (h p.1 + h p.2)) ^ 2) ≤
          2 * (∑ p ∈ T ×ˢ T, K.edgeWeight p.1 p.2 * h p.1 ^ 2) +
            2 * (∑ p ∈ T ×ˢ T, K.edgeWeight p.1 p.2 * h p.2 ^ 2) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun ⟨x, y⟩ _ ↦ ?_
        rw [mul_pow, Real.sq_sqrt (K.edgeWeight_nonneg x y)]
        have hsq_le : (h x + h y) ^ 2 ≤ 2 * h x ^ 2 + 2 * h y ^ 2 := by
          nlinarith [sq_nonneg (h x - h y)]
        have := mul_le_mul_of_nonneg_left hsq_le (K.edgeWeight_nonneg x y)
        linarith
      have hsum1 : (∑ p ∈ T ×ˢ T, K.edgeWeight p.1 p.2 * h p.1 ^ 2) ≤ M := by
        have hsumm1 : Summable (fun p : Y × Y ↦ K.edgeWeight p.1 p.2 * h p.1 ^ 2) := by
          rw [summable_prod_of_nonneg
            (fun p ↦ mul_nonneg (K.edgeWeight_nonneg p.1 p.2) (sq_nonneg _))]
          refine ⟨fun x ↦ ?_, ?_⟩
          · dsimp only
            exact (K.edgeWeight_summable x).mul_right (h x ^ 2)
          · refine summable_of_finite_support (S.finite_toSet.subset fun x hx ↦ ?_)
            by_contra hxS
            apply hx
            dsimp only
            simp [hsupp x hxS]
        calc
          ∑ p ∈ T ×ˢ T, K.edgeWeight p.1 p.2 * h p.1 ^ 2
              ≤ ∑' p : Y × Y, K.edgeWeight p.1 p.2 * h p.1 ^ 2 :=
            hsumm1.sum_le_tsum (T ×ˢ T)
              (fun p _ ↦ mul_nonneg (K.edgeWeight_nonneg p.1 p.2) (sq_nonneg _))
          _ = ∑' x : Y, ∑' y : Y, K.edgeWeight x y * h x ^ 2 := hsumm1.tsum_prod
          _ = ∑' x : Y, K.nu x * h x ^ 2 := by
            refine tsum_congr fun x ↦ ?_
            rw [tsum_mul_right, K.tsum_edgeWeight x]
          _ = M := tsum_eq_sum (s := S) fun x hx ↦ by simp [hsupp x hx]
      have hsum2 : (∑ p ∈ T ×ˢ T, K.edgeWeight p.1 p.2 * h p.2 ^ 2) =
          ∑ p ∈ T ×ˢ T, K.edgeWeight p.1 p.2 * h p.1 ^ 2 := by
        refine Finset.sum_nbij Prod.swap (fun ⟨x, y⟩ hp ↦ ?_)
          (fun _ _ _ _ heq ↦ Prod.swap_injective heq) (fun ⟨x, y⟩ hp ↦ ⟨(y, x), ?_, rfl⟩)
          (fun ⟨x, y⟩ _ ↦ ?_)
        · rcases Finset.mem_product.mp hp with ⟨hx, hy⟩; exact Finset.mem_product.mpr ⟨hy, hx⟩
        · rcases Finset.mem_product.mp hp with ⟨hx, hy⟩; exact Finset.mem_product.mpr ⟨hy, hx⟩
        · dsimp only [Prod.swap]
          rw [K.edgeWeight_symm x y]
      linarith
    have hE_nn : 0 ≤ 2 * E := by
      rw [hE_eq]
      exact Finset.sum_nonneg fun p _ ↦ mul_nonneg (K.edgeWeight_nonneg p.1 p.2) (sq_nonneg _)
    rw [hfac1] at hcs
    have hle := hcs.trans (mul_le_mul_of_nonneg_left hfac2 hE_nn)
    nlinarith
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun x _ ↦ mul_nonneg (K.nu_nonneg x) (sq_nonneg _)
  have hE_nn : 0 ≤ E := by
    have : 0 ≤ 2 * E := by
      rw [hE_eq]
      exact Finset.sum_nonneg fun p _ ↦ mul_nonneg (K.edgeWeight_nonneg p.1 p.2) (sq_nonneg _)
    linarith
  rcases eq_or_lt_of_le hM_nn with hM0 | hMpos
  · change (κ ^ 2 / 2) * M ≤ E
    rw [← hM0, mul_zero]
    exact hE_nn
  · have hκM_nn : 0 ≤ κ * M := mul_nonneg ((K.hasCheegerLowerBound_iff κ).mp hκ).1 hM_nn
    have hsq_le : (κ * M) ^ 2 ≤ Q ^ 2 := pow_le_pow_left₀ hκM_nn hκM_le_Q 2
    have hmain : (κ * M) ^ 2 ≤ 2 * E * M := hsq_le.trans hQ_sq
    change (κ ^ 2 / 2) * M ≤ E
    nlinarith

/-! ### Dirichlet Form Identity and Passage to General $\ell^2$ Functions -/

/-- The real vector $g \in \ell^2(Y; \mathbb{C})$ with $g(x) = f(x) \sqrt{\nu(x)}$ associated to
a square-integrable real function $f \in \ell^2(Y, \nu)$. -/
noncomputable def realVecOfFun (f : Y → ℝ)
    (hf : Summable (fun x : Y ↦ K.nu x * f x ^ 2)) : Ell2 Y ℂ :=
  ⟨fun x : Y ↦ ((f x * Real.sqrt (K.nu x) : ℝ) : ℂ), by
    refine (memℓp_gen_iff (p := 2) (by norm_num)).mpr ?_
    refine hf.congr fun x ↦ ?_
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, mul_pow, Real.sq_sqrt (K.nu_nonneg x), mul_comm]⟩

@[simp]
theorem realVecOfFun_apply (f : Y → ℝ) (hf : Summable (fun x : Y ↦ K.nu x * f x ^ 2)) (x : Y) :
    K.realVecOfFun f hf x = ((f x * Real.sqrt (K.nu x) : ℝ) : ℂ) := by rfl

private theorem norm_realVecOfFun_sq (f : Y → ℝ)
    (hf : Summable (fun x : Y ↦ K.nu x * f x ^ 2)) :
    ‖K.realVecOfFun f hf‖ ^ 2 = ∑' x : Y, K.nu x * f x ^ 2 := by
  rw [ell2_norm_sq_eq_tsum]
  refine tsum_congr fun x ↦ ?_
  rw [realVecOfFun_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow,
    Real.sq_sqrt (K.nu_nonneg x), mul_comm]

private theorem summable_edgeWeight_mul_sq_left (f : Y → ℝ)
    (hf : Summable (fun x : Y ↦ K.nu x * f x ^ 2)) :
    Summable (fun p : Y × Y ↦ K.edgeWeight p.1 p.2 * f p.1 ^ 2) := by
  rw [summable_prod_of_nonneg
    (fun p ↦ mul_nonneg (K.edgeWeight_nonneg p.1 p.2) (sq_nonneg _))]
  refine ⟨fun x ↦ ?_, ?_⟩
  · dsimp only
    exact (K.edgeWeight_summable x).mul_right (f x ^ 2)
  · refine hf.congr fun x ↦ ?_
    dsimp only
    rw [tsum_mul_right, K.tsum_edgeWeight x]

private theorem summable_edgeWeight_mul_sq_diff (f : Y → ℝ)
    (hf : Summable (fun x : Y ↦ K.nu x * f x ^ 2)) :
    Summable (fun p : Y × Y ↦ K.edgeWeight p.1 p.2 * (f p.1 - f p.2) ^ 2) := by
  have h1 := K.summable_edgeWeight_mul_sq_left f hf
  have h2 : Summable (fun p : Y × Y ↦ K.edgeWeight p.1 p.2 * f p.2 ^ 2) := by
    refine ((Equiv.prodComm Y Y).summable_iff.mpr h1).congr fun ⟨x, y⟩ ↦ ?_
    dsimp only [Function.comp_apply, Equiv.prodComm_apply, Prod.swap_prod_mk]
    rw [K.edgeWeight_symm y x]
  refine ((h1.add h2).mul_left 2).of_nonneg_of_le
    (fun p ↦ mul_nonneg (K.edgeWeight_nonneg p.1 p.2) (sq_nonneg _)) fun ⟨x, y⟩ ↦ ?_
  have hsq : (f x - f y) ^ 2 ≤ 2 * f x ^ 2 + 2 * f y ^ 2 := by
    nlinarith [sq_nonneg (f x + f y)]
  have := mul_le_mul_of_nonneg_left hsq (K.edgeWeight_nonneg x y)
  linarith

/-- Dirichlet form identity: for any real-valued $f \in \ell^2(Y, \nu)$,
$$\mathrm{Re}\,\langle (I - P) g, g \rangle = \frac{1}{2} \sum_{x, y} w(x, y) (f(x) - f(y))^2$$
where $g(x) = f(x) \sqrt{\nu(x)}$. -/
theorem dirichlet_eq_inner_real (f : Y → ℝ) (hf : Summable (fun x : Y ↦ K.nu x * f x ^ 2)) :
    (⟪(ContinuousLinearMap.id ℂ (Ell2 Y ℂ) - K.symMarkovOp) (K.realVecOfFun f hf),
      K.realVecOfFun f hf⟫_ℂ).re =
      (1 / 2) * ∑' x : Y, ∑' y : Y, K.edgeWeight x y * (f x - f y) ^ 2 := by
  classical
  let g := K.realVecOfFun f hf
  have h1 := K.summable_edgeWeight_mul_sq_left f hf
  have h2 : Summable (fun p : Y × Y ↦ K.edgeWeight p.1 p.2 * f p.2 ^ 2) := by
    refine ((Equiv.prodComm Y Y).summable_iff.mpr h1).congr fun ⟨x, y⟩ ↦ ?_
    dsimp only [Function.comp_apply, Equiv.prodComm_apply, Prod.swap_prod_mk]
    rw [K.edgeWeight_symm y x]
  have hcross : Summable (fun p : Y × Y ↦ K.edgeWeight p.1 p.2 * (f p.1 * f p.2)) := by
    refine ((h1.add h2).mul_left (1 / 2)).of_norm_bounded fun ⟨x, y⟩ ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (K.edgeWeight_nonneg x y)]
    have hab : |f x * f y| ≤ (1 / 2) * (f x ^ 2 + f y ^ 2) := by
      have : 0 ≤ (|f x| - |f y|) ^ 2 := sq_nonneg _
      rw [abs_mul]
      nlinarith [sq_abs (f x), sq_abs (f y)]
    have := mul_le_mul_of_nonneg_left hab (K.edgeWeight_nonneg x y)
    linarith
  have htsum1 : (∑' p : Y × Y, K.edgeWeight p.1 p.2 * f p.1 ^ 2) = ‖g‖ ^ 2 := by
    rw [h1.tsum_prod, K.norm_realVecOfFun_sq f hf]
    refine tsum_congr fun x ↦ ?_
    dsimp only
    rw [tsum_mul_right, K.tsum_edgeWeight x]
  have htsum2 : (∑' p : Y × Y, K.edgeWeight p.1 p.2 * f p.2 ^ 2) = ‖g‖ ^ 2 := by
    have hcomm := (Equiv.prodComm Y Y).tsum_eq
      (fun p : Y × Y ↦ K.edgeWeight p.1 p.2 * f p.2 ^ 2)
    rw [← hcomm]
    refine (tsum_congr fun ⟨x, y⟩ ↦ ?_).trans htsum1
    dsimp only [Equiv.prodComm_apply, Prod.swap_prod_mk]
    rw [K.edgeWeight_symm y x]
  have htsum_cross : (∑' p : Y × Y, K.edgeWeight p.1 p.2 * (f p.1 * f p.2)) =
      (⟪K.symMarkovOp g, g⟫_ℂ).re := by
    rw [hcross.tsum_prod, lp.inner_eq_tsum, Complex.re_tsum (lp.summable_inner (K.symMarkovOp g) g)]
    refine tsum_congr fun x ↦ ?_
    dsimp only
    have hfin : (Function.support (fun y : Y ↦ (K.symKernel x y : ℂ) * g y)).Finite :=
      (K.symKernel_finite_support x).subset fun y hy h0 ↦ hy (by simp [h0])
    let F := hfin.toFinset
    have hmg : (K.symMarkovOp g) x = ∑ y ∈ F, (K.symKernel x y : ℂ) * g y := by
      rw [K.symMarkovOp_apply_symKernel, tsum_eq_sum (s := F)]
      intro y hy
      by_contra hne; exact hy ((Set.Finite.mem_toFinset _).mpr hne)
    rw [hmg, sum_inner, Complex.re_sum]
    rw [tsum_eq_sum (s := F)]
    · refine Finset.sum_congr rfl fun y _ ↦ ?_
      change K.edgeWeight x y * (f x * f y) =
        (⟪(K.symKernel x y : ℂ) * ((f y * Real.sqrt (K.nu y) : ℝ) : ℂ),
          ((f x * Real.sqrt (K.nu x) : ℝ) : ℂ)⟫_ℂ).re
      have hre : (⟪(K.symKernel x y : ℂ) * ((f y * Real.sqrt (K.nu y) : ℝ) : ℂ),
          ((f x * Real.sqrt (K.nu x) : ℝ) : ℂ)⟫_ℂ).re =
          K.symKernel x y * (f y * Real.sqrt (K.nu y)) * (f x * Real.sqrt (K.nu x)) := by
        norm_cast
        simp [RCLike.inner_apply]
        ring
      rw [hre, K.symKernel_def, Real.sqrt_mul (K.nu_nonneg x)]
      have hx : Real.sqrt (K.nu x) ≠ 0 := (Real.sqrt_pos.mpr (K.nu_pos x)).ne'
      have hy : Real.sqrt (K.nu y) ≠ 0 := (Real.sqrt_pos.mpr (K.nu_pos y)).ne'
      field_simp [hx, hy]
    · intro y hy
      have h0 : (K.symKernel x y : ℂ) * g y = 0 := by
        by_contra hne; exact hy ((Set.Finite.mem_toFinset _).mpr hne)
      rcases mul_eq_zero.mp h0 with hk | hgy
      · have hk' : K.symKernel x y = 0 := Complex.ofReal_eq_zero.mp hk
        have hw : K.edgeWeight x y = 0 := by
          rw [K.symKernel_def, div_eq_zero_iff] at hk'
          exact hk'.resolve_right (Real.sqrt_pos.mpr (mul_pos (K.nu_pos x) (K.nu_pos y))).ne'
        rw [hw, zero_mul]
      · have hfy : f y = 0 := by
          have : f y * Real.sqrt (K.nu y) = 0 := Complex.ofReal_eq_zero.mp hgy
          exact (mul_eq_zero.mp this).resolve_right (Real.sqrt_pos.mpr (K.nu_pos y)).ne'
        simp [hfy]
  have hdiff_tsum : (∑' x : Y, ∑' y : Y, K.edgeWeight x y * (f x - f y) ^ 2) =
      2 * ‖g‖ ^ 2 - 2 * (⟪K.symMarkovOp g, g⟫_ℂ).re := by
    rw [← (K.summable_edgeWeight_mul_sq_diff f hf).tsum_prod]
    have hexp : (fun p : Y × Y ↦ K.edgeWeight p.1 p.2 * (f p.1 - f p.2) ^ 2) =
        fun p : Y × Y ↦
          (K.edgeWeight p.1 p.2 * f p.1 ^ 2 + K.edgeWeight p.1 p.2 * f p.2 ^ 2) -
            2 * (K.edgeWeight p.1 p.2 * (f p.1 * f p.2)) := by
      ext ⟨x, y⟩; ring
    rw [hexp, (h1.add h2).tsum_sub (hcross.mul_left 2), h1.tsum_add h2, tsum_mul_left,
      htsum1, htsum2, htsum_cross]
    ring
  rw [hdiff_tsum]
  simp only [sub_apply, ContinuousLinearMap.id_apply, inner_sub_left,
    Complex.sub_re, inner_self_eq_norm_sq_to_K]
  have hnorm_re : ((RCLike.ofReal (K := ℂ) ‖g‖) ^ 2).re = ‖g‖ ^ 2 := by
    norm_cast
  rw [hnorm_re]
  ring

private theorem dirichlet_ge_cheeger_sq_nonneg {κ : ℝ} (hκ : K.HasCheegerLowerBound κ)
    (h : Y → ℝ) (hnn : ∀ x, 0 ≤ h x) (hh : Summable (fun x : Y ↦ K.nu x * h x ^ 2))
    (hhalf : K.nuSet {x : Y | 0 < h x} ≤ (1 / 2) * K.nuSet Set.univ) :
    (κ ^ 2 / 2) * (∑' x : Y, K.nu x * h x ^ 2) ≤
      (1 / 2) * ∑' x : Y, ∑' y : Y, K.edgeWeight x y * (h x - h y) ^ 2 := by
  classical
  let u := K.realVecOfFun h hh
  rw [← K.norm_realVecOfFun_sq h hh, ← K.dirichlet_eq_inner_real h hh]
  have hhas : HasSum (fun x : Y ↦ deltaTensor x (u x)) u := hasSum_deltaTensor u
  let uS : Finset Y → Ell2 Y ℂ := fun S ↦ ∑ x ∈ S, deltaTensor x (u x)
  have htend : Filter.Tendsto uS Filter.atTop (nhds u) := hhas
  have hLHS : Filter.Tendsto (fun S : Finset Y ↦ (κ ^ 2 / 2) * ‖uS S‖ ^ 2)
      Filter.atTop (nhds ((κ ^ 2 / 2) * ‖u‖ ^ 2)) :=
    ((continuous_norm.pow 2).const_mul (κ ^ 2 / 2)).continuousAt.tendsto.comp htend
  let A : Ell2 Y ℂ →L[ℂ] Ell2 Y ℂ := ContinuousLinearMap.id ℂ (Ell2 Y ℂ) - K.symMarkovOp
  have hcont_quad : Continuous (fun v : Ell2 Y ℂ ↦ (⟪A v, v⟫_ℂ).re) :=
    Complex.continuous_re.comp ((A.continuous.inner continuous_id))
  have hRHS : Filter.Tendsto (fun S : Finset Y ↦ (⟪A (uS S), uS S⟫_ℂ).re)
      Filter.atTop (nhds ((⟪A u, u⟫_ℂ).re)) :=
    hcont_quad.continuousAt.tendsto.comp htend
  refine le_of_tendsto_of_tendsto hLHS hRHS (Filter.Eventually.of_forall fun S ↦ ?_)
  let hS : Y → ℝ := fun x ↦ if x ∈ S then h x else 0
  have hhS_nn : ∀ x, 0 ≤ hS x := fun x ↦ by dsimp [hS]; split_ifs <;> [exact hnn x; exact le_rfl]
  have hhS_supp : ∀ x, x ∉ S → hS x = 0 := fun x hx ↦ by simp [hS, hx]
  have hhS_summ : Summable (fun x : Y ↦ K.nu x * hS x ^ 2) :=
    summable_of_finite_support (S.finite_toSet.subset fun x hx ↦ by
      by_contra hxS
      have hxS' : x ∉ S := hxS
      exact hx (by simp [hS, hxS']))
  have hhS_half : K.nuSet {x : Y | 0 < hS x} ≤ (1 / 2) * K.nuSet Set.univ := by
    refine (K.nuSet_mono ?_).trans hhalf
    intro x hx
    dsimp [hS] at hx
    split_ifs at hx with hxS
    · exact hx
    · exact absurd hx (lt_irrefl 0)
  have huS_eq : uS S = K.realVecOfFun hS hhS_summ := by
    ext x
    change (∑ y ∈ S, deltaTensor y (u y)) x = ((hS x * Real.sqrt (K.nu x) : ℝ) : ℂ)
    have heval : (∑ y ∈ S, deltaTensor y (u y)) x = ∑ y ∈ S, deltaTensor y (u y) x := by
      simpa only [coordEval_apply] using map_sum (coordEval x) (fun y ↦ deltaTensor y (u y)) S
    rw [heval]
    by_cases hx : x ∈ S
    · rw [Finset.sum_eq_single x]
      · simp [hS, hx, u, realVecOfFun_apply]
      · intro y _ hyx; exact deltaTensor_apply_ne (Ne.symm hyx) (u y)
      · intro hx'; exact absurd hx hx'
    · rw [Finset.sum_eq_zero]
      · simp [hS, hx]
      · intro y hy
        refine deltaTensor_apply_ne (fun hxy ↦ hx ?_) (u y)
        rwa [hxy]
  dsimp only
  rw [huS_eq, K.norm_realVecOfFun_sq hS hhS_summ, K.dirichlet_eq_inner_real hS hhS_summ]
  have htsum_eq : (∑' x : Y, K.nu x * hS x ^ 2) = ∑ x ∈ S, K.nu x * hS x ^ 2 :=
    tsum_eq_sum fun x hx ↦ by simp [hS, hx]
  rw [htsum_eq]
  exact K.dirichlet_ge_cheeger_sq_finset hκ S hS hhS_nn hhS_supp hhS_half

private theorem exists_median (f : Y → ℝ) :
    ∃ m : ℝ, K.nuSet {x : Y | m < f x} ≤ (1 / 2) * K.nuSet Set.univ ∧
      K.nuSet {x : Y | f x < m} ≤ (1 / 2) * K.nuSet Set.univ := by
  classical
  let M := K.nuSet Set.univ
  rcases eq_or_lt_of_le (K.nuSet_nonneg Set.univ) with hM0 | hMpos
  · refine ⟨0, ?_, ?_⟩
    · exact (K.nuSet_le_univ _).trans (by change M ≤ (1 / 2) * M; linarith)
    · exact (K.nuSet_le_univ _).trans (by change M ≤ (1 / 2) * M; linarith)
  · let Smed : Set ℝ := {t : ℝ | (1 / 2) * M ≤ K.nuSet {x : Y | f x ≤ t}}
    have hhasM : HasSum K.nu M := by
      dsimp only [M]
      rw [K.nuSet_univ]
      exact K.nu_summable.hasSum
    have hne : Smed.Nonempty := by
      have hev : ∀ᶠ J : Finset Y in Filter.atTop, (1 / 2) * M < ∑ x ∈ J, K.nu x :=
        hhasM.eventually (Ioi_mem_nhds (by linarith))
      rcases hev.exists with ⟨J, hJ⟩
      let t₀ : ℝ := ∑ x ∈ J, |f x|
      refine ⟨t₀, ?_⟩
      have hsub : (J : Set Y) ⊆ {x : Y | f x ≤ t₀} := fun x hx ↦ by
        have h1 : f x ≤ |f x| := le_abs_self (f x)
        have h2 : |f x| ≤ ∑ y ∈ J, |f y| :=
          Finset.single_le_sum (fun y _ ↦ abs_nonneg (f y)) hx
        exact h1.trans h2
      calc
        (1 / 2) * M ≤ ∑ x ∈ J, K.nu x := hJ.le
        _ = K.nuSet (J : Set Y) := (K.nuSet_finset J).symm
        _ ≤ K.nuSet {x : Y | f x ≤ t₀} := K.nuSet_mono hsub
    have hbdd : BddBelow Smed := by
      have hev : ∀ᶠ J : Finset Y in Filter.atTop, (3 / 4) * M < ∑ x ∈ J, K.nu x :=
        hhasM.eventually (Ioi_mem_nhds (by linarith))
      rcases hev.exists with ⟨J, hJ⟩
      let t₁ : ℝ := -(∑ x ∈ J, |f x|) - 1
      refine ⟨t₁, fun t ht ↦ ?_⟩
      by_contra hlt
      have ht_lt : t < t₁ := not_le.mp hlt
      have hdisj : Disjoint {x : Y | f x ≤ t} (J : Set Y) := by
        rw [Set.disjoint_left]
        intro x hxt hxJ
        change f x ≤ t at hxt
        have h2 : |f x| ≤ ∑ y ∈ J, |f y| :=
          Finset.single_le_sum (fun y _ ↦ abs_nonneg (f y)) hxJ
        have hneg : -(∑ y ∈ J, |f y|) ≤ f x := by linarith [neg_abs_le (f x)]
        linarith
      have hsum_le := K.nuSet_disjoint_add_le hdisj
      rw [K.nuSet_finset J] at hsum_le
      have ht_ge : (1 / 2) * M ≤ K.nuSet {x : Y | f x ≤ t} := ht
      linarith
    let m : ℝ := sInf Smed
    refine ⟨m, ?_, ?_⟩
    · -- Prove K.nuSet {x | m < f x} ≤ (1 / 2) * M
      by_contra hgt
      have hgt' : (1 / 2) * M < K.nuSet {x : Y | m < f x} := not_le.mp hgt
      have hhasA : HasSum (Set.indicator {x : Y | m < f x} K.nu)
          (K.nuSet {x : Y | m < f x}) := by
        rw [K.nuSet_def]
        exact (K.summable_nu_indicator {x : Y | m < f x}).hasSum
      have hev := hhasA.eventually (Ioi_mem_nhds hgt')
      rcases hev.exists with ⟨J, hJ⟩
      let J' : Finset Y := J.filter (fun x ↦ m < f x)
      have hJ'_sum : (1 / 2) * M < ∑ x ∈ J', K.nu x := by
        have hsum_eq : ∑ x ∈ J, Set.indicator {x : Y | m < f x} K.nu x = ∑ x ∈ J', K.nu x := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Set.indicator_apply]
          rfl
        rwa [hsum_eq] at hJ
      have hJ'_ne : J'.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hJ'_sum
        linarith
      let m'' : ℝ := J'.inf' hJ'_ne f
      have hm_lt : m < m'' := by
        rw [Finset.lt_inf'_iff]
        intro x hx
        exact (Finset.mem_filter.mp hx).2
      rcases exists_lt_of_csInf_lt hne hm_lt with ⟨t, htS, ht_lt⟩
      have hdisj : Disjoint {x : Y | f x ≤ t} (J' : Set Y) := by
        rw [Set.disjoint_left]
        intro x hxt hxJ'
        change f x ≤ t at hxt
        have hm''_le : m'' ≤ f x := Finset.inf'_le f hxJ'
        linarith
      have hsum_le := K.nuSet_disjoint_add_le hdisj
      rw [K.nuSet_finset J'] at hsum_le
      have ht_ge : (1 / 2) * M ≤ K.nuSet {x : Y | f x ≤ t} := htS
      linarith
    · -- Prove K.nuSet {x | f x < m} ≤ (1 / 2) * M
      by_contra hgt
      have hgt' : (1 / 2) * M < K.nuSet {x : Y | f x < m} := not_le.mp hgt
      have hhasA : HasSum (Set.indicator {x : Y | f x < m} K.nu)
          (K.nuSet {x : Y | f x < m}) := by
        rw [K.nuSet_def]
        exact (K.summable_nu_indicator {x : Y | f x < m}).hasSum
      have hev := hhasA.eventually (Ioi_mem_nhds hgt')
      rcases hev.exists with ⟨J, hJ⟩
      let J' : Finset Y := J.filter (fun x ↦ f x < m)
      have hJ'_sum : (1 / 2) * M < ∑ x ∈ J', K.nu x := by
        have hsum_eq : ∑ x ∈ J, Set.indicator {x : Y | f x < m} K.nu x = ∑ x ∈ J', K.nu x := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Set.indicator_apply]
          rfl
        rwa [hsum_eq] at hJ
      have hJ'_ne : J'.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hJ'_sum
        linarith
      let m' : ℝ := J'.sup' hJ'_ne f
      have hm'_lt : m' < m := by
        rw [Finset.sup'_lt_iff]
        intro x hx
        exact (Finset.mem_filter.mp hx).2
      have hm'_mem : m' ∈ Smed := by
        have hsub : (J' : Set Y) ⊆ {x : Y | f x ≤ m'} := fun x hx ↦ Finset.le_sup' f hx
        calc
          (1 / 2) * M ≤ ∑ x ∈ J', K.nu x := hJ'_sum.le
          _ = K.nuSet (J' : Set Y) := (K.nuSet_finset J').symm
          _ ≤ K.nuSet {x : Y | f x ≤ m'} := K.nuSet_mono hsub
      have hm_le : m ≤ m' := csInf_le hbdd hm'_mem
      linarith

/-- Discrete Lawler–Sokal Cheeger inequality for mean-zero real functions in $\ell^2(Y, \nu)$:
if $\sum_x \nu(x) f(x) = 0$ and $\sum_x \nu(x) f(x)^2 < \infty$, then
$$\frac{\kappa^2}{2} \sum_{x} \nu(x) f(x)^2
  \le \frac{1}{2} \sum_{x, y} w(x, y) (f(x) - f(y))^2.$$ -/
theorem dirichlet_ge_cheeger_sq {κ : ℝ} (hκ : K.HasCheegerLowerBound κ)
    (f : Y → ℝ) (hf : Summable (fun x : Y ↦ K.nu x * f x ^ 2))
    (hmean : (∑' x : Y, K.nu x * f x) = 0) :
    (κ ^ 2 / 2) * (∑' x : Y, K.nu x * f x ^ 2) ≤
      (1 / 2) * ∑' x : Y, ∑' y : Y, K.edgeWeight x y * (f x - f y) ^ 2 := by
  obtain ⟨m, hm_gt, hm_lt⟩ := K.exists_median f
  let f' : Y → ℝ := fun x ↦ f x - m
  let fp : Y → ℝ := fun x ↦ max (f' x) 0
  let fn : Y → ℝ := fun x ↦ max (-f' x) 0
  have hf1 : Summable (fun x : Y ↦ K.nu x * f x) := by
    refine ((hf.add K.nu_summable).mul_left (1 / 2)).of_norm_bounded fun x ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (K.nu_nonneg x)]
    have : |f x| ≤ (1 / 2) * (f x ^ 2 + 1) := by
      have h0 : 0 ≤ (|f x| - 1) ^ 2 := sq_nonneg _
      nlinarith [sq_abs (f x)]
    have := mul_le_mul_of_nonneg_left this (K.nu_nonneg x)
    linarith
  have hf'_summ : Summable (fun x : Y ↦ K.nu x * f' x ^ 2) := by
    have hexp : (fun x : Y ↦ K.nu x * f' x ^ 2) =
        fun x ↦ (K.nu x * f x ^ 2 - 2 * m * (K.nu x * f x)) + m ^ 2 * K.nu x := by
      ext x; dsimp [f']; ring
    rw [hexp]
    exact (hf.sub (hf1.mul_left (2 * m))).add (K.nu_summable.mul_left (m ^ 2))
  have hfp_summ : Summable (fun x : Y ↦ K.nu x * fp x ^ 2) := by
    refine hf'_summ.of_nonneg_of_le (fun x ↦ mul_nonneg (K.nu_nonneg x) (sq_nonneg _)) fun x ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_ (K.nu_nonneg x)
    dsimp [fp]
    rcases le_total 0 (f' x) with h | h
    · rw [max_eq_left h]
    · rw [max_eq_right h, zero_pow two_ne_zero]; exact sq_nonneg _
  have hfn_summ : Summable (fun x : Y ↦ K.nu x * fn x ^ 2) := by
    refine hf'_summ.of_nonneg_of_le (fun x ↦ mul_nonneg (K.nu_nonneg x) (sq_nonneg _)) fun x ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_ (K.nu_nonneg x)
    dsimp [fn]
    rcases le_total 0 (-f' x) with h | h
    · rw [max_eq_left h]; ring_nf; exact le_rfl
    · rw [max_eq_right h, zero_pow two_ne_zero]; exact sq_nonneg _
  have hsq_split : ∀ x : Y, K.nu x * f' x ^ 2 = K.nu x * fp x ^ 2 + K.nu x * fn x ^ 2 := fun x ↦ by
    dsimp [fp, fn]
    rcases le_total 0 (f' x) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  have hM_le : (∑' x : Y, K.nu x * f x ^ 2) ≤
      (∑' x : Y, K.nu x * fp x ^ 2) + (∑' x : Y, K.nu x * fn x ^ 2) := by
    rw [← hfp_summ.tsum_add hfn_summ]
    have htsum_eq : (∑' x : Y, (K.nu x * fp x ^ 2 + K.nu x * fn x ^ 2)) =
        ∑' x : Y, K.nu x * f' x ^ 2 := tsum_congr fun x ↦ (hsq_split x).symm
    rw [htsum_eq]
    have hexp : (fun x : Y ↦ K.nu x * f' x ^ 2) =
        fun x ↦ (K.nu x * f x ^ 2 - 2 * m * (K.nu x * f x)) + m ^ 2 * K.nu x := by
      ext x; dsimp [f']; ring
    rw [hexp, (hf.sub (hf1.mul_left (2 * m))).tsum_add (K.nu_summable.mul_left (m ^ 2)),
      hf.tsum_sub (hf1.mul_left (2 * m)), tsum_mul_left, tsum_mul_left, hmean, mul_zero, sub_zero]
    have hnn : 0 ≤ m ^ 2 * ∑' x : Y, K.nu x :=
      mul_nonneg (sq_nonneg m) (tsum_nonneg fun x ↦ K.nu_nonneg x)
    linarith
  have hfp_half : K.nuSet {x : Y | 0 < fp x} ≤ (1 / 2) * K.nuSet Set.univ := by
    have heq : {x : Y | 0 < fp x} = {x : Y | m < f x} := by
      ext x; simp [fp, f', sub_pos]
    rwa [heq]
  have hfn_half : K.nuSet {x : Y | 0 < fn x} ≤ (1 / 2) * K.nuSet Set.univ := by
    have heq : {x : Y | 0 < fn x} = {x : Y | f x < m} := by
      ext x; simp [fn, f']
    rwa [heq]
  have hp := K.dirichlet_ge_cheeger_sq_nonneg hκ fp (fun x ↦ le_max_right _ _) hfp_summ hfp_half
  have hn := K.dirichlet_ge_cheeger_sq_nonneg hκ fn (fun x ↦ le_max_right _ _) hfn_summ hfn_half
  have hE_split :
      (∑' x : Y, ∑' y : Y, K.edgeWeight x y * (fp x - fp y) ^ 2) +
        (∑' x : Y, ∑' y : Y, K.edgeWeight x y * (fn x - fn y) ^ 2) ≤
      ∑' x : Y, ∑' y : Y, K.edgeWeight x y * (f x - f y) ^ 2 := by
    have hsp := K.summable_edgeWeight_mul_sq_diff fp hfp_summ
    have hsn := K.summable_edgeWeight_mul_sq_diff fn hfn_summ
    have hsf := K.summable_edgeWeight_mul_sq_diff f hf
    rw [← hsp.tsum_prod, ← hsn.tsum_prod, ← hsf.tsum_prod, ← hsp.tsum_add hsn]
    refine (hsp.add hsn).tsum_le_tsum (fun ⟨x, y⟩ ↦ ?_) hsf
    have hineq : (fp x - fp y) ^ 2 + (fn x - fn y) ^ 2 ≤ (f x - f y) ^ 2 := by
      have hdiff : f x - f y = f' x - f' y := by dsimp [f']; ring
      rw [hdiff]
      dsimp [fp, fn]
      rcases le_total 0 (f' x) with hx | hx <;> rcases le_total 0 (f' y) with hy | hy
      · rw [max_eq_left hx, max_eq_left hy, max_eq_right (by linarith), max_eq_right (by linarith)]
        nlinarith
      · rw [max_eq_left hx, max_eq_right hy, max_eq_right (by linarith), max_eq_left (by linarith)]
        nlinarith
      · rw [max_eq_right hx, max_eq_left hy, max_eq_left (by linarith), max_eq_right (by linarith)]
        nlinarith
      · rw [max_eq_right hx, max_eq_right hy, max_eq_left (by linarith), max_eq_left (by linarith)]
        nlinarith
    have := mul_le_mul_of_nonneg_left hineq (K.edgeWeight_nonneg x y)
    linarith
  have hcoeff_nn : 0 ≤ κ ^ 2 / 2 := by positivity
  calc
    (κ ^ 2 / 2) * (∑' x : Y, K.nu x * f x ^ 2)
        ≤ (κ ^ 2 / 2) * ((∑' x : Y, K.nu x * fp x ^ 2) + (∑' x : Y, K.nu x * fn x ^ 2)) :=
      mul_le_mul_of_nonneg_left hM_le hcoeff_nn
    _ = (κ ^ 2 / 2) * (∑' x : Y, K.nu x * fp x ^ 2) +
          (κ ^ 2 / 2) * (∑' x : Y, K.nu x * fn x ^ 2) := by ring
    _ ≤ (1 / 2) * (∑' x : Y, ∑' y : Y, K.edgeWeight x y * (fp x - fp y) ^ 2) +
          (1 / 2) * (∑' x : Y, ∑' y : Y, K.edgeWeight x y * (fn x - fn y) ^ 2) :=
      add_le_add hp hn
    _ ≤ (1 / 2) * ∑' x : Y, ∑' y : Y, K.edgeWeight x y * (f x - f y) ^ 2 := by linarith

/-- **Spectral gap Cheeger inequality** (Lawler–Sokal): for any $g \in \ell^2(Y; \mathbb{C})$
orthogonal to the stationary vector $v_\nu$,
$$\frac{\kappa^2}{2} \|g\|^2 \le \mathrm{Re}\,\langle (I - P) g, g \rangle.$$ -/
theorem spectral_gap_cheeger {κ : ℝ} (hκ : K.HasCheegerLowerBound κ)
    (g : Ell2 Y ℂ) (horth : ⟪K.stationaryVec, g⟫_ℂ = 0) :
    (κ ^ 2 / 2) * ‖g‖ ^ 2 ≤
      (⟪(ContinuousLinearMap.id ℂ (Ell2 Y ℂ) - K.symMarkovOp) g, g⟫_ℂ).re := by
  classical
  let fre : Y → ℝ := fun x ↦ (g x).re / Real.sqrt (K.nu x)
  let fim : Y → ℝ := fun x ↦ (g x).im / Real.sqrt (K.nu x)
  have hg_summ : Summable (fun x : Y ↦ ‖g x‖ ^ 2) := ell2_summable_norm_sq g
  have hre_term : ∀ x : Y, K.nu x * fre x ^ 2 = (g x).re ^ 2 := fun x ↦ by
    dsimp [fre]
    rw [div_pow, Real.sq_sqrt (K.nu_nonneg x), mul_div_cancel₀ _ (K.nu_pos x).ne']
  have him_term : ∀ x : Y, K.nu x * fim x ^ 2 = (g x).im ^ 2 := fun x ↦ by
    dsimp [fim]
    rw [div_pow, Real.sq_sqrt (K.nu_nonneg x), mul_div_cancel₀ _ (K.nu_pos x).ne']
  have hnorm_split : ∀ x : Y, ‖g x‖ ^ 2 = (g x).re ^ 2 + (g x).im ^ 2 := fun x ↦ by
    rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
  have hfre_summ : Summable (fun x : Y ↦ K.nu x * fre x ^ 2) :=
    hg_summ.of_nonneg_of_le (fun x ↦ mul_nonneg (K.nu_nonneg x) (sq_nonneg _)) fun x ↦ by
      rw [hre_term x, hnorm_split x]; linarith [sq_nonneg (g x).im]
  have hfim_summ : Summable (fun x : Y ↦ K.nu x * fim x ^ 2) :=
    hg_summ.of_nonneg_of_le (fun x ↦ mul_nonneg (K.nu_nonneg x) (sq_nonneg _)) fun x ↦ by
      rw [him_term x, hnorm_split x]; linarith [sq_nonneg (g x).re]
  let gre : Ell2 Y ℂ := K.realVecOfFun fre hfre_summ
  let gim : Ell2 Y ℂ := K.realVecOfFun fim hfim_summ
  have hgre_apply : ∀ x : Y, gre x = ((g x).re : ℂ) := fun x ↦ by
    change ((fre x * Real.sqrt (K.nu x) : ℝ) : ℂ) = ((g x).re : ℂ)
    dsimp [fre]
    rw [div_mul_cancel₀ _ (Real.sqrt_pos.mpr (K.nu_pos x)).ne']
  have hgim_apply : ∀ x : Y, gim x = ((g x).im : ℂ) := fun x ↦ by
    change ((fim x * Real.sqrt (K.nu x) : ℝ) : ℂ) = ((g x).im : ℂ)
    dsimp [fim]
    rw [div_mul_cancel₀ _ (Real.sqrt_pos.mpr (K.nu_pos x)).ne']
  have hg_decomp : g = gre + Complex.I • gim := by
    ext x
    simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      hgre_apply, hgim_apply]
    exact (Complex.re_add_im (g x)).symm.trans (by ring)
  have horth_tsum : (∑' x : Y, (Real.sqrt (K.nu x) : ℂ) * g x) = 0 := by
    have h := horth
    rw [lp.inner_eq_tsum] at h
    refine (tsum_congr fun x ↦ ?_).trans h
    rw [stationaryVec_apply, RCLike.inner_apply, mul_comm, Complex.conj_ofReal]
  have hsumm_orth : Summable (fun x : Y ↦ (Real.sqrt (K.nu x) : ℂ) * g x) := by
    refine (lp.summable_inner K.stationaryVec g).congr fun x ↦ ?_
    rw [stationaryVec_apply, RCLike.inner_apply, mul_comm, Complex.conj_ofReal]
  have hmean_re : (∑' x : Y, K.nu x * fre x) = 0 := by
    have h := congrArg Complex.re horth_tsum
    rw [Complex.re_tsum hsumm_orth, Complex.zero_re] at h
    refine (tsum_congr fun x ↦ ?_).trans h
    dsimp [fre]
    have hne : Real.sqrt (K.nu x) ≠ 0 := (Real.sqrt_pos.mpr (K.nu_pos x)).ne'
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    field_simp [hne]
    rw [Real.sq_sqrt (K.nu_nonneg x)]
    ring
  have hmean_im : (∑' x : Y, K.nu x * fim x) = 0 := by
    have h := congrArg Complex.im horth_tsum
    rw [Complex.im_tsum hsumm_orth, Complex.zero_im] at h
    refine (tsum_congr fun x ↦ ?_).trans h
    dsimp [fim]
    have hne : Real.sqrt (K.nu x) ≠ 0 := (Real.sqrt_pos.mpr (K.nu_pos x)).ne'
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    field_simp [hne]
    rw [Real.sq_sqrt (K.nu_nonneg x)]
    ring
  have hre_bound := K.dirichlet_ge_cheeger_sq hκ fre hfre_summ hmean_re
  have him_bound := K.dirichlet_ge_cheeger_sq hκ fim hfim_summ hmean_im
  rw [← K.norm_realVecOfFun_sq fre hfre_summ,
    ← K.dirichlet_eq_inner_real fre hfre_summ] at hre_bound
  rw [← K.norm_realVecOfFun_sq fim hfim_summ,
    ← K.dirichlet_eq_inner_real fim hfim_summ] at him_bound
  have hnorm_g : ‖g‖ ^ 2 = ‖gre‖ ^ 2 + ‖gim‖ ^ 2 := by
    rw [ell2_norm_sq_eq_tsum, K.norm_realVecOfFun_sq fre hfre_summ,
      K.norm_realVecOfFun_sq fim hfim_summ, ← hfre_summ.tsum_add hfim_summ]
    refine tsum_congr fun x ↦ ?_
    rw [hre_term x, him_term x, hnorm_split x]
  let A : Ell2 Y ℂ →L[ℂ] Ell2 Y ℂ := ContinuousLinearMap.id ℂ (Ell2 Y ℂ) - K.symMarkovOp
  have hA_real_im : (⟪A gre, gim⟫_ℂ).im = 0 := by
    rw [lp.inner_eq_tsum, Complex.im_tsum (lp.summable_inner (A gre) gim)]
    refine (tsum_congr fun x ↦ ?_).trans tsum_zero
    have hP_im : ((K.symMarkovOp gre) x).im = 0 := by
      rw [K.symMarkovOp_apply_symKernel]
      have hfin : (Function.support (fun y : Y ↦ (K.symKernel x y : ℂ) * gre y)).Finite :=
        (K.symKernel_finite_support x).subset fun y hy h0 ↦ hy (by simp [h0])
      rw [tsum_eq_sum (s := hfin.toFinset) (fun y hy ↦ by
        by_contra hne; exact hy ((Set.Finite.mem_toFinset _).mpr hne)), Complex.im_sum]
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      rw [hgre_apply y]
      simp
    have hA_im : (A gre x).im = 0 := by
      change (gre x - K.symMarkovOp gre x).im = 0
      rw [Complex.sub_im, hgre_apply x, Complex.ofReal_im, hP_im, sub_zero]
    rw [RCLike.inner_apply, hgim_apply x]
    simp [hA_im]
  have hA_symm : ⟪A gim, gre⟫_ℂ = starRingEnd ℂ ⟪A gre, gim⟫_ℂ := by
    have hA_adj : ∀ u v : Ell2 Y ℂ, ⟪A u, v⟫_ℂ = ⟪u, A v⟫_ℂ := fun u v ↦ by
      simp only [A, sub_apply, ContinuousLinearMap.id_apply,
        inner_sub_left, inner_sub_right, K.inner_symMarkovOp_left]
    rw [hA_adj gim gre, ← inner_conj_symm]
  have hquad_split : (⟪A g, g⟫_ℂ).re = (⟪A gre, gre⟫_ℂ).re + (⟪A gim, gim⟫_ℂ).re := by
    rw [hg_decomp, map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
    simp only [Complex.conj_I, neg_mul, neg_neg, one_mul,
      Complex.add_re, Complex.neg_re, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      zero_mul, zero_sub, zero_add]
    have hconj_im : (⟪A gim, gre⟫_ℂ).im = -(⟪A gre, gim⟫_ℂ).im := by
      rw [hA_symm, Complex.conj_im]
    linarith [hA_real_im, hconj_im]
  rw [hnorm_g, hquad_split]
  linarith

/-! ## Section 2: Lazy Markov Operator Contraction and Propagation -/

private theorem opNorm_le_of_isSelfAdjoint_inner_re_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (A : H →L[ℂ] H) (hA : A.adjoint = A)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ v : H, |(⟪A v, v⟫_ℂ).re| ≤ C * ‖v‖ ^ 2) :
    ‖A‖ ≤ C := by
  have hsymm : ∀ u v : H, ⟪A u, v⟫_ℂ = ⟪u, A v⟫_ℂ := fun u v ↦ by
    rw [← ContinuousLinearMap.adjoint_inner_right, hA]
  have hpolar : ∀ u v : H,
      4 * (⟪A u, v⟫_ℂ).re = (⟪A (u + v), u + v⟫_ℂ).re - (⟪A (u - v), u - v⟫_ℂ).re := by
    intro u v
    have h1 : ⟪A (u + v), u + v⟫_ℂ =
        ⟪A u, u⟫_ℂ + ⟪A u, v⟫_ℂ + ⟪A v, u⟫_ℂ + ⟪A v, v⟫_ℂ := by
      rw [map_add, inner_add_left, inner_add_right, inner_add_right]; ring
    have h2 : ⟪A (u - v), u - v⟫_ℂ =
        ⟪A u, u⟫_ℂ - ⟪A u, v⟫_ℂ - ⟪A v, u⟫_ℂ + ⟪A v, v⟫_ℂ := by
      rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right]; ring
    have hre : (⟪A v, u⟫_ℂ).re = (⟪A u, v⟫_ℂ).re := by
      rw [hsymm v u, ← inner_conj_symm, Complex.conj_re]
    rw [h1, h2]
    simp only [Complex.add_re, Complex.sub_re]
    linarith
  have hbilin : ∀ u v : H, 4 * (⟪A u, v⟫_ℂ).re ≤ 2 * C * (‖u‖ ^ 2 + ‖v‖ ^ 2) := fun u v ↦ by
    rw [hpolar u v]
    have hp := hbound (u + v)
    have hm := hbound (u - v)
    have h1 : (⟪A (u + v), u + v⟫_ℂ).re ≤ C * ‖u + v‖ ^ 2 := (le_abs_self _).trans hp
    have h2 : -(⟪A (u - v), u - v⟫_ℂ).re ≤ C * ‖u - v‖ ^ 2 := (neg_le_abs _).trans hm
    have hpar := parallelogram_law_with_norm (𝕜 := ℂ) u v
    have hpar' : ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 = 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
      have : ‖u + v‖ * ‖u + v‖ + ‖u - v‖ * ‖u - v‖ = 2 * (‖u‖ * ‖u‖ + ‖v‖ * ‖v‖) := by
        linarith
      nlinarith [sq ‖u + v‖, sq ‖u - v‖, sq ‖u‖, sq ‖v‖]
    nlinarith
  refine ContinuousLinearMap.opNorm_le_bound A hC fun u ↦ ?_
  by_cases hu : ‖u‖ = 0
  · have hu0 : u = 0 := norm_eq_zero.mp hu
    simp [hu0]
  · by_cases hAu : ‖A u‖ = 0
    · rw [hAu]; exact mul_nonneg hC (norm_nonneg u)
    · have hu_pos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu)
      have hAu_pos : 0 < ‖A u‖ := lt_of_le_of_ne (norm_nonneg (A u)) (Ne.symm hAu)
      let t : ℝ := ‖u‖ / ‖A u‖
      have ht_pos : 0 < t := div_pos hu_pos hAu_pos
      let v : H := (t : ℂ) • A u
      have hv_norm : ‖v‖ = ‖u‖ := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
        dsimp [t]
        exact div_mul_cancel₀ ‖u‖ hAu_pos.ne'
      have hinner : (⟪A u, v⟫_ℂ).re = ‖u‖ * ‖A u‖ := by
        change (⟪A u, (t : ℂ) • A u⟫_ℂ).re = ‖u‖ * ‖A u‖
        rw [inner_smul_right, inner_self_eq_norm_sq_to_K]
        have : ((t : ℂ) * ((RCLike.ofReal (K := ℂ) ‖A u‖) ^ 2)).re = t * ‖A u‖ ^ 2 := by
          rw [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
            Complex.ofReal_re]
        rw [this]
        dsimp [t]
        field_simp [hAu_pos.ne']
      have h := hbilin u v
      rw [hinner, hv_norm] at h
      nlinarith

/-- The lazy Markov operator $L := \frac{1}{2} I + \frac{1}{2} P$ on $\ell^2(Y; \mathbb{C})$. -/
noncomputable def lazyMarkovOp : Ell2 Y ℂ →L[ℂ] Ell2 Y ℂ :=
  ((1 / 2 : ℂ) • ContinuousLinearMap.id ℂ (Ell2 Y ℂ)) + ((1 / 2 : ℂ) • K.symMarkovOp)

lemma lazyMarkovOp_def :
    K.lazyMarkovOp =
      ((1 / 2 : ℂ) • ContinuousLinearMap.id ℂ (Ell2 Y ℂ)) + ((1 / 2 : ℂ) • K.symMarkovOp) := by
  rfl

@[simp]
theorem lazyMarkovOp_apply (g : Ell2 Y ℂ) :
    K.lazyMarkovOp g = (1 / 2 : ℂ) • g + (1 / 2 : ℂ) • K.symMarkovOp g := by rfl

@[simp]
theorem adjoint_lazyMarkovOp : K.lazyMarkovOp.adjoint = K.lazyMarkovOp := by
  rw [lazyMarkovOp, map_add, map_smulₛₗ, map_smulₛₗ, ContinuousLinearMap.adjoint_id,
    K.adjoint_symMarkovOp]
  simp only [map_div₀, map_one, map_ofNat]

@[simp]
theorem lazyMarkovOp_comp_stationaryProj :
    K.lazyMarkovOp.comp K.stationaryProj = K.stationaryProj := by
  rw [lazyMarkovOp, ContinuousLinearMap.add_comp, ContinuousLinearMap.smul_comp,
    ContinuousLinearMap.smul_comp, ContinuousLinearMap.id_comp, K.symMarkovOp_comp_stationaryProj]
  ext v x
  simp only [add_apply, smul_apply, lp.coeFn_add,
    lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

@[simp]
theorem stationaryProj_comp_lazyMarkovOp :
    K.stationaryProj.comp K.lazyMarkovOp = K.stationaryProj := by
  rw [lazyMarkovOp, ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_smul,
    ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id, K.stationaryProj_comp_symMarkovOp]
  ext v x
  simp only [add_apply, smul_apply, lp.coeFn_add,
    lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem stationaryProj_comp_self :
    K.stationaryProj.comp K.stationaryProj = K.stationaryProj := by
  ext v x
  rw [ContinuousLinearMap.comp_apply, K.stationaryProj_def]
  rw [rankOneProj_apply K.stationaryVec v, map_smul, rankOneProj_self]

private theorem inner_stationaryVec_sub_stationaryProj (v : Ell2 Y ℂ) :
    ⟪K.stationaryVec, (ContinuousLinearMap.id ℂ (Ell2 Y ℂ) - K.stationaryProj) v⟫_ℂ = 0 := by
  simp only [sub_apply, ContinuousLinearMap.id_apply, K.stationaryProj_def,
    rankOneProj_apply, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K]
  by_cases hs : ‖K.stationaryVec‖ = 0
  · have hs0 : K.stationaryVec = 0 := norm_eq_zero.mp hs
    simp [hs0]
  · have hne : ((‖K.stationaryVec‖ : ℂ) ^ 2) ≠ 0 := by
      exact_mod_cast pow_ne_zero 2 hs
    have hcast : ((‖K.stationaryVec‖ ^ 2 : ℝ) : ℂ) = (‖K.stationaryVec‖ : ℂ) ^ 2 := by
      push_cast; rfl
    have hcast' :
        (RCLike.ofReal (K := ℂ) ‖K.stationaryVec‖) ^ 2 = (‖K.stationaryVec‖ : ℂ) ^ 2 := rfl
    rw [hcast, hcast', div_mul_cancel₀ _ hne, sub_self]

private theorem norm_sub_stationaryProj_sq_le (v : Ell2 Y ℂ) :
    ‖(ContinuousLinearMap.id ℂ (Ell2 Y ℂ) - K.stationaryProj) v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  let Q := ContinuousLinearMap.id ℂ (Ell2 Y ℂ) - K.stationaryProj
  have hv : v = Q v + K.stationaryProj v := by
    simp [Q]
  have horth : ⟪Q v, K.stationaryProj v⟫_ℂ = 0 := by
    rw [K.stationaryProj_def, rankOneProj_apply, inner_smul_right,
      ← inner_conj_symm (Q v) K.stationaryVec,
      K.inner_stationaryVec_sub_stationaryProj v, map_zero, mul_zero]
  have hpyth : ‖v‖ ^ 2 = ‖Q v‖ ^ 2 + ‖K.stationaryProj v‖ ^ 2 := by
    conv_lhs => rw [hv]
    rw [norm_add_sq (𝕜 := ℂ), horth, map_zero, mul_zero, add_zero]
  linarith [sq_nonneg ‖K.stationaryProj v‖]

/-- One-step contraction of the lazy Markov operator on the orthogonal complement of the
stationary vector: $\|L (I - P_\nu)\| \le 1 - \kappa^2 / 4$. -/
theorem norm_lazyMarkovOp_comp_sub_stationaryProj_le {κ : ℝ} (hκ : K.HasCheegerLowerBound κ)
    (hκ_le : κ ≤ 2) :
    ‖K.lazyMarkovOp.comp (ContinuousLinearMap.id ℂ (Ell2 Y ℂ) - K.stationaryProj)‖ ≤
      1 - κ ^ 2 / 4 := by
  let Q : Ell2 Y ℂ →L[ℂ] Ell2 Y ℂ := ContinuousLinearMap.id ℂ (Ell2 Y ℂ) - K.stationaryProj
  let A : Ell2 Y ℂ →L[ℂ] Ell2 Y ℂ := K.lazyMarkovOp.comp Q
  have hQ_adj : Q.adjoint = Q := by
    simp [Q, K.stationaryProj_def, map_sub, ContinuousLinearMap.adjoint_id]
  have hcomm : K.lazyMarkovOp.comp Q = Q.comp K.lazyMarkovOp := by
    simp [Q, ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp]
  have hA_adj : A.adjoint = A := by
    rw [show A = K.lazyMarkovOp.comp Q from rfl, ContinuousLinearMap.adjoint_comp,
      hQ_adj, K.adjoint_lazyMarkovOp, ← hcomm]
  have hκ0 : 0 ≤ κ := ((K.hasCheegerLowerBound_iff κ).mp hκ).1
  have hC_nn : 0 ≤ 1 - κ ^ 2 / 4 := by nlinarith [hκ0, hκ_le]
  refine opNorm_le_of_isSelfAdjoint_inner_re_le A hA_adj hC_nn fun v ↦ ?_
  let g : Ell2 Y ℂ := Q v
  have hQQ : Q (Q v) = Q v := by
    simp only [Q, sub_apply, ContinuousLinearMap.id_apply, map_sub]
    rw [← ContinuousLinearMap.comp_apply, K.stationaryProj_comp_self]
    abel
  have hinner_eq : ⟪A v, v⟫_ℂ = ⟪K.lazyMarkovOp g, g⟫_ℂ := by
    calc
      ⟪A v, v⟫_ℂ = ⟪K.lazyMarkovOp (Q v), v⟫_ℂ := rfl
      _ = ⟪(K.lazyMarkovOp.comp Q) (Q v), v⟫_ℂ := by
        simp only [ContinuousLinearMap.comp_apply, hQQ]
      _ = ⟪Q (K.lazyMarkovOp g), v⟫_ℂ := by
        rw [hcomm]; rfl
      _ = ⟪K.lazyMarkovOp g, Q v⟫_ℂ := by
        rw [← ContinuousLinearMap.adjoint_inner_right, hQ_adj]
  rw [hinner_eq]
  have hre_expr : (⟪K.lazyMarkovOp g, g⟫_ℂ).re =
      (1 / 2) * ‖g‖ ^ 2 + (1 / 2) * (⟪K.symMarkovOp g, g⟫_ℂ).re := by
    rw [K.lazyMarkovOp_apply, inner_add_left, inner_smul_left, inner_smul_left,
      inner_self_eq_norm_sq_to_K]
    simp only [Complex.add_re, Complex.mul_re, map_div₀, map_one, map_ofNat,
      Complex.div_ofNat_re, Complex.one_re, Complex.div_ofNat_im, Complex.one_im,
      zero_div, zero_mul, sub_zero]
    have hnorm_re : ((RCLike.ofReal (K := ℂ) ‖g‖) ^ 2).re = ‖g‖ ^ 2 := by norm_cast
    rw [hnorm_re]
  have hlower : 0 ≤ (⟪K.lazyMarkovOp g, g⟫_ℂ).re := by
    rw [hre_expr]
    have hcs : |(⟪K.symMarkovOp g, g⟫_ℂ).re| ≤ ‖g‖ ^ 2 := by
      calc
        |(⟪K.symMarkovOp g, g⟫_ℂ).re| ≤ ‖⟪K.symMarkovOp g, g⟫_ℂ‖ := Complex.abs_re_le_norm _
        _ ≤ ‖K.symMarkovOp g‖ * ‖g‖ := norm_inner_le_norm _ _
        _ ≤ (‖K.symMarkovOp‖ * ‖g‖) * ‖g‖ :=
          mul_le_mul_of_nonneg_right (K.symMarkovOp.le_opNorm g) (norm_nonneg g)
        _ ≤ (1 * ‖g‖) * ‖g‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right K.norm_symMarkovOp_le_one (norm_nonneg g)) (norm_nonneg g)
        _ = ‖g‖ ^ 2 := by ring
    linarith [(neg_le_abs _).trans hcs]
  have hupper : (⟪K.lazyMarkovOp g, g⟫_ℂ).re ≤ (1 - κ ^ 2 / 4) * ‖v‖ ^ 2 := by
    have hgap := K.spectral_gap_cheeger hκ g (K.inner_stationaryVec_sub_stationaryProj v)
    have hgap_re : (⟪(ContinuousLinearMap.id ℂ (Ell2 Y ℂ) - K.symMarkovOp) g, g⟫_ℂ).re =
        ‖g‖ ^ 2 - (⟪K.symMarkovOp g, g⟫_ℂ).re := by
      simp only [sub_apply, ContinuousLinearMap.id_apply, inner_sub_left,
        Complex.sub_re, inner_self_eq_norm_sq_to_K]
      have hnorm_re : ((RCLike.ofReal (K := ℂ) ‖g‖) ^ 2).re = ‖g‖ ^ 2 := by norm_cast
      rw [hnorm_re]
    rw [hgap_re] at hgap
    have h1 : (⟪K.lazyMarkovOp g, g⟫_ℂ).re ≤ (1 - κ ^ 2 / 4) * ‖g‖ ^ 2 := by
      rw [hre_expr]; linarith
    exact h1.trans (mul_le_mul_of_nonneg_left (K.norm_sub_stationaryProj_sq_le v) hC_nn)
  exact abs_le.mpr ⟨by linarith [mul_nonneg hC_nn (sq_nonneg ‖v‖)], hupper⟩

private theorem lazyMarkovOp_pow_sub_stationaryProj (k : ℕ) :
    K.lazyMarkovOp ^ (k + 1) - K.stationaryProj =
      (K.lazyMarkovOp.comp (ContinuousLinearMap.id ℂ (Ell2 Y ℂ) - K.stationaryProj)) ^ (k + 1) := by
  let L := K.lazyMarkovOp
  let P := K.stationaryProj
  let Q : Ell2 Y ℂ →L[ℂ] Ell2 Y ℂ := 1 - P
  change L ^ (k + 1) - P = (L * Q) ^ (k + 1)
  have hLP : L * P = P := K.lazyMarkovOp_comp_stationaryProj
  have hPL : P * L = P := K.stationaryProj_comp_lazyMarkovOp
  have hPP : P * P = P := K.stationaryProj_comp_self
  have hQLQ : Q * (L * Q) = L * Q := by
    have hQL : Q * L = L * Q := by
      simp [Q, sub_mul, mul_sub, hLP, hPL]
    have hQQ : Q * Q = Q := by
      simp [Q, sub_mul, mul_sub, hPP]
    calc
      Q * (L * Q) = (Q * L) * Q := (mul_assoc _ _ _).symm
      _ = (L * Q) * Q := by rw [hQL]
      _ = L * (Q * Q) := mul_assoc _ _ _
      _ = L * Q := by rw [hQQ]
  induction k with
  | zero =>
    simp [Q, mul_sub, hLP]
  | succ k ih =>
    have hQpow : Q * (L * Q) ^ (k + 1) = (L * Q) ^ (k + 1) := by
      rw [pow_succ', ← mul_assoc, hQLQ]
    calc
      L ^ (k + 2) - P = L * L ^ (k + 1) - L * P := by rw [pow_succ', hLP]
      _ = L * (L ^ (k + 1) - P) := (mul_sub _ _ _).symm
      _ = L * (L * Q) ^ (k + 1) := by rw [ih]
      _ = L * (Q * (L * Q) ^ (k + 1)) := by rw [hQpow]
      _ = (L * Q) * (L * Q) ^ (k + 1) := (mul_assoc _ _ _).symm
      _ = (L * Q) ^ (k + 2) := (pow_succ' _ _).symm

/-- Power contraction of the lazy Markov operator towards the stationary projection:
for every $k \in \mathbb{N}$,
$$\|L^k - P_\nu\| \le (1 - \kappa^2 / 4)^k.$$ -/
theorem norm_lazyMarkovOp_pow_sub_stationaryProj_le {κ : ℝ} (hκ : K.HasCheegerLowerBound κ)
    (hκ_le : κ ≤ 2) (k : ℕ) :
    ‖(K.lazyMarkovOp ^ k) - K.stationaryProj‖ ≤ (1 - κ ^ 2 / 4) ^ k := by
  cases k with
  | zero =>
    rw [pow_zero, pow_zero]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    have hsq := K.norm_sub_stationaryProj_sq_le v
    change ‖(ContinuousLinearMap.id ℂ (Ell2 Y ℂ) - K.stationaryProj) v‖ ≤ 1 * ‖v‖
    nlinarith [norm_nonneg ((ContinuousLinearMap.id ℂ (Ell2 Y ℂ) - K.stationaryProj) v),
      norm_nonneg v]
  | succ k =>
    rw [K.lazyMarkovOp_pow_sub_stationaryProj k]
    have h1 := K.norm_lazyMarkovOp_comp_sub_stationaryProj_le hκ hκ_le
    calc
      ‖(K.lazyMarkovOp.comp (ContinuousLinearMap.id ℂ (Ell2 Y ℂ) - K.stationaryProj)) ^ (k + 1)‖
          ≤ ‖K.lazyMarkovOp.comp (ContinuousLinearMap.id ℂ (Ell2 Y ℂ) - K.stationaryProj)‖ ^
              (k + 1) :=
        norm_pow_le' _ (Nat.succ_pos k)
      _ ≤ (1 - κ ^ 2 / 4) ^ (k + 1) :=
        pow_le_pow_left₀ (norm_nonneg _) h1 (k + 1)

end ReversibleMarkovKernel

/-! ### Finite Propagation for Compositions and Powers of Lazy Markov Operators -/

section PropagationPowers

variable {X : Type u} [PseudoMetricSpace X] {H₀ : Type v} [NormedAddCommGroup H₀]
  [InnerProductSpace ℂ H₀]

theorem hasPropagationLE_id :
    HasPropagationLE 0 (ContinuousLinearMap.id ℂ (Ell2 X H₀)) := by
  rw [hasPropagationLE_iff]
  refine ⟨le_rfl, fun x y hxy ↦ ?_⟩
  ext ξ
  rw [matrixEntry_apply, ContinuousLinearMap.id_apply]
  have hne : x ≠ y := fun heq ↦ by subst heq; simp at hxy
  exact deltaTensor_apply_ne hne ξ

theorem HasPropagationLE.comp {R₁ R₂ : ℝ} {T S : Ell2 X H₀ →L[ℂ] Ell2 X H₀}
    (hT : HasPropagationLE R₁ T) (hS : HasPropagationLE R₂ S) :
    HasPropagationLE (R₁ + R₂) (T.comp S) := by
  rw [hasPropagationLE_iff] at hT hS ⊢
  refine ⟨add_nonneg hT.1 hS.1, fun x y hxy ↦ ?_⟩
  ext ξ
  rw [matrixEntry_apply, ContinuousLinearMap.comp_apply, zero_apply]
  have hhas : HasSum (fun z : X ↦ deltaTensor z (S (deltaTensor y ξ) z)) (S (deltaTensor y ξ)) :=
    hasSum_deltaTensor (S (deltaTensor y ξ))
  have hmap : HasSum (fun z : X ↦ ((coordEval x).comp T) (deltaTensor z (S (deltaTensor y ξ) z)))
      (((coordEval x).comp T) (S (deltaTensor y ξ))) :=
    hhas.map ((coordEval x).comp T).toLinearMap ((coordEval x).comp T).continuous
  have hzero : ∀ z : X, ((coordEval x).comp T) (deltaTensor z (S (deltaTensor y ξ) z)) = 0 := by
    intro z
    have htri : dist x y ≤ dist x z + dist z y := dist_triangle x z y
    by_cases h1 : R₁ < dist x z
    · rw [ContinuousLinearMap.comp_apply, coordEval_apply, ← matrixEntry_apply,
        hT.2 x z h1, zero_apply]
    · have h2 : R₂ < dist z y := by linarith
      rw [ContinuousLinearMap.comp_apply, coordEval_apply, ← matrixEntry_apply S z y ξ,
        hS.2 z y h2, zero_apply, map_zero, map_zero]
      rfl
  simp_rw [hzero] at hmap
  have hres := hmap.unique hasSum_zero
  simpa only [ContinuousLinearMap.comp_apply, coordEval_apply] using hres

theorem HasPropagationLE.pow {R : ℝ} {T : Ell2 X H₀ →L[ℂ] Ell2 X H₀}
    (hT : HasPropagationLE R T) (k : ℕ) :
    HasPropagationLE ((k : ℝ) * R) (T ^ k) := by
  induction k with
  | zero =>
    rw [Nat.cast_zero, zero_mul, pow_zero]
    exact hasPropagationLE_id (X := X) (H₀ := H₀)
  | succ k ih =>
    have hmul : ((k + 1 : ℕ) : ℝ) * R = R + (k : ℝ) * R := by
      push_cast; ring
    rw [hmul, pow_succ']
    exact hT.comp ih

end PropagationPowers

namespace ReversibleMarkovKernel

variable {Y : Type u} [PseudoMetricSpace Y] (K : ReversibleMarkovKernel Y)

theorem hasPropagationLE_symMarkovOp {r : ℝ} (hr : 0 ≤ r)
    (hPi : ∀ x y : Y, r < dist x y → K.Pi x y = 0) :
    HasPropagationLE r K.symMarkovOp :=
  (hasPropagationLE_iff r K.symMarkovOp).mpr
    ⟨hr, fun x y hxy ↦ K.matrixEntry_symMarkovOp_eq_zero (hPi x y hxy)⟩

theorem hasPropagationLE_lazyMarkovOp {r : ℝ} (hr : 0 ≤ r)
    (hPi : ∀ x y : Y, r < dist x y → K.Pi x y = 0) :
    HasPropagationLE r K.lazyMarkovOp := by
  rw [lazyMarkovOp_def]
  exact ((hasPropagationLE_id (X := Y) (H₀ := ℂ)).mono hr).smul (1 / 2)
    |>.add ((K.hasPropagationLE_symMarkovOp hr hPi).smul (1 / 2))

/-- If the transition kernel $\Pi$ has range at most $r \ge 0$, then the $k$-th power of the lazy
Markov operator has propagation at most $k r$. -/
theorem hasPropagationLE_lazyMarkovOp_pow {r : ℝ} (hr : 0 ≤ r)
    (hPi : ∀ x y : Y, r < dist x y → K.Pi x y = 0) (k : ℕ) :
    HasPropagationLE ((k : ℝ) * r) (K.lazyMarkovOp ^ k) :=
  (K.hasPropagationLE_lazyMarkovOp hr hPi).pow k

end ReversibleMarkovKernel

end Papers.arxiv_2609_23004

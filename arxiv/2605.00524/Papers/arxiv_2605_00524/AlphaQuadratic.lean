module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aida Abiad, Stan van Hoesel, Valentin
   Michaux, "Optimization and complexity of inertia-type bounds on the independence and
   chromatic numbers of graph powers", arXiv:2605.00524, https://arxiv.org/abs/2605.00524.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_00524.MilpImprovements

/-!
# Linear-Time Quadratic Algorithm for $\mu_2(G)$ (`arXiv:2605.00524v3`)

This module formalizes Theorem 4.5 and Appendix B.1.2 of Aida Abiad, Stan van Hoesel, and
Valentin Michaux, *Optimization and complexity of inertia-type bounds on the independence and
chromatic numbers of graph powers* (`arXiv:2605.00524v3`), under standard Lean axioms:

1. **Prefix sums & quadratic roots**: `prefixSumsCost` computes $S_t = \sum_{s < t} m_s$ in
   `m.size` additions. Factored quadratics $a_2(x - \alpha)(x - \beta)$ ($\alpha \le \beta$)
   satisfy $(p(A))_{vv} \ge 0$ iff $\alpha \beta \ge -d_{\min}$ ($a_2 > 0$,
   `quadratic_pos_a2_diag_iff`) and $\alpha \beta \le -d_{\max}$ ($a_2 < 0$,
   `quadratic_neg_a2_diag_iff`), with real roots forced when $a_2 < 0$
   (`quadratic_real_roots_of_diag_neg_a2`) and exact block realizability given by
   `exists_open_interval_contains_block_iff` and `exists_closed_interval_avoids_outer_iff`.
2. **Monotone two-pointer scans & $\mathcal{O}(n)$ solver (`alphaSolveTwo`, Theorem 4.5)**:
   `maxInteriorWeightCost` ($a_2 > 0$), `minInteriorWeightCost` ($a_2 < 0$), and `alphaDegOneCost`
   ($a_2 = 0$) prove `G.alphaSolveTwo = G.alphaInertiaPolyOpt 2` (`alphaSolveTwo_eq`) in linear
   post-preprocessing operations (`alphaSolveTwoOps_le`), witnessed on $C_4$, $P_3$, and $K_3$.

## Main declarations

* **Prefix sums & quadratic characterization**: `prefixSumsLoop`, `prefixSumsCost`,
  `prefixSumsCost_def`, `prefixSumsCost_ops_le`, `prefixSumsCost_size`, `prefixSumsCost_getElem`,
  `prefixSumsCost_sub_eq_sum`, `alphaInertiaPolyOpt_anti`, `quadratic_real_roots_of_diag_neg_a2`,
  `quadratic_pos_a2_diag_iff`, `quadratic_neg_a2_diag_iff`,
  `exists_open_interval_contains_block_iff`, `exists_closed_interval_avoids_outer_iff`.
* **Two-pointer scans**: `maxInteriorLoop`, `maxInteriorWeightCost`, `maxInteriorWeightCost_def`,
  `maxInteriorWeightCost_ops_le`, `le_maxInteriorWeightCost`,
  `maxInteriorWeightCost_eq_zero_or_exists`, `exists_pos_a2_poly_of_maxInteriorWeight`,
  `le_obj_of_pos_a2`, `firstNegLoop`, `firstNegIdxCost`, `firstNegIdxCost_def`,
  `firstNegIdxCost_ops_le`, `minInteriorLoop`, `minInteriorWeightCost`,
  `minInteriorWeightCost_def`, `minInteriorWeightCost_ops_le`, `minInteriorWeightCost_le_of_lt`,
  `minInteriorWeightCost_eq_sum_or_exists`, `exists_neg_a2_poly_of_minInteriorWeight`,
  `le_obj_of_neg_a2`.
* **Degree-two solver & witnesses**: `alphaDegOneLoop`, `alphaDegOneCost`, `alphaDegOneCost_def`,
  `alphaDegOneCost_ops_le`, `alphaSolveTwoCost`, `alphaSolveTwoCost_def`, `alphaTwoOpsCoeff`,
  `alphaSolveTwoCost_ops_le`, `alphaSolveTwo`, `alphaSolveTwo_def`, `alphaSolveTwoOps`,
  `alphaSolveTwoOps_def`, `alphaSolveTwo_eq`, `alphaSolveTwoOps_le`,
  `alphaSolveTwo_cycleGraph_four`, `alphaSolveTwo_pathGraph_three`,
  `alphaSolveTwo_completeGraph_fin_three`.

## Source correspondence

* `FinalPaper.tex` (`arXiv:2605.00524v3`):
  - Section 4.3, Theorem 4.5 ($\mathcal{O}(n + |E(G)|)$ algorithm for $\mu_2(G)$):
    `quadratic_real_roots_of_diag_neg_a2`, `quadratic_pos_a2_diag_iff`,
    `quadratic_neg_a2_diag_iff`, `alphaSolveTwoCost`, `alphaSolveTwo_eq`, `alphaSolveTwoOps_le`.
  - Appendix B.1.2 (Prefix sums and monotone two-pointer scans for $k = 2$):
    `prefixSumsCost`, `exists_open_interval_contains_block_iff`, `maxInteriorWeightCost`,
    `exists_pos_a2_poly_of_maxInteriorWeight`, `firstNegIdxCost`,
    `exists_closed_interval_avoids_outer_iff`, `minInteriorWeightCost`,
    `exists_neg_a2_poly_of_minInteriorWeight`.
-/

public section

open scoped Finset Matrix Polynomial

namespace Papers.arxiv_2605_00524

open SimpleGraph

/-! ### 1. Prefix Sums, Quadratic Roots, and Spectral Interval Characterizations -/

section QuadraticCharacterization

/-- Tail-recursive loop building the prefix sums of `m` in `acc` while counting additions. -/
def prefixSumsLoop (m : Array ℕ) (t sum ops : ℕ) (acc : Array ℕ) : Array ℕ × ℕ :=
  if ht : t < m.size then
    prefixSumsLoop m (t + 1) (sum + m[t]) (ops + 1) (acc.push (sum + m[t]))
  else (acc, ops)
termination_by m.size - t

/-- Computes the prefix-sum array `S` of size `m.size + 1` with `S[t] = ∑_{s < t} m[s]` together
with the operation count. -/
def prefixSumsCost (m : Array ℕ) : Array ℕ × ℕ := prefixSumsLoop m 0 0 0 #[0]

/-- Definitional unfolding of `prefixSumsCost`. -/
theorem prefixSumsCost_def (m : Array ℕ) : prefixSumsCost m = prefixSumsLoop m 0 0 0 #[0] := by rfl

private lemma prefixSumsLoop_spec (m : Array ℕ) (t sum ops : ℕ) (acc : Array ℕ)
    (ht_le : t ≤ m.size) (hsize : acc.size = t + 1)
    (hsum : sum = ∑ s ∈ Finset.univ.filter (fun s : Fin m.size ↦ s.1 < t), m[s.1])
    (hacc : ∀ k (hk : k < acc.size),
      acc[k] = ∑ s ∈ Finset.univ.filter (fun s : Fin m.size ↦ s.1 < k), m[s.1]) :
    (prefixSumsLoop m t sum ops acc).2 = ops + (m.size - t) ∧
    (prefixSumsLoop m t sum ops acc).1.size = m.size + 1 ∧
    (∀ k (hk : k < (prefixSumsLoop m t sum ops acc).1.size),
      (prefixSumsLoop m t sum ops acc).1[k] =
        ∑ s ∈ Finset.univ.filter (fun s : Fin m.size ↦ s.1 < k), m[s.1]) := by
  unfold prefixSumsLoop; split_ifs with ht
  · have hsplit : Finset.univ.filter (fun s : Fin m.size ↦ s.1 < t + 1) =
        insert ⟨t, ht⟩ (Finset.univ.filter (fun s : Fin m.size ↦ s.1 < t)) := by
      ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    have hnotmem : ⟨t, ht⟩ ∉ Finset.univ.filter (fun s : Fin m.size ↦ s.1 < t) := by simp
    have hsum' : sum + m[t] =
        ∑ s ∈ Finset.univ.filter (fun s : Fin m.size ↦ s.1 < t + 1), m[s.1] := by
      rw [hsplit, Finset.sum_insert hnotmem, hsum, add_comm]
    have hsize' : (acc.push (sum + m[t])).size = (t + 1) + 1 := by rw [Array.size_push, hsize]
    have hacc' : ∀ k (hk : k < (acc.push (sum + m[t])).size), (acc.push (sum + m[t]))[k] =
        ∑ s ∈ Finset.univ.filter (fun s : Fin m.size ↦ s.1 < k), m[s.1] := fun k hk ↦ by
      by_cases hlt : k < acc.size
      · rw [Array.getElem_push_lt hlt]; exact hacc k hlt
      · obtain rfl : k = acc.size := by rw [Array.size_push] at hk; omega
        rw [Array.getElem_push_eq, hsize, hsum']
    obtain ⟨hops, hsz, hget⟩ := prefixSumsLoop_spec m (t + 1) (sum + m[t]) (ops + 1)
      (acc.push (sum + m[t])) (by omega) hsize' hsum' hacc'
    exact ⟨by omega, hsz, hget⟩
  · obtain rfl : t = m.size := by omega
    exact ⟨by omega, hsize, hacc⟩
termination_by m.size - t

private lemma prefixSumsCost_full_spec (m : Array ℕ) :
    (prefixSumsCost m).2 = m.size ∧ (prefixSumsCost m).1.size = m.size + 1 ∧
    (∀ k (hk : k < (prefixSumsCost m).1.size), (prefixSumsCost m).1[k] =
      ∑ s ∈ Finset.univ.filter (fun s : Fin m.size ↦ s.1 < k), m[s.1]) := by
  simpa [prefixSumsCost] using prefixSumsLoop_spec m 0 0 0 #[0] (Nat.zero_le _) rfl (by simp)
    (fun k hk ↦ by obtain rfl : k = 0 := Nat.lt_one_iff.mp hk; simp)

/-- Computing prefix sums uses at most `m.size` operations. -/
theorem prefixSumsCost_ops_le (m : Array ℕ) : (prefixSumsCost m).2 ≤ m.size :=
  (prefixSumsCost_full_spec m).1.le

/-- The prefix-sum array has size `m.size + 1`. -/
@[simp]
theorem prefixSumsCost_size (m : Array ℕ) : (prefixSumsCost m).1.size = m.size + 1 :=
  (prefixSumsCost_full_spec m).2.1

/-- Entry `t` of `(prefixSumsCost m).1` equals $\sum_{s < t} m_s$. -/
theorem prefixSumsCost_getElem (m : Array ℕ) (t : ℕ) (ht : t < (prefixSumsCost m).1.size) :
    (prefixSumsCost m).1[t] = ∑ s ∈ Finset.univ.filter (fun s : Fin m.size ↦ s.1 < t), m[s.1] :=
  (prefixSumsCost_full_spec m).2.2 t ht

private lemma prefixSumsCost_getD (m : Array ℕ) {t : ℕ} (ht : t ≤ m.size) :
    (prefixSumsCost m).1.getD t 0 =
      ∑ s ∈ Finset.univ.filter (fun s : Fin m.size ↦ s.1 < t), m[s.1] := by
  have hlt : t < (prefixSumsCost m).1.size := by rw [prefixSumsCost_size]; omega
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt, Option.getD_some,
    prefixSumsCost_getElem m t hlt]

private lemma prefixSumsCost_mono (m : Array ℕ) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ m.size) :
    (prefixSumsCost m).1.getD a 0 ≤ (prefixSumsCost m).1.getD b 0 := by
  rw [prefixSumsCost_getD m (hab.trans hb), prefixSumsCost_getD m hb]
  exact Finset.sum_le_sum_of_subset fun s hs ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢; omega

/-- Range-sum identity for `prefixSumsCost`: for $a \le b \le |m|$,
$S_b - S_a = \sum_{a \le s < b} m_s$. -/
theorem prefixSumsCost_sub_eq_sum (m : Array ℕ) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ m.size) :
    (prefixSumsCost m).1.getD b 0 - (prefixSumsCost m).1.getD a 0 =
      ∑ s ∈ Finset.univ.filter (fun s : Fin m.size ↦ a ≤ s.1 ∧ s.1 < b), m[s.1] := by
  rw [prefixSumsCost_getD m hb, prefixSumsCost_getD m (hab.trans hb)]
  have hdisj : Disjoint (Finset.univ.filter (fun s : Fin m.size ↦ s.1 < a))
      (Finset.univ.filter (fun s : Fin m.size ↦ a ≤ s.1 ∧ s.1 < b)) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  have hunion : Finset.univ.filter (fun s : Fin m.size ↦ s.1 < a) ∪
      Finset.univ.filter (fun s : Fin m.size ↦ a ≤ s.1 ∧ s.1 < b) =
      Finset.univ.filter (fun s : Fin m.size ↦ s.1 < b) := by
    ext s; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  rw [← hunion, Finset.sum_union hdisj, Nat.add_sub_cancel_left]

private lemma sum_filter_array_ofFn {n : ℕ} (f : Fin n → ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (∑ s ∈ Finset.univ.filter (fun s : Fin (Array.ofFn f).size ↦ P s.1), (Array.ofFn f)[s.1]) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ P j.1), f j := by
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Fintype.sum_equiv (finCongr Array.size_ofFn) _ _ fun s ↦ ?_
  by_cases hP : P s.1 <;>
    simp only [finCongr_apply, Fin.val_cast, Array.getElem_ofFn, hP, ↓reduceIte]
  exact congrArg f (Fin.ext rfl)

private lemma distinctEig_ofFn_anti {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∀ a b (ha : a < (Array.ofFn (distinctEig G)).size)
      (hb : b < (Array.ofFn (distinctEig G)).size),
      a < b → (Array.ofFn (distinctEig G))[b] < (Array.ofFn (distinctEig G))[a] := by
  intro a b ha hb hab; simp only [Array.size_ofFn, Array.getElem_ofFn] at ha hb ⊢
  exact distinctEig_strictAnti G hab

/-- Increasing the degree bound $k$ can only decrease or preserve `alphaInertiaPolyOpt`. -/
theorem alphaInertiaPolyOpt_anti {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    alphaInertiaPolyOpt G k₂ ≤ alphaInertiaPolyOpt G k₁ := by
  obtain ⟨p, hp_deg, hp_diag, hp_eq⟩ := exists_poly_eq_alphaInertiaPolyOpt G k₁
  rw [← hp_eq]; exact alphaInertiaPolyOpt_le G (hp_deg.trans hk) hp_diag

private lemma eq_quadratic_of_natDegree_le_two {p : ℝ[X]} (hp : p.natDegree ≤ 2) :
    p = Polynomial.C (p.coeff 0) + Polynomial.C (p.coeff 1) * Polynomial.X +
      Polynomial.C (p.coeff 2) * Polynomial.X ^ 2 := by
  obtain ⟨a, rfl⟩ := exists_coeffPoly_eq_of_natDegree_le hp
  rw [coeff_coeffPoly, coeff_coeffPoly, coeff_coeffPoly, coeffPoly_def, Fin.sum_univ_three]
  simp [add_assoc]

private lemma factored_quad_eq (a₂ α β : ℝ) :
    Polynomial.C a₂ * (Polynomial.X - Polynomial.C α) * (Polynomial.X - Polynomial.C β) =
      Polynomial.C (a₂ * α * β) + Polynomial.C (-a₂ * (α + β)) * Polynomial.X +
        Polynomial.C a₂ * Polynomial.X ^ 2 := by
  simp only [map_add, map_mul, map_neg]; ring

private lemma factored_quad_natDegree_le (a₂ α β : ℝ) :
    (Polynomial.C a₂ * (Polynomial.X - Polynomial.C α) *
      (Polynomial.X - Polynomial.C β)).natDegree ≤ 2 := by
  have h1 : (Polynomial.X - Polynomial.C α).natDegree ≤ 1 :=
    (Polynomial.natDegree_sub_le _ _).trans (by simp)
  have h2 : (Polynomial.X - Polynomial.C β).natDegree ≤ 1 :=
    (Polynomial.natDegree_sub_le _ _).trans (by simp)
  have h12 := (Polynomial.natDegree_C_mul_le a₂ _).trans h1
  exact Polynomial.natDegree_mul_le.trans (by omega)

private lemma factored_quad_coeffs (a₂ α β : ℝ) :
    (Polynomial.C a₂ * (Polynomial.X - Polynomial.C α) *
      (Polynomial.X - Polynomial.C β)).coeff 0 = a₂ * α * β ∧
    (Polynomial.C a₂ * (Polynomial.X - Polynomial.C α) *
      (Polynomial.X - Polynomial.C β)).coeff 2 = a₂ := by
  rw [factored_quad_eq]; simp

private lemma minDegree_le_maxDegree_real {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : (G.minDegree : ℝ) ≤ (G.maxDegree : ℝ) := by
  obtain ⟨v⟩ := ‹Nonempty V›
  exact_mod_cast (G.minDegree_le_degree v).trans (G.degree_le_maxDegree v)

/-- For $a_2 > 0$, the factored quadratic $p(x) = a_2(x - \alpha)(x - \beta)$ satisfies all
diagonal constraints $(p(A))_{vv} \ge 0$ on a nonempty graph $G$ if and only if
$-d_{\min} \le \alpha \beta$. -/
theorem quadratic_pos_a2_diag_iff {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {a₂ : ℝ} (ha₂ : 0 < a₂) (α β : ℝ) :
    (∀ v : V, 0 ≤ (Polynomial.aeval (G.adjMatrix ℝ)
      (Polynomial.C a₂ * (Polynomial.X - Polynomial.C α) *
        (Polynomial.X - Polynomial.C β))) v v) ↔ -(G.minDegree : ℝ) ≤ α * β := by
  rw [quadratic_diag_iff_min_max_degree G (factored_quad_natDegree_le a₂ α β)]
  obtain ⟨hc0, hc2⟩ := factored_quad_coeffs a₂ α β
  rw [hc0, hc2]; have hd := minDegree_le_maxDegree_real G
  exact ⟨fun ⟨hmin, _⟩ ↦ by nlinarith, fun h ↦ ⟨by nlinarith, by nlinarith⟩⟩

/-- For $a_2 < 0$, the factored quadratic $p(x) = a_2(x - \alpha)(x - \beta)$ satisfies all
diagonal constraints $(p(A))_{vv} \ge 0$ on a nonempty graph $G$ if and only if
$\alpha \beta \le -d_{\max}$. -/
theorem quadratic_neg_a2_diag_iff {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {a₂ : ℝ} (ha₂ : a₂ < 0) (α β : ℝ) :
    (∀ v : V, 0 ≤ (Polynomial.aeval (G.adjMatrix ℝ)
      (Polynomial.C a₂ * (Polynomial.X - Polynomial.C α) *
        (Polynomial.X - Polynomial.C β))) v v) ↔ α * β ≤ -(G.maxDegree : ℝ) := by
  rw [quadratic_diag_iff_min_max_degree G (factored_quad_natDegree_le a₂ α β)]
  obtain ⟨hc0, hc2⟩ := factored_quad_coeffs a₂ α β
  rw [hc0, hc2]; have hd := minDegree_le_maxDegree_real G
  exact ⟨fun ⟨_, hmax⟩ ↦ by nlinarith, fun h ↦ ⟨by nlinarith, by nlinarith⟩⟩

private lemma quadratic_factor_or_pos_of_pos_a2 {p : ℝ[X]} (hp : p.natDegree ≤ 2)
    (ha₂ : 0 < p.coeff 2) :
    (∀ x : ℝ, 0 < p.eval x) ∨ ∃ α β : ℝ, α ≤ β ∧
      p = Polynomial.C (p.coeff 2) * (Polynomial.X - Polynomial.C α) *
        (Polynomial.X - Polynomial.C β) := by
  set a₀ := p.coeff 0; set a₁ := p.coeff 1; set a₂ := p.coeff 2
  have hquad := eq_quadratic_of_natDegree_le_two hp
  let Δ : ℝ := a₁ ^ 2 - 4 * a₀ * a₂
  by_cases hΔ : Δ < 0
  · left; intro x
    have hev : p.eval x = a₀ + a₁ * x + a₂ * x ^ 2 := by conv_lhs => rw [hquad]; simp
    have hid : 4 * a₂ * (a₀ + a₁ * x + a₂ * x ^ 2) = (2 * a₂ * x + a₁) ^ 2 - Δ := by
      dsimp [Δ]; ring
    rw [hev]; nlinarith [sq_nonneg (2 * a₂ * x + a₁)]
  · right; push Not at hΔ
    let s := Real.sqrt Δ; have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg Δ
    have hs_sq : s ^ 2 = Δ := Real.sq_sqrt hΔ
    let α := (-a₁ - s) / (2 * a₂); let β := (-a₁ + s) / (2 * a₂)
    have hαβ : α ≤ β := div_le_div_of_nonneg_right (by linarith) (by linarith)
    have hsum : -a₂ * (α + β) = a₁ := by dsimp [α, β]; field_simp [ha₂.ne']; ring
    have hprod : a₂ * α * β = a₀ := by
      calc a₂ * α * β = a₂ * ((a₁ ^ 2 - s ^ 2) / (4 * a₂ ^ 2)) := by dsimp [α, β]; ring
        _ = a₀ := by rw [hs_sq]; dsimp [Δ]; field_simp [ha₂.ne']; ring
    refine ⟨α, β, hαβ, ?_⟩
    conv_lhs => rw [hquad]
    rw [factored_quad_eq, hprod, hsum]

/-- Every quadratic polynomial $p \in \mathbb{R}_2[x]$ with $p_2 < 0$ satisfying $(p(A))_{vv} \ge 0$
on a nonempty graph $G$ has real roots $\alpha \le \beta$ with $\alpha \beta \le -d_{\max}$. -/
theorem quadratic_real_roots_of_diag_neg_a2 {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {p : ℝ[X]} (hp : p.natDegree ≤ 2)
    (ha₂ : p.coeff 2 < 0)
    (hdiag : ∀ v : V, 0 ≤ (Polynomial.aeval (G.adjMatrix ℝ) p) v v) :
    ∃ α β : ℝ, α ≤ β ∧ α * β ≤ -(G.maxDegree : ℝ) ∧
      p = Polynomial.C (p.coeff 2) * (Polynomial.X - Polynomial.C α) *
        (Polynomial.X - Polynomial.C β) := by
  obtain ⟨_, hmax⟩ := (quadratic_diag_iff_min_max_degree G hp).mp hdiag
  set a₀ := p.coeff 0; set a₁ := p.coeff 1; set a₂ := p.coeff 2
  have ha₀ : 0 ≤ a₀ := by nlinarith [show (0 : ℝ) ≤ (G.maxDegree : ℝ) from Nat.cast_nonneg _]
  let Δ : ℝ := a₁ ^ 2 - 4 * a₀ * a₂
  have hΔ : 0 ≤ Δ := by dsimp [Δ]; nlinarith [sq_nonneg a₁]
  let s := Real.sqrt Δ; have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg Δ
  have hs_sq : s ^ 2 = Δ := Real.sq_sqrt hΔ
  let α := (-a₁ + s) / (2 * a₂); let β := (-a₁ - s) / (2 * a₂)
  have hαβ : α ≤ β := div_le_div_of_nonpos_of_le (by linarith) (by linarith)
  have hsum : -a₂ * (α + β) = a₁ := by dsimp [α, β]; field_simp [ha₂.ne]; ring
  have hprod : a₂ * α * β = a₀ := by
    calc a₂ * α * β = a₂ * ((a₁ ^ 2 - s ^ 2) / (4 * a₂ ^ 2)) := by dsimp [α, β]; ring
      _ = a₀ := by rw [hs_sq]; dsimp [Δ]; field_simp [ha₂.ne]; ring
  have hp_eq :
      p = Polynomial.C a₂ * (Polynomial.X - Polynomial.C α) * (Polynomial.X - Polynomial.C β) := by
    conv_lhs => rw [eq_quadratic_of_natDegree_le_two hp]
    rw [factored_quad_eq, hprod, hsum]
  rw [hp_eq] at hdiag
  exact ⟨α, β, hαβ, (quadratic_neg_a2_diag_iff G ha₂ α β).mp hdiag, hp_eq⟩

/-- Open-interval block realizability ($a_2 > 0$): for strictly decreasing
$\theta : \mathrm{Fin}\,m \to \mathbb{R}$, $K \le 0$, and $l \le r < m$, the block $[l, r]$ lies
strictly inside $(\alpha, \beta)$ for some $\alpha \le \beta$ with $K \le \alpha \beta$ if and
only if $K < \theta_l \theta_r$. -/
theorem exists_open_interval_contains_block_iff {m : ℕ} (θ : Fin m → ℝ) (hθ : StrictAnti θ)
    {K : ℝ} (hK : K ≤ 0) {l r : ℕ} (hlr : l ≤ r) (hr : r < m) :
    (∃ α β : ℝ, α ≤ β ∧ K ≤ α * β ∧
        ∀ j : Fin m, l ≤ j.1 ∧ j.1 ≤ r → α < θ j ∧ θ j < β) ↔
      K < θ ⟨l, lt_of_le_of_lt hlr hr⟩ * θ ⟨r, hr⟩ := by
  let jl : Fin m := ⟨l, lt_of_le_of_lt hlr hr⟩; let jr : Fin m := ⟨r, hr⟩
  have hθ_lr : θ jr ≤ θ jl := hθ.antitone (Fin.le_def.mpr hlr)
  refine ⟨fun ⟨α, β, _, hprod, hmem⟩ ↦ ?_, fun hlt ↦ ?_⟩
  · obtain ⟨hα_r, _⟩ := hmem jr ⟨hlr, le_rfl⟩; obtain ⟨_, hβ_l⟩ := hmem jl ⟨le_rfl, hlr⟩
    rcases lt_trichotomy (θ jr) 0 with hr_neg | hr_zero | hr_pos
    · rcases lt_trichotomy (θ jl) 0 with hl_neg | hl_zero | hl_pos
      · linarith [mul_pos_of_neg_of_neg hl_neg hr_neg]
      · rw [hl_zero, zero_mul]; nlinarith
      · nlinarith
    · rw [hr_zero, mul_zero]; nlinarith
    · linarith [mul_pos (hr_pos.trans_le hθ_lr) hr_pos]
  · by_cases hr_pos : 0 < θ jr
    · refine ⟨θ jr / 2, θ jl + 1, by linarith,
        by linarith [mul_pos (show 0 < θ jr / 2 by linarith) (show 0 < θ jl + 1 by linarith)],
        fun j hj ↦ ⟨by linarith [hθ.antitone (show j ≤ jr from Fin.le_def.mpr hj.2)],
                    by linarith [hθ.antitone (show jl ≤ j from Fin.le_def.mpr hj.1)]⟩⟩
    · by_cases hl_neg : θ jl < 0
      · refine ⟨θ jr - 1, θ jl / 2, by linarith, ?_,
          fun j hj ↦ ⟨by linarith [hθ.antitone (show j ≤ jr from Fin.le_def.mpr hj.2)],
                      by linarith [hθ.antitone (show jl ≤ j from Fin.le_def.mpr hj.1)]⟩⟩
        have h1 : θ jr - 1 < 0 := by linarith
        linarith [mul_pos_of_neg_of_neg h1 (show θ jl / 2 < 0 by linarith)]
      · push Not at hr_pos hl_neg
        let δ : ℝ := θ jl * θ jr - K; have hδ : 0 < δ := by dsimp [δ]; linarith
        let D : ℝ := θ jl - θ jr + 1; have hD : 1 ≤ D := by dsimp [D]; linarith
        let ε : ℝ := min 1 (δ / D)
        have hε_pos : 0 < ε := lt_min zero_lt_one (div_pos hδ (by linarith))
        have hεD : ε * (θ jl - θ jr + ε) ≤ δ := by
          calc ε * (θ jl - θ jr + ε)
            _ ≤ ε * D := mul_le_mul_of_nonneg_left
                (by dsimp [D]; linarith [min_le_left 1 (δ / D)]) hε_pos.le
            _ ≤ (δ / D) * D := mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)
            _ = δ := div_mul_cancel₀ δ (by linarith)
        refine ⟨θ jr - ε, θ jl + ε, by linarith, ?_,
          fun j hj ↦ ⟨by linarith [hθ.antitone (show j ≤ jr from Fin.le_def.mpr hj.2)],
                      by linarith [hθ.antitone (show jl ≤ j from Fin.le_def.mpr hj.1)]⟩⟩
        have hid : (θ jr - ε) * (θ jl + ε) = θ jl * θ jr - ε * (θ jl - θ jr + ε) := by ring
        rw [hid]; dsimp [δ] at hεD; linarith

/-- Closed-interval outer-avoidance realizability ($a_2 < 0$): for $\theta_i > 0$, $\theta_q < 0$,
and $K < 0$, there exist $\alpha \le \beta$ with $\alpha \beta \le K$, $\theta_q < \alpha$, and
$\beta < \theta_i$ if and only if $\theta_i \theta_q < K$. -/
theorem exists_closed_interval_avoids_outer_iff {m : ℕ} (θ : Fin m → ℝ) {K : ℝ} (hK : K < 0)
    {i q : ℕ} (hi : i < m) (hq : q < m) (hθi : 0 < θ ⟨i, hi⟩) (hθq : θ ⟨q, hq⟩ < 0) :
    (∃ α β : ℝ, α ≤ β ∧ α * β ≤ K ∧ θ ⟨q, hq⟩ < α ∧ β < θ ⟨i, hi⟩) ↔
      θ ⟨i, hi⟩ * θ ⟨q, hq⟩ < K := by
  let ji : Fin m := ⟨i, hi⟩; let jq : Fin m := ⟨q, hq⟩
  refine ⟨fun ⟨α, β, hαβ, hprod, hqα, hβi⟩ ↦ ?_, fun hlt ↦ ?_⟩
  · have hα_neg : α < 0 := by by_contra h0; push Not at h0; nlinarith [h0.trans hαβ]
    have hβ_pos : 0 < β := by
      by_contra h0; push Not at h0; linarith [mul_nonneg_of_nonpos_of_nonpos hα_neg.le h0]
    nlinarith
  · have hprod_neg : θ ji * θ jq < 0 := mul_neg_of_pos_of_neg hθi hθq
    let r : ℝ := K / (θ ji * θ jq)
    have hr_pos : 0 < r := div_pos_of_neg_of_neg hK hprod_neg
    have hr_lt_one : r < 1 := (div_lt_one_of_neg hprod_neg).mpr hlt
    let t : ℝ := (1 + r) / 2
    have ht_pos : 0 < t := by dsimp [t]; linarith
    have ht_lt_one : t < 1 := by dsimp [t]; linarith
    have ht_sq : r < t ^ 2 := by
      have hid : t ^ 2 - r = (1 - r) ^ 2 / 4 := by dsimp [t]; ring
      linarith [div_pos (sq_pos_of_pos (show 0 < 1 - r by linarith)) (by norm_num : (0 : ℝ) < 4)]
    refine ⟨t * θ jq, t * θ ji,
      by linarith [mul_neg_of_pos_of_neg ht_pos hθq, mul_pos ht_pos hθi], ?_,
      by nlinarith, by nlinarith⟩
    have hid : (t * θ jq) * (t * θ ji) = t ^ 2 * (θ ji * θ jq) := by ring
    have hrK : r * (θ ji * θ jq) = K := div_mul_cancel₀ K hprod_neg.ne
    rw [hid]; nlinarith

end QuadraticCharacterization

/-! ### 2. Two-Pointer Linear-Time Algorithm for $a_2 > 0$ (Algorithm 1) -/

section PositiveLeadingCase

/-- Monotone two-pointer loop for maximizing open-interval weight when $a_2 > 0$. -/
noncomputable def maxInteriorLoop (θ : Array ℝ) (S : Array ℕ) (K : ℝ)
    (i j best ops : ℕ) : ℕ × ℕ :=
  if hi : i < θ.size then
    if h : ∃ hj : j < θ.size, K < θ[i] * θ[j] then
      maxInteriorLoop θ S K i (j + 1) best (ops + 2)
    else
      maxInteriorLoop θ S K (i + 1) (max j (i + 1))
        (max best (S.getD j 0 - S.getD i 0)) (ops + 3)
  else (best, ops)
termination_by (θ.size - i) + (θ.size - j)
decreasing_by all_goals first | omega | (obtain ⟨_, _⟩ := h; omega)

/-- Linear-time two-pointer procedure `MaxInteriorWeight` ($a_2 > 0$) computing the maximum
feasible open-interval multiplicity and operation count. -/
noncomputable def maxInteriorWeightCost (θ : Array ℝ) (m : Array ℕ) (K : ℝ) : ℕ × ℕ :=
  let pref := prefixSumsCost m; let loop := maxInteriorLoop θ pref.1 K 0 0 0 0
  (loop.1, pref.2 + loop.2)

/-- Definitional unfolding of `maxInteriorWeightCost`. -/
theorem maxInteriorWeightCost_def (θ : Array ℝ) (m : Array ℕ) (K : ℝ) :
    maxInteriorWeightCost θ m K =
      let pref := prefixSumsCost m; let loop := maxInteriorLoop θ pref.1 K 0 0 0 0
      (loop.1, pref.2 + loop.2) := by rfl

private lemma maxInteriorLoop_ops_le (θ : Array ℝ) (S : Array ℕ) (K : ℝ) (i j best ops : ℕ) :
    (maxInteriorLoop θ S K i j best ops).2 ≤ ops + 3 * ((θ.size - i) + (θ.size - j)) := by
  unfold maxInteriorLoop; split_ifs with hi h
  · obtain ⟨hj, _⟩ := h
    exact (maxInteriorLoop_ops_le θ S K i (j + 1) best (ops + 2)).trans (by omega)
  · exact (maxInteriorLoop_ops_le θ S K (i + 1) (max j (i + 1)) _ (ops + 3)).trans (by omega)
  · omega
termination_by (θ.size - i) + (θ.size - j)
decreasing_by all_goals omega

private lemma le_maxInteriorLoop_fst (θ : Array ℝ) (S : Array ℕ) (K : ℝ) (i j best ops : ℕ) :
    best ≤ (maxInteriorLoop θ S K i j best ops).1 := by
  unfold maxInteriorLoop; split_ifs with hi h
  · exact le_maxInteriorLoop_fst θ S K i (j + 1) best (ops + 2)
  · exact (le_max_left _ _).trans (le_maxInteriorLoop_fst θ S K (i + 1) (max j (i + 1)) _ (ops + 3))
  · exact le_rfl
termination_by (θ.size - i) + (θ.size - j)
decreasing_by all_goals first | omega | (obtain ⟨_, _⟩ := h; omega)

/-- `maxInteriorWeightCost` performs at most `m.size + 6 * θ.size` operations. -/
theorem maxInteriorWeightCost_ops_le (θ : Array ℝ) (m : Array ℕ) (K : ℝ) :
    (maxInteriorWeightCost θ m K).2 ≤ m.size + 6 * θ.size := by
  rw [maxInteriorWeightCost_def]; dsimp only
  have hp := prefixSumsCost_ops_le m
  have hl := maxInteriorLoop_ops_le θ (prefixSumsCost m).1 K 0 0 0 0
  omega

private lemma maxInteriorLoop_advance_i_inv {θ : Array ℝ}
    (hθ : ∀ a b (ha : a < θ.size) (hb : b < θ.size), a < b → θ[b] < θ[a])
    {K : ℝ} (hK : K ≤ 0) {i j : ℕ} (hi : i < θ.size)
    (hinv : ∀ r, i ≤ r → r < j → ∀ (hi' : i < θ.size) (hr : r < θ.size), K < θ[i] * θ[r]) :
    ∀ r, i + 1 ≤ r → r < max j (i + 1) →
      ∀ (hi1 : i + 1 < θ.size) (hr : r < θ.size), K < θ[i + 1] * θ[r] := by
  intro r hir hrmax hi1 hr
  have hprod : K < θ[i] * θ[r] := hinv r (by omega) (by omega) hi hr
  have hθ_ii1 : θ[i + 1] < θ[i] := hθ i (i + 1) hi hi1 (by omega)
  have hθ_ri1 : θ[r] ≤ θ[i + 1] := by
    rcases eq_or_lt_of_le hir with rfl | hlt
    · exact le_rfl
    · exact (hθ (i + 1) r hi1 hr hlt).le
  rcases lt_trichotomy θ[i + 1] 0 with hneg | hzero | hpos
  · linarith [mul_pos_of_neg_of_neg hneg (hθ_ri1.trans_lt hneg)]
  · rw [hzero, zero_mul]
    linarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ θ[i] by linarith) (hθ_ri1.trans_eq hzero)]
  · rcases lt_trichotomy θ[r] 0 with hr_neg | hr_zero | hr_pos
    · linarith [mul_lt_mul_of_neg_right hθ_ii1 hr_neg]
    · rw [hr_zero, mul_zero] at hprod ⊢; exact hprod
    · linarith [mul_pos hpos hr_pos]

private lemma maxInteriorLoop_spec {θ : Array ℝ} {m : Array ℕ} (hm : m.size = θ.size)
    (hθ : ∀ a b (ha : a < θ.size) (hb : b < θ.size), a < b → θ[b] < θ[a])
    {K : ℝ} (hK : K ≤ 0) (i j best ops : ℕ) (hij : i ≤ j) (hj_le : j ≤ θ.size)
    (hinv : ∀ r, i ≤ r → r < j → ∀ (hi : i < θ.size) (hr : r < θ.size), K < θ[i] * θ[r])
    (hbest_sound : best = 0 ∨ ∃ (l r : ℕ) (hl : l < θ.size) (hr : r < θ.size), l ≤ r ∧
      K < θ[l] * θ[r] ∧ (prefixSumsCost m).1.getD (r + 1) 0 - (prefixSumsCost m).1.getD l 0 =
        best) :
    let res := maxInteriorLoop θ (prefixSumsCost m).1 K i j best ops
    (res.1 = 0 ∨ ∃ (l r : ℕ) (hl : l < θ.size) (hr : r < θ.size), l ≤ r ∧ K < θ[l] * θ[r] ∧
      (prefixSumsCost m).1.getD (r + 1) 0 - (prefixSumsCost m).1.getD l 0 = res.1) ∧
    (∀ l r (hl : l < θ.size) (hr : r < θ.size), i ≤ l → l ≤ r → K < θ[l] * θ[r] →
      (prefixSumsCost m).1.getD (r + 1) 0 - (prefixSumsCost m).1.getD l 0 ≤ res.1) := by
  unfold maxInteriorLoop; split_ifs with hi h
  · obtain ⟨hj, hprod⟩ := h
    refine maxInteriorLoop_spec hm hθ hK i (j + 1) best (ops + 2) (by omega) (by omega)
      (fun r hir hrj1 hi' hr ↦ ?_) hbest_sound
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hrj1) with rfl | hrlt
    · exact hprod
    · exact hinv r hir hrlt hi' hr
  · set S := (prefixSumsCost m).1; set cand := S.getD j 0 - S.getD i 0
    have hsound' : max best cand = 0 ∨ ∃ (l r : ℕ) (hl : l < θ.size) (hr : r < θ.size),
        l ≤ r ∧ K < θ[l] * θ[r] ∧ S.getD (r + 1) 0 - S.getD l 0 = max best cand := by
      rcases max_choice best cand with hmax | hmax
      · rw [hmax]; exact hbest_sound
      · rw [hmax]; rcases eq_or_lt_of_le hij with rfl | hij_lt
        · left; simp [cand]
        · right; let r₀ := j - 1; have hr₀ : r₀ < θ.size := by omega
          exact ⟨i, r₀, hi, hr₀, by omega, hinv r₀ (by omega) (by omega) hi hr₀,
            by simp [cand, show r₀ + 1 = j by omega]⟩
    obtain ⟨hsnd, hcmp⟩ := maxInteriorLoop_spec hm hθ hK (i + 1) (max j (i + 1)) (max best cand)
      (ops + 3) (by omega) (by omega) (maxInteriorLoop_advance_i_inv hθ hK hi hinv) hsound'
    refine ⟨hsnd, fun l r hl hr hil hlr hKlr ↦ ?_⟩
    rcases eq_or_lt_of_le hil with rfl | hil_lt
    · have hr_lt_j : r < j := by
        by_cases hj : j < θ.size
        · have hprod : ¬ (K < θ[i] * θ[j]) := fun hp ↦ h ⟨hj, hp⟩
          by_contra hge; push Not at hge
          have hθ_rj : θ[r] ≤ θ[j] := by
            rcases eq_or_lt_of_le hge with rfl | hlt
            · exact le_rfl
            · exact (hθ j r hj hr hlt).le
          have hθ_ji : θ[j] ≤ θ[i] := by
            rcases eq_or_lt_of_le hij with rfl | hlt
            · exact le_rfl
            · exact (hθ i j hi hj hlt).le
          rcases lt_trichotomy θ[i] 0 with hi_neg | hi_zero | hi_pos
          · linarith [mul_pos_of_neg_of_neg hi_neg (hθ_ji.trans_lt hi_neg)]
          · rw [hi_zero, zero_mul] at hKlr hprod; exact hprod hKlr
          · linarith [mul_le_mul_of_nonneg_left hθ_rj hi_pos.le]
        · omega
      exact (Nat.sub_le_sub_right (prefixSumsCost_mono m (by omega) (by omega)) _).trans
        ((le_max_right _ _).trans
          (le_maxInteriorLoop_fst θ S K (i + 1) (max j (i + 1)) (max best cand) (ops + 3)))
    · exact hcmp l r hl hr (by omega) hlr hKlr
  · exact ⟨hbest_sound, fun l r hl _ hil _ _ ↦ by omega⟩
termination_by (θ.size - i) + (θ.size - j)
decreasing_by all_goals omega

private lemma prefixSumsCost_closed_block_eq (m : Array ℕ) {l r : ℕ} (hlr : l ≤ r)
    (hr : r < m.size) :
    (prefixSumsCost m).1.getD (r + 1) 0 - (prefixSumsCost m).1.getD l 0 =
      ∑ s ∈ Finset.univ.filter (fun s : Fin m.size ↦ l ≤ s.1 ∧ s.1 ≤ r), m[s.1] := by
  have hfilt : Finset.univ.filter (fun s : Fin m.size ↦ l ≤ s.1 ∧ s.1 < r + 1) =
      Finset.univ.filter (fun s : Fin m.size ↦ l ≤ s.1 ∧ s.1 ≤ r) := by
    ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  rw [prefixSumsCost_sub_eq_sum m (a := l) (b := r + 1) (by omega) (by omega), hfilt]

/-- Completeness of `maxInteriorWeightCost`: every feasible contiguous block $[l, r]$ with
$K < \theta_l \theta_r$ has total multiplicity bounded by `(maxInteriorWeightCost θ m K).1`. -/
theorem le_maxInteriorWeightCost {θ : Array ℝ} {m : Array ℕ} (hm : m.size = θ.size)
    (hθ : ∀ a b (ha : a < θ.size) (hb : b < θ.size), a < b → θ[b] < θ[a])
    {K : ℝ} (hK : K ≤ 0) {l r : ℕ} (hl : l < θ.size) (hr : r < θ.size) (hlr : l ≤ r)
    (hprod : K < θ[l] * θ[r]) :
    ∑ s ∈ Finset.univ.filter (fun s : Fin m.size ↦ l ≤ s.1 ∧ s.1 ≤ r), m[s.1] ≤
      (maxInteriorWeightCost θ m K).1 := by
  rw [maxInteriorWeightCost_def, ← prefixSumsCost_closed_block_eq m hlr (hm ▸ hr)]
  exact (maxInteriorLoop_spec hm hθ hK 0 0 0 0 le_rfl (Nat.zero_le _)
    (fun _ _ hr0 ↦ by omega) (Or.inl rfl)).2 l r hl hr (Nat.zero_le _) hlr hprod

/-- Soundness of `maxInteriorWeightCost`: the output is either `0` or attained by some block
$[l, r]$ with $l \le r < |\theta|$ and $K < \theta_l \theta_r$. -/
theorem maxInteriorWeightCost_eq_zero_or_exists {θ : Array ℝ} {m : Array ℕ} (hm : m.size = θ.size)
    (hθ : ∀ a b (ha : a < θ.size) (hb : b < θ.size), a < b → θ[b] < θ[a])
    {K : ℝ} (hK : K ≤ 0) :
    (maxInteriorWeightCost θ m K).1 = 0 ∨
      ∃ (l r : ℕ) (hl : l < θ.size) (hr : r < θ.size), l ≤ r ∧ K < θ[l] * θ[r] ∧
        ∑ s ∈ Finset.univ.filter (fun s : Fin m.size ↦ l ≤ s.1 ∧ s.1 ≤ r), m[s.1] =
          (maxInteriorWeightCost θ m K).1 := by
  rcases (maxInteriorLoop_spec hm hθ hK 0 0 0 0 le_rfl (Nat.zero_le _)
    (fun _ _ hr0 ↦ by omega) (Or.inl rfl)).1 with h0 | ⟨l, r, hl, hr, hlr, hprod, heq⟩
  · rw [maxInteriorWeightCost_def]; exact Or.inl h0
  · rw [maxInteriorWeightCost_def]
    exact Or.inr ⟨l, r, hl, hr, hlr, hprod,
      (prefixSumsCost_closed_block_eq m hlr (hm ▸ hr)).symm.trans heq⟩

private lemma pos_a2_eval_neg_iff {a₂ : ℝ} (ha₂ : 0 < a₂) {α β : ℝ} (hαβ : α ≤ β) (x : ℝ) :
    (Polynomial.C a₂ * (Polynomial.X - Polynomial.C α) *
      (Polynomial.X - Polynomial.C β)).eval x < 0 ↔ α < x ∧ x < β := by
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
  · have hmul : (x - α) * (x - β) < 0 := by nlinarith
    refine ⟨by by_contra hle; push Not at hle
               linarith [mul_nonneg_of_nonpos_of_nonpos (show x - α ≤ 0 by linarith)
                 (show x - β ≤ 0 by linarith)],
            by by_contra hge; push Not at hge
               linarith [mul_nonneg (show 0 ≤ x - α by linarith) (show 0 ≤ x - β by linarith)]⟩
  · nlinarith [mul_neg_of_pos_of_neg (show 0 < x - α by linarith) (show x - β < 0 by linarith)]

private lemma card_nonneg_add_card_neg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℝ[X]) :
    #{i : Fin (Fintype.card V) | 0 ≤ p.eval (G.adjEigenvalues i)} +
      #{i : Fin (Fintype.card V) | p.eval (G.adjEigenvalues i) < 0} = Fintype.card V := by
  have hdisj : Disjoint
      (Finset.univ.filter fun i : Fin (Fintype.card V) ↦ 0 ≤ p.eval (G.adjEigenvalues i))
      (Finset.univ.filter fun i : Fin (Fintype.card V) ↦ p.eval (G.adjEigenvalues i) < 0) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ not_lt_of_ge h1 h2
  have hunion :
      (Finset.univ.filter fun i : Fin (Fintype.card V) ↦ 0 ≤ p.eval (G.adjEigenvalues i)) ∪
        (Finset.univ.filter fun i : Fin (Fintype.card V) ↦ p.eval (G.adjEigenvalues i) < 0) =
      Finset.univ := by
    ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact le_or_gt 0 _
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]

/-- Lower bound on every admissible quadratic with $a_2 > 0$: the number of nonnegative eigenvalues
is at least $|V| - \mathrm{MaxInteriorWeight}(\theta, m, -d_{\min})$. -/
theorem le_obj_of_pos_a2 {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {p : ℝ[X]} (hp : p.natDegree ≤ 2)
    (ha₂ : 0 < p.coeff 2)
    (hdiag : ∀ v : V, 0 ≤ (Polynomial.aeval (G.adjMatrix ℝ) p) v v) :
    Fintype.card V -
      (maxInteriorWeightCost (Array.ofFn (distinctEig G)) (Array.ofFn (distinctEigMult G))
        (-(G.minDegree : ℝ))).1 ≤
      #{i : Fin (Fintype.card V) | 0 ≤ p.eval (G.adjEigenvalues i)} := by
  rcases quadratic_factor_or_pos_of_pos_a2 hp ha₂ with hpos_all | ⟨α, β, hαβ, hp_eq⟩
  · rw [Finset.filter_true_of_mem (fun i _ ↦ (hpos_all _).le), Finset.card_univ, Fintype.card_fin]
    exact Nat.sub_le _ _
  · have hK_prod : -(G.minDegree : ℝ) ≤ α * β := by
      rw [hp_eq] at hdiag; exact (quadratic_pos_a2_diag_iff G ha₂ α β).mp hdiag
    have hK_le : -(G.minDegree : ℝ) ≤ 0 := neg_nonpos.mpr (Nat.cast_nonneg _)
    have hpart := card_nonneg_add_card_neg G p
    suffices hneg_le : #{i : Fin (Fintype.card V) | p.eval (G.adjEigenvalues i) < 0} ≤
        (maxInteriorWeightCost (Array.ofFn (distinctEig G)) (Array.ofFn (distinctEigMult G))
          (-(G.minDegree : ℝ))).1 by omega
    rw [card_adjEigenvalues_eval_filter_eq_sum_distinctEig G p (· < 0)]
    let I := Finset.univ.filter fun j : Fin (numDistinctEigenvalues G) ↦
      α < distinctEig G j ∧ distinctEig G j < β
    have hfilt_eq : (Finset.univ.filter fun j : Fin (numDistinctEigenvalues G) ↦
        p.eval (distinctEig G j) < 0) = I := by
      ext j; simp only [I, Finset.mem_filter, Finset.mem_univ, true_and]
      conv_lhs => rw [hp_eq]
      exact pos_a2_eval_neg_iff ha₂ hαβ (distinctEig G j)
    rw [hfilt_eq]
    by_cases hI : I.Nonempty
    · let jl := I.min' hI; let jr := I.max' hI
      have hlr : jl.1 ≤ jr.1 := Fin.le_def.mp (Finset.min'_le I jr (Finset.max'_mem I hI))
      have hI_block : I = Finset.univ.filter
          (fun j : Fin (numDistinctEigenvalues G) ↦ jl.1 ≤ j.1 ∧ j.1 ≤ jr.1) := by
        ext j; refine ⟨fun hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ j,
            Fin.le_def.mp (Finset.min'_le I j hj), Fin.le_def.mp (Finset.le_max' I j hj)⟩,
          fun hj ↦ ?_⟩
        obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hj).2
        have hjl_mem := (Finset.mem_filter.mp (Finset.min'_mem I hI)).2
        have hjr_mem := (Finset.mem_filter.mp (Finset.max'_mem I hI)).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ j,
          by linarith [(distinctEig_strictAnti G).antitone (show j ≤ jr from Fin.le_def.mpr h2)],
          by linarith [(distinctEig_strictAnti G).antitone (show jl ≤ j from Fin.le_def.mpr h1)]⟩
      have hK_lt : -(G.minDegree : ℝ) < distinctEig G jl * distinctEig G jr := by
        refine (exists_open_interval_contains_block_iff (distinctEig G) (distinctEig_strictAnti G)
          hK_le hlr jr.2).mp ⟨α, β, hαβ, hK_prod, fun j hj ↦ ?_⟩
        have hjI : j ∈ I := hI_block ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
        exact (Finset.mem_filter.mp hjI).2
      rw [hI_block, ← sum_filter_array_ofFn (distinctEigMult G) (fun x ↦ jl.1 ≤ x ∧ x ≤ jr.1)]
      exact le_maxInteriorWeightCost (θ := Array.ofFn (distinctEig G))
        (m := Array.ofFn (distinctEigMult G)) (by simp) (distinctEig_ofFn_anti G) hK_le
        (by simp [jl.2]) (by simp [jr.2]) hlr (by simpa using hK_lt)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hI, Finset.sum_empty]; exact Nat.zero_le _

/-- Root-witness extraction for the $a_2 > 0$ two-pointer scan: on any nonempty graph $G$, there
exist roots $\alpha \le \beta$ with $-d_{\min} \le \alpha \beta$ such that
$p(x) = (x - \alpha)(x - \beta)$ satisfies all diagonal constraints and attains objective value
$|V| - \mathrm{MaxInteriorWeight}(\theta, m, -d_{\min})$. -/
theorem exists_pos_a2_poly_of_maxInteriorWeight {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ α β : ℝ, α ≤ β ∧ -(G.minDegree : ℝ) ≤ α * β ∧
      let p := (Polynomial.X - Polynomial.C α) * (Polynomial.X - Polynomial.C β)
      p.natDegree ≤ 2 ∧
      (∀ v : V, 0 ≤ (Polynomial.aeval (G.adjMatrix ℝ) p) v v) ∧
      #{i : Fin (Fintype.card V) | 0 ≤ p.eval (G.adjEigenvalues i)} =
        Fintype.card V -
          (maxInteriorWeightCost (Array.ofFn (distinctEig G)) (Array.ofFn (distinctEigMult G))
            (-(G.minDegree : ℝ))).1 := by
  have hK_le : -(G.minDegree : ℝ) ≤ 0 := neg_nonpos.mpr (Nat.cast_nonneg _)
  rcases maxInteriorWeightCost_eq_zero_or_exists
      (θ := Array.ofFn (distinctEig G)) (m := Array.ofFn (distinctEigMult G))
      (by simp) (distinctEig_ofFn_anti G) hK_le with h0 | ⟨l, r, hl, hr, hlr, hprod, hsum_eq⟩
  · refine ⟨1, 1, le_rfl, by linarith, ?_⟩; dsimp only
    set p := (Polynomial.X - Polynomial.C (1 : ℝ)) * (Polynomial.X - Polynomial.C (1 : ℝ))
    have hp1 : p = Polynomial.C 1 * (Polynomial.X - Polynomial.C 1) *
        (Polynomial.X - Polynomial.C 1) := by simp [p]
    have hdiag : ∀ v : V, 0 ≤ (Polynomial.aeval (G.adjMatrix ℝ) p) v v := by
      rw [hp1, quadratic_pos_a2_diag_iff G one_pos 1 1]; linarith
    refine ⟨hp1 ▸ factored_quad_natDegree_le 1 1 1, hdiag, ?_⟩
    rw [Finset.filter_true_of_mem (fun i _ ↦ by
      simp only [p, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      nlinarith), Finset.card_univ, Fintype.card_fin, h0, Nat.sub_zero]
  · have hr' : r < numDistinctEigenvalues G := by simpa using hr
    obtain ⟨α, β, hαβ, hK_ab, hmem⟩ :=
      (exists_open_interval_contains_block_iff (distinctEig G) (distinctEig_strictAnti G)
        hK_le hlr hr').mpr (by simpa using hprod)
    refine ⟨α, β, hαβ, hK_ab, ?_⟩; dsimp only
    set p := (Polynomial.X - Polynomial.C α) * (Polynomial.X - Polynomial.C β)
    have hp1 : p = Polynomial.C 1 * (Polynomial.X - Polynomial.C α) *
        (Polynomial.X - Polynomial.C β) := by simp [p]
    have hdeg : p.natDegree ≤ 2 := hp1 ▸ factored_quad_natDegree_le 1 α β
    have hdiag : ∀ v : V, 0 ≤ (Polynomial.aeval (G.adjMatrix ℝ) p) v v := by
      rw [hp1, quadratic_pos_a2_diag_iff G one_pos α β]; exact hK_ab
    have hc2 : 0 < p.coeff 2 := by rw [hp1, (factored_quad_coeffs 1 α β).2]; exact one_pos
    have hlow := le_obj_of_pos_a2 G hdeg hc2 hdiag
    have hneg_ge :
        (maxInteriorWeightCost (Array.ofFn (distinctEig G)) (Array.ofFn (distinctEigMult G))
          (-(G.minDegree : ℝ))).1 ≤
          #{i : Fin (Fintype.card V) | p.eval (G.adjEigenvalues i) < 0} := by
      rw [← hsum_eq, sum_filter_array_ofFn (distinctEigMult G) (fun x ↦ l ≤ x ∧ x ≤ r),
        card_adjEigenvalues_eval_filter_eq_sum_distinctEig G p (· < 0)]
      refine Finset.sum_le_sum_of_subset fun j hj ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      rw [hp1, pos_a2_eval_neg_iff one_pos hαβ]; exact hmem j hj
    have hpart := card_nonneg_add_card_neg G p
    exact ⟨hdeg, hdiag, by omega⟩

end PositiveLeadingCase

/-! ### 3. Two-Pointer Linear-Time Algorithm for $a_2 < 0$ (Algorithm 2) -/

section NegativeLeadingCase

/-- Linear scan finding the first index `t` with `θ[t] < 0` (or `θ.size` if none). -/
noncomputable def firstNegLoop (θ : Array ℝ) (t ops : ℕ) : ℕ × ℕ :=
  if ht : t < θ.size then
    if θ[t] < 0 then (t, ops + 1) else firstNegLoop θ (t + 1) (ops + 1)
  else (θ.size, ops)
termination_by θ.size - t

/-- Computes the first negative eigenvalue index together with operation count. -/
noncomputable def firstNegIdxCost (θ : Array ℝ) : ℕ × ℕ := firstNegLoop θ 0 0

/-- Definitional unfolding of `firstNegIdxCost`. -/
theorem firstNegIdxCost_def (θ : Array ℝ) : firstNegIdxCost θ = firstNegLoop θ 0 0 := by rfl

private lemma firstNegLoop_bounds (θ : Array ℝ) (t ops : ℕ) (ht_le : t ≤ θ.size) :
    (firstNegLoop θ t ops).2 ≤ ops + (θ.size - t) + 1 ∧ (firstNegLoop θ t ops).1 ≤ θ.size := by
  unfold firstNegLoop; split_ifs with ht hneg
  · exact ⟨by omega, by omega⟩
  · obtain ⟨h1, h2⟩ := firstNegLoop_bounds θ (t + 1) (ops + 1) (by omega)
    exact ⟨by omega, h2⟩
  · exact ⟨by omega, le_rfl⟩
termination_by θ.size - t

private lemma firstNegLoop_iff (θ : Array ℝ)
    (hθ : ∀ a b (ha : a < θ.size) (hb : b < θ.size), a < b → θ[b] < θ[a])
    (t ops : ℕ) (ht_le : t ≤ θ.size) (hprev : ∀ s (hs : s < θ.size), s < t → 0 ≤ θ[s]) :
    ∀ s (hs : s < θ.size), θ[s] < 0 ↔ (firstNegLoop θ t ops).1 ≤ s := by
  unfold firstNegLoop; split_ifs with ht hneg
  · refine fun s hs ↦ ⟨fun _ ↦ by by_contra hlt; push Not at hlt; linarith [hprev s hs hlt],
      fun hle ↦ ?_⟩
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact hneg
    · exact (hθ t s ht hs hlt).trans hneg
  · push Not at hneg
    refine firstNegLoop_iff θ hθ (t + 1) (ops + 1) (by omega) fun s hs hslt ↦ ?_
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hslt) with rfl | hlt
    · exact hneg
    · exact hprev s hs hlt
  · obtain rfl : t = θ.size := by omega
    exact fun s hs ↦ ⟨fun _ ↦ by linarith [hprev s hs hs], fun _ ↦ by omega⟩
termination_by θ.size - t

/-- `firstNegIdxCost` performs at most `θ.size + 1` operations. -/
theorem firstNegIdxCost_ops_le (θ : Array ℝ) : (firstNegIdxCost θ).2 ≤ θ.size + 1 := by
  simpa [firstNegIdxCost] using (firstNegLoop_bounds θ 0 0 (Nat.zero_le _)).1

/-- Monotone two-pointer loop for minimizing closed-interval weight when $a_2 < 0$. -/
noncomputable def minInteriorLoop (θ : Array ℝ) (S : Array ℕ) (K : ℝ)
    (r i j best ops : ℕ) : ℕ × ℕ :=
  if hi : i < r then
    if hti : i < θ.size then
      if θ[i] ≤ 0 then (best, ops + 1)
      else if hj : j < θ.size then
        if K ≤ θ[i] * θ[j] then
          minInteriorLoop θ S K r i (j + 1) best (ops + 2)
        else
          minInteriorLoop θ S K r (i + 1) j (min best (S.getD j 0 - S.getD (i + 1) 0)) (ops + 3)
      else (best, ops + 1)
    else (best, ops)
  else (best, ops)
termination_by (r - i) + (θ.size - j)

/-- Linear-time two-pointer procedure `MinInteriorWeight` ($a_2 < 0$) computing the minimum
closed-interval multiplicity over positive-negative root pairs avoiding outer eigenvalues. -/
noncomputable def minInteriorWeightCost (θ : Array ℝ) (m : Array ℕ) (K : ℝ) : ℕ × ℕ :=
  let pref := prefixSumsCost m; let neg := firstNegIdxCost θ
  let loop := minInteriorLoop θ pref.1 K neg.1 0 neg.1 (pref.1.getD θ.size 0) 0
  (loop.1, pref.2 + neg.2 + loop.2 + 1)

/-- Definitional unfolding of `minInteriorWeightCost`. -/
theorem minInteriorWeightCost_def (θ : Array ℝ) (m : Array ℕ) (K : ℝ) :
    minInteriorWeightCost θ m K =
      let pref := prefixSumsCost m; let neg := firstNegIdxCost θ
      let loop := minInteriorLoop θ pref.1 K neg.1 0 neg.1 (pref.1.getD θ.size 0) 0
      (loop.1, pref.2 + neg.2 + loop.2 + 1) := by rfl

private lemma minInteriorLoop_ops_le (θ : Array ℝ) (S : Array ℕ) (K : ℝ) (r i j best ops : ℕ) :
    (minInteriorLoop θ S K r i j best ops).2 ≤ ops + 3 * ((r - i) + (θ.size - j)) + 1 := by
  unfold minInteriorLoop; split_ifs with hi hti hnonpos hj hprod
  · omega
  · exact (minInteriorLoop_ops_le θ S K r i (j + 1) best (ops + 2)).trans (by omega)
  · exact (minInteriorLoop_ops_le θ S K r (i + 1) j _ (ops + 3)).trans (by omega)
  all_goals omega
termination_by (r - i) + (θ.size - j)

private lemma minInteriorLoop_fst_le (θ : Array ℝ) (S : Array ℕ) (K : ℝ) (r i j best ops : ℕ) :
    (minInteriorLoop θ S K r i j best ops).1 ≤ best := by
  unfold minInteriorLoop; split_ifs with hi hti hnonpos hj hprod
  · exact le_rfl
  · exact minInteriorLoop_fst_le θ S K r i (j + 1) best (ops + 2)
  · exact (minInteriorLoop_fst_le θ S K r (i + 1) j _ (ops + 3)).trans (min_le_left _ _)
  all_goals exact le_rfl
termination_by (r - i) + (θ.size - j)

/-- `minInteriorWeightCost` performs at most `m.size + 4 * θ.size + 3` operations. -/
theorem minInteriorWeightCost_ops_le (θ : Array ℝ) (m : Array ℕ) (K : ℝ) :
    (minInteriorWeightCost θ m K).2 ≤ m.size + 4 * θ.size + 3 := by
  rw [minInteriorWeightCost_def]; dsimp only
  have hp := prefixSumsCost_ops_le m
  obtain ⟨hn, hr_le⟩ := firstNegLoop_bounds θ 0 0 (Nat.zero_le _)
  rw [← firstNegIdxCost_def] at hn hr_le
  have hl := minInteriorLoop_ops_le θ (prefixSumsCost m).1 K (firstNegIdxCost θ).1
    0 (firstNegIdxCost θ).1 ((prefixSumsCost m).1.getD θ.size 0) 0
  omega

private lemma minInteriorLoop_spec {θ : Array ℝ} {m : Array ℕ} (hm : m.size = θ.size)
    (hθ : ∀ a b (ha : a < θ.size) (hb : b < θ.size), a < b → θ[b] < θ[a])
    {K : ℝ} (r : ℕ) (hr_le : r ≤ θ.size) (hr_neg : ∀ s (hs : s < θ.size), θ[s] < 0 ↔ r ≤ s)
    (i j best ops : ℕ) (hir : i ≤ r) (hrj : r ≤ j) (hj_le : j ≤ θ.size)
    (hinv : ∀ q, r ≤ q → q < j → ∀ (hi : i < θ.size) (hq : q < θ.size),
      0 < θ[i] → K ≤ θ[i] * θ[q])
    (hbest_sound : best = (prefixSumsCost m).1.getD θ.size 0 ∨
      ∃ (i₀ q₀ : ℕ) (hi₀ : i₀ < θ.size) (hq₀ : q₀ < θ.size),
        i₀ < r ∧ r ≤ q₀ ∧ 0 < θ[i₀] ∧ θ[q₀] < 0 ∧ θ[i₀] * θ[q₀] < K ∧
        (prefixSumsCost m).1.getD q₀ 0 - (prefixSumsCost m).1.getD (i₀ + 1) 0 = best) :
    let res := minInteriorLoop θ (prefixSumsCost m).1 K r i j best ops
    (res.1 = (prefixSumsCost m).1.getD θ.size 0 ∨
      ∃ (i₀ q₀ : ℕ) (hi₀ : i₀ < θ.size) (hq₀ : q₀ < θ.size),
        i₀ < r ∧ r ≤ q₀ ∧ 0 < θ[i₀] ∧ θ[q₀] < 0 ∧ θ[i₀] * θ[q₀] < K ∧
        (prefixSumsCost m).1.getD q₀ 0 - (prefixSumsCost m).1.getD (i₀ + 1) 0 = res.1) ∧
    (∀ i₀ q₀ (hi₀ : i₀ < θ.size) (hq₀ : q₀ < θ.size),
      i ≤ i₀ → i₀ < r → r ≤ q₀ → 0 < θ[i₀] → θ[i₀] * θ[q₀] < K →
      res.1 ≤ (prefixSumsCost m).1.getD q₀ 0 - (prefixSumsCost m).1.getD (i₀ + 1) 0) := by
  unfold minInteriorLoop; split_ifs with hi hti hnonpos hj hprod
  · refine ⟨hbest_sound, fun i₀ q₀ hi₀ _ hii₀ _ _ hpos _ ↦ ?_⟩
    rcases eq_or_lt_of_le hii₀ with rfl | hlt
    · linarith
    · linarith [(hθ i i₀ hti hi₀ hlt).le]
  · refine minInteriorLoop_spec hm hθ r hr_le hr_neg i (j + 1) best (ops + 2)
      hir (by omega) (by omega) (fun q hrq hqj1 hi' hq hpos ↦ ?_) hbest_sound
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hqj1) with rfl | hlt
    · exact hprod
    · exact hinv q hrq hlt hi' hq hpos
  · push Not at hnonpos hprod
    set S := (prefixSumsCost m).1; set cand := S.getD j 0 - S.getD (i + 1) 0
    have hinv' : ∀ q, r ≤ q → q < j → ∀ (hi1 : i + 1 < θ.size) (hq : q < θ.size),
        0 < θ[i + 1] → K ≤ θ[i + 1] * θ[q] := fun q hrq hqj hi1 hq _ ↦ by
      linarith [hinv q hrq hqj hti hq hnonpos,
        mul_lt_mul_of_neg_right (hθ i (i + 1) hti hi1 (by omega)) ((hr_neg q hq).mpr hrq)]
    have hsound' : min best cand = S.getD θ.size 0 ∨
        ∃ (i₀ q₀ : ℕ) (hi₀ : i₀ < θ.size) (hq₀ : q₀ < θ.size),
          i₀ < r ∧ r ≤ q₀ ∧ 0 < θ[i₀] ∧ θ[q₀] < 0 ∧ θ[i₀] * θ[q₀] < K ∧
          S.getD q₀ 0 - S.getD (i₀ + 1) 0 = min best cand := by
      rcases min_choice best cand with hmin | hmin
      · rw [hmin]; exact hbest_sound
      · rw [hmin]; exact Or.inr ⟨i, j, hti, hj, hi, hrj, hnonpos, (hr_neg j hj).mpr hrj, hprod, rfl⟩
    obtain ⟨hsnd, hcmp⟩ := minInteriorLoop_spec hm hθ r hr_le hr_neg (i + 1) j
      (min best cand) (ops + 3) (by omega) hrj hj_le hinv' hsound'
    refine ⟨hsnd, fun i₀ q₀ hi₀ hq₀ hii₀ hi₀r hrq₀ hpos₀ hltK ↦ ?_⟩
    rcases eq_or_lt_of_le hii₀ with rfl | hlt_i
    · have hj_le_q₀ : j ≤ q₀ := by
        by_contra hlt_q; push Not at hlt_q; linarith [hinv q₀ hrq₀ hlt_q hti hq₀ hpos₀]
      exact (minInteriorLoop_fst_le θ S K r (i + 1) j (min best cand) (ops + 3)).trans
        ((min_le_right _ _).trans
          (Nat.sub_le_sub_right (prefixSumsCost_mono m hj_le_q₀ (by omega)) _))
    · exact hcmp i₀ q₀ hi₀ hq₀ (by omega) hi₀r hrq₀ hpos₀ hltK
  · push Not at hnonpos
    refine ⟨hbest_sound, fun i₀ q₀ hi₀ hq₀ hii₀ _ hrq₀ hpos₀ hltK ↦ ?_⟩
    have hθ_ii₀ : θ[i₀] ≤ θ[i] := by
      rcases eq_or_lt_of_le hii₀ with rfl | hlt
      · exact le_rfl
      · exact (hθ i i₀ hti hi₀ hlt).le
    linarith [hinv q₀ hrq₀ (by omega) hti hq₀ hnonpos,
      mul_le_mul_of_nonpos_right hθ_ii₀ ((hr_neg q₀ hq₀).mpr hrq₀).le]
  · omega
  · exact ⟨hbest_sound, fun i₀ _ _ _ hii₀ hi₀r _ _ _ ↦ by omega⟩
termination_by (r - i) + (θ.size - j)

/-- Completeness of `minInteriorWeightCost`: every feasible positive-negative index pair
$(i_0, q_0)$ with $\theta_{i_0} > 0$, $\theta_{q_0} < 0$, and $\theta_{i_0} \theta_{q_0} < K$
bounds `(minInteriorWeightCost θ m K).1` from above by $\sum_{i_0 + 1 \le s < q_0} m_s$. -/
theorem minInteriorWeightCost_le_of_lt {θ : Array ℝ} {m : Array ℕ} (hm : m.size = θ.size)
    (hθ : ∀ a b (ha : a < θ.size) (hb : b < θ.size), a < b → θ[b] < θ[a])
    {K : ℝ} {i₀ q₀ : ℕ} (hi₀ : i₀ < θ.size) (hq₀ : q₀ < θ.size)
    (hpos : 0 < θ[i₀]) (hneg : θ[q₀] < 0) (hprod : θ[i₀] * θ[q₀] < K) :
    (minInteriorWeightCost θ m K).1 ≤
      ∑ s ∈ Finset.univ.filter (fun s : Fin m.size ↦ i₀ + 1 ≤ s.1 ∧ s.1 < q₀), m[s.1] := by
  have hr_le := (firstNegLoop_bounds θ 0 0 (Nat.zero_le _)).2
  have hr_iff := firstNegLoop_iff θ hθ 0 0 (Nat.zero_le _) (fun _ _ h ↦ by omega)
  rw [← firstNegIdxCost_def] at hr_le hr_iff; set r := (firstNegIdxCost θ).1
  have hi₀_lt_r : i₀ < r := by
    by_contra hge; push Not at hge; linarith [(hr_iff i₀ hi₀).mpr hge]
  have hr_le_q₀ : r ≤ q₀ := (hr_iff q₀ hq₀).mp hneg
  rw [minInteriorWeightCost_def,
    ← prefixSumsCost_sub_eq_sum m (a := i₀ + 1) (b := q₀) (by omega) (by omega)]
  exact (minInteriorLoop_spec hm hθ r hr_le hr_iff 0 r ((prefixSumsCost m).1.getD θ.size 0) 0
    (Nat.zero_le _) le_rfl hr_le (fun _ hrq hqr ↦ by omega) (Or.inl rfl)).2 i₀ q₀ hi₀ hq₀
    (Nat.zero_le _) hi₀_lt_r hr_le_q₀ hpos hprod

/-- Soundness of `minInteriorWeightCost`: the output equals either the total multiplicity
$\sum_s m_s$ or $\sum_{i_0 + 1 \le s < q_0} m_s$ for some feasible outer pair $(i_0, q_0)$ with
$\theta_{i_0} > 0$, $\theta_{q_0} < 0$, and $\theta_{i_0} \theta_{q_0} < K$. -/
theorem minInteriorWeightCost_eq_sum_or_exists {θ : Array ℝ} {m : Array ℕ} (hm : m.size = θ.size)
    (hθ : ∀ a b (ha : a < θ.size) (hb : b < θ.size), a < b → θ[b] < θ[a]) (K : ℝ) :
    (minInteriorWeightCost θ m K).1 = ∑ s : Fin m.size, m[s.1] ∨
      ∃ (i₀ q₀ : ℕ) (hi₀ : i₀ < θ.size) (hq₀ : q₀ < θ.size),
        i₀ + 1 ≤ q₀ ∧ 0 < θ[i₀] ∧ θ[q₀] < 0 ∧ θ[i₀] * θ[q₀] < K ∧
        ∑ s ∈ Finset.univ.filter (fun s : Fin m.size ↦ i₀ + 1 ≤ s.1 ∧ s.1 < q₀), m[s.1] =
          (minInteriorWeightCost θ m K).1 := by
  have hr_le := (firstNegLoop_bounds θ 0 0 (Nat.zero_le _)).2
  have hr_iff := firstNegLoop_iff θ hθ 0 0 (Nat.zero_le _) (fun _ _ h ↦ by omega)
  rw [← firstNegIdxCost_def] at hr_le hr_iff; set r := (firstNegIdxCost θ).1
  rcases (minInteriorLoop_spec hm hθ r hr_le hr_iff 0 r ((prefixSumsCost m).1.getD θ.size 0) 0
    (Nat.zero_le _) le_rfl hr_le (fun _ hrq hqr ↦ by omega) (Or.inl rfl)).1 with hfull |
      ⟨i₀, q₀, hi₀, hq₀, hi₀r, hrq₀, hpos, hneg, hprod, heq⟩
  · left; rw [minInteriorWeightCost_def]; dsimp only
    rw [hfull, ← hm, prefixSumsCost_getD m le_rfl, Finset.filter_true_of_mem (fun s _ ↦ s.2)]
  · rw [minInteriorWeightCost_def]
    exact Or.inr ⟨i₀, q₀, hi₀, hq₀, by omega, hpos, hneg, hprod,
      (prefixSumsCost_sub_eq_sum m (a := i₀ + 1) (b := q₀) (by omega) (by omega)).symm.trans heq⟩

private lemma neg_a2_eval_nonneg_iff {a₂ : ℝ} (ha₂ : a₂ < 0) {α β : ℝ} (hαβ : α ≤ β) (x : ℝ) :
    0 ≤ (Polynomial.C a₂ * (Polynomial.X - Polynomial.C α) *
      (Polynomial.X - Polynomial.C β)).eval x ↔ α ≤ x ∧ x ≤ β := by
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
  · have hmul : (x - α) * (x - β) ≤ 0 := by nlinarith
    refine ⟨by by_contra hlt; push Not at hlt
               linarith [mul_pos_of_neg_of_neg (show x - α < 0 by linarith)
                 (show x - β < 0 by linarith)],
            by by_contra hgt; push Not at hgt
               linarith [mul_pos (show 0 < x - α by linarith) (show 0 < x - β by linarith)]⟩
  · nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ x - α by linarith)
      (show x - β ≤ 0 by linarith)]

private lemma minInteriorWeight_le_card_of_outer {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {a₂ α β : ℝ} (ha₂ : a₂ < 0) (hαβ : α ≤ β)
    (hα_neg : α < 0) (hβ_pos : 0 < β) (hprod_ab : α * β ≤ -(G.maxDegree : ℝ))
    (hIpos : (Finset.univ.filter fun j : Fin (numDistinctEigenvalues G) ↦
      β < distinctEig G j).Nonempty)
    (hIneg : (Finset.univ.filter fun j : Fin (numDistinctEigenvalues G) ↦
      distinctEig G j < α).Nonempty) :
    (minInteriorWeightCost (Array.ofFn (distinctEig G)) (Array.ofFn (distinctEigMult G))
      (-(G.maxDegree : ℝ))).1 ≤
      #{i : Fin (Fintype.card V) | 0 ≤
        (Polynomial.C a₂ * (Polynomial.X - Polynomial.C α) *
          (Polynomial.X - Polynomial.C β)).eval (G.adjEigenvalues i)} := by
  let Ipos := Finset.univ.filter fun j : Fin (numDistinctEigenvalues G) ↦ β < distinctEig G j
  let Ineg := Finset.univ.filter fun j : Fin (numDistinctEigenvalues G) ↦ distinctEig G j < α
  let ji := Ipos.max' hIpos; let jq := Ineg.min' hIneg
  have hji_mem : β < distinctEig G ji := (Finset.mem_filter.mp (Finset.max'_mem Ipos hIpos)).2
  have hjq_mem : distinctEig G jq < α := (Finset.mem_filter.mp (Finset.min'_mem Ineg hIneg)).2
  have hprod_lt : distinctEig G ji * distinctEig G jq < -(G.maxDegree : ℝ) := by nlinarith
  have hle_arr := minInteriorWeightCost_le_of_lt
    (θ := Array.ofFn (distinctEig G)) (m := Array.ofFn (distinctEigMult G))
    (K := -(G.maxDegree : ℝ)) (i₀ := ji.1) (q₀ := jq.1) (by simp) (distinctEig_ofFn_anti G)
    (by simp [ji.2]) (by simp [jq.2]) (by simpa using hβ_pos.trans hji_mem)
    (by simpa using hjq_mem.trans hα_neg) (by simpa using hprod_lt)
  rw [sum_filter_array_ofFn (distinctEigMult G) (fun x ↦ ji.1 + 1 ≤ x ∧ x < jq.1)] at hle_arr
  refine hle_arr.trans ?_
  rw [card_adjEigenvalues_eval_filter_eq_sum_distinctEig G _ (fun x ↦ 0 ≤ x)]
  refine Finset.sum_le_sum_of_subset fun j hj ↦ ?_
  obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hj).2
  have hnot_pos : ¬ (β < distinctEig G j) := fun hgt ↦
    not_le_of_gt h1 (Fin.le_def.mp (Finset.le_max' Ipos j
      (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hgt⟩)))
  have hnot_neg : ¬ (distinctEig G j < α) := fun hlt ↦
    not_le_of_gt h2 (Fin.le_def.mp (Finset.min'_le Ineg j
      (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩)))
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩
  rw [neg_a2_eval_nonneg_iff ha₂ hαβ]; exact ⟨not_lt.mp hnot_neg, not_lt.mp hnot_pos⟩

/-- Lower bound on every admissible quadratic with $a_2 < 0$ when $d_{\max} > 0$: its nonnegative
eigenvalue count is bounded below by the minimum of $\sum_{\theta_j \ge 0} m_j$,
$\sum_{\theta_j \le 0} m_j$, and $\mathrm{MinInteriorWeight}(\theta, m, -d_{\max})$. -/
theorem le_obj_of_neg_a2 {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdMax : 0 < G.maxDegree) {p : ℝ[X]}
    (hp : p.natDegree ≤ 2) (ha₂ : p.coeff 2 < 0)
    (hdiag : ∀ v : V, 0 ≤ (Polynomial.aeval (G.adjMatrix ℝ) p) v v) :
    min (min (∑ j ∈ Finset.univ.filter (fun j : Fin (numDistinctEigenvalues G) ↦
                0 ≤ distinctEig G j), distinctEigMult G j)
             (∑ j ∈ Finset.univ.filter (fun j : Fin (numDistinctEigenvalues G) ↦
                distinctEig G j ≤ 0), distinctEigMult G j))
        (minInteriorWeightCost (Array.ofFn (distinctEig G)) (Array.ofFn (distinctEigMult G))
          (-(G.maxDegree : ℝ))).1 ≤
      #{i : Fin (Fintype.card V) | 0 ≤ p.eval (G.adjEigenvalues i)} := by
  obtain ⟨α, β, hαβ, hprod_ab, hp_eq⟩ := quadratic_real_roots_of_diag_neg_a2 G hp ha₂ hdiag
  have hK_neg : -(G.maxDegree : ℝ) < 0 := neg_neg_of_pos (Nat.cast_pos.mpr hdMax)
  have hα_neg : α < 0 := by by_contra h0; push Not at h0; nlinarith [h0.trans hαβ]
  have hβ_pos : 0 < β := by
    by_contra h0; push Not at h0; nlinarith [mul_nonneg_of_nonpos_of_nonpos hα_neg.le h0]
  let Ipos := Finset.univ.filter fun j : Fin (numDistinctEigenvalues G) ↦ β < distinctEig G j
  let Ineg := Finset.univ.filter fun j : Fin (numDistinctEigenvalues G) ↦ distinctEig G j < α
  by_cases hIpos : Ipos.Nonempty
  · by_cases hIneg : Ineg.Nonempty
    · rw [hp_eq]; exact (min_le_right _ _).trans
        (minInteriorWeight_le_card_of_outer G ha₂ hαβ hα_neg hβ_pos hprod_ab hIpos hIneg)
    · have hall_ge : ∀ j, α ≤ distinctEig G j := fun j ↦ by
        by_contra hlt; exact hIneg ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, not_le.mp hlt⟩⟩
      refine (min_le_left _ _).trans ((min_le_right _ _).trans ?_)
      rw [card_adjEigenvalues_eval_filter_eq_sum_distinctEig G p (fun x ↦ 0 ≤ x)]
      refine Finset.sum_le_sum_of_subset fun j hj ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      rw [hp_eq, neg_a2_eval_nonneg_iff ha₂ hαβ]; exact ⟨hall_ge j, hj.trans hβ_pos.le⟩
  · have hall_le : ∀ j, distinctEig G j ≤ β := fun j ↦ by
      by_contra hgt; exact hIpos ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, not_le.mp hgt⟩⟩
    refine (min_le_left _ _).trans ((min_le_left _ _).trans ?_)
    rw [card_adjEigenvalues_eval_filter_eq_sum_distinctEig G p (fun x ↦ 0 ≤ x)]
    refine Finset.sum_le_sum_of_subset fun j hj ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    rw [hp_eq, neg_a2_eval_nonneg_iff ha₂ hαβ]; exact ⟨hα_neg.le.trans hj, hall_le j⟩

/-- Root-witness extraction for the $a_2 < 0$ two-pointer scan: on any nonempty graph $G$ with
$d_{\max} > 0$, there exist roots $\alpha \le \beta$ with $\alpha \beta \le -d_{\max}$ such that
$p(x) = -(x - \alpha)(x - \beta)$ satisfies all diagonal constraints and attains objective value
$\mathrm{MinInteriorWeight}(\theta, m, -d_{\max})$. -/
theorem exists_neg_a2_poly_of_minInteriorWeight {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdMax : 0 < G.maxDegree) :
    ∃ α β : ℝ, α ≤ β ∧ α * β ≤ -(G.maxDegree : ℝ) ∧
      let p := -((Polynomial.X - Polynomial.C α) * (Polynomial.X - Polynomial.C β))
      p.natDegree ≤ 2 ∧
      (∀ v : V, 0 ≤ (Polynomial.aeval (G.adjMatrix ℝ) p) v v) ∧
      #{i : Fin (Fintype.card V) | 0 ≤ p.eval (G.adjEigenvalues i)} =
        (minInteriorWeightCost (Array.ofFn (distinctEig G)) (Array.ofFn (distinctEigMult G))
          (-(G.maxDegree : ℝ))).1 := by
  let K : ℝ := -(G.maxDegree : ℝ)
  have hK_neg : K < 0 := neg_neg_of_pos (Nat.cast_pos.mpr hdMax)
  have hd_nonneg : (0 : ℝ) ≤ (G.maxDegree : ℝ) := Nat.cast_nonneg _
  rcases minInteriorWeightCost_eq_sum_or_exists
      (θ := Array.ofFn (distinctEig G)) (m := Array.ofFn (distinctEigMult G))
      (by simp) (distinctEig_ofFn_anti G) K with hfull |
        ⟨i₀, q₀, hi₀, hq₀, hi₀q₀, hpos, hneg, hprod, hsum_eq⟩
  · have hM_pos : 0 < numDistinctEigenvalues G := numDistinctEigenvalues_pos G
    let R : ℝ := (G.maxDegree : ℝ) + |distinctEig G ⟨0, hM_pos⟩| +
      |distinctEig G ⟨numDistinctEigenvalues G - 1, by omega⟩| + 1
    have ha0 := abs_nonneg (distinctEig G ⟨0, hM_pos⟩)
    have ha1 := abs_nonneg (distinctEig G ⟨numDistinctEigenvalues G - 1, by omega⟩)
    have hR_ge_one : 1 ≤ R := by dsimp [R]; linarith
    have hR_prod : (-R) * R ≤ K := by
      have h1 : (G.maxDegree : ℝ) ≤ R := by dsimp [R]; linarith
      dsimp [K]; linarith [le_mul_of_one_le_left (show 0 ≤ R by linarith) hR_ge_one]
    refine ⟨-R, R, by linarith, hR_prod, ?_⟩; dsimp only
    set p := -((Polynomial.X - Polynomial.C (-R)) * (Polynomial.X - Polynomial.C R))
    have hp_neg1 : p = Polynomial.C (-1) * (Polynomial.X - Polynomial.C (-R)) *
        (Polynomial.X - Polynomial.C R) := by dsimp [p]; simp only [map_neg, map_one]; ring
    have hdeg : p.natDegree ≤ 2 := hp_neg1 ▸ factored_quad_natDegree_le (-1) (-R) R
    have hdiag : ∀ v : V, 0 ≤ (Polynomial.aeval (G.adjMatrix ℝ) p) v v := by
      rw [hp_neg1, quadratic_neg_a2_diag_iff G (by norm_num) (-R) R]; exact hR_prod
    have hcard :
        #{i : Fin (Fintype.card V) | 0 ≤ p.eval (G.adjEigenvalues i)} = Fintype.card V := by
      rw [card_adjEigenvalues_eval_filter_eq_sum_distinctEig G p (0 ≤ ·),
        Finset.filter_true_of_mem, sum_distinctEigMult]
      intro j _; rw [hp_neg1, neg_a2_eval_nonneg_iff (by norm_num) (by linarith)]
      have hj_hi : distinctEig G j ≤ distinctEig G ⟨0, hM_pos⟩ :=
        (distinctEig_strictAnti G).antitone (Fin.le_def.mpr (Nat.zero_le j.1))
      have hj_lo : distinctEig G ⟨numDistinctEigenvalues G - 1, by omega⟩ ≤ distinctEig G j :=
        (distinctEig_strictAnti G).antitone
          (Fin.le_def.mpr (show numDistinctEigenvalues G - 1 ≥ j.1 by omega))
      dsimp [R]; constructor <;> linarith [le_abs_self (distinctEig G ⟨0, hM_pos⟩),
        neg_abs_le (distinctEig G ⟨numDistinctEigenvalues G - 1, by omega⟩)]
    have hm_sum : (∑ s : Fin (Array.ofFn (distinctEigMult G)).size,
        (Array.ofFn (distinctEigMult G))[s.1]) = Fintype.card V := by
      simpa [Finset.filter_true_of_mem (fun _ _ ↦ trivial), sum_distinctEigMult] using
        sum_filter_array_ofFn (distinctEigMult G) (fun _ ↦ True)
    exact ⟨hdeg, hdiag, by rw [hcard, hfull, hm_sum]⟩
  · have hi₀' : i₀ < numDistinctEigenvalues G := by simpa using hi₀
    have hq₀' : q₀ < numDistinctEigenvalues G := by simpa using hq₀
    obtain ⟨α, β, hαβ, hprod_ab, hqα, hβi⟩ :=
      (exists_closed_interval_avoids_outer_iff (distinctEig G) hK_neg hi₀' hq₀'
        (by simpa using hpos) (by simpa using hneg)).mpr (by simpa using hprod)
    refine ⟨α, β, hαβ, hprod_ab, ?_⟩; dsimp only
    set p := -((Polynomial.X - Polynomial.C α) * (Polynomial.X - Polynomial.C β))
    have hp_neg1 : p = Polynomial.C (-1) * (Polynomial.X - Polynomial.C α) *
        (Polynomial.X - Polynomial.C β) := by dsimp [p]; simp only [map_neg, map_one]; ring
    have hdeg : p.natDegree ≤ 2 := hp_neg1 ▸ factored_quad_natDegree_le (-1) α β
    have hdiag : ∀ v : V, 0 ≤ (Polynomial.aeval (G.adjMatrix ℝ) p) v v := by
      rw [hp_neg1, quadratic_neg_a2_diag_iff G (by norm_num) α β]; exact hprod_ab
    have hα_neg : α < 0 := by by_contra h0; push Not at h0; nlinarith [h0.trans hαβ]
    have hβ_pos : 0 < β := by
      by_contra h0; push Not at h0; nlinarith [mul_nonneg_of_nonpos_of_nonpos hα_neg.le h0]
    have hub : #{i : Fin (Fintype.card V) | 0 ≤ p.eval (G.adjEigenvalues i)} ≤
        (minInteriorWeightCost (Array.ofFn (distinctEig G))
          (Array.ofFn (distinctEigMult G)) K).1 := by
      rw [← hsum_eq, sum_filter_array_ofFn (distinctEigMult G) (fun x ↦ i₀ + 1 ≤ x ∧ x < q₀),
        card_adjEigenvalues_eval_filter_eq_sum_distinctEig G p (0 ≤ ·)]
      refine Finset.sum_le_sum_of_subset fun j hj ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      rw [hp_neg1, neg_a2_eval_nonneg_iff (by norm_num) hαβ] at hj
      exact ⟨by by_contra h1; push Not at h1; linarith [(distinctEig_strictAnti G).antitone
                  (show j ≤ ⟨i₀, hi₀'⟩ from Fin.le_def.mpr (by change j.1 ≤ i₀; omega))],
             by by_contra h2; push Not at h2; linarith [(distinctEig_strictAnti G).antitone
                  (show ⟨q₀, hq₀'⟩ ≤ j from Fin.le_def.mpr h2)]⟩
    refine ⟨hdeg, hdiag, le_antisymm hub ?_⟩; rw [hp_neg1]
    exact minInteriorWeight_le_card_of_outer G (by norm_num) hαβ hα_neg hβ_pos hprod_ab
      ⟨⟨i₀, hi₀'⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hβi⟩⟩
      ⟨⟨q₀, hq₀'⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqα⟩⟩

end NegativeLeadingCase

/-! ### 4. Linear-Time Solver for $k = 2$ (Theorem 4.5) -/

section DegreeTwoSolver

/-- Tail-recursive scan computing $\min(\sum_{\theta_t \ge 0} m_t, \sum_{\theta_t \le 0} m_t)$ for
the degree-$\le 1$ boundary case $a_2 = 0$. -/
noncomputable def alphaDegOneLoop (θ : Array ℝ) (m : Array ℕ)
    (t wNonneg wNonpos ops : ℕ) : ℕ × ℕ :=
  if ht : t < θ.size then
    alphaDegOneLoop θ m (t + 1)
      (if 0 ≤ θ[t] then wNonneg + m.getD t 0 else wNonneg)
      (if θ[t] ≤ 0 then wNonpos + m.getD t 0 else wNonpos) (ops + 3)
  else (min wNonneg wNonpos, ops + 1)
termination_by θ.size - t

/-- Linear-time evaluation of the $a_2 = 0$ candidate objective and operation count. -/
noncomputable def alphaDegOneCost (θ : Array ℝ) (m : Array ℕ) : ℕ × ℕ := alphaDegOneLoop θ m 0 0 0 0

/-- Definitional unfolding of `alphaDegOneCost`. -/
theorem alphaDegOneCost_def (θ : Array ℝ) (m : Array ℕ) :
    alphaDegOneCost θ m = alphaDegOneLoop θ m 0 0 0 0 := by rfl

private lemma sum_filter_tail_step {n : ℕ} (f : ℕ → ℕ) (P : Fin n → Prop) [DecidablePred P]
    {t : ℕ} (ht : t < n) (acc : ℕ) :
    (if P ⟨t, ht⟩ then acc + f t else acc) +
      ∑ s ∈ Finset.univ.filter (fun s : Fin n ↦ t + 1 ≤ s.1 ∧ P s), f s.1 =
    acc + ∑ s ∈ Finset.univ.filter (fun s : Fin n ↦ t ≤ s.1 ∧ P s), f s.1 := by
  by_cases hP : P ⟨t, ht⟩
  · have hf : Finset.univ.filter (fun s : Fin n ↦ t ≤ s.1 ∧ P s) =
        insert ⟨t, ht⟩ (Finset.univ.filter (fun s : Fin n ↦ t + 1 ≤ s.1 ∧ P s)) := by
      ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]
      exact ⟨fun ⟨h1, h2⟩ ↦ (eq_or_lt_of_le h1).imp Eq.symm (fun hlt ↦ ⟨by omega, h2⟩),
        fun | .inl rfl => ⟨le_rfl, hP⟩ | .inr ⟨h1, h2⟩ => ⟨by omega, h2⟩⟩
    have hnm : ⟨t, ht⟩ ∉ Finset.univ.filter (fun s : Fin n ↦ t + 1 ≤ s.1 ∧ P s) := by simp
    rw [hf, Finset.sum_insert hnm]; simp only [hP, ↓reduceIte]; omega
  · have hf : Finset.univ.filter (fun s : Fin n ↦ t ≤ s.1 ∧ P s) =
        Finset.univ.filter (fun s : Fin n ↦ t + 1 ≤ s.1 ∧ P s) := by
      ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨h1, h2⟩ ↦ ⟨?_, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨by omega, h2⟩⟩
      rcases eq_or_lt_of_le h1 with rfl | hlt
      · exact (hP h2).elim
      · omega
    rw [hf]; simp [hP]

private lemma alphaDegOneLoop_spec (θ : Array ℝ) (m : Array ℕ)
    (t wNonneg wNonpos ops : ℕ) (ht_le : t ≤ θ.size) :
    (alphaDegOneLoop θ m t wNonneg wNonpos ops).2 = ops + 3 * (θ.size - t) + 1 ∧
    (alphaDegOneLoop θ m t wNonneg wNonpos ops).1 =
      min (wNonneg + ∑ s ∈ Finset.univ.filter (fun s : Fin θ.size ↦ t ≤ s.1 ∧ 0 ≤ θ[s.1]),
            m.getD s.1 0)
          (wNonpos + ∑ s ∈ Finset.univ.filter (fun s : Fin θ.size ↦ t ≤ s.1 ∧ θ[s.1] ≤ 0),
            m.getD s.1 0) := by
  unfold alphaDegOneLoop; by_cases ht : t < θ.size
  · simp only [ht, ↓reduceDIte]
    obtain ⟨hops, hval⟩ := alphaDegOneLoop_spec θ m (t + 1)
      (if 0 ≤ θ[t] then wNonneg + m.getD t 0 else wNonneg)
      (if θ[t] ≤ 0 then wNonpos + m.getD t 0 else wNonpos) (ops + 3) (by omega)
    have h1 := sum_filter_tail_step (m.getD · 0) (fun s : Fin θ.size ↦ 0 ≤ θ[s.1]) ht wNonneg
    have h2 := sum_filter_tail_step (m.getD · 0) (fun s : Fin θ.size ↦ θ[s.1] ≤ 0) ht wNonpos
    simp only at h1 h2; exact ⟨by omega, by rw [hval, h1, h2]⟩
  · simp only [ht, ↓reduceDIte]; obtain rfl : t = θ.size := by omega
    have hf (P : Fin θ.size → Prop) [DecidablePred P] :
        Finset.univ.filter (fun s : Fin θ.size ↦ θ.size ≤ s.1 ∧ P s) = ∅ := by
      ext s; simp [Nat.not_le_of_gt s.2]
    rw [hf (fun s ↦ 0 ≤ θ[s.1]), hf (fun s ↦ θ[s.1] ≤ 0)]; simp
termination_by θ.size - t

/-- `alphaDegOneCost` uses at most `3 * θ.size + 1` operations. -/
theorem alphaDegOneCost_ops_le (θ : Array ℝ) (m : Array ℕ) :
    (alphaDegOneCost θ m).2 ≤ 3 * θ.size + 1 := by
  have h := (alphaDegOneLoop_spec θ m 0 0 0 0 (Nat.zero_le _)).1
  rw [alphaDegOneCost_def]; omega

/-- Full $\mathcal{O}(n)$ post-preprocessing solver for $\mu_2(G)$ combining $a_2 = 0$, $a_2 > 0$
(`maxInteriorWeightCost`), and $a_2 < 0$ (`minInteriorWeightCost`). -/
noncomputable def alphaSolveTwoCost (θ : Array ℝ) (m : Array ℕ) (dMin dMax n : ℕ) : ℕ × ℕ :=
  let deg1 := alphaDegOneCost θ m; let posRes := maxInteriorWeightCost θ m (-(dMin : ℝ))
  let negRes := if dMax = 0 then (n, 1) else minInteriorWeightCost θ m (-(dMax : ℝ))
  (min deg1.1 (min (n - posRes.1) negRes.1), deg1.2 + posRes.2 + negRes.2 + 4)

/-- Definitional unfolding of `alphaSolveTwoCost`. -/
theorem alphaSolveTwoCost_def (θ : Array ℝ) (m : Array ℕ) (dMin dMax n : ℕ) :
    alphaSolveTwoCost θ m dMin dMax n =
      let deg1 := alphaDegOneCost θ m; let posRes := maxInteriorWeightCost θ m (-(dMin : ℝ))
      let negRes := if dMax = 0 then (n, 1) else minInteriorWeightCost θ m (-(dMax : ℝ))
      (min deg1.1 (min (n - posRes.1) negRes.1), deg1.2 + posRes.2 + negRes.2 + 4) := by rfl

/-- Constant prefactor `16` in the $\mathcal{O}(n)$ post-preprocessing bound for $\mu_2(G)$. -/
def alphaTwoOpsCoeff : ℕ := 16

/-- General linear operation bound for `alphaSolveTwoCost` when `m.size ≤ θ.size`. -/
theorem alphaSolveTwoCost_ops_le (θ : Array ℝ) (m : Array ℕ) (dMin dMax n : ℕ)
    (hm : m.size ≤ θ.size) :
    (alphaSolveTwoCost θ m dMin dMax n).2 ≤ alphaTwoOpsCoeff * (θ.size + 1) := by
  rw [alphaSolveTwoCost_def, alphaTwoOpsCoeff]; dsimp only
  have h1 := alphaDegOneCost_ops_le θ m
  have h2 := maxInteriorWeightCost_ops_le θ m (-(dMin : ℝ))
  have h3 := minInteriorWeightCost_ops_le θ m (-(dMax : ℝ))
  split_ifs <;> omega

/-- Value of $\mu_2(G)$ computed by the linear-time two-pointer procedure `alphaSolveTwoCost`. -/
noncomputable def alphaSolveTwo {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  (alphaSolveTwoCost (Array.ofFn (distinctEig G)) (Array.ofFn (distinctEigMult G))
    G.minDegree G.maxDegree (Fintype.card V)).1

/-- Definitional unfolding of `alphaSolveTwo`. -/
theorem alphaSolveTwo_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    alphaSolveTwo G = (alphaSolveTwoCost (Array.ofFn (distinctEig G))
      (Array.ofFn (distinctEigMult G)) G.minDegree G.maxDegree (Fintype.card V)).1 := by rfl

/-- Post-preprocessing operation count of `alphaSolveTwo` on `G`. -/
noncomputable def alphaSolveTwoOps {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  (alphaSolveTwoCost (Array.ofFn (distinctEig G)) (Array.ofFn (distinctEigMult G))
    G.minDegree G.maxDegree (Fintype.card V)).2

/-- Definitional unfolding of `alphaSolveTwoOps`. -/
theorem alphaSolveTwoOps_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    alphaSolveTwoOps G = (alphaSolveTwoCost (Array.ofFn (distinctEig G))
      (Array.ofFn (distinctEigMult G)) G.minDegree G.maxDegree (Fintype.card V)).2 := by rfl

/-- Post-preprocessing $\mathcal{O}(n)$ operation bound: `G.alphaSolveTwoOps` is bounded by
`alphaTwoOpsCoeff * (Fintype.card V + 1)`. -/
theorem alphaSolveTwoOps_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    alphaSolveTwoOps G ≤ alphaTwoOpsCoeff * (Fintype.card V + 1) := by
  rw [alphaSolveTwoOps_def]
  have h1 := alphaSolveTwoCost_ops_le (Array.ofFn (distinctEig G)) (Array.ofFn (distinctEigMult G))
    G.minDegree G.maxDegree (Fintype.card V) (by simp)
  have hcard : (Array.ofFn (distinctEig G)).size ≤ Fintype.card V := by
    simpa using numDistinctEigenvalues_le_card G
  exact h1.trans (Nat.mul_le_mul_left alphaTwoOpsCoeff (by omega))

private lemma alphaDegOne_sum_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : ℝ → Prop) [DecidablePred P] :
    (∑ s ∈ Finset.univ.filter (fun s : Fin (Array.ofFn (distinctEig G)).size ↦
        0 ≤ s.1 ∧ P (Array.ofFn (distinctEig G))[s.1]),
      (Array.ofFn (distinctEigMult G)).getD s.1 0) =
    ∑ j ∈ Finset.univ.filter (fun j : Fin (numDistinctEigenvalues G) ↦ P (distinctEig G j)),
      distinctEigMult G j := by
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Fintype.sum_equiv (finCongr Array.size_ofFn) _ _ fun s ↦ ?_
  have hs_n : s.1 < numDistinctEigenvalues G := by simpa using s.2
  have hs_lt : s.1 < (Array.ofFn (distinctEigMult G)).size := by simpa using hs_n
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hs_lt, Option.getD_some]
  simp only [Nat.zero_le, true_and, Array.getElem_ofFn, finCongr_apply]
  simp [show (⟨s.1, hs_n⟩ : Fin (numDistinctEigenvalues G)) = Fin.cast Array.size_ofFn s from
    Fin.ext rfl]

private lemma alphaDegOneCost_graph_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (alphaDegOneCost (Array.ofFn (distinctEig G)) (Array.ofFn (distinctEigMult G))).1 =
      min (∑ j ∈ Finset.univ.filter (fun j : Fin (numDistinctEigenvalues G) ↦
            0 ≤ distinctEig G j), distinctEigMult G j)
          (∑ j ∈ Finset.univ.filter (fun j : Fin (numDistinctEigenvalues G) ↦
            distinctEig G j ≤ 0), distinctEigMult G j) := by
  rw [alphaDegOneCost_def, (alphaDegOneLoop_spec (Array.ofFn (distinctEig G))
    (Array.ofFn (distinctEigMult G)) 0 0 0 0 (Nat.zero_le _)).2, zero_add, zero_add,
    alphaDegOne_sum_eq G (0 ≤ ·), alphaDegOne_sum_eq G (· ≤ 0)]

private lemma adjEigenvalues_eq_zero_of_maxDegree_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdMax : G.maxDegree = 0)
    (i : Fin (Fintype.card V)) : G.adjEigenvalues i = 0 := by
  have hdeg0 : ∀ v : V, G.degree v = 0 := fun v ↦
    Nat.eq_zero_of_le_zero ((G.degree_le_maxDegree v).trans_eq hdMax)
  have htr := G.trace_aeval_adjMatrix_eq_sum_eval_adjEigenvalues (Polynomial.X ^ 2)
  simp only [Polynomial.eval_pow, Polynomial.eval_X, map_pow, Polynomial.aeval_X,
    Matrix.trace, Matrix.diag_apply, adjMatrix_sq_apply_self, hdeg0, Nat.cast_zero,
    Finset.sum_const_zero] at htr
  exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
    sq_nonneg (G.adjEigenvalues j)).mp htr.symm i (Finset.mem_univ i))

/-- Exactness of the linear-time quadratic solver: `G.alphaSolveTwo = G.alphaInertiaPolyOpt 2` for
every finite simple graph `G`. -/
theorem alphaSolveTwo_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    alphaSolveTwo G = alphaInertiaPolyOpt G 2 := by
  by_cases hne : Nonempty V
  · let θArr := Array.ofFn (distinctEig G); let mArr := Array.ofFn (distinctEigMult G)
    let deg1 := (alphaDegOneCost θArr mArr).1
    let posVal := Fintype.card V - (maxInteriorWeightCost θArr mArr (-(G.minDegree : ℝ))).1
    let negVal := if G.maxDegree = 0 then Fintype.card V
      else (minInteriorWeightCost θArr mArr (-(G.maxDegree : ℝ))).1
    have hsolve : alphaSolveTwo G = min deg1 (min posVal negVal) := by
      rw [alphaSolveTwo_def, alphaSolveTwoCost_def]
      dsimp only [θArr, mArr, deg1, posVal, negVal]; split_ifs with hd0 <;> rfl
    rw [hsolve]
    have hdeg1_eq := alphaDegOneCost_graph_eq G
    change deg1 = _ at hdeg1_eq
    refine le_antisymm ?_ ?_
    · obtain ⟨p, hp_deg, hp_diag, hp_card⟩ := exists_poly_eq_alphaInertiaPolyOpt G 2
      rw [← hp_card]
      rcases lt_trichotomy (p.coeff 2) 0 with ha₂_neg | ha₂_zero | ha₂_pos
      · by_cases hdMax0 : G.maxDegree = 0
        · have hall0 := adjEigenvalues_eq_zero_of_maxDegree_eq_zero G hdMax0
          obtain ⟨hmin_diag, _⟩ := (quadratic_diag_iff_min_max_degree G hp_deg).mp hp_diag
          obtain ⟨v⟩ := hne
          have hmin0 : G.minDegree = 0 := Nat.eq_zero_of_le_zero
            ((G.minDegree_le_degree v).trans ((G.degree_le_maxDegree v).trans_eq hdMax0))
          rw [hmin0, Nat.cast_zero, zero_mul, add_zero] at hmin_diag
          have hp0 : 0 ≤ p.eval 0 := by
            conv_rhs => rw [eq_quadratic_of_natDegree_le_two hp_deg]
            simpa using hmin_diag
          rw [Finset.filter_true_of_mem (fun i _ ↦ by rw [hall0 i]; exact hp0),
            Finset.card_univ, Fintype.card_fin]
          exact (min_le_right _ _).trans ((min_le_right _ _).trans (by simp [negVal, hdMax0]))
        · have hle_neg := le_obj_of_neg_a2 G (Nat.pos_of_ne_zero hdMax0) hp_deg ha₂_neg hp_diag
          rw [← hdeg1_eq] at hle_neg
          refine le_trans ?_ hle_neg; simp only [negVal, hdMax0, ↓reduceIte]
          exact le_min (min_le_left _ _) ((min_le_right _ _).trans (min_le_right _ _))
      · obtain ⟨ha₀, _⟩ := (quadratic_diag_iff_min_max_degree G hp_deg).mp hp_diag
        rw [ha₂_zero, mul_zero, add_zero] at ha₀
        have hev : ∀ x : ℝ, p.eval x = p.coeff 0 + p.coeff 1 * x := fun x ↦ by
          conv_lhs => rw [eq_quadratic_of_natDegree_le_two hp_deg, ha₂_zero]; simp
        refine (min_le_left _ _).trans ?_
        rw [hdeg1_eq, card_adjEigenvalues_eval_filter_eq_sum_distinctEig G p (fun x ↦ 0 ≤ x)]
        rcases le_or_gt 0 (p.coeff 1) with ha₁ | ha₁
        · refine (min_le_left _ _).trans (Finset.sum_le_sum_of_subset fun j hj ↦ ?_)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; rw [hev]; nlinarith
        · refine (min_le_right _ _).trans (Finset.sum_le_sum_of_subset fun j hj ↦ ?_)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; rw [hev]; nlinarith
      · exact (min_le_right _ _).trans ((min_le_left _ _).trans
          (le_obj_of_pos_a2 G hp_deg ha₂_pos hp_diag))
    · have h_deg1 : alphaInertiaPolyOpt G 2 ≤ deg1 := by
        rw [hdeg1_eq]
        have hX := alphaInertiaPolyOpt_le G (k := 2) (p := Polynomial.X) (by simp)
          (fun v ↦ by simp)
        rw [card_adjEigenvalues_eval_filter_eq_sum_distinctEig G Polynomial.X (0 ≤ ·),
          show (Finset.univ.filter fun j ↦ 0 ≤ Polynomial.X.eval (distinctEig G j)) =
            Finset.univ.filter (fun j ↦ 0 ≤ distinctEig G j) by ext; simp] at hX
        have hnX := alphaInertiaPolyOpt_le G (k := 2) (p := -Polynomial.X)
          (by simp [Polynomial.natDegree_neg]) (fun v ↦ by simp)
        rw [card_adjEigenvalues_eval_filter_eq_sum_distinctEig G (-Polynomial.X) (0 ≤ ·),
          show (Finset.univ.filter fun j ↦ 0 ≤ (-Polynomial.X).eval (distinctEig G j)) =
            Finset.univ.filter (fun j ↦ distinctEig G j ≤ 0) by ext; simp] at hnX
        exact le_min hX hnX
      have h_pos : alphaInertiaPolyOpt G 2 ≤ posVal := by
        obtain ⟨α, β, _, _, hdeg, hdiag, hcard⟩ := exists_pos_a2_poly_of_maxInteriorWeight G
        exact (alphaInertiaPolyOpt_le G hdeg hdiag).trans_eq hcard
      have h_neg : alphaInertiaPolyOpt G 2 ≤ negVal := by
        dsimp only [negVal]; split_ifs with hdMax0
        · exact alphaInertiaPolyOpt_le_card G 2
        · obtain ⟨α, β, _, _, hdeg, hdiag, hcard⟩ :=
            exists_neg_a2_poly_of_minInteriorWeight G (Nat.pos_of_ne_zero hdMax0)
          exact (alphaInertiaPolyOpt_le G hdeg hdiag).trans_eq hcard
      exact le_min h_deg1 (le_min h_pos h_neg)
  · have hemp : IsEmpty V := not_nonempty_iff.mp hne
    have hcard0 : Fintype.card V = 0 := Fintype.card_eq_zero
    have hnum0 : numDistinctEigenvalues G = 0 :=
      Nat.eq_zero_of_le_zero ((numDistinctEigenvalues_le_card G).trans_eq hcard0)
    have hopt0 : alphaInertiaPolyOpt G 2 = 0 :=
      Nat.eq_zero_of_le_zero ((alphaInertiaPolyOpt_le_card G 2).trans_eq hcard0)
    have hf1 : (Finset.univ : Finset (Fin (numDistinctEigenvalues G))) = ∅ := by
      ext j; exact (Nat.not_lt_zero j.1 (hnum0 ▸ j.2)).elim
    have hdeg1_0 :
        (alphaDegOneCost (Array.ofFn (distinctEig G)) (Array.ofFn (distinctEigMult G))).1 = 0 := by
      rw [alphaDegOneCost_graph_eq G]; simp [hf1]
    rw [hopt0, alphaSolveTwo_def, alphaSolveTwoCost_def]; dsimp only
    rw [hdeg1_0, hcard0]; simp

end DegreeTwoSolver

/-! ### 5. Concrete `[Nontrivial]` Witnesses ($C_4$, $P_3$, and $K_3$) -/

section Witnesses

/-- Exact $k = 2$ evaluation and linear operation bound on $C_4$: $\mu_2(C_4) = 1$. -/
theorem alphaSolveTwo_cycleGraph_four :
    alphaSolveTwo (cycleGraph 4) = 1 ∧ alphaSolveTwoOps (cycleGraph 4) ≤ alphaTwoOpsCoeff * 5 := by
  have hops := alphaSolveTwoOps_le (cycleGraph 4); simp only [Fintype.card_fin] at hops
  exact ⟨(alphaSolveTwo_eq (cycleGraph 4)).trans alphaInertiaPolyOpt_cycleGraph_four_two, hops⟩

/-- Exact $k = 2$ evaluation on the non-regular graph $P_3$ ($d_{\min} = 1 < d_{\max} = 2$):
$\mu_2(P_3) = 1$. -/
theorem alphaSolveTwo_pathGraph_three :
    alphaInertiaPolyOpt (pathGraph 3) 2 = 1 ∧ alphaSolveTwo (pathGraph 3) = 1 ∧
      alphaSolveTwoOps (pathGraph 3) ≤ alphaTwoOpsCoeff * 4 := by
  have hopt : alphaInertiaPolyOpt (pathGraph 3) 2 = 1 := by
    refine le_antisymm ?_ (by simpa [distIndepNum_pathGraph_three_two] using
      distIndepNum_le_alphaInertiaPolyOpt (pathGraph 3) 2)
    let p : ℝ[X] := Polynomial.X ^ 2 + Polynomial.C (6 / 5 : ℝ) * Polynomial.X - Polynomial.C 1
    have hp_deg : p.natDegree ≤ 2 :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le ((Polynomial.natDegree_add_le _ _).trans
        (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))) (by simp))
    have hp_diag : ∀ v : Fin 3, 0 ≤ (Polynomial.aeval ((pathGraph 3).adjMatrix ℝ) p) v v := by
      rw [quadratic_diag_iff_min_max_degree (pathGraph 3) hp_deg,
        minDegree_pathGraph_three, maxDegree_pathGraph_three]
      have hc0 : p.coeff 0 = -1 := by simp [p]
      have hc2 : p.coeff 2 = 1 := by simp [p, Polynomial.coeff_one]
      rw [hc0, hc2]; constructor <;> norm_num
    have hsqrt_gt : (7 / 5 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    let e := (finCongr numDistinctEigenvalues_pathGraph_three).symm
    let g (j : Fin (numDistinctEigenvalues (pathGraph 3))) : ℕ :=
      if 0 ≤ p.eval (distinctEig (pathGraph 3) j) then distinctEigMult (pathGraph 3) j else 0
    have hcard : #{i : Fin (Fintype.card (Fin 3)) |
        0 ≤ p.eval ((pathGraph 3).adjEigenvalues i)} = 1 := by
      rw [card_adjEigenvalues_eval_filter_eq_sum_distinctEig (pathGraph 3) p (0 ≤ ·),
        Finset.sum_filter, ← Fintype.sum_equiv e (fun j ↦ g (e j)) g (fun _ ↦ rfl),
        Fin.sum_univ_three]
      simp only [g, e, distinctEig_pathGraph_three, distinctEigMult_pathGraph_three,
        finCongr_symm_apply, Fin.val_cast, Fin.val_zero, Fin.val_one, Fin.val_two,
        ↓reduceIte, one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]
      have he0 : 0 ≤ p.eval (Real.sqrt 2) := by
        simp only [p, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow,
          Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]; nlinarith
      have he1 : ¬ (0 ≤ p.eval 0) := by simp [p]
      have he2 : ¬ (0 ≤ p.eval (-Real.sqrt 2)) := by
        simp only [p, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow,
          Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, neg_sq]; nlinarith
      simp [he0, he1, he2]
    exact (alphaInertiaPolyOpt_le (pathGraph 3) hp_deg hp_diag).trans_eq hcard
  have hops := alphaSolveTwoOps_le (pathGraph 3); simp only [Fintype.card_fin] at hops
  exact ⟨hopt, (alphaSolveTwo_eq (pathGraph 3)).trans hopt, hops⟩

/-- Exact $k = 2$ evaluation and operation bound on $K_3$: $\mu_2(K_3) = 1$. -/
theorem alphaSolveTwo_completeGraph_fin_three :
    alphaInertiaPolyOpt (completeGraph (Fin 3)) 2 = 1 ∧
      alphaSolveTwo (completeGraph (Fin 3)) = 1 ∧
      alphaSolveTwoOps (completeGraph (Fin 3)) ≤ alphaTwoOpsCoeff * 4 := by
  have hopt : alphaInertiaPolyOpt (completeGraph (Fin 3)) 2 = 1 := by
    refine le_antisymm
      ((alphaInertiaPolyOpt_anti (completeGraph (Fin 3)) (by decide : 1 ≤ 2)).trans_eq
        alphaInertiaPolyOpt_completeGraph_fin_three_one) ?_
    have hK3 : (completeGraph (Fin 3)).distIndepNum 2 = 1 := by
      change (⊤ : SimpleGraph (Fin 3)).distIndepNum 2 = 1; exact distIndepNum_top (by decide)
    simpa [hK3] using distIndepNum_le_alphaInertiaPolyOpt (completeGraph (Fin 3)) 2
  have hops := alphaSolveTwoOps_le (completeGraph (Fin 3)); simp only [Fintype.card_fin] at hops
  exact ⟨hopt, (alphaSolveTwo_eq (completeGraph (Fin 3))).trans hopt, hops⟩

end Witnesses

end Papers.arxiv_2605_00524

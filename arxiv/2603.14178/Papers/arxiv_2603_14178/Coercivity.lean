module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hafida Abbas, Abdelhalim Azzouz, Gauhar
   Rahman, Khidir Shaib Mohamed, "A fractional variational problem on a continuous-discrete time
   scale: coercivity and weak solvability", arXiv:2603.14178v2, https://arxiv.org/abs/2603.14178.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import «Papers».arxiv_2603_14178.HybridHilbert

/-!
# Mean-Value Decomposition, Interface Coercivity, and Hybrid Poincaré Inequality

This module formalizes Section 2.2–2.3 and the coercivity step of Theorem 3.2 from
Hafida Abbas, Abdelhalim Azzouz, Gauhar Rahman, and Khidir Shaib Mohamed, *A fractional
variational problem on a continuous-discrete time scale: coercivity and weak solvability*
(`arXiv:2603.14178v2`), including:

- Lemma 2.5 (`\label{lem:mean-decomposition}`, `A_non_local_transmission.tex`, lines 282–318):
  algebraic decomposition of $\int_0^1 |a_k - v(x)|^2\,dx$ and
  $\sum_{k=2}^{N+1} \int_0^1 |a_k - v(x)|^2\,dx$ around the continuous mean
  $\bar v = \int_0^1 v(x)\,dx$.
- Theorem 2.6 (`\label{thm:interface-coercivity}`, `A_non_local_transmission.tex`, lines 324–372):
  two-sided interface coercivity equivalence between $\mathcal{E}_\alpha(u)$ and
  $[v]_{H^\alpha(0, 1)}^2 + \|v - \bar v\|_{L^2(0, 1)}^2 + \sum_{k=2}^{N+1} |a_k - \bar v|^2$.
- Corollary 2.8 (`\label{cor:hybrid-poincare}`, `A_non_local_transmission.tex`, lines 378–385):
  hybrid Poincaré-type inequality with the explicit constant $C_P = \frac{1}{2}(N+1)^{1+2\alpha}$.
- The unnumbered consequence after Corollary 2.8 (`A_non_local_transmission.tex`, lines 396–400):
  equivalence of the quadratic form $\|u\|_\ast^2$ with $\|u\|_{\mathcal{H}_\alpha(\mathbb{T})}^2$,
  and full coercivity of $\mathcal{E}_\alpha(u) + \lambda \|u\|_{L^2(\mathbb{T}, \mu)}^2$ for
  $\lambda > 0$ (Theorem 3.2, lines 437–467).

## Main declarations

- `Papers.«arxiv-2603.14178».single_mean_decomposition`,
  `Papers.«arxiv-2603.14178».sum_mean_decomposition`.
- `Papers.«arxiv-2603.14178».energyDD_le_eight_sum_oscillation`,
  `Papers.«arxiv-2603.14178».interface_coercivity`.
- `Papers.«arxiv-2603.14178».hybridPoincareConst`,
  `Papers.«arxiv-2603.14178».hybrid_poincare_interface_discrete`,
  `Papers.«arxiv-2603.14178».hybrid_poincare_explicit`,
  `Papers.«arxiv-2603.14178».hybrid_poincare`.
- `Papers.«arxiv-2603.14178».starNormSq`,
  `Papers.«arxiv-2603.14178».starNormSq_equiv`,
  `Papers.«arxiv-2603.14178».hybridEnergy_add_mul_L2_coercive`.

## Source correspondence

Formalizes Lemma 2.5 (`\label{lem:mean-decomposition}`, `\eqref{eq:single-mean-decomposition}`,
`\eqref{eq:sum-mean-decomposition}`, `A_non_local_transmission.tex`, lines 282–318), Theorem 2.6
(`\label{thm:interface-coercivity}`, `\eqref{eq:coercivity-twosided}`, lines 324–372),
Corollary 2.8 (`\label{cor:hybrid-poincare}`, lines 378–385), the unnumbered consequence after
Corollary 2.8 (lines 396–400), and the coercivity bound in Theorem 3.2 (lines 437–467) of
Hafida Abbas, Abdelhalim Azzouz, Gauhar Rahman, and Khidir Shaib Mohamed, *A fractional
variational problem on a continuous-discrete time scale: coercivity and weak solvability*
(`arXiv:2603.14178v2`).
-/

public section

noncomputable section

namespace Papers.arxiv_2603_14178

open MeasureTheory
open scoped ENNReal InnerProductSpace

/-! ### 1. Algebraic decomposition around the mean (Lemma 2.5) -/

/-- Lemma 2.5 (`\label{lem:mean-decomposition}`, `\eqref{eq:single-mean-decomposition}`):
for every $u = (v, a_2, \dots, a_{N+1}) \in \mathcal{H}_\alpha(\mathbb{T})$ and $k \in \mathbb{N}$,
$\int_0^1 |a_k - v(x)|^2\,dx = |a_k - \bar v|^2 + \|v - \bar v\|_{L^2(0, 1)}^2$. -/
theorem single_mean_decomposition {N : ℕ} {α : ℝ} (u : HybridSpace N α) (k : ℕ) :
    ∫ x in Set.Ioo (0 : ℝ) 1, |u.coeff k - (u.cont.toLp : ℝ → ℝ) x| ^ 2 =
      |u.coeff k - unitIntervalMean u.cont.toLp| ^ 2 +
        ‖u.cont.toLp - unitIntervalConstLp (unitIntervalMean u.cont.toLp)‖ ^ 2 :=
  integral_Ioo_abs_sub_sq_eq_unitIntervalMean u.cont.toLp (u.coeff k)

/-- Lemma 2.5 (`\label{lem:mean-decomposition}`, `\eqref{eq:sum-mean-decomposition}`):
$\sum_{k=2}^{N+1} \int_0^1 |a_k - v(x)|^2\,dx =
\sum_{k=2}^{N+1} |a_k - \bar v|^2 + N \|v - \bar v\|_{L^2(0, 1)}^2$. -/
theorem sum_mean_decomposition {N : ℕ} {α : ℝ} (u : HybridSpace N α) :
    ∑ k ∈ hybridDiscreteNodes N,
        ∫ x in Set.Ioo (0 : ℝ) 1, |u.coeff k - (u.cont.toLp : ℝ → ℝ) x| ^ 2 =
      (∑ k ∈ hybridDiscreteNodes N, |u.coeff k - unitIntervalMean u.cont.toLp| ^ 2) +
        (N : ℝ) * ‖u.cont.toLp - unitIntervalConstLp (unitIntervalMean u.cont.toLp)‖ ^ 2 := by
  have hsum : (∑ k ∈ hybridDiscreteNodes N,
        ∫ x in Set.Ioo (0 : ℝ) 1, |u.coeff k - (u.cont.toLp : ℝ → ℝ) x| ^ 2) =
      ∑ i : Fin N, ∫ x in Set.Ioo (0 : ℝ) 1, |u.disc i - (u.cont.toLp : ℝ → ℝ) x| ^ 2 := by
    rw [sum_hybridDiscreteNodes_eq_sum_fin]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [u.coeff_hybridNodeNat i]
  have hsum_rhs : (∑ k ∈ hybridDiscreteNodes N, |u.coeff k - unitIntervalMean u.cont.toLp| ^ 2) =
      ∑ i : Fin N, |u.disc i - unitIntervalMean u.cont.toLp| ^ 2 := by
    rw [sum_hybridDiscreteNodes_eq_sum_fin]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [u.coeff_hybridNodeNat i]
  rw [hsum, hsum_rhs]
  exact sum_fin_integral_Ioo_abs_sub_sq_eq_unitIntervalMean u.cont.toLp u.disc

/-! ### 2. Interface coercivity (Theorem 2.6) and hybrid Poincaré inequality (Corollary 2.8) -/

/-- Discrete--discrete energy upper bound for Theorem 2.6 (`A_non_local_transmission.tex`,
lines 364–370):
$\mathcal{E}_{\mathrm{dd}}(a) \le 8 \bigl(\sum_{m=1}^{N-1} \frac{1}{m^{1+2\alpha}}\bigr)
\sum_{k=2}^{N+1} |a_k - \bar v|^2$, valid for all $N \in \mathbb{N}$ and $\alpha \in \mathbb{R}$.
-/
theorem energyDD_le_eight_sum_oscillation {N : ℕ} (α : ℝ) (u : HybridSpace N α) :
    energyDD α u.disc ≤
      8 * (∑ m ∈ Finset.Icc 1 (N - 1), (1 : ℝ) / (m : ℝ) ^ (1 + 2 * α)) *
        ∑ k ∈ hybridDiscreteNodes N, |u.coeff k - unitIntervalMean u.cont.toLp| ^ 2 := by
  set mbar : ℝ := unitIntervalMean u.cont.toLp
  let w : ℕ → ℝ := fun d ↦ (1 : ℝ) / (d : ℝ) ^ (1 + 2 * α)
  let K : Fin N → Fin N → ℝ := fun i j ↦ 1 / |hybridNode i - hybridNode j| ^ (1 + 2 * α)
  have hw0 : ∀ d : ℕ, 0 ≤ w d :=
    fun d ↦ div_nonneg zero_le_one (Real.rpow_nonneg (Nat.cast_nonneg d) _)
  have hK0 : ∀ i j : Fin N, 0 ≤ K i j :=
    fun i j ↦ div_nonneg zero_le_one (Real.rpow_nonneg (abs_nonneg _) _)
  have hKsymm : ∀ i j : Fin N, K i j = K j i :=
    fun i j ↦ by simp only [K, abs_sub_comm]
  have hsum_nodes : (∑ k ∈ hybridDiscreteNodes N, |u.coeff k - mbar| ^ 2) =
      ∑ i : Fin N, |u.disc i - mbar| ^ 2 := by
    rw [sum_hybridDiscreteNodes_eq_sum_fin]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [u.coeff_hybridNodeNat i]
  have hkernel_sum : ∀ i : Fin N,
      (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i ≠ j), K i j) ≤
        2 * ∑ m ∈ Finset.Icc 1 (N - 1), w m := by
    intro i
    have hiN : (i : ℕ) < N := i.isLt
    let s₁ : Finset (Fin N) := Finset.univ.filter (fun j : Fin N ↦ (j : ℕ) < (i : ℕ))
    let s₂ : Finset (Fin N) := Finset.univ.filter (fun j : Fin N ↦ (i : ℕ) < (j : ℕ))
    have hdisj : Disjoint s₁ s₂ := by
      rw [Finset.disjoint_filter]
      intro j _ h1 h2
      omega
    have hunion : Finset.univ.filter (fun j : Fin N ↦ i ≠ j) = s₁ ∪ s₂ := by
      ext j
      simp only [s₁, s₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      have hij : i ≠ j ↔ (i : ℕ) ≠ (j : ℕ) := Fin.val_ne_iff.symm
      omega
    let f₁ : Fin N → ℕ := fun j ↦ (i : ℕ) - (j : ℕ)
    have hinj₁ : Set.InjOn f₁ (s₁ : Set (Fin N)) := by
      intro j₁ hj₁ j₂ hj₂ heq
      simp only [s₁, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hj₁ hj₂
      ext
      dsimp only [f₁] at heq
      omega
    have hsub₁ : s₁.image f₁ ⊆ Finset.Icc 1 (N - 1) := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨j, hj, rfl⟩
      simp only [s₁, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      dsimp only [f₁]
      rw [Finset.mem_Icc]
      omega
    have hterm₁ : ∀ j ∈ s₁, K i j = w (f₁ j) := by
      intro j hj
      simp only [s₁, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      dsimp only [K, w, f₁]
      have habs : |hybridNode i - hybridNode j| = (((i : ℕ) - (j : ℕ) : ℕ) : ℝ) := by
        have hpos : (0 : ℝ) < hybridNode i - hybridNode j := by
          rw [hybridNode_def, hybridNode_def]
          have hlt : ((j : ℕ) : ℝ) < ((i : ℕ) : ℝ) := Nat.cast_lt.mpr hj
          linarith
        rw [abs_of_pos hpos, hybridNode_def, hybridNode_def, Nat.cast_sub hj.le]
        ring
      rw [habs]
    have hs₁_le : (∑ j ∈ s₁, K i j) ≤ ∑ m ∈ Finset.Icc 1 (N - 1), w m := by
      calc ∑ j ∈ s₁, K i j
          = ∑ j ∈ s₁, w (f₁ j) := Finset.sum_congr rfl hterm₁
        _ = ∑ m ∈ s₁.image f₁, w m := (Finset.sum_image hinj₁).symm
        _ ≤ ∑ m ∈ Finset.Icc 1 (N - 1), w m :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub₁ fun m _ _ ↦ hw0 m
    let f₂ : Fin N → ℕ := fun j ↦ (j : ℕ) - (i : ℕ)
    have hinj₂ : Set.InjOn f₂ (s₂ : Set (Fin N)) := by
      intro j₁ hj₁ j₂ hj₂ heq
      simp only [s₂, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hj₁ hj₂
      ext
      dsimp only [f₂] at heq
      omega
    have hsub₂ : s₂.image f₂ ⊆ Finset.Icc 1 (N - 1) := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨j, hj, rfl⟩
      have hjN : (j : ℕ) < N := j.isLt
      simp only [s₂, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      dsimp only [f₂]
      rw [Finset.mem_Icc]
      omega
    have hterm₂ : ∀ j ∈ s₂, K i j = w (f₂ j) := by
      intro j hj
      simp only [s₂, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      dsimp only [K, w, f₂]
      have habs : |hybridNode i - hybridNode j| = (((j : ℕ) - (i : ℕ) : ℕ) : ℝ) := by
        have hpos : (0 : ℝ) < hybridNode j - hybridNode i := by
          rw [hybridNode_def, hybridNode_def]
          have hlt : ((i : ℕ) : ℝ) < ((j : ℕ) : ℝ) := Nat.cast_lt.mpr hj
          linarith
        rw [abs_sub_comm, abs_of_pos hpos, hybridNode_def, hybridNode_def, Nat.cast_sub hj.le]
        ring
      rw [habs]
    have hs₂_le : (∑ j ∈ s₂, K i j) ≤ ∑ m ∈ Finset.Icc 1 (N - 1), w m := by
      calc ∑ j ∈ s₂, K i j
          = ∑ j ∈ s₂, w (f₂ j) := Finset.sum_congr rfl hterm₂
        _ = ∑ m ∈ s₂.image f₂, w m := (Finset.sum_image hinj₂).symm
        _ ≤ ∑ m ∈ Finset.Icc 1 (N - 1), w m :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub₂ fun m _ _ ↦ hw0 m
    rw [hunion, Finset.sum_union hdisj]
    linarith
  have hexch : (∑ i : Fin N, ∑ j : Fin N,
        if i ≠ j then 2 * |u.disc j - mbar| ^ 2 * K i j else 0) =
      ∑ i : Fin N, ∑ j : Fin N,
        if i ≠ j then 2 * |u.disc i - mbar| ^ 2 * K i j else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h, hKsymm i j]
  rw [hsum_nodes, energyDD_def]
  calc ∑ p ∈ (Finset.univ ×ˢ (Finset.univ : Finset (Fin N))).filter (fun p ↦ p.1 ≠ p.2),
          |u.disc p.1 - u.disc p.2| ^ 2 / |hybridNode p.1 - hybridNode p.2| ^ (1 + 2 * α)
      ≤ ∑ p ∈ (Finset.univ ×ˢ (Finset.univ : Finset (Fin N))).filter (fun p ↦ p.1 ≠ p.2),
          (2 * |u.disc p.1 - mbar| ^ 2 * K p.1 p.2 + 2 * |u.disc p.2 - mbar| ^ 2 * K p.1 p.2) := by
        refine Finset.sum_le_sum fun p _ ↦ ?_
        have hsq : |u.disc p.1 - u.disc p.2| ^ 2 ≤
            2 * |u.disc p.1 - mbar| ^ 2 + 2 * |u.disc p.2 - mbar| ^ 2 := by
          rw [sq_abs, sq_abs, sq_abs]
          nlinarith [sq_nonneg ((u.disc p.1 - mbar) + (u.disc p.2 - mbar))]
        have hmul := mul_le_mul_of_nonneg_right hsq (hK0 p.1 p.2)
        dsimp only [K] at hmul ⊢
        linarith [show |u.disc p.1 - u.disc p.2| ^ 2 / |hybridNode p.1 - hybridNode p.2| ^ (1 +
          2 * α) =
          |u.disc p.1 - u.disc p.2| ^ 2 * (1 / |hybridNode p.1 - hybridNode p.2| ^ (1 + 2 * α))
          from div_eq_mul_one_div _ _]
    _ = (∑ i : Fin N, ∑ j : Fin N,
            if i ≠ j then 2 * |u.disc i - mbar| ^ 2 * K i j else 0) +
          ∑ i : Fin N, ∑ j : Fin N,
            if i ≠ j then 2 * |u.disc j - mbar| ^ 2 * K i j else 0 := by
        rw [Finset.sum_filter, Finset.sum_product, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs <;> ring
    _ = 2 * ∑ i : Fin N, (2 * |u.disc i - mbar| ^ 2) *
          ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i ≠ j), K i j := by
        rw [hexch, ← two_mul]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs <;> ring
    _ ≤ 2 * ∑ i : Fin N, (2 * |u.disc i - mbar| ^ 2) * (2 * ∑ m ∈ Finset.Icc 1 (N - 1), w m) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) zero_le_two
        exact mul_le_mul_of_nonneg_left (hkernel_sum i) (by positivity)
    _ = 8 * (∑ m ∈ Finset.Icc 1 (N - 1), w m) * ∑ i : Fin N, |u.disc i - mbar| ^ 2 := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]
        ring

/-- Theorem 2.6 (`\label{thm:interface-coercivity}`, `\eqref{eq:coercivity-twosided}`,
lines 324–372): two-sided interface coercivity equivalence for every $1 \le N$ (in particular
under the standing assumption $N \ge 2$) and $\alpha > 0$. -/
theorem interface_coercivity {N : ℕ} (hN : 1 ≤ N) {α : ℝ} (hα : 0 < α) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ u : HybridSpace N α,
      C₁ * (gagliardoSeminormSq α (Set.Ioo (0 : ℝ) 1) u.cont +
        ‖u.cont.toLp - unitIntervalConstLp (unitIntervalMean u.cont.toLp)‖ ^ 2 +
        ∑ k ∈ hybridDiscreteNodes N, |u.coeff k - unitIntervalMean u.cont.toLp| ^ 2) ≤
          hybridEnergy α u ∧
      hybridEnergy α u ≤
        C₂ * (gagliardoSeminormSq α (Set.Ioo (0 : ℝ) 1) u.cont +
          ‖u.cont.toLp - unitIntervalConstLp (unitIntervalMean u.cont.toLp)‖ ^ 2 +
          ∑ k ∈ hybridDiscreteNodes N, |u.coeff k - unitIntervalMean u.cont.toLp| ^ 2) := by
  rcases interface_estimate_nodes (N := N) hα with ⟨c₁, hc₁, c₂, hc₂, h_iface⟩
  set S_harm : ℝ := ∑ m ∈ Finset.Icc 1 (N - 1), (1 : ℝ) / (m : ℝ) ^ (1 + 2 * α)
  have hS_harm0 : 0 ≤ S_harm :=
    Finset.sum_nonneg fun m _ ↦ div_nonneg zero_le_one (Real.rpow_nonneg (Nat.cast_nonneg m) _)
  set C₁ : ℝ := min 1 (2 * c₁)
  set C₂ : ℝ := 1 + 2 * c₂ * (N : ℝ) + (2 * c₂ + 8 * S_harm)
  have hC₁_pos : 0 < C₁ := lt_min zero_lt_one (by positivity)
  have hC₂_pos : 0 < C₂ := by positivity
  refine ⟨C₁, hC₁_pos, C₂, hC₂_pos, fun u ↦ ?_⟩
  rcases h_iface u with ⟨hcd_lo, hcd_hi⟩
  rw [sum_mean_decomposition u] at hcd_lo hcd_hi
  set semi : ℝ := gagliardoSeminormSq α (Set.Ioo (0 : ℝ) 1) u.cont
  set oscC : ℝ := ‖u.cont.toLp - unitIntervalConstLp (unitIntervalMean u.cont.toLp)‖ ^ 2
  set oscD : ℝ := ∑ k ∈ hybridDiscreteNodes N, |u.coeff k - unitIntervalMean u.cont.toLp| ^ 2
  have hsemi0 : 0 ≤ semi := gagliardoSeminormSq_nonneg α _ u.cont
  have hoscC0 : 0 ≤ oscC := sq_nonneg _
  have hoscD0 : 0 ≤ oscD := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
  have hC₁_le_one : C₁ ≤ 1 := min_le_left _ _
  have hC₁_le_2c₁ : C₁ ≤ 2 * c₁ := min_le_right _ _
  have hdd0 : 0 ≤ energyDD α u.disc := by
    rw [energyDD_def]
    exact Finset.sum_nonneg fun _ _ ↦ div_nonneg (sq_nonneg _) (by positivity)
  have hdd_hi : energyDD α u.disc ≤ 8 * S_harm * oscD := energyDD_le_eight_sum_oscillation α u
  rw [hybridEnergy_decomposition, energyCC_def]
  refine ⟨?_, ?_⟩
  · have h1 : C₁ * semi ≤ semi := mul_le_of_le_one_left hsemi0 hC₁_le_one
    have h2 : C₁ * oscC ≤ 2 * c₁ * oscC := mul_le_mul_of_nonneg_right hC₁_le_2c₁ hoscC0
    have h3 : 2 * c₁ * oscC ≤ 2 * c₁ * ((N : ℝ) * oscC) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hoscC0 hN1) (by positivity)
    have h4 : C₁ * oscD ≤ 2 * c₁ * oscD := mul_le_mul_of_nonneg_right hC₁_le_2c₁ hoscD0
    linarith
  · have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    have h1 : semi ≤ C₂ * semi := by
      have : 1 ≤ C₂ := by
        have : 0 ≤ 2 * c₂ * (N : ℝ) := by positivity
        have : 0 ≤ 8 * S_harm := by positivity
        linarith
      nlinarith
    have h2 : 2 * (c₂ * (N : ℝ) * oscC) ≤ C₂ * oscC := by
      have : 2 * c₂ * (N : ℝ) ≤ C₂ := by
        have : 0 ≤ 8 * S_harm := by positivity
        linarith
      nlinarith
    have h3 : (2 * c₂ + 8 * S_harm) * oscD ≤ C₂ * oscD := by
      have : 2 * c₂ + 8 * S_harm ≤ C₂ := by
        have : 0 ≤ 2 * c₂ * (N : ℝ) := by positivity
        linarith
      nlinarith
    have hcd_hi' : energyCD α u ≤ c₂ * oscD + c₂ * (N : ℝ) * oscC := by linarith
    linarith

/-- Explicit Poincaré constant $C_P = \frac{1}{2}(N + 1)^{1 + 2\alpha}$ from Corollary 2.8
(`A_non_local_transmission.tex`, line 384). -/
def hybridPoincareConst (N : ℕ) (α : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ((N : ℝ) + 1) ^ (1 + 2 * α)

theorem hybridPoincareConst_def (N : ℕ) (α : ℝ) :
    hybridPoincareConst N α = (1 / 2 : ℝ) * ((N : ℝ) + 1) ^ (1 + 2 * α) := by
  unfold hybridPoincareConst; rfl

theorem hybridPoincareConst_pos (N : ℕ) (α : ℝ) :
    0 < hybridPoincareConst N α := by
  rw [hybridPoincareConst_def]; positivity

private lemma energyCD_explicit_lower_bound {N : ℕ} {α : ℝ} (hα : 0 < α)
    (u : HybridSpace N α) :
    ((N : ℝ) + 1) ^ (-(1 + 2 * α)) *
        (∑ k ∈ hybridDiscreteNodes N,
          ∫ x in Set.Ioo (0 : ℝ) 1, |u.coeff k - (u.cont.toLp : ℝ → ℝ) x| ^ 2) ≤
      energyCD α u := by
  rw [energyCD_eq_sum_nodes, Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  set μ₀ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)
  have hfin : Fact (volume (Set.Ioo (0 : ℝ) 1) < ⊤) := ⟨by simp [Real.volume_Ioo]⟩
  have hsq_int : Integrable (fun x : ℝ ↦ |u.coeff k - (u.cont.toLp : ℝ → ℝ) x| ^ 2) μ₀ := by
    have hlp : MemLp (fun x : ℝ ↦ u.coeff k - (u.cont.toLp : ℝ → ℝ) x) 2 μ₀ :=
      (memLp_const _).sub (Lp.memLp u.cont.toLp)
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofNat, Real.rpow_two] using
      hlp.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  have hdiv_int : Integrable
      (fun x : ℝ ↦
        |u.coeff k - (u.cont.toLp : ℝ → ℝ) x| ^ 2 / |(k : ℝ) - x| ^ (1 + 2 * α)) μ₀ := by
    refine (integrable_interface_fiber hk u u).congr (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [← sq, sq_abs]
  have hlo_pt : ∀ᵐ x ∂μ₀,
      ((N : ℝ) + 1) ^ (-(1 + 2 * α)) * |u.coeff k - (u.cont.toLp : ℝ → ℝ) x| ^ 2 ≤
        |u.coeff k - (u.cont.toLp : ℝ → ℝ) x| ^ 2 / |(k : ℝ) - x| ^ (1 + 2 * α) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hxIcc := Set.Ioo_subset_Icc_self hx
    have hpos : 0 < |(k : ℝ) - x| :=
      zero_lt_one.trans_le (one_le_abs_natCast_sub_of_mem_hybridDiscreteNodes hk hxIcc)
    have hle : |(k : ℝ) - x| ≤ (N : ℝ) + 1 :=
      abs_natCast_sub_le_of_mem_hybridDiscreteNodes hk hxIcc
    have hrpow_le : |(k : ℝ) - x| ^ (1 + 2 * α) ≤ ((N : ℝ) + 1) ^ (1 + 2 * α) :=
      Real.rpow_le_rpow hpos.le hle (by linarith)
    have hinv_le : (((N : ℝ) + 1) ^ (1 + 2 * α))⁻¹ ≤ (|(k : ℝ) - x| ^ (1 + 2 * α))⁻¹ :=
      inv_anti₀ (Real.rpow_pos_of_pos hpos _) hrpow_le
    rw [Real.rpow_neg (by positivity), div_eq_mul_inv, mul_comm]
    exact mul_le_mul_of_nonneg_left hinv_le (sq_nonneg _)
  rw [← integral_const_mul]
  exact integral_mono_ae (hsq_int.const_mul _) hdiv_int hlo_pt

/-- Interface-and-discrete Poincaré bound with the explicit constant
`hybridPoincareConst N α = (1 / 2) * (N + 1) ^ (1 + 2 * α)`. -/
theorem hybrid_poincare_interface_discrete {N : ℕ} (hN : 1 ≤ N) {α : ℝ} (hα : 0 < α)
    (u : HybridSpace N α) :
    ‖u.cont.toLp - unitIntervalConstLp (unitIntervalMean u.cont.toLp)‖ ^ 2 +
        ∑ k ∈ hybridDiscreteNodes N, |u.coeff k - unitIntervalMean u.cont.toLp| ^ 2 ≤
      hybridPoincareConst N α * (2 * energyCD α u + energyDD α u.disc) := by
  have hcd := energyCD_explicit_lower_bound hα u
  rw [sum_mean_decomposition u] at hcd
  set oscC : ℝ := ‖u.cont.toLp - unitIntervalConstLp (unitIntervalMean u.cont.toLp)‖ ^ 2
  set oscD : ℝ := ∑ k ∈ hybridDiscreteNodes N, |u.coeff k - unitIntervalMean u.cont.toLp| ^ 2
  have hoscC0 : 0 ≤ oscC := sq_nonneg _
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
  have hosc_le : oscC + oscD ≤ oscD + (N : ℝ) * oscC := by
    linarith [le_mul_of_one_le_left hoscC0 hN1]
  have hc1_pos : (0 : ℝ) < ((N : ℝ) + 1) ^ (-(1 + 2 * α)) :=
    Real.rpow_pos_of_pos (by positivity) _
  have hcd_osc : ((N : ℝ) + 1) ^ (-(1 + 2 * α)) * (oscC + oscD) ≤ energyCD α u :=
    (mul_le_mul_of_nonneg_left hosc_le hc1_pos.le).trans hcd
  have hdd0 : 0 ≤ energyDD α u.disc := by
    rw [energyDD_def]
    exact Finset.sum_nonneg fun _ _ ↦ div_nonneg (sq_nonneg _) (by positivity)
  have h2cd :
      2 * (((N : ℝ) + 1) ^ (-(1 + 2 * α)) * (oscC + oscD)) ≤
        2 * energyCD α u + energyDD α u.disc := by
    linarith
  have hcancel : hybridPoincareConst N α * (2 * ((N : ℝ) + 1) ^ (-(1 + 2 * α))) = 1 := by
    rw [hybridPoincareConst_def, Real.rpow_neg (by positivity)]
    have hpos : ((N : ℝ) + 1) ^ (1 + 2 * α) ≠ 0 :=
      (Real.rpow_pos_of_pos (by positivity) _).ne'
    field_simp [hpos]
  calc oscC + oscD
      = (hybridPoincareConst N α * (2 * ((N : ℝ) + 1) ^ (-(1 + 2 * α)))) * (oscC + oscD) := by
          rw [hcancel, one_mul]
    _ = hybridPoincareConst N α * (2 * (((N : ℝ) + 1) ^ (-(1 + 2 * α)) * (oscC + oscD))) := by
          ring
    _ ≤ hybridPoincareConst N α * (2 * energyCD α u + energyDD α u.disc) :=
          mul_le_mul_of_nonneg_left h2cd (hybridPoincareConst_pos N α).le

/-- Corollary 2.8 (`\label{cor:hybrid-poincare}`, explicit-constant form):
for every $u = (v, a_2, \dots, a_{N+1}) \in \mathcal{H}_\alpha(\mathbb{T})$,
$\|v - \bar v\|_{L^2(0, 1)}^2 + \sum_{k=2}^{N+1} |a_k - \bar v|^2 \le
\frac{1}{2}(N + 1)^{1+2\alpha}\,\mathcal{E}_\alpha(u)$. -/
theorem hybrid_poincare_explicit {N : ℕ} (hN : 1 ≤ N) {α : ℝ} (hα : 0 < α)
    (u : HybridSpace N α) :
    ‖u.cont.toLp - unitIntervalConstLp (unitIntervalMean u.cont.toLp)‖ ^ 2 +
        ∑ k ∈ hybridDiscreteNodes N, |u.coeff k - unitIntervalMean u.cont.toLp| ^ 2 ≤
      hybridPoincareConst N α * hybridEnergy α u := by
  refine (hybrid_poincare_interface_discrete hN hα u).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (hybridPoincareConst_pos N α).le
  rw [hybridEnergy_decomposition, energyCC_def]
  linarith [gagliardoSeminormSq_nonneg α (Set.Ioo (0 : ℝ) 1) u.cont]

/-- Corollary 2.8 (`\label{cor:hybrid-poincare}`, hybrid Poincaré-type inequality, lines 378–385):
there exists $C_P > 0$, explicitly $C_P = \frac{1}{2}(N + 1)^{1+2\alpha}$, such that for every
$u = (v, a_2, \dots, a_{N+1}) \in \mathcal{H}_\alpha(\mathbb{T})$,
$\|v - \bar v\|_{L^2(0, 1)}^2 + \sum_{k=2}^{N+1} |a_k - \bar v|^2 \le C_P\,\mathcal{E}_\alpha(u)$.
-/
theorem hybrid_poincare {N : ℕ} (hN : 1 ≤ N) {α : ℝ} (hα : 0 < α) :
    ∃ C_P > 0, C_P = (1 / 2 : ℝ) * ((N : ℝ) + 1) ^ (1 + 2 * α) ∧
      ∀ u : HybridSpace N α,
        ‖u.cont.toLp - unitIntervalConstLp (unitIntervalMean u.cont.toLp)‖ ^ 2 +
          ∑ k ∈ hybridDiscreteNodes N, |u.coeff k - unitIntervalMean u.cont.toLp| ^ 2 ≤
            C_P * hybridEnergy α u :=
  ⟨hybridPoincareConst N α, hybridPoincareConst_pos N α, hybridPoincareConst_def N α,
    fun u ↦ hybrid_poincare_explicit hN hα u⟩

/-! ### 3. Equivalent star-norm and full energy + mass coercivity -/

/-- The quadratic form $\|u\|_\ast^2 := \|u\|_{L^2(\mathbb{T}, \mu)}^2 + [v]_{H^\alpha(0, 1)}^2 +
\|v - \bar v\|_{L^2(0, 1)}^2 + \sum_{k=2}^{N+1} |a_k - \bar v|^2$ from the unnumbered consequence
after Corollary 2.8 (lines 396–400). -/
def starNormSq {N : ℕ} (α : ℝ) (u : HybridSpace N α) : ℝ :=
  ‖u.toHybridL2‖ ^ 2 +
    gagliardoSeminormSq α (Set.Ioo (0 : ℝ) 1) u.cont +
    ‖u.cont.toLp - unitIntervalConstLp (unitIntervalMean u.cont.toLp)‖ ^ 2 +
    ∑ k ∈ hybridDiscreteNodes N, |u.coeff k - unitIntervalMean u.cont.toLp| ^ 2

theorem starNormSq_def {N : ℕ} (α : ℝ) (u : HybridSpace N α) :
    starNormSq α u =
      ‖u.toHybridL2‖ ^ 2 +
        gagliardoSeminormSq α (Set.Ioo (0 : ℝ) 1) u.cont +
        ‖u.cont.toLp - unitIntervalConstLp (unitIntervalMean u.cont.toLp)‖ ^ 2 +
        ∑ k ∈ hybridDiscreteNodes N, |u.coeff k - unitIntervalMean u.cont.toLp| ^ 2 := by
  unfold starNormSq; rfl

/-- The unnumbered consequence after Corollary 2.8 (lines 396–400): $\|u\|_\ast^2$ is equivalent
to $\|u\|_{\mathcal{H}_\alpha(\mathbb{T})}^2$. -/
theorem starNormSq_equiv {N : ℕ} (hN : 1 ≤ N) {α : ℝ} (hα : 0 < α) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ u : HybridSpace N α,
      c₁ * starNormSq α u ≤ ‖u‖ ^ 2 ∧ ‖u‖ ^ 2 ≤ c₂ * starNormSq α u := by
  rcases interface_coercivity hN hα with ⟨C₁, hC₁, C₂, hC₂, h_coerc⟩
  refine ⟨min 1 C₁, lt_min zero_lt_one hC₁, max 1 C₂, lt_max_of_lt_left zero_lt_one, fun u ↦ ?_⟩
  rcases h_coerc u with ⟨hlo, hhi⟩
  rw [starNormSq_def, u.norm_sq_eq]
  have hl2 : 0 ≤ ‖u.toHybridL2‖ ^ 2 := sq_nonneg _
  have hosc : 0 ≤ gagliardoSeminormSq α (Set.Ioo (0 : ℝ) 1) u.cont +
      ‖u.cont.toLp - unitIntervalConstLp (unitIntervalMean u.cont.toLp)‖ ^ 2 +
      ∑ k ∈ hybridDiscreteNodes N, |u.coeff k - unitIntervalMean u.cont.toLp| ^ 2 := by
    have h1 := gagliardoSeminormSq_nonneg α (Set.Ioo (0 : ℝ) 1) u.cont
    have h2 : 0 ≤ ‖u.cont.toLp - unitIntervalConstLp (unitIntervalMean u.cont.toLp)‖ ^ 2 :=
      sq_nonneg _
    have h3 : 0 ≤ ∑ k ∈ hybridDiscreteNodes N, |u.coeff k - unitIntervalMean u.cont.toLp| ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith
  have hm1_l : min 1 C₁ ≤ 1 := min_le_left _ _
  have hm1_r : min 1 C₁ ≤ C₁ := min_le_right _ _
  have hm2_l : 1 ≤ max 1 C₂ := le_max_left _ _
  have hm2_r : C₂ ≤ max 1 C₂ := le_max_right _ _
  refine ⟨?_, ?_⟩
  · have ha : min 1 C₁ * ‖u.toHybridL2‖ ^ 2 ≤ ‖u.toHybridL2‖ ^ 2 :=
      mul_le_of_le_one_left hl2 hm1_l
    have hb : min 1 C₁ * (gagliardoSeminormSq α (Set.Ioo (0 : ℝ) 1) u.cont +
        ‖u.cont.toLp - unitIntervalConstLp (unitIntervalMean u.cont.toLp)‖ ^ 2 +
        ∑ k ∈ hybridDiscreteNodes N, |u.coeff k - unitIntervalMean u.cont.toLp| ^ 2) ≤
        hybridEnergy α u :=
      (mul_le_mul_of_nonneg_right hm1_r hosc).trans hlo
    linarith
  · have ha : ‖u.toHybridL2‖ ^ 2 ≤ max 1 C₂ * ‖u.toHybridL2‖ ^ 2 := by nlinarith
    have hb : hybridEnergy α u ≤ max 1 C₂ * (gagliardoSeminormSq α (Set.Ioo (0 : ℝ) 1) u.cont +
        ‖u.cont.toLp - unitIntervalConstLp (unitIntervalMean u.cont.toLp)‖ ^ 2 +
        ∑ k ∈ hybridDiscreteNodes N, |u.coeff k - unitIntervalMean u.cont.toLp| ^ 2) :=
      hhi.trans (mul_le_mul_of_nonneg_right hm2_r hosc)
    linarith

/-- Full coercivity of $\mathcal{E}_\alpha(u) + \lambda \|u\|_{L^2(\mathbb{T}, \mu)}^2$ on
$\mathcal{H}_\alpha(\mathbb{T})$ for every $\lambda > 0$ (Theorem 3.2, lines 437–467). -/
theorem hybridEnergy_add_mul_L2_coercive {N : ℕ} (hN : 1 ≤ N) {α : ℝ} (hα : 0 < α)
    {lam : ℝ} (hlam : 0 < lam) :
    ∃ c > 0, ∀ u : HybridSpace N α,
      c * ‖u‖ ^ 2 ≤ hybridEnergy α u + lam * ‖u.toHybridL2‖ ^ 2 := by
  rcases interface_coercivity hN hα with ⟨C₁, hC₁, _, _, h_coerc⟩
  rcases product_norm_equiv (N := N) hα with ⟨_, _, C₀, hC₀, h_prod⟩
  set c_raw : ℝ := min (C₁ / 2) (lam / (2 + 2 * (N : ℝ)))
  have hc_raw_pos : 0 < c_raw := lt_min (by positivity) (by positivity)
  refine ⟨c_raw / C₀, div_pos hc_raw_pos hC₀, fun u ↦ ?_⟩
  have hE := (h_coerc u).1
  have hP := (h_prod u).2
  set vLp := u.cont.toLp
  set mbar : ℝ := unitIntervalMean vLp
  have hmbar_sq : |mbar| ^ 2 ≤ ‖u.toHybridL2‖ ^ 2 := by
    have h1 := abs_unitIntervalMean_sq_le_norm_sq vLp
    rw [u.norm_sq_toHybridL2]
    have hd0 : 0 ≤ ∑ i : Fin N, |u.disc i| ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith
  have hv_sq : ‖vLp‖ ^ 2 ≤
      2 * ‖vLp - unitIntervalConstLp mbar‖ ^ 2 + 2 * ‖u.toHybridL2‖ ^ 2 := by
    have htri : ‖vLp‖ ≤ ‖vLp - unitIntervalConstLp mbar‖ + ‖unitIntervalConstLp mbar‖ := by
      simpa using norm_add_le (vLp - unitIntervalConstLp mbar) (unitIntervalConstLp mbar)
    have hconst_norm : ‖unitIntervalConstLp mbar‖ ^ 2 = |mbar| ^ 2 := by
      have h0 : ‖unitIntervalConstLp mbar - unitIntervalConstLp 0‖ ^ 2 =
          ‖unitIntervalConstLp mbar‖ ^ 2 := by
        have hz : unitIntervalConstLp (0 : ℝ) = 0 := by
          ext
          have h1 := unitIntervalConstLp_coeFn (0 : ℝ)
          have h2 : ((0 : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1))) : ℝ → ℝ) =ᵐ[
              (volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)] 0 := Lp.coeFn_zero _ _ _
          filter_upwards [h1, h2] with y hy1 hy2
          rw [hy1, hy2, Pi.zero_apply]
        rw [hz, sub_zero]
      rw [← h0, norm_sq_sub_unitIntervalConstLp]
      have hconst_int :
          (∫ x in Set.Ioo (0 : ℝ) 1, |(unitIntervalConstLp mbar : ℝ → ℝ) x - 0| ^ 2) =
            ∫ _ in Set.Ioo (0 : ℝ) 1, |mbar| ^ 2 := by
        refine integral_congr_ae ?_
        filter_upwards [unitIntervalConstLp_coeFn mbar] with x hx
        rw [hx, sub_zero]
      rw [hconst_int, setIntegral_const, Measure.real, Real.volume_Ioo]
      norm_num
    have hsq : ‖vLp‖ ^ 2 ≤
        2 * ‖vLp - unitIntervalConstLp mbar‖ ^ 2 + 2 * ‖unitIntervalConstLp mbar‖ ^ 2 := by
      nlinarith [norm_nonneg vLp, norm_nonneg (vLp - unitIntervalConstLp mbar),
        norm_nonneg (unitIntervalConstLp mbar),
        sq_nonneg (‖vLp - unitIntervalConstLp mbar‖ - ‖unitIntervalConstLp mbar‖)]
    linarith
  have hd_sq : (∑ k ∈ hybridDiscreteNodes N, |u.coeff k| ^ 2) ≤
      2 * (∑ k ∈ hybridDiscreteNodes N, |u.coeff k - mbar| ^ 2) +
        2 * (N : ℝ) * ‖u.toHybridL2‖ ^ 2 := by
    have hterm : ∀ k ∈ hybridDiscreteNodes N,
        |u.coeff k| ^ 2 ≤ 2 * |u.coeff k - mbar| ^ 2 + 2 * ‖u.toHybridL2‖ ^ 2 := by
      intro k _
      have hsq : |u.coeff k| ^ 2 ≤ 2 * |u.coeff k - mbar| ^ 2 + 2 * |mbar| ^ 2 := by
        rw [sq_abs, sq_abs, sq_abs]
        nlinarith [sq_nonneg ((u.coeff k - mbar) - mbar)]
      linarith
    calc ∑ k ∈ hybridDiscreteNodes N, |u.coeff k| ^ 2
        ≤ ∑ k ∈ hybridDiscreteNodes N,
            (2 * |u.coeff k - mbar| ^ 2 + 2 * ‖u.toHybridL2‖ ^ 2) :=
          Finset.sum_le_sum hterm
      _ = 2 * (∑ k ∈ hybridDiscreteNodes N, |u.coeff k - mbar| ^ 2) +
            2 * (N : ℝ) * ‖u.toHybridL2‖ ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
            card_hybridDiscreteNodes, nsmul_eq_mul]
          ring
  set semi : ℝ := gagliardoSeminormSq α (Set.Ioo (0 : ℝ) 1) u.cont
  set oscC : ℝ := ‖vLp - unitIntervalConstLp mbar‖ ^ 2
  set oscD : ℝ := ∑ k ∈ hybridDiscreteNodes N, |u.coeff k - mbar| ^ 2
  have hsemi0 : 0 ≤ semi := gagliardoSeminormSq_nonneg α _ u.cont
  have hoscC0 : 0 ≤ oscC := sq_nonneg _
  have hoscD0 : 0 ≤ oscD := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hl2_0 : 0 ≤ ‖u.toHybridL2‖ ^ 2 := sq_nonneg _
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hprod_bound : ‖u.cont‖ ^ 2 + ∑ k ∈ hybridDiscreteNodes N, |u.coeff k| ^ 2 ≤
      semi + 2 * oscC + 2 * oscD + (2 + 2 * (N : ℝ)) * ‖u.toHybridL2‖ ^ 2 := by
    rw [GagliardoH.norm_sq_eq]
    linarith
  have hc_le1 : c_raw ≤ C₁ / 2 := min_le_left _ _
  have hc_le2 : c_raw ≤ lam / (2 + 2 * (N : ℝ)) := min_le_right _ _
  have hc_l2 : c_raw * ((2 + 2 * (N : ℝ)) * ‖u.toHybridL2‖ ^ 2) ≤ lam * ‖u.toHybridL2‖ ^ 2 := by
    have hmul : c_raw * (2 + 2 * (N : ℝ)) ≤ lam := (le_div_iff₀ (by positivity)).mp hc_le2
    calc c_raw * ((2 + 2 * (N : ℝ)) * ‖u.toHybridL2‖ ^ 2)
        = (c_raw * (2 + 2 * (N : ℝ))) * ‖u.toHybridL2‖ ^ 2 := by ring
      _ ≤ lam * ‖u.toHybridL2‖ ^ 2 := mul_le_mul_of_nonneg_right hmul hl2_0
  have hc_energy : c_raw * (semi + 2 * oscC + 2 * oscD) ≤ hybridEnergy α u := by
    have h2c : 2 * c_raw ≤ C₁ := by linarith
    have h1 : c_raw * (semi + 2 * oscC + 2 * oscD) ≤ 2 * c_raw * (semi + oscC + oscD) := by
      nlinarith
    have h2 : 2 * c_raw * (semi + oscC + oscD) ≤ C₁ * (semi + oscC + oscD) :=
      mul_le_mul_of_nonneg_right h2c (by linarith)
    exact h1.trans (h2.trans hE)
  have hraw : c_raw * (‖u.cont‖ ^ 2 + ∑ k ∈ hybridDiscreteNodes N, |u.coeff k| ^ 2) ≤
      hybridEnergy α u + lam * ‖u.toHybridL2‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hprod_bound hc_raw_pos.le
    rw [mul_add] at hmul
    linarith
  calc c_raw / C₀ * ‖u‖ ^ 2
      ≤ c_raw / C₀ * (C₀ * (‖u.cont‖ ^ 2 + ∑ k ∈ hybridDiscreteNodes N, |u.coeff k| ^ 2)) :=
        mul_le_mul_of_nonneg_left hP (by positivity)
    _ = c_raw * (‖u.cont‖ ^ 2 + ∑ k ∈ hybridDiscreteNodes N, |u.coeff k| ^ 2) := by
        field_simp [hC₀.ne']
    _ ≤ hybridEnergy α u + lam * ‖u.toHybridL2‖ ^ 2 := hraw

end Papers.arxiv_2603_14178

module

public import Papers.arxiv_2607_23113.Defs

import PaperLib.Topology.Baire.Pettis
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Topology.Baire.CompleteMetrizable
import Papers.arxiv_2607_23113.ShiftedIntersections

/-!
# Linear Relations Modulo Meager Sets with Distinct Finite Sums

Topological zero-one law for weighted linear relations modulo meager sets on the real line
$\mathbb{R}$ when all finite subset sums of the weights $\alpha_1, \dots, \alpha_k \in \mathbb{R}$
are distinct, formalizing Section 2.2 and Section 4 of Marek Balcerzak and Paolo Leonetti,
*Linear relations modulo meager sets* (`arXiv:2607.23113`,
`main8.tex`), under standard Lean axioms.

Given Baire-measurable subsets $A_1, \dots, A_k \subseteq \mathbb{R}$ and weights
$\alpha_1, \dots, \alpha_k \in \mathbb{R}$ whose subset-sum map
$I \mapsto \sum_{i \in I} \alpha_i$ is injective (`HasDistinctFiniteSums α`), we establish the
equivalence of:
- each $A_i$ being either meager or comeager in $\mathbb{R}$;
- $\mathcal{D}_{\alpha_1,\dots,\alpha_k}(A_1,\dots,A_k) = \mathbb{R}^k$;
- inclusion of the principal diagonal
  $\Delta_k \subseteq \mathcal{D}_{\alpha_1,\dots,\alpha_k}(A_1,\dots,A_k)$;
- for $k \ge 1$, existence of an injective sequence $x_n \to 0$ in
  $\mathcal{D}_{\alpha_1,\dots,\alpha_k}(A_1,\dots,A_k)$ with all coordinates $x_{n,i} \neq 0$.

As an immediate consequence, either
$\mathcal{D}_{\alpha_1,\dots,\alpha_k}(A_1,\dots,A_k) = \mathbb{R}^k$, or there exists a
neighborhood $U$ of $0 \in \mathbb{R}^k$ within which every shift tuple in
$\mathcal{D}_{\alpha_1,\dots,\alpha_k}(A_1,\dots,A_k) \cap U$ has at least one vanishing
coordinate. We also prove binary subset-sum injectivity for powers of two
$\alpha_i = 2^i$, exhibit concrete positive and local-vanishing dyadic witnesses for $k = 3$ with
$\alpha = (1, 2, 4)$, and verify sharpness of the distinct-finite-sums hypothesis for $k = 2$ with
$\alpha = (1, -1)$.

## Main declarations

- **Topological zero-one law under distinct finite subset sums**:
  - `TopologicalSpace.meagreLinearRelSet_distinctFiniteSums_tfae`: four-way equivalence
    `(C1)–(C4)` for $k \ge 1$, weights $\alpha$ with distinct finite sums, and Baire-measurable
    sets $A_1, \dots, A_k \subseteq \mathbb{R}$.
  - `TopologicalSpace.HasDistinctFiniteSums.meagreLinearRelSet_eq_univ_iff`: equivalence between
    `meagreLinearRelSet α A = Set.univ` and every $A_i$ being meager or comeager, for all $k \ge 0$.
  - `TopologicalSpace.HasDistinctFiniteSums.principalDiag_subset_meagreLinearRelSet_iff`:
    equivalence between `principalDiag ℝ k ⊆ meagreLinearRelSet α A` and every $A_i$ being meager
    or comeager, for all $k \ge 0$.
  - `TopologicalSpace.meagreLinearRelSet_eq_univ_or_exists_nhds_zero_forall_exists_coord_eq_zero`:
    dichotomy asserting that either `meagreLinearRelSet α A = Set.univ` or some neighborhood of $0$
    in $\mathbb{R}^k$ forces every tuple in `meagreLinearRelSet α A` to have a zero coordinate.
- **Intended-domain dyadic witnesses and hypothesis sharpness**:
  - `TopologicalSpace.hasDistinctFiniteSums_two_pow`: distinct finite subset sums for geometric
    dyadic weights $i \mapsto 2^i$ of arbitrary length $k$.
  - `TopologicalSpace.distinctFiniteSums_dyadic_witness`: joint positive and negative/local-zero
    witnesses for $k = 3$ and $\alpha = (1, 2, 4)$ on genuine Baire-measurable subsets of
    $\mathbb{R}$.
  - `TopologicalSpace.distinctFiniteSums_sharpness_witness`: counterexample for $k = 2$ and
    nonzero weights $\alpha = (1, -1)$ failing `HasDistinctFiniteSums`, where
    $\Delta_2 \subseteq \mathcal{D}_{1,-1}((0, \infty), (0, \infty))$ holds while neither
    $(0, \infty)$ nor $(0, \infty)^c$ is meager.

## Source correspondence

Coverage of `main8.tex`:
- Section 2.2 & Section 4, Theorem 2.7 (`\label{thm:distinctFS}`, `lines 318–338, 1345–1387`):
  - Four-way equivalence `(C1)–(C4)` (`lines 319–333, 1345–1387`):
    `TopologicalSpace.meagreLinearRelSet_distinctFiniteSums_tfae`,
    `TopologicalSpace.HasDistinctFiniteSums.meagreLinearRelSet_eq_univ_iff`,
    `TopologicalSpace.HasDistinctFiniteSums.principalDiag_subset_meagreLinearRelSet_iff`.
  - Local vanishing-coordinate dichotomy near $(0,\dots,0)$ (`lines 334–338`):
    `TopologicalSpace.meagreLinearRelSet_eq_univ_or_exists_nhds_zero_forall_exists_coord_eq_zero`.
  - Concrete dyadic instantiations and sharpness of distinct finite sums (`lines 306–320`):
    `TopologicalSpace.hasDistinctFiniteSums_two_pow`,
    `TopologicalSpace.distinctFiniteSums_dyadic_witness`,
    `TopologicalSpace.distinctFiniteSums_sharpness_witness`.
-/

public section

open Filter Function Set
open scoped Pointwise Topology

namespace Papers.arxiv_2607_23113

open TopologicalSpace

/-! ### 1. Topological zero-one law for weights with distinct finite sums -/

section DistinctFiniteSumsZeroOne

private lemma const_inv_nat_add_one_injective {k : ℕ} (hk : 1 ≤ k) :
    Function.Injective (fun n : ℕ ↦ fun _ : Fin k ↦ (1 : ℝ) / ((n : ℝ) + 1)) := by
  intro m n hmn
  have heval : (1 : ℝ) / ((m : ℝ) + 1) = (1 : ℝ) / ((n : ℝ) + 1) :=
    congrFun hmn ⟨0, hk⟩
  have hm_ne : (m : ℝ) + 1 ≠ 0 := by positivity
  have hn_ne : (n : ℝ) + 1 ≠ 0 := by positivity
  have hcast : (n : ℝ) + 1 = (m : ℝ) + 1 := by
    rwa [div_eq_div_iff hm_ne hn_ne, one_mul, one_mul] at heval
  exact Nat.cast_injective (add_right_cancel hcast.symm)

private lemma isMeagre_or_mem_residual_of_tendsto_zero_meagreStabilizer
    {A : Set ℝ} (hA : BaireMeasurableSet A) {s : ℕ → ℝ}
    (hs_mem : ∀ n, s n ∈ meagreStabilizer A)
    (hs_lim : Filter.Tendsto s Filter.atTop (𝓝 0))
    (hs_ne : ∀ n, s n ≠ 0) :
    IsMeagre A ∨ A ∈ residual ℝ := by
  rw [or_iff_not_imp_right]
  intro hnot_res
  have hnotC : ∀ _ : Fin 1, ¬ IsMeagre Aᶜ := fun _ hm ↦ by
    rw [IsMeagre, compl_compl] at hm
    exact hnot_res hm
  have hlim_pi : Filter.Tendsto (fun n : ℕ ↦ fun _ : Fin 1 ↦ s n) Filter.atTop (𝓝 0) :=
    tendsto_pi_nhds.mpr fun _ ↦ hs_lim
  have hsim : ∀ n, (⋂ _ : Fin 1, (A + {s n})) =ᵇ (⋂ _ : Fin 1, A) := fun n ↦ by
    simpa only [Set.iInter_const] using mem_meagreStabilizer_iff.mp (hs_mem n)
  have hmeagre := isMeagre_iInter_of_tendsto_zero_iInter_add_singleton_residualEq
    le_rfl (fun _ ↦ hA) hnotC (fun n _ ↦ hs_ne n) hlim_pi hsim
  simpa only [Set.iInter_const] using hmeagre

/-- Let $k \ge 1$, let $\alpha : \mathrm{Fin}\,k \to \mathbb{R}$ have distinct finite subset sums,
and let $A_1, \dots, A_k \subseteq \mathbb{R}$ have the Baire property. Then the following four
conditions are equivalent:
1. Each $A_i$ is either meager or comeager in $\mathbb{R}$.
2. $\mathcal{D}_{\alpha_1,\dots,\alpha_k}(A_1,\dots,A_k) = \mathbb{R}^k$.
3. $\Delta_k \subseteq \mathcal{D}_{\alpha_1,\dots,\alpha_k}(A_1,\dots,A_k)$.
4. There exists an injective sequence $x : \mathbb{N} \to \mathrm{Fin}\,k \to \mathbb{R}$ taking
   values in $\mathcal{D}_{\alpha_1,\dots,\alpha_k}(A_1,\dots,A_k)$ such that $x_n \to 0$ and
   $x_{n,i} \neq 0$ for all $n$ and $i$. -/
theorem meagreLinearRelSet_distinctFiniteSums_tfae
    {k : ℕ} (hk : 1 ≤ k) {α : Fin k → ℝ} (hα : HasDistinctFiniteSums α)
    {A : Fin k → Set ℝ} (hA : ∀ i, BaireMeasurableSet (A i)) :
    List.TFAE
      [ ∀ i, IsMeagre (A i) ∨ A i ∈ residual ℝ,
        meagreLinearRelSet α A = Set.univ,
        principalDiag ℝ k ⊆ meagreLinearRelSet α A,
        ∃ x : ℕ → Fin k → ℝ,
          Function.Injective x ∧
          (∀ n, x n ∈ meagreLinearRelSet α A) ∧
          Filter.Tendsto x Filter.atTop (𝓝 0) ∧
          ∀ n i, x n i ≠ 0 ] := by
  tfae_have 1 → 2 := fun h1 ↦
    meagreLinearRelSet_eq_univ_of_forall_isMeagre_or_mem_residual α h1
  tfae_have 2 → 3 := fun h2 ↦ h2.symm ▸ Set.subset_univ _
  tfae_have 3 → 4 := by
    intro h3
    refine ⟨fun n _ ↦ (1 : ℝ) / ((n : ℝ) + 1), const_inv_nat_add_one_injective hk,
      fun n ↦ h3 (const_mem_principalDiag _),
      tendsto_pi_nhds.mpr fun _ ↦ tendsto_one_div_add_atTop_nhds_zero_nat,
      fun n _ ↦ one_div_ne_zero (by positivity)⟩
  tfae_have 4 → 1 := by
    rintro ⟨x, -, hx_mem, hx_lim, hx_ne⟩ i
    exact isMeagre_or_mem_residual_of_tendsto_zero_meagreStabilizer (hA i)
      (fun n ↦ (hα.mem_meagreLinearRelSet_iff.mp (hx_mem n)) i)
      (tendsto_pi_nhds.mp hx_lim i)
      (fun n ↦ hx_ne n i)
  tfae_finish

/-- For any $k \in \mathbb{N}$, weights $\alpha : \mathrm{Fin}\,k \to \mathbb{R}$ with distinct
finite subset sums, and Baire-measurable sets $A_1, \dots, A_k \subseteq \mathbb{R}$, one has
$\mathcal{D}_{\alpha_1,\dots,\alpha_k}(A_1,\dots,A_k) = \mathbb{R}^k$ if and only if each $A_i$ is
either meager or comeager in $\mathbb{R}$. -/
theorem HasDistinctFiniteSums.meagreLinearRelSet_eq_univ_iff
    {k : ℕ} {α : Fin k → ℝ} (hα : HasDistinctFiniteSums α)
    {A : Fin k → Set ℝ} (hA : ∀ i, BaireMeasurableSet (A i)) :
    meagreLinearRelSet α A = Set.univ ↔ ∀ i, IsMeagre (A i) ∨ A i ∈ residual ℝ := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨fun _ i ↦ Fin.elim0 i,
      fun _ ↦ Set.eq_univ_of_forall fun x ↦
        Subsingleton.elim x 0 ▸ zero_mem_meagreLinearRelSet α A⟩
  · exact (meagreLinearRelSet_distinctFiniteSums_tfae hk hα hA).out 2 1

/-- For any $k \in \mathbb{N}$, weights $\alpha : \mathrm{Fin}\,k \to \mathbb{R}$ with distinct
finite subset sums, and Baire-measurable sets $A_1, \dots, A_k \subseteq \mathbb{R}$, the principal
diagonal $\Delta_k$ is contained in $\mathcal{D}_{\alpha_1,\dots,\alpha_k}(A_1,\dots,A_k)$ if and
only if each $A_i$ is either meager or comeager in $\mathbb{R}$. -/
theorem HasDistinctFiniteSums.principalDiag_subset_meagreLinearRelSet_iff
    {k : ℕ} {α : Fin k → ℝ} (hα : HasDistinctFiniteSums α)
    {A : Fin k → Set ℝ} (hA : ∀ i, BaireMeasurableSet (A i)) :
    principalDiag ℝ k ⊆ meagreLinearRelSet α A ↔ ∀ i, IsMeagre (A i) ∨ A i ∈ residual ℝ := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨fun _ i ↦ Fin.elim0 i, fun _ x _ ↦ ?_⟩
    exact Subsingleton.elim x 0 ▸ zero_mem_meagreLinearRelSet α A
  · exact (meagreLinearRelSet_distinctFiniteSums_tfae hk hα hA).out 3 1

/-- Local-coordinate dichotomy near $0$: for any $k \in \mathbb{N}$, weights
$\alpha : \mathrm{Fin}\,k \to \mathbb{R}$ with distinct finite subset sums, and Baire-measurable
sets $A_1, \dots, A_k \subseteq \mathbb{R}$, either
$\mathcal{D}_{\alpha_1,\dots,\alpha_k}(A_1,\dots,A_k) = \mathbb{R}^k$, or there exists a
neighborhood $U \in \mathcal{N}(0)$ in $\mathbb{R}^k$ such that every tuple
$x \in \mathcal{D}_{\alpha_1,\dots,\alpha_k}(A_1,\dots,A_k) \cap U$ has at least one vanishing
coordinate $x_i = 0$. -/
theorem meagreLinearRelSet_eq_univ_or_exists_nhds_zero_forall_exists_coord_eq_zero
    {k : ℕ} {α : Fin k → ℝ} (hα : HasDistinctFiniteSums α)
    {A : Fin k → Set ℝ} (hA : ∀ i, BaireMeasurableSet (A i)) :
    meagreLinearRelSet α A = Set.univ ∨
      ∃ U ∈ 𝓝 (0 : Fin k → ℝ), ∀ x ∈ meagreLinearRelSet α A ∩ U, ∃ i, x i = 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact Or.inl (Set.eq_univ_of_forall fun x ↦
      Subsingleton.elim x 0 ▸ zero_mem_meagreLinearRelSet α A)
  rw [or_iff_not_imp_right]
  intro hnot
  push Not at hnot
  have hball : ∀ r : ℝ, 0 < r →
      ∃ x : Fin k → ℝ, x ∈ meagreLinearRelSet α A ∧ ‖x‖ < r ∧ ∀ i, x i ≠ 0 := by
    intro r hr
    rcases hnot (Metric.ball 0 r) (Metric.ball_mem_nhds 0 hr) with ⟨x, ⟨hxD, hxB⟩, hx_ne⟩
    rw [Metric.mem_ball, dist_zero_right] at hxB
    exact ⟨x, hxD, hxB, hx_ne⟩
  let S := {y : Fin k → ℝ // y ∈ meagreLinearRelSet α A ∧ ∀ i, y i ≠ 0}
  have hnorm_pos : ∀ v : S, 0 < ‖v.1‖ := fun v ↦
    norm_pos_iff.mpr fun h0 ↦ v.2.2 ⟨0, hk⟩ (congrFun h0 ⟨0, hk⟩)
  obtain ⟨y₀, hy₀D, hy₀_lt, hy₀_ne⟩ := hball 1 zero_lt_one
  have hstep : ∀ (n : ℕ) (v : S),
      ∃ v' : S, ‖v'.1‖ < min ((1 : ℝ) / ((n : ℝ) + 2)) ‖v.1‖ := by
    intro n v
    have hr : 0 < min ((1 : ℝ) / ((n : ℝ) + 2)) ‖v.1‖ :=
      lt_min (by positivity) (hnorm_pos v)
    obtain ⟨y, hyD, hy_lt, hy_ne⟩ := hball _ hr
    exact ⟨⟨y, hyD, hy_ne⟩, hy_lt⟩
  choose next hnext using hstep
  let seq : ℕ → S := Nat.rec ⟨y₀, hy₀D, hy₀_ne⟩ next
  let x : ℕ → Fin k → ℝ := fun n ↦ (seq n).1
  have hx_anti : StrictAnti (fun n ↦ ‖x n‖) :=
    strictAnti_nat_of_succ_lt fun n ↦ (hnext n (seq n)).trans_le (min_le_right _ _)
  have hx_inj : Function.Injective x := fun m n hmn ↦
    hx_anti.injective (congrArg norm hmn)
  have hx_bound : ∀ n, ‖x n‖ ≤ (1 : ℝ) / ((n : ℝ) + 1) := by
    rintro (_ | n)
    · change ‖y₀‖ ≤ (1 : ℝ) / ((0 : ℕ) + 1)
      norm_num
      exact hy₀_lt.le
    · have hlt := (hnext n (seq n)).trans_le (min_le_left _ _)
      have heq : (n : ℝ) + 2 = ((n + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      exact heq ▸ hlt.le
  have hx_lim : Filter.Tendsto x Filter.atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr <|
      squeeze_zero (fun n ↦ norm_nonneg (x n)) hx_bound tendsto_one_div_add_atTop_nhds_zero_nat
  have hC4 : ∃ x : ℕ → Fin k → ℝ,
      Function.Injective x ∧
      (∀ n, x n ∈ meagreLinearRelSet α A) ∧
      Filter.Tendsto x Filter.atTop (𝓝 0) ∧
      ∀ n i, x n i ≠ 0 :=
    ⟨x, hx_inj, fun n ↦ (seq n).2.1, hx_lim, fun n ↦ (seq n).2.2⟩
  exact ((meagreLinearRelSet_distinctFiniteSums_tfae hk hα hA).out 4 2).mp hC4

end DistinctFiniteSumsZeroOne

/-! ### 2. Binary dyadic subset-sum injectivity, intended-domain witnesses, and sharpness -/

section DyadicAndSharpnessWitnesses

private lemma sum_two_pow_lt_two_pow : ∀ {k : ℕ} (I : Finset (Fin k)),
    (∑ i ∈ I, 2 ^ (i : ℕ)) < 2 ^ k
  | 0, I => by simp
  | k + 1, I => by
    classical
    let I' : Finset (Fin k) := Finset.univ.filter fun j : Fin k ↦ j.castSucc ∈ I
    have hle : (∑ i ∈ I, 2 ^ (i : ℕ)) ≤ (∑ j ∈ I', 2 ^ (j : ℕ)) + 2 ^ k := by
      have hrew : (∑ i ∈ I, 2 ^ (i : ℕ)) =
          ∑ i : Fin (k + 1), if i ∈ I then 2 ^ (i : ℕ) else 0 := by
        rw [← Finset.sum_filter]
        congr 1
        ext i
        simp
      have hrew' : (∑ j ∈ I', 2 ^ (j : ℕ)) =
          ∑ j : Fin k, if j.castSucc ∈ I then 2 ^ (j : ℕ) else 0 := by
        simp [I', Finset.sum_filter]
      rw [hrew, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, ← hrew']
      split_ifs
      · exact le_rfl
      · simp only [add_zero, le_add_iff_nonneg_right, zero_le]
    have hlt := sum_two_pow_lt_two_pow I'
    rw [pow_succ]
    omega

private lemma sum_two_pow_nat_injective : ∀ k : ℕ,
    Function.Injective (fun I : Finset (Fin k) ↦ ∑ i ∈ I, 2 ^ (i : ℕ))
  | 0 => fun I J _ ↦ Subsingleton.elim I J
  | k + 1 => by
    classical
    intro I J hIJ
    dsimp only at hIJ
    let f : Finset (Fin (k + 1)) → Finset (Fin k) :=
      fun S ↦ Finset.univ.filter fun j : Fin k ↦ j.castSucc ∈ S
    have hsplit : ∀ S : Finset (Fin (k + 1)),
        (∑ i ∈ S, 2 ^ (i : ℕ)) =
          (∑ j ∈ f S, 2 ^ (j : ℕ)) + if Fin.last k ∈ S then 2 ^ k else 0 := by
      intro S
      have h1 : (∑ i ∈ S, 2 ^ (i : ℕ)) =
          ∑ i : Fin (k + 1), if i ∈ S then 2 ^ (i : ℕ) else 0 := by
        rw [← Finset.sum_filter]
        congr 1
        ext i
        simp
      have h2 : (∑ j ∈ f S, 2 ^ (j : ℕ)) =
          ∑ j : Fin k, if j.castSucc ∈ S then 2 ^ (j : ℕ) else 0 := by
        simp [f, Finset.sum_filter]
      rw [h1, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, ← h2]
    have hI_lt := sum_two_pow_lt_two_pow (f I)
    have hJ_lt := sum_two_pow_lt_two_pow (f J)
    rw [hsplit I, hsplit J] at hIJ
    have hlast_iff : Fin.last k ∈ I ↔ Fin.last k ∈ J := by
      constructor <;> intro hmem
      · by_contra hnot
        simp only [hmem, hnot, ↓reduceIte] at hIJ
        omega
      · by_contra hnot
        simp only [hmem, hnot, ↓reduceIte] at hIJ
        omega
    have hinit_eq : (∑ j ∈ f I, 2 ^ (j : ℕ)) = ∑ j ∈ f J, 2 ^ (j : ℕ) := by
      by_cases hmem : Fin.last k ∈ I
      · have hmemJ := hlast_iff.mp hmem
        simp only [hmem, hmemJ, ↓reduceIte] at hIJ
        omega
      · have hmemJ : Fin.last k ∉ J := mt hlast_iff.mpr hmem
        simp only [hmem, hmemJ, ↓reduceIte] at hIJ
        omega
    have hfIJ : f I = f J := sum_two_pow_nat_injective k hinit_eq
    ext i
    refine Fin.lastCases hlast_iff (fun j ↦ ?_) i
    simpa only [f, Finset.mem_filter, Finset.mem_univ, true_and] using
      Finset.ext_iff.mp hfIJ j

/-- For every $k \in \mathbb{N}$, the geometric dyadic weight tuple
$i \mapsto (2 : \mathbb{R})^i$ on $\mathrm{Fin}\,k$ has distinct finite subset sums. -/
theorem hasDistinctFiniteSums_two_pow (k : ℕ) :
    HasDistinctFiniteSums (fun i : Fin k ↦ (2 : ℝ) ^ (i : ℕ)) := by
  rw [hasDistinctFiniteSums_iff]
  intro I J hIJ
  dsimp only at hIJ
  have hnat : (∑ i ∈ I, 2 ^ (i : ℕ)) = ∑ i ∈ J, 2 ^ (i : ℕ) := by
    exact_mod_cast hIJ
  exact sum_two_pow_nat_injective k hnat

private lemma not_isMeagre_and_notMem_residual_of_open_witnesses
    {s U V : Set ℝ} (hUo : IsOpen U) (hUne : U.Nonempty) (hUs : U ⊆ s)
    (hVo : IsOpen V) (hVne : V.Nonempty) (hVs : V ⊆ sᶜ) :
    ¬ IsMeagre s ∧ s ∉ residual ℝ := by
  refine ⟨fun hs ↦ not_isMeagre_of_isOpen hUo hUne (hs.mono hUs), fun hres ↦ ?_⟩
  have hsc : IsMeagre sᶜ := by rwa [IsMeagre, compl_compl]
  exact not_isMeagre_of_isOpen hVo hVne (hsc.mono hVs)

private lemma isMeagre_singleton_zero_real : IsMeagre ({(0 : ℝ)} : Set ℝ) := by
  refine IsNowhereDense.isMeagre ?_
  rw [isClosed_singleton.isNowhereDense_iff, Set.eq_empty_iff_forall_notMem]
  intro x hx
  rcases Metric.isOpen_iff.mp isOpen_interior x hx with ⟨r, hr, hball⟩
  have hx0 : x = 0 := interior_subset hx
  have hmem : x + r / 2 ∈ ({(0 : ℝ)} : Set ℝ) :=
    interior_subset (hball (by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hr)]
      exact half_lt_self hr))
  rw [Set.mem_singleton_iff] at hmem
  linarith

private lemma hasDistinctFiniteSums_one_two_four :
    HasDistinctFiniteSums ![(1 : ℝ), 2, 4] := by
  have heq : (![(1 : ℝ), 2, 4] : Fin 3 → ℝ) = fun i : Fin 3 ↦ (2 : ℝ) ^ (i : ℕ) := by
    ext i
    fin_cases i <;> norm_num
  rw [heq]
  exact hasDistinctFiniteSums_two_pow 3

/-- Concrete intended-domain witness for $k = 3$ and dyadic weights $\alpha = (1, 2, 4)$:
- `HasDistinctFiniteSums ![1, 2, 4]` holds;
- **Positive regime**: for the nontrivial Baire-measurable family
  $A^+ = (\mathbb{R} \setminus \mathbb{Q}, \mathbb{Q}, \mathbb{R} \setminus \{0\})$, every $A^+_i$
  is meager or comeager, $\mathcal{D}_{1,2,4}(A^+) = \mathbb{R}^3$,
  $\Delta_3 \subseteq \mathcal{D}_{1,2,4}(A^+)$, and there exists an injective sequence
  $x_n \to 0$ in $\mathcal{D}_{1,2,4}(A^+)$ with all coordinates nonzero;
- **Negative / local-vanishing regime**: for the Baire-measurable family
  $A^- = ((0, \infty), (0, 1), (1, 2))$, each $A^-_i$ is neither meager nor comeager,
  $\mathcal{D}_{1,2,4}(A^-) \neq \mathbb{R}^3$, and there exists a neighborhood $U$ of $0$ in
  $\mathbb{R}^3$ such that every $x \in \mathcal{D}_{1,2,4}(A^-) \cap U$ has at least one zero
  coordinate. -/
theorem distinctFiniteSums_dyadic_witness :
    let α : Fin 3 → ℝ := ![1, 2, 4]
    let A_pos : Fin 3 → Set ℝ :=
      ![(Set.range (Rat.cast : ℚ → ℝ))ᶜ, Set.range (Rat.cast : ℚ → ℝ), ({(0 : ℝ)})ᶜ]
    let A_neg : Fin 3 → Set ℝ := ![Set.Ioi (0 : ℝ), Set.Ioo (0 : ℝ) 1, Set.Ioo (1 : ℝ) 2]
    HasDistinctFiniteSums α ∧
      ((∀ i, BaireMeasurableSet (A_pos i)) ∧
        (∀ i, (A_pos i).Nonempty ∧ A_pos i ≠ Set.univ) ∧
        (∀ i, IsMeagre (A_pos i) ∨ A_pos i ∈ residual ℝ) ∧
        meagreLinearRelSet α A_pos = Set.univ ∧
        principalDiag ℝ 3 ⊆ meagreLinearRelSet α A_pos ∧
        (∃ x : ℕ → Fin 3 → ℝ,
          Function.Injective x ∧
          (∀ n, x n ∈ meagreLinearRelSet α A_pos) ∧
          Filter.Tendsto x Filter.atTop (𝓝 0) ∧
          ∀ n i, x n i ≠ 0)) ∧
      ((∀ i, BaireMeasurableSet (A_neg i)) ∧
        (∀ i, ¬ IsMeagre (A_neg i) ∧ A_neg i ∉ residual ℝ) ∧
        meagreLinearRelSet α A_neg ≠ Set.univ ∧
        ∃ U ∈ 𝓝 (0 : Fin 3 → ℝ), ∀ x ∈ meagreLinearRelSet α A_neg ∩ U, ∃ i, x i = 0) := by
  dsimp only
  have hα : HasDistinctFiniteSums ![(1 : ℝ), 2, 4] := hasDistinctFiniteSums_one_two_four
  let A_pos : Fin 3 → Set ℝ :=
    ![(Set.range (Rat.cast : ℚ → ℝ))ᶜ, Set.range (Rat.cast : ℚ → ℝ), ({(0 : ℝ)})ᶜ]
  have hrat_eq : Set.range (Rat.cast : ℚ → ℝ) = ((Rat.castHom ℝ).range : Set ℝ) := by
    ext x
    simp
  have hrat_meagre : IsMeagre (Set.range (Rat.cast : ℚ → ℝ)) :=
    hrat_eq ▸ isMeagre_ratCast_range
  have hrat_baire : BaireMeasurableSet (Set.range (Rat.cast : ℚ → ℝ)) :=
    hrat_eq ▸ baireMeasurableSet_ratCast_range
  have hrat_ne_univ : Set.range (Rat.cast : ℚ → ℝ) ≠ Set.univ := fun huniv ↦
    not_isMeagre_of_isOpen isOpen_univ Set.univ_nonempty (huniv ▸ hrat_meagre)
  have hBaire_pos : ∀ i, BaireMeasurableSet (A_pos i) := by
    intro i
    fin_cases i
    · exact hrat_baire.compl
    · exact hrat_baire
    · exact isClosed_singleton.isOpen_compl.baireMeasurableSet
  have hnontriv_pos : ∀ i, (A_pos i).Nonempty ∧ A_pos i ≠ Set.univ := by
    intro i
    fin_cases i
    · change ((Set.range (Rat.cast : ℚ → ℝ))ᶜ).Nonempty ∧
        (Set.range (Rat.cast : ℚ → ℝ))ᶜ ≠ Set.univ
      refine ⟨Set.nonempty_compl.mpr hrat_ne_univ, fun huniv ↦ ?_⟩
      have h0 : (0 : ℝ) ∈ (Set.range (Rat.cast : ℚ → ℝ))ᶜ := huniv.symm ▸ Set.mem_univ 0
      exact h0 ⟨0, Rat.cast_zero⟩
    · change (Set.range (Rat.cast : ℚ → ℝ)).Nonempty ∧
        Set.range (Rat.cast : ℚ → ℝ) ≠ Set.univ
      exact ⟨⟨0, 0, Rat.cast_zero⟩, hrat_ne_univ⟩
    · change (({(0 : ℝ)} : Set ℝ)ᶜ).Nonempty ∧ ({(0 : ℝ)} : Set ℝ)ᶜ ≠ Set.univ
      refine ⟨⟨1, one_ne_zero⟩, fun huniv ↦ ?_⟩
      have h0 : (0 : ℝ) ∈ ({(0 : ℝ)} : Set ℝ)ᶜ := huniv.symm ▸ Set.mem_univ 0
      exact h0 rfl
  have hC1_pos : ∀ i, IsMeagre (A_pos i) ∨ A_pos i ∈ residual ℝ := by
    intro i
    fin_cases i
    · exact Or.inr hrat_meagre
    · exact Or.inl hrat_meagre
    · exact Or.inr isMeagre_singleton_zero_real
  have htfae_pos := meagreLinearRelSet_distinctFiniteSums_tfae (by decide : 1 ≤ 3) hα hBaire_pos
  have hC2_pos : meagreLinearRelSet ![(1 : ℝ), 2, 4] A_pos = Set.univ :=
    (htfae_pos.out 1 2).mp hC1_pos
  have hC3_pos : principalDiag ℝ 3 ⊆ meagreLinearRelSet ![(1 : ℝ), 2, 4] A_pos :=
    (htfae_pos.out 1 3).mp hC1_pos
  have hC4_pos : ∃ x : ℕ → Fin 3 → ℝ,
      Function.Injective x ∧
      (∀ n, x n ∈ meagreLinearRelSet ![(1 : ℝ), 2, 4] A_pos) ∧
      Filter.Tendsto x Filter.atTop (𝓝 0) ∧
      ∀ n i, x n i ≠ 0 :=
    (htfae_pos.out 1 4).mp hC1_pos
  let A_neg : Fin 3 → Set ℝ := ![Set.Ioi (0 : ℝ), Set.Ioo (0 : ℝ) 1, Set.Ioo (1 : ℝ) 2]
  have hBaire_neg : ∀ i, BaireMeasurableSet (A_neg i) := by
    intro i
    fin_cases i
    · exact isOpen_Ioi.baireMeasurableSet
    · exact isOpen_Ioo.baireMeasurableSet
    · exact isOpen_Ioo.baireMeasurableSet
  have hneither_neg : ∀ i, ¬ IsMeagre (A_neg i) ∧ A_neg i ∉ residual ℝ := by
    intro i
    fin_cases i
    · exact not_isMeagre_and_notMem_residual_of_open_witnesses
        isOpen_Ioi ⟨1, zero_lt_one⟩ Subset.rfl
        isOpen_Iio ⟨-1, by norm_num⟩ (fun z (hz : z < 0) (hzp : 0 < z) ↦ by linarith)
    · exact not_isMeagre_and_notMem_residual_of_open_witnesses
        isOpen_Ioo ⟨1 / 2, by norm_num⟩ Subset.rfl
        isOpen_Ioi ⟨2, by norm_num⟩ (fun z (hz : 1 < z) ⟨_, hzu⟩ ↦ by linarith)
    · exact not_isMeagre_and_notMem_residual_of_open_witnesses
        isOpen_Ioo ⟨3 / 2, by norm_num⟩ Subset.rfl
        isOpen_Iio ⟨0, zero_lt_one⟩ (fun z (hz : z < 1) ⟨hzl, _⟩ ↦ by linarith)
  have hne_univ_neg : meagreLinearRelSet ![(1 : ℝ), 2, 4] A_neg ≠ Set.univ := fun huniv ↦ by
    have h0 := (hα.meagreLinearRelSet_eq_univ_iff hBaire_neg).mp huniv 0
    exact h0.elim (hneither_neg 0).1 (hneither_neg 0).2
  have hnhds_neg :=
    (meagreLinearRelSet_eq_univ_or_exists_nhds_zero_forall_exists_coord_eq_zero
      hα hBaire_neg).resolve_left hne_univ_neg
  exact ⟨hα,
    ⟨hBaire_pos, hnontriv_pos, hC1_pos, hC2_pos, hC3_pos, hC4_pos⟩,
    ⟨hBaire_neg, hneither_neg, hne_univ_neg, hnhds_neg⟩⟩

/-- Sharpness of `HasDistinctFiniteSums`: for $k = 2$, nonzero weights $\alpha = (1, -1)$ (whose
subset sums collide since $\alpha_0 + \alpha_1 = 0$), and $A = ((0, \infty), (0, \infty))$, each
$A_i$ has the Baire property and $\Delta_2 \subseteq \mathcal{D}_{1,-1}(A)$ holds, whereas
$\mathcal{D}_{1,-1}(A) \neq \mathbb{R}^2$ and neither $A_0$ nor $A_0^c$ is meager in
$\mathbb{R}$. -/
theorem distinctFiniteSums_sharpness_witness :
    let α : Fin 2 → ℝ := ![1, -1]
    let A : Fin 2 → Set ℝ := ![Set.Ioi (0 : ℝ), Set.Ioi (0 : ℝ)]
    (∀ i, α i ≠ 0) ∧
      ¬ HasDistinctFiniteSums α ∧
      (∀ i, BaireMeasurableSet (A i)) ∧
      principalDiag ℝ 2 ⊆ meagreLinearRelSet α A ∧
      meagreLinearRelSet α A ≠ Set.univ ∧
      ¬ IsMeagre (A 0) ∧
      ¬ IsMeagre (A 0)ᶜ := by
  dsimp only
  let α : Fin 2 → ℝ := ![1, -1]
  let A : Fin 2 → Set ℝ := ![Set.Ioi (0 : ℝ), Set.Ioi (0 : ℝ)]
  have hα_ne : ∀ i, α i ≠ 0 := by
    intro i
    fin_cases i <;> norm_num [α]
  have hnot_dfs : ¬ HasDistinctFiniteSums α := by
    rw [hasDistinctFiniteSums_iff]
    intro hinj
    have hsum : (∑ i ∈ (Finset.univ : Finset (Fin 2)), α i) = ∑ i ∈ (∅ : Finset (Fin 2)), α i := by
      simp [α, Fin.sum_univ_two]
    exact Finset.univ_nonempty.ne_empty (hinj hsum)
  have hBaire : ∀ i, BaireMeasurableSet (A i) := by
    intro i
    fin_cases i <;> exact isOpen_Ioi.baireMeasurableSet
  have hdiag : principalDiag ℝ 2 ⊆ meagreLinearRelSet α A := by
    intro v hv
    rcases mem_principalDiag_iff.mp hv with ⟨x, rfl⟩
    rw [mem_meagreLinearRelSet_iff]
    refine Eventually.of_forall fun z ↦ ?_
    dsimp only [Pi.zero_apply]
    rw [Fin.sum_univ_two]
    dsimp only [α, A, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hne_univ : meagreLinearRelSet α A ≠ Set.univ := by
    intro huniv
    have hmem : (![(1 : ℝ), 0] : Fin 2 → ℝ) ∈ meagreLinearRelSet α A :=
      huniv.symm ▸ Set.mem_univ _
    rw [mem_meagreLinearRelSet_iff] at hmem
    have hIoo_meagre : IsMeagre (Set.Ioo (0 : ℝ) 1) := by
      rw [IsMeagre]
      filter_upwards [hmem] with z hz hzIoo
      rcases hzIoo with ⟨hz0, hz1⟩
      have hz_shift : z ∉ Set.Ioi (0 : ℝ) + {(1 : ℝ)} := by
        rw [mem_add_singleton_iff, Set.mem_Ioi]
        linarith
      have hz_orig : z ∈ Set.Ioi (0 : ℝ) := hz0
      dsimp only [Pi.zero_apply] at hz
      rw [Fin.sum_univ_two] at hz
      dsimp only [α, A, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] at hz
      rw [add_singleton_zero, sub_self, mul_zero, add_zero, one_mul,
        Set.indicator_of_notMem hz_shift, Set.indicator_of_mem hz_orig, Pi.one_apply] at hz
      norm_num at hz
    exact not_isMeagre_of_isOpen isOpen_Ioo (nonempty_Ioo.mpr zero_lt_one) hIoo_meagre
  have hneither := not_isMeagre_and_notMem_residual_of_open_witnesses
    isOpen_Ioi ⟨1, zero_lt_one⟩ Subset.rfl
    isOpen_Iio ⟨-1, by norm_num⟩ (fun z (hz : z < 0) (hzp : 0 < z) ↦ by linarith)
  have hnot_compl : ¬ IsMeagre (Set.Ioi (0 : ℝ))ᶜ := fun hm ↦ by
    rw [IsMeagre, compl_compl] at hm
    exact hneither.2 hm
  exact ⟨hα_ne, hnot_dfs, hBaire, hdiag, hne_univ, hneither.1, hnot_compl⟩

end DyadicAndSharpnessWitnesses

end Papers.arxiv_2607_23113

end

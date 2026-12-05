module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Finn A. Steinke, Luis M. B. Varona,
   "Efficient spectral bounds on the chromatic number of Hamming, Johnson, and Kneser graph
   powers", arXiv:2601.01962, https://arxiv.org/abs/2601.01962. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_01962.JohnsonEigenspaces

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 4 (Part 3): Adjacency Spectra and Hoffman Bounds for Johnson and Kneser Graph Powers

Formalizes the spectral characterizations, Case-1 counterexample, and closed-form Hoffman lower
bounds of Section 4 of
Finn A. Steinke and Luis M. B. Varona, *"Efficient spectral bounds on the chromatic number of
Hamming, Johnson, and Kneser graph powers"* (`arXiv:2601.01962v1`).

## Main declarations

- `johnsonPowerEigenvalue`, `kneserPowerEigenvalue`
- `johnson_power_spectrum`, `johnson_power_spectrum_of_two_mul_le`,
  `lemma_4_2_i_counterexample_hypotheses`, `lemma_4_2_i_counterexample_three_two_one`
- `johnsonGraphJ_spectrum_one`
- `kneser_power_spectrum` (`\label{lemma:4.2}`(ii))
- `johnson_power_hoffman_bound`, `johnson_power_hoffman_bound_sharp`,
  `kneser_power_hoffman_bound`

## Source correspondence

- `main.tex:570-598`: `johnson_power_spectrum`,
  `johnson_power_spectrum_of_two_mul_le`, `lemma_4_2_i_counterexample_hypotheses`,
  `lemma_4_2_i_counterexample_three_two_one`, `kneser_power_spectrum`.
- `main.tex:600-602`: `johnsonGraphJ_spectrum_one`.
- `main.tex:610-622`: `johnson_power_hoffman_bound`,
  `johnson_power_hoffman_bound_sharp`, `kneser_power_hoffman_bound`.

## Formalization notes

See `Papers/arxiv_2601_01962/README.md` (`## Formalization Notes`): when $k < n < 2k$,
$\mathrm{diam}(J(n, k)) = n - k < k$ and $J(n, k)^p$ has $(n - k) + 1$ eigenspaces
($0 \le j \le \min\{k, n - k\}$) rather than $k + 1$ ($0 \le j \le k$); at $(n, k, p) = (3, 2, 1)$,
$\mathcal{E}_1(2; 3, 2) = -2 \notin \{2, -1\} = \mathrm{Spec}(A(J(3, 2)^1))$
(`lemma_4_2_i_counterexample_three_two_one`). Theorem 4.5(i) (`johnson_power_hoffman_bound`)
holds unconditionally as stated in `main.tex` for all $1 \le k \le n$ because minimizing over
$1 \le j \le k$ bounds the true minimum over $1 \le j \le \min\{k, n - k\}$ from below.
-/

public section

namespace Papers.arxiv_2601_01962

open SimpleGraph
open scoped Matrix

/-- Eigenvalue $\lambda_j = \sum_{i=1}^p \mathcal{E}_i(j; n, k)$ of $A(J(n, k)^p)$ on the $j$-th
harmonic eigenspace. -/
noncomputable def johnsonPowerEigenvalue (n k p j : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 p, eberleinPoly i (j : ℝ) n k

/-- Eigenvalue $\lambda_j = \sum_{i \in \delta_{n,k}^{-1}([p])} \mathcal{E}_i(j; n, k)$ of
$A(K(n, k)^p)$ on the $j$-th harmonic eigenspace. -/
noncomputable def kneserPowerEigenvalue (n k p j : ℕ) : ℝ :=
  ∑ i ∈ kneserPreimage n k p, eberleinPoly i (j : ℝ) n k

private lemma maxAdjEigenvalue_eq_of_regular_row_sum {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℝ}
    (hrow : ∀ v : V, ∑ w : V, G.adjMatrix ℝ v w = d) :
    maxAdjEigenvalue G = d := by
  have hall_le : ∀ idx : Fin (Fintype.card V), G.adjEigenvalues idx ≤ d := by
    intro idx
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
    let j := e idx
    have hj_eig : G.isHermitian_adjMatrix_real.eigenvalues j = G.adjEigenvalues idx := by
      rw [G.adjEigenvalues_def, Matrix.IsHermitian.eigenvalues, e.symm_apply_apply]
    let u : V → ℝ := ⇑(G.isHermitian_adjMatrix_real.eigenvectorBasis j)
    have hu_ne : ∃ w, u w ≠ 0 := by
      by_contra! hall
      have h0 : u = 0 := funext hall
      apply G.isHermitian_adjMatrix_real.eigenvectorBasis.orthonormal.ne_zero j
      ext w
      exact congr_fun h0 w
    obtain ⟨v₀⟩ := ‹Nonempty V›
    obtain ⟨w₀, -, hw₀_max⟩ := Finset.exists_max_image Finset.univ (fun w ↦ |u w|)
      ⟨v₀, Finset.mem_univ v₀⟩
    have hw₀_pos : 0 < |u w₀| := by
      obtain ⟨w₁, hw₁⟩ := hu_ne
      exact lt_of_lt_of_le (abs_pos.mpr hw₁) (hw₀_max w₁ (Finset.mem_univ w₁))
    have hmul := congr_fun (G.isHermitian_adjMatrix_real.mulVec_eigenvectorBasis j) w₀
    rw [hj_eig, Pi.smul_apply, smul_eq_mul] at hmul
    have habs_le : G.adjEigenvalues idx * |u w₀| ≤ d * |u w₀| := by
      calc G.adjEigenvalues idx * |u w₀|
          ≤ |G.adjEigenvalues idx * u w₀| := by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)
        _ = |∑ w : V, G.adjMatrix ℝ w₀ w * u w| := by rw [← hmul]; rfl
        _ ≤ ∑ w : V, |G.adjMatrix ℝ w₀ w * u w| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ w : V, G.adjMatrix ℝ w₀ w * |u w₀| := by
            refine Finset.sum_le_sum fun w _ ↦ ?_
            have hnonneg : 0 ≤ G.adjMatrix ℝ w₀ w := by
              rw [adjMatrix_apply]
              split_ifs <;> norm_num
            rw [abs_mul, abs_of_nonneg hnonneg]
            exact mul_le_mul_of_nonneg_left (hw₀_max w (Finset.mem_univ w)) hnonneg
        _ = d * |u w₀| := by rw [← Finset.sum_mul, hrow w₀]
    exact le_of_mul_le_mul_right habs_le hw₀_pos
  have h1_eig : (G.adjMatrix ℝ) *ᵥ (fun _ : V ↦ (1 : ℝ)) = d • (fun _ : V ↦ (1 : ℝ)) := by
    ext v
    simp only [Matrix.mulVec, dotProduct, mul_one, Pi.smul_apply, smul_eq_mul]
    exact hrow v
  have h1_ne : (fun _ : V ↦ (1 : ℝ)) ≠ 0 := by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    intro h0
    have := congr_fun h0 v₀
    norm_num at this
  have hch : Polynomial.aeval (G.adjMatrix ℝ) (G.adjMatrix ℝ).charpoly = 0 :=
    Matrix.aeval_self_charpoly (G.adjMatrix ℝ)
  have hev := aeval_mulVec_of_mulVec_eq_smul (G.adjMatrix ℝ) h1_eig (G.adjMatrix ℝ).charpoly
  rw [hch, Matrix.zero_mulVec, eq_comm, smul_eq_zero] at hev
  have hzero : ((G.adjMatrix ℝ).charpoly).eval d = 0 := hev.resolve_right h1_ne
  rw [G.charpoly_adjMatrix_real_eq_prod, Polynomial.eval_prod] at hzero
  obtain ⟨idx₀, -, hidx₀⟩ := Finset.prod_eq_zero_iff.mp hzero
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hidx₀
  exact le_antisymm (hall_le ⟨0, Fintype.card_pos⟩)
    (hidx₀ ▸ adjEigenvalues_le_maxAdjEigenvalue G idx₀)

private lemma johnsonGraphJ_graphPower_ne_bot {n k p : ℕ} (hk : 1 ≤ k) (hp1 : 1 ≤ p)
    (hp_le : p ≤ min k (n - k)) :
    (johnsonGraphJ n k).graphPower p ≠ ⊥ := by
  have hkn1 : k + 1 ≤ n := by omega
  let A_set : Finset (Fin n) := Finset.univ.filter fun r : Fin n ↦ 0 ≤ r.val ∧ r.val < k
  let B_set : Finset (Fin n) := Finset.univ.filter fun r : Fin n ↦ 1 ≤ r.val ∧ r.val < k + 1
  have hA_card : A_set.card = k := by
    rw [card_fin_interval (Nat.zero_le k) (by omega), Nat.sub_zero]
  have hB_card : B_set.card = k := by
    rw [card_fin_interval (by omega) hkn1]
    omega
  let A₀ : {s : Finset (Fin n) // s.card = k} := ⟨A_set, hA_card⟩
  let B₀ : {s : Finset (Fin n) // s.card = k} := ⟨B_set, hB_card⟩
  have hinter : (A₀.1 ∩ B₀.1).card = k - 1 := by
    have heq : A₀.1 ∩ B₀.1 = Finset.univ.filter (fun r : Fin n ↦ 1 ≤ r.val ∧ r.val < k) := by
      ext r
      simp only [A₀, B₀, A_set, B_set, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ,
        true_and]
      omega
    rw [heq, card_fin_interval (by omega) (by omega)]
  have hadj1 : (johnsonGraphJ n k).Adj A₀ B₀ := (johnsonGraphJ_adj_iff hk A₀ B₀).mpr hinter
  have hadjp : ((johnsonGraphJ n k).graphPower p).Adj A₀ B₀ :=
    graphPower_mono le_rfl hp1 ((graphPower_one (johnsonGraphJ n k)).symm ▸ hadj1)
  intro hbot
  rw [hbot] at hadjp
  exact hadjp

private lemma kneserGraphK_graphPower_ne_bot {n k p : ℕ} (hk : 1 ≤ k) (hn : 2 * k < n)
    (hp1 : 1 ≤ p) :
    (kneserGraphK n k).graphPower p ≠ ⊥ := by
  let A_set : Finset (Fin n) := Finset.univ.filter fun r : Fin n ↦ 0 ≤ r.val ∧ r.val < k
  let B_set : Finset (Fin n) := Finset.univ.filter fun r : Fin n ↦ k ≤ r.val ∧ r.val < 2 * k
  have hA_card : A_set.card = k := by
    rw [card_fin_interval (Nat.zero_le k) (by omega), Nat.sub_zero]
  have hB_card : B_set.card = k := by
    rw [card_fin_interval (by omega) (by omega)]
    omega
  let A₀ : {s : Finset (Fin n) // s.card = k} := ⟨A_set, hA_card⟩
  let B₀ : {s : Finset (Fin n) // s.card = k} := ⟨B_set, hB_card⟩
  have hadj1 : (kneserGraphK n k).Adj A₀ B₀ := by
    rw [kneserGraphK_adj_iff hk]
    ext r
    simp only [A₀, B₀, A_set, B_set, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.notMem_empty, iff_false]
    omega
  have hadjp : ((kneserGraphK n k).graphPower p).Adj A₀ B₀ :=
    graphPower_mono le_rfl hp1 ((graphPower_one (kneserGraphK n k)).symm ▸ hadj1)
  intro hbot
  rw [hbot] at hadjp
  exact hadjp

private def johnsonGraphJComplIso {n k : ℕ} (hn : k ≤ n) :
    johnsonGraphJ n k ≃g johnsonGraphJ n (n - k) where
  toFun s := ⟨s.1ᶜ, by rw [Finset.card_compl, Fintype.card_fin, s.2]⟩
  invFun t := ⟨t.1ᶜ, by rw [Finset.card_compl, Fintype.card_fin, t.2]; omega⟩
  left_inv s := Subtype.ext (compl_compl s.1)
  right_inv t := Subtype.ext (compl_compl t.1)
  map_rel_iff' {s t} := by
    change (s.1ᶜ ∩ t.1ᶜ).card + 1 = n - k ↔ (s.1 ∩ t.1).card + 1 = k
    have hcomp : s.1ᶜ ∩ t.1ᶜ = (s.1 ∪ t.1)ᶜ := (Finset.compl_union s.1 t.1).symm
    have hcard_c : (s.1ᶜ ∩ t.1ᶜ).card = n - (s.1 ∪ t.1).card := by
      rw [hcomp, Finset.card_compl, Fintype.card_fin]
    have hcard_ui := Finset.card_union_add_card_inter s.1 t.1
    rw [s.2, t.2] at hcard_ui
    have huniv : (s.1 ∪ t.1).card ≤ n := by simpa using Finset.card_le_univ (s.1 ∪ t.1)
    omega

private lemma johnson_power_spectrum_two_mul_le_aux {n k p : ℕ} (hk : 1 ≤ k) (h2k : 2 * k ≤ n)
    (hp1 : 1 ≤ p) (hp_le : p ≤ k) :
    have hcard : 0 < Fintype.card {s : Finset (Fin n) // s.card = k} := by
      rw [card_johnsonVertex]
      exact Nat.choose_pos (by omega)
    ((johnsonGraphJ n k).graphPower p).adjEigenvalues ⟨0, hcard⟩ =
        ∑ i ∈ Finset.Icc 1 p, (k.choose i : ℝ) * ((n - k).choose i : ℝ) ∧
      Set.range ((johnsonGraphJ n k).graphPower p).adjEigenvalues =
        {∑ i ∈ Finset.Icc 1 p, (k.choose i : ℝ) * ((n - k).choose i : ℝ)} ∪
          ((fun j : ℕ ↦ ∑ i ∈ Finset.Icc 1 p, eberleinPoly i (j : ℝ) n k) '' Set.Icc 1 k) ∧
      ((johnsonGraphJ n k).graphPower p).adjEigenvalues
          ⟨Fintype.card {s : Finset (Fin n) // s.card = k} - 1,
            Nat.sub_lt hcard Nat.one_pos⟩ =
        (Finset.Icc 1 k).inf' (Finset.nonempty_Icc.mpr hk)
          (fun j ↦ ∑ i ∈ Finset.Icc 1 p, eberleinPoly i (j : ℝ) n k) ∧
      ((johnsonGraphJ n k).graphPower p).adjEigenvalues
          ⟨Fintype.card {s : Finset (Fin n) // s.card = k} - 1,
            Nat.sub_lt hcard Nat.one_pos⟩ < 0 := by
  have hkn : k ≤ n := by omega
  have hcard : 0 < Fintype.card {s : Finset (Fin n) // s.card = k} := by
    rw [card_johnsonVertex]
    exact Nat.choose_pos hkn
  have : Nonempty {s : Finset (Fin n) // s.card = k} := Fintype.card_pos_iff.mp hcard
  let G := (johnsonGraphJ n k).graphPower p
  have hG_ne_bot : G ≠ ⊥ := johnsonGraphJ_graphPower_ne_bot hk hp1 (by omega)
  have heig_space : ∀ j ≤ k, ∀ v ∈ johnsonEigenspace n k j,
      (G.adjMatrix ℝ) *ᵥ v = johnsonPowerEigenvalue n k p j • v := by
    intro j hjk v hv
    dsimp only [G]
    rw [adjMatrix_johnsonGraphJ_graphPower hp_le]
    ext A
    rw [Matrix.sum_mulVec, Finset.sum_apply]
    simp only [johnsonBasisMatrix_mulVec_eigenspace hjk h2k _ hv, Pi.smul_apply, smul_eq_mul,
      ← Finset.sum_mul]
    congr 1
    dsimp only [johnsonPowerEigenvalue]
    refine Finset.sum_bij (fun i _ ↦ i.val)
      (fun i hi ↦ Finset.mem_Icc.mpr (Finset.mem_filter.mp hi).2)
      (fun i₁ _ i₂ _ h ↦ Fin.ext h)
      (fun m hm ↦ ⟨⟨m, Nat.lt_succ_of_le ((Finset.mem_Icc.mp hm).2.trans hp_le)⟩,
        by simp [(Finset.mem_Icc.mp hm).1, (Finset.mem_Icc.mp hm).2], rfl⟩)
      (fun _ _ ↦ rfl)
  have hrange : Set.range G.adjEigenvalues =
      (johnsonPowerEigenvalue n k p) '' (Finset.range (k + 1) : Set ℕ) := by
    refine range_adjEigenvalues_eq_of_eigenvectors_and_aeval G (Finset.range (k + 1))
      (johnsonPowerEigenvalue n k p) ?_ ?_
    · intro j hj
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      obtain ⟨v, hv_mem, hv_ne⟩ :=
        exists_ne_zero_mem_johnsonEigenspace (n := n) hjk (by omega)
      exact ⟨v, hv_ne, heig_space j hjk v hv_mem⟩
    · let P : Polynomial ℝ :=
        ∏ j ∈ Finset.range (k + 1),
          (Polynomial.X - Polynomial.C (johnsonPowerEigenvalue n k p j))
      have hann_sub : ∀ j ∈ Finset.range (k + 1), ∀ v ∈ johnsonEigenspace n k j,
          (Polynomial.aeval (G.adjMatrix ℝ) P) *ᵥ v = 0 := by
        intro j hj v hv
        have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hev := aeval_mulVec_of_mulVec_eq_smul (G.adjMatrix ℝ) (heig_space j hjk v hv) P
        have hp0 : P.eval (johnsonPowerEigenvalue n k p j) = 0 := by
          dsimp only [P]
          rw [Polynomial.eval_prod]
          exact Finset.prod_eq_zero hj (by simp)
        rw [hev, hp0, zero_smul]
      let K_ann : Submodule ℝ ({s : Finset (Fin n) // s.card = k} → ℝ) :=
        LinearMap.ker (Polynomial.aeval (G.adjMatrix ℝ) P).mulVecLin
      have htop_le : (⊤ : Submodule ℝ ({s : Finset (Fin n) // s.card = k} → ℝ)) ≤ K_ann := by
        rw [← iSup_johnsonEigenspace_eq_top n k, iSup_le_iff]
        intro j
        rw [iSup_le_iff]
        intro hj v hv
        exact LinearMap.mem_ker.mpr (hann_sub j hj v hv)
      ext A B
      have hmemB : (Pi.single B (1 : ℝ) : {s : Finset (Fin n) // s.card = k} → ℝ) ∈ K_ann :=
        htop_le trivial
      have hcol := congr_fun (LinearMap.mem_ker.mp hmemB) A
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single_one] using hcol
  have hlam0_eq : johnsonPowerEigenvalue n k p 0 =
      ∑ i ∈ Finset.Icc 1 p, (k.choose i : ℝ) * ((n - k).choose i : ℝ) := by
    dsimp only [johnsonPowerEigenvalue]
    exact Finset.sum_congr rfl fun i _ ↦ by simpa using eberleinPoly_at_zero (i := i) hkn
  have hrange_split : Set.range G.adjEigenvalues =
      {∑ i ∈ Finset.Icc 1 p, (k.choose i : ℝ) * ((n - k).choose i : ℝ)} ∪
        ((fun j : ℕ ↦ ∑ i ∈ Finset.Icc 1 p, eberleinPoly i (j : ℝ) n k) '' Set.Icc 1 k) := by
    rw [hrange]
    ext θ
    simp only [Finset.coe_range, Set.mem_image, Set.mem_Iio, Set.mem_union,
      Set.mem_singleton_iff, Set.mem_Icc]
    refine ⟨?_, ?_⟩
    · rintro ⟨j, hj, rfl⟩
      by_cases hj0 : j = 0
      · subst hj0
        exact Or.inl hlam0_eq
      · exact Or.inr ⟨j, ⟨Nat.one_le_iff_ne_zero.mpr hj0, Nat.lt_succ_iff.mp hj⟩, rfl⟩
    · rintro (rfl | ⟨j, ⟨hj1, hjk⟩, rfl⟩)
      · exact ⟨0, Nat.succ_pos k, hlam0_eq⟩
      · exact ⟨j, Nat.lt_succ_of_le hjk, rfl⟩
  have hrow : ∀ A : {s : Finset (Fin n) // s.card = k},
      ∑ B : {s : Finset (Fin n) // s.card = k}, G.adjMatrix ℝ A B =
        ∑ i ∈ Finset.Icc 1 p, (k.choose i : ℝ) * ((n - k).choose i : ℝ) := by
    intro A
    have h1 := congr_fun
      (heig_space 0 (Nat.zero_le k) _ (mem_johnsonEigenspace_zero_const_one n k)) A
    rw [hlam0_eq] at h1
    simp only [Matrix.mulVec, dotProduct, mul_one, Pi.smul_apply, smul_eq_mul] at h1
    exact h1
  have hmax_eq : maxAdjEigenvalue G =
      ∑ i ∈ Finset.Icc 1 p, (k.choose i : ℝ) * ((n - k).choose i : ℝ) :=
    maxAdjEigenvalue_eq_of_regular_row_sum G hrow
  have hmin_neg : minAdjEigenvalue G < 0 :=
    (minAdjEigenvalue_lt_zero_and_pos_maxAdjEigenvalue hG_ne_bot).1
  have hlam0_pos : 0 < ∑ i ∈ Finset.Icc 1 p, (k.choose i : ℝ) * ((n - k).choose i : ℝ) := by
    rw [← hmax_eq]
    exact (minAdjEigenvalue_lt_zero_and_pos_maxAdjEigenvalue hG_ne_bot).2
  have hmin_eq : minAdjEigenvalue G =
      (Finset.Icc 1 k).inf' (Finset.nonempty_Icc.mpr hk)
        (fun j ↦ ∑ i ∈ Finset.Icc 1 p, eberleinPoly i (j : ℝ) n k) := by
    refine le_antisymm ?_ ?_
    · rw [Finset.le_inf'_iff]
      intro j hj
      have hmem : (∑ i ∈ Finset.Icc 1 p, eberleinPoly i (j : ℝ) n k) ∈
          Set.range G.adjEigenvalues := by
        rw [hrange_split]
        exact Or.inr ⟨j, Finset.coe_Icc 1 k ▸ Finset.mem_coe.mpr hj, rfl⟩
      obtain ⟨idx, hidx⟩ := hmem
      exact hidx ▸ minAdjEigenvalue_le_adjEigenvalues G idx
    · have hmem : minAdjEigenvalue G ∈ Set.range G.adjEigenvalues := minAdjEigenvalue_mem_range G
      rw [hrange_split] at hmem
      rcases hmem with h0 | ⟨j, hj, hj_eq⟩
      · rw [Set.mem_singleton_iff] at h0
        linarith
      · rw [← hj_eq]
        exact Finset.inf'_le _ (Finset.mem_Icc.mpr hj)
  exact ⟨hmax_eq, hrange_split, hmin_eq, hmin_neg⟩

/-- **Lemma 4.2(i) (`\label{lemma:4.2}`, Repaired for All `1 ≤ k ≤ n`)**: For all `1 ≤ k`,
`k ≤ n`, and `1 ≤ p ≤ min k (n - k)`:
(1) the maximum eigenvalue of `((johnsonGraphJ n k).graphPower p).adjMatrix ℝ` equals
    `∑ i ∈ Icc 1 p, (k.choose i : ℝ) * ((n - k).choose i : ℝ)`;
(2) `Set.range ((johnsonGraphJ n k).graphPower p).adjEigenvalues` equals the union of
    `{∑ i ∈ Icc 1 p, (k.choose i : ℝ) * ((n - k).choose i : ℝ)}` and
    `{∑ i ∈ Icc 1 p, eberleinPoly i (j : ℝ) n k | 1 ≤ j ≤ min k (n - k)}`;
(3) the minimum eigenvalue equals the minimum over `1 ≤ j ≤ min k (n - k)` and is strictly
    negative. -/
theorem johnson_power_spectrum {n k p : ℕ} (hk : 1 ≤ k) (hn : k ≤ n) (hp1 : 1 ≤ p)
    (hp_le : p ≤ min k (n - k)) :
    have hcard : 0 < Fintype.card {s : Finset (Fin n) // s.card = k} := by
      rw [card_johnsonVertex]
      exact Nat.choose_pos hn
    have hm : 1 ≤ min k (n - k) := hp1.trans hp_le
    ((johnsonGraphJ n k).graphPower p).adjEigenvalues ⟨0, hcard⟩ =
        ∑ i ∈ Finset.Icc 1 p, (k.choose i : ℝ) * ((n - k).choose i : ℝ) ∧
      Set.range ((johnsonGraphJ n k).graphPower p).adjEigenvalues =
        {∑ i ∈ Finset.Icc 1 p, (k.choose i : ℝ) * ((n - k).choose i : ℝ)} ∪
          ((fun j : ℕ ↦ ∑ i ∈ Finset.Icc 1 p, eberleinPoly i (j : ℝ) n k) ''
            Set.Icc 1 (min k (n - k))) ∧
      ((johnsonGraphJ n k).graphPower p).adjEigenvalues
          ⟨Fintype.card {s : Finset (Fin n) // s.card = k} - 1,
            Nat.sub_lt hcard Nat.one_pos⟩ =
        (Finset.Icc 1 (min k (n - k))).inf' (Finset.nonempty_Icc.mpr hm)
          (fun j ↦ ∑ i ∈ Finset.Icc 1 p, eberleinPoly i (j : ℝ) n k) ∧
      ((johnsonGraphJ n k).graphPower p).adjEigenvalues
          ⟨Fintype.card {s : Finset (Fin n) // s.card = k} - 1,
            Nat.sub_lt hcard Nat.one_pos⟩ < 0 := by
  by_cases h2k : 2 * k ≤ n
  · have hmin_eq_k : min k (n - k) = k := Nat.min_eq_left (by omega)
    simpa [hmin_eq_k] using johnson_power_spectrum_two_mul_le_aux hk h2k hp1 (by omega)
  · set k' := n - k
    have hk'1 : 1 ≤ k' := by omega
    have h2k' : 2 * k' ≤ n := by omega
    have hmin_eq_k' : min k (n - k) = k' := Nat.min_eq_right (by omega)
    have hp_k' : p ≤ k' := hmin_eq_k' ▸ hp_le
    have hnk' : n - k' = k := by omega
    obtain ⟨hmax', hrange', hmin', hneg'⟩ :=
      johnson_power_spectrum_two_mul_le_aux hk'1 h2k' hp1 hp_k'
    let iso : (johnsonGraphJ n k).graphPower p ≃g (johnsonGraphJ n k').graphPower p :=
      (johnsonGraphJComplIso hn).graphPower p
    have heig_eq := iso.adjEigenvalues_eq
    have hcard : 0 < Fintype.card {s : Finset (Fin n) // s.card = k} := by
      rw [card_johnsonVertex]
      exact Nat.choose_pos hn
    have hcard_eq : Fintype.card {s : Finset (Fin n) // s.card = k} =
        Fintype.card {s : Finset (Fin n) // s.card = k'} :=
      Fintype.card_congr iso.toEquiv
    have h0_eq : ((johnsonGraphJ n k).graphPower p).adjEigenvalues ⟨0, hcard⟩ =
        ((johnsonGraphJ n k').graphPower p).adjEigenvalues ⟨0, hcard_eq ▸ hcard⟩ :=
      congrFun heig_eq ⟨0, hcard⟩
    have hlast_eq : ((johnsonGraphJ n k).graphPower p).adjEigenvalues
          ⟨Fintype.card {s : Finset (Fin n) // s.card = k} - 1,
            Nat.sub_lt hcard Nat.one_pos⟩ =
        ((johnsonGraphJ n k').graphPower p).adjEigenvalues
          ⟨Fintype.card {s : Finset (Fin n) // s.card = k'} - 1,
            Nat.sub_lt (hcard_eq ▸ hcard) Nat.one_pos⟩ := by
      have hc := congrFun heig_eq
        ⟨Fintype.card {s : Finset (Fin n) // s.card = k} - 1, Nat.sub_lt hcard Nat.one_pos⟩
      dsimp only [Function.comp_apply] at hc
      exact hc.trans (congrArg ((johnsonGraphJ n k').graphPower p).adjEigenvalues
        (Fin.ext (by dsimp [finCongr]; omega)))
    have hrange_iso : Set.range ((johnsonGraphJ n k).graphPower p).adjEigenvalues =
        Set.range ((johnsonGraphJ n k').graphPower p).adjEigenvalues := by
      rw [heig_eq, (finCongr hcard_eq).surjective.range_comp]
    have hsum0 : (∑ i ∈ Finset.Icc 1 p, (k'.choose i : ℝ) * ((n - k').choose i : ℝ)) =
        ∑ i ∈ Finset.Icc 1 p, (k.choose i : ℝ) * ((n - k).choose i : ℝ) := by
      rw [hnk']
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    have hfun_eq : ∀ j : ℕ,
        (∑ i ∈ Finset.Icc 1 p, eberleinPoly i (j : ℝ) n k') =
          ∑ i ∈ Finset.Icc 1 p, eberleinPoly i (j : ℝ) n k := fun j ↦
      Finset.sum_congr rfl fun i _ ↦ eberleinPoly_symm (j : ℝ) hn
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [h0_eq, hmax', hsum0]
    · rw [hrange_iso, hrange', hsum0, hmin_eq_k']
      congr 2
      ext θ
      simp only [hfun_eq]
    · rw [hlast_eq, hmin']
      simp only [hmin_eq_k', hfun_eq]
    · rwa [hlast_eq]

/-- **Lemma 4.2(i) (`\label{lemma:4.2}`, `2 * k ≤ n` Regime)**: When `2 * k ≤ n`,
`min k (n - k) = k`, so the literal `1 ≤ j ≤ k` eigenvalue indexing of `main.tex:573-576` holds
verbatim. -/
theorem johnson_power_spectrum_of_two_mul_le {n k p : ℕ} (hk : 1 ≤ k) (h2k : 2 * k ≤ n)
    (hp1 : 1 ≤ p) (hp_le : p ≤ k) :
    have hcard : 0 < Fintype.card {s : Finset (Fin n) // s.card = k} := by
      rw [card_johnsonVertex]
      exact Nat.choose_pos (by omega)
    ((johnsonGraphJ n k).graphPower p).adjEigenvalues ⟨0, hcard⟩ =
        ∑ i ∈ Finset.Icc 1 p, (k.choose i : ℝ) * ((n - k).choose i : ℝ) ∧
      Set.range ((johnsonGraphJ n k).graphPower p).adjEigenvalues =
        {∑ i ∈ Finset.Icc 1 p, (k.choose i : ℝ) * ((n - k).choose i : ℝ)} ∪
          ((fun j : ℕ ↦ ∑ i ∈ Finset.Icc 1 p, eberleinPoly i (j : ℝ) n k) '' Set.Icc 1 k) ∧
      ((johnsonGraphJ n k).graphPower p).adjEigenvalues
          ⟨Fintype.card {s : Finset (Fin n) // s.card = k} - 1,
            Nat.sub_lt hcard Nat.one_pos⟩ =
        (Finset.Icc 1 k).inf' (Finset.nonempty_Icc.mpr hk)
          (fun j ↦ ∑ i ∈ Finset.Icc 1 p, eberleinPoly i (j : ℝ) n k) ∧
      ((johnsonGraphJ n k).graphPower p).adjEigenvalues
          ⟨Fintype.card {s : Finset (Fin n) // s.card = k} - 1,
            Nat.sub_lt hcard Nat.one_pos⟩ < 0 :=
  johnson_power_spectrum_two_mul_le_aux hk h2k hp1 hp_le

/-- Non-vacuity witness confirming that `(n, k, p) = (3, 2, 1)` satisfies all standing hypotheses
`1 ≤ k`, `k ≤ n`, and `1 ≤ p ≤ diam(J(n, k)) = min k (n - k)` of Lemma 4.2(i) (`main.tex:573`). -/
theorem lemma_4_2_i_counterexample_hypotheses :
    1 ≤ (2 : ℕ) ∧ (2 : ℕ) ≤ 3 ∧ 1 ≤ (1 : ℕ) ∧ (1 : ℕ) ≤ min 2 (3 - 2) ∧
      (johnsonGraphJ 3 2).diam = 1 := by
  rw [diam_johnsonGraphJ (by omega) (by omega)]
  omega

/-- **Case-1 Counterexample to Unrepaired Index Range in Lemma 4.2(i) (`main.tex:573-576`)**:
at `(n, k, p) = (3, 2, 1)` (where `k < n < 2 * k`), `Set.range ((johnsonGraphJ 3 2).graphPower 1)
.adjEigenvalues = {2, -1}`, whereas the `j = 2` (`j = k`) Eberlein evaluation equals `-2`, so
indexing over `1 ≤ j ≤ k` rather than `1 ≤ j ≤ min k (n - k)` includes the spurious value `-2`. -/
theorem lemma_4_2_i_counterexample_three_two_one :
    Set.range ((johnsonGraphJ 3 2).graphPower 1).adjEigenvalues = {2, -1} ∧
      (∑ i ∈ Finset.Icc 1 1, eberleinPoly i ((2 : ℕ) : ℝ) 3 2) = -2 ∧
      Set.range ((johnsonGraphJ 3 2).graphPower 1).adjEigenvalues ≠
        {∑ i ∈ Finset.Icc 1 1, ((2 : ℕ).choose i : ℝ) * (((3 - 2 : ℕ)).choose i : ℝ)} ∪
          ((fun j : ℕ ↦ ∑ i ∈ Finset.Icc 1 1, eberleinPoly i (j : ℝ) 3 2) '' Set.Icc 1 2) := by
  obtain ⟨-, hrange, -, -⟩ := johnson_power_spectrum (n := 3) (k := 2) (p := 1)
    (by omega) (by omega) (by omega) (by omega)
  have hIcc11 : Set.Icc (1 : ℕ) (min 2 (3 - 2)) = {1} := by
    ext j
    simp only [Set.mem_Icc, Set.mem_singleton_iff]
    omega
  have he1 : (∑ i ∈ Finset.Icc 1 1, eberleinPoly i ((1 : ℕ) : ℝ) 3 2) = -1 := by
    rw [Finset.Icc_self, Finset.sum_singleton, eberleinPoly_one]
    norm_num
  have he2 : (∑ i ∈ Finset.Icc 1 1, eberleinPoly i ((2 : ℕ) : ℝ) 3 2) = -2 := by
    rw [Finset.Icc_self, Finset.sum_singleton, eberleinPoly_one]
    norm_num
  have h0 : (∑ i ∈ Finset.Icc 1 1, ((2 : ℕ).choose i : ℝ) * (((3 - 2 : ℕ)).choose i : ℝ)) = 2 := by
    rw [Finset.Icc_self, Finset.sum_singleton]
    norm_num
  have hspec : Set.range ((johnsonGraphJ 3 2).graphPower 1).adjEigenvalues = {2, -1} := by
    rw [hrange, h0, hIcc11, Set.image_singleton, he1]
    ext x
    simp [or_comm]
  refine ⟨hspec, he2, ?_⟩
  rw [hspec]
  intro heq
  have hmem : (-2 : ℝ) ∈ ({2, -1} : Set ℝ) := by
    rw [heq]
    exact Or.inr ⟨2, ⟨by omega, by omega⟩, he2⟩
  norm_num at hmem

/-- **Remark 4.3**: At `p = 1`, the adjacency eigenvalues of
`johnsonGraphJ n k` (`1 ≤ k ≤ n`) are `(k - j)(n - k - j) - j` for `0 ≤ j ≤ min k (n - k)`. -/
theorem johnsonGraphJ_spectrum_one {n k : ℕ} (hk : 1 ≤ k) (hn : k ≤ n) :
    Set.range (johnsonGraphJ n k).adjEigenvalues =
      (fun j : ℕ ↦ ((k : ℝ) - (j : ℝ)) * ((n : ℝ) - (k : ℝ) - (j : ℝ)) - (j : ℝ)) ''
        Set.Icc 0 (min k (n - k)) := by
  by_cases hkn : k = n
  · subst hkn
    have hcard1 : Fintype.card {s : Finset (Fin k) // s.card = k} = 1 := by
      rw [card_johnsonVertex, Nat.choose_self]
    have htr : ((johnsonGraphJ k k).adjEigenvalues ⟨0, by omega⟩) = 0 := by
      have hsum := (johnsonGraphJ k k).sum_adjEigenvalues_eq_zero
      have huniv : (Finset.univ : Finset (Fin (Fintype.card {s : Finset (Fin k) // s.card = k}))) =
          {⟨0, by omega⟩} := by
        ext idx
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact Fin.ext (by have := idx.isLt; omega)
      rwa [huniv, Finset.sum_singleton] at hsum
    ext θ
    simp only [Nat.sub_self, min_zero, Set.Icc_self, Set.image_singleton, Nat.cast_zero, sub_zero,
      Set.mem_singleton_iff, Set.mem_range]
    refine ⟨?_, fun hθ ↦ ⟨⟨0, by omega⟩, by rw [htr, hθ]; ring⟩⟩
    rintro ⟨idx, rfl⟩
    have hidx : idx = ⟨0, by omega⟩ := Fin.ext (by have := idx.isLt; omega)
    rw [hidx, htr]
    ring
  · have hmin1 : 1 ≤ min k (n - k) := by omega
    obtain ⟨-, hrange1, -, -⟩ := johnson_power_spectrum hk hn le_rfl hmin1
    let hp1_iso : (johnsonGraphJ n k).graphPower 1 ≃g johnsonGraphJ n k :=
      { toEquiv := Equiv.refl _
        map_rel_iff' := by simp [graphPower_one] }
    have hrange_eq : Set.range (johnsonGraphJ n k).adjEigenvalues =
        Set.range ((johnsonGraphJ n k).graphPower 1).adjEigenvalues := by
      rw [hp1_iso.symm.adjEigenvalues_eq, (finCongr _).surjective.range_comp]
    rw [hrange_eq, hrange1]
    ext θ
    simp only [Finset.Icc_self, Finset.sum_singleton, Nat.choose_one_right, eberleinPoly_one,
      Set.mem_union, Set.mem_singleton_iff, Set.mem_image, Set.mem_Icc]
    have hnk : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hn
    refine ⟨?_, ?_⟩
    · rintro (rfl | ⟨j, ⟨hj1, hjm⟩, rfl⟩)
      · refine ⟨0, ⟨Nat.zero_le 0, by omega⟩, ?_⟩
        rw [hnk]
        simp
      · exact ⟨j, ⟨by omega, hjm⟩, rfl⟩
    · rintro ⟨j, ⟨_, hjm⟩, rfl⟩
      by_cases hj0 : j = 0
      · subst hj0
        left
        rw [hnk]
        simp
      · exact Or.inr ⟨j, ⟨by omega, hjm⟩, rfl⟩

/-- **Lemma 4.2(ii)**: For all `1 ≤ k`, `2 * k < n`, and
`1 ≤ p ≤ diam(K(n, k)) = ⌈(k - 1)/(n - 2k)⌉₊ + 1`:
(1) the maximum eigenvalue of `((kneserGraphK n k).graphPower p).adjMatrix ℝ` equals
    `∑ i ∈ kneserPreimage n k p, (k.choose i : ℝ) * ((n - k).choose i : ℝ)`;
(2) `Set.range ((kneserGraphK n k).graphPower p).adjEigenvalues` equals the union of the maximum
    eigenvalue and `{∑ i ∈ kneserPreimage n k p, eberleinPoly i (j : ℝ) n k | 1 ≤ j ≤ k}`;
(3) the minimum eigenvalue equals the minimum over `1 ≤ j ≤ k` and is strictly negative. -/
theorem kneser_power_spectrum {n k p : ℕ} (hk : 1 ≤ k) (hn : 2 * k < n) (hp1 : 1 ≤ p)
    (_hp_le : p ≤ ⌈((k - 1 : ℝ) / (n - 2 * k : ℝ))⌉₊ + 1) :
    have hcard : 0 < Fintype.card {s : Finset (Fin n) // s.card = k} := by
      rw [card_johnsonVertex]
      exact Nat.choose_pos (by omega)
    ((kneserGraphK n k).graphPower p).adjEigenvalues ⟨0, hcard⟩ =
        ∑ i ∈ kneserPreimage n k p, (k.choose i : ℝ) * ((n - k).choose i : ℝ) ∧
      Set.range ((kneserGraphK n k).graphPower p).adjEigenvalues =
        {∑ i ∈ kneserPreimage n k p, (k.choose i : ℝ) * ((n - k).choose i : ℝ)} ∪
          ((fun j : ℕ ↦ ∑ i ∈ kneserPreimage n k p, eberleinPoly i (j : ℝ) n k) '' Set.Icc 1 k) ∧
      ((kneserGraphK n k).graphPower p).adjEigenvalues
          ⟨Fintype.card {s : Finset (Fin n) // s.card = k} - 1,
            Nat.sub_lt hcard Nat.one_pos⟩ =
        (Finset.Icc 1 k).inf' (Finset.nonempty_Icc.mpr hk)
          (fun j ↦ ∑ i ∈ kneserPreimage n k p, eberleinPoly i (j : ℝ) n k) ∧
      ((kneserGraphK n k).graphPower p).adjEigenvalues
          ⟨Fintype.card {s : Finset (Fin n) // s.card = k} - 1,
            Nat.sub_lt hcard Nat.one_pos⟩ < 0 := by
  have h2k : 2 * k ≤ n := by omega
  have hkn : k ≤ n := by omega
  have hcard : 0 < Fintype.card {s : Finset (Fin n) // s.card = k} := by
    rw [card_johnsonVertex]
    exact Nat.choose_pos hkn
  have : Nonempty {s : Finset (Fin n) // s.card = k} := Fintype.card_pos_iff.mp hcard
  let G := (kneserGraphK n k).graphPower p
  have hG_ne_bot : G ≠ ⊥ := kneserGraphK_graphPower_ne_bot hk hn hp1
  have heig_space : ∀ j ≤ k, ∀ v ∈ johnsonEigenspace n k j,
      (G.adjMatrix ℝ) *ᵥ v = kneserPowerEigenvalue n k p j • v := by
    intro j hjk v hv
    dsimp only [G]
    rw [adjMatrix_kneserGraphK_graphPower hk hn]
    ext A
    rw [Matrix.sum_mulVec, Finset.sum_apply]
    simp only [johnsonBasisMatrix_mulVec_eigenspace hjk h2k _ hv, Pi.smul_apply, smul_eq_mul,
      ← Finset.sum_mul]
    congr 1
    dsimp only [kneserPowerEigenvalue]
    refine Finset.sum_bij (fun i _ ↦ i.val)
      (fun i hi ↦ (Finset.mem_filter.mp hi).2)
      (fun i₁ _ i₂ _ h ↦ Fin.ext h)
      (fun m hm ↦ by
        have hm' := kneserPreimage_eq_filter_Icc hn ▸ hm
        have hmk : m ≤ k := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm').1).2
        exact ⟨⟨m, Nat.lt_succ_of_le hmk⟩, by simp [hm], rfl⟩)
      (fun _ _ ↦ rfl)
  have hrange : Set.range G.adjEigenvalues =
      (kneserPowerEigenvalue n k p) '' (Finset.range (k + 1) : Set ℕ) := by
    refine range_adjEigenvalues_eq_of_eigenvectors_and_aeval G (Finset.range (k + 1))
      (kneserPowerEigenvalue n k p) ?_ ?_
    · intro j hj
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      obtain ⟨v, hv_mem, hv_ne⟩ :=
        exists_ne_zero_mem_johnsonEigenspace (n := n) hjk (by omega)
      exact ⟨v, hv_ne, heig_space j hjk v hv_mem⟩
    · let P : Polynomial ℝ :=
        ∏ j ∈ Finset.range (k + 1),
          (Polynomial.X - Polynomial.C (kneserPowerEigenvalue n k p j))
      have hann_sub : ∀ j ∈ Finset.range (k + 1), ∀ v ∈ johnsonEigenspace n k j,
          (Polynomial.aeval (G.adjMatrix ℝ) P) *ᵥ v = 0 := by
        intro j hj v hv
        have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hev := aeval_mulVec_of_mulVec_eq_smul (G.adjMatrix ℝ) (heig_space j hjk v hv) P
        have hp0 : P.eval (kneserPowerEigenvalue n k p j) = 0 := by
          dsimp only [P]
          rw [Polynomial.eval_prod]
          exact Finset.prod_eq_zero hj (by simp)
        rw [hev, hp0, zero_smul]
      let K_ann : Submodule ℝ ({s : Finset (Fin n) // s.card = k} → ℝ) :=
        LinearMap.ker (Polynomial.aeval (G.adjMatrix ℝ) P).mulVecLin
      have htop_le : (⊤ : Submodule ℝ ({s : Finset (Fin n) // s.card = k} → ℝ)) ≤ K_ann := by
        rw [← iSup_johnsonEigenspace_eq_top n k, iSup_le_iff]
        intro j
        rw [iSup_le_iff]
        intro hj v hv
        exact LinearMap.mem_ker.mpr (hann_sub j hj v hv)
      ext A B
      have hmemB : (Pi.single B (1 : ℝ) : {s : Finset (Fin n) // s.card = k} → ℝ) ∈ K_ann :=
        htop_le trivial
      have hcol := congr_fun (LinearMap.mem_ker.mp hmemB) A
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single_one] using hcol
  have hlam0_eq : kneserPowerEigenvalue n k p 0 =
      ∑ i ∈ kneserPreimage n k p, (k.choose i : ℝ) * ((n - k).choose i : ℝ) := by
    dsimp only [kneserPowerEigenvalue]
    exact Finset.sum_congr rfl fun i _ ↦ by simpa using eberleinPoly_at_zero (i := i) hkn
  have hrange_split : Set.range G.adjEigenvalues =
      {∑ i ∈ kneserPreimage n k p, (k.choose i : ℝ) * ((n - k).choose i : ℝ)} ∪
        ((fun j : ℕ ↦ ∑ i ∈ kneserPreimage n k p, eberleinPoly i (j : ℝ) n k) '' Set.Icc 1 k) := by
    rw [hrange]
    ext θ
    simp only [Finset.coe_range, Set.mem_image, Set.mem_Iio, Set.mem_union,
      Set.mem_singleton_iff, Set.mem_Icc]
    refine ⟨?_, ?_⟩
    · rintro ⟨j, hj, rfl⟩
      by_cases hj0 : j = 0
      · subst hj0
        exact Or.inl hlam0_eq
      · exact Or.inr ⟨j, ⟨Nat.one_le_iff_ne_zero.mpr hj0, Nat.lt_succ_iff.mp hj⟩, rfl⟩
    · rintro (rfl | ⟨j, ⟨hj1, hjk⟩, rfl⟩)
      · exact ⟨0, Nat.succ_pos k, hlam0_eq⟩
      · exact ⟨j, Nat.lt_succ_of_le hjk, rfl⟩
  have hrow : ∀ A : {s : Finset (Fin n) // s.card = k},
      ∑ B : {s : Finset (Fin n) // s.card = k}, G.adjMatrix ℝ A B =
        ∑ i ∈ kneserPreimage n k p, (k.choose i : ℝ) * ((n - k).choose i : ℝ) := by
    intro A
    have h1 := congr_fun
      (heig_space 0 (Nat.zero_le k) _ (mem_johnsonEigenspace_zero_const_one n k)) A
    rw [hlam0_eq] at h1
    simp only [Matrix.mulVec, dotProduct, mul_one, Pi.smul_apply, smul_eq_mul] at h1
    exact h1
  have hmax_eq : maxAdjEigenvalue G =
      ∑ i ∈ kneserPreimage n k p, (k.choose i : ℝ) * ((n - k).choose i : ℝ) :=
    maxAdjEigenvalue_eq_of_regular_row_sum G hrow
  have hmin_neg : minAdjEigenvalue G < 0 :=
    (minAdjEigenvalue_lt_zero_and_pos_maxAdjEigenvalue hG_ne_bot).1
  have hlam0_pos : 0 < ∑ i ∈ kneserPreimage n k p, (k.choose i : ℝ) * ((n - k).choose i : ℝ) := by
    rw [← hmax_eq]
    exact (minAdjEigenvalue_lt_zero_and_pos_maxAdjEigenvalue hG_ne_bot).2
  have hmin_eq : minAdjEigenvalue G =
      (Finset.Icc 1 k).inf' (Finset.nonempty_Icc.mpr hk)
        (fun j ↦ ∑ i ∈ kneserPreimage n k p, eberleinPoly i (j : ℝ) n k) := by
    refine le_antisymm ?_ ?_
    · rw [Finset.le_inf'_iff]
      intro j hj
      have hmem : (∑ i ∈ kneserPreimage n k p, eberleinPoly i (j : ℝ) n k) ∈
          Set.range G.adjEigenvalues := by
        rw [hrange_split]
        exact Or.inr ⟨j, Finset.coe_Icc 1 k ▸ Finset.mem_coe.mpr hj, rfl⟩
      obtain ⟨idx, hidx⟩ := hmem
      exact hidx ▸ minAdjEigenvalue_le_adjEigenvalues G idx
    · have hmem : minAdjEigenvalue G ∈ Set.range G.adjEigenvalues := minAdjEigenvalue_mem_range G
      rw [hrange_split] at hmem
      rcases hmem with h0 | ⟨j, hj, hj_eq⟩
      · rw [Set.mem_singleton_iff] at h0
        linarith
      · rw [← hj_eq]
        exact Finset.inf'_le _ (Finset.mem_Icc.mpr hj)
  exact ⟨hmax_eq, hrange_split, hmin_eq, hmin_neg⟩

/-- **Sharp Hoffman Chromatic Bound for Johnson Graph Powers (`\label{thm:4.5}`(i), Sharp Form)**:
for all `1 ≤ k`, `k ≤ n`, and `1 ≤ p ≤ min k (n - k)`, minimizing over `1 ≤ j ≤ min k (n - k)`
gives the exact Hoffman bound on $\chi(J(n, k)^p)$. -/
theorem johnson_power_hoffman_bound_sharp {n k p : ℕ} (hk : 1 ≤ k) (hn : k ≤ n) (hp1 : 1 ≤ p)
    (hp_le : p ≤ min k (n - k)) :
    1 + (∑ i ∈ Finset.Icc 1 p, (k.choose i : ℝ) * ((n - k).choose i : ℝ)) /
        (-(Finset.Icc 1 (min k (n - k))).inf' (Finset.nonempty_Icc.mpr (hp1.trans hp_le))
          (fun j ↦ ∑ i ∈ Finset.Icc 1 p, eberleinPoly i (j : ℝ) n k)) ≤
      (((johnsonGraphJ n k).graphPower p).chromaticNumber.toNat : ℝ) := by
  have hcard : 0 < Fintype.card {s : Finset (Fin n) // s.card = k} := by
    rw [card_johnsonVertex]
    exact Nat.choose_pos hn
  have : Nonempty {s : Finset (Fin n) // s.card = k} := Fintype.card_pos_iff.mp hcard
  have hG_ne_bot : (johnsonGraphJ n k).graphPower p ≠ ⊥ :=
    johnsonGraphJ_graphPower_ne_bot hk hp1 hp_le
  obtain ⟨hmax, -, hmin, -⟩ := johnson_power_spectrum hk hn hp1 hp_le
  have hhoff := (hoffman_chromatic_bound hG_ne_bot).1
  rw [maxAdjEigenvalue_def, minAdjEigenvalue_def] at hhoff
  rwa [hmax, hmin] at hhoff

/-- **Theorem 4.5(i) (`\label{thm:4.5}`(i), Unconditional Literal Form)**: For all `1 ≤ k`,
`k ≤ n`, and `1 ≤ p ≤ min k (n - k)`, the paper's closed-form formula minimizing over `1 ≤ j ≤ k`
is a valid lower bound on $\chi(J(n, k)^p)$. -/
theorem johnson_power_hoffman_bound {n k p : ℕ} (hk : 1 ≤ k) (hn : k ≤ n) (hp1 : 1 ≤ p)
    (hp_le : p ≤ min k (n - k)) :
    1 + (∑ i ∈ Finset.Icc 1 p, (k.choose i : ℝ) * ((n - k).choose i : ℝ)) /
        (-(Finset.Icc 1 k).inf' (Finset.nonempty_Icc.mpr hk)
          (fun j ↦ ∑ i ∈ Finset.Icc 1 p, eberleinPoly i (j : ℝ) n k)) ≤
      (((johnsonGraphJ n k).graphPower p).chromaticNumber.toNat : ℝ) := by
  have hsharp := johnson_power_hoffman_bound_sharp hk hn hp1 hp_le
  obtain ⟨_, -, hmin, hneg⟩ := johnson_power_spectrum hk hn hp1 hp_le
  have hnum_nonneg : 0 ≤ ∑ i ∈ Finset.Icc 1 p, (k.choose i : ℝ) * ((n - k).choose i : ℝ) :=
    Finset.sum_nonneg fun i _ ↦ by positivity
  let f := fun j : ℕ ↦ ∑ i ∈ Finset.Icc 1 p, eberleinPoly i (j : ℝ) n k
  have hm_sharp_neg : (Finset.Icc 1 (min k (n - k))).inf'
      (Finset.nonempty_Icc.mpr (hp1.trans hp_le)) f < 0 := hmin ▸ hneg
  have hinf_le : (Finset.Icc 1 k).inf' (Finset.nonempty_Icc.mpr hk) f ≤
      (Finset.Icc 1 (min k (n - k))).inf' (Finset.nonempty_Icc.mpr (hp1.trans hp_le)) f := by
    rw [Finset.le_inf'_iff]
    intro j hj
    exact Finset.inf'_le f (Finset.Icc_subset_Icc_right (min_le_left k (n - k)) hj)
  have hdiv : (∑ i ∈ Finset.Icc 1 p, (k.choose i : ℝ) * ((n - k).choose i : ℝ)) /
        (-(Finset.Icc 1 k).inf' (Finset.nonempty_Icc.mpr hk) f) ≤
      (∑ i ∈ Finset.Icc 1 p, (k.choose i : ℝ) * ((n - k).choose i : ℝ)) /
        (-(Finset.Icc 1 (min k (n - k))).inf' (Finset.nonempty_Icc.mpr (hp1.trans hp_le)) f) :=
    div_le_div_of_nonneg_left hnum_nonneg (by linarith) (by linarith)
  linarith

/-- **Theorem 4.5(ii) (`\label{thm:4.5}`(ii))**: Closed-form Hoffman chromatic lower bound for the
Kneser graph power $K(n, k)^p$ (`1 ≤ k`, `2 * k < n`, `1 ≤ p ≤ diam(K(n, k))`). -/
theorem kneser_power_hoffman_bound {n k p : ℕ} (hk : 1 ≤ k) (hn : 2 * k < n) (hp1 : 1 ≤ p)
    (hp_le : p ≤ ⌈((k - 1 : ℝ) / (n - 2 * k : ℝ))⌉₊ + 1) :
    1 + (∑ i ∈ kneserPreimage n k p, (k.choose i : ℝ) * ((n - k).choose i : ℝ)) /
        (-(Finset.Icc 1 k).inf' (Finset.nonempty_Icc.mpr hk)
          (fun j ↦ ∑ i ∈ kneserPreimage n k p, eberleinPoly i (j : ℝ) n k)) ≤
      (((kneserGraphK n k).graphPower p).chromaticNumber.toNat : ℝ) := by
  have hcard : 0 < Fintype.card {s : Finset (Fin n) // s.card = k} := by
    rw [card_johnsonVertex]
    exact Nat.choose_pos (by omega)
  have : Nonempty {s : Finset (Fin n) // s.card = k} := Fintype.card_pos_iff.mp hcard
  have hG_ne_bot : (kneserGraphK n k).graphPower p ≠ ⊥ :=
    kneserGraphK_graphPower_ne_bot hk hn hp1
  obtain ⟨hmax, -, hmin, -⟩ := kneser_power_spectrum hk hn hp1 hp_le
  have hhoff := (hoffman_chromatic_bound hG_ne_bot).1
  rw [maxAdjEigenvalue_def, minAdjEigenvalue_def] at hhoff
  rwa [hmax, hmin] at hhoff

end Papers.arxiv_2601_01962

end

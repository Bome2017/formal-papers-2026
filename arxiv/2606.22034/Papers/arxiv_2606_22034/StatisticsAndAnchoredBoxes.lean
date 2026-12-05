module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faruk Alpay, Levent Sarioglu, "Auditing
   Combinatorial Randomness from Finite Transcripts", arXiv:2606.22034 (v1),
   https://arxiv.org/abs/2606.22034v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_22034.NullMoments
public import Papers.arxiv_2606_22034.StructuredWitnessAndCalibration
public import PaperLib.Combinatorics.MatrixTree.ConeGraph
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Data.Finset.Sort

/-!
# Anchored-Box Dynamic Programming and Section 4 Audit Statistics

This module formalizes the Section 4 exact-null anchored-box dynamic programming recursion
$C(r, a)$ and all five Section 4 transcript audit statistic families from Faruk Alpay and
Levent Sarioglu, *"Auditing Combinatorial Randomness from Finite Transcripts"*
(`arXiv:2606.22034v1`), including the Theorem 2 level-$\alpha$ bridge for anchored-box witnesses
and genuine Euclidean MST / $H_0$ total persistence on `EuclideanSpace ℝ (Fin d)` via
`SimpleGraph.SpanningTree`, under standard Lean axioms.

## Main declarations

* `sortedDraw`, `anchoredBoxNullProb`, `anchoredBoxDPSuffix`, `anchoredBoxDP`,
  `anchoredBoxDP_base`, `anchoredBoxDP_step`, `anchoredBoxDP_zero_eq_card`,
  `anchoredBoxNullProb_eq_dp_div_choose`: Section 4 exact-null sorted simplex representation and
  dynamic programming recursion $q_t = C(0, 0) / \binom{m}{k}$.
* `marginalTranscriptCount`, `sum_marginalTranscriptCount`, `marginalChiSquare`,
  `marginalChiSquare_nonneg`: Statistic 1 (marginal chi-square).
* `pairZScore`, `pairMaxZ`, `pairMaxZ_nonneg`, `pairZScore_le_pairMaxZ`: Statistic 2 (pair
  max-$z$).
* `serialOverlapZ`, `serialOverlapZ_nonneg`: Statistic 3 (serial overlap-$z$).
* `anchoredBoxWitness`, `anchoredBoxWitness_mem_Icc`, `integral_anchoredBoxWitness_uniformDrawLaw`,
  `anchoredBoxDiscrepancy`, `anchoredBoxDiscrepancy_eq_structuredWitnessDiscrepancy`,
  `isLevelAuditor_anchoredBox`: Statistic 4 (anchored-box discrepancy) and Theorem 2 bridge.
* `centeredIncidenceVec`, `integral_centeredIncidenceVec_of_hasUniformSingleMarginals`,
  `projectedDrawPoint`, `projectedDrawPoint_apply`,
  `integral_projectedDrawPoint_coord_of_hasUniformSingleMarginals`, `spanningTreeEuclideanWeight`,
  `euclideanMSTWeight`, `euclideanMSTWeight_nonneg`,
  `euclideanMSTWeight_le_spanningTreeEuclideanWeight`, `exists_spanningTree_eq_euclideanMSTWeight`,
  `euclideanMSTWeight_eq_zero_of_const`, `h0TotalPersistence`, `h0TotalPersistence_nonneg`,
  `h0TotalPersistence_eq_zero_of_const`, `h0TotalPersistence_finTwo`: Statistic 5 (Euclidean MST /
  $H_0$ total persistence on `EuclideanSpace ℝ (Fin d)`).

## Source correspondence

* `main.tex` (`arXiv:2606.22034v1`):
  * Section 2 (lines 142–143) and Section 4, *Statistics* (lines 319–333): five audit statistic
    families and $H_0$ / Euclidean MST total persistence.
  * Section 4, *Exact null* (lines 304–318): `sortedDraw`, `anchoredBoxNullProb`, `anchoredBoxDP`,
    `anchoredBoxDP_base`, `anchoredBoxDP_step`, `anchoredBoxDP_zero_eq_card`,
    `anchoredBoxNullProb_eq_dp_div_choose`.
* Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2606_22034

open Finset MeasureTheory ProbabilityTheory Real

/-! ### 1. Section 4 Exact null and anchored-box dynamic programming $C(r, a)$ -/

/-- The $j$-th sorted zero-indexed label $Y_{(j)}(S) \in \mathrm{Fin}\, m$ of a draw
$S \in \Omega_{m,k}$. -/
def sortedDraw {m k : ℕ} (S : DrawSpace m k) (j : Fin k) : Fin m :=
  S.1.orderEmbOfFin S.2 j

theorem sortedDraw_def {m k : ℕ} (S : DrawSpace m k) (j : Fin k) :
    sortedDraw S j = S.1.orderEmbOfFin S.2 j := by rfl

/-- Exact null probability
$q_t = \binom{m}{k}^{-1} \#\{S \in \Omega_{m,k} : Y_{(j)}(S) \le t_j \;\forall j\}$
of an anchored threshold box $t : \mathbb{N} \to \mathbb{N}$. -/
noncomputable def anchoredBoxNullProb (m k : ℕ) (t : ℕ → ℕ) : ℝ :=
  (Nat.choose m k : ℝ)⁻¹ *
    ((Finset.univ.filter
      (fun S : DrawSpace m k ↦ ∀ j : Fin k, (sortedDraw S j).val ≤ t j.val)).card : ℝ)

theorem anchoredBoxNullProb_def (m k : ℕ) (t : ℕ → ℕ) :
    anchoredBoxNullProb m k t = (Nat.choose m k : ℝ)⁻¹ *
      ((Finset.univ.filter
        (fun S : DrawSpace m k ↦ ∀ j : Fin k, (sortedDraw S j).val ≤ t j.val)).card : ℝ) := by rfl

/-- Dynamic programming suffix recursion for anchored-box counts (indexed by suffix length
$d = k - r$). -/
def anchoredBoxDPSuffix (m k : ℕ) (t : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | d + 1, a =>
    let r := k - (d + 1)
    ∑ v ∈ Finset.Icc a (min (t r) (m - (d + 1))), anchoredBoxDPSuffix m k t d (v + 1)

/-- The Section 4 dynamic programming table $C(r, a)$ for exact anchored-box counts. -/
def anchoredBoxDP (m k : ℕ) (t : ℕ → ℕ) (r a : ℕ) : ℕ :=
  anchoredBoxDPSuffix m k t (k - r) a

theorem anchoredBoxDP_def (m k : ℕ) (t : ℕ → ℕ) (r a : ℕ) :
    anchoredBoxDP m k t r a = anchoredBoxDPSuffix m k t (k - r) a := by rfl

/-- Base case $C(k, a) = 1$ of the anchored-box dynamic program. -/
@[simp, grind =]
theorem anchoredBoxDP_base (m k a : ℕ) (t : ℕ → ℕ) :
    anchoredBoxDP m k t k a = 1 := by
  simp [anchoredBoxDP_def, anchoredBoxDPSuffix]

/-- Recursive step
$C(r, a) = \sum_{v = a}^{\min(t_r, m - k + r)} C(r + 1, v + 1)$ for $r < k \le m$. -/
theorem anchoredBoxDP_step {m k r : ℕ} (hkm : k ≤ m) (hr : r < k) (t : ℕ → ℕ) (a : ℕ) :
    anchoredBoxDP m k t r a =
      ∑ v ∈ Finset.Icc a (min (t r) (m - k + r)), anchoredBoxDP m k t (r + 1) (v + 1) := by
  rw [anchoredBoxDP_def]
  obtain ⟨d, hd⟩ : ∃ d, k - r = d + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  have hdr : k - (r + 1) = d := by omega
  have hr_eq : k - (d + 1) = r := by omega
  have hm_eq : m - (d + 1) = m - k + r := by omega
  simp_rw [anchoredBoxDP_def, hdr]
  rw [hd, anchoredBoxDPSuffix]
  simp only [hr_eq, hm_eq]

private def validSuffixes (m k : ℕ) (t : ℕ → ℕ) (d a : ℕ) : Finset (Finset (Fin m)) :=
  ((Finset.univ : Finset (Fin m)).powersetCard d).filter fun A ↦
    (∀ x ∈ A, a ≤ x.val) ∧
    ∀ (hA : A.card = d) (j : Fin d), (A.orderEmbOfFin hA j).val ≤ t (k - d + j.val)

private theorem orderEmbOfFin_congr {m d : ℕ} {A₁ A₂ : Finset (Fin m)} (h : A₁ = A₂)
    (h₁ : A₁.card = d) (h₂ : A₂.card = d) (j : Fin d) :
    A₁.orderEmbOfFin h₁ j = A₂.orderEmbOfFin h₂ j := by
  subst h; rfl

private theorem orderEmbOfFin_insert {m d : ℕ} {B : Finset (Fin m)} (hB : B.card = d)
    {v₀ : Fin m} (hv₀ : ∀ x ∈ B, v₀ < x) (hA : (insert v₀ B).card = d + 1) :
    ⇑((insert v₀ B).orderEmbOfFin hA) = Fin.cons v₀ ⇑(B.orderEmbOfFin hB) := by
  symm
  refine Finset.orderEmbOfFin_unique hA ?_ ?_
  · intro i
    refine Fin.cases (by simp) (fun j ↦ by simp [Finset.orderEmbOfFin_mem]) i
  · intro i₁
    refine Fin.cases ?_ ?_ i₁
    · intro i₂
      refine Fin.cases (fun h ↦ absurd h (lt_irrefl _))
        (fun j₂ _ ↦ by simpa using hv₀ _ (Finset.orderEmbOfFin_mem B hB j₂)) i₂
    · intro j₁ i₂
      refine Fin.cases (fun h ↦ absurd h (Nat.not_lt_zero _))
        (fun j₂ hlt ↦ by
          simpa using (B.orderEmbOfFin hB).strictMono (Fin.succ_lt_succ_iff.mp hlt)) i₂

private theorem anchoredBoxDPSuffix_eq_card_validSuffixes {m k : ℕ} (hkm : k ≤ m) (t : ℕ → ℕ) :
    ∀ d ≤ k, ∀ a : ℕ, anchoredBoxDPSuffix m k t d a = (validSuffixes m k t d a).card
  | 0, _, a => by
    have hvalid : validSuffixes m k t 0 a = {∅} := by
      ext A
      simp only [validSuffixes, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
        true_and, Finset.card_eq_zero, Finset.mem_singleton]
      exact ⟨fun h ↦ h.1, fun h ↦ by subst h; exact ⟨rfl, by simp, fun _ j ↦ Fin.elim0 j⟩⟩
    rw [hvalid, Finset.card_singleton, anchoredBoxDPSuffix]
  | d + 1, hd, a => by
    rw [anchoredBoxDPSuffix]
    simp_rw [anchoredBoxDPSuffix_eq_card_validSuffixes hkm t d (by omega)]
    let r := k - (d + 1)
    let I := Finset.Icc a (min (t r) (m - (d + 1)))
    rw [← Finset.card_sigma]
    symm
    refine Finset.card_bij
      (fun A hA ↦
        have hcard : A.card = d + 1 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA).1).2
        let v₀ := A.orderEmbOfFin hcard ⟨0, Nat.zero_lt_succ d⟩
        ⟨v₀.val, A.erase v₀⟩) ?_ ?_ ?_
    · intro A hA
      rcases Finset.mem_filter.mp hA with ⟨hApow, hAmin, hAt⟩
      have hcard : A.card = d + 1 := (Finset.mem_powersetCard.mp hApow).2
      let v₀ := A.orderEmbOfFin hcard ⟨0, Nat.zero_lt_succ d⟩
      have hv₀_mem : v₀ ∈ A := Finset.orderEmbOfFin_mem A hcard ⟨0, Nat.zero_lt_succ d⟩
      let B := A.erase v₀
      have hBcard : B.card = d := by
        rw [Finset.card_erase_of_mem hv₀_mem, hcard, Nat.add_sub_cancel]
      have hv₀_lt : ∀ x ∈ B, v₀ < x := fun x hx ↦ by
        rcases Finset.mem_erase.mp hx with ⟨hxne, hxA⟩
        have hmin : v₀ = A.min' ⟨v₀, hv₀_mem⟩ :=
          Finset.orderEmbOfFin_zero hcard (Nat.zero_lt_succ d)
        exact lt_of_le_of_ne (hmin ▸ Finset.min'_le A x hxA) hxne.symm
      have hBmin : ∀ x ∈ B, v₀.val + 1 ≤ x.val := fun x hx ↦ hv₀_lt x hx
      have hv₀_ub : v₀.val ≤ m - (d + 1) := by
        have hsub : B.map ⟨Fin.val, Fin.val_injective⟩ ⊆ Finset.Ico (v₀.val + 1) m := by
          intro y hy; rcases Finset.mem_map.mp hy with ⟨x, hxB, rfl⟩
          exact Finset.mem_Ico.mpr ⟨hBmin x hxB, x.isLt⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_map, hBcard, Nat.card_Ico] at hle; omega
      have hv₀_t : v₀.val ≤ t r := by simpa [v₀, r] using hAt hcard ⟨0, Nat.zero_lt_succ d⟩
      have hv₀_I : v₀.val ∈ I := Finset.mem_Icc.mpr ⟨hAmin v₀ hv₀_mem, le_min hv₀_t hv₀_ub⟩
      have hins : insert v₀ B = A := Finset.insert_erase hv₀_mem
      have hA' : (insert v₀ B).card = d + 1 := hins.symm ▸ hcard
      have hcons := orderEmbOfFin_insert hBcard hv₀_lt hA'
      refine Finset.mem_sigma.mpr ⟨hv₀_I, Finset.mem_filter.mpr ⟨
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ B, hBcard⟩, hBmin, ?_⟩⟩
      intro hBcard' j
      have heq_emb : B.orderEmbOfFin hBcard' j = A.orderEmbOfFin hcard j.succ := by
        have h1 : B.orderEmbOfFin hBcard' j =
            (Fin.cons v₀ ⇑(B.orderEmbOfFin hBcard) : Fin (d + 1) → Fin m) j.succ := by simp
        rw [h1, ← hcons]; exact orderEmbOfFin_congr hins hA' hcard j.succ
      rw [heq_emb, show k - d + j.val = k - (d + 1) + j.succ.val by simp [Fin.val_succ]; omega]
      exact hAt hcard j.succ
    · intro A₁ hA₁ A₂ hA₂ hpair
      rw [Sigma.mk.inj_iff] at hpair; rcases hpair with ⟨hv, hErase⟩
      let hcard₁ : A₁.card = d + 1 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA₁).1).2
      let hcard₂ : A₂.card = d + 1 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA₂).1).2
      let v₁ := A₁.orderEmbOfFin hcard₁ ⟨0, Nat.zero_lt_succ d⟩
      let v₂ := A₂.orderEmbOfFin hcard₂ ⟨0, Nat.zero_lt_succ d⟩
      have heqB : A₁.erase v₁ = A₂.erase v₂ := eq_of_heq hErase
      have hv_fin : v₁ = v₂ := Fin.ext hv
      have hins₁ := Finset.insert_erase (Finset.orderEmbOfFin_mem A₁ hcard₁ ⟨0, Nat.zero_lt_succ d⟩)
      have hins₂ := Finset.insert_erase (Finset.orderEmbOfFin_mem A₂ hcard₂ ⟨0, Nat.zero_lt_succ d⟩)
      calc A₁ = insert v₁ (A₁.erase v₁) := hins₁.symm
        _ = insert v₂ (A₂.erase v₂) := by rw [heqB, hv_fin]
        _ = A₂ := hins₂
    · rintro ⟨v, B⟩ hvB
      rcases Finset.mem_sigma.mp hvB with ⟨hvI, hBvalid⟩
      rcases Finset.mem_Icc.mp hvI with ⟨hva, hvub⟩
      rcases Finset.mem_filter.mp hBvalid with ⟨hBpow, hBmin, hBt⟩
      have hBcard : B.card = d := (Finset.mem_powersetCard.mp hBpow).2
      have hvm : v < m := by
        have : v ≤ m - (d + 1) := le_trans hvub (min_le_right _ _); omega
      let v₀ : Fin m := ⟨v, hvm⟩
      have hv₀_lt : ∀ x ∈ B, v₀ < x := fun x hx ↦ hBmin x hx
      have hv₀_notMem : v₀ ∉ B := fun h ↦ lt_irrefl v₀ (hv₀_lt v₀ h)
      let A := insert v₀ B
      have hAcard : A.card = d + 1 := by rw [Finset.card_insert_of_notMem hv₀_notMem, hBcard]
      have hcons := orderEmbOfFin_insert hBcard hv₀_lt hAcard
      have hv₀_eq : ∀ (hA' : A.card = d + 1), A.orderEmbOfFin hA' ⟨0, Nat.zero_lt_succ d⟩ = v₀ :=
        fun hA' ↦ by
          rw [orderEmbOfFin_congr rfl hA' hAcard]
          change (⇑(A.orderEmbOfFin hAcard)) (0 : Fin (d + 1)) = v₀
          rw [hcons, Fin.cons_zero]
      refine ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ A, hAcard⟩,
        fun x hx ↦ by
          rcases Finset.mem_insert.mp hx with rfl | hxB
          · exact hva
          · have := hBmin x hxB; omega,
        fun hAcard' j ↦ by
          have h1 : A.orderEmbOfFin hAcard' j =
              (Fin.cons v₀ ⇑(B.orderEmbOfFin hBcard) : Fin (d + 1) → Fin m) j := congrFun hcons j
          rw [h1]
          refine Fin.cases ?_ ?_ j
          · rw [Fin.cons_zero, Fin.val_zero, add_zero]; exact le_trans hvub (min_le_left _ _)
          · intro j'
            rw [Fin.cons_succ, Fin.val_succ,
              show k - (d + 1) + (j'.val + 1) = k - d + j'.val by omega]
            exact hBt hBcard j'⟩, ?_⟩
      refine Sigma.ext ?_ (heq_of_eq ?_)
      · change (A.orderEmbOfFin _ ⟨0, Nat.zero_lt_succ d⟩).val = v; rw [hv₀_eq]
      · change A.erase (A.orderEmbOfFin _ ⟨0, Nat.zero_lt_succ d⟩) = B
        rw [hv₀_eq]; exact Finset.erase_insert hv₀_notMem

/-- Exact Null DP Theorem: for $k \le m$, $C(0, 0)$ equals the exact number of draws
$S \in \Omega_{m,k}$ in the anchored threshold box $t$. -/
theorem anchoredBoxDP_zero_eq_card {m k : ℕ} (hkm : k ≤ m) (t : ℕ → ℕ) :
    anchoredBoxDP m k t 0 0 =
      (Finset.univ.filter
        (fun S : DrawSpace m k ↦ ∀ j : Fin k, (sortedDraw S j).val ≤ t j.val)).card := by
  rw [anchoredBoxDP_def, Nat.sub_zero, anchoredBoxDPSuffix_eq_card_validSuffixes hkm t k le_rfl 0]
  refine Finset.card_bij
    (fun A hA ↦ ⟨A, (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA).1).2⟩) ?_ ?_ ?_
  · intro A hA
    rcases Finset.mem_filter.mp hA with ⟨hApow, _, hAt⟩
    have hcard : A.card = k := (Finset.mem_powersetCard.mp hApow).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j ↦ by
      simpa [sortedDraw_def] using hAt hcard j⟩
  · intro _ _ _ _ h; exact congrArg Subtype.val h
  · intro S hS
    have hS' : ∀ j : Fin k, (sortedDraw S j).val ≤ t j.val := (Finset.mem_filter.mp hS).2
    exact ⟨S.1, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S.1, S.2⟩,
      fun _ _ ↦ Nat.zero_le _, fun _ j ↦ by simpa [sortedDraw_def] using hS' j⟩, rfl⟩

/-- Exact Null Probability Evaluation: for $k \le m$, $q_t = C(0, 0) / \binom{m}{k}$. -/
theorem anchoredBoxNullProb_eq_dp_div_choose {m k : ℕ} (hkm : k ≤ m) (t : ℕ → ℕ) :
    anchoredBoxNullProb m k t = (anchoredBoxDP m k t 0 0 : ℝ) / (Nat.choose m k : ℝ) := by
  rw [anchoredBoxNullProb_def, anchoredBoxDP_zero_eq_card hkm t, div_eq_inv_mul]

/-! ### 2. Section 4 Audit Statistics 1–4 and Theorem 2 Anchored-Box Bridge -/

/-- Empirical occurrence count $C_i(\omega) = \sum_{t=0}^{n-1} x_i(\omega_t)$ of label
$i \in \mathrm{Fin}\, m$ across an $n$-draw transcript $\omega \in \Omega_{m,k}^n$. -/
def marginalTranscriptCount {m k n : ℕ} (i : Fin m) (ω : Transcript m k n) : ℝ :=
  ∑ t : Fin n, incidenceVec (ω t) i

theorem marginalTranscriptCount_def {m k n : ℕ} (i : Fin m) (ω : Transcript m k n) :
    marginalTranscriptCount i ω = ∑ t : Fin n, incidenceVec (ω t) i := by rfl

/-- The empirical label counts $C_i(\omega)$ sum to $n k$ over $i \in \mathrm{Fin}\, m$. -/
theorem sum_marginalTranscriptCount {m k n : ℕ} (ω : Transcript m k n) :
    ∑ i : Fin m, marginalTranscriptCount i ω = (n : ℝ) * (k : ℝ) := by
  simp_rw [marginalTranscriptCount_def]
  rw [Finset.sum_comm]
  simp_rw [sum_incidenceVec, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Statistic 1 (Marginal chi-square)**:
$\sum_{i=0}^{m-1} (C_i(\omega) - n k / m)^2 / (n k / m)$. -/
noncomputable def marginalChiSquare {m k n : ℕ} (ω : Transcript m k n) : ℝ :=
  ∑ i : Fin m,
    (marginalTranscriptCount i ω - (n : ℝ) * (k : ℝ) / (m : ℝ)) ^ 2 /
      ((n : ℝ) * (k : ℝ) / (m : ℝ))

theorem marginalChiSquare_def {m k n : ℕ} (ω : Transcript m k n) :
    marginalChiSquare ω = ∑ i : Fin m,
      (marginalTranscriptCount i ω - (n : ℝ) * (k : ℝ) / (m : ℝ)) ^ 2 /
        ((n : ℝ) * (k : ℝ) / (m : ℝ)) := by rfl

/-- The marginal chi-square statistic is always nonnegative. -/
theorem marginalChiSquare_nonneg {m k n : ℕ} (ω : Transcript m k n) :
    0 ≤ marginalChiSquare ω :=
  Finset.sum_nonneg fun _ _ ↦ div_nonneg (sq_nonneg _) (by positivity)

/-- Standardized pair $z$-score
$|(C_{i,j}(\omega) - n p_2) / \sqrt{n p_2 (1 - p_2)}|$ for labels $i, j \in \mathrm{Fin}\, m$. -/
noncomputable def pairZScore {m k n : ℕ} (i j : Fin m) (ω : Transcript m k n) : ℝ :=
  |pairTranscriptCount i j ω - (n : ℝ) * pairInclusionProb m k| /
    Real.sqrt ((n : ℝ) * pairInclusionProb m k * (1 - pairInclusionProb m k))

theorem pairZScore_def {m k n : ℕ} (i j : Fin m) (ω : Transcript m k n) :
    pairZScore i j ω = |pairTranscriptCount i j ω - (n : ℝ) * pairInclusionProb m k| /
      Real.sqrt ((n : ℝ) * pairInclusionProb m k * (1 - pairInclusionProb m k)) := by rfl

theorem pairZScore_nonneg {m k n : ℕ} (i j : Fin m) (ω : Transcript m k n) :
    0 ≤ pairZScore i j ω :=
  div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)

/-- **Statistic 2 (Pair max-$z$)**:
$\max_{i < j} |(C_{i,j}(\omega) - n p_2) / \sqrt{n p_2 (1 - p_2)}|$. -/
noncomputable def pairMaxZ {m k n : ℕ} (ω : Transcript m k n) : ℝ :=
  (((Finset.univ : Finset (Fin m × Fin m)).filter (fun p ↦ p.1 < p.2))).fold max 0
    (fun p ↦ pairZScore p.1 p.2 ω)

theorem pairMaxZ_def {m k n : ℕ} (ω : Transcript m k n) :
    pairMaxZ ω = (((Finset.univ : Finset (Fin m × Fin m)).filter (fun p ↦ p.1 < p.2))).fold max 0
      (fun p ↦ pairZScore p.1 p.2 ω) := by rfl

theorem pairMaxZ_nonneg {m k n : ℕ} (ω : Transcript m k n) : 0 ≤ pairMaxZ ω := by
  rw [pairMaxZ_def, Finset.le_fold_max]; exact Or.inl le_rfl

theorem pairZScore_le_pairMaxZ {m k n : ℕ} {i j : Fin m} (hij : i < j) (ω : Transcript m k n) :
    pairZScore i j ω ≤ pairMaxZ ω := by
  rw [pairMaxZ_def, Finset.le_fold_max]
  exact Or.inr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, le_rfl⟩

/-- **Statistic 3 (Serial overlap-$z$)**: Standardized consecutive-overlap statistic based on the
exact hypergeometric moments `serialOverlapMean` and `serialOverlapVar`. -/
noncomputable def serialOverlapZ {m k n : ℕ} (ω : Transcript m k (n + 2)) : ℝ :=
  |serialOverlapMeanTranscript ω - serialOverlapMean m k| /
    Real.sqrt (serialOverlapVar m k / ((n + 1 : ℕ) : ℝ))

theorem serialOverlapZ_def {m k n : ℕ} (ω : Transcript m k (n + 2)) :
    serialOverlapZ ω = |serialOverlapMeanTranscript ω - serialOverlapMean m k| /
      Real.sqrt (serialOverlapVar m k / ((n + 1 : ℕ) : ℝ)) := by rfl

theorem serialOverlapZ_nonneg {m k n : ℕ} (ω : Transcript m k (n + 2)) :
    0 ≤ serialOverlapZ ω :=
  div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)

/-- Anchored-box indicator witness
$f_t(S) = \mathbf{1}\{Y_{(j)}(S) \le t_j \;\forall j\} \in [0, 1]$. -/
def anchoredBoxWitness {m k : ℕ} (t : ℕ → ℕ) (S : DrawSpace m k) : ℝ :=
  if ∀ j : Fin k, (sortedDraw S j).val ≤ t j.val then 1 else 0

theorem anchoredBoxWitness_def {m k : ℕ} (t : ℕ → ℕ) (S : DrawSpace m k) :
    anchoredBoxWitness t S =
      if ∀ j : Fin k, (sortedDraw S j).val ≤ t j.val then 1 else 0 := by rfl

/-- `anchoredBoxWitness t S` takes values in $[0, 1]$. -/
theorem anchoredBoxWitness_mem_Icc {m k : ℕ} (t : ℕ → ℕ) (S : DrawSpace m k) :
    anchoredBoxWitness t S ∈ Set.Icc (0 : ℝ) 1 := by
  rw [anchoredBoxWitness_def]; split_ifs <;> constructor <;> norm_num

/-- Under `uniformDrawLaw m k hkm`, the expectation of `anchoredBoxWitness t` equals the exact
anchored-box null probability `anchoredBoxNullProb m k t`. -/
@[simp, grind =]
theorem integral_anchoredBoxWitness_uniformDrawLaw {m k : ℕ} (hkm : k ≤ m) (t : ℕ → ℕ) :
    ∫ S, anchoredBoxWitness t S ∂(uniformDrawLaw m k hkm).toMeasure =
      anchoredBoxNullProb m k t := by
  rw [integral_pmf_toMeasure, anchoredBoxNullProb_def]
  simp only [uniformDrawLaw_apply_toReal, anchoredBoxWitness_def, mul_ite, mul_one, mul_zero,
    Finset.sum_ite, Finset.sum_const, add_zero, nsmul_eq_mul]
  exact mul_comm _ _

/-- **Statistic 4 (Anchored-box discrepancy)**:
$\max_{b \in \{0, \dots, L-1\}} |n^{-1} \sum_{\ell=0}^{n-1} \mathbf{1}\{Y(\omega_\ell) \le t_b\}
- q_{t_b}|$. -/
noncomputable def anchoredBoxDiscrepancy {m k n L : ℕ} (t : Fin L → ℕ → ℕ)
    (ω : Transcript m k n) : ℝ :=
  (Finset.univ : Finset (Fin L)).fold max 0 fun b ↦
    |((n : ℝ)⁻¹ * ∑ ℓ : Fin n, anchoredBoxWitness (t b) (ω ℓ)) - anchoredBoxNullProb m k (t b)|

theorem anchoredBoxDiscrepancy_def {m k n L : ℕ} (t : Fin L → ℕ → ℕ) (ω : Transcript m k n) :
    anchoredBoxDiscrepancy t ω = (Finset.univ : Finset (Fin L)).fold max 0 fun b ↦
      |((n : ℝ)⁻¹ * ∑ ℓ : Fin n, anchoredBoxWitness (t b) (ω ℓ)) -
        anchoredBoxNullProb m k (t b)| := by rfl

/-- Bridge to Theorem 2: for $L \ge 1$ and $k \le m$, `anchoredBoxDiscrepancy t ω` coincides with
`structuredWitnessDiscrepancy hkm (fun b ↦ anchoredBoxWitness (t b)) ω`. -/
theorem anchoredBoxDiscrepancy_eq_structuredWitnessDiscrepancy {m k n L : ℕ} [NeZero L]
    (hkm : k ≤ m) (t : Fin L → ℕ → ℕ) (ω : Transcript m k n) :
    anchoredBoxDiscrepancy t ω =
      structuredWitnessDiscrepancy hkm (fun b ↦ anchoredBoxWitness (t b)) ω := by
  have hterm : ∀ b : Fin L,
      |((n : ℝ)⁻¹ * ∑ ℓ : Fin n, anchoredBoxWitness (t b) (ω ℓ)) - anchoredBoxNullProb m k (t b)| =
      |witnessEmpiricalMean (anchoredBoxWitness (t b)) ω -
        witnessNullMean hkm (fun b ↦ anchoredBoxWitness (t b)) b| := fun b ↦ by
    rw [witnessEmpiricalMean_def, witnessNullMean_def,
      integral_anchoredBoxWitness_uniformDrawLaw hkm (t b)]
  rw [anchoredBoxDiscrepancy_def]
  simp_rw [hterm]
  apply le_antisymm
  · rw [Finset.fold_max_le]
    exact ⟨structuredWitnessDiscrepancy_nonneg hkm (fun b ↦ anchoredBoxWitness (t b)) ω,
      fun b _ ↦ le_structuredWitnessDiscrepancy hkm (fun b ↦ anchoredBoxWitness (t b)) ω b⟩
  · rw [structuredWitnessDiscrepancy_def]
    refine Finset.sup'_le _ _ fun b _ ↦ ?_
    rw [Finset.le_fold_max]
    exact Or.inr ⟨b, Finset.mem_univ b, le_rfl⟩

/-- Direct Theorem 2 corollary for anchored boxes: rejecting when
`witnessThreshold L n α ≤ anchoredBoxDiscrepancy t ω` defines a level-$\alpha$ auditor under
$U^n$. -/
theorem isLevelAuditor_anchoredBox {m k n L : ℕ} [NeZero L] (hkm : k ≤ m)
    (t : Fin L → ℕ → ℕ) (hn : 0 < n) {α : ℝ} (hα : 0 < α) (hαL : α ≤ 2 * (L : ℝ)) :
    IsLevelAuditor hkm
      (TranscriptAuditor.ofRejectionSet
        {ω : Transcript m k n | witnessThreshold L n α ≤ anchoredBoxDiscrepancy t ω})
      α := by
  have hEq :
      TranscriptAuditor.ofRejectionSet
        {ω : Transcript m k n | witnessThreshold L n α ≤ anchoredBoxDiscrepancy t ω} =
      structuredWitnessAuditorGe (n := n) hkm (fun b ↦ anchoredBoxWitness (t b)) α := by
    rw [structuredWitnessAuditorGe_def]
    congr 1; ext ω
    simp [anchoredBoxDiscrepancy_eq_structuredWitnessDiscrepancy hkm t ω]
  rw [hEq]
  exact isLevelAuditor_structuredWitnessAuditorGe hkm
    (fun b S ↦ anchoredBoxWitness_mem_Icc (t b) S) hn hα hαL

/-! ### 3. Statistic 5: Projected Point Cloud and Genuine Euclidean MST / $H_0$ Total Persistence -/

/-- Centered incidence coordinate $x_i(S) - k / m$ of a draw $S \in \Omega_{m,k}$. -/
noncomputable def centeredIncidenceVec {m k : ℕ} (S : DrawSpace m k) (i : Fin m) : ℝ :=
  incidenceVec S i - (k : ℝ) / (m : ℝ)

theorem centeredIncidenceVec_def {m k : ℕ} (S : DrawSpace m k) (i : Fin m) :
    centeredIncidenceVec S i = incidenceVec S i - (k : ℝ) / (m : ℝ) := by rfl

/-- Under any draw law $P$ with uniform single-coordinate marginals, every centered incidence
coordinate has expectation zero. -/
theorem integral_centeredIncidenceVec_of_hasUniformSingleMarginals {m k : ℕ}
    {P : PMF (DrawSpace m k)} (hP : HasUniformSingleMarginals P) (i : Fin m) :
    ∫ S, centeredIncidenceVec S i ∂P.toMeasure = 0 := by
  rw [integral_pmf_toMeasure]
  simp only [centeredIncidenceVec_def, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
    sum_pmf_toReal, one_mul, ← integral_pmf_toMeasure, ← singleMarginal_def,
    (hasUniformSingleMarginals_iff P).mp hP i, sub_self]

/-- Gaussian-projected point cloud map sending a draw $S \in \Omega_{m,k}$ to the Euclidean point
$G^\top (x(S) - \frac{k}{m}\mathbf{1}) \in \mathbb{R}^d = \mathrm{EuclideanSpace}\,\mathbb{R}\,
(\mathrm{Fin}\, d)$. -/
noncomputable def projectedDrawPoint {m k d : ℕ} (G : Fin m → Fin d → ℝ) (S : DrawSpace m k) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun r : Fin d ↦ ∑ i : Fin m, centeredIncidenceVec S i * G i r)

theorem projectedDrawPoint_def {m k d : ℕ} (G : Fin m → Fin d → ℝ) (S : DrawSpace m k) :
    projectedDrawPoint G S =
      WithLp.toLp 2 (fun r : Fin d ↦ ∑ i : Fin m, centeredIncidenceVec S i * G i r) := by rfl

@[simp, grind =]
theorem projectedDrawPoint_apply {m k d : ℕ} (G : Fin m → Fin d → ℝ) (S : DrawSpace m k)
    (r : Fin d) :
    projectedDrawPoint G S r = ∑ i : Fin m, centeredIncidenceVec S i * G i r := by rfl

/-- Under any draw law $P$ with uniform single-coordinate marginals, every coordinate of the
projected draw point `projectedDrawPoint G S` has expectation zero. -/
theorem integral_projectedDrawPoint_coord_of_hasUniformSingleMarginals {m k d : ℕ}
    {P : PMF (DrawSpace m k)} (hP : HasUniformSingleMarginals P)
    (G : Fin m → Fin d → ℝ) (r : Fin d) :
    ∫ S, projectedDrawPoint G S r ∂P.toMeasure = 0 := by
  simp only [integral_pmf_toMeasure, projectedDrawPoint_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hfactor : (∑ S : DrawSpace m k, (P S).toReal * (centeredIncidenceVec S i * G i r)) =
      (∫ S, centeredIncidenceVec S i ∂P.toMeasure) * G i r := by
    rw [integral_pmf_toMeasure, Finset.sum_mul]
    exact Finset.sum_congr rfl fun S _ ↦ by ring
  rw [hfactor, integral_centeredIncidenceVec_of_hasUniformSingleMarginals hP i, zero_mul]

/-- Total Euclidean edge length $\sum_{e \in E(T)} \|p_u - p_v\|_2$ of a spanning tree
$T \in \mathrm{SpanningTree}(K_n)$ on an $n$-point Euclidean cloud `pts`. -/
noncomputable def spanningTreeEuclideanWeight {n d : ℕ} (pts : Fin n → EuclideanSpace ℝ (Fin d))
    (T : (⊤ : SimpleGraph (Fin n)).SpanningTree) : ℝ := by
  classical
  exact ∑ e ∈ T.toSimpleGraph.edgeFinset,
    SimpleGraph.sym2Weight (fun i j ↦ dist (pts i) (pts j)) e

theorem spanningTreeEuclideanWeight_def {n d : ℕ} (pts : Fin n → EuclideanSpace ℝ (Fin d))
    (T : (⊤ : SimpleGraph (Fin n)).SpanningTree) :
    spanningTreeEuclideanWeight pts T =
      (by
        classical
        exact ∑ e ∈ T.toSimpleGraph.edgeFinset,
          SimpleGraph.sym2Weight (fun i j ↦ dist (pts i) (pts j)) e) := by rfl

theorem spanningTreeEuclideanWeight_nonneg {n d : ℕ} (pts : Fin n → EuclideanSpace ℝ (Fin d))
    (T : (⊤ : SimpleGraph (Fin n)).SpanningTree) :
    0 ≤ spanningTreeEuclideanWeight pts T := by
  classical
  rw [spanningTreeEuclideanWeight_def]
  exact Finset.sum_nonneg fun e _ ↦
    SimpleGraph.sym2Weight_nonneg (w := fun i j ↦ dist (pts i) (pts j))
      (fun _ _ ↦ dist_nonneg) e

/-- Minimum spanning tree total Euclidean edge weight
$\min_{T \in \mathrm{SpanningTree}(K_n)} \sum_{e \in E(T)} \|p_u - p_v\|_2$ of a nonempty finite
point cloud `pts : Fin n → EuclideanSpace ℝ (Fin d)`. -/
noncomputable def euclideanMSTWeight {n d : ℕ} [NeZero n]
    (pts : Fin n → EuclideanSpace ℝ (Fin d)) : ℝ :=
  Finset.univ.inf'
    (Finset.univ_nonempty_iff.mpr SimpleGraph.connected_top.nonempty_spanningTree)
    (spanningTreeEuclideanWeight pts)

theorem euclideanMSTWeight_def {n d : ℕ} [NeZero n] (pts : Fin n → EuclideanSpace ℝ (Fin d)) :
    euclideanMSTWeight pts = Finset.univ.inf'
      (Finset.univ_nonempty_iff.mpr SimpleGraph.connected_top.nonempty_spanningTree)
      (spanningTreeEuclideanWeight pts) := by rfl

theorem euclideanMSTWeight_nonneg {n d : ℕ} [NeZero n] (pts : Fin n → EuclideanSpace ℝ (Fin d)) :
    0 ≤ euclideanMSTWeight pts := by
  rw [euclideanMSTWeight_def, Finset.le_inf'_iff]
  exact fun T _ ↦ spanningTreeEuclideanWeight_nonneg pts T

theorem euclideanMSTWeight_le_spanningTreeEuclideanWeight {n d : ℕ} [NeZero n]
    (pts : Fin n → EuclideanSpace ℝ (Fin d)) (T : (⊤ : SimpleGraph (Fin n)).SpanningTree) :
    euclideanMSTWeight pts ≤ spanningTreeEuclideanWeight pts T := by
  rw [euclideanMSTWeight_def]
  exact Finset.inf'_le _ (Finset.mem_univ T)

theorem exists_spanningTree_eq_euclideanMSTWeight {n d : ℕ} [NeZero n]
    (pts : Fin n → EuclideanSpace ℝ (Fin d)) :
    ∃ T : (⊤ : SimpleGraph (Fin n)).SpanningTree,
      spanningTreeEuclideanWeight pts T = euclideanMSTWeight pts := by
  rw [euclideanMSTWeight_def]
  obtain ⟨T, _, hT⟩ := Finset.exists_mem_eq_inf'
    (Finset.univ_nonempty_iff.mpr SimpleGraph.connected_top.nonempty_spanningTree)
    (spanningTreeEuclideanWeight pts)
  exact ⟨T, hT.symm⟩

theorem euclideanMSTWeight_eq_zero_of_const {n d : ℕ} [NeZero n]
    (x : EuclideanSpace ℝ (Fin d)) :
    euclideanMSTWeight (fun _ : Fin n ↦ x) = 0 := by
  apply le_antisymm _ (euclideanMSTWeight_nonneg _)
  obtain ⟨T⟩ := SimpleGraph.connected_top (V := Fin n) |>.nonempty_spanningTree
  refine (euclideanMSTWeight_le_spanningTreeEuclideanWeight _ T).trans_eq ?_
  classical
  rw [spanningTreeEuclideanWeight_def]
  exact Finset.sum_eq_zero fun e _ ↦ by
    rw [SimpleGraph.sym2Weight_def, dist_self]

/-- **Statistic 5 ($H_0$ / Euclidean MST total persistence)**: Total Euclidean MST edge length of
the projected draw cloud $\{G^\top (x(\omega_t) - \frac{k}{m}\mathbf{1})\}_{t=0}^{n-1}$ in
`EuclideanSpace ℝ (Fin d)` (by Kruskal's theorem, the sum of finite $H_0$ persistence diagram
lifetimes of the Vietoris–Rips filtration). -/
noncomputable def h0TotalPersistence {m k n d : ℕ} [NeZero n] (G : Fin m → Fin d → ℝ)
    (ω : Transcript m k n) : ℝ :=
  euclideanMSTWeight (fun t ↦ projectedDrawPoint G (ω t))

theorem h0TotalPersistence_def {m k n d : ℕ} [NeZero n] (G : Fin m → Fin d → ℝ)
    (ω : Transcript m k n) :
    h0TotalPersistence G ω = euclideanMSTWeight (fun t ↦ projectedDrawPoint G (ω t)) := by rfl

theorem h0TotalPersistence_nonneg {m k n d : ℕ} [NeZero n] (G : Fin m → Fin d → ℝ)
    (ω : Transcript m k n) :
    0 ≤ h0TotalPersistence G ω :=
  euclideanMSTWeight_nonneg _

theorem h0TotalPersistence_eq_zero_of_const {m k n d : ℕ} [NeZero n] (G : Fin m → Fin d → ℝ)
    (S : DrawSpace m k) :
    h0TotalPersistence G (fun _ : Fin n ↦ S) = 0 :=
  euclideanMSTWeight_eq_zero_of_const (projectedDrawPoint G S)

private lemma spanningTree_finTwo_eq_top (T : (⊤ : SimpleGraph (Fin 2)).SpanningTree) :
    T.toSimpleGraph = ⊤ := by
  have h01 : T.toSimpleGraph.Adj 0 1 := by
    obtain ⟨w⟩ := T.isTree.connected 0 1
    cases w with
    | @cons _ v _ h0v _ =>
      have hv0 : v ≠ 0 := (T.toSimpleGraph.ne_of_adj h0v).symm
      fin_cases v
      · exact absurd rfl hv0
      · exact h0v
  ext u v
  fin_cases u <;> fin_cases v <;> simp [h01, h01.symm]

/-- Exact two-draw evaluation of `h0TotalPersistence`: for a $2$-draw transcript $\omega$, the
Euclidean MST / $H_0$ total persistence equals the Euclidean distance between the two projected
draw points. -/
theorem h0TotalPersistence_finTwo {m k d : ℕ} (G : Fin m → Fin d → ℝ)
    (ω : Transcript m k 2) :
    h0TotalPersistence G ω =
      dist (projectedDrawPoint G (ω 0)) (projectedDrawPoint G (ω 1)) := by
  let pts : Fin 2 → EuclideanSpace ℝ (Fin d) := fun t ↦ projectedDrawPoint G (ω t)
  have htree : ∀ T : (⊤ : SimpleGraph (Fin 2)).SpanningTree,
      spanningTreeEuclideanWeight pts T = dist (pts 0) (pts 1) := fun T ↦ by
    classical
    rw [spanningTreeEuclideanWeight_def]
    have hEF : T.toSimpleGraph.edgeFinset = {s((0 : Fin 2), (1 : Fin 2))} := by
      ext e
      simp only [SimpleGraph.mem_edgeFinset, Finset.mem_singleton, spanningTree_finTwo_eq_top T]
      induction e using Sym2.ind with
      | _ u v => fin_cases u <;> fin_cases v <;> decide
    rw [hEF, Finset.sum_singleton,
      SimpleGraph.sym2Weight_mk_of_symm (fun i j ↦ dist_comm (pts i) (pts j))]
  rw [h0TotalPersistence_def]
  obtain ⟨T, hT⟩ := exists_spanningTree_eq_euclideanMSTWeight pts
  rw [← hT, htree T]

end Papers.arxiv_2606_22034

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunqiu Fang, Rongxing Xu, "Codegree
   Thresholds for $\lambda$-Choosability of Graphs", arXiv:2608.16740 (v1),
   https://arxiv.org/abs/2608.16740. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2608_16740.ArrayInequalities
public import Papers.arxiv_2608_16740.Defs

/-!
# Complete Multipartite Lower Bounds for Codegree Thresholds

This module establishes under standard Lean axioms the lower bounds on the minimum $q$-codegree
threshold $f(\lambda)$ for $\lambda$-choosability of graphs via random color labelings on complete
$(q + 1)$-partite graphs $T_{q + 1}(N)$:

- **Color-labeling criterion on $T_r(N)$**: if colors are assigned part labels in
  $\{0, \ldots, r - 1\}$ so that every vertex in part $V_j$ has a color of label $j$ in its list,
  choosing one such color per vertex yields a proper list coloring of $T_r(N)$
  (`hasListColoring_completeEquipartiteGraph_of_label`), paired with the codegree evaluation
  $\delta_q(T_{q + 1}(N)) = N$ (`minCodegree_completeEquipartiteGraph_succ`).
- **General-partition lower bound**: uniform random color labeling in $\{0, \ldots, q\}$ shows that
  $T_{q + 1}(N_1)$ is $\lambda$-choosable whenever $N_1 \ge 1$ and
  $N_1 (q + 1) (q / (q + 1))^{|\lambda|} < 1$
  (`isLambdaChoosable_completeEquipartiteGraph_of_lt_one`), implying
  $f(\lambda) \ge \lceil (q + 1)^{-1} (1 + 1 / q)^{|\lambda|} \rceil$
  (`ceil_le_codegreeThreshold`) together with real/rpow forms and the asymptotic base-$2$ lower
  bound $f(\lambda) \ge 2^{(\log_2(1 + 1 / q) - \varepsilon) |\lambda|}$
  (`exists_two_rpow_logb_sub_le_codegreeThreshold`).
- **Equal-part lower bound**: independent biased pool labelings with parameter $\rho_q$ show that
  $T_{q + 1}(N_2)$ is $\{k \star q\}$-choosable whenever $k, q, N_2 \ge 1$ and
  $(q + 1) N_2 \rho_q^k < 1$
  (`isLambdaChoosable_equalParts_completeEquipartiteGraph_of_lt_one`), implying
  $f(\{k \star q\}) \ge \lceil \rho_q^{-k} / (q + 1) \rceil$
  (`ceil_rho_inv_pow_le_codegreeThreshold_equalParts`) together with equivalent power forms and the
  asymptotic lower bound $f(\{k \star q\}) \ge \rho_q^{-(1 - \varepsilon) k}$
  (`exists_rho_rpow_neg_one_sub_le_codegreeThreshold_equalParts`).

## Main declarations

- `Papers.arxiv_2608_16740.minCodegree_completeEquipartiteGraph_succ`,
  `Papers.arxiv_2608_16740.hasListColoring_completeEquipartiteGraph_of_label`: $q$-codegree of
  $T_{q + 1}(N)$ and the part-labeling properness observation on $T_r(N)$.
- `Papers.arxiv_2608_16740.isLambdaChoosable_completeEquipartiteGraph_of_lt_one`,
  `Papers.arxiv_2608_16740.ceil_le_codegreeThreshold`,
  `Papers.arxiv_2608_16740.inv_mul_one_add_one_div_pow_le_of_codegreeThreshold_le`,
  `Papers.arxiv_2608_16740.inv_mul_one_add_one_div_pow_le_of_codegreeThreshold_eq`,
  `Papers.arxiv_2608_16740.inv_mul_one_add_one_div_rpow_le_of_codegreeThreshold_eq`,
  `Papers.arxiv_2608_16740.exists_two_rpow_logb_sub_le_codegreeThreshold`: general-partition
  choosability of $T_{q + 1}(N_1)$ and lower bounds on $f(\lambda)$.
- `Papers.arxiv_2608_16740.isLambdaChoosable_equalParts_completeEquipartiteGraph_of_lt_one`,
  `Papers.arxiv_2608_16740.ceil_rho_inv_pow_le_codegreeThreshold_equalParts`,
  `Papers.arxiv_2608_16740.ceil_inv_rho_pow_div_le_codegreeThreshold_equalParts`,
  `Papers.arxiv_2608_16740.ceil_rho_rpow_neg_div_le_codegreeThreshold_equalParts`,
  `Papers.arxiv_2608_16740.rho_zpow_neg_div_le_of_codegreeThreshold_equalParts_eq`,
  `Papers.arxiv_2608_16740.exists_rho_rpow_neg_one_sub_le_codegreeThreshold_equalParts`:
  equal-part choosability of $T_{q + 1}(N_2)$ and lower bounds on $f(\{k \star q\})$.
- `Papers.arxiv_2608_16740.prop_lower_threshold`: combined four-part lower-threshold statement.

## Source correspondence

- `20260818.tex`:
  - Section 2 (lines 324, 328–333), codegree $\delta_q(T_{q + 1}(N)) = N$ and color-labeling
    properness observation: `minCodegree_completeEquipartiteGraph_succ`,
    `hasListColoring_completeEquipartiteGraph_of_label`.
  - Proposition `\label{prop:lower-threshold}` (lines 209–222) and Section 2 proof (lines 334–389):
    `isLambdaChoosable_completeEquipartiteGraph_of_lt_one`, `ceil_le_codegreeThreshold`,
    `isLambdaChoosable_equalParts_completeEquipartiteGraph_of_lt_one`,
    `ceil_rho_inv_pow_le_codegreeThreshold_equalParts`, `prop_lower_threshold`.
  - Section 1 asymptotic consequences (lines 224–232, 241–246):
    `exists_two_rpow_logb_sub_le_codegreeThreshold`,
    `exists_rho_rpow_neg_one_sub_le_codegreeThreshold_equalParts`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_16740

open Finset Real

/-! ### Part-labeling criterion and $q$-codegree of $T_{q + 1}(N)$ -/

/-- For every integer $q$ and every positive integer $N \ge 1$, the minimum $q$-codegree of the
complete $(q + 1)$-partite graph $T_{q + 1}(N)$ equals $N$. -/
theorem minCodegree_completeEquipartiteGraph_succ (q : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    minCodegree (SimpleGraph.completeEquipartiteGraph (q + 1) N) q = N := by
  simpa using minCodegree_completeEquipartiteGraph (Nat.le_succ q) hN

/-- Color-labeling properness criterion on $T_r(N)$: if every color in `α` is assigned a part label
in `Fin r` such that each vertex `v : Fin r × Fin N` has at least one color in `L v` labeled `v.1`,
then `SimpleGraph.completeEquipartiteGraph r N` admits an `L`-coloring. -/
theorem hasListColoring_completeEquipartiteGraph_of_label {α : Type*} {r N : ℕ}
    {L : Fin r × Fin N → Finset α} (lbl : α → Fin r)
    (hlbl : ∀ v : Fin r × Fin N, ∃ c ∈ L v, lbl c = v.1) :
    (SimpleGraph.completeEquipartiteGraph r N).HasListColoring L := by
  choose f hf_mem hf_lbl using hlbl
  refine ⟨SimpleGraph.Coloring.mk f ?_, hf_mem⟩
  intro u v hadj hfuv
  rw [SimpleGraph.completeEquipartiteGraph_adj] at hadj
  apply hadj
  rw [← hf_lbl u, ← hf_lbl v, hfuv]

/-! ### Finite product-sum counting and weighting helpers -/

/-- Over a finite subset `U : Finset ℕ` containing `A` (`A ⊆ U`), the number of labelings
`σ : U → Fin (q + 1)` avoiding a fixed label `j₀ : Fin (q + 1)` on every element of `A` equals
`q ^ A.card * (q + 1) ^ (U.card - A.card)`. -/
private lemma card_avoid_on_subset {q : ℕ} {U A : Finset ℕ} (hAU : A ⊆ U) (j₀ : Fin (q + 1)) :
    (Finset.univ.filter (fun σ : U → Fin (q + 1) ↦ ∀ c : U, (c : ℕ) ∈ A → σ c ≠ j₀)).card =
      q ^ A.card * (q + 1) ^ (U.card - A.card) := by
  classical
  let g : U → Fin (q + 1) → ℕ :=
    fun c j ↦ if (c : ℕ) ∈ A then (if j ≠ j₀ then 1 else 0) else 1
  have hprod_ind : ∀ σ : U → Fin (q + 1),
      (∏ c : U, g c (σ c)) = if (∀ c : U, (c : ℕ) ∈ A → σ c ≠ j₀) then 1 else 0 := by
    intro σ
    split_ifs with hgood
    · refine Finset.prod_eq_one fun c _ ↦ ?_
      dsimp only [g]
      split_ifs with hcA hne
      · rfl
      · exact absurd (hgood c hcA) hne
      · rfl
    · push Not at hgood
      rcases hgood with ⟨c₀, hc₀A, hσc₀⟩
      refine Finset.prod_eq_zero (Finset.mem_univ c₀) ?_
      simp [g, hc₀A, hσc₀]
  have hcard_sum :
      (Finset.univ.filter (fun σ : U → Fin (q + 1) ↦ ∀ c : U, (c : ℕ) ∈ A → σ c ≠ j₀)).card =
        ∑ σ : U → Fin (q + 1), ∏ c : U, g c (σ c) := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [hprod_ind σ]
  have hpi : (Fintype.piFinset fun _ : U ↦ (Finset.univ : Finset (Fin (q + 1)))) = Finset.univ :=
    Fintype.piFinset_univ
  have hfact :
      (∑ σ : U → Fin (q + 1), ∏ c : U, g c (σ c)) =
        ∏ c : U, ∑ j : Fin (q + 1), g c j := by
    simpa [hpi] using
      (Finset.prod_univ_sum (fun _ : U ↦ (Finset.univ : Finset (Fin (q + 1)))) g).symm
  have hinner : ∀ c : U, (∑ j : Fin (q + 1), g c j) = if (c : ℕ) ∈ A then q else q + 1 := by
    intro c
    dsimp only [g]
    by_cases hcA : (c : ℕ) ∈ A
    · simp only [hcA, ite_true, ← Finset.card_filter]
      have hfilt : (Finset.univ.filter fun j : Fin (q + 1) ↦ j ≠ j₀) = Finset.univ.erase j₀ := by
        ext j
        simp [Finset.mem_erase, eq_comm]
      rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_fin]
      omega
    · simp [hcA]
  rw [hcard_sum, hfact]
  simp_rw [hinner]
  have hatt :
      (∏ c : U, (if (c : ℕ) ∈ A then q else q + 1)) =
        ∏ x ∈ U, (if x ∈ A then q else q + 1) := by
    rw [← Finset.attach_eq_univ, Finset.prod_attach U (fun x ↦ if x ∈ A then q else q + 1)]
  rw [hatt, Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have hfilt_in : (U.filter (· ∈ A)) = A := by
    ext x
    simp only [Finset.mem_filter]
    exact ⟨fun hx ↦ hx.2, fun hx ↦ ⟨hAU hx, hx⟩⟩
  have hfilt_out : (U.filter (· ∉ A)) = U \ A := by
    ext x
    simp [Finset.mem_sdiff]
  rw [hfilt_in, hfilt_out, Finset.card_sdiff_of_subset hAU]

/-- Single-pool Boolean product weight for a probability parameter `p : ℝ`. -/
private def poolBernWeight (p : ℝ) {S : Finset ℕ} (f : S → Bool) : ℝ :=
  ∏ c : S, if f c then p else 1 - p

/-- For a finite pool `S : Finset ℕ` and a subset `T ⊆ S`, summing `poolBernWeight p f` over all
`f : S → Bool` constrained to take value `b₀` on `T` equals `(if b₀ then p else 1 - p) ^ T.card`. -/
private lemma sum_poolBernWeight_constrained (p : ℝ) {S T : Finset ℕ} (hTS : T ⊆ S) (b₀ : Bool) :
    (∑ f : S → Bool,
        if (∀ c : S, (c : ℕ) ∈ T → f c = b₀) then poolBernWeight p f else 0) =
      (if b₀ then p else 1 - p) ^ T.card := by
  classical
  let w : Bool → ℝ := fun b ↦ if b then p else 1 - p
  let g : S → Bool → ℝ :=
    fun c b ↦ if (c : ℕ) ∈ T then (if b = b₀ then w b else 0) else w b
  have hprod_ind : ∀ f : S → Bool,
      (if (∀ c : S, (c : ℕ) ∈ T → f c = b₀) then poolBernWeight p f else 0) =
        ∏ c : S, g c (f c) := by
    intro f
    split_ifs with hgood
    · refine Finset.prod_congr rfl fun c _ ↦ ?_
      dsimp only [g, w]
      by_cases hcT : (c : ℕ) ∈ T
      · simp [hcT, hgood c hcT]
      · simp [hcT]
    · push Not at hgood
      rcases hgood with ⟨c₀, hc₀T, hfc₀⟩
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ c₀) ?_
      simp [g, hc₀T, hfc₀]
  simp_rw [hprod_ind]
  have hpi : (Fintype.piFinset fun _ : S ↦ (Finset.univ : Finset Bool)) = Finset.univ :=
    Fintype.piFinset_univ
  have hfact :
      (∑ f : S → Bool, ∏ c : S, g c (f c)) = ∏ c : S, ∑ b : Bool, g c b := by
    have h := (Finset.prod_univ_sum (fun _ : S ↦ (Finset.univ : Finset Bool)) g).symm
    rwa [hpi] at h
  have hinner : ∀ c : S, (∑ b : Bool, g c b) = if (c : ℕ) ∈ T then w b₀ else 1 := by
    intro c
    rw [Fintype.sum_bool]
    by_cases hcT : (c : ℕ) ∈ T
    · cases b₀ <;> simp [g, w, hcT]
    · simp only [g, w, hcT, ite_false, ite_true, Bool.false_eq_true]
      ring
  rw [hfact]
  simp_rw [hinner]
  have hatt :
      (∏ c : S, (if (c : ℕ) ∈ T then w b₀ else 1)) =
        ∏ x ∈ S, (if x ∈ T then w b₀ else 1) := by
    rw [← Finset.attach_eq_univ, Finset.prod_attach S (fun x ↦ if x ∈ T then w b₀ else 1)]
  rw [hatt, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  have hfilt : (S.filter (· ∈ T)) = T := by
    ext x
    simp only [Finset.mem_filter]
    exact ⟨fun hx ↦ hx.2, fun hx ↦ ⟨hTS hx, hx⟩⟩
  rw [hfilt]

/-- Unrestricted sum of `poolBernWeight p` over `S → Bool` equals `1`. -/
private lemma sum_poolBernWeight (p : ℝ) (S : Finset ℕ) :
    (∑ f : S → Bool, poolBernWeight p f) = 1 := by
  have h := sum_poolBernWeight_constrained p (Finset.empty_subset S) true
  simpa using h

/-! ### General partition lower bounds -/

/-- General-partition choosability criterion on $T_{q + 1}(N_1)$: for any partition $\lambda$ with
$q = \mathrm{numParts}(\lambda)$ parts and any positive integer $N_1 \ge 1$ satisfying
$N_1 (q + 1) (q / (q + 1))^{|\lambda|} < 1$, the complete $(q + 1)$-partite graph $T_{q + 1}(N_1)$
is $\lambda$-choosable. -/
theorem isLambdaChoosable_completeEquipartiteGraph_of_lt_one {lam : LambdaPartition} {N₁ : ℕ}
    (hN₁ : 1 ≤ N₁)
    (hlt :
      (N₁ : ℝ) * ((lam.numParts : ℝ) + 1) *
        ((lam.numParts : ℝ) / ((lam.numParts : ℝ) + 1)) ^ lam.size < 1) :
    IsLambdaChoosable (SimpleGraph.completeEquipartiteGraph (lam.numParts + 1) N₁) lam := by
  classical
  set q : ℕ := lam.numParts
  set s : ℕ := lam.size
  rw [isLambdaChoosable_def]
  intro L hL
  have hcard_L : ∀ v, (L v).card = s := ((isLambdaAssignment_def L lam).mp hL).1
  let U : Finset ℕ := Finset.univ.biUnion L
  have hLU : ∀ v : Fin (q + 1) × Fin N₁, L v ⊆ U :=
    fun v ↦ Finset.subset_biUnion_of_mem L (Finset.mem_univ v)
  let v₀ : Fin (q + 1) × Fin N₁ := (0, ⟨0, hN₁⟩)
  have hsU : s ≤ U.card := by
    rw [← hcard_L v₀]
    exact Finset.card_le_card (hLU v₀)
  let Bad : Fin (q + 1) × Fin N₁ → Finset (U → Fin (q + 1)) :=
    fun v ↦ Finset.univ.filter (fun σ : U → Fin (q + 1) ↦ ∀ c : U, (c : ℕ) ∈ L v → σ c ≠ v.1)
  have hBad_card : ∀ v : Fin (q + 1) × Fin N₁,
      (Bad v).card = q ^ s * (q + 1) ^ (U.card - s) := by
    intro v
    dsimp only [Bad]
    rw [card_avoid_on_subset (hLU v) v.1, hcard_L v]
  have hbiUnion_le :
      (Finset.univ.biUnion Bad).card ≤ (q + 1) * N₁ * (q ^ s * (q + 1) ^ (U.card - s)) := by
    calc
      (Finset.univ.biUnion Bad).card
        ≤ ∑ v : Fin (q + 1) × Fin N₁, (Bad v).card := Finset.card_biUnion_le
      _ = ∑ _v : Fin (q + 1) × Fin N₁, (q ^ s * (q + 1) ^ (U.card - s)) := by
            simp_rw [hBad_card]
      _ = (q + 1) * N₁ * (q ^ s * (q + 1) ^ (U.card - s)) := by
            simp [Finset.sum_const, Fintype.card_prod]
  have hq1_pos : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  have hpow_pos : (0 : ℝ) < ((q : ℝ) + 1) ^ U.card := pow_pos hq1_pos U.card
  have hreal_lt :
      (((q + 1) * N₁ * (q ^ s * (q + 1) ^ (U.card - s)) : ℕ) : ℝ) <
        (((q + 1) ^ U.card : ℕ) : ℝ) := by
    have hsplit : ((q : ℝ) + 1) ^ U.card = ((q : ℝ) + 1) ^ s * ((q : ℝ) + 1) ^ (U.card - s) := by
      rw [← pow_add, Nat.add_sub_of_le hsU]
    have hlhs :
        (((q + 1) * N₁ * (q ^ s * (q + 1) ^ (U.card - s)) : ℕ) : ℝ) =
          ((N₁ : ℝ) * ((q : ℝ) + 1) * ((q : ℝ) / ((q : ℝ) + 1)) ^ s) *
            ((q : ℝ) + 1) ^ U.card := by
      rw [hsplit, div_pow]
      have hden_ne : ((q : ℝ) + 1) ^ s ≠ 0 := (pow_pos hq1_pos s).ne'
      push_cast
      field_simp [hden_ne]
    have hrhs : (((q + 1) ^ U.card : ℕ) : ℝ) = 1 * ((q : ℝ) + 1) ^ U.card := by
      push_cast
      ring
    rw [hlhs, hrhs]
    exact mul_lt_mul_of_pos_right hlt hpow_pos
  have hcard_lt :
      (Finset.univ.biUnion Bad).card < (Finset.univ : Finset (U → Fin (q + 1))).card := by
    have hlt_nat : (q + 1) * N₁ * (q ^ s * (q + 1) ^ (U.card - s)) < (q + 1) ^ U.card := by
      exact_mod_cast hreal_lt
    have huniv_card : (Finset.univ : Finset (U → Fin (q + 1))).card = (q + 1) ^ U.card := by
      simp
    omega
  obtain ⟨σ, -, hσ_good⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
  let lbl : ℕ → Fin (q + 1) := fun c ↦ if hc : c ∈ U then σ ⟨c, hc⟩ else 0
  refine hasListColoring_completeEquipartiteGraph_of_label lbl fun v ↦ ?_
  have hnot_bad : σ ∉ Bad v := fun hmem ↦
    hσ_good (Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v, hmem⟩)
  simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and] at hnot_bad
  push Not at hnot_bad
  rcases hnot_bad with ⟨⟨c, hcU⟩, hcL, hσc⟩
  exact ⟨c, hcL, by simp [lbl, hcU, hσc]⟩

/-- General-partition codegree threshold lower bound: for every partition $\lambda$ with
$q = \mathrm{numParts}(\lambda)$ parts,
$\lceil (q + 1)^{-1} (1 + 1 / q)^{|\lambda|} \rceil \le f(\lambda)$. -/
theorem ceil_le_codegreeThreshold (lam : LambdaPartition) :
    ((Nat.ceil (((lam.numParts : ℝ) + 1)⁻¹ *
      (1 + 1 / (lam.numParts : ℝ)) ^ lam.size) : ℕ) : ℕ∞) ≤
      codegreeThreshold lam := by
  set q : ℕ := lam.numParts
  have hq : 1 ≤ q := lam.one_le_numParts
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hq1_pos : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  set B : ℝ := ((q : ℝ) + 1)⁻¹ * (1 + 1 / (q : ℝ)) ^ lam.size
  have hB_pos : 0 < B := by positivity
  set C : ℕ := Nat.ceil B
  have hC_pos : 1 ≤ C := Nat.ceil_pos.mpr hB_pos
  set N₁ : ℕ := C - 1
  rcases Nat.eq_zero_or_pos N₁ with hN₁_zero | hN₁_pos
  · have hC_eq : C = 1 := by omega
    rw [hC_eq, Nat.cast_one]
    exact one_le_codegreeThreshold lam
  · have hN₁_lt_C : N₁ < C := by omega
    have hN₁_lt_B : (N₁ : ℝ) < B := by
      by_contra! hge
      have hle : C ≤ N₁ := Nat.ceil_le.mpr hge
      omega
    have hlt_one :
        (N₁ : ℝ) * ((q : ℝ) + 1) * ((q : ℝ) / ((q : ℝ) + 1)) ^ lam.size < 1 := by
      have hfac_pos : 0 < ((q : ℝ) + 1) * ((q : ℝ) / ((q : ℝ) + 1)) ^ lam.size := by positivity
      have hB_inv : B * (((q : ℝ) + 1) * ((q : ℝ) / ((q : ℝ) + 1)) ^ lam.size) = 1 := by
        dsimp only [B]
        have hbase : (1 + 1 / (q : ℝ)) * ((q : ℝ) / ((q : ℝ) + 1)) = 1 := by
          field_simp [hq_pos.ne', hq1_pos.ne']
        calc
          ((q : ℝ) + 1)⁻¹ * (1 + 1 / (q : ℝ)) ^ lam.size *
              (((q : ℝ) + 1) * ((q : ℝ) / ((q : ℝ) + 1)) ^ lam.size)
            = (((q : ℝ) + 1)⁻¹ * ((q : ℝ) + 1)) *
                ((1 + 1 / (q : ℝ)) * ((q : ℝ) / ((q : ℝ) + 1))) ^ lam.size := by
                rw [mul_pow]
                ring
          _ = 1 := by rw [inv_mul_cancel₀ hq1_pos.ne', hbase, one_pow, mul_one]
      calc
        (N₁ : ℝ) * ((q : ℝ) + 1) * ((q : ℝ) / ((q : ℝ) + 1)) ^ lam.size
          = (N₁ : ℝ) * (((q : ℝ) + 1) * ((q : ℝ) / ((q : ℝ) + 1)) ^ lam.size) := by ring
        _ < B * (((q : ℝ) + 1) * ((q : ℝ) / ((q : ℝ) + 1)) ^ lam.size) :=
            mul_lt_mul_of_pos_right hN₁_lt_B hfac_pos
        _ = 1 := hB_inv
    have hchoos :
        IsLambdaChoosable (SimpleGraph.completeEquipartiteGraph (q + 1) N₁) lam :=
      isLambdaChoosable_completeEquipartiteGraph_of_lt_one hN₁_pos hlt_one
    have hcard : q ≤ Fintype.card (Fin (q + 1) × Fin N₁) := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      calc
        q ≤ q + 1 := Nat.le_succ q
        _ = (q + 1) * 1 := (Nat.mul_one (q + 1)).symm
        _ ≤ (q + 1) * N₁ := Nat.mul_le_mul_left (q + 1) hN₁_pos
    have hcodeg :
        N₁ ≤ minCodegree (SimpleGraph.completeEquipartiteGraph (q + 1) N₁) q := by
      rw [minCodegree_completeEquipartiteGraph_succ q hN₁_pos]
    have hstep :=
      coe_add_one_le_codegreeThreshold_of_isLambdaChoosable hcard hcodeg hchoos
    have hN₁_succ : N₁ + 1 = C := by omega
    rwa [hN₁_succ] at hstep

/-- Real lower bound on any finite upper bound `d` for $f(\lambda)$: if $f(\lambda) \le d$, then
$(q + 1)^{-1} (1 + 1 / q)^{|\lambda|} \le d$. -/
theorem inv_mul_one_add_one_div_pow_le_of_codegreeThreshold_le {lam : LambdaPartition} {d : ℕ}
    (hd : codegreeThreshold lam ≤ (d : ℕ∞)) :
    ((lam.numParts : ℝ) + 1)⁻¹ * (1 + 1 / (lam.numParts : ℝ)) ^ lam.size ≤ (d : ℝ) := by
  have hceil_enat := (ceil_le_codegreeThreshold lam).trans hd
  have hceil_nat :
      Nat.ceil (((lam.numParts : ℝ) + 1)⁻¹ * (1 + 1 / (lam.numParts : ℝ)) ^ lam.size) ≤ d :=
    Nat.cast_le.mp hceil_enat
  exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hceil_nat)

/-- Real lower bound when $f(\lambda) = d$:
$(q + 1)^{-1} (1 + 1 / q)^{|\lambda|} \le d$. -/
theorem inv_mul_one_add_one_div_pow_le_of_codegreeThreshold_eq {lam : LambdaPartition} {d : ℕ}
    (hd : codegreeThreshold lam = (d : ℕ∞)) :
    ((lam.numParts : ℝ) + 1)⁻¹ * (1 + 1 / (lam.numParts : ℝ)) ^ lam.size ≤ (d : ℝ) :=
  inv_mul_one_add_one_div_pow_le_of_codegreeThreshold_le hd.le

/-- Real `rpow` lower bound when $f(\lambda) = d$:
$(q + 1)^{-1} (1 + 1 / q)^{|\lambda|} \le d$ with real exponent `(lam.size : ℝ)`. -/
theorem inv_mul_one_add_one_div_rpow_le_of_codegreeThreshold_eq {lam : LambdaPartition} {d : ℕ}
    (hd : codegreeThreshold lam = (d : ℕ∞)) :
    ((lam.numParts : ℝ) + 1)⁻¹ * (1 + 1 / (lam.numParts : ℝ)) ^ (lam.size : ℝ) ≤ (d : ℝ) := by
  rw [Real.rpow_natCast]
  exact inv_mul_one_add_one_div_pow_le_of_codegreeThreshold_eq hd

/-- Asymptotic base-$2$ lower bound on any finite upper bound `d` for $f(\lambda)$: for every fixed
$q \ge 1$ and every $\varepsilon > 0$, there exists $M \in \mathbb{N}$ such that every partition
$\lambda$ with $q$ parts, $|\lambda| \ge M$, and $f(\lambda) \le d$ satisfies
$2^{(\log_2(1 + 1 / q) - \varepsilon) |\lambda|} \le d$. -/
theorem exists_two_rpow_logb_sub_le_of_codegreeThreshold_le {q : ℕ} (hq : 1 ≤ q) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ M : ℕ, ∀ lam : LambdaPartition, lam.numParts = q → M ≤ lam.size →
      ∀ d : ℕ, codegreeThreshold lam ≤ (d : ℕ∞) →
        (2 : ℝ) ^ ((Real.logb 2 (1 + 1 / (q : ℝ)) - ε) * (lam.size : ℝ)) ≤ (d : ℝ) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hq1_pos : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hden_pos : 0 < ε * Real.log 2 := mul_pos hε hlog2_pos
  let M : ℕ := Nat.ceil (Real.log ((q : ℝ) + 1) / (ε * Real.log 2))
  refine ⟨M, fun lam hnum hM d hd ↦ ?_⟩
  have hbase_pos : 0 < 1 + 1 / (q : ℝ) := by positivity
  have hM_real : Real.log ((q : ℝ) + 1) / (ε * Real.log 2) ≤ (lam.size : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hM)
  have hlog_le : Real.log ((q : ℝ) + 1) ≤ Real.log 2 * (ε * (lam.size : ℝ)) := by
    have hmul := (div_le_iff₀ hden_pos).mp hM_real
    linarith
  have hq1_le_rpow : (q : ℝ) + 1 ≤ (2 : ℝ) ^ (ε * (lam.size : ℝ)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_log hq1_pos]
    exact Real.exp_le_exp.mpr hlog_le
  have hrpow_neg_le : (2 : ℝ) ^ (-(ε * (lam.size : ℝ))) ≤ ((q : ℝ) + 1)⁻¹ := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    exact inv_anti₀ hq1_pos hq1_le_rpow
  have hlogb_part :
      (2 : ℝ) ^ (Real.logb 2 (1 + 1 / (q : ℝ)) * (lam.size : ℝ)) =
        (1 + 1 / (q : ℝ)) ^ lam.size := by
    rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hbase_pos,
      Real.rpow_natCast]
  have hsplit :
      (2 : ℝ) ^ ((Real.logb 2 (1 + 1 / (q : ℝ)) - ε) * (lam.size : ℝ)) =
        (2 : ℝ) ^ (-(ε * (lam.size : ℝ))) * (1 + 1 / (q : ℝ)) ^ lam.size := by
    have hexp :
        (Real.logb 2 (1 + 1 / (q : ℝ)) - ε) * (lam.size : ℝ) =
          -(ε * (lam.size : ℝ)) + Real.logb 2 (1 + 1 / (q : ℝ)) * (lam.size : ℝ) := by ring
    rw [hexp, Real.rpow_add (by norm_num : (0 : ℝ) < 2), hlogb_part]
  have hmain := inv_mul_one_add_one_div_pow_le_of_codegreeThreshold_le hd
  rw [hnum] at hmain
  calc
    (2 : ℝ) ^ ((Real.logb 2 (1 + 1 / (q : ℝ)) - ε) * (lam.size : ℝ))
      = (2 : ℝ) ^ (-(ε * (lam.size : ℝ))) * (1 + 1 / (q : ℝ)) ^ lam.size := hsplit
    _ ≤ ((q : ℝ) + 1)⁻¹ * (1 + 1 / (q : ℝ)) ^ lam.size :=
          mul_le_mul_of_nonneg_right hrpow_neg_le (by positivity)
    _ ≤ (d : ℝ) := hmain

/-- Asymptotic base-$2$ lower bound on the general codegree threshold: for every fixed $q \ge 1$
and every $\varepsilon > 0$, there exists $M \in \mathbb{N}$ such that every partition $\lambda$
with $q$ parts, $|\lambda| \ge M$, and $f(\lambda) = d$ satisfies
$2^{(\log_2(1 + 1 / q) - \varepsilon) |\lambda|} \le d$. -/
theorem exists_two_rpow_logb_sub_le_codegreeThreshold {q : ℕ} (hq : 1 ≤ q) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ M : ℕ, ∀ lam : LambdaPartition, lam.numParts = q → M ≤ lam.size →
      ∀ d : ℕ, codegreeThreshold lam = (d : ℕ∞) →
        (2 : ℝ) ^ ((Real.logb 2 (1 + 1 / (q : ℝ)) - ε) * (lam.size : ℝ)) ≤ (d : ℝ) := by
  obtain ⟨M, hM⟩ := exists_two_rpow_logb_sub_le_of_codegreeThreshold_le hq hε
  exact ⟨M, fun lam hnum hsize d hd ↦ hM lam hnum hsize d hd.le⟩

/-! ### Equal-part partition lower bounds -/

/-- Equal-part choosability criterion on $T_{q + 1}(N_2)$: for positive integers $k, q, N_2 \ge 1$
satisfying $(q + 1) N_2 \rho_q^k < 1$, the complete $(q + 1)$-partite graph $T_{q + 1}(N_2)$ is
$\{k \star q\}$-choosable. -/
theorem isLambdaChoosable_equalParts_completeEquipartiteGraph_of_lt_one {k q N₂ : ℕ}
    (hk : 1 ≤ k) (hq : 1 ≤ q) (hN₂ : 1 ≤ N₂)
    (hlt : ((q : ℝ) + 1) * (N₂ : ℝ) * rho q ^ k < 1) :
    IsLambdaChoosable (SimpleGraph.completeEquipartiteGraph (q + 1) N₂) (equalParts k q hk hq) := by
  classical
  rw [isLambdaChoosable_def]
  intro L hL
  set lam : LambdaPartition := equalParts k q hk hq
  have hnum : lam.numParts = q := numParts_equalParts k q hk hq
  let k_tup : Fin lam.numParts → ℕ := fun _ ↦ k
  have hk_tup : (List.ofFn k_tup : Multiset ℕ) = lam.parts := by
    rw [parts_equalParts, List.ofFn_const, hnum, Multiset.coe_replicate]
  obtain ⟨X₀, hdisj₀, _, hinter₀⟩ := hL.exists_finset_pools hk_tup
  let eFin : Fin q ≃ Fin lam.numParts := finCongr hnum.symm
  let X : Fin q → Finset ℕ := fun i ↦ X₀ (eFin i)
  have hdisj : Pairwise (fun i j ↦ Disjoint (X i) (X j)) := by
    intro i j hij
    exact hdisj₀ (eFin.injective.ne hij)
  have hinter : ∀ (v : Fin (q + 1) × Fin N₂) (i : Fin q), (L v ∩ X i).card = k := by
    intro v i
    exact hinter₀ v (eFin i)
  let Ω := ∀ i : Fin q, X i → Bool
  let W : Ω → ℝ := fun σ ↦ ∏ i : Fin q, poolBernWeight (rho q) (σ i)
  have hW_nonneg : ∀ σ : Ω, 0 ≤ W σ := by
    intro σ
    refine Finset.prod_nonneg fun i _ ↦ Finset.prod_nonneg fun c _ ↦ ?_
    split_ifs
    · exact (rho_pos hq).le
    · exact (one_sub_rho_pos hq).le
  have hsum_W : (∑ σ : Ω, W σ) = 1 := by
    have hpi :
        (Fintype.piFinset fun i : Fin q ↦ (Finset.univ : Finset (X i → Bool))) = Finset.univ :=
      Fintype.piFinset_univ
    have hfact :
        (∑ σ : Ω, W σ) = ∏ i : Fin q, ∑ f : X i → Bool, poolBernWeight (rho q) f := by
      simpa [W, hpi] using
        (Finset.prod_univ_sum (fun i : Fin q ↦ (Finset.univ : Finset (X i → Bool)))
          (fun i (f : X i → Bool) ↦ poolBernWeight (rho q) f)).symm
    rw [hfact]
    simp_rw [sum_poolBernWeight]
    simp
  let lbl : Ω → ℕ → Fin (q + 1) := fun σ c ↦
    if hc : ∃ i : Fin q, c ∈ X i then
      if σ hc.choose ⟨c, hc.choose_spec⟩ then 0 else hc.choose.succ
    else 0
  have hlbl_mem : ∀ (σ : Ω) {i : Fin q} {c : ℕ} (hci : c ∈ X i),
      lbl σ c = if σ i ⟨c, hci⟩ then 0 else i.succ := by
    intro σ i c hci
    have hc : ∃ j : Fin q, c ∈ X j := ⟨i, hci⟩
    have hchoose_eq : hc.choose = i := by
      by_contra hne
      exact Finset.disjoint_left.mp (hdisj hne) hc.choose_spec hci
    simp only [lbl, hc, ↓reduceDIte]
    have haux : ∀ (j : Fin q) (hcj : c ∈ X j), j = i →
        (if σ j ⟨c, hcj⟩ then (0 : Fin (q + 1)) else j.succ) =
          if σ i ⟨c, hci⟩ then 0 else i.succ := by
      rintro j _ rfl
      rfl
    exact haux hc.choose hc.choose_spec hchoose_eq
  let badPred : Ω → Fin (q + 1) × Fin N₂ → Prop :=
    fun σ v ↦ ∀ c ∈ L v, lbl σ c ≠ v.1
  have hprod_constrained : ∀ (T : Fin q → Finset ℕ) (hTX : ∀ i, T i ⊆ X i) (b₀ : Bool),
      (∑ σ : Ω, if (∀ i : Fin q, ∀ c : X i, (c : ℕ) ∈ T i → σ i c = b₀) then W σ else 0) =
        ∏ i : Fin q, (if b₀ then rho q else 1 - rho q) ^ (T i).card := by
    intro T hTX b₀
    let G : ∀ i : Fin q, (X i → Bool) → ℝ := fun i f ↦
      if (∀ c : X i, (c : ℕ) ∈ T i → f c = b₀) then poolBernWeight (rho q) f else 0
    have hind : ∀ σ : Ω,
        (if (∀ i : Fin q, ∀ c : X i, (c : ℕ) ∈ T i → σ i c = b₀) then W σ else 0) =
          ∏ i : Fin q, G i (σ i) := by
      intro σ
      split_ifs with hgood
      · refine Finset.prod_congr rfl fun i _ ↦ ?_
        dsimp only [G]
        exact (ite_eq_left_iff.mpr fun h ↦ absurd (hgood i) h).symm
      · push Not at hgood
        rcases hgood with ⟨i₀, c₀, hc₀T, hσc₀⟩
        symm
        refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
        dsimp only [G]
        rw [ite_eq_right_iff]
        intro hall
        exact absurd (hall c₀ hc₀T) hσc₀
    simp_rw [hind]
    have hpi :
        (Fintype.piFinset fun i : Fin q ↦ (Finset.univ : Finset (X i → Bool))) = Finset.univ :=
      Fintype.piFinset_univ
    have hfact : (∑ σ : Ω, ∏ i : Fin q, G i (σ i)) = ∏ i : Fin q, ∑ f : X i → Bool, G i f := by
      simpa [hpi] using
        (Finset.prod_univ_sum (fun i : Fin q ↦ (Finset.univ : Finset (X i → Bool))) G).symm
    rw [hfact]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    exact sum_poolBernWeight_constrained (rho q) (hTX i) b₀
  have hbad_weight_le : ∀ v : Fin (q + 1) × Fin N₂,
      (∑ σ : Ω, if badPred σ v then W σ else 0) ≤ rho q ^ k := by
    rintro ⟨j, x⟩
    refine Fin.cases ?_ (fun i₀ ↦ ?_) j
    · let T : Fin q → Finset ℕ := fun i ↦ L (0, x) ∩ X i
      have hTX : ∀ i, T i ⊆ X i := fun i ↦ Finset.inter_subset_right
      have himp : ∀ σ : Ω, badPred σ (0, x) →
          ∀ i : Fin q, ∀ c : X i, (c : ℕ) ∈ T i → σ i c = false := by
        intro σ hbad i ⟨c, hci⟩ hcT
        have hcL : c ∈ L (0, x) := (Finset.mem_inter.mp hcT).1
        have hne0 : lbl σ c ≠ 0 := hbad c hcL
        rw [hlbl_mem σ hci] at hne0
        cases hval : σ i ⟨c, hci⟩
        · rfl
        · simp [hval] at hne0
      have hle_sum :
          (∑ σ : Ω, if badPred σ (0, x) then W σ else 0) ≤
            ∑ σ : Ω,
              if (∀ i : Fin q, ∀ c : X i, (c : ℕ) ∈ T i → σ i c = false) then W σ else 0 := by
        refine Finset.sum_le_sum fun σ _ ↦ ?_
        split_ifs with hb hc
        · exact le_rfl
        · exact False.elim (hc (himp σ hb))
        · exact hW_nonneg σ
        · exact le_rfl
      refine hle_sum.trans_eq ?_
      rw [hprod_constrained T hTX false]
      simp_rw [Bool.false_eq_true, ite_false, T, hinter (0, x)]
      rw [Finset.prod_const, Finset.card_fin, ← pow_mul, mul_comm, pow_mul,
        ← rho_eq_one_sub_pow hq]
    · let T : Fin q → Finset ℕ := fun i ↦ if i = i₀ then L (i₀.succ, x) ∩ X i else ∅
      have hTX : ∀ i, T i ⊆ X i := by
        intro i
        dsimp only [T]
        split_ifs
        · exact Finset.inter_subset_right
        · exact Finset.empty_subset _
      have himp : ∀ σ : Ω, badPred σ (i₀.succ, x) →
          ∀ i : Fin q, ∀ c : X i, (c : ℕ) ∈ T i → σ i c = true := by
        intro σ hbad i ⟨c, hci⟩ hcT
        dsimp only [T] at hcT
        split_ifs at hcT with hi
        · subst hi
          have hcL : c ∈ L (i.succ, x) := (Finset.mem_inter.mp hcT).1
          have hne : lbl σ c ≠ i.succ := hbad c hcL
          rw [hlbl_mem σ hci] at hne
          cases hval : σ i ⟨c, hci⟩
          · simp [hval] at hne
          · rfl
        · exact False.elim (Finset.notMem_empty c hcT)
      have hle_sum :
          (∑ σ : Ω, if badPred σ (i₀.succ, x) then W σ else 0) ≤
            ∑ σ : Ω,
              if (∀ i : Fin q, ∀ c : X i, (c : ℕ) ∈ T i → σ i c = true) then W σ else 0 := by
        refine Finset.sum_le_sum fun σ _ ↦ ?_
        split_ifs with hb hc
        · exact le_rfl
        · exact False.elim (hc (himp σ hb))
        · exact hW_nonneg σ
        · exact le_rfl
      refine hle_sum.trans_eq ?_
      rw [hprod_constrained T hTX true]
      simp only [ite_true]
      rw [Finset.prod_eq_single i₀]
      · simp [T, hinter (i₀.succ, x) i₀]
      · intro i _ hi
        simp [T, hi]
      · intro hi₀
        exact False.elim (hi₀ (Finset.mem_univ i₀))
  have huniv_ne : (Finset.univ : Finset (Fin (q + 1) × Fin N₂)).Nonempty :=
    ⟨(0, ⟨0, hN₂⟩), Finset.mem_univ _⟩
  have hN₂_pos : (0 : ℝ) < (N₂ : ℝ) := by exact_mod_cast hN₂
  have hcard_pos : (0 : ℝ) < ((q : ℝ) + 1) * (N₂ : ℝ) := by positivity
  have hrho_lt : rho q ^ k < 1 / (((q : ℝ) + 1) * (N₂ : ℝ)) :=
    (lt_div_iff₀' hcard_pos).mpr hlt
  have htotal_lt :
      (∑ v : Fin (q + 1) × Fin N₂, ∑ σ : Ω, if badPred σ v then W σ else 0) < 1 := by
    calc
      (∑ v : Fin (q + 1) × Fin N₂, ∑ σ : Ω, if badPred σ v then W σ else 0)
        < ∑ _v : Fin (q + 1) × Fin N₂, (1 / (((q : ℝ) + 1) * (N₂ : ℝ))) :=
            Finset.sum_lt_sum_of_nonempty huniv_ne fun v _ ↦ (hbad_weight_le v).trans_lt hrho_lt
      _ = (((q + 1) * N₂ : ℕ) : ℝ) * (1 / (((q : ℝ) + 1) * (N₂ : ℝ))) := by
            simp [Finset.sum_const, Fintype.card_prod]
      _ = 1 := by
            push_cast
            exact mul_one_div_cancel hcard_pos.ne'
  have hex_good : ∃ σ : Ω, ∀ v : Fin (q + 1) × Fin N₂, ¬ badPred σ v := by
    by_contra! hall_bad
    have hle_each : ∀ σ : Ω,
        W σ ≤ ∑ v : Fin (q + 1) × Fin N₂, if badPred σ v then W σ else 0 := by
      intro σ
      obtain ⟨v, hv⟩ := hall_bad σ
      calc
        W σ = (if badPred σ v then W σ else 0) :=
              (ite_eq_left_iff.mpr fun h ↦ absurd hv h).symm
        _ ≤ ∑ w : Fin (q + 1) × Fin N₂, if badPred σ w then W σ else 0 :=
              Finset.single_le_sum (f := fun w ↦ if badPred σ w then W σ else 0)
                (fun w _ ↦ by split_ifs <;> [exact hW_nonneg σ; exact le_rfl])
                (Finset.mem_univ v)
    have h1_le :
        (1 : ℝ) ≤ ∑ v : Fin (q + 1) × Fin N₂, ∑ σ : Ω, if badPred σ v then W σ else 0 := by
      calc
        (1 : ℝ) = ∑ σ : Ω, W σ := hsum_W.symm
        _ ≤ ∑ σ : Ω, ∑ v : Fin (q + 1) × Fin N₂, if badPred σ v then W σ else 0 :=
              Finset.sum_le_sum fun σ _ ↦ hle_each σ
        _ = ∑ v : Fin (q + 1) × Fin N₂, ∑ σ : Ω, if badPred σ v then W σ else 0 :=
              Finset.sum_comm
    linarith
  obtain ⟨σ, hσ⟩ := hex_good
  refine hasListColoring_completeEquipartiteGraph_of_label (lbl σ) fun v ↦ ?_
  have hnv := hσ v
  dsimp only [badPred] at hnv
  push Not at hnv
  exact hnv

/-- Equal-part codegree threshold lower bound (`zpow` form): for positive integers $k, q \ge 1$,
$\lceil \rho_q^{-k} / (q + 1) \rceil \le f(\{k \star q\})$. -/
theorem ceil_rho_inv_pow_le_codegreeThreshold_equalParts {k q : ℕ} (hk : 1 ≤ k) (hq : 1 ≤ q) :
    ((Nat.ceil ((rho q) ^ (-(k : ℤ)) / ((q : ℝ) + 1)) : ℕ) : ℕ∞) ≤
      codegreeThreshold (equalParts k q hk hq) := by
  have hrho_pos : 0 < rho q := rho_pos hq
  have hq1_pos : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  set B : ℝ := (rho q) ^ (-(k : ℤ)) / ((q : ℝ) + 1)
  have hB_pos : 0 < B := div_pos (zpow_pos hrho_pos _) hq1_pos
  set C : ℕ := Nat.ceil B
  have hC_pos : 1 ≤ C := Nat.ceil_pos.mpr hB_pos
  set N₂ : ℕ := C - 1
  rcases Nat.eq_zero_or_pos N₂ with hN₂_zero | hN₂_pos
  · have hC_eq : C = 1 := by omega
    rw [hC_eq, Nat.cast_one]
    exact one_le_codegreeThreshold (equalParts k q hk hq)
  · have hN₂_lt_B : (N₂ : ℝ) < B := by
      by_contra! hge
      have hle : C ≤ N₂ := Nat.ceil_le.mpr hge
      omega
    have hlt_one : ((q : ℝ) + 1) * (N₂ : ℝ) * rho q ^ k < 1 := by
      have hzpow : (rho q) ^ (-(k : ℤ)) = (rho q ^ k)⁻¹ := by
        rw [zpow_neg, zpow_natCast]
      have hpow_pos : 0 < rho q ^ k := pow_pos hrho_pos k
      have hfac_pos : 0 < ((q : ℝ) + 1) * rho q ^ k := mul_pos hq1_pos hpow_pos
      have hB_inv : B * (((q : ℝ) + 1) * rho q ^ k) = 1 := by
        dsimp only [B]
        rw [hzpow]
        field_simp [hq1_pos.ne', hpow_pos.ne']
      calc
        ((q : ℝ) + 1) * (N₂ : ℝ) * rho q ^ k
          = (N₂ : ℝ) * (((q : ℝ) + 1) * rho q ^ k) := by ring
        _ < B * (((q : ℝ) + 1) * rho q ^ k) := mul_lt_mul_of_pos_right hN₂_lt_B hfac_pos
        _ = 1 := hB_inv
    have hchoos :=
      isLambdaChoosable_equalParts_completeEquipartiteGraph_of_lt_one hk hq hN₂_pos hlt_one
    have hcard :
        (equalParts k q hk hq).numParts ≤ Fintype.card (Fin (q + 1) × Fin N₂) := by
      rw [numParts_equalParts, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      calc
        q ≤ q + 1 := Nat.le_succ q
        _ = (q + 1) * 1 := (Nat.mul_one (q + 1)).symm
        _ ≤ (q + 1) * N₂ := Nat.mul_le_mul_left (q + 1) hN₂_pos
    have hcodeg :
        N₂ ≤ minCodegree (SimpleGraph.completeEquipartiteGraph (q + 1) N₂)
          (equalParts k q hk hq).numParts := by
      rw [numParts_equalParts, minCodegree_completeEquipartiteGraph_succ q hN₂_pos]
    have hstep :=
      coe_add_one_le_codegreeThreshold_of_isLambdaChoosable hcard hcodeg hchoos
    have hN₂_succ : N₂ + 1 = C := by omega
    rwa [hN₂_succ] at hstep

/-- Equal-part codegree threshold lower bound (`(rho q ^ k)⁻¹` form): for $k, q \ge 1$,
$\lceil (\rho_q^k)^{-1} / (q + 1) \rceil \le f(\{k \star q\})$. -/
theorem ceil_inv_rho_pow_div_le_codegreeThreshold_equalParts {k q : ℕ} (hk : 1 ≤ k)
    (hq : 1 ≤ q) :
    ((Nat.ceil ((rho q ^ k)⁻¹ / ((q : ℝ) + 1)) : ℕ) : ℕ∞) ≤
      codegreeThreshold (equalParts k q hk hq) := by
  have heq : (rho q ^ k)⁻¹ = (rho q) ^ (-(k : ℤ)) := by
    rw [zpow_neg, zpow_natCast]
  rw [heq]
  exact ceil_rho_inv_pow_le_codegreeThreshold_equalParts hk hq

/-- Equal-part codegree threshold lower bound (`rpow` form): for $k, q \ge 1$,
$\lceil \rho_q^{-k} / (q + 1) \rceil \le f(\{k \star q\})$ with real exponent `-(k : ℝ)`. -/
theorem ceil_rho_rpow_neg_div_le_codegreeThreshold_equalParts {k q : ℕ} (hk : 1 ≤ k)
    (hq : 1 ≤ q) :
    ((Nat.ceil ((rho q) ^ (-(k : ℝ)) / ((q : ℝ) + 1)) : ℕ) : ℕ∞) ≤
      codegreeThreshold (equalParts k q hk hq) := by
  have heq : (rho q) ^ (-(k : ℝ)) = (rho q) ^ (-(k : ℤ)) := by
    rw [← Int.cast_natCast k, ← Int.cast_neg, Real.rpow_intCast]
  rw [heq]
  exact ceil_rho_inv_pow_le_codegreeThreshold_equalParts hk hq

/-- Real lower bound on any finite upper bound `d` for $f(\{k \star q\})$ (`zpow` form):
$\rho_q^{-k} / (q + 1) \le d$. -/
theorem rho_zpow_neg_div_le_of_codegreeThreshold_equalParts_le {k q d : ℕ} (hk : 1 ≤ k)
    (hq : 1 ≤ q) (hd : codegreeThreshold (equalParts k q hk hq) ≤ (d : ℕ∞)) :
    (rho q) ^ (-(k : ℤ)) / ((q : ℝ) + 1) ≤ (d : ℝ) := by
  have hceil_enat := (ceil_rho_inv_pow_le_codegreeThreshold_equalParts hk hq).trans hd
  have hceil_nat : Nat.ceil ((rho q) ^ (-(k : ℤ)) / ((q : ℝ) + 1)) ≤ d :=
    Nat.cast_le.mp hceil_enat
  exact (Nat.le_ceil _).trans (by exact_mod_cast hceil_nat)

/-- Real lower bound when $f(\{k \star q\}) = d$ (`zpow` form):
$\rho_q^{-k} / (q + 1) \le d$. -/
theorem rho_zpow_neg_div_le_of_codegreeThreshold_equalParts_eq {k q d : ℕ} (hk : 1 ≤ k)
    (hq : 1 ≤ q) (hd : codegreeThreshold (equalParts k q hk hq) = (d : ℕ∞)) :
    (rho q) ^ (-(k : ℤ)) / ((q : ℝ) + 1) ≤ (d : ℝ) :=
  rho_zpow_neg_div_le_of_codegreeThreshold_equalParts_le hk hq hd.le

/-- Real lower bound when $f(\{k \star q\}) = d$ (`(rho q ^ k)⁻¹` form):
$(\rho_q^k)^{-1} / (q + 1) \le d$. -/
theorem inv_rho_pow_div_le_of_codegreeThreshold_equalParts_eq {k q d : ℕ} (hk : 1 ≤ k)
    (hq : 1 ≤ q) (hd : codegreeThreshold (equalParts k q hk hq) = (d : ℕ∞)) :
    (rho q ^ k)⁻¹ / ((q : ℝ) + 1) ≤ (d : ℝ) := by
  have heq : (rho q ^ k)⁻¹ = (rho q) ^ (-(k : ℤ)) := by
    rw [zpow_neg, zpow_natCast]
  rw [heq]
  exact rho_zpow_neg_div_le_of_codegreeThreshold_equalParts_eq hk hq hd

/-- Real lower bound when $f(\{k \star q\}) = d$ (`rpow` form):
$\rho_q^{-k} / (q + 1) \le d$ with real exponent `-(k : ℝ)`. -/
theorem rho_rpow_neg_div_le_of_codegreeThreshold_equalParts_eq {k q d : ℕ} (hk : 1 ≤ k)
    (hq : 1 ≤ q) (hd : codegreeThreshold (equalParts k q hk hq) = (d : ℕ∞)) :
    (rho q) ^ (-(k : ℝ)) / ((q : ℝ) + 1) ≤ (d : ℝ) := by
  have heq : (rho q) ^ (-(k : ℝ)) = (rho q) ^ (-(k : ℤ)) := by
    rw [← Int.cast_natCast k, ← Int.cast_neg, Real.rpow_intCast]
  rw [heq]
  exact rho_zpow_neg_div_le_of_codegreeThreshold_equalParts_eq hk hq hd

/-- Asymptotic lower bound on any finite upper bound `d` for $f(\{k \star q\})$: for every fixed
$q \ge 1$ and every $\varepsilon > 0$, there exists $K_0 \ge 1$ such that for all $k \ge K_0$,
$f(\{k \star q\}) \le d$ implies $\rho_q^{-(1 - \varepsilon) k} \le d$. -/
theorem exists_rho_rpow_neg_one_sub_le_of_codegreeThreshold_equalParts_le {q : ℕ} (hq : 1 ≤ q)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K₀ : ℕ, 1 ≤ K₀ ∧ ∀ k : ℕ, ∀ hk : 1 ≤ k, K₀ ≤ k →
      ∀ d : ℕ, codegreeThreshold (equalParts k q hk hq) ≤ (d : ℕ∞) →
        (rho q) ^ (-(1 - ε) * (k : ℝ)) ≤ (d : ℝ) := by
  have hrho_pos : 0 < rho q := rho_pos hq
  have hlog_pos : 0 < Real.log (1 / rho q) := log_one_div_rho_pos hq
  have hq1_pos : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  have hden_pos : 0 < ε * Real.log (1 / rho q) := mul_pos hε hlog_pos
  let K₀ : ℕ := max 1 (Nat.ceil (Real.log ((q : ℝ) + 1) / (ε * Real.log (1 / rho q))))
  refine ⟨K₀, le_max_left _ _, fun k hk hK₀ d hd ↦ ?_⟩
  have hceil_le : Nat.ceil (Real.log ((q : ℝ) + 1) / (ε * Real.log (1 / rho q))) ≤ k :=
    (le_max_right _ _).trans hK₀
  have hk_real : Real.log ((q : ℝ) + 1) / (ε * Real.log (1 / rho q)) ≤ (k : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hceil_le)
  have hmul : Real.log ((q : ℝ) + 1) ≤ (k : ℝ) * (ε * Real.log (1 / rho q)) :=
    (div_le_iff₀ hden_pos).mp hk_real
  have hlog_inv : Real.log (1 / rho q) = -Real.log (rho q) := by
    rw [one_div, Real.log_inv]
  have hexp_le : Real.log (rho q) * (ε * (k : ℝ)) ≤ Real.log (((q : ℝ) + 1)⁻¹) := by
    rw [hlog_inv] at hmul
    rw [Real.log_inv]
    have hring : (k : ℝ) * (ε * -Real.log (rho q)) = -(Real.log (rho q) * (ε * (k : ℝ))) := by
      ring
    linarith
  have hrpow_eps_le : (rho q) ^ (ε * (k : ℝ)) ≤ ((q : ℝ) + 1)⁻¹ := by
    rw [Real.rpow_def_of_pos hrho_pos, ← Real.exp_log (inv_pos.mpr hq1_pos)]
    exact Real.exp_le_exp.mpr hexp_le
  have hsplit :
      (rho q) ^ (-(1 - ε) * (k : ℝ)) =
        (rho q) ^ (-(k : ℤ)) * (rho q) ^ (ε * (k : ℝ)) := by
    have hexp : -(1 - ε) * (k : ℝ) = -(k : ℝ) + ε * (k : ℝ) := by ring
    have hz : (rho q) ^ (-(k : ℝ)) = (rho q) ^ (-(k : ℤ)) := by
      rw [← Int.cast_natCast k, ← Int.cast_neg, Real.rpow_intCast]
    rw [hexp, Real.rpow_add hrho_pos, hz]
  have hmain := rho_zpow_neg_div_le_of_codegreeThreshold_equalParts_le hk hq hd
  calc
    (rho q) ^ (-(1 - ε) * (k : ℝ))
      = (rho q) ^ (-(k : ℤ)) * (rho q) ^ (ε * (k : ℝ)) := hsplit
    _ ≤ (rho q) ^ (-(k : ℤ)) * ((q : ℝ) + 1)⁻¹ :=
          mul_le_mul_of_nonneg_left hrpow_eps_le (zpow_pos hrho_pos _).le
    _ = (rho q) ^ (-(k : ℤ)) / ((q : ℝ) + 1) := (div_eq_mul_inv _ _).symm
    _ ≤ (d : ℝ) := hmain

/-- Asymptotic lower bound on the equal-part codegree threshold: for every fixed $q \ge 1$ and
every $\varepsilon > 0$, there exists $K_0 \ge 1$ such that for all $k \ge K_0$ and all
$d \in \mathbb{N}$ with $f(\{k \star q\}) = d$, $\rho_q^{-(1 - \varepsilon) k} \le d$. -/
theorem exists_rho_rpow_neg_one_sub_le_codegreeThreshold_equalParts {q : ℕ} (hq : 1 ≤ q)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K₀ : ℕ, ∃ hK₀ : 1 ≤ K₀, ∀ k : ℕ, ∀ hk : K₀ ≤ k,
      ∀ d : ℕ, codegreeThreshold (equalParts k q (le_trans hK₀ hk) hq) = (d : ℕ∞) →
        (rho q) ^ (-(1 - ε) * (k : ℝ)) ≤ (d : ℝ) := by
  obtain ⟨K₀, hK₀, hbound⟩ :=
    exists_rho_rpow_neg_one_sub_le_of_codegreeThreshold_equalParts_le hq hε
  exact ⟨K₀, hK₀, fun k hk d hd ↦ hbound k (le_trans hK₀ hk) hk d hd.le⟩

/-! ### Combined four-part lower-threshold theorem -/

/-- Combined complete-multipartite lower-threshold theorem:
1. For any partition $\lambda$ with $q$ parts and any integer $N_1 \ge 1$ satisfying
   $N_1 (q + 1) (q / (q + 1))^{|\lambda|} < 1$, $T_{q + 1}(N_1)$ is $\lambda$-choosable.
2. Every partition $\lambda$ with $q$ parts satisfies
   $f(\lambda) \ge \lceil (q + 1)^{-1} (1 + 1 / q)^{|\lambda|} \rceil$.
3. For any integers $k, q, N_2 \ge 1$ satisfying $(q + 1) N_2 \rho_q^k < 1$, $T_{q + 1}(N_2)$ is
   $\{k \star q\}$-choosable.
4. For any integers $k, q \ge 1$,
   $f(\{k \star q\}) \ge \lceil \rho_q^{-k} / (q + 1) \rceil$. -/
theorem prop_lower_threshold :
    (∀ (lam : LambdaPartition) (N₁ : ℕ), 1 ≤ N₁ →
      (N₁ : ℝ) * ((lam.numParts : ℝ) + 1) *
        ((lam.numParts : ℝ) / ((lam.numParts : ℝ) + 1)) ^ lam.size < 1 →
      IsLambdaChoosable (SimpleGraph.completeEquipartiteGraph (lam.numParts + 1) N₁) lam) ∧
    (∀ lam : LambdaPartition,
      ((Nat.ceil (((lam.numParts : ℝ) + 1)⁻¹ *
        (1 + 1 / (lam.numParts : ℝ)) ^ lam.size) : ℕ) : ℕ∞) ≤ codegreeThreshold lam) ∧
    (∀ (k q N₂ : ℕ) (hk : 1 ≤ k) (hq : 1 ≤ q), 1 ≤ N₂ →
      ((q : ℝ) + 1) * (N₂ : ℝ) * rho q ^ k < 1 →
      IsLambdaChoosable (SimpleGraph.completeEquipartiteGraph (q + 1) N₂)
        (equalParts k q hk hq)) ∧
    (∀ (k q : ℕ) (hk : 1 ≤ k) (hq : 1 ≤ q),
      ((Nat.ceil ((rho q) ^ (-(k : ℤ)) / ((q : ℝ) + 1)) : ℕ) : ℕ∞) ≤
        codegreeThreshold (equalParts k q hk hq)) :=
  ⟨fun _ _ hN₁ hlt ↦ isLambdaChoosable_completeEquipartiteGraph_of_lt_one hN₁ hlt,
   ceil_le_codegreeThreshold,
   fun _ _ _ hk hq hN₂ hlt ↦
     isLambdaChoosable_equalParts_completeEquipartiteGraph_of_lt_one hk hq hN₂ hlt,
   fun _ _ hk hq ↦ ceil_rho_inv_pow_le_codegreeThreshold_equalParts hk hq⟩

end Papers.arxiv_2608_16740

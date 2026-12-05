module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ayush Basu, Christian Reiher, Vojtěch Rödl, Mathias Schacht,
"Regularity method for hypergraphs with 4-cycle-free links", arXiv:2608.24740 (v1),
https://arxiv.org/abs/2608.24740v1. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Papers.arxiv_2608_24740.BipartiteRegularity
public import Papers.arxiv_2608_24740.GraphRegularity
public import Papers.arxiv_2608_24740.TriadPartitions

import PaperLib.Combinatorics.HypergraphRegularity.PolyadicSampling
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bipartite Slicing Lemma and Step 3 Equitable Density Slicing

This module formalizes the bipartite slicing lemma (`slicingBound`, `bipartite_slicing_lemma`),
equal-density slicing of complete bipartite graphs (`completeSlicingBound`,
`complete_bipartite_slicing`), and the Step 3 perfect slicing refinement (`badSlices`,
`step3MinPartSize`, `step3_slicing`) for `arXiv:2608.24740v1`
(`sparse-removal.tex`), proved under standard Lean axioms.

## Main declarations

- **Bipartite slicing lemma**: `slicingBound`, `slicingBound_def`, `one_le_slicingBound`,
  `le_slicingBound_self`, `bipartite_slicing_lemma`, `completeSlicingBound`,
  `completeSlicingBound_def`, `one_le_completeSlicingBound`, and `complete_bipartite_slicing`.
- **Step 3 refinement**: `badSlices`, `badSlices_def`, `mem_badSlices_iff`, `badSlices_comm`,
  `step3MinPartSize`, `step3MinPartSize_def`, `one_le_step3MinPartSize`, `step3_slicing`, and
  `step3_slicing_reg2Pairs`.

## Source correspondence

- Section 6 (`sparse-removal.tex`, lines 1889–1914 and 2173–2325):
  - Fact 6.12: `slicingBound`, `bipartite_slicing_lemma`.
  - Complete-bipartite equal-density partition (line 2189): `completeSlicingBound`,
    `complete_bipartite_slicing`.
  - Fact 6.8: `badSlices`, `step3MinPartSize`, `step3_slicing`,
    `step3_slicing_reg2Pairs`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_24740

open Finset

/-! ### 1. Probabilistic Bipartite Slicing and Fact 6.12 -/

section SlicingLemma

/-- Minimum part size `m₀(ε, ℓ)` for the bipartite slicing lemma. -/
noncomputable def slicingBound (ε : ℝ) (ℓ : ℕ) : ℕ :=
  max (max 1 ℓ)
    ⌈8 * ((ℓ + 2 : ℕ) : ℝ) / (min (ε / 4) (1 / (2 * ((ℓ + 1 : ℕ) : ℝ) ^ 2))) ^ 2⌉₊

/-- Explicit formula for `slicingBound ε ℓ`. -/
theorem slicingBound_def (ε : ℝ) (ℓ : ℕ) :
    slicingBound ε ℓ =
      max (max 1 ℓ)
        ⌈8 * ((ℓ + 2 : ℕ) : ℝ) / (min (ε / 4) (1 / (2 * ((ℓ + 1 : ℕ) : ℝ) ^ 2))) ^ 2⌉₊ := by
  rfl

/-- `slicingBound ε ℓ` is always at least `1`. -/
theorem one_le_slicingBound (ε : ℝ) (ℓ : ℕ) : 1 ≤ slicingBound ε ℓ := by
  rw [slicingBound_def]
  exact (le_max_left 1 ℓ).trans (le_max_left _ _)

/-- `slicingBound ε ℓ` is at least `ℓ`. -/
theorem le_slicingBound_self (ε : ℝ) (ℓ : ℕ) : ℓ ≤ slicingBound ε ℓ := by
  rw [slicingBound_def]
  exact (le_max_right 1 ℓ).trans (le_max_left _ _)

/-- Minimum part size for slicing a complete bipartite graph into `ℓ` pieces of error `ε`. -/
noncomputable def completeSlicingBound (ε : ℝ) (ℓ : ℕ) : ℕ :=
  max 1 ⌈8 * ((ℓ + 2 : ℕ) : ℝ) / (min ε 1) ^ 2⌉₊

/-- Explicit formula for `completeSlicingBound ε ℓ`. -/
theorem completeSlicingBound_def (ε : ℝ) (ℓ : ℕ) :
    completeSlicingBound ε ℓ = max 1 ⌈8 * ((ℓ + 2 : ℕ) : ℝ) / (min ε 1) ^ 2⌉₊ := by
  rfl

/-- `completeSlicingBound ε ℓ` is always at least `1`. -/
theorem one_le_completeSlicingBound (ε : ℝ) (ℓ : ℕ) : 1 ≤ completeSlicingBound ε ℓ := by
  rw [completeSlicingBound_def]
  exact le_max_left _ _

private theorem sum_union_le_of_nonneg {α : Type*} [DecidableEq α] {s t : Finset α} {f : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) : (∑ x ∈ s ∪ t, f x) ≤ (∑ x ∈ s, f x) + ∑ x ∈ t, f x := by
  have h := sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have h0 : 0 ≤ ∑ x ∈ s ∩ t, f x := sum_nonneg fun x _ ↦ hf x
  linarith

private theorem sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β] {s : Finset α}
    {t : α → Finset β} {f : β → ℝ} (hf : ∀ x, 0 ≤ f x) :
    (∑ x ∈ s.biUnion t, f x) ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [biUnion_insert, sum_insert ha]
    exact (sum_union_le_of_nonneg hf).trans (add_le_add le_rfl ih)

private def pairColorSlice {V : Type*} {L : ℕ} (F : SimpleGraph V) (V₁ V₂ : Finset V)
    (φ : ↥(V₁ ×ˢ V₂) → Fin L) (c : Fin L) : SimpleGraph V where
  Adj u v := F.Adj u v ∧
    ((∃ h : (u, v) ∈ V₁ ×ˢ V₂, φ ⟨(u, v), h⟩ = c) ∨
      (∃ h : (v, u) ∈ V₁ ×ˢ V₂, φ ⟨(v, u), h⟩ = c))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ F.loopless.irrefl _ h.1⟩

private theorem pairColorSlice_le {V : Type*} {L : ℕ} (F : SimpleGraph V) (V₁ V₂ : Finset V)
    (φ : ↥(V₁ ×ˢ V₂) → Fin L) (c : Fin L) :
    pairColorSlice F V₁ V₂ φ c ≤ F :=
  fun _ _ h ↦ h.1

private theorem pairColorSlice_adj_of_mem {V : Type*} {L : ℕ} {F : SimpleGraph V}
    {V₁ V₂ : Finset V} (hdisj : Disjoint V₁ V₂) (φ : ↥(V₁ ×ˢ V₂) → Fin L) (c : Fin L)
    {u v : V} (hu : u ∈ V₁) (hv : v ∈ V₂) :
    (pairColorSlice F V₁ V₂ φ c).Adj u v ↔
      F.Adj u v ∧ φ ⟨(u, v), mk_mem_product hu hv⟩ = c := by
  have hnot_swap : (v, u) ∉ V₁ ×ˢ V₂ := fun hvu ↦
    disjoint_left.mp hdisj (mem_product.mp hvu).1 hv
  constructor
  · rintro ⟨hadj, ⟨_, hφ⟩ | ⟨hvu, _⟩⟩
    · exact ⟨hadj, hφ⟩
    · exact absurd hvu hnot_swap
  · rintro ⟨hadj, hφ⟩
    exact ⟨hadj, Or.inl ⟨mk_mem_product hu hv, hφ⟩⟩

private theorem pairColorSlice_disjoint {V : Type*} {L : ℕ} (F : SimpleGraph V)
    {V₁ V₂ : Finset V} (hdisj : Disjoint V₁ V₂) (φ : ↥(V₁ ×ˢ V₂) → Fin L) :
    Pairwise fun c₁ c₂ : Fin L ↦
      Disjoint (pairColorSlice F V₁ V₂ φ c₁) (pairColorSlice F V₁ V₂ φ c₂) := by
  intro c₁ c₂ hne
  rw [SimpleGraph.disjoint_left]
  intro u v h₁ h₂
  apply hne
  rcases h₁.2 with ⟨huv, hc₁⟩ | ⟨hvu, hc₁⟩
  · rcases h₂.2 with ⟨_, hc₂⟩ | ⟨hvu, _⟩
    · exact hc₁.symm.trans hc₂
    · exact absurd (mem_product.mp hvu).1
        (disjoint_right.mp hdisj (mem_product.mp huv).2)
  · rcases h₂.2 with ⟨huv, _⟩ | ⟨_, hc₂⟩
    · exact absurd (mem_product.mp huv).1
        (disjoint_right.mp hdisj (mem_product.mp hvu).2)
    · exact hc₁.symm.trans hc₂

private theorem exists_random_bipartite_slices {V : Type*} {L m : ℕ} {η : ℝ}
    (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hsize : (1 : ℝ) + (L : ℝ) + (2 * m : ℕ) < η ^ 2 * (m : ℝ) ^ 2 / 2)
    (F : SimpleGraph V) {V₁ V₂ : Finset V} (hdisj : Disjoint V₁ V₂)
    (hV₁ : #V₁ = m) (hV₂ : #V₂ = m)
    (p : Fin L → ℝ) (hp0 : ∀ c, 0 ≤ p c) (hp1 : ∑ c : Fin L, p c = 1) :
    ∃ G_slice : Fin L → SimpleGraph V,
      (∀ c, G_slice c ≤ F) ∧
      Pairwise (fun c₁ c₂ ↦ Disjoint (G_slice c₁) (G_slice c₂)) ∧
      (∀ u ∈ V₁, ∀ v ∈ V₂, F.Adj u v ↔ ∃ c, (G_slice c).Adj u v) ∧
      (∀ (c : Fin L), ∀ X' ⊆ V₁, ∀ Y' ⊆ V₂,
        |(bipEdgeCount (G_slice c) X' Y' : ℝ) - p c * (bipEdgeCount F X' Y' : ℝ)| <
          η * (m : ℝ) ^ 2) := by
  classical
  let K := ↥(V₁ ×ˢ V₂)
  have hcardK : Fintype.card K = m ^ 2 := by
    rw [Fintype.card_coe, card_product, hV₁, hV₂, sq]
  let μ : K → Fin L → ℝ := fun _ c ↦ p c
  have hμ0 : ∀ e c, 0 ≤ μ e c := fun _ c ↦ hp0 c
  have hμ1 : ∀ e, ∑ c : Fin L, μ e c = 1 := fun _ ↦ hp1
  let W : (K → Fin L) → ℝ := fun φ ↦ ∏ e : K, μ e (φ e)
  have hW_sum : (∑ φ : K → Fin L, W φ) = 1 := by
    rw [← Fintype.prod_sum]
    exact prod_eq_one fun e _ ↦ hμ1 e
  have hW0 : ∀ φ, 0 ≤ W φ := fun φ ↦ prod_nonneg fun e _ ↦ hμ0 e (φ e)
  let ev (c : Fin L) (X' Y' : Finset V) (e : K) (b : Fin L) : Prop :=
    (e.1.1 ∈ X' ∧ e.1.2 ∈ Y' ∧ F.Adj e.1.1 e.1.2) ∧ b = c
  let badEvent (c : Fin L) (XY : Finset V × Finset V) : Finset (K → Fin L) :=
    let p_ev : K → ℝ := fun e ↦ ∑ b ∈ univ.filter (ev c XY.1 XY.2 e), μ e b
    univ.filter fun φ ↦
      η * (#(univ : Finset K) : ℝ) ≤
        |∑ e ∈ (univ : Finset K),
          ((if ev c XY.1 XY.2 e (φ e) then (1 : ℝ) else 0) - p_ev e)|
  let subs : Finset (Finset V × Finset V) := V₁.powerset ×ˢ V₂.powerset
  let allBad : Finset (K → Fin L) :=
    (univ : Finset (Fin L)).biUnion fun c ↦ subs.biUnion fun XY ↦ badEvent c XY
  have hcard_univ : (#(univ : Finset K) : ℝ) = (m : ℝ) ^ 2 := by
    rw [card_univ, hcardK, Nat.cast_pow]
  have hbad_lt : (∑ φ ∈ allBad, W φ) < 1 := by
    have hterm : ∀ (c : Fin L) (XY : Finset V × Finset V),
        (∑ φ ∈ badEvent c XY, W φ) ≤ 2 * Real.exp (-(η ^ 2 * (m : ℝ) ^ 2 / 2)) := by
      intro c XY
      have htail := TauCeti.prod_hoeffding_tail μ hμ0 hμ1 (ev c XY.1 XY.2) univ hη0 hη1
      dsimp only at htail
      simpa only [badEvent, W, hcard_univ] using htail
    have hcard_subs : #subs = 2 ^ (2 * m) := by
      dsimp [subs]
      rw [card_product, card_powerset, card_powerset, hV₁, hV₂, two_mul, pow_add]
    calc
      (∑ φ ∈ allBad, W φ)
        ≤ ∑ c : Fin L, ∑ φ ∈ subs.biUnion (badEvent c), W φ :=
          sum_biUnion_le_of_nonneg hW0
      _ ≤ ∑ c : Fin L, ∑ XY ∈ subs, ∑ φ ∈ badEvent c XY, W φ :=
          sum_le_sum fun c _ ↦ sum_biUnion_le_of_nonneg hW0
      _ ≤ ∑ _c : Fin L, ∑ _XY ∈ subs, 2 * Real.exp (-(η ^ 2 * (m : ℝ) ^ 2 / 2)) :=
          sum_le_sum fun c _ ↦ sum_le_sum fun XY _ ↦ hterm c XY
      _ = (2 : ℝ) * (L : ℝ) * (2 : ℝ) ^ (2 * m) *
            Real.exp (-(η ^ 2 * (m : ℝ) ^ 2 / 2)) := by
          simp only [sum_const, card_univ, Fintype.card_fin, hcard_subs, nsmul_eq_mul,
            Nat.cast_pow, Nat.cast_ofNat]
          ring
      _ < 1 := TauCeti.union_bound_lt_one hsize
  have hex : ∃ φ : K → Fin L, φ ∉ allBad := by
    by_contra hall
    push Not at hall
    have hEq : allBad = univ := eq_univ_iff_forall.mpr hall
    rw [hEq, hW_sum] at hbad_lt
    exact lt_irrefl 1 hbad_lt
  obtain ⟨φ, hφ⟩ := hex
  let G_slice : Fin L → SimpleGraph V := pairColorSlice F V₁ V₂ φ
  refine ⟨G_slice, pairColorSlice_le F V₁ V₂ φ, pairColorSlice_disjoint F hdisj φ, ?_, ?_⟩
  · intro u hu v hv
    constructor
    · intro hadj
      refine ⟨φ ⟨(u, v), mk_mem_product hu hv⟩, ?_⟩
      exact (pairColorSlice_adj_of_mem hdisj φ _ hu hv).mpr ⟨hadj, rfl⟩
    · rintro ⟨c, hc⟩
      exact pairColorSlice_le F V₁ V₂ φ c hc
  · intro c X' hX' Y' hY'
    have hnot : φ ∉ badEvent c (X', Y') := fun hmem ↦
      hφ (mem_biUnion.mpr ⟨c, mem_univ c, mem_biUnion.mpr
        ⟨(X', Y'), mk_mem_product (mem_powerset.mpr hX') (mem_powerset.mpr hY'), hmem⟩⟩)
    dsimp only [badEvent] at hnot
    rw [mem_filter, hcard_univ] at hnot
    have hlt : |∑ e ∈ (univ : Finset K),
        ((if ev c X' Y' e (φ e) then (1 : ℝ) else 0) -
          ∑ b ∈ univ.filter (ev c X' Y' e), μ e b)| < η * (m : ℝ) ^ 2 := by
      contrapose! hnot
      exact ⟨mem_univ φ, hnot⟩
    have hsum1 :
        (∑ e ∈ (univ : Finset K), if ev c X' Y' e (φ e) then (1 : ℝ) else 0) =
          (bipEdgeCount (G_slice c) X' Y' : ℝ) := by
      rw [sum_boole, bipEdgeCount_def]
      congr 1
      refine card_bij (fun e _ ↦ e.1) (fun e he ↦ ?_)
        (fun _ _ _ _ h ↦ Subtype.ext h) (fun q hq ↦ ?_)
      · rcases (mem_filter.mp he).2 with ⟨⟨hx, hy, hadj⟩, hφe⟩
        refine mem_filter.mpr ⟨mk_mem_product hx hy, ?_⟩
        exact (pairColorSlice_adj_of_mem hdisj φ c (hX' hx) (hY' hy)).mpr ⟨hadj, hφe⟩
      · rcases mem_filter.mp hq with ⟨hq_xy, hadj_c⟩
        rcases mem_product.mp hq_xy with ⟨hx, hy⟩
        have hadj' := (pairColorSlice_adj_of_mem hdisj φ c (hX' hx) (hY' hy)).mp hadj_c
        exact ⟨⟨q, mk_mem_product (hX' hx) (hY' hy)⟩,
          mem_filter.mpr ⟨mem_univ _, ⟨hx, hy, hadj'.1⟩, hadj'.2⟩, rfl⟩
    have hsum2 :
        (∑ e ∈ (univ : Finset K), ∑ b ∈ univ.filter (ev c X' Y' e), μ e b) =
          p c * (bipEdgeCount F X' Y' : ℝ) := by
      have hpt : ∀ e : K,
          (∑ b ∈ univ.filter (ev c X' Y' e), μ e b) =
            if e.1.1 ∈ X' ∧ e.1.2 ∈ Y' ∧ F.Adj e.1.1 e.1.2 then p c else 0 := by
        intro e
        by_cases hE : e.1.1 ∈ X' ∧ e.1.2 ∈ Y' ∧ F.Adj e.1.1 e.1.2
        · have hfilt : univ.filter (ev c X' Y' e) = {c} := by
            ext b
            simp only [mem_filter, mem_univ, true_and, ev, hE, mem_singleton]
          simp only [hfilt, sum_singleton, hE, and_self, ↓reduceIte, μ]
        · have hfilt : univ.filter (ev c X' Y' e) = ∅ := by
            ext b
            simp only [mem_filter, mem_univ, true_and, ev, hE, false_and, notMem_empty]
          rw [hfilt, sum_empty]
          exact (ite_eq_right_iff.mpr fun h ↦ absurd h hE).symm
      rw [sum_congr rfl fun e _ ↦ hpt e, sum_ite, sum_const_zero, add_zero, sum_const,
        nsmul_eq_mul, mul_comm, bipEdgeCount_def]
      congr 2
      refine card_bij (fun e _ ↦ e.1) (fun e he ↦ ?_)
        (fun _ _ _ _ h ↦ Subtype.ext h) (fun q hq ↦ ?_)
      · rcases (mem_filter.mp he).2 with ⟨hx, hy, hadj⟩
        exact mem_filter.mpr ⟨mk_mem_product hx hy, hadj⟩
      · rcases mem_filter.mp hq with ⟨hq_xy, hadj⟩
        rcases mem_product.mp hq_xy with ⟨hx, hy⟩
        exact ⟨⟨q, mk_mem_product (hX' hx) (hY' hy)⟩,
          mem_filter.mpr ⟨mem_univ _, hx, hy, hadj⟩, rfl⟩
    rw [sum_sub_distrib, hsum1, hsum2] at hlt
    exact hlt

private theorem union_exponent_lt_of_ceil_le {L ℓ m : ℕ} {η : ℝ}
    (hη0 : 0 < η) (hL : L ≤ ℓ + 1) (hm1 : 1 ≤ m)
    (hceil : ⌈8 * ((ℓ + 2 : ℕ) : ℝ) / η ^ 2⌉₊ ≤ m) :
    (1 : ℝ) + (L : ℝ) + (2 * m : ℕ) < η ^ 2 * (m : ℝ) ^ 2 / 2 := by
  have hm_real : 8 * ((ℓ + 2 : ℕ) : ℝ) / η ^ 2 ≤ (m : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hceil)
  have hη2_m : 8 * ((ℓ + 2 : ℕ) : ℝ) ≤ η ^ 2 * (m : ℝ) := by
    have hmul := (div_le_iff₀ (sq_pos_of_pos hη0)).mp hm_real
    linarith
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hL_nat : 1 + L ≤ ℓ + 2 := by omega
  have hL_le : (1 : ℝ) + (L : ℝ) ≤ ((ℓ + 2 : ℕ) : ℝ) := by exact_mod_cast hL_nat
  have hℓ2_ge2 : (2 : ℝ) ≤ ((ℓ + 2 : ℕ) : ℝ) := by
    push_cast
    linarith
  have h2m : ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) := by push_cast; ring
  rw [h2m]
  nlinarith [mul_le_mul_of_nonneg_right hη2_m (by positivity : (0 : ℝ) ≤ (m : ℝ))]

private lemma bip_cov_all_of_supp {V : Type*} {r : ℕ} {F : SimpleGraph V}
    {F_slice : Fin r → SimpleGraph V} {V₁ V₂ : Finset V}
    (hsupp : ∀ u v, F.Adj u v → (u ∈ V₁ ∧ v ∈ V₂) ∨ (u ∈ V₂ ∧ v ∈ V₁))
    (hle : ∀ γ, F_slice γ ≤ F)
    (hcov : ∀ u ∈ V₁, ∀ v ∈ V₂, F.Adj u v ↔ ∃ γ, (F_slice γ).Adj u v) :
    ∀ u v, F.Adj u v ↔ ∃ γ, (F_slice γ).Adj u v := by
  intro u v
  refine ⟨fun hadj ↦ ?_, fun ⟨γ, hγ⟩ ↦ hle γ hγ⟩
  rcases hsupp u v hadj with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · exact (hcov u hu v hv).mp hadj
  · obtain ⟨γ, hγ⟩ := (hcov v hv u hu).mp hadj.symm
    exact ⟨γ, hγ.symm⟩

/-- **Bipartite slicing lemma**: every `ε`-regular bipartite graph `F` between disjoint vertex
sets `V₁, V₂` of equal size `m ≥ slicingBound ε ℓ` decomposes into an exceptional subgraph
`F_slice 0` with `< m ^ 2 / ℓ` edges and `r` subgraphs `F_slice γ.succ` that are each
`(2 * ε, 1 / ℓ)`-regular on `(V₁, V₂)`. -/
theorem bipartite_slicing_lemma {V : Type*} {ε : ℝ} {ℓ m : ℕ}
    (hε : 0 < ε) (hℓ : 1 ≤ ℓ) (hm : slicingBound ε ℓ ≤ m)
    (F : SimpleGraph V) {V₁ V₂ : Finset V} (hdisj : Disjoint V₁ V₂)
    (hV₁ : #V₁ = m) (hV₂ : #V₂ = m)
    (hsupp : ∀ u v, F.Adj u v → (u ∈ V₁ ∧ v ∈ V₂) ∨ (u ∈ V₂ ∧ v ∈ V₁))
    (hreg : IsBipartiteEpsRegular F V₁ V₂ ε) :
    ∃ (r : ℕ) (F_slice : Fin (r + 1) → SimpleGraph V),
      (∀ γ, F_slice γ ≤ F) ∧
      Pairwise (fun γ₁ γ₂ ↦ Disjoint (F_slice γ₁) (F_slice γ₂)) ∧
      (∀ u v, F.Adj u v ↔ ∃ γ, (F_slice γ).Adj u v) ∧
      (∀ γ : Fin r, IsBipartiteRegular (F_slice γ.succ) V₁ V₂ (2 * ε) (1 / (ℓ : ℝ))) ∧
      (bipEdgeCount (F_slice 0) V₁ V₂ : ℝ) < (m : ℝ) ^ 2 / (ℓ : ℝ) := by
  classical
  have hm1 : 1 ≤ m := (one_le_slicingBound ε ℓ).trans hm
  have hm_posR : (0 : ℝ) < (m : ℝ) ^ 2 := by
    have : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    positivity
  have hℓ_posR : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ
  have hℓ1_pos : (0 : ℝ) < ((ℓ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos ℓ
  have hℓ1_ge1 : (1 : ℝ) ≤ ((ℓ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos ℓ
  let η : ℝ := min (ε / 4) (1 / (2 * ((ℓ + 1 : ℕ) : ℝ) ^ 2))
  have hη0 : 0 < η := lt_min (by positivity) (by positivity)
  have hη_bound : η ≤ 1 / (2 * ((ℓ + 1 : ℕ) : ℝ) ^ 2) := min_le_right _ _
  have hη1 : η ≤ 1 := hη_bound.trans (div_le_one_of_le₀ (by nlinarith) (by positivity))
  have hη_eps : η ≤ ε / 4 := min_le_left _ _
  have hceil_m : ⌈8 * ((ℓ + 2 : ℕ) : ℝ) / η ^ 2⌉₊ ≤ m :=
    (slicingBound_def ε ℓ ▸ le_max_right _ _).trans hm
  rcases isBipartiteEpsRegular_iff.mp hreg with ⟨d, hd0, hd1, hreg_d⟩
  by_cases hdense_eps : 1 / (ℓ : ℝ) ≤ 2 * ε
  · -- Case 1: `1 / ℓ ≤ 2 * ε`
    have hsize_ℓ1 := union_exponent_lt_of_ceil_le hη0 le_rfl hm1 hceil_m
    let p : Fin (ℓ + 1) → ℝ := fun _ ↦ 1 / ((ℓ + 1 : ℕ) : ℝ)
    have hp0 : ∀ c : Fin (ℓ + 1), 0 ≤ p c := fun _ ↦ by positivity
    have hp1 : ∑ c : Fin (ℓ + 1), p c = 1 := by
      simp only [p, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, one_div,
        mul_inv_cancel₀ hℓ1_pos.ne']
    obtain ⟨F_slice, hle, hdisj_s, hcov_s, hdev_s⟩ :=
      exists_random_bipartite_slices hη0 hη1 hsize_ℓ1 F hdisj hV₁ hV₂ p hp0 hp1
    have hlt_all : ∀ c : Fin (ℓ + 1),
        (bipEdgeCount (F_slice c) V₁ V₂ : ℝ) < (m : ℝ) ^ 2 / (ℓ : ℝ) := by
      intro c
      have hdev_c := (abs_le.mp (hdev_s c V₁ Subset.rfl V₂ Subset.rfl).le).2
      have hF_le : (bipEdgeCount F V₁ V₂ : ℝ) ≤ (m : ℝ) ^ 2 := by
        exact_mod_cast (bipEdgeCount_le_mul F V₁ V₂).trans_eq (by rw [hV₁, hV₂, sq])
      have hpF : p c * (bipEdgeCount F V₁ V₂ : ℝ) ≤ (1 / ((ℓ + 1 : ℕ) : ℝ)) * (m : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left hF_le (hp0 c)
      have hη_m2 := mul_le_mul_of_nonneg_right hη_bound (sq_nonneg (m : ℝ))
      have hcoef_lt : 1 / ((ℓ + 1 : ℕ) : ℝ) + 1 / (2 * ((ℓ + 1 : ℕ) : ℝ) ^ 2) < 1 / (ℓ : ℝ) := by
        rw [← sub_pos]
        have hEq : 1 / (ℓ : ℝ) - (1 / ((ℓ + 1 : ℕ) : ℝ) + 1 / (2 * ((ℓ + 1 : ℕ) : ℝ) ^ 2)) =
            ((ℓ : ℝ) + 2) / (2 * (ℓ : ℝ) * ((ℓ + 1 : ℕ) : ℝ) ^ 2) := by
          push_cast; field_simp [hℓ_posR.ne', hℓ1_pos.ne']; ring
        rw [hEq]; positivity
      have hmul_lt := mul_lt_mul_of_pos_right hcoef_lt hm_posR
      linarith [show (1 / ((ℓ + 1 : ℕ) : ℝ) + 1 / (2 * ((ℓ + 1 : ℕ) : ℝ) ^ 2)) * (m : ℝ) ^ 2 =
          (1 / ((ℓ + 1 : ℕ) : ℝ)) * (m : ℝ) ^ 2 +
            (1 / (2 * ((ℓ + 1 : ℕ) : ℝ) ^ 2)) * (m : ℝ) ^ 2 by ring,
        show (1 / (ℓ : ℝ)) * (m : ℝ) ^ 2 = (m : ℝ) ^ 2 / (ℓ : ℝ) by ring]
    refine ⟨ℓ, F_slice, hle, hdisj_s, bip_cov_all_of_supp hsupp hle hcov_s, fun γ ↦ ?_, hlt_all 0⟩
    rw [isBipartiteRegular_iff]
    intro X' hX' Y' hY'
    have hcnt_le : (bipEdgeCount (F_slice γ.succ) X' Y' : ℝ) ≤ (m : ℝ) ^ 2 / (ℓ : ℝ) :=
      (by exact_mod_cast bipEdgeCount_mono_sets hX' hY' : _ ≤ _).trans (hlt_all γ.succ).le
    have hX'm : (#X' : ℝ) ≤ (m : ℝ) := by exact_mod_cast hV₁ ▸ card_le_card hX'
    have hY'm : (#Y' : ℝ) ≤ (m : ℝ) := by exact_mod_cast hV₂ ▸ card_le_card hY'
    have hXY : (#X' : ℝ) * (#Y' : ℝ) ≤ (m : ℝ) ^ 2 := by
      rw [sq]; exact mul_le_mul hX'm hY'm (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hexp_le : 1 / (ℓ : ℝ) * (#X' : ℝ) * (#Y' : ℝ) ≤ (m : ℝ) ^ 2 / (ℓ : ℝ) := by
      rw [show 1 / (ℓ : ℝ) * (#X' : ℝ) * (#Y' : ℝ) = ((#X' : ℝ) * (#Y' : ℝ)) / (ℓ : ℝ) by ring]
      exact div_le_div_of_nonneg_right hXY (Nat.cast_nonneg _)
    have hcnt0 : 0 ≤ (bipEdgeCount (F_slice γ.succ) X' Y' : ℝ) := Nat.cast_nonneg _
    have hexp0 : 0 ≤ 1 / (ℓ : ℝ) * (#X' : ℝ) * (#Y' : ℝ) := by positivity
    have hrhs : (m : ℝ) ^ 2 / (ℓ : ℝ) ≤ 2 * ε * (#V₁ : ℝ) * (#V₂ : ℝ) := by
      rw [hV₁, hV₂, div_eq_inv_mul, ← one_div]
      have := mul_le_mul_of_nonneg_right hdense_eps (sq_nonneg (m : ℝ))
      linarith [show 2 * ε * (m : ℝ) ^ 2 = 2 * ε * (m : ℝ) * (m : ℝ) by ring]
    rw [abs_le]
    constructor <;> linarith
  · push Not at hdense_eps
    by_cases hd_tiny : d < 1 / (ℓ : ℝ) - ε
    · -- Case 2: `d < 1 / ℓ - ε`
      refine ⟨0, fun _ ↦ F, fun _ ↦ le_rfl, fun _ _ hne ↦ absurd (Fin.ext (by omega)) hne,
        fun _ _ ↦ ⟨fun h ↦ ⟨0, h⟩, fun ⟨_, h⟩ ↦ h⟩, fun γ ↦ Fin.elim0 γ, ?_⟩
      have hup := (abs_le.mp (isBipartiteRegular_iff.mp hreg_d V₁ Subset.rfl V₂ Subset.rfl)).2
      rw [hV₁, hV₂] at hup
      have hstrict : (d + ε) * (m : ℝ) ^ 2 < (1 / (ℓ : ℝ)) * (m : ℝ) ^ 2 :=
        mul_lt_mul_of_pos_right (by linarith) hm_posR
      linarith [show d * (m : ℝ) * (m : ℝ) + ε * (m : ℝ) * (m : ℝ) =
          (d + ε) * (m : ℝ) ^ 2 by ring,
        show (1 / (ℓ : ℝ)) * (m : ℝ) ^ 2 = (m : ℝ) ^ 2 / (ℓ : ℝ) by ring]
    · push Not at hd_tiny
      by_cases hd_below : d < 1 / (ℓ : ℝ)
      · -- Case 3: `1 / ℓ - ε ≤ d < 1 / ℓ`
        let F_slice : Fin 2 → SimpleGraph V := fun γ ↦ if γ = 0 then ⊥ else F
        refine ⟨1, F_slice, fun γ ↦ by dsimp [F_slice]; split_ifs <;> [exact bot_le; exact le_rfl],
          ?_, ?_, ?_, ?_⟩
        · intro γ₁ γ₂ hne
          fin_cases γ₁ <;> fin_cases γ₂ <;> [exact absurd rfl hne; simp [F_slice];
            simp [F_slice]; exact absurd rfl hne]
        · intro u v
          exact ⟨fun h ↦ ⟨1, h⟩, fun ⟨γ, h⟩ ↦ by fin_cases γ <;> [exact False.elim h; exact h]⟩
        · intro γ
          fin_cases γ
          have hshift : |d - 1 / (ℓ : ℝ)| ≤ ε := abs_le.mpr ⟨by linarith, by linarith⟩
          simpa [F_slice, two_mul] using hreg_d.density_shift hshift
        · simp only [F_slice, ↓reduceIte, bipEdgeCount_bot, Nat.cast_zero]; positivity
      · -- Case 4: `1 / ℓ ≤ d`
        push Not at hd_below
        obtain ⟨r, hr_def⟩ : ∃ r : ℕ, r = ⌊d * (ℓ : ℝ)⌋₊ := ⟨_, rfl⟩
        have hdℓ_ge1 : 1 ≤ d * (ℓ : ℝ) := (div_le_iff₀ hℓ_posR).mp hd_below
        have hr_ge1 : 1 ≤ r := hr_def ▸ Nat.le_floor (by exact_mod_cast hdℓ_ge1)
        have hr_le : r ≤ ℓ :=
          hr_def ▸ Nat.floor_le_of_le (mul_le_of_le_one_left hℓ_posR.le hd1)
        have hr_div_le : (r : ℝ) / (ℓ : ℝ) ≤ d :=
          (div_le_iff₀ hℓ_posR).mpr (hr_def ▸ Nat.floor_le (by positivity))
        have hd_lt_succ : d < ((r + 1 : ℕ) : ℝ) / (ℓ : ℝ) :=
          (lt_div_iff₀ hℓ_posR).mpr (by
            rw [hr_def]
            simpa only [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (d * (ℓ : ℝ)))
        have hsize_r1 : (1 : ℝ) + ((r + 1 : ℕ) : ℝ) + (2 * m : ℕ) <
            η ^ 2 * (m : ℝ) ^ 2 / 2 :=
          union_exponent_lt_of_ceil_le hη0 (Nat.add_le_add_right hr_le 1) hm1 hceil_m
        have hd_pos : 0 < d := lt_of_lt_of_le (by positivity) hd_below
        have hscaled_reg : ∀ {G : SimpleGraph V} {q : ℝ}, 0 ≤ q →
            (∀ X' ⊆ V₁, ∀ Y' ⊆ V₂,
              |(bipEdgeCount G X' Y' : ℝ) - q * (bipEdgeCount F X' Y' : ℝ)| < η * (m : ℝ) ^ 2) →
            IsBipartiteRegular G V₁ V₂ (q * ε + η) (q * d) := by
          intro G q hq hdev
          rw [isBipartiteRegular_iff]
          intro X' hX' Y' hY'
          have h1 := (hdev X' hX' Y' hY').le
          have h2 := mul_le_mul_of_nonneg_left
            (isBipartiteRegular_iff.mp hreg_d X' hX' Y' hY') hq
          have hmul : |q * (bipEdgeCount F X' Y' : ℝ) - (q * d) * (#X' : ℝ) * (#Y' : ℝ)| ≤
              q * (ε * (#V₁ : ℝ) * (#V₂ : ℝ)) := by
            rw [show q * (bipEdgeCount F X' Y' : ℝ) - (q * d) * (#X' : ℝ) * (#Y' : ℝ) =
              q * ((bipEdgeCount F X' Y' : ℝ) - d * (#X' : ℝ) * (#Y' : ℝ)) by ring,
              abs_mul, abs_of_nonneg hq]
            exact h2
          rw [hV₁, hV₂] at hmul ⊢
          have hsplit : (bipEdgeCount G X' Y' : ℝ) - (q * d) * (#X' : ℝ) * (#Y' : ℝ) =
              ((bipEdgeCount G X' Y' : ℝ) - q * (bipEdgeCount F X' Y' : ℝ)) +
              (q * (bipEdgeCount F X' Y' : ℝ) - (q * d) * (#X' : ℝ) * (#Y' : ℝ)) := by ring
          rw [hsplit]
          linarith [abs_add_le ((bipEdgeCount G X' Y' : ℝ) - q * (bipEdgeCount F X' Y' : ℝ))
            (q * (bipEdgeCount F X' Y' : ℝ) - (q * d) * (#X' : ℝ) * (#Y' : ℝ)),
            show (q * ε + η) * (m : ℝ) * (m : ℝ) =
              q * (ε * (m : ℝ) * (m : ℝ)) + η * (m : ℝ) ^ 2 by ring]
        by_cases hrem : d - (r : ℝ) / (ℓ : ℝ) < 1 / (ℓ : ℝ) - 3 * ε / 2
        · -- Subcase 4a: `d - r / ℓ < 1 / ℓ - 3 * ε / 2`
          let p : Fin (r + 1) → ℝ := fun c ↦
            if c = 0 then 1 - (r : ℝ) / ((ℓ : ℝ) * d) else 1 / ((ℓ : ℝ) * d)
          have hℓd_pos : 0 < (ℓ : ℝ) * d := mul_pos hℓ_posR hd_pos
          have hr_le_ℓd : (r : ℝ) ≤ (ℓ : ℝ) * d := by
            linarith [(div_le_iff₀ hℓ_posR).mp hr_div_le]
          have hp0 : ∀ c : Fin (r + 1), 0 ≤ p c := fun c ↦ by
            dsimp [p]; split_ifs
            · linarith [div_le_one_of_le₀ hr_le_ℓd hℓd_pos.le]
            · positivity
          have hp1 : ∑ c : Fin (r + 1), p c = 1 := by
            rw [← add_sum_erase univ _ (mem_univ (0 : Fin (r + 1)))]
            have herase : ∀ c ∈ (univ : Finset (Fin (r + 1))).erase 0,
                p c = 1 / ((ℓ : ℝ) * d) := fun c hc ↦
              ite_eq_right_iff.mpr fun h ↦ absurd h (mem_erase.mp hc).1
            rw [sum_congr rfl herase, sum_const, card_erase_of_mem (mem_univ _),
              card_univ, Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul]
            simp only [p, ↓reduceIte]; field_simp [hℓd_pos.ne']; ring
          obtain ⟨F_slice, hle, hdisj_s, hcov_s, hdev_s⟩ :=
            exists_random_bipartite_slices hη0 hη1 hsize_r1 F hdisj hV₁ hV₂
              p hp0 hp1
          refine ⟨r, F_slice, hle, hdisj_s, bip_cov_all_of_supp hsupp hle hcov_s, ?_, ?_⟩
          · intro γ
            have hp_succ : p γ.succ = 1 / ((ℓ : ℝ) * d) := by dsimp [p]
            have hp_le1 : p γ.succ ≤ 1 := by
              rw [hp_succ]
              exact div_le_one_of_le₀ (by linarith [(div_le_iff₀ hℓ_posR).mp hd_below]) hℓd_pos.le
            have hp_d : p γ.succ * d = 1 / (ℓ : ℝ) := by
              rw [hp_succ]; field_simp [hℓ_posR.ne', hd_pos.ne']
            have hreg_γ := hscaled_reg (hp0 γ.succ) (hdev_s γ.succ)
            rw [hp_d] at hreg_γ
            exact hreg_γ.mono_eps (by linarith [mul_le_mul_of_nonneg_right hp_le1 hε.le])
          · have h0 := (abs_le.mp (hdev_s 0 V₁ Subset.rfl V₂ Subset.rfl).le).2
            have hF_up := (abs_le.mp (isBipartiteRegular_iff.mp hreg_d V₁ Subset.rfl
              V₂ Subset.rfl)).2
            rw [hV₁, hV₂] at hF_up
            have hp0_eq : p 0 = 1 - (r : ℝ) / ((ℓ : ℝ) * d) := by simp [p]
            have hp0_le1 : p 0 ≤ 1 := by
              rw [hp0_eq]; linarith [show 0 ≤ (r : ℝ) / ((ℓ : ℝ) * d) by positivity]
            have hp0_d : p 0 * d = d - (r : ℝ) / (ℓ : ℝ) := by
              rw [hp0_eq]; field_simp [hℓ_posR.ne', hd_pos.ne']
            have hF_up' : (bipEdgeCount F V₁ V₂ : ℝ) ≤ (d + ε) * (m : ℝ) ^ 2 := by
              linarith [show d * (m : ℝ) * (m : ℝ) + ε * (m : ℝ) * (m : ℝ) =
                (d + ε) * (m : ℝ) ^ 2 by ring]
            have h1 := mul_le_mul_of_nonneg_left hF_up' (hp0 0)
            rw [show p 0 * ((d + ε) * (m : ℝ) ^ 2) =
              (p 0 * d) * (m : ℝ) ^ 2 + p 0 * (ε * (m : ℝ) ^ 2) by ring, hp0_d] at h1
            have h3 := mul_le_mul_of_nonneg_right hp0_le1 (by positivity : 0 ≤ ε * (m : ℝ) ^ 2)
            have h4 := mul_le_mul_of_nonneg_right hη_eps (sq_nonneg (m : ℝ))
            have h5 : (d - (r : ℝ) / (ℓ : ℝ) + ε + ε / 4) * (m : ℝ) ^ 2 <
                (1 / (ℓ : ℝ)) * (m : ℝ) ^ 2 :=
              mul_lt_mul_of_pos_right (by linarith) hm_posR
            linarith [show (d - (r : ℝ) / (ℓ : ℝ) + ε + ε / 4) * (m : ℝ) ^ 2 =
                (d - (r : ℝ) / (ℓ : ℝ)) * (m : ℝ) ^ 2 + 1 * (ε * (m : ℝ) ^ 2) +
                  (ε / 4) * (m : ℝ) ^ 2 by ring,
              show (1 / (ℓ : ℝ)) * (m : ℝ) ^ 2 = (m : ℝ) ^ 2 / (ℓ : ℝ) by ring]
        · -- Subcase 4b: `1 / ℓ - 3 * ε / 2 ≤ d - r / ℓ`
          push Not at hrem
          obtain ⟨L, hL_def⟩ : ∃ L : ℕ, L = r + 1 := ⟨_, rfl⟩
          have hL_ge2 : 2 ≤ L := by omega
          have hL_posR : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
          let p : Fin L → ℝ := fun _ ↦ 1 / (L : ℝ)
          have hp0 : ∀ c : Fin L, 0 ≤ p c := fun _ ↦ by positivity
          have hp1 : ∑ c : Fin L, p c = 1 := by
            simp only [p, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, one_div,
              mul_inv_cancel₀ hL_posR.ne']
          obtain ⟨G_slice, hle, hdisj_s, hcov_s, hdev_s⟩ :=
            exists_random_bipartite_slices hη0 hη1 (hL_def ▸ hsize_r1) F hdisj hV₁ hV₂
              p hp0 hp1
          let F_slice : Fin (L + 1) → SimpleGraph V := Fin.cases ⊥ G_slice
          refine ⟨L, F_slice, fun γ ↦ Fin.cases bot_le hle γ, ?_, ?_, ?_, ?_⟩
          · intro γ₁ γ₂
            refine Fin.cases ?_ (fun c₁ ↦ ?_) γ₁ <;> refine Fin.cases ?_ (fun c₂ ↦ ?_) γ₂
            · intro hne; exact absurd rfl hne
            · intro _; simp [F_slice]
            · intro _; simp [F_slice]
            · intro hne; simpa [F_slice] using hdisj_s (fun hEq ↦ hne (congrArg Fin.succ hEq))
          · intro u v
            rw [bip_cov_all_of_supp hsupp hle hcov_s u v]
            exact ⟨fun ⟨c, hc⟩ ↦ ⟨c.succ, hc⟩, fun ⟨γ, hγ⟩ ↦
              Fin.cases (fun h ↦ False.elim h) (fun c hc ↦ ⟨c, hc⟩) γ hγ⟩
          · intro c
            have hL2 : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge2
            have hεL : (1 / (L : ℝ)) * ε ≤ ε / 2 := by
              rw [one_div_mul_eq_div]
              exact div_le_div_of_nonneg_left hε.le zero_lt_two hL2
            have hbase : IsBipartiteRegular (G_slice c) V₁ V₂ (3 * ε / 4) (d / (L : ℝ)) := by
              have hsc := hscaled_reg (hp0 c) (hdev_s c)
              rw [show p c * d = d / (L : ℝ) by dsimp [p]; ring] at hsc
              exact hsc.mono_eps (by dsimp [p]; linarith)
            have hgap : |d / (L : ℝ) - 1 / (ℓ : ℝ)| ≤ 3 * ε / 4 := by
              have hL_eq : (L : ℝ) = (r : ℝ) + 1 := by rw [hL_def]; push_cast; rfl
              have hdiff_eq : 1 / (ℓ : ℝ) - d / (L : ℝ) =
                  (((r + 1 : ℕ) : ℝ) / (ℓ : ℝ) - d) / (L : ℝ) := by
                push_cast; rw [hL_eq]; field_simp [hℓ_posR.ne', hL_posR.ne']
              have hnum_pos : 0 < ((r + 1 : ℕ) : ℝ) / (ℓ : ℝ) - d := sub_pos.mpr hd_lt_succ
              have hnum_le : ((r + 1 : ℕ) : ℝ) / (ℓ : ℝ) - d ≤ 3 * ε / 2 := by
                linarith [show ((r + 1 : ℕ) : ℝ) / (ℓ : ℝ) =
                  (r : ℝ) / (ℓ : ℝ) + 1 / (ℓ : ℝ) by push_cast; ring]
              have hdiv_le := div_le_div₀ (by positivity) hnum_le zero_lt_two hL2
              rw [abs_sub_comm, abs_of_pos (by rw [hdiff_eq]; positivity), hdiff_eq]
              linarith
            exact (hbase.density_shift hgap).mono_eps (by linarith)
          · simp only [F_slice, Fin.cases_zero, bipEdgeCount_bot, Nat.cast_zero]; positivity

private theorem bipEdgeCount_bipartiteCrossGraph_of_disjoint {V : Type*}
    {W₁ W₂ X' Y' : Finset V} (hdisj : Disjoint W₁ W₂) (hX' : X' ⊆ W₁) (hY' : Y' ⊆ W₂) :
    bipEdgeCount (bipartiteCrossGraph W₁ W₂) X' Y' = #X' * #Y' := by
  classical
  rw [bipEdgeCount_def]
  have hfilt : (X' ×ˢ Y').filter (fun q ↦ (bipartiteCrossGraph W₁ W₂).Adj q.1 q.2) =
      X' ×ˢ Y' := by
    ext q
    simp only [mem_filter, mem_product, bipartiteCrossGraph_adj, and_iff_left_iff_imp]
    rintro ⟨hx, hy⟩
    exact ⟨fun heq ↦ disjoint_left.mp hdisj (hX' hx) (heq ▸ hY' hy), Or.inl ⟨hX' hx, hY' hy⟩⟩
  rw [hfilt, card_product]

/-- Equal-density slicing of the complete bipartite graph `bipartiteCrossGraph W₁ W₂` between
disjoint sets `W₁, W₂` of equal size `m' ≥ completeSlicingBound ε ℓ` into `ℓ` pairwise disjoint
`(ε, 1 / ℓ)`-regular bipartite graphs. -/
theorem complete_bipartite_slicing {V : Type*} {ε : ℝ} {ℓ m' : ℕ}
    (hε : 0 < ε) (hℓ : 1 ≤ ℓ) (hm' : completeSlicingBound ε ℓ ≤ m')
    {W₁ W₂ : Finset V} (hdisj : Disjoint W₁ W₂) (hW₁ : #W₁ = m') (hW₂ : #W₂ = m') :
    ∃ S : Fin ℓ → SimpleGraph V,
      (∀ α, S α ≤ bipartiteCrossGraph W₁ W₂) ∧
      Pairwise (fun α₁ α₂ ↦ Disjoint (S α₁) (S α₂)) ∧
      (∀ x ∈ W₁, ∀ y ∈ W₂, ∃ α, (S α).Adj x y) ∧
      (∀ α, IsBipartiteRegular (S α) W₁ W₂ ε (1 / (ℓ : ℝ))) := by
  let η : ℝ := min ε 1
  have hη0 : 0 < η := lt_min hε zero_lt_one
  have hη1 : η ≤ 1 := min_le_right _ _
  have hη_le : η ≤ ε := min_le_left _ _
  have hm1 : 1 ≤ m' := (one_le_completeSlicingBound ε ℓ).trans hm'
  have hceil : ⌈8 * ((ℓ + 2 : ℕ) : ℝ) / η ^ 2⌉₊ ≤ m' :=
    (completeSlicingBound_def ε ℓ ▸ le_max_right _ _).trans hm'
  have hsize := union_exponent_lt_of_ceil_le hη0 (Nat.le_succ ℓ) hm1 hceil
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ
  let p : Fin ℓ → ℝ := fun _ ↦ 1 / (ℓ : ℝ)
  have hp0 : ∀ c : Fin ℓ, 0 ≤ p c := fun _ ↦ by positivity
  have hp1 : ∑ c : Fin ℓ, p c = 1 := by
    simp only [p, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, one_div,
      mul_inv_cancel₀ hℓ_pos.ne']
  obtain ⟨S, hle, hdisj_S, hcov_S, hdev_S⟩ :=
    exists_random_bipartite_slices hη0 hη1 hsize (bipartiteCrossGraph W₁ W₂)
      hdisj hW₁ hW₂ p hp0 hp1
  refine ⟨S, hle, hdisj_S, fun x hx y hy ↦ (hcov_S x hx y hy).mp
    (bipartiteCrossGraph_adj.mpr ⟨fun heq ↦ disjoint_left.mp hdisj hx (heq ▸ hy),
      Or.inl ⟨hx, hy⟩⟩), fun α ↦ ?_⟩
  rw [isBipartiteRegular_iff]
  intro X' hX' Y' hY'
  have hdev := (hdev_S α X' hX' Y' hY').le
  rw [bipEdgeCount_bipartiteCrossGraph_of_disjoint hdisj hX' hY', Nat.cast_mul, ← mul_assoc] at hdev
  rw [hW₁, hW₂]
  dsimp [p] at hdev
  have hη_m2 := mul_le_mul_of_nonneg_right hη_le (sq_nonneg (m' : ℝ))
  linarith [show ε * (m' : ℝ) * (m' : ℝ) = ε * (m' : ℝ) ^ 2 by ring]

end SlicingLemma

/-! ### 2. Step 3 Equitable Density Slicing (Fact 6.8) -/

section Step3Slicing

/-- Set `I^{ij}_1` of slice indices `α : Fin ℓ₁` whose bipartite graph `P₁.pairGraph i j α` is not
a cross-edge subgraph of any `R.pairGraph i j β` (`β : Fin ℓ'`). -/
noncomputable def badSlices {V : Type*} {t₁ ℓ' ℓ₁ : ℕ}
    (R : VertexPairPartition V t₁ ℓ') (P₁ : VertexPairPartition V t₁ ℓ₁)
    (i j : Fin t₁) : Finset (Fin ℓ₁) := by
  classical
  exact Finset.univ.filter fun α : Fin ℓ₁ ↦
    ¬ ∃ β : Fin ℓ', ∀ x ∈ R.part i, ∀ y ∈ R.part j,
      (P₁.pairGraph i j α).Adj x y → (R.pairGraph i j β).Adj x y

/-- Explicit formula for `badSlices R P₁ i j`. -/
theorem badSlices_def {V : Type*} {t₁ ℓ' ℓ₁ : ℕ}
    (R : VertexPairPartition V t₁ ℓ') (P₁ : VertexPairPartition V t₁ ℓ₁) (i j : Fin t₁) :
    badSlices R P₁ i j =
      @Finset.filter (Fin ℓ₁)
        (fun α ↦ ¬ ∃ β : Fin ℓ', ∀ x ∈ R.part i, ∀ y ∈ R.part j,
          (P₁.pairGraph i j α).Adj x y → (R.pairGraph i j β).Adj x y)
        (Classical.decPred _) Finset.univ := by
  unfold badSlices
  congr!

/-- Membership characterization for `badSlices R P₁ i j`. -/
@[simp] theorem mem_badSlices_iff {V : Type*} {t₁ ℓ' ℓ₁ : ℕ}
    {R : VertexPairPartition V t₁ ℓ'} {P₁ : VertexPairPartition V t₁ ℓ₁}
    {i j : Fin t₁} {α : Fin ℓ₁} :
    α ∈ badSlices R P₁ i j ↔
      ¬ ∃ β : Fin ℓ', ∀ x ∈ R.part i, ∀ y ∈ R.part j,
        (P₁.pairGraph i j α).Adj x y → (R.pairGraph i j β).Adj x y := by
  classical
  simp [badSlices]

/-- Symmetry of `badSlices` when `R.pairGraph` and `P₁.pairGraph` are symmetric on `(i, j)`. -/
theorem badSlices_comm {V : Type*} {t₁ ℓ' ℓ₁ : ℕ}
    {R : VertexPairPartition V t₁ ℓ'} {P₁ : VertexPairPartition V t₁ ℓ₁}
    {i j : Fin t₁}
    (hR : ∀ β : Fin ℓ', R.pairGraph i j β = R.pairGraph j i β)
    (hP₁ : ∀ α : Fin ℓ₁, P₁.pairGraph i j α = P₁.pairGraph j i α) :
    badSlices R P₁ i j = badSlices R P₁ j i := by
  ext α
  simp only [mem_badSlices_iff]
  refine not_congr ⟨fun ⟨β, hβ⟩ ↦ ⟨β, fun x hx y hy hadj ↦ ?_⟩,
    fun ⟨β, hβ⟩ ↦ ⟨β, fun x hx y hy hadj ↦ ?_⟩⟩
  · rw [← hR β]
    exact (hβ y hy x hx ((hP₁ α ▸ hadj).symm)).symm
  · rw [hR β]
    exact (hβ y hy x hx ((hP₁ α ▸ hadj).symm)).symm

/-- Minimum fine-class cardinality `m'` required for equitable density slicing. -/
noncomputable def step3MinPartSize (ε₁ : ℝ) (ℓ' : ℕ) : ℕ :=
  max (slicingBound (ε₁ ^ 6) (4 * ℓ' ^ 2))
    (max (slicingBound (2 * ε₁ ^ 6 * ((4 * ℓ' ^ 2 : ℕ) : ℝ) * (ℓ' : ℝ)) (4 * ℓ' ^ 2))
      (completeSlicingBound ε₁ (4 * ℓ' ^ 2)))

/-- Explicit formula for `step3MinPartSize ε₁ ℓ'`. -/
theorem step3MinPartSize_def (ε₁ : ℝ) (ℓ' : ℕ) :
    step3MinPartSize ε₁ ℓ' =
      max (slicingBound (ε₁ ^ 6) (4 * ℓ' ^ 2))
        (max (slicingBound (2 * ε₁ ^ 6 * ((4 * ℓ' ^ 2 : ℕ) : ℝ) * (ℓ' : ℝ)) (4 * ℓ' ^ 2))
          (completeSlicingBound ε₁ (4 * ℓ' ^ 2))) := by
  rfl

/-- `step3MinPartSize ε₁ ℓ'` is always at least `1`. -/
theorem one_le_step3MinPartSize (ε₁ : ℝ) (ℓ' : ℕ) : 1 ≤ step3MinPartSize ε₁ ℓ' := by
  rw [step3MinPartSize_def]
  exact (one_le_slicingBound _ _).trans (le_max_left _ _)

private theorem finset_sup_adj {V ι : Type*} (s : Finset ι) (G : ι → SimpleGraph V) (u v : V) :
    (s.sup G).Adj u v ↔ ∃ a ∈ s, (G a).Adj u v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sup_insert, SimpleGraph.sup_adj, ih]
    simp only [mem_insert, exists_eq_or_imp]

private theorem bipEdgeCount_finset_sup_of_disjoint {V ι : Type*} (s : Finset ι)
    (G : ι → SimpleGraph V) (X Y : Finset V)
    (hdisj : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Disjoint (G a) (G b)) :
    bipEdgeCount (s.sup G) X Y = ∑ a ∈ s, bipEdgeCount (G a) X Y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sup_insert, sum_insert ha, ← ih (fun b₁ hb₁ b₂ hb₂ hne ↦
      hdisj b₁ (mem_insert_of_mem hb₁) b₂ (mem_insert_of_mem hb₂) hne)]
    refine bipEdgeCount_sup_of_disjoint fun x _ y _ ⟨hadj_a, hadj_s⟩ ↦ ?_
    rcases (finset_sup_adj s G x y).mp hadj_s with ⟨b, hbs, hadj_b⟩
    have hab : a ≠ b := fun hEq ↦ ha (hEq ▸ hbs)
    exact (hdisj a (mem_insert_self a s) b (mem_insert_of_mem hbs) hab).le_bot
      ⟨hadj_a, hadj_b⟩

private theorem bipEdgeCount_add_sum_of_partition {V ι : Type*} [Fintype ι]
    {W₁ W₂ X' Y' : Finset V} (hdisj : Disjoint W₁ W₂) (hX' : X' ⊆ W₁) (hY' : Y' ⊆ W₂)
    {Γ : SimpleGraph V} {H : ι → SimpleGraph V}
    (hΓ_le : Γ ≤ bipartiteCrossGraph W₁ W₂) (hH_le : ∀ k, H k ≤ bipartiteCrossGraph W₁ W₂)
    (hΓH : ∀ k, Disjoint Γ (H k)) (hHH : Pairwise fun k₁ k₂ ↦ Disjoint (H k₁) (H k₂))
    (hcov : ∀ x ∈ W₁, ∀ y ∈ W₂, Γ.Adj x y ∨ ∃ k : ι, (H k).Adj x y) :
    (bipEdgeCount Γ X' Y' : ℝ) + ∑ k : ι, (bipEdgeCount (H k) X' Y' : ℝ) =
      (#X' : ℝ) * (#Y' : ℝ) := by
  have hdisj_sup : ∀ x ∈ X', ∀ y ∈ Y', ¬ (Γ.Adj x y ∧ ((univ : Finset ι).sup H).Adj x y) := by
    rintro x _ y _ ⟨h1, h2⟩
    rcases (finset_sup_adj univ H x y).mp h2 with ⟨k, _, hk⟩
    exact (hΓH k).le_bot ⟨h1, hk⟩
  have hunion_eq : bipEdgeCount (Γ ⊔ (univ : Finset ι).sup H) X' Y' = #X' * #Y' := by
    rw [← bipEdgeCount_bipartiteCrossGraph_of_disjoint hdisj hX' hY']
    classical
    rw [bipEdgeCount_def, bipEdgeCount_def]
    congr 1
    ext q
    simp only [mem_filter, mem_product, SimpleGraph.sup_adj, finset_sup_adj, mem_univ, true_and]
    exact ⟨fun ⟨hq, h⟩ ↦ ⟨hq, h.elim (fun h1 ↦ hΓ_le h1) (fun ⟨k, hk⟩ ↦ hH_le k hk)⟩,
      fun ⟨⟨hx, hy⟩, _⟩ ↦ ⟨⟨hx, hy⟩, hcov q.1 (hX' hx) q.2 (hY' hy)⟩⟩
  have hnat : bipEdgeCount Γ X' Y' + ∑ k : ι, bipEdgeCount (H k) X' Y' = #X' * #Y' := by
    rw [← bipEdgeCount_finset_sup_of_disjoint univ H X' Y' (fun _ _ _ _ h ↦ hHH h),
      ← bipEdgeCount_sup_of_disjoint hdisj_sup, hunion_eq]
  exact_mod_cast hnat

private theorem complement_regular_of_disjoint_slices {V ι : Type*} [Fintype ι]
    {W₁ W₂ : Finset V} (hdisj : Disjoint W₁ W₂)
    {Γ : SimpleGraph V} {H : ι → SimpleGraph V}
    (hΓ_le : Γ ≤ bipartiteCrossGraph W₁ W₂) (hH_le : ∀ k, H k ≤ bipartiteCrossGraph W₁ W₂)
    (hΓH : ∀ k, Disjoint Γ (H k)) (hHH : Pairwise fun k₁ k₂ ↦ Disjoint (H k₁) (H k₂))
    (hcov : ∀ x ∈ W₁, ∀ y ∈ W₂, Γ.Adj x y ∨ ∃ k : ι, (H k).Adj x y)
    {η : ℝ} {ℓ₁ : ℕ} (hregH : ∀ k : ι, IsBipartiteRegular (H k) W₁ W₂ η (1 / (ℓ₁ : ℝ))) :
    IsBipartiteRegular Γ W₁ W₂ ((Fintype.card ι : ℝ) * η)
      (1 - (Fintype.card ι : ℝ) / (ℓ₁ : ℝ)) := by
  rw [isBipartiteRegular_iff]
  intro X' hX' Y' hY'
  have hpart_cnt :=
    bipEdgeCount_add_sum_of_partition hdisj hX' hY' hΓ_le hH_le hΓH hHH hcov
  have hdiff_eq :
      (bipEdgeCount Γ X' Y' : ℝ) -
          (1 - (Fintype.card ι : ℝ) / (ℓ₁ : ℝ)) * (#X' : ℝ) * (#Y' : ℝ) =
        - ∑ k : ι, ((bipEdgeCount (H k) X' Y' : ℝ) -
            (1 / (ℓ₁ : ℝ)) * (#X' : ℝ) * (#Y' : ℝ)) := by
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
    linarith [show (Fintype.card ι : ℝ) * (1 / (ℓ₁ : ℝ) * (#X' : ℝ) * (#Y' : ℝ)) =
      ((Fintype.card ι : ℝ) / (ℓ₁ : ℝ)) * (#X' : ℝ) * (#Y' : ℝ) by ring,
      show (1 - (Fintype.card ι : ℝ) / (ℓ₁ : ℝ)) * (#X' : ℝ) * (#Y' : ℝ) =
        (#X' : ℝ) * (#Y' : ℝ) -
          ((Fintype.card ι : ℝ) / (ℓ₁ : ℝ)) * (#X' : ℝ) * (#Y' : ℝ) by ring]
  rw [hdiff_eq, abs_neg]
  calc
    |∑ k : ι, ((bipEdgeCount (H k) X' Y' : ℝ) - (1 / (ℓ₁ : ℝ)) * (#X' : ℝ) * (#Y' : ℝ))|
      ≤ ∑ k : ι, |(bipEdgeCount (H k) X' Y' : ℝ) - (1 / (ℓ₁ : ℝ)) * (#X' : ℝ) * (#Y' : ℝ)| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : ι, η * (#W₁ : ℝ) * (#W₂ : ℝ) :=
        sum_le_sum fun k _ ↦ isBipartiteRegular_iff.mp (hregH k) X' hX' Y' hY'
    _ = (Fintype.card ι : ℝ) * η * (#W₁ : ℝ) * (#W₂ : ℝ) := by
        rw [sum_const, card_univ, nsmul_eq_mul]; ring

private theorem bipEdgeCount_bounds_of_regular {V : Type*} {G : SimpleGraph V}
    {W₁ W₂ : Finset V} {m' : ℕ} {η d : ℝ} (hW₁ : #W₁ = m') (hW₂ : #W₂ = m')
    (hreg : IsBipartiteRegular G W₁ W₂ η d) :
    (d - η) * (m' : ℝ) ^ 2 ≤ (bipEdgeCount G W₁ W₂ : ℝ) ∧
      (bipEdgeCount G W₁ W₂ : ℝ) ≤ (d + η) * (m' : ℝ) ^ 2 := by
  have h := abs_le.mp (isBipartiteRegular_iff.mp hreg W₁ Subset.rfl W₂ Subset.rfl)
  rw [hW₁, hW₂] at h
  constructor <;> linarith [show (d - η) * (m' : ℝ) ^ 2 =
      d * (m' : ℝ) * (m' : ℝ) - η * (m' : ℝ) * (m' : ℝ) by ring,
    show (d + η) * (m' : ℝ) ^ 2 =
      d * (m' : ℝ) * (m' : ℝ) + η * (m' : ℝ) * (m' : ℝ) by ring]

private theorem step3_param_bounds {ℓ' ℓ₁ : ℕ} {ε₁ ε' : ℝ}
    (hℓ' : 1 ≤ ℓ') (hℓ₁ : ℓ₁ = 4 * ℓ' ^ 2)
    (hε₁_pos : 0 < ε₁) (hε₁_le : ε₁ ≤ (8 * (ℓ₁ : ℝ) ^ 2)⁻¹) (hε' : ε' = ε₁ ^ 6) :
    let ε_tilde : ℝ := 2 * ε' * (ℓ₁ : ℝ) * (ℓ' : ℝ)
    let ε₂ : ℝ := 2 * ε_tilde
    4 ≤ ℓ₁ ∧ 0 < ε' ∧ 0 < ε_tilde ∧ 0 < ε₂ ∧ 2 * ε' ≤ ε₂ ∧
      ((ℓ₁ + 1 : ℕ) : ℝ) * ε₂ ≤ ε₁ ∧ ε₁ < 1 / (ℓ₁ : ℝ) ∧
      ((ℓ₁ + 1 : ℕ) : ℝ) * ε₂ < 1 / (ℓ₁ : ℝ) ∧
      2 * ε' * (ℓ₁ : ℝ) * ((ℓ₁ + 1 : ℕ) : ℝ) < 1 := by
  dsimp only
  have hℓ₁_ge4 : 4 ≤ ℓ₁ := by rw [hℓ₁]; nlinarith
  have hℓ₁_ge4R : (4 : ℝ) ≤ (ℓ₁ : ℝ) := by exact_mod_cast hℓ₁_ge4
  have hℓ₁_pos : (0 : ℝ) < (ℓ₁ : ℝ) := by linarith
  have hℓ'_pos : (0 : ℝ) < (ℓ' : ℝ) := by exact_mod_cast hℓ'
  have hε'_pos : 0 < ε' := by rw [hε']; positivity
  have hεt_pos : 0 < 2 * ε' * (ℓ₁ : ℝ) * (ℓ' : ℝ) := by positivity
  have hε₂_pos : 0 < 2 * (2 * ε' * (ℓ₁ : ℝ) * (ℓ' : ℝ)) := by positivity
  have h2ε'_le : 2 * ε' ≤ 2 * (2 * ε' * (ℓ₁ : ℝ) * (ℓ' : ℝ)) := by
    have h1 : (1 : ℝ) ≤ 2 * (ℓ₁ : ℝ) * (ℓ' : ℝ) := by
      exact_mod_cast (by nlinarith : 1 ≤ 2 * ℓ₁ * ℓ')
    linarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * ε')]
  have hℓ'_le_ℓ₁ : (ℓ' : ℝ) ≤ (ℓ₁ : ℝ) := by exact_mod_cast (by rw [hℓ₁]; nlinarith : ℓ' ≤ ℓ₁)
  have hℓ₁1_le : ((ℓ₁ + 1 : ℕ) : ℝ) ≤ 2 * (ℓ₁ : ℝ) := by push_cast; linarith
  have h8ℓ₁2_pos : 0 < 8 * (ℓ₁ : ℝ) ^ 2 := by positivity
  have hε₁_mul_le1 : ε₁ * (8 * (ℓ₁ : ℝ) ^ 2) ≤ 1 := by
    simpa only [inv_mul_cancel₀ h8ℓ₁2_pos.ne'] using
      mul_le_mul_of_nonneg_right hε₁_le h8ℓ₁2_pos.le
  have hε₁_le1 : ε₁ ≤ 1 := by nlinarith
  have hε₁3_le1 : ε₁ ^ 3 ≤ 1 := pow_le_one₀ hε₁_pos.le hε₁_le1
  have h8ℓ₁3_ε₁2_le1 : 8 * (ℓ₁ : ℝ) ^ 3 * ε₁ ^ 2 ≤ 1 := by
    have hsq : (ε₁ * (8 * (ℓ₁ : ℝ) ^ 2)) ^ 2 ≤ 1 ^ 2 :=
      pow_le_pow_left₀ (by positivity) hε₁_mul_le1 2
    have hnn : 0 ≤ (ℓ₁ : ℝ) ^ 3 * ε₁ ^ 2 := by positivity
    nlinarith
  have hmain_le : ((ℓ₁ + 1 : ℕ) : ℝ) * (2 * (2 * ε' * (ℓ₁ : ℝ) * (ℓ' : ℝ))) ≤ ε₁ := by
    rw [hε']
    have hA : 2 * (2 * ε₁ ^ 6 * (ℓ₁ : ℝ) * (ℓ' : ℝ)) ≤
        2 * (2 * ε₁ ^ 6 * (ℓ₁ : ℝ) * (ℓ₁ : ℝ)) := by
      have hc : 0 ≤ 4 * ε₁ ^ 6 * (ℓ₁ : ℝ) := by positivity
      linarith [mul_le_mul_of_nonneg_left hℓ'_le_ℓ₁ hc]
    have hstep1 := mul_le_mul hℓ₁1_le hA (by positivity) (by positivity)
    have hprod_le1 : (8 * (ℓ₁ : ℝ) ^ 3 * ε₁ ^ 2) * ε₁ ^ 3 ≤ 1 :=
      (mul_le_mul h8ℓ₁3_ε₁2_le1 hε₁3_le1 (by positivity) zero_le_one).trans_eq (one_mul 1)
    have hstep2 := mul_le_mul_of_nonneg_right hprod_le1 hε₁_pos.le
    linarith [show (2 * (ℓ₁ : ℝ)) * (2 * (2 * ε₁ ^ 6 * (ℓ₁ : ℝ) * (ℓ₁ : ℝ))) =
      ((8 * (ℓ₁ : ℝ) ^ 3 * ε₁ ^ 2) * ε₁ ^ 3) * ε₁ by ring]
  have hε₁_lt_inv : ε₁ < 1 / (ℓ₁ : ℝ) := by
    refine hε₁_le.trans_lt ?_
    rw [← one_div]
    exact one_div_lt_one_div_of_lt hℓ₁_pos (by nlinarith)
  have hlt_inv : ((ℓ₁ + 1 : ℕ) : ℝ) * (2 * (2 * ε' * (ℓ₁ : ℝ) * (ℓ' : ℝ))) < 1 / (ℓ₁ : ℝ) :=
    hmain_le.trans_lt hε₁_lt_inv
  have hprod_lt1 : 2 * ε' * (ℓ₁ : ℝ) * ((ℓ₁ + 1 : ℕ) : ℝ) < 1 := by
    have hc : 0 ≤ (ℓ₁ : ℝ) * ((ℓ₁ + 1 : ℕ) : ℝ) := by positivity
    have hle1 : 2 * ε' * (ℓ₁ : ℝ) * ((ℓ₁ + 1 : ℕ) : ℝ) ≤
        (((ℓ₁ + 1 : ℕ) : ℝ) * (2 * (2 * ε' * (ℓ₁ : ℝ) * (ℓ' : ℝ)))) * (ℓ₁ : ℝ) := by
      linarith [mul_le_mul_of_nonneg_right h2ε'_le hc]
    have hlt1 := mul_lt_mul_of_pos_right hlt_inv hℓ₁_pos
    rw [one_div_mul_cancel hℓ₁_pos.ne'] at hlt1
    exact hle1.trans_lt hlt1
  exact ⟨hℓ₁_ge4, hε'_pos, hεt_pos, hε₂_pos, h2ε'_le, hmain_le, hε₁_lt_inv, hlt_inv, hprod_lt1⟩

private theorem card_pieces_le_of_regular {V ι : Type*} [Fintype ι]
    {W₁ W₂ : Finset V} {m' ℓ₁ : ℕ} {η : ℝ}
    (hW₁ : #W₁ = m') (hW₂ : #W₂ = m') (hm' : 1 ≤ m') (hℓ₁ : 1 ≤ ℓ₁)
    {H : ι → SimpleGraph V}
    (hHH : Pairwise fun k₁ k₂ ↦ Disjoint (H k₁) (H k₂))
    (hreg : ∀ k, IsBipartiteRegular (H k) W₁ W₂ η (1 / (ℓ₁ : ℝ)))
    (hη_lt : ((ℓ₁ + 1 : ℕ) : ℝ) * η < 1 / (ℓ₁ : ℝ)) :
    Fintype.card ι ≤ ℓ₁ := by
  have hm_pos : (0 : ℝ) < (m' : ℝ) ^ 2 := by
    have : (0 : ℝ) < (m' : ℝ) := by exact_mod_cast hm'
    positivity
  have hℓ₁_pos : (0 : ℝ) < (ℓ₁ : ℝ) := by exact_mod_cast hℓ₁
  have hsum_le : (∑ k : ι, (bipEdgeCount (H k) W₁ W₂ : ℝ)) ≤ (m' : ℝ) ^ 2 := by
    have hnat : ∑ k : ι, bipEdgeCount (H k) W₁ W₂ ≤ m' * m' := by
      rw [← bipEdgeCount_finset_sup_of_disjoint univ H W₁ W₂ (fun _ _ _ _ h ↦ hHH h)]
      exact (bipEdgeCount_le_mul _ W₁ W₂).trans_eq (by rw [hW₁, hW₂])
    simpa only [Nat.cast_sum, Nat.cast_mul, sq] using (Nat.cast_le.mpr hnat : (_ : ℝ) ≤ _)
  have hmul_le : ((Fintype.card ι : ℝ) * (1 / (ℓ₁ : ℝ) - η)) * (m' : ℝ) ^ 2 ≤
      1 * (m' : ℝ) ^ 2 := by
    have h1 := sum_le_sum fun k (_ : k ∈ (univ : Finset ι)) ↦
      (bipEdgeCount_bounds_of_regular hW₁ hW₂ (hreg k)).1
    rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc] at h1
    linarith [h1.trans hsum_le]
  have h1 : (Fintype.card ι : ℝ) * (1 / (ℓ₁ : ℝ) - η) ≤ 1 :=
    le_of_mul_le_mul_right hmul_le hm_pos
  have hgap_pos : 0 < 1 / (ℓ₁ : ℝ) - η := by
    have h1le : (1 : ℝ) ≤ ((ℓ₁ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos ℓ₁
    by_contra! hnonpos
    have : 1 * (1 / (ℓ₁ : ℝ)) ≤ ((ℓ₁ + 1 : ℕ) : ℝ) * η :=
      mul_le_mul h1le (by linarith) (by positivity) (by positivity)
    linarith
  have hstrict : 1 < ((ℓ₁ + 1 : ℕ) : ℝ) * (1 / (ℓ₁ : ℝ) - η) := by
    have hEq : ((ℓ₁ + 1 : ℕ) : ℝ) * (1 / (ℓ₁ : ℝ) - η) =
        1 + 1 / (ℓ₁ : ℝ) - ((ℓ₁ + 1 : ℕ) : ℝ) * η := by push_cast; field_simp [hℓ₁_pos.ne']
    linarith
  have hlt_N : Fintype.card ι < ℓ₁ + 1 := by
    exact_mod_cast (mul_lt_mul_iff_left₀ hgap_pos).mp (h1.trans_lt hstrict)
  omega

private theorem step3_reg_pair_slicing {V : Type*} {ℓ' ℓ₁ m' : ℕ} {ε₁ ε' : ℝ}
    (hℓ' : 1 ≤ ℓ') (hℓ₁ : ℓ₁ = 4 * ℓ' ^ 2)
    (hε₁_pos : 0 < ε₁) (hε₁_le : ε₁ ≤ (8 * (ℓ₁ : ℝ) ^ 2)⁻¹) (hε' : ε' = ε₁ ^ 6)
    {W₁ W₂ : Finset V} (hdisj : Disjoint W₁ W₂) (hW₁ : #W₁ = m') (hW₂ : #W₂ = m')
    (hm' : step3MinPartSize ε₁ ℓ' ≤ m')
    (R_pair : Fin ℓ' → SimpleGraph V)
    (hR_le : ∀ β, R_pair β ≤ bipartiteCrossGraph W₁ W₂)
    (hR_disj : Pairwise fun β₁ β₂ ↦ Disjoint (R_pair β₁) (R_pair β₂))
    (hR_cov : ∀ x ∈ W₁, ∀ y ∈ W₂, ∃ β, (R_pair β).Adj x y)
    (hR_reg : ∀ β, IsBipartiteEpsRegular (R_pair β) W₁ W₂ ε') :
    ∃ (S : Fin ℓ₁ → SimpleGraph V) (J : Finset (Fin ℓ₁)),
      (∀ α, S α ≤ bipartiteCrossGraph W₁ W₂) ∧
      Pairwise (fun α₁ α₂ ↦ Disjoint (S α₁) (S α₂)) ∧
      (∀ x ∈ W₁, ∀ y ∈ W₂, ∃ α, (S α).Adj x y) ∧
      (∀ α, IsBipartiteRegular (S α) W₁ W₂ ε₁ (1 / (ℓ₁ : ℝ))) ∧
      (∀ α, α ∉ J → ∃ β : Fin ℓ', ∀ x ∈ W₁, ∀ y ∈ W₂,
        (S α).Adj x y → (R_pair β).Adj x y) ∧
      (∑ α ∈ J, (bipEdgeCount (S α) W₁ W₂ : ℝ)) ≤ (m' : ℝ) ^ 2 / (ℓ' : ℝ) := by
  classical
  obtain ⟨hℓ₁_ge4, hε'_pos, hεt_pos, hε₂_pos, h2ε'_le, hmain_le, hε₁_lt_inv,
      hlt_inv, hprod_lt1⟩ := step3_param_bounds hℓ' hℓ₁ hε₁_pos hε₁_le hε'
  obtain ⟨ε_tilde, hεt_def⟩ : ∃ ε_tilde : ℝ, ε_tilde = 2 * ε' * (ℓ₁ : ℝ) * (ℓ' : ℝ) := ⟨_, rfl⟩
  obtain ⟨ε₂, hε₂_def⟩ : ∃ ε₂ : ℝ, ε₂ = 2 * ε_tilde := ⟨_, rfl⟩
  rw [← hεt_def] at hεt_pos hε₂_pos h2ε'_le hmain_le hlt_inv
  rw [← hε₂_def] at hε₂_pos h2ε'_le hmain_le hlt_inv
  have hℓ₁_posN : 1 ≤ ℓ₁ := by omega
  have hℓ₁_pos : (0 : ℝ) < (ℓ₁ : ℝ) := by exact_mod_cast hℓ₁_posN
  have hℓ'_pos : (0 : ℝ) < (ℓ' : ℝ) := by exact_mod_cast hℓ'
  have hm1 : 1 ≤ m' := (one_le_step3MinPartSize ε₁ ℓ').trans hm'
  have hm2_pos : (0 : ℝ) < (m' : ℝ) ^ 2 := by
    have : (0 : ℝ) < (m' : ℝ) := by exact_mod_cast hm1
    positivity
  have hm_slice1 : slicingBound ε' ℓ₁ ≤ m' := by
    rw [hε', hℓ₁]
    exact (le_max_left _ _).trans (step3MinPartSize_def ε₁ ℓ' ▸ hm')
  have hm_slice2 : slicingBound ε_tilde ℓ₁ ≤ m' := by
    rw [hεt_def, hε', hℓ₁]
    exact ((le_max_left _ _).trans (le_max_right _ _)).trans (step3MinPartSize_def ε₁ ℓ' ▸ hm')
  have hex_slice : ∀ β : Fin ℓ', ∃ (r_b : ℕ) (Fs : Fin (r_b + 1) → SimpleGraph V),
      (∀ γ, Fs γ ≤ R_pair β) ∧
      Pairwise (fun γ₁ γ₂ ↦ Disjoint (Fs γ₁) (Fs γ₂)) ∧
      (∀ u v, (R_pair β).Adj u v ↔ ∃ γ, (Fs γ).Adj u v) ∧
      (∀ γ : Fin r_b, IsBipartiteRegular (Fs γ.succ) W₁ W₂ (2 * ε') (1 / (ℓ₁ : ℝ))) ∧
      (bipEdgeCount (Fs 0) W₁ W₂ : ℝ) < (m' : ℝ) ^ 2 / (ℓ₁ : ℝ) := fun β ↦
    bipartite_slicing_lemma hε'_pos hℓ₁_posN hm_slice1 (R_pair β) hdisj hW₁ hW₂
      (fun u v h ↦ (bipartiteCrossGraph_adj.mp (hR_le β h)).2) (hR_reg β)
  choose r_R R_slice hRs_le hRs_disj hRs_cov hRs_reg hRs_zero using hex_slice
  let H₁ : (Σ β : Fin ℓ', Fin (r_R β)) → SimpleGraph V := fun p ↦ R_slice p.1 p.2.succ
  let Γ₀ : SimpleGraph V := (univ : Finset (Fin ℓ')).sup fun β ↦ R_slice β 0
  have hH₁_le : ∀ p : Σ β : Fin ℓ', Fin (r_R β), H₁ p ≤ bipartiteCrossGraph W₁ W₂ :=
    fun p ↦ (hRs_le p.1 p.2.succ).trans (hR_le p.1)
  have hH₁_disj : Pairwise fun p₁ p₂ : Σ β : Fin ℓ', Fin (r_R β) ↦ Disjoint (H₁ p₁) (H₁ p₂) := by
    rintro ⟨β₁, γ₁⟩ ⟨β₂, γ₂⟩ hne
    by_cases hβ : β₁ = β₂
    · subst hβ
      exact hRs_disj β₁ fun h ↦ hne (Sigma.ext rfl (heq_of_eq (Fin.succ_inj.mp h)))
    · exact (hR_disj hβ).mono (hRs_le β₁ _) (hRs_le β₂ _)
  have hΓ₀_le : Γ₀ ≤ bipartiteCrossGraph W₁ W₂ :=
    Finset.sup_le fun β _ ↦ (hRs_le β 0).trans (hR_le β)
  have hΓ₀_H₁_disj : ∀ p : Σ β : Fin ℓ', Fin (r_R β), Disjoint Γ₀ (H₁ p) := by
    intro ⟨β, γ⟩
    rw [SimpleGraph.disjoint_left]
    intro u v h1 h2
    rcases (finset_sup_adj univ (fun b ↦ R_slice b 0) u v).mp h1 with ⟨b, _, hb⟩
    by_cases hbβ : b = β
    · subst hbβ
      exact (hRs_disj b (Fin.succ_ne_zero γ).symm).le_bot ⟨hb, h2⟩
    · exact (hR_disj hbβ).le_bot ⟨hRs_le b 0 hb, hRs_le β γ.succ h2⟩
  have hΓ₀_H₁_cov :
      ∀ x ∈ W₁, ∀ y ∈ W₂, Γ₀.Adj x y ∨ ∃ p : Σ β : Fin ℓ', Fin (r_R β), (H₁ p).Adj x y := by
    intro x hx y hy
    rcases hR_cov x hx y hy with ⟨β, hβ⟩
    rcases (hRs_cov β x y).mp hβ with ⟨γ, hγ⟩
    exact Fin.cases
      (fun h0 ↦ Or.inl ((finset_sup_adj univ (fun b ↦ R_slice b 0) x y).mpr ⟨β, mem_univ β, h0⟩))
      (fun c hc ↦ Or.inr ⟨⟨β, c⟩, hc⟩) γ hγ
  have hN₁_le : Fintype.card (Σ β : Fin ℓ', Fin (r_R β)) ≤ ℓ₁ :=
    card_pieces_le_of_regular hW₁ hW₂ hm1 hℓ₁_posN hH₁_disj (fun p ↦ hRs_reg p.1 p.2)
      ((lt_div_iff₀ hℓ₁_pos).mpr (by linarith))
  have hΓ₀_epsReg : IsBipartiteEpsRegular Γ₀ W₁ W₂ ε_tilde := by
    have hcomp := complement_regular_of_disjoint_slices hdisj hΓ₀_le hH₁_le hΓ₀_H₁_disj hH₁_disj
      hΓ₀_H₁_cov (fun p ↦ hRs_reg p.1 p.2)
    have hN₁_R : (Fintype.card (Σ β : Fin ℓ', Fin (r_R β)) : ℝ) ≤ (ℓ₁ : ℝ) :=
      Nat.cast_le.mpr hN₁_le
    refine isBipartiteEpsRegular_iff.mpr
      ⟨1 - (Fintype.card (Σ β : Fin ℓ', Fin (r_R β)) : ℝ) / (ℓ₁ : ℝ),
        by linarith [div_le_one_of_le₀ hN₁_R hℓ₁_pos.le],
        by linarith [show 0 ≤ (Fintype.card (Σ β : Fin ℓ', Fin (r_R β)) : ℝ) / (ℓ₁ : ℝ)
          by positivity], ?_⟩
    refine hcomp.mono_eps ?_
    rw [hεt_def]
    have hℓ'1 : (1 : ℝ) ≤ (ℓ' : ℝ) := Nat.one_le_cast.mpr hℓ'
    linarith [mul_le_mul_of_nonneg_right hN₁_R (by positivity : 0 ≤ 2 * ε'),
      mul_le_mul_of_nonneg_left hℓ'1 (by positivity : 0 ≤ 2 * ε' * (ℓ₁ : ℝ))]
  have hΓ₀_edges : (bipEdgeCount Γ₀ W₁ W₂ : ℝ) ≤ (m' : ℝ) ^ 2 / (4 * (ℓ' : ℝ)) := by
    have hdisj0 : ∀ b₁ ∈ (univ : Finset (Fin ℓ')), ∀ b₂ ∈ (univ : Finset (Fin ℓ')),
        b₁ ≠ b₂ → Disjoint (R_slice b₁ 0) (R_slice b₂ 0) :=
      fun b₁ _ b₂ _ hne ↦ (hR_disj hne).mono (hRs_le b₁ 0) (hRs_le b₂ 0)
    have hsum : (bipEdgeCount Γ₀ W₁ W₂ : ℝ) =
        ∑ β : Fin ℓ', (bipEdgeCount (R_slice β 0) W₁ W₂ : ℝ) := by
      exact_mod_cast bipEdgeCount_finset_sup_of_disjoint univ (fun β ↦ R_slice β 0) W₁ W₂ hdisj0
    rw [hsum]
    calc
      ∑ β : Fin ℓ', (bipEdgeCount (R_slice β 0) W₁ W₂ : ℝ)
        ≤ ∑ _β : Fin ℓ', (m' : ℝ) ^ 2 / (ℓ₁ : ℝ) := sum_le_sum fun β _ ↦ (hRs_zero β).le
      _ = (m' : ℝ) ^ 2 / (4 * (ℓ' : ℝ)) := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hℓ₁]
          push_cast; field_simp [hℓ'_pos.ne']
  obtain ⟨r_Γ, Γ_slice, hΓs_le, hΓs_disj, hΓs_cov, hΓs_reg, hZ_lt⟩ :=
    bipartite_slicing_lemma hεt_pos hℓ₁_posN hm_slice2 Γ₀ hdisj hW₁ hW₂
      (fun u v h ↦ (bipartiteCrossGraph_adj.mp (hΓ₀_le h)).2) hΓ₀_epsReg
  let Z : SimpleGraph V := Γ_slice 0
  let piece : Fin r_Γ ⊕ (Σ β : Fin ℓ', Fin (r_R β)) → SimpleGraph V :=
    Sum.elim (fun δ ↦ Γ_slice δ.succ) H₁
  have hpiece_le : ∀ k, piece k ≤ bipartiteCrossGraph W₁ W₂ := by
    rintro (δ | p)
    · exact (hΓs_le δ.succ).trans hΓ₀_le
    · exact hH₁_le p
  have hpiece_disj : Pairwise fun k₁ k₂ ↦ Disjoint (piece k₁) (piece k₂) := by
    rintro (δ₁ | p₁) (δ₂ | p₂) hne
    · exact hΓs_disj fun h ↦ hne (congrArg Sum.inl (Fin.succ_inj.mp h))
    · exact (hΓ₀_H₁_disj p₂).mono_left (hΓs_le δ₁.succ)
    · exact (hΓ₀_H₁_disj p₁).symm.mono_right (hΓs_le δ₂.succ)
    · exact hH₁_disj fun h ↦ hne (congrArg Sum.inr h)
  have hZ_le_Γ₀ : Z ≤ Γ₀ := hΓs_le 0
  have hZ_le : Z ≤ bipartiteCrossGraph W₁ W₂ := hZ_le_Γ₀.trans hΓ₀_le
  have hZ_piece_disj : ∀ k, Disjoint Z (piece k) := by
    rintro (δ | p)
    · exact hΓs_disj (Fin.succ_ne_zero δ).symm
    · exact (hΓ₀_H₁_disj p).mono_left hZ_le_Γ₀
  have hZ_piece_cov : ∀ x ∈ W₁, ∀ y ∈ W₂, Z.Adj x y ∨ ∃ k, (piece k).Adj x y := by
    intro x hx y hy
    rcases hΓ₀_H₁_cov x hx y hy with h0 | ⟨p, hp⟩
    · rcases (hΓs_cov x y).mp h0 with ⟨γ, hγ⟩
      exact Fin.cases (fun h ↦ Or.inl h) (fun δ hδ ↦ Or.inr ⟨Sum.inl δ, hδ⟩) γ hγ
    · exact Or.inr ⟨Sum.inr p, hp⟩
  have hpiece_reg : ∀ k, IsBipartiteRegular (piece k) W₁ W₂ ε₂ (1 / (ℓ₁ : ℝ)) := by
    rintro (δ | p)
    · simpa only [piece, Sum.elim_inl, hε₂_def] using hΓs_reg δ
    · exact (hRs_reg p.1 p.2).mono_eps h2ε'_le
  obtain ⟨r, hr_card⟩ : ∃ r : ℕ, Fintype.card (Fin r_Γ ⊕ (Σ β : Fin ℓ', Fin (r_R β))) = r :=
    ⟨_, rfl⟩
  have hr_le_ℓ₁ : r ≤ ℓ₁ :=
    hr_card ▸ card_pieces_le_of_regular hW₁ hW₂ hm1 hℓ₁_posN hpiece_disj hpiece_reg hlt_inv
  have htotal_edges :
      (bipEdgeCount Z W₁ W₂ : ℝ) + ∑ k, (bipEdgeCount (piece k) W₁ W₂ : ℝ) = (m' : ℝ) ^ 2 := by
    simpa only [hW₁, hW₂, sq] using
      bipEdgeCount_add_sum_of_partition hdisj Subset.rfl Subset.rfl hZ_le hpiece_le
        hZ_piece_disj hpiece_disj hZ_piece_cov
  have hr_ge : ℓ₁ - 1 ≤ r := by
    by_contra! hlt_r
    have hr_le2 : r + 2 ≤ ℓ₁ := by omega
    have hsum_up : ∑ k, (bipEdgeCount (piece k) W₁ W₂ : ℝ) ≤
        (r : ℝ) * ((1 / (ℓ₁ : ℝ) + ε₂) * (m' : ℝ) ^ 2) := by
      have h1 := sum_le_sum fun k (_ : k ∈ univ) ↦
        (bipEdgeCount_bounds_of_regular hW₁ hW₂ (hpiece_reg k)).2
      rwa [sum_const, card_univ, hr_card, nsmul_eq_mul] at h1
    have hlt_m2 : 1 * (m' : ℝ) ^ 2 <
        (1 / (ℓ₁ : ℝ) + (r : ℝ) * (1 / (ℓ₁ : ℝ) + ε₂)) * (m' : ℝ) ^ 2 := by
      linarith [show (m' : ℝ) ^ 2 / (ℓ₁ : ℝ) = (1 / (ℓ₁ : ℝ)) * (m' : ℝ) ^ 2 by ring,
        show (1 / (ℓ₁ : ℝ) + (r : ℝ) * (1 / (ℓ₁ : ℝ) + ε₂)) * (m' : ℝ) ^ 2 =
          (1 / (ℓ₁ : ℝ)) * (m' : ℝ) ^ 2 +
            (r : ℝ) * ((1 / (ℓ₁ : ℝ) + ε₂) * (m' : ℝ) ^ 2) by ring]
    have h1_lt := lt_of_mul_lt_mul_right hlt_m2 hm2_pos.le
    have hr_le_sub : (r : ℝ) ≤ (ℓ₁ : ℝ) - 2 := by
      have : ((r + 2 : ℕ) : ℝ) ≤ (ℓ₁ : ℝ) := by exact_mod_cast hr_le2
      push_cast at this; linarith
    have hr_mul_le := mul_le_mul_of_nonneg_right hr_le_sub (by positivity : 0 ≤ 1 / (ℓ₁ : ℝ) + ε₂)
    have hr_ε₂ : ((ℓ₁ : ℝ) - 2) * ε₂ < 1 / (ℓ₁ : ℝ) :=
      (mul_le_mul_of_nonneg_right (by push_cast; linarith) hε₂_pos.le).trans_lt hlt_inv
    linarith [show 1 / (ℓ₁ : ℝ) + ((ℓ₁ : ℝ) - 2) * (1 / (ℓ₁ : ℝ) + ε₂) =
      1 - 1 / (ℓ₁ : ℝ) + ((ℓ₁ : ℝ) - 2) * ε₂ by field_simp [hℓ₁_pos.ne']; ring]
  have hquarter_le : (m' : ℝ) ^ 2 / (4 * (ℓ' : ℝ)) ≤ (m' : ℝ) ^ 2 / (ℓ' : ℝ) :=
    div_le_div_of_nonneg_left (sq_nonneg _) hℓ'_pos (by linarith)
  have hsum_le_of_le_Γ₀ : ∀ (S : Fin ℓ₁ → SimpleGraph V) (J : Finset (Fin ℓ₁)),
      Pairwise (fun α₁ α₂ ↦ Disjoint (S α₁) (S α₂)) → (∀ α ∈ J, S α ≤ Γ₀) →
      (∑ α ∈ J, (bipEdgeCount (S α) W₁ W₂ : ℝ)) ≤ (m' : ℝ) ^ 2 / (ℓ' : ℝ) := by
    intro S J hS_disj hJ_le
    have hnat : ∑ α ∈ J, bipEdgeCount (S α) W₁ W₂ ≤ bipEdgeCount Γ₀ W₁ W₂ := by
      rw [← bipEdgeCount_finset_sup_of_disjoint J S W₁ W₂ (fun _ _ _ _ h ↦ hS_disj h)]
      exact bipEdgeCount_mono_graph (Finset.sup_le hJ_le) W₁ W₂
    exact (by exact_mod_cast hnat : (_ : ℝ) ≤ _).trans (hΓ₀_edges.trans hquarter_le)
  rcases (by omega : r = ℓ₁ - 1 ∨ r = ℓ₁) with hr_eq | hr_eq
  · -- Branch A: `r = ℓ₁ - 1`
    have hcard_opt :
        Fintype.card (Option (Fin r_Γ ⊕ (Σ β : Fin ℓ', Fin (r_R β)))) = ℓ₁ := by
      rw [Fintype.card_option, hr_card, hr_eq]; omega
    let e : Fin ℓ₁ ≃ Option (Fin r_Γ ⊕ (Σ β : Fin ℓ', Fin (r_R β))) :=
      (Fintype.equivFinOfCardEq hcard_opt).symm
    let S : Fin ℓ₁ → SimpleGraph V := fun α ↦ (e α).elim Z piece
    let J : Finset (Fin ℓ₁) := univ.filter fun α ↦ (e α).elim true Sum.isLeft
    have hZ_reg : IsBipartiteRegular Z W₁ W₂ ε₁ (1 / (ℓ₁ : ℝ)) := by
      have hcomp := complement_regular_of_disjoint_slices hdisj hZ_le hpiece_le hZ_piece_disj
        hpiece_disj hZ_piece_cov hpiece_reg
      have hd_eq :
          1 - (Fintype.card (Fin r_Γ ⊕ (Σ β : Fin ℓ', Fin (r_R β))) : ℝ) / (ℓ₁ : ℝ) =
            1 / (ℓ₁ : ℝ) := by
        rw [hr_card, hr_eq]
        have hsub : ((ℓ₁ - 1 : ℕ) : ℝ) + 1 = (ℓ₁ : ℝ) := by
          exact_mod_cast (by omega : ℓ₁ - 1 + 1 = ℓ₁)
        field_simp [hℓ₁_pos.ne']; linarith
      rw [hd_eq] at hcomp
      exact hcomp.mono_eps ((mul_le_mul_of_nonneg_right
        (by rw [hr_card]; exact_mod_cast (by omega : r ≤ ℓ₁ + 1)) hε₂_pos.le).trans hmain_le)
    have hS_disj : Pairwise fun α₁ α₂ : Fin ℓ₁ ↦ Disjoint (S α₁) (S α₂) := by
      intro α₁ α₂ hne
      have he : e α₁ ≠ e α₂ := e.injective.ne hne
      dsimp only [S]
      cases h1 : e α₁ <;> cases h2 : e α₂
      · exact absurd (h1.trans h2.symm) he
      · exact hZ_piece_disj _
      · exact (hZ_piece_disj _).symm
      · exact hpiece_disj fun hk ↦ he (by rw [h1, h2, hk])
    refine ⟨S, J, ?_, hS_disj, ?_, ?_, ?_, hsum_le_of_le_Γ₀ S J hS_disj ?_⟩
    · intro α; dsimp only [S]; cases e α <;> [exact hZ_le; exact hpiece_le _]
    · intro x hx y hy
      rcases hZ_piece_cov x hx y hy with hZ | ⟨k, hk⟩
      · exact ⟨e.symm none, by simp only [S, Equiv.apply_symm_apply, Option.elim_none]; exact hZ⟩
      · exact ⟨e.symm (some k),
          by simp only [S, Equiv.apply_symm_apply, Option.elim_some]; exact hk⟩
    · intro α; dsimp only [S]; cases e α
      · exact hZ_reg
      · exact (hpiece_reg _).mono_eps (by
          linarith [mul_le_mul_of_nonneg_right
            (by exact_mod_cast Nat.succ_pos ℓ₁ : (1 : ℝ) ≤ ((ℓ₁ + 1 : ℕ) : ℝ)) hε₂_pos.le])
    · intro α hα
      simp only [J, mem_filter, mem_univ, true_and] at hα
      rcases heα : e α with _ | (δ | ⟨β, γ⟩)
      · rw [heα] at hα; exact absurd rfl hα
      · rw [heα] at hα; exact absurd rfl hα
      · refine ⟨β, fun x _ y _ hadj ↦ ?_⟩
        dsimp only [S] at hadj; rw [heα] at hadj
        exact hRs_le β γ.succ hadj
    · intro α hα
      simp only [J, mem_filter, mem_univ, true_and] at hα
      dsimp only [S]
      rcases heα : e α with _ | (δ | p)
      · exact hZ_le_Γ₀
      · exact hΓs_le δ.succ
      · rw [heα] at hα; exact False.elim (Bool.false_ne_true hα)
  · -- Branch B: `r = ℓ₁`
    let e : Fin ℓ₁ ≃ Fin r_Γ ⊕ (Σ β : Fin ℓ', Fin (r_R β)) :=
      (Fintype.equivFinOfCardEq (hr_card.trans hr_eq)).symm
    have hZ_up : (bipEdgeCount Z W₁ W₂ : ℝ) ≤ (ℓ₁ : ℝ) * ε₂ * (m' : ℝ) ^ 2 := by
      have h1 := sum_le_sum fun k (_ : k ∈ univ) ↦
        (bipEdgeCount_bounds_of_regular hW₁ hW₂ (hpiece_reg k)).1
      rw [sum_const, card_univ, hr_card, hr_eq, nsmul_eq_mul] at h1
      have hexp : (ℓ₁ : ℝ) * ((1 / (ℓ₁ : ℝ) - ε₂) * (m' : ℝ) ^ 2) =
          (m' : ℝ) ^ 2 - (ℓ₁ : ℝ) * ε₂ * (m' : ℝ) ^ 2 := by field_simp [hℓ₁_pos.ne']
      linarith
    have hZ_reg0 : IsBipartiteRegular Z W₁ W₂ ((ℓ₁ : ℝ) * ε₂) 0 := by
      rw [isBipartiteRegular_iff]
      intro X' hX' Y' hY'
      have hle : (bipEdgeCount Z X' Y' : ℝ) ≤ (bipEdgeCount Z W₁ W₂ : ℝ) := by
        exact_mod_cast bipEdgeCount_mono_sets hX' hY'
      rw [zero_mul, zero_mul, sub_zero, abs_of_nonneg (Nat.cast_nonneg _), hW₁, hW₂]
      linarith [show (ℓ₁ : ℝ) * ε₂ * (m' : ℝ) * (m' : ℝ) =
        (ℓ₁ : ℝ) * ε₂ * (m' : ℝ) ^ 2 by ring]
    let k₀ : Fin r_Γ ⊕ (Σ β : Fin ℓ', Fin (r_R β)) :=
      if hΓ : 1 ≤ r_Γ then Sum.inl ⟨0, hΓ⟩ else e ⟨0, hℓ₁_posN⟩
    let S : Fin ℓ₁ → SimpleGraph V := fun α ↦
      if e α = k₀ then Z ⊔ piece k₀ else piece (e α)
    have hS_le : ∀ α, S α ≤ bipartiteCrossGraph W₁ W₂ := by
      intro α; dsimp only [S]; split_ifs
      · exact sup_le hZ_le (hpiece_le k₀)
      · exact hpiece_le (e α)
    have hS_disj : Pairwise fun α₁ α₂ : Fin ℓ₁ ↦ Disjoint (S α₁) (S α₂) := by
      intro α₁ α₂ hne
      have he : e α₁ ≠ e α₂ := e.injective.ne hne
      dsimp only [S]
      split_ifs with h1 h2 h2
      · exact absurd (h1.trans h2.symm) he
      · exact disjoint_sup_left.mpr ⟨hZ_piece_disj (e α₂), hpiece_disj (h1 ▸ he)⟩
      · exact disjoint_sup_right.mpr ⟨(hZ_piece_disj (e α₁)).symm, hpiece_disj (h2 ▸ he)⟩
      · exact hpiece_disj he
    have hS_cov : ∀ x ∈ W₁, ∀ y ∈ W₂, ∃ α, (S α).Adj x y := by
      intro x hx y hy
      rcases hZ_piece_cov x hx y hy with hZ | ⟨k, hk⟩
      · refine ⟨e.symm k₀, ?_⟩
        simp only [S, Equiv.apply_symm_apply, ↓reduceIte, SimpleGraph.sup_adj]
        exact Or.inl hZ
      · refine ⟨e.symm k, ?_⟩
        simp only [S, Equiv.apply_symm_apply]
        split_ifs with hk0
        · exact (SimpleGraph.sup_adj _ _ _ _).mpr (Or.inr (hk0 ▸ hk))
        · exact hk
    have hS_reg : ∀ α : Fin ℓ₁, IsBipartiteRegular (S α) W₁ W₂ ε₁ (1 / (ℓ₁ : ℝ)) := by
      intro α; dsimp only [S]; split_ifs
      · have hsup := hZ_reg0.sup_of_disjoint
          (fun x _ y _ ⟨hz, hp⟩ ↦ (hZ_piece_disj k₀).le_bot ⟨hz, hp⟩) (hpiece_reg k₀)
        rw [zero_add] at hsup
        refine hsup.mono_eps (le_trans ?_ hmain_le); push_cast; linarith
      · refine (hpiece_reg (e α)).mono_eps (le_trans ?_ hmain_le)
        linarith [mul_le_mul_of_nonneg_right
          (Nat.one_le_cast.mpr (Nat.succ_pos ℓ₁) : (1 : ℝ) ≤ ((ℓ₁ + 1 : ℕ) : ℝ)) hε₂_pos.le]
    by_cases hΓ : 1 ≤ r_Γ
    · have hk₀_eq : k₀ = Sum.inl ⟨0, hΓ⟩ := by simp only [k₀, hΓ, ↓reduceDIte]
      let J : Finset (Fin ℓ₁) := univ.filter fun α ↦ (e α).isLeft
      refine ⟨S, J, hS_le, hS_disj, hS_cov, hS_reg, ?_, hsum_le_of_le_Γ₀ S J hS_disj ?_⟩
      · intro α hα
        simp only [J, mem_filter, mem_univ, true_and] at hα
        rcases heα : e α with δ | ⟨β, γ⟩
        · rw [heα] at hα; exact absurd rfl hα
        · have hne_k₀ : e α ≠ k₀ := by rw [heα, hk₀_eq]; exact Sum.inr_ne_inl
          refine ⟨β, fun x _ y _ hadj ↦ ?_⟩
          dsimp only [S] at hadj
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne_k₀, heα] at hadj
          exact hRs_le β γ.succ hadj
      · intro α hα
        simp only [J, mem_filter, mem_univ, true_and] at hα
        rcases heα : e α with δ | p
        · dsimp only [S]; rw [heα]; split_ifs with hEq
          · rw [← hEq]; exact sup_le hZ_le_Γ₀ (hΓs_le δ.succ)
          · exact hΓs_le δ.succ
        · rw [heα] at hα; exact False.elim (Bool.false_ne_true hα)
    · have hr_Γ0 : r_Γ = 0 := by omega
      refine ⟨S, {e.symm k₀}, hS_le, hS_disj, hS_cov, hS_reg, ?_, ?_⟩
      · intro α hα
        rw [mem_singleton] at hα
        have hne_k₀ : e α ≠ k₀ := fun h ↦ hα (by rw [← h, Equiv.symm_apply_apply])
        rcases heα : e α with δ | ⟨β, γ⟩
        · exact Fin.elim0 (hr_Γ0 ▸ δ)
        · refine ⟨β, fun x _ y _ hadj ↦ ?_⟩
          dsimp only [S] at hadj
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne_k₀, heα] at hadj
          exact hRs_le β γ.succ hadj
      · rw [sum_singleton]
        have hk₀_le := (bipEdgeCount_bounds_of_regular hW₁ hW₂ (hS_reg (e.symm k₀))).2
        have hcoef_le : 1 / (ℓ₁ : ℝ) + ε₁ ≤ 1 / (ℓ' : ℝ) := by
          have h2_le : 2 / (ℓ₁ : ℝ) ≤ 1 / (ℓ' : ℝ) := by
            rw [div_le_div_iff₀ hℓ₁_pos hℓ'_pos, hℓ₁]
            push_cast
            have : (1 : ℝ) ≤ (ℓ' : ℝ) := by exact_mod_cast hℓ'
            nlinarith
          linarith [hε₁_lt_inv.le, show 1 / (ℓ₁ : ℝ) + 1 / (ℓ₁ : ℝ) = 2 / (ℓ₁ : ℝ) by ring]
        linarith [mul_le_mul_of_nonneg_right hcoef_le (sq_nonneg (m' : ℝ)),
          show 1 / (ℓ' : ℝ) * (m' : ℝ) ^ 2 = (m' : ℝ) ^ 2 / (ℓ' : ℝ) by ring]

/-- Equitable density slicing of a vertex-and-pair partition: given a `(τ₁, t₁, ℓ')`-partition `R`
whose vertex classes have size `m' ≥ step3MinPartSize ε₁ ℓ'`, with `ℓ₁ = 4 * ℓ' ^ 2`,
`0 < ε₁ ≤ (8 * ℓ₁ ^ 2)⁻¹`, and `ε' = ε₁ ^ 6`, there exists a `(τ₁, t₁, ℓ₁, ε₁)`-equitable
partition `P₁` on the same vertex classes `(R.V₀, R.part)` such that for every pair `(i, j)` in
`reg2`, the slices in `badSlices R P₁ i j` contain at most `(m') ^ 2 / ℓ'` cross-edges. -/
theorem step3_slicing {V : Type*} [Fintype V] {t₁ ℓ' ℓ₁ m' : ℕ} {τ₁ ε₁ ε' : ℝ}
    {R : VertexPairPartition V t₁ ℓ'} (hR : IsPairPartition τ₁ R)
    (hℓ₁ : ℓ₁ = 4 * ℓ' ^ 2)
    (hε₁_pos : 0 < ε₁) (hε₁_le : ε₁ ≤ (8 * (ℓ₁ : ℝ) ^ 2)⁻¹)
    (hε' : ε' = ε₁ ^ 6)
    (hpart_card : ∀ i : Fin t₁, #(R.part i) = m')
    (hm' : step3MinPartSize ε₁ ℓ' ≤ m')
    (reg2 : Finset (Fin t₁ × Fin t₁))
    (hreg2 : ∀ i j : Fin t₁, (i, j) ∈ reg2 →
      i ≠ j ∧
        ∀ β : Fin ℓ', IsBipartiteEpsRegular (R.pairGraph i j β) (R.part i) (R.part j) ε') :
    ∃ P₁ : VertexPairPartition V t₁ ℓ₁,
      P₁.V₀ = R.V₀ ∧
      P₁.part = R.part ∧
      IsEquitablePartition τ₁ ε₁ P₁ ∧
      (∀ i j : Fin t₁, (i, j) ∈ reg2 →
        (∑ α ∈ badSlices R P₁ i j,
          (bipEdgeCount (P₁.pairGraph i j α) (R.part i) (R.part j) : ℝ)) ≤
            (m' : ℝ) ^ 2 / (ℓ' : ℝ)) := by
  classical
  rcases isPairPartition_iff.mp hR with
    ⟨hτ₁, ht₁, hℓ', hdisj₀, hdisj_part, hcov_V, hV₀_card, hpart_eq,
      hR_sym, hR_cross, hR_disj, hR_cov⟩
  have hℓ₁_ge1 : 1 ≤ ℓ₁ := by rw [hℓ₁]; nlinarith
  have hm_comp : completeSlicingBound ε₁ ℓ₁ ≤ m' := by
    rw [hℓ₁]
    exact (le_max_right _ _).trans ((le_max_right _ _).trans (step3MinPartSize_def ε₁ ℓ' ▸ hm'))
  have hex_pair : ∀ (i j : Fin t₁), i < j →
      ∃ (S : Fin ℓ₁ → SimpleGraph V) (J : Finset (Fin ℓ₁)),
        (∀ α, S α ≤ bipartiteCrossGraph (R.part i) (R.part j)) ∧
        Pairwise (fun α₁ α₂ ↦ Disjoint (S α₁) (S α₂)) ∧
        (∀ x ∈ R.part i, ∀ y ∈ R.part j, ∃ α, (S α).Adj x y) ∧
        (∀ α, IsBipartiteRegular (S α) (R.part i) (R.part j) ε₁ (1 / (ℓ₁ : ℝ))) ∧
        (((i, j) ∈ reg2 ∨ (j, i) ∈ reg2) →
          (∀ α, α ∉ J → ∃ β : Fin ℓ', ∀ x ∈ R.part i, ∀ y ∈ R.part j,
            (S α).Adj x y → (R.pairGraph i j β).Adj x y) ∧
          (∑ α ∈ J, (bipEdgeCount (S α) (R.part i) (R.part j) : ℝ)) ≤
            (m' : ℝ) ^ 2 / (ℓ' : ℝ)) := by
    intro i j hlt
    have hne : i ≠ j := ne_of_lt hlt
    have hdisj_ij : Disjoint (R.part i) (R.part j) := hdisj_part hne
    by_cases hmem : (i, j) ∈ reg2 ∨ (j, i) ∈ reg2
    · have hreg_ij : ∀ β : Fin ℓ',
          IsBipartiteEpsRegular (R.pairGraph i j β) (R.part i) (R.part j) ε' := fun β ↦
        hmem.elim (fun hij ↦ (hreg2 i j hij).2 β)
          (fun hji ↦ hR_sym i j β ▸ ((hreg2 j i hji).2 β).symm)
      have hR_le_ij : ∀ β : Fin ℓ',
          R.pairGraph i j β ≤ bipartiteCrossGraph (R.part i) (R.part j) := fun β u v hadj ↦
        bipartiteCrossGraph_adj.mpr
          ⟨(R.pairGraph i j β).ne_of_adj hadj, hR_cross i j hne β u v hadj⟩
      obtain ⟨S, J, hS_le, hS_disj, hS_cov, hS_reg, hJ_good, hJ_sum⟩ :=
        step3_reg_pair_slicing hℓ' hℓ₁ hε₁_pos hε₁_le hε' hdisj_ij
          (hpart_card i) (hpart_card j) hm' (R.pairGraph i j) hR_le_ij
          (hR_disj i j hne) (hR_cov i j hne) hreg_ij
      exact ⟨S, J, hS_le, hS_disj, hS_cov, hS_reg, fun _ ↦ ⟨hJ_good, hJ_sum⟩⟩
    · obtain ⟨S, hS_le, hS_disj, hS_cov, hS_reg⟩ :=
        complete_bipartite_slicing hε₁_pos hℓ₁_ge1 hm_comp hdisj_ij
          (hpart_card i) (hpart_card j)
      exact ⟨S, ∅, hS_le, hS_disj, hS_cov, hS_reg, fun h ↦ absurd h hmem⟩
  choose S_lt J_lt hS_lt_le hS_lt_disj hS_lt_cov hS_lt_reg hJ_lt_spec using hex_pair
  let P₁ : VertexPairPartition V t₁ ℓ₁ :=
    { V₀ := R.V₀
      part := R.part
      pairGraph := fun i j α ↦
        if hlt : i < j then S_lt i j hlt α
        else if hgt : j < i then S_lt j i hgt α
        else ⊥ }
  have hP₁_lt : ∀ {i j : Fin t₁} (hlt : i < j) (α : Fin ℓ₁),
      P₁.pairGraph i j α = S_lt i j hlt α := fun hlt α ↦ by simp only [P₁, hlt, ↓reduceDIte]
  have hP₁_sym : ∀ (i j : Fin t₁) (α : Fin ℓ₁), P₁.pairGraph i j α = P₁.pairGraph j i α := by
    intro i j α
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · have hn : ¬ j < i := asymm hlt; simp only [P₁, hlt, hn, ↓reduceDIte]
    · rfl
    · have hn : ¬ i < j := asymm hgt; simp only [P₁, hgt, hn, ↓reduceDIte]
  have hP₁_pair : IsPairPartition τ₁ P₁ := by
    refine isPairPartition_iff.mpr ⟨hτ₁, ht₁, hℓ₁_ge1, hdisj₀, hdisj_part, hcov_V,
      hV₀_card, hpart_eq, hP₁_sym, ?_, ?_, ?_⟩
    · intro i j hne α u v hadj
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [hP₁_lt hlt α] at hadj
        exact (bipartiteCrossGraph_adj.mp (hS_lt_le i j hlt α hadj)).2
      · rw [hP₁_sym i j α, hP₁_lt hgt α] at hadj
        exact (bipartiteCrossGraph_adj.mp (hS_lt_le j i hgt α hadj)).2.symm
    · intro i j hne α₁ α₂ hα
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [hP₁_lt hlt α₁, hP₁_lt hlt α₂]
        exact hS_lt_disj i j hlt hα
      · rw [hP₁_sym i j α₁, hP₁_sym i j α₂, hP₁_lt hgt α₁, hP₁_lt hgt α₂]
        exact hS_lt_disj j i hgt hα
    · intro i j hne x hx y hy
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · obtain ⟨α, hα⟩ := hS_lt_cov i j hlt x hx y hy
        exact ⟨α, by rwa [hP₁_lt hlt α]⟩
      · obtain ⟨α, hα⟩ := hS_lt_cov j i hgt y hy x hx
        exact ⟨α, by rw [hP₁_sym i j α, hP₁_lt hgt α]; exact hα.symm⟩
  have hP₁_eq : IsEquitablePartition τ₁ ε₁ P₁ := by
    refine isEquitablePartition_iff.mpr ⟨hP₁_pair, hε₁_pos, fun i j hne α ↦ ?_⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [hP₁_lt hlt α]; exact hS_lt_reg i j hlt α
    · rw [hP₁_sym i j α, hP₁_lt hgt α]; exact (hS_lt_reg j i hgt α).symm
  have hbound_lt : ∀ (i j : Fin t₁) (hlt : i < j),
      ((i, j) ∈ reg2 ∨ (j, i) ∈ reg2) →
        (∑ α ∈ badSlices R P₁ i j,
          (bipEdgeCount (P₁.pairGraph i j α) (R.part i) (R.part j) : ℝ)) ≤
            (m' : ℝ) ^ 2 / (ℓ' : ℝ) := by
    intro i j hlt hmem
    obtain ⟨hJ_good, hJ_sum⟩ := hJ_lt_spec i j hlt hmem
    have hsub : badSlices R P₁ i j ⊆ J_lt i j hlt := by
      intro α hα
      by_contra hnotJ
      apply mem_badSlices_iff.mp hα
      obtain ⟨β, hβ⟩ := hJ_good α hnotJ
      exact ⟨β, fun x hx y hy hadj ↦ hβ x hx y hy (by rwa [hP₁_lt hlt α] at hadj)⟩
    calc
      (∑ α ∈ badSlices R P₁ i j,
          (bipEdgeCount (P₁.pairGraph i j α) (R.part i) (R.part j) : ℝ))
        ≤ ∑ α ∈ J_lt i j hlt,
            (bipEdgeCount (P₁.pairGraph i j α) (R.part i) (R.part j) : ℝ) :=
          sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.cast_nonneg _
      _ = ∑ α ∈ J_lt i j hlt,
            (bipEdgeCount (S_lt i j hlt α) (R.part i) (R.part j) : ℝ) :=
          sum_congr rfl fun α _ ↦ by rw [hP₁_lt hlt α]
      _ ≤ (m' : ℝ) ^ 2 / (ℓ' : ℝ) := hJ_sum
  refine ⟨P₁, rfl, rfl, hP₁_eq, fun i j hij ↦ ?_⟩
  rcases lt_or_gt_of_ne (hreg2 i j hij).1 with hlt | hgt
  · exact hbound_lt i j hlt (Or.inl hij)
  · rw [badSlices_comm (hR_sym i j) (hP₁_sym i j),
      sum_congr rfl (fun α _ ↦ by rw [hP₁_sym i j α, bipEdgeCount_comm])]
    exact hbound_lt j i hgt (Or.inr hij)

/-- Specialization of `step3_slicing` to the regular pair set `reg2Pairs R ε'`. -/
theorem step3_slicing_reg2Pairs {V : Type*} [Fintype V] {t t' ℓ' ℓ₁ m' : ℕ} {τ₁ ε₁ ε' : ℝ}
    {R : VertexPairPartition V (t * t') ℓ'} (hR : IsPairPartition τ₁ R)
    (hℓ₁ : ℓ₁ = 4 * ℓ' ^ 2)
    (hε₁_pos : 0 < ε₁) (hε₁_le : ε₁ ≤ (8 * (ℓ₁ : ℝ) ^ 2)⁻¹)
    (hε' : ε' = ε₁ ^ 6)
    (hpart_card : ∀ i : Fin (t * t'), #(R.part i) = m')
    (hm' : step3MinPartSize ε₁ ℓ' ≤ m') :
    ∃ P₁ : VertexPairPartition V (t * t') ℓ₁,
      P₁.V₀ = R.V₀ ∧
      P₁.part = R.part ∧
      IsEquitablePartition τ₁ ε₁ P₁ ∧
      (∀ i j : Fin (t * t'), (i, j) ∈ reg2Pairs R ε' →
        (∑ α ∈ badSlices R P₁ i j,
          (bipEdgeCount (P₁.pairGraph i j α) (R.part i) (R.part j) : ℝ)) ≤
            (m' : ℝ) ^ 2 / (ℓ' : ℝ)) := by
  exact step3_slicing hR hℓ₁ hε₁_pos hε₁_le hε' hpart_card hm' (reg2Pairs R ε')
    fun _ _ h ↦ ⟨ne_of_mem_reg2Pairs h, (mk_mem_reg2Pairs_iff.mp h).2⟩

end Step3Slicing

end Papers.arxiv_2608_24740

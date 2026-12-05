module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chirag Pabbaraju, "Optimal Unambiguous DNFs
   and Alon-Saks-Seymour", arXiv:2608.02533, https://arxiv.org/abs/2608.02533. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_02533.ConstantGadgetLifting

import CslibFrontier.Computability.Communication.Nondeterministic.CoverNumber
import CslibFrontier.Computability.Communication.Nondeterministic.PartitionCover
import CslibFrontier.MachineLearning.PACLearning.Compression.Basic
import CslibFrontier.MachineLearning.PACLearning.NatarajanDimension
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Alon–Saks–Seymour Refutation, Clique vs. Independent Set, and Multiclass Sample Compression

Formalization of:
* **Theorem 3** (`thm:alon-saks-seymour`, `intro.tex:108-115`): optimal refutation of the
  Alon–Saks–Seymour conjecture via graphs on `8^(n²) = 2^(3n²)` vertices with `bp(G) ≤ 2^(88 n)`
  and `χ(G) ≥ exp(Ω(n²))`, yielding `χ(G) ≥ exp(Ω((log bp(G))²))` with unbounded `bp(G)`.
* **Corollary 1.3** (`corollary:clique-independent-set`, `intro.tex:126-129`): optimal
  `Ω((log N)²)` co-nondeterministic communication complexity lower bound for Clique vs.
  Independent Set (`CIS_H`), via the Bousquet–Lagoutte–Thomassé (2014) reduction.
* **Theorem 5** (`thm:multiclass-sample-compression-lower-bound`, `intro.tex:166-169`,
  `compression.tex:1-39`): multiclass concept classes of Natarajan dimension `1` on `c` labels
  requiring sample compression size `Ω(√(log c))` (for schemes with or without side information).

## Main definitions

* `assGraph`: the symmetric simple graph on `(ZMod 8)^(n²)` whose adjacency is
  `liftedPabbarajuZMod`.
* `cisGraphOfBicliquePartition`: the Bousquet–Lagoutte–Thomassé graph on `Fin m` associated to a
  biclique partition `(L, R)`.
* `compressionConcept`, `compressionConceptClass`: the Natarajan-dimension-1 multiclass concept
  class built from a biclique partition of `assGraph`.

## Main results

* `thm_alon_saks_seymour` (`thm:alon-saks-seymour`): parameterized & asymptotic optimal
  Alon–Saks–Seymour separation.
* `cis_coverNumber_ge_chromaticNumber`: Bousquet–Lagoutte–Thomassé reduction
  `χ(G) ≤ Cov₀(CIS_H)`.
* `corollary_clique_independent_set` (`corollary:clique-independent-set`):
  `N⁰(CIS_H) ≥ Ω((log |V(H)|)²)` on arbitrarily large vertex counts.
* `thm_multiclass_sample_compression_lower_bound`
  (`thm:multiclass-sample-compression-lower-bound`): `Ω(√(log c))` sample compression lower bound
  for Natarajan-dimension-1 classes with side information (and standard schemes without side info).
-/

public section

open Finset Cslib Cslib.Communication Cslib.Communication.Nondeterministic
open Cslib.MachineLearning.PACLearning

namespace Papers.arxiv_2608_02533

/-! ### Alon–Saks–Seymour Graph Family (`thm:alon-saks-seymour`) -/

section AlonSaksSeymour

/-- The simple graph `G_n` on `(ZMod 8)^(n²)` with `Adj x y ↔ liftedPabbarajuZMod n hn x y = true`.
It has `8^(n²) = 2^(3n²)` vertices, biclique partition number `≤ 2^(88 n)`, and chromatic number
`≥ ρ^(-n² / 5000)` for `n ≥ 88`. -/
noncomputable def assGraph (n : ℕ) (hn : 2 ≤ n) : SimpleGraph (ZModDomain n) where
  Adj x y := liftedPabbarajuZMod n hn x y = true
  symm := ⟨fun x y h => by rw [liftedPabbarajuZMod_symm]; exact h⟩
  loopless := ⟨fun x h => by rw [liftedPabbarajuZMod_self] at h; cases h⟩

/-- Classical decidability of adjacency for `assGraph`. -/
noncomputable instance instDecidableRelAssGraph (n : ℕ) (hn : 2 ≤ n) :
    DecidableRel (assGraph n hn).Adj :=
  fun _ _ => Classical.dec _

/-- Adjacency characterization of `assGraph`. -/
theorem assGraph_adj {n : ℕ} (hn : 2 ≤ n) {x y : ZModDomain n} :
    (assGraph n hn).Adj x y ↔ liftedPabbarajuZMod n hn x y = true :=
  Iff.rfl

/-- Number of vertices of `assGraph n hn` is `2^(3 * n²)`. -/
theorem card_assGraph_vertices (n : ℕ) : Fintype.card (ZModDomain n) = 2 ^ (3 * (n * n)) :=
  card_zmodDomain n

/-- Any `1`-partition of size `m` for a symmetric zero-diagonal Boolean matrix induces a biclique
partition of the corresponding simple graph of size at most `m²`. -/
theorem bicliquePartitionNumber_le_sq_of_par1 {V : Type*} [Finite V] [DecidableEq V]
    (h : V → V → Bool) (hsymm : ∀ x y, h x y = h y x) (hself : ∀ x, h x x = false)
    (G : SimpleGraph V) [DecidableRel G.Adj] (hadj : ∀ x y, G.Adj x y ↔ h x y = true)
    {m : ℕ} (hm : par1 h ≤ m) :
    bicliquePartitionNumber G ≤ m ^ 2 := by
  classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨C, hC⟩ := (partitionCoverNumber_le_iff (z := true)).mp hm
  -- Index bicliques by ordered pairs `(r, s) ∈ Fin m × Fin m` with `r < s`.
  let idxFin : Finset (Fin m × Fin m) := Finset.univ.filter fun p : Fin m × Fin m => p.1 < p.2
  have hidx_le : idxFin.card ≤ m ^ 2 := by
    calc idxFin.card ≤ (Finset.univ : Finset (Fin m × Fin m)).card :=
          Finset.card_le_card (Finset.subset_univ _)
      _ = m * m := by simp
      _ = m ^ 2 := (sq m).symm
  let eIdx : Fin idxFin.card ≃ idxFin := (Fintype.equivFinOfCardEq (Fintype.card_coe idxFin)).symm
  let A (k : Fin idxFin.card) : Finset V :=
    let p := (eIdx k).val
    Finset.univ.filter fun x : V => x ∈ (C p.1).1 ∧ x ∈ (C p.2).2
  let B (k : Fin idxFin.card) : Finset V :=
    let p := (eIdx k).val
    Finset.univ.filter fun y : V => y ∈ (C p.1).2 ∧ y ∈ (C p.2).1
  have hpart : SimpleGraph.IsBicliquePartition Finset.univ A B G := by
    refine ⟨fun k _ => ?_, fun u v huv => ?_⟩
    · rw [Finset.disjoint_left]
      intro x hxA hxB
      have h1 := (Finset.mem_filter.mp hxA).2.1
      have h2 := (Finset.mem_filter.mp hxB).2.1
      have htrue : h x x = true := hC.1 (eIdx k).val.1 x trivial h1 x trivial h2
      rw [hself x] at htrue
      cases htrue
    · split_ifs with hGuv
      · have huv_t : h u v = true := (hadj u v).mp hGuv
        have hvu_t : h v u = true := by rw [hsymm]; exact huv_t
        have hne_uv : ¬ (h u v = !true) := by rw [huv_t]; decide
        have hne_vu : ¬ (h v u = !true) := by rw [hvu_t]; decide
        obtain ⟨r, ⟨hur, hvr⟩, huniq_uv⟩ := hC.2 u trivial v trivial hne_uv
        obtain ⟨s, ⟨hvs, hus⟩, huniq_vu⟩ := hC.2 v trivial u trivial hne_vu
        have hrs_ne : r ≠ s := by
          rintro rfl
          have htrue : h u u = true := hC.1 r u trivial hur u trivial hus
          rw [hself u] at htrue
          cases htrue
        rcases lt_or_gt_of_ne hrs_ne with hlt | hgt
        · let p₀ : idxFin := ⟨(r, s), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩
          let k₀ : Fin idxFin.card := eIdx.symm p₀
          have hfilt : Finset.univ.filter (fun k : Fin idxFin.card =>
              (u ∈ A k ∧ v ∈ B k) ∨ (v ∈ A k ∧ u ∈ B k)) = {k₀} := by
            ext k
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            constructor
            · rintro (⟨huA, hvB⟩ | ⟨hvA, huB⟩)
              · have hu' := (Finset.mem_filter.mp huA).2
                have hv' := (Finset.mem_filter.mp hvB).2
                have h1 : (eIdx k).val.1 = r := huniq_uv _ ⟨hu'.1, hv'.1⟩
                have h2 : (eIdx k).val.2 = s := huniq_vu _ ⟨hv'.2, hu'.2⟩
                have hp : eIdx k = p₀ := Subtype.ext (Prod.ext h1 h2)
                exact (eIdx.symm_apply_eq).mpr hp.symm |>.symm
              · have hv' := (Finset.mem_filter.mp hvA).2
                have hu' := (Finset.mem_filter.mp huB).2
                have h1 : (eIdx k).val.1 = s := huniq_vu _ ⟨hv'.1, hu'.1⟩
                have h2 : (eIdx k).val.2 = r := huniq_uv _ ⟨hu'.2, hv'.2⟩
                have hlt' : (eIdx k).val.1 < (eIdx k).val.2 :=
                  (Finset.mem_filter.mp (eIdx k).property).2
                rw [h1, h2] at hlt'
                exact absurd hlt (lt_asymm hlt')
            · rintro rfl
              left
              have hek : (eIdx k₀).val = (r, s) := by simp [k₀, p₀]
              exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ u, by rw [hek]; exact ⟨hur, hus⟩⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ v, by rw [hek]; exact ⟨hvr, hvs⟩⟩⟩
          rw [hfilt, Finset.card_singleton]
        · let p₀ : idxFin := ⟨(s, r), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩⟩
          let k₀ : Fin idxFin.card := eIdx.symm p₀
          have hfilt : Finset.univ.filter (fun k : Fin idxFin.card =>
              (u ∈ A k ∧ v ∈ B k) ∨ (v ∈ A k ∧ u ∈ B k)) = {k₀} := by
            ext k
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            constructor
            · rintro (⟨huA, hvB⟩ | ⟨hvA, huB⟩)
              · have hu' := (Finset.mem_filter.mp huA).2
                have hv' := (Finset.mem_filter.mp hvB).2
                have h1 : (eIdx k).val.1 = r := huniq_uv _ ⟨hu'.1, hv'.1⟩
                have h2 : (eIdx k).val.2 = s := huniq_vu _ ⟨hv'.2, hu'.2⟩
                have hlt' : (eIdx k).val.1 < (eIdx k).val.2 :=
                  (Finset.mem_filter.mp (eIdx k).property).2
                rw [h1, h2] at hlt'
                exact absurd hgt (lt_asymm hlt')
              · have hv' := (Finset.mem_filter.mp hvA).2
                have hu' := (Finset.mem_filter.mp huB).2
                have h1 : (eIdx k).val.1 = s := huniq_vu _ ⟨hv'.1, hu'.1⟩
                have h2 : (eIdx k).val.2 = r := huniq_uv _ ⟨hu'.2, hv'.2⟩
                have hp : eIdx k = p₀ := Subtype.ext (Prod.ext h1 h2)
                exact (eIdx.symm_apply_eq).mpr hp.symm |>.symm
            · rintro rfl
              right
              have hek : (eIdx k₀).val = (s, r) := by simp [k₀, p₀]
              exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ v, by rw [hek]; exact ⟨hvs, hvr⟩⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ u, by rw [hek]; exact ⟨hus, hur⟩⟩⟩
          rw [hfilt, Finset.card_singleton]
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro k _
        rintro (⟨huA, hvB⟩ | ⟨hvA, huB⟩)
        · have h1 : h u v = true := hC.1 (eIdx k).val.1 u trivial
            (Finset.mem_filter.mp huA).2.1 v trivial (Finset.mem_filter.mp hvB).2.1
          exact hGuv ((hadj u v).mpr h1)
        · have h1 : h v u = true := hC.1 (eIdx k).val.1 v trivial
            (Finset.mem_filter.mp hvA).2.1 u trivial (Finset.mem_filter.mp huB).2.1
          rw [hsymm] at h1
          exact hGuv ((hadj u v).mpr h1)
  exact (bicliquePartitionNumber_le hpart).trans hidx_le

/-- Biclique partition upper bound `bp(assGraph n hn) ≤ 2^(88 * n)`. -/
theorem bicliquePartitionNumber_assGraph_le {n : ℕ} (hn : 2 ≤ n) :
    bicliquePartitionNumber (assGraph n hn) ≤ 2 ^ (88 * n) := by
  have h1 := bicliquePartitionNumber_le_sq_of_par1 (liftedPabbarajuZMod n hn)
    (liftedPabbarajuZMod_symm hn) (liftedPabbarajuZMod_self hn) (assGraph n hn)
    (fun _ _ => assGraph_adj hn) (par1_liftedPabbarajuZMod_le hn)
  calc bicliquePartitionNumber (assGraph n hn)
      ≤ (2 ^ (44 * n)) ^ 2 := h1
    _ = 2 ^ (88 * n) := by rw [← pow_mul]; ring_nf

/-- Chromatic number lower bound for `assGraph n hn`: any proper `c`-coloring of `assGraph n hn`
(`n ≥ 88`) satisfies `(n² / 5000) * log(1 / ρ) ≤ log c`. -/
theorem colorable_assGraph_ge {n : ℕ} (hn : 88 ≤ n) {c : ℕ}
    (hc : (assGraph n (by omega)).Colorable c) :
    ((n : ℝ) ^ 2 / 5000) * Real.log (1 / specRho) ≤ Real.log (c : ℝ) := by
  classical
  obtain ⟨col⟩ := hc
  let fiber (k : Fin c) : Finset (ZModDomain n) :=
    Finset.univ.filter fun x : ZModDomain n => col x = k
  have hfib_indep : ∀ k : Fin c,
      ∀ x ∈ fiber k, ∀ y ∈ fiber k, liftedPabbarajuZMod n (by omega) x y = false := by
    intro k x hx y hy
    rw [← Bool.not_eq_true]
    intro htrue
    have hadj : (assGraph n (by omega)).Adj x y := htrue
    have hne : col x ≠ col y := col.valid hadj
    exact hne ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
  have hcover : (Finset.univ : Finset (ZModDomain n)) ⊆ Finset.univ.biUnion fiber := fun x _ =>
    Finset.mem_biUnion.mpr ⟨col x, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ x,
      rfl⟩⟩
  have hnat : Fintype.card (ZModDomain n) ≤ ∑ k : Fin c, (fiber k).card :=
    (Finset.card_le_card hcover).trans Finset.card_biUnion_le
  have hcard_le : (Fintype.card (ZModDomain n) : ℝ) ≤
      (c : ℝ) * (specRho ^ ((n : ℝ) ^ 2 / 5000) * (Fintype.card (ZModDomain n) : ℝ)) := by
    calc (Fintype.card (ZModDomain n) : ℝ)
        ≤ ∑ k : Fin c, ((fiber k).card : ℝ) := by exact_mod_cast hnat
      _ ≤ ∑ _k : Fin c, (specRho ^ ((n : ℝ) ^ 2 / 5000) * (Fintype.card (ZModDomain n) : ℝ)) :=
          Finset.sum_le_sum fun k _ => indepSet_liftedPabbarajuZMod_le hn (fiber k) (hfib_indep k)
      _ = (c : ℝ) * (specRho ^ ((n : ℝ) ^ 2 / 5000) * (Fintype.card (ZModDomain n) : ℝ)) := by
          simp
  have hNpos : (0 : ℝ) < (Fintype.card (ZModDomain n) : ℝ) := by
    have : 0 < Fintype.card (ZModDomain n) := Fintype.card_pos
    exact_mod_cast this
  have h1_le : (1 : ℝ) ≤ (c : ℝ) * specRho ^ ((n : ℝ) ^ 2 / 5000) := by
    have h' : (1 : ℝ) * (Fintype.card (ZModDomain n) : ℝ) ≤
        ((c : ℝ) * specRho ^ ((n : ℝ) ^ 2 / 5000)) * (Fintype.card (ZModDomain n) : ℝ) := by
      linarith
    exact le_of_mul_le_mul_right h' hNpos
  have hc_pos : (0 : ℝ) < (c : ℝ) := by
    by_contra hle
    push Not at hle
    have hc0 : (c : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg c)
    rw [hc0, zero_mul] at h1_le
    linarith
  have hpow_pos : 0 < specRho ^ ((n : ℝ) ^ 2 / 5000) := Real.rpow_pos_of_pos specRho_pos _
  have hinv_le : (1 / specRho) ^ ((n : ℝ) ^ 2 / 5000) ≤ (c : ℝ) := by
    rw [one_div, Real.inv_rpow specRho_pos.le, inv_le_comm₀ hpow_pos hc_pos]
    exact (inv_le_iff_one_le_mul₀ hc_pos).mpr (by linarith)
  have hinv_pos : 0 < 1 / specRho := one_div_pos.mpr specRho_pos
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos hinv_pos _) hinv_le
  rwa [Real.log_rpow hinv_pos] at hlog

/-- Any finite simple graph `G` satisfies `χ(G) ≤ 2^(bp(G))` (mapping each vertex `v` to the
indicator of left-parts containing `v` gives a proper coloring). -/
theorem colorable_two_pow_bicliquePartitionNumber {V : Type*} [Finite V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.Colorable (2 ^ bicliquePartitionNumber G) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨L, R, hpart⟩ := exists_isBicliquePartition_eq G
  let e : (Fin (bicliquePartitionNumber G) → Bool) ≃ Fin (2 ^ bicliquePartitionNumber G) :=
    Fintype.equivFinOfCardEq (by simp)
  refine ⟨SimpleGraph.Coloring.mk (fun v => e fun i => decide (v ∈ L i)) ?_⟩
  intro u v hadj heq
  have hne : u ≠ v := G.ne_of_adj hadj
  have hcard := hpart.2 u v hne
  simp only [hadj, ↓reduceIte] at hcard
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (by rw [hcard]; omega)
  have hor := (Finset.mem_filter.mp hi).2
  have hfun : (fun j : Fin (bicliquePartitionNumber G) => decide (u ∈ L j)) =
      fun j => decide (v ∈ L j) := e.injective heq
  have hi_eq := congrFun hfun i
  rcases hor with ⟨huL, hvR⟩ | ⟨hvL, huR⟩
  · have hvnot : v ∉ L i := Finset.disjoint_right.mp (hpart.1 i (Finset.mem_univ i)) hvR
    simp [huL, hvnot] at hi_eq
  · have hunot : u ∉ L i := Finset.disjoint_right.mp (hpart.1 i (Finset.mem_univ i)) huR
    simp [hvL, hunot] at hi_eq

/-- For any finite simple graph `G`, `G.chromaticNumber ≠ ⊤` and
`G.Colorable (G.chromaticNumber.toNat)`. -/
theorem colorable_toNat_chromaticNumber {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.chromaticNumber ≠ ⊤ ∧ G.Colorable G.chromaticNumber.toNat := by
  have : Fintype V := Fintype.ofFinite V
  have hle : G.chromaticNumber ≤ (Fintype.card V : ℕ∞) := G.chromaticNumber_le_card
  have hnt : G.chromaticNumber ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle
  refine ⟨hnt, SimpleGraph.chromaticNumber_le_iff_colorable.mp ?_⟩
  rw [ENat.natCast_toNat hnt]

/-- Lower bound `bp(assGraph n hn) ≥ c * n²`, showing `bp(assGraph n hn)` grows unboundedly. -/
theorem le_bicliquePartitionNumber_assGraph {n : ℕ} (hn : 88 ≤ n) :
    ((n : ℝ) ^ 2 / 5000) * Real.log (1 / specRho) ≤
      (bicliquePartitionNumber (assGraph n (by omega)) : ℝ) * Real.log 2 := by
  have hcol := colorable_two_pow_bicliquePartitionNumber (assGraph n (by omega))
  have hlog := colorable_assGraph_ge hn hcol
  have h2 : Real.log ((2 ^ bicliquePartitionNumber (assGraph n (by omega)) : ℕ) : ℝ) =
      (bicliquePartitionNumber (assGraph n (by omega)) : ℝ) * Real.log 2 := by
    push_cast; rw [Real.log_pow]
  rwa [h2] at hlog

/-- **Theorem 3 (`thm:alon-saks-seymour`, `intro.tex:108-115`)**:
1. For every `n ≥ 88`, `assGraph n` has `2^(3 n²)` vertices, `bp(G) ≤ 2^(88 n)`, and
   `χ(G) ≥ exp((log(1 / ρ) / 5000) * n²)`.
2. Consequently, there exists an explicit constant `c > 0` and an infinite family of finite graphs
   `G` with arbitrarily large `bp(G)` satisfying `χ(G) ≥ exp(c * (log bp(G))²)`. -/
theorem thm_alon_saks_seymour :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      (∀ (n : ℕ) (hn : 88 ≤ n),
        Fintype.card (ZModDomain n) = 2 ^ (3 * (n * n)) ∧
        bicliquePartitionNumber (assGraph n (by omega)) ≤ 2 ^ (88 * n) ∧
        Real.exp (c₁ * (n : ℝ) ^ 2) ≤ ((assGraph n (by omega)).chromaticNumber.toNat : ℝ)) ∧
      (∀ B : ℕ, ∃ (N : ℕ) (G : SimpleGraph (Fin N)) (_ : DecidableRel G.Adj),
        B ≤ bicliquePartitionNumber G ∧
        Real.exp (c₂ * (Real.log (bicliquePartitionNumber G : ℝ)) ^ 2) ≤
          (G.chromaticNumber.toNat : ℝ)) := by
  have hc1_pos : 0 < Real.log (1 / specRho) / 5000 :=
    div_pos (Real.log_pos ((one_lt_div specRho_pos).mpr specRho_lt_one)) (by norm_num)
  let c₁ : ℝ := Real.log (1 / specRho) / 5000
  let c₂ : ℝ := c₁ / (88 * Real.log 2) ^ 2
  have hc2_pos : 0 < c₂ := div_pos hc1_pos (by positivity)
  refine ⟨c₁, c₂, hc1_pos, hc2_pos, ?_, ?_⟩
  · intro n hn
    refine ⟨card_assGraph_vertices n, bicliquePartitionNumber_assGraph_le (by omega), ?_⟩
    have ⟨_, hcol⟩ := colorable_toNat_chromaticNumber (assGraph n (by omega))
    have hlog := colorable_assGraph_ge hn hcol
    have hchi_pos : (0 : ℝ) < ((assGraph n (by omega)).chromaticNumber.toNat : ℝ) := by
      have h1 : 1 ≤ (assGraph n (by omega)).chromaticNumber.toNat := by
        by_contra hlt
        have h0 : (assGraph n (by omega)).chromaticNumber.toNat = 0 := by omega
        rw [h0] at hcol
        obtain ⟨col⟩ := hcol
        exact Fin.elim0 (col (fun _ => 0))
      exact_mod_cast h1
    calc Real.exp (c₁ * (n : ℝ) ^ 2)
        ≤ Real.exp (Real.log ((assGraph n (by omega)).chromaticNumber.toNat : ℝ)) :=
          Real.exp_le_exp.mpr (by dsimp only [c₁]; linarith)
      _ = ((assGraph n (by omega)).chromaticNumber.toNat : ℝ) := Real.exp_log hchi_pos
  · intro B
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    let n : ℕ := max 88 (Nat.ceil (Real.sqrt ((B : ℝ) * Real.log 2 / c₁)) + 1)
    have hn88 : 88 ≤ n := le_max_left _ _
    have hn2 : 2 ≤ n := by omega
    let eV : ZModDomain n ≃ Fin (Fintype.card (ZModDomain n)) := Fintype.equivFin (ZModDomain n)
    let G0 := assGraph n hn2
    let G : SimpleGraph (Fin (Fintype.card (ZModDomain n))) :=
      SimpleGraph.comap eV.symm G0
    let _ : DecidableRel G.Adj := fun _ _ => Classical.dec _
    have hiso : G0 ≃g G :=
      { toEquiv := eV
        map_rel_iff' := fun {a b} => by simp [G] }
    have hbp_eq : bicliquePartitionNumber G = bicliquePartitionNumber G0 := by
      have hle1 : bicliquePartitionNumber G ≤ bicliquePartitionNumber G0 := by
        obtain ⟨L, R, hpart⟩ := exists_isBicliquePartition_eq G0
        exact bicliquePartitionNumber_le (hpart.mapIso hiso)
      have hle2 : bicliquePartitionNumber G0 ≤ bicliquePartitionNumber G := by
        obtain ⟨L, R, hpart⟩ := exists_isBicliquePartition_eq G
        exact bicliquePartitionNumber_le (hpart.mapIso hiso.symm)
      exact le_antisymm hle1 hle2
    have hchi_eq : G.chromaticNumber = G0.chromaticNumber :=
      (SimpleGraph.chromaticNumber_congr hiso).symm
    refine ⟨Fintype.card (ZModDomain n), G, inferInstance, ?_, ?_⟩
    · rw [hbp_eq]
      have hlb := le_bicliquePartitionNumber_assGraph hn88
      have hnsq : (B : ℝ) * Real.log 2 / c₁ ≤ (n : ℝ) ^ 2 := by
        have h1 : Real.sqrt ((B : ℝ) * Real.log 2 / c₁) ≤ (n : ℝ) := by
          have : Nat.ceil (Real.sqrt ((B : ℝ) * Real.log 2 / c₁)) ≤ n :=
            (Nat.le_succ _).trans (le_max_right _ _)
          exact (Nat.le_ceil _).trans (by exact_mod_cast this)
        have hnn : 0 ≤ (B : ℝ) * Real.log 2 / c₁ := by positivity
        calc (B : ℝ) * Real.log 2 / c₁
            = Real.sqrt ((B : ℝ) * Real.log 2 / c₁) ^ 2 := (Real.sq_sqrt hnn).symm
          _ ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      have hB_le : (B : ℝ) * Real.log 2 ≤ (bicliquePartitionNumber G0 : ℝ) * Real.log 2 := by
        have h1 : (B : ℝ) * Real.log 2 ≤ c₁ * (n : ℝ) ^ 2 := by
          rw [div_le_iff₀ hc1_pos] at hnsq
          dsimp only [c₁] at hnsq ⊢
          linarith
        dsimp only [c₁] at h1
        linarith
      exact_mod_cast le_of_mul_le_mul_right hB_le hlog2_pos
    · rw [hbp_eq, hchi_eq]
      have hbp_le : bicliquePartitionNumber G0 ≤ 2 ^ (88 * n) :=
        bicliquePartitionNumber_assGraph_le hn2
      have hbp_pos : (0 : ℝ) < (bicliquePartitionNumber G0 : ℝ) := by
        have hlb := le_bicliquePartitionNumber_assGraph hn88
        have hpos_lhs : 0 < ((n : ℝ) ^ 2 / 5000) * Real.log (1 / specRho) := by
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
          have hlr : 0 < Real.log (1 / specRho) :=
            Real.log_pos ((one_lt_div specRho_pos).mpr specRho_lt_one)
          positivity
        nlinarith
      have hbp_ge1 : (1 : ℝ) ≤ (bicliquePartitionNumber G0 : ℝ) := by
        have : 0 < bicliquePartitionNumber G0 := by exact_mod_cast hbp_pos
        exact_mod_cast this
      have hlog_bp : Real.log (bicliquePartitionNumber G0 : ℝ) ≤ (88 * Real.log 2) * (n : ℝ) := by
        have h1 : (bicliquePartitionNumber G0 : ℝ) ≤ (2 : ℝ) ^ (88 * n) := by exact_mod_cast hbp_le
        have h2 := Real.log_le_log hbp_pos h1
        rw [Real.log_pow] at h2
        push_cast at h2
        linarith
      have hlog_sq : (Real.log (bicliquePartitionNumber G0 : ℝ)) ^ 2 ≤
          (88 * Real.log 2) ^ 2 * (n : ℝ) ^ 2 := by
        calc (Real.log (bicliquePartitionNumber G0 : ℝ)) ^ 2
            ≤ ((88 * Real.log 2) * (n : ℝ)) ^ 2 :=
              pow_le_pow_left₀ (Real.log_nonneg hbp_ge1) hlog_bp 2
          _ = (88 * Real.log 2) ^ 2 * (n : ℝ) ^ 2 := by ring
      have ⟨_, hcol⟩ := colorable_toNat_chromaticNumber G0
      have hlog_chi := colorable_assGraph_ge hn88 hcol
      have hchi_pos : (0 : ℝ) < (G0.chromaticNumber.toNat : ℝ) := by
        have h1 : 1 ≤ G0.chromaticNumber.toNat := by
          by_contra hlt
          have h0 : G0.chromaticNumber.toNat = 0 := by omega
          rw [h0] at hcol
          obtain ⟨col⟩ := hcol
          exact Fin.elim0 (col (fun _ => 0))
        exact_mod_cast h1
      have hstep : c₂ * (Real.log (bicliquePartitionNumber G0 : ℝ)) ^ 2 ≤ c₁ * (n : ℝ) ^ 2 := by
        have hden : 0 < (88 * Real.log 2) ^ 2 := by positivity
        dsimp only [c₂]
        rw [div_mul_eq_mul_div, div_le_iff₀ hden]
        have := mul_le_mul_of_nonneg_left hlog_sq hc1_pos.le
        dsimp only [c₁]
        linarith
      calc Real.exp (c₂ * (Real.log (bicliquePartitionNumber G0 : ℝ)) ^ 2)
          ≤ Real.exp (Real.log (G0.chromaticNumber.toNat : ℝ)) :=
            Real.exp_le_exp.mpr (by dsimp only [c₁] at hstep; linarith)
        _ = (G0.chromaticNumber.toNat : ℝ) := Real.exp_log hchi_pos

end AlonSaksSeymour

/-! ### Bousquet–Lagoutte–Thomassé Reduction and Corollary 1.3 (Clique vs. Independent Set) -/

section CliqueIndependentSet

/-- The Bousquet–Lagoutte–Thomassé (2014) graph `H` on `Fin m` associated to a biclique partition
`(L, R)` of `G`: two distinct bicliques `i ≠ j` are adjacent in `H` iff `L i ∩ L j` is nonempty. -/
def cisGraphOfBicliquePartition {V : Type*} [DecidableEq V] {m : ℕ}
    (L : Fin m → Finset V) : SimpleGraph (Fin m) where
  Adj i j := i ≠ j ∧ (L i ∩ L j).Nonempty
  symm := ⟨fun _ _ ⟨hne, hne'⟩ => ⟨hne.symm, by rwa [Finset.inter_comm]⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

/-- **Bousquet–Lagoutte–Thomassé (2014) reduction**: if `(L, R)` is a biclique partition of `G`
of size `m`, then `χ(G) ≤ Cov₀(CIS_H)` for `H = cisGraphOfBicliquePartition L`. -/
theorem chromaticNumber_le_cov0_cis {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m : ℕ}
    {L R : Fin m → Finset V} (hpart : SimpleGraph.IsBicliquePartition Finset.univ L R G) :
    G.chromaticNumber ≤ cov0 (cisFun (cisGraphOfBicliquePartition L)) := by
  classical
  let H := cisGraphOfBicliquePartition L
  let K (v : V) : {s : Finset (Fin m) // H.IsClique (s : Set (Fin m))} :=
    ⟨Finset.univ.filter fun i : Fin m => v ∈ L i, by
      intro i hi j hj hij
      exact ⟨hij, v, Finset.mem_inter.mpr
        ⟨(Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2⟩⟩⟩
  let I (v : V) : {s : Finset (Fin m) // H.IsIndepSet (s : Set (Fin m))} :=
    ⟨Finset.univ.filter fun i : Fin m => v ∈ R i, by
      intro i hi j hj hij hadj
      obtain ⟨u, hu⟩ := hadj.2
      have huL : u ∈ L i ∧ u ∈ L j := Finset.mem_inter.mp hu
      have hvR : v ∈ R i ∧ v ∈ R j :=
        ⟨(Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2⟩
      have huv : u ≠ v := fun h =>
        Finset.disjoint_left.mp (hpart.1 i (Finset.mem_univ i)) huL.1 (h ▸ hvR.1)
      have hcard := hpart.2 u v huv
      have hpair : ({i, j} : Finset (Fin m)) ⊆ Finset.univ.filter (fun k : Fin m =>
          (u ∈ L k ∧ v ∈ R k) ∨ (v ∈ L k ∧ u ∈ R k)) := by
        intro k hk
        rcases Finset.mem_insert.mp hk with rfl | hk'
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨huL.1, hvR.1⟩⟩
        · rw [Finset.mem_singleton.mp hk']
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨huL.2, hvR.2⟩⟩
      have h2le : 2 ≤ #(Finset.univ.filter fun k : Fin m =>
          (u ∈ L k ∧ v ∈ R k) ∨ (v ∈ L k ∧ u ∈ R k)) := by
        calc 2 = ({i, j} : Finset (Fin m)).card := (Finset.card_pair hij).symm
          _ ≤ _ := Finset.card_le_card hpair
      rw [hcard] at h2le
      split_ifs at h2le <;> omega⟩
  have hcis_self : ∀ v : V, cisFun H (K v) (I v) = false := fun v => by
    rw [cisFun_eq_false_iff, Finset.disjoint_left]
    intro i hiK hiI
    exact Finset.disjoint_left.mp (hpart.1 i (Finset.mem_univ i))
      (Finset.mem_filter.mp hiK).2 (Finset.mem_filter.mp hiI).2
  have hcis_adj : ∀ {u v : V}, G.Adj u v →
      cisFun H (K u) (I v) = true ∨ cisFun H (K v) (I u) = true := by
    intro u v hadj
    have hcard := hpart.2 u v (G.ne_of_adj hadj)
    simp only [hadj, ↓reduceIte] at hcard
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (by rw [hcard]; omega)
    rcases (Finset.mem_filter.mp hi).2 with ⟨huL, hvR⟩ | ⟨hvL, huR⟩
    · left
      rw [cisFun_eq_true_iff]
      exact ⟨i, Finset.mem_inter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ i, huL⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, hvR⟩⟩⟩
    · right
      rw [cisFun_eq_true_iff]
      exact ⟨i, Finset.mem_inter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ i, hvL⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, huR⟩⟩⟩
  rw [le_coverNumberFun_iff]
  intro r C hC
  have hC' := isCover_fun_iff.mp hC
  have hex_col : ∀ v : V, ∃ k : Fin r, K v ∈ (C k).1 ∧ I v ∈ (C k).2 := fun v =>
    hC'.2 (K v) trivial (I v) trivial (hcis_self v)
  let col : V → Fin r := fun v => (hex_col v).choose
  have hvalid : ∀ {u v : V}, G.Adj u v → col u ≠ col v := by
    intro u v hadj heq
    have hu := (hex_col u).choose_spec
    have hv := (hex_col v).choose_spec
    rw [show (hex_col v).choose = col u from heq.symm] at hv
    have h1 := hC'.1 (col u) (K u) trivial hu.1 (I v) trivial hv.2
    have h2 := hC'.1 (col u) (K v) trivial hv.1 (I u) trivial hu.2
    rcases hcis_adj hadj with ht | ht
    · rw [h1] at ht; cases ht
    · rw [h2] at ht; cases ht
  exact (SimpleGraph.Colorable.chromaticNumber_le ⟨SimpleGraph.Coloring.mk col hvalid⟩)

/-- **Corollary 1.3 (`corollary:clique-independent-set`, `intro.tex:126-129`)**:
There exists an explicit constant `c > 0` and an infinite family of finite graphs `H` on
arbitrarily many vertices `N` such that the co-nondeterministic communication complexity of `CIS_H`
is at least `c * (log N)²`. -/
theorem corollary_clique_independent_set :
    ∃ c : ℝ, 0 < c ∧
      ∀ N₀ : ℕ, ∃ (N : ℕ) (H : SimpleGraph (Fin N)),
        N₀ ≤ N ∧
        coNondetCommComplexity (cisFun H) ≠ ⊤ ∧
        c * (Real.log (N : ℝ)) ^ 2 ≤ ((coNondetCommComplexity (cisFun H)).toNat : ℝ) := by
  have hc1_pos : 0 < Real.log (1 / specRho) / 5000 :=
    div_pos (Real.log_pos ((one_lt_div specRho_pos).mpr specRho_lt_one)) (by norm_num)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let c₁ : ℝ := Real.log (1 / specRho) / 5000
  let c : ℝ := c₁ / ((88 * Real.log 2) ^ 2 * Real.log 2)
  have hc_pos : 0 < c := div_pos hc1_pos (by positivity)
  refine ⟨c, hc_pos, fun N₀ => ?_⟩
  let n : ℕ := max 88 (Nat.ceil (Real.sqrt ((N₀ : ℝ) * Real.log 2 / c₁)) + 1)
  have hn88 : 88 ≤ n := le_max_left _ _
  have hn2 : 2 ≤ n := by omega
  let G := assGraph n hn2
  obtain ⟨L, R, hpart⟩ := exists_isBicliquePartition_eq G
  let N := bicliquePartitionNumber G
  let H := cisGraphOfBicliquePartition L
  have hN_ge : N₀ ≤ N := by
    have hlb := le_bicliquePartitionNumber_assGraph hn88
    have hnsq : (N₀ : ℝ) * Real.log 2 / c₁ ≤ (n : ℝ) ^ 2 := by
      have h1 : Real.sqrt ((N₀ : ℝ) * Real.log 2 / c₁) ≤ (n : ℝ) := by
        have : Nat.ceil (Real.sqrt ((N₀ : ℝ) * Real.log 2 / c₁)) ≤ n :=
          (Nat.le_succ _).trans (le_max_right _ _)
        exact (Nat.le_ceil _).trans (by exact_mod_cast this)
      calc (N₀ : ℝ) * Real.log 2 / c₁
          = Real.sqrt ((N₀ : ℝ) * Real.log 2 / c₁) ^ 2 := (Real.sq_sqrt (by positivity)).symm
        _ ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    have hle : (N₀ : ℝ) * Real.log 2 ≤ (N : ℝ) * Real.log 2 := by
      have h1 : (N₀ : ℝ) * Real.log 2 ≤ c₁ * (n : ℝ) ^ 2 := by
        rw [div_le_iff₀ hc1_pos] at hnsq
        dsimp only [c₁] at hnsq ⊢
        linarith
      dsimp only [c₁] at h1
      linarith
    exact_mod_cast le_of_mul_le_mul_right hle hlog2_pos
  have hcov_fin : cov0 (cisFun H) ≠ ⊤ := cov0_ne_top_of_finite (cisFun H)
  have hco_ne_top : coNondetCommComplexity (cisFun H) ≠ ⊤ :=
    mt Nondeterministic.ecomplexity_eq_top_iff_coverNumber_eq_top.mp hcov_fin
  refine ⟨N, H, hN_ge, hco_ne_top, ?_⟩
  set K : ℕ := (coNondetCommComplexity (cisFun H)).toNat
  have hco_le : coNondetCommComplexity (cisFun H) ≤ K := by rw [ENat.natCast_toNat hco_ne_top]
  have hcov_le : cov0 (cisFun H) ≤ (2 ^ K : ℕ) :=
    Nondeterministic.ecomplexity_le_iff_coverNumber_le.mp hco_le
  have hchi_le : G.chromaticNumber ≤ (2 ^ K : ℕ) :=
    (chromaticNumber_le_cov0_cis hpart).trans hcov_le
  have hcol : G.Colorable (2 ^ K) := SimpleGraph.chromaticNumber_le_iff_colorable.mp hchi_le
  have hlogK := colorable_assGraph_ge hn88 hcol
  have hlog2K : Real.log ((2 ^ K : ℕ) : ℝ) = (K : ℝ) * Real.log 2 := by
    push_cast; rw [Real.log_pow]
  rw [hlog2K] at hlogK
  have hN_le : N ≤ 2 ^ (88 * n) := bicliquePartitionNumber_assGraph_le hn2
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have hlb := le_bicliquePartitionNumber_assGraph hn88
    have hpos_lhs : 0 < ((n : ℝ) ^ 2 / 5000) * Real.log (1 / specRho) := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hlr : 0 < Real.log (1 / specRho) :=
        Real.log_pos ((one_lt_div specRho_pos).mpr specRho_lt_one)
      positivity
    nlinarith
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by
    have : 0 < N := by exact_mod_cast hN_pos
    exact_mod_cast this
  have hlogN : Real.log (N : ℝ) ≤ (88 * Real.log 2) * (n : ℝ) := by
    have h1 : (N : ℝ) ≤ (2 : ℝ) ^ (88 * n) := by exact_mod_cast hN_le
    have h2 := Real.log_le_log hN_pos h1
    rw [Real.log_pow] at h2
    push_cast at h2
    linarith
  have hlog_sq : (Real.log (N : ℝ)) ^ 2 ≤ (88 * Real.log 2) ^ 2 * (n : ℝ) ^ 2 := by
    calc (Real.log (N : ℝ)) ^ 2
        ≤ ((88 * Real.log 2) * (n : ℝ)) ^ 2 := pow_le_pow_left₀ (Real.log_nonneg hN_ge1) hlogN 2
      _ = (88 * Real.log 2) ^ 2 * (n : ℝ) ^ 2 := by ring
  have hden : 0 < (88 * Real.log 2) ^ 2 * Real.log 2 := by positivity
  dsimp only [c]
  rw [div_mul_eq_mul_div, div_le_iff₀ hden]
  have hstep1 : c₁ * (Real.log (N : ℝ)) ^ 2 ≤ c₁ * ((88 * Real.log 2) ^ 2 * (n : ℝ) ^ 2) :=
    mul_le_mul_of_nonneg_left hlog_sq hc1_pos.le
  have hstep2 : c₁ * ((88 * Real.log 2) ^ 2 * (n : ℝ) ^ 2) =
      (88 * Real.log 2) ^ 2 * (((n : ℝ) ^ 2 / 5000) * Real.log (1 / specRho)) := by
    dsimp only [c₁]; ring
  have hstep3 : (88 * Real.log 2) ^ 2 * (((n : ℝ) ^ 2 / 5000) * Real.log (1 / specRho)) ≤
      (88 * Real.log 2) ^ 2 * ((K : ℝ) * Real.log 2) :=
    mul_le_mul_of_nonneg_left hlogK (by positivity)
  linarith

end CliqueIndependentSet

/-! ### Theorem 5: Multiclass Sample Compression Lower Bound (`compression.tex:1-39`) -/

section MulticlassSampleCompression

/-- The total multiclass concept `c_v` associated to a vertex `v` and biclique partition `(L, R)`:
maps `i ↦ inl false` if `v ∈ L i`, `inl true` if `v ∈ R i`, and `inr v` otherwise. -/
def compressionConcept {V : Type*} [DecidableEq V] {m : ℕ}
    (L R : Fin m → Finset V) (v : V) (i : Fin m) : Bool ⊕ V :=
  if v ∈ L i then Sum.inl false else if v ∈ R i then Sum.inl true else Sum.inr v

/-- The multiclass concept class `C = {c_v : v ∈ V}` built from a biclique partition `(L, R)`. -/
def compressionConceptClass {V : Type*} [DecidableEq V] {m : ℕ}
    (L R : Fin m → Finset V) : ConceptClass (Fin m) (Bool ⊕ V) :=
  Set.range (compressionConcept L R)

/-- For any biclique partition `(L, R)` of a graph `G` with at least one edge, the multiclass
concept class `compressionConceptClass L R` has Natarajan dimension `1` (`compression.tex:29`). -/
theorem natarajanDim_compressionConceptClass {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m : ℕ}
    {L R : Fin m → Finset V} (hpart : SimpleGraph.IsBicliquePartition Finset.univ L R G)
    (hedge : ∃ u v : V, G.Adj u v) :
    natarajanDim (compressionConceptClass L R) = 1 := by
  classical
  refine le_antisymm ?_ ?_
  · rw [natarajanDim_le_iff]
    intro W hW
    by_contra hgt
    have h2 : 2 ≤ W.card := by
      have hle : ¬ W.card ≤ 1 := by
        intro h
        exact hgt (by exact_mod_cast h)
      omega
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (by omega : 1 < W.card)
    obtain ⟨f₀, f₁, hne, hshat⟩ := hW
    have hne_i : f₀ i ≠ f₁ i := hne i hi
    have hne_j : f₀ j ≠ f₁ j := hne j hj
    -- Neither `f₀` nor `f₁` can take an `inr w` value at `i` or `j`.
    have hno_inr_i : ∀ b : Bool, ∀ w : V, (if b then f₀ i else f₁ i) ≠ Sum.inr w := by
      intro b w heq
      let B₁ : Set (Fin m) := if b then {i, j} else {j}
      let B₂ : Set (Fin m) := if b then {i} else ∅
      have hB1 : B₁ ⊆ (W : Set (Fin m)) := by
        cases b <;> simp only [B₁, ↓reduceIte, Bool.false_eq_true]
        · exact Set.singleton_subset_iff.mpr hj
        · exact Set.pair_subset hi hj
      have hB2 : B₂ ⊆ (W : Set (Fin m)) := by
        cases b <;> simp only [B₂, ↓reduceIte, Bool.false_eq_true]
        · exact Set.empty_subset _
        · exact Set.singleton_subset_iff.mpr hi
      obtain ⟨_, ⟨v₁, rfl⟩, h10, h11⟩ := hshat B₁ hB1
      obtain ⟨_, ⟨v₂, rfl⟩, h20, h21⟩ := hshat B₂ hB2
      have hv1_i : compressionConcept L R v₁ i = Sum.inr w := by
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte] at heq
          have hiNot : i ∈ (W : Set (Fin m)) \ B₁ := ⟨hi, by simp [B₁, hij]⟩
          exact (h11 i hiNot).trans heq
        · simp only [↓reduceIte] at heq
          exact (h10 i (by simp [B₁])).trans heq
      have hv2_i : compressionConcept L R v₂ i = Sum.inr w := by
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte] at heq
          have hiNot : i ∈ (W : Set (Fin m)) \ B₂ := ⟨hi, by simp [B₂]⟩
          exact (h21 i hiNot).trans heq
        · simp only [↓reduceIte] at heq
          exact (h20 i (by simp [B₂])).trans heq
      have hv1_eq : v₁ = w := by
        simp only [compressionConcept] at hv1_i
        split_ifs at hv1_i; injection hv1_i
      have hv2_eq : v₂ = w := by
        simp only [compressionConcept] at hv2_i
        split_ifs at hv2_i; injection hv2_i
      have hv1_j : compressionConcept L R v₁ j = f₀ j := by
        apply h10 j
        cases b <;> simp [B₁]
      have hv2_j : compressionConcept L R v₂ j = f₁ j := by
        apply h21 j
        refine ⟨hj, ?_⟩
        cases b <;> simp [B₂, Ne.symm hij]
      rw [hv1_eq] at hv1_j
      rw [hv2_eq] at hv2_j
      exact hne_j (hv1_j.symm.trans hv2_j)
    have hno_inr_j : ∀ b : Bool, ∀ w : V, (if b then f₀ j else f₁ j) ≠ Sum.inr w := by
      intro b w heq
      let B₁ : Set (Fin m) := if b then {i, j} else {i}
      let B₂ : Set (Fin m) := if b then {j} else ∅
      have hB1 : B₁ ⊆ (W : Set (Fin m)) := by
        cases b <;> simp only [B₁, ↓reduceIte, Bool.false_eq_true]
        · exact Set.singleton_subset_iff.mpr hi
        · exact Set.pair_subset hi hj
      have hB2 : B₂ ⊆ (W : Set (Fin m)) := by
        cases b <;> simp only [B₂, ↓reduceIte, Bool.false_eq_true]
        · exact Set.empty_subset _
        · exact Set.singleton_subset_iff.mpr hj
      obtain ⟨_, ⟨v₁, rfl⟩, h10, h11⟩ := hshat B₁ hB1
      obtain ⟨_, ⟨v₂, rfl⟩, h20, h21⟩ := hshat B₂ hB2
      have hv1_j : compressionConcept L R v₁ j = Sum.inr w := by
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte] at heq
          have hjNot : j ∈ (W : Set (Fin m)) \ B₁ := ⟨hj, by simp [B₁, Ne.symm hij]⟩
          exact (h11 j hjNot).trans heq
        · simp only [↓reduceIte] at heq
          exact (h10 j (by simp [B₁])).trans heq
      have hv2_j : compressionConcept L R v₂ j = Sum.inr w := by
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte] at heq
          have hjNot : j ∈ (W : Set (Fin m)) \ B₂ := ⟨hj, by simp [B₂]⟩
          exact (h21 j hjNot).trans heq
        · simp only [↓reduceIte] at heq
          exact (h20 j (by simp [B₂])).trans heq
      have hv1_eq : v₁ = w := by
        simp only [compressionConcept] at hv1_j
        split_ifs at hv1_j; injection hv1_j
      have hv2_eq : v₂ = w := by
        simp only [compressionConcept] at hv2_j
        split_ifs at hv2_j; injection hv2_j
      have hv1_i : compressionConcept L R v₁ i = f₀ i := by
        apply h10 i
        cases b <;> simp [B₁]
      have hv2_i : compressionConcept L R v₂ i = f₁ i := by
        apply h21 i
        refine ⟨hi, ?_⟩
        cases b <;> simp [B₂, hij]
      rw [hv1_eq] at hv1_i
      rw [hv2_eq] at hv2_i
      exact hne_i (hv1_i.symm.trans hv2_i)
    -- Therefore `{f₀ i, f₁ i} = {inl false, inl true}` and `{f₀ j, f₁ j} = {inl false, inl true}`.
    have hreach : ∀ a b : Bool, ∃ v : V,
        compressionConcept L R v i = Sum.inl a ∧ compressionConcept L R v j = Sum.inl b := by
      intro a b
      have hi_mem : f₀ i = Sum.inl a ∨ f₁ i = Sum.inl a := by
        cases h0 : f₀ i with
        | inr w => exact False.elim (hno_inr_i true w (by simpa using h0))
        | inl b0 =>
          cases h1 : f₁ i with
          | inr w => exact False.elim (hno_inr_i false w (by simpa using h1))
          | inl b1 =>
            have hne' : b0 ≠ b1 := fun h => hne_i (by rw [h0, h1, h])
            cases a <;> cases b0 <;> cases b1 <;> simp_all
      have hj_mem : f₀ j = Sum.inl b ∨ f₁ j = Sum.inl b := by
        cases h0 : f₀ j with
        | inr w => exact False.elim (hno_inr_j true w (by simpa using h0))
        | inl b0 =>
          cases h1 : f₁ j with
          | inr w => exact False.elim (hno_inr_j false w (by simpa using h1))
          | inl b1 =>
            have hne' : b0 ≠ b1 := fun h => hne_j (by rw [h0, h1, h])
            cases b <;> cases b0 <;> cases b1 <;> simp_all
      let B : Set (Fin m) :=
        (if f₀ i = Sum.inl a then {i} else ∅) ∪ (if f₀ j = Sum.inl b then {j} else ∅)
      have hB : B ⊆ (W : Set (Fin m)) := by
        intro x hx
        rcases hx with hx1 | hx2
        · split_ifs at hx1
          · exact (Set.mem_singleton_iff.mp hx1) ▸ hi
          · exact False.elim hx1
        · split_ifs at hx2
          · exact (Set.mem_singleton_iff.mp hx2) ▸ hj
          · exact False.elim hx2
      obtain ⟨_, ⟨v, rfl⟩, h0, h1⟩ := hshat B hB
      refine ⟨v, ?_, ?_⟩
      · by_cases hfi : f₀ i = Sum.inl a
        · exact (h0 i (Or.inl (by simp [hfi]))).trans hfi
        · have hfi1 : f₁ i = Sum.inl a := hi_mem.resolve_left hfi
          have hiNot : i ∉ B := by
            rintro (h' | h')
            · simp [hfi] at h'
            · split_ifs at h'
              · exact hij (Set.mem_singleton_iff.mp h')
              · exact h'
          exact (h1 i ⟨hi, hiNot⟩).trans hfi1
      · by_cases hfj : f₀ j = Sum.inl b
        · exact (h0 j (Or.inr (by simp [hfj]))).trans hfj
        · have hfj1 : f₁ j = Sum.inl b := hj_mem.resolve_left hfj
          have hjNot : j ∉ B := by
            rintro (h' | h')
            · split_ifs at h'
              · exact hij (Set.mem_singleton_iff.mp h').symm
              · exact h'
            · simp [hfj] at h'
          exact (h1 j ⟨hj, hjNot⟩).trans hfj1
    obtain ⟨u, hui, huj⟩ := hreach false false
    obtain ⟨v, hvi, hvj⟩ := hreach true true
    have huLi : u ∈ L i := by
      simp only [compressionConcept] at hui; split_ifs at hui <;> simp_all
    have huLj : u ∈ L j := by
      simp only [compressionConcept] at huj; split_ifs at huj <;> simp_all
    have hvRi : v ∈ R i := by
      simp only [compressionConcept] at hvi; split_ifs at hvi <;> simp_all
    have hvRj : v ∈ R j := by
      simp only [compressionConcept] at hvj; split_ifs at hvj <;> simp_all
    have huv : u ≠ v := fun h =>
      Finset.disjoint_left.mp (hpart.1 i (Finset.mem_univ i)) huLi (h ▸ hvRi)
    have hcard := hpart.2 u v huv
    have hpair : ({i, j} : Finset (Fin m)) ⊆ Finset.univ.filter (fun k : Fin m =>
        (u ∈ L k ∧ v ∈ R k) ∨ (v ∈ L k ∧ u ∈ R k)) := by
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk'
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨huLi, hvRi⟩⟩
      · rw [Finset.mem_singleton.mp hk']
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨huLj, hvRj⟩⟩
    have h2le : 2 ≤ #(Finset.univ.filter fun k : Fin m =>
        (u ∈ L k ∧ v ∈ R k) ∨ (v ∈ L k ∧ u ∈ R k)) := by
      calc 2 = ({i, j} : Finset (Fin m)).card := (Finset.card_pair hij).symm
        _ ≤ _ := Finset.card_le_card hpair
    rw [hcard] at h2le
    split_ifs at h2le <;> omega
  · obtain ⟨u, v, hadj⟩ := hedge
    have hcard := hpart.2 u v (G.ne_of_adj hadj)
    simp only [hadj, ↓reduceIte] at hcard
    obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by rw [hcard]; omega)
    have hshat1 : NatarajanShatters (compressionConceptClass L R) ↑({i₀} : Finset (Fin m)) := by
      refine ⟨fun _ => Sum.inl false, fun _ => Sum.inl true, by simp, fun B hB => ?_⟩
      rcases (Finset.mem_filter.mp hi₀).2 with ⟨huL, hvR⟩ | ⟨hvL, huR⟩
      · have hvNot : v ∉ L i₀ := Finset.disjoint_right.mp (hpart.1 i₀ (Finset.mem_univ _)) hvR
        by_cases hmem : i₀ ∈ B
        · refine ⟨compressionConcept L R u, ⟨u, rfl⟩, fun x hx => ?_, fun x hx => ?_⟩
          · have hx' : x = i₀ := by simpa using hB hx
            subst hx'; simp [compressionConcept, huL]
          · have hx' : x = i₀ := by simpa using hx.1
            exact False.elim (hx.2 (hx' ▸ hmem))
        · refine ⟨compressionConcept L R v, ⟨v, rfl⟩, fun x hx => ?_, fun x hx => ?_⟩
          · have hx' : x = i₀ := by simpa using hB hx
            exact False.elim (hmem (hx' ▸ hx))
          · have hx' : x = i₀ := by simpa using hx.1
            subst hx'; simp [compressionConcept, hvNot, hvR]
      · have huNot : u ∉ L i₀ := Finset.disjoint_right.mp (hpart.1 i₀ (Finset.mem_univ _)) huR
        by_cases hmem : i₀ ∈ B
        · refine ⟨compressionConcept L R v, ⟨v, rfl⟩, fun x hx => ?_, fun x hx => ?_⟩
          · have hx' : x = i₀ := by simpa using hB hx
            subst hx'; simp [compressionConcept, hvL]
          · have hx' : x = i₀ := by simpa using hx.1
            exact False.elim (hx.2 (hx' ▸ hmem))
        · refine ⟨compressionConcept L R u, ⟨u, rfl⟩, fun x hx => ?_, fun x hx => ?_⟩
          · have hx' : x = i₀ := by simpa using hB hx
            exact False.elim (hmem (hx' ▸ hx))
          · have hx' : x = i₀ := by simpa using hx.1
            subst hx'; simp [compressionConcept, huNot, huR]
    simpa using hshat1.card_le_natarajanDim

private theorem nat_succ_le_two_pow (k : ℕ) : k + 1 ≤ 2 ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ]
    omega

/-- Any sample compression scheme with side information of size `k` for `compressionConceptClass`
induces a proper coloring of `G` with at most `(12 * (2 * m + 1))^k` colors. -/
theorem colorable_of_sampleCompressionSchemeWithSideInfo {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m k : ℕ}
    {L R : Fin m → Finset V} (hpart : SimpleGraph.IsBicliquePartition Finset.univ L R G)
    (κ : SampleCompressionSchemeWithSideInfo (compressionConceptClass L R) k) :
    G.Colorable ((12 * (2 * m + 1)) ^ k) := by
  classical
  let KeyType := (Fin (k + 1) × (Fin k → Option (Fin m × Bool))) ×
    (Fin (k + 1) × (Fin k → Option Bool))
  have hcard_key : Fintype.card KeyType ≤ (12 * (2 * m + 1)) ^ k := by
    have hk2 : k + 1 ≤ 2 ^ k := nat_succ_le_two_pow k
    have h1 : Fintype.card KeyType = (k + 1) * (2 * m + 1) ^ k * ((k + 1) * 3 ^ k) := by
      simp only [KeyType, Fintype.card_prod, Fintype.card_fin, Fintype.card_pi, Fintype.card_option,
        Fintype.card_bool, Finset.prod_const, Finset.card_univ]
      ring
    rw [h1]
    calc (k + 1) * (2 * m + 1) ^ k * ((k + 1) * 3 ^ k)
        ≤ 2 ^ k * (2 * m + 1) ^ k * (2 ^ k * 3 ^ k) := by gcongr
      _ = (2 * (2 * m + 1) * (2 * 3)) ^ k := by simp only [mul_pow]
      _ = (12 * (2 * m + 1)) ^ k := by ring_nf
  let encKey : KeyType → Fin ((12 * (2 * m + 1)) ^ k) := fun p =>
    ⟨(Fintype.equivFin KeyType p).val, (Fintype.equivFin KeyType p).isLt.trans_le hcard_key⟩
  have henc_inj : Function.Injective encKey := fun p₁ p₂ h => by
    have hv : (encKey p₁).val = (encKey p₂).val := congrArg Fin.val h
    exact (Fintype.equivFin KeyType).injective (Fin.ext hv)
  let encodeList {α : Type} (l : List α) (hl : l.length ≤ k) :
      Fin (k + 1) × (Fin k → Option α) :=
    (⟨l.length, Nat.lt_succ_of_le hl⟩, fun t => l[t.val]?)
  have hencode_inj : ∀ {α : Type} {l₁ l₂ : List α} (h₁ : l₁.length ≤ k) (h₂ : l₂.length ≤ k),
      encodeList l₁ h₁ = encodeList l₂ h₂ → l₁ = l₂ := by
    intro α l₁ l₂ h₁ h₂ heq
    have hlen : l₁.length = l₂.length := congrArg (fun p => p.1.val) heq
    have hget : ∀ t : Fin k, l₁[t.val]? = l₂[t.val]? := congrFun (congrArg Prod.snd heq)
    refine List.ext_getElem? fun i => ?_
    by_cases hi : i < k
    · exact hget ⟨i, hi⟩
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  -- For each vertex `v`, compress the sample on `supp v = {i | v ∈ L i ∨ v ∈ R i}`.
  let supp (v : V) : Finset (Fin m) := Finset.univ.filter fun i : Fin m => v ∈ L i ∨ v ∈ R i
  let eSupp (v : V) : supp v ≃ Fin (supp v).card :=
    Fintype.equivFinOfCardEq (Fintype.card_coe (supp v))
  let sampleOf (v : V) : LabeledSample (Fin m) (Bool ⊕ V) (supp v).card :=
    fun t =>
      let i := ((eSupp v).symm t).val
      (i, compressionConcept L R v i)
  have hreal (v : V) : Realizable (compressionConceptClass L R) (sampleOf v) :=
    ⟨compressionConcept L R v, ⟨v, rfl⟩, fun _ => rfl⟩
  let boolOfLabel : Bool ⊕ V → Bool := fun
    | Sum.inl b => b
    | Sum.inr _ => false
  let compBool (v : V) : List (Fin m × Bool) :=
    (κ.compress (sampleOf v)).map fun t => ((sampleOf v t).1, boolOfLabel (sampleOf v t).2)
  have hcomp_eq (v : V) :
      (compBool v).map (fun p => (p.1, Sum.inl p.2)) =
        (κ.compress (sampleOf v)).map (sampleOf v) := by
    simp only [compBool, List.map_map]
    refine List.map_congr_left fun t _ => ?_
    simp only [Function.comp_apply, sampleOf]
    have hmem := ((eSupp v).symm t).property
    rcases (Finset.mem_filter.mp hmem).2 with hL | hR
    · simp [compressionConcept, hL, boolOfLabel]
    · by_cases hL : v ∈ L ((eSupp v).symm t).val
      · simp [compressionConcept, hL, boolOfLabel]
      · simp [compressionConcept, hL, hR, boolOfLabel]
  have hlen_c (v : V) : (compBool v).length ≤ k := by
    rw [List.length_map]
    exact κ.length_compress_le (sampleOf v) (hreal v)
  have hlen_s (v : V) : (κ.sideInfo (sampleOf v)).length ≤ k :=
    κ.length_sideInfo_le (sampleOf v) (hreal v)
  let col : V → Fin ((12 * (2 * m + 1)) ^ k) := fun v =>
    encKey (encodeList (compBool v) (hlen_c v), encodeList (κ.sideInfo (sampleOf v)) (hlen_s v))
  refine ⟨SimpleGraph.Coloring.mk col ?_⟩
  intro u v hadj heq
  have hpair := henc_inj heq
  have hcb : compBool u = compBool v := hencode_inj (hlen_c u) (hlen_c v) (congrArg Prod.fst hpair)
  have hsi : κ.sideInfo (sampleOf u) = κ.sideInfo (sampleOf v) :=
    hencode_inj (hlen_s u) (hlen_s v) (congrArg Prod.snd hpair)
  have hrec_eq : κ.reconstruct ((κ.compress (sampleOf u)).map (sampleOf u))
    (κ.sideInfo (sampleOf u)) =
      κ.reconstruct ((κ.compress (sampleOf v)).map (sampleOf v)) (κ.sideInfo (sampleOf v)) := by
    rw [← hcomp_eq u, ← hcomp_eq v, hcb, hsi]
  have hcard := hpart.2 u v (G.ne_of_adj hadj)
  simp only [hadj, ↓reduceIte] at hcard
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by rw [hcard]; omega)
  have hor := (Finset.mem_filter.mp hi₀).2
  have hu_supp : i₀ ∈ supp u := Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, by tauto⟩
  have hv_supp : i₀ ∈ supp v := Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, by tauto⟩
  let tu : Fin (supp u).card := eSupp u ⟨i₀, hu_supp⟩
  let tv : Fin (supp v).card := eSupp v ⟨i₀, hv_supp⟩
  have hcu : κ.reconstruct ((κ.compress (sampleOf u)).map (sampleOf u))
    (κ.sideInfo (sampleOf u)) i₀ =
      compressionConcept L R u i₀ := by
    have h := κ.reconstruct_correct (sampleOf u) (hreal u) tu
    simpa [sampleOf, tu] using h
  have hcv : κ.reconstruct ((κ.compress (sampleOf v)).map (sampleOf v))
    (κ.sideInfo (sampleOf v)) i₀ =
      compressionConcept L R v i₀ := by
    have h := κ.reconstruct_correct (sampleOf v) (hreal v) tv
    simpa [sampleOf, tv] using h
  have hce : compressionConcept L R u i₀ = compressionConcept L R v i₀ := by
    rw [← hcu, ← hcv, hrec_eq]
  rcases hor with ⟨huL, hvR⟩ | ⟨hvL, huR⟩
  · have hvNot : v ∉ L i₀ := Finset.disjoint_right.mp (hpart.1 i₀ (Finset.mem_univ _)) hvR
    simp [compressionConcept, huL, hvNot, hvR] at hce
  · have huNot : u ∉ L i₀ := Finset.disjoint_right.mp (hpart.1 i₀ (Finset.mem_univ _)) huR
    simp [compressionConcept, hvL, huNot, huR] at hce

/-- **Theorem 5 (`thm:multiclass-sample-compression-lower-bound`, `intro.tex:166-169`,
`compression.tex:1-39`)**:
There exists an explicit constant `c > 0` and an infinite family of finite multiclass concept
classes `C` of Natarajan dimension `1` over label spaces `β` of arbitrarily large size `|β|` such
that every valid sample compression scheme (even with up to `k` bits of side information, and in
particular every `Cslib.MachineLearning.PACLearning.SampleCompressionScheme C k`) has size
`k ≥ c * √(log |β|)`. -/
theorem thm_multiclass_sample_compression_lower_bound :
    ∃ c : ℝ, 0 < c ∧
      ∀ C₀ : ℕ, ∃ (α β : Type) (_ : Fintype α) (_ : Fintype β) (C : ConceptClass α β),
        C₀ ≤ Fintype.card β ∧
        natarajanDim C = 1 ∧
        ∀ (k : ℕ), Nonempty (SampleCompressionSchemeWithSideInfo C k) →
          c * Real.sqrt (Real.log (Fintype.card β : ℝ)) ≤ (k : ℝ) := by
  have hc1_pos : 0 < Real.log (1 / specRho) / 5000 :=
    div_pos (Real.log_pos ((one_lt_div specRho_pos).mpr specRho_lt_one)) (by norm_num)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let c : ℝ := (Real.log (1 / specRho) / 5000) / (89 * Real.log 2 * (2 * Real.sqrt (Real.log 2)))
  have hc_pos : 0 < c := by positivity
  refine ⟨c, hc_pos, fun C₀ => ?_⟩
  let n : ℕ := max 88 C₀
  have hn88 : 88 ≤ n := le_max_left _ _
  have hn2 : 2 ≤ n := by omega
  let G := assGraph n hn2
  obtain ⟨L, R, hpart⟩ := exists_isBicliquePartition_eq G
  let m := bicliquePartitionNumber G
  let α := Fin m
  let β := Bool ⊕ ZModDomain n
  let C : ConceptClass α β := compressionConceptClass L R
  -- `assGraph n hn2` has at least one edge (via the `AND` restriction at block 0).
  have hedge : ∃ u v : ZModDomain n, G.Adj u v := by
    have hk_le : n / 2 ≤ (Finset.univ : Finset (Fin n)).card := by simp; omega
    obtain ⟨S, _, hScard⟩ := Finset.exists_subset_card_eq hk_le
    let i₀ : Fin n := ⟨0, by omega⟩
    let u : ZModDomain n := fun p => if p ∈ pabbarajuPosSet n i₀ S then (7 : ZMod 8) else 0
    let v : ZModDomain n := fun p => if p ∈ pabbarajuPosSet n i₀ S then (1 : ZMod 8) else 0
    refine ⟨u, v, ?_⟩
    rw [assGraph_adj, liftedPabbarajuZMod_apply]
    have hg : (fun p : Fin (n * n) => cyclicGadgetZMod (u p) (v p)) =
        fun p => decide (p ∈ pabbarajuPosSet n i₀ S) := by
      funext p
      simp only [u, v]
      simpa using cyclicGadgetZMod_and (decide (p ∈ pabbarajuPosSet n i₀ S))
        (decide (p ∈ pabbarajuPosSet n i₀ S))
    rw [hg]
    exact pabbarajuFun_indicator_eq_true hn2 i₀ hScard
  refine ⟨α, β, inferInstance, inferInstance, C, ?_,
    natarajanDim_compressionConceptClass hpart hedge,
    ?_⟩
  · have hcard : Fintype.card β = 2 + 2 ^ (3 * (n * n)) := by
      simp only [β, Fintype.card_sum, Fintype.card_bool, card_assGraph_vertices]
    rw [hcard]
    have h1 : n ≤ 2 ^ n := Nat.lt_two_pow_self.le
    have h2 : n ≤ 3 * (n * n) := by nlinarith
    have h3 : 2 ^ n ≤ 2 ^ (3 * (n * n)) := Nat.pow_le_pow_right (by norm_num) h2
    have hC0 : C₀ ≤ n := le_max_right _ _
    omega
  · intro k ⟨κ⟩
    have hcol := colorable_of_sampleCompressionSchemeWithSideInfo hpart κ
    have hlog := colorable_assGraph_ge hn88 hcol
    have hm_le : m ≤ 2 ^ (88 * n) := bicliquePartitionNumber_assGraph_le hn2
    have hbase : 12 * (2 * m + 1) ≤ 2 ^ (89 * n) := by
      have h6 : 36 ≤ 2 ^ n := by
        calc 36 ≤ 2 ^ 6 := by norm_num
          _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h1 : 1 ≤ 2 ^ (88 * n) := Nat.one_le_pow _ _ (by norm_num)
      calc 12 * (2 * m + 1)
          ≤ 12 * (2 * 2 ^ (88 * n) + 2 ^ (88 * n)) := by omega
        _ = 36 * 2 ^ (88 * n) := by ring
        _ ≤ 2 ^ n * 2 ^ (88 * n) := Nat.mul_le_mul_right _ h6
        _ = 2 ^ (89 * n) := by rw [← pow_add]; ring_nf
    have hpow_le : ((12 * (2 * m + 1)) ^ k : ℝ) ≤ (2 : ℝ) ^ (89 * n * k) := by
      have hnat : (12 * (2 * m + 1)) ^ k ≤ 2 ^ (89 * n * k) := by
        calc (12 * (2 * m + 1)) ^ k ≤ (2 ^ (89 * n)) ^ k := Nat.pow_le_pow_left hbase k
          _ = 2 ^ (89 * n * k) := (pow_mul 2 (89 * n) k).symm
      exact_mod_cast hnat
    have hlog_le : Real.log (((12 * (2 * m + 1)) ^ k : ℕ) : ℝ) ≤
        89 * (n : ℝ) * (k : ℝ) * Real.log 2 := by
      have hpos : (0 : ℝ) < (((12 * (2 * m + 1)) ^ k : ℕ) : ℝ) := by positivity
      have h1 : (((12 * (2 * m + 1)) ^ k : ℕ) : ℝ) ≤ (2 : ℝ) ^ (89 * n * k) := by
        simpa using hpow_le
      have h2 := Real.log_le_log hpos h1
      rw [Real.log_pow] at h2
      push_cast at h2 ⊢
      linarith
    have hk_ge_n : (Real.log (1 / specRho) / 5000) / (89 * Real.log 2) * (n : ℝ) ≤ (k : ℝ) := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hden : 0 < 89 * Real.log 2 := by positivity
      rw [div_mul_eq_mul_div, div_le_iff₀ hden]
      have h1 : ((n : ℝ) ^ 2 / 5000) * Real.log (1 / specRho) ≤
          (n : ℝ) * (89 * Real.log 2 * (k : ℝ)) := by linarith
      have h2 : (n : ℝ) * ((Real.log (1 / specRho) / 5000) * (n : ℝ)) ≤
          (n : ℝ) * ((k : ℝ) * (89 * Real.log 2)) := by linarith
      exact le_of_mul_le_mul_left h2 hn_pos
    have hcard_le : (Fintype.card β : ℝ) ≤ (2 : ℝ) ^ (4 * n ^ 2) := by
      have hcard : Fintype.card β = 2 + 2 ^ (3 * (n * n)) := by
        simp only [β, Fintype.card_sum, Fintype.card_bool, card_assGraph_vertices]
      have hnat : Fintype.card β ≤ 2 ^ (4 * n ^ 2) := by
        rw [hcard]
        have h1 : 2 ≤ 2 ^ (3 * (n * n)) := by
          have : 1 ≤ 3 * (n * n) := by nlinarith
          calc 2 = 2 ^ 1 := (pow_one 2).symm
            _ ≤ 2 ^ (3 * (n * n)) := Nat.pow_le_pow_right (by norm_num) this
        have h2 : 3 * (n * n) + 1 ≤ 4 * n ^ 2 := by rw [sq]; nlinarith
        calc 2 + 2 ^ (3 * (n * n)) ≤ 2 ^ (3 * (n * n)) + 2 ^ (3 * (n * n)) := by omega
          _ = 2 ^ (3 * (n * n) + 1) := by rw [pow_succ]; ring
          _ ≤ 2 ^ (4 * n ^ 2) := Nat.pow_le_pow_right (by norm_num) h2
      exact_mod_cast hnat
    have hcard_pos : (0 : ℝ) < (Fintype.card β : ℝ) := by
      have : 0 < Fintype.card β := Fintype.card_pos
      exact_mod_cast this
    have hsqrt_le : Real.sqrt (Real.log (Fintype.card β : ℝ)) ≤
        (2 * Real.sqrt (Real.log 2)) * (n : ℝ) := by
      have hlog_b : Real.log (Fintype.card β : ℝ) ≤ (4 * Real.log 2) * (n : ℝ) ^ 2 := by
        have h := Real.log_le_log hcard_pos hcard_le
        rw [Real.log_pow] at h
        push_cast at h
        linarith
      calc Real.sqrt (Real.log (Fintype.card β : ℝ))
          ≤ Real.sqrt ((4 * Real.log 2) * (n : ℝ) ^ 2) := Real.sqrt_le_sqrt hlog_b
        _ = Real.sqrt (((2 * Real.sqrt (Real.log 2)) * (n : ℝ)) ^ 2) := by
            congr 1
            have : Real.sqrt (Real.log 2) ^ 2 = Real.log 2 := Real.sq_sqrt hlog2_pos.le
            ring_nf
            rw [this]
            ring
        _ = (2 * Real.sqrt (Real.log 2)) * (n : ℝ) := Real.sqrt_sq (by positivity)
    calc c * Real.sqrt (Real.log (Fintype.card β : ℝ))
        ≤ c * ((2 * Real.sqrt (Real.log 2)) * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hsqrt_le hc_pos.le
      _ = (Real.log (1 / specRho) / 5000) / (89 * Real.log 2) * (n : ℝ) := by
          have hsq_ne : 2 * Real.sqrt (Real.log 2) ≠ 0 := by positivity
          dsimp only [c]
          field_simp [hsq_ne]
      _ ≤ (k : ℝ) := hk_ge_n

/-- Corollary of Theorem 5 specialized directly to
`Cslib.MachineLearning.PACLearning.SampleCompressionScheme` (without side information). -/
theorem thm_multiclass_sample_compression_lower_bound_cslib :
    ∃ c : ℝ, 0 < c ∧
      ∀ C₀ : ℕ, ∃ (α β : Type) (_ : Fintype α) (_ : Fintype β) (C : ConceptClass α β),
        C₀ ≤ Fintype.card β ∧
        natarajanDim C = 1 ∧
        ∀ (k : ℕ), Nonempty (SampleCompressionScheme C k) →
          c * Real.sqrt (Real.log (Fintype.card β : ℝ)) ≤ (k : ℝ) := by
  obtain ⟨c, hc, hmain⟩ := thm_multiclass_sample_compression_lower_bound
  refine ⟨c, hc, fun C₀ => ?_⟩
  obtain ⟨α, β, hα, hβ, C, hcard, hdim, hlb⟩ := hmain C₀
  exact ⟨α, β, hα, hβ, C, hcard, hdim, fun k ⟨κ⟩ =>
    hlb k ⟨SampleCompressionSchemeWithSideInfo.ofSampleCompressionScheme κ⟩⟩

end MulticlassSampleCompression

end Papers.arxiv_2608_02533

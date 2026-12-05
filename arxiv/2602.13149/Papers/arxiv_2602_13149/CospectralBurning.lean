module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aida Abiad, Pax Mallee, "Propagation
   processes on (hyper)graphs: where zero forcing and burning meet", arXiv:2602.13149 (v1),
   https://arxiv.org/abs/2602.13149v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.BurningSequence
public import PaperLib.Combinatorics.SpectralGraph.StrongProductSpectrum
public import Papers.arxiv_2602_13149.Preliminaries

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Cospectral Graphs with Different Burning Numbers (`arXiv:2602.13149`, Section 4)

Formalizes Section 4 of Aida Abiad and Pax Mallee,
*Propagation processes on (hyper)graphs: where zero forcing and burning meet*
(`main.tex`, `arXiv:2602.13149v1`):

1. **Strong product adjacency matrix & spectrum**:
   `adjMatrix_strongProd`, `spectrumMultiset_strongProd_eq`, `mem_spectrum_strongProd_iff`, and
   `areCospectral_strongProd_left`.
2. **Burning number preservation under strong products with `K_n`**:
   `isRoundBurningSeq_strongProd_top_of_redundant_last`,
   `burningNumber_strongProd_top_eq_of_exists_redundant_last`,
   `burningNumber_strongProd_top_eq_redundant_last` /
   `burningNumber_strongProd_completeGraph_fin_eq` (covering both `n = 1` and `n ≥ 2`).
3. **Optimal burning sequences and redundant last sources on paths and complete graphs
   (lines 1380–1390)**:
   `not_isRedundantSource_last_pathGraph_sq` (`P_{m²}`), `isRedundantSource_last_top` (`K_V`),
   and `exists_isRoundBurningSeq_completeGraph_fin_redundant_last` (`K_n`, `n ≥ 2`), complementing
   Figure 3 in `Papers/arxiv_2602_13149/Preliminaries.lean`.
4. **Cospectral pair `G` and `H` (`Example 4.5`)**:
   `cospectralPairLeft` and `cospectralPairRight` on `Fin 6`, exact characteristic polynomial
   `X ^ 6 - 7 * X ^ 4 - 4 * X ^ 3 + 7 * X ^ 2 + 4 * X - 1`,
   `areCospectral_cospectralPair`, `isEmpty_iso_cospectralPair` (degree sequences
   `(5, 2, 2, 2, 2, 1)` vs `(3, 3, 3, 3, 1, 1)`), `burningNumber_cospectralPairLeft` (`b = 2`,
   sequence `(v₃, v₁)`), and `burningNumber_cospectralPairRight` (`b = 3`, sequence `(v₃, v₁, v₆)`).
5. **Infinite family of cospectral non-isomorphic graphs with different burning numbers
   (`Corollary 4.6`)**:
   both the parametric preservation corollary
   `areCospectral_strongProd_completeGraph_ne_burningNumber` and the explicit infinite family
   `exists_infinite_cospectral_nonIso_ne_burningNumber` (`G₀ ⊠ K_n` and `H₀ ⊠ K_n` for `1 ≤ n`).

## Main declarations

- `adjMatrix_strongProd`, `spectrumMultiset_strongProd_eq`, `mem_spectrum_strongProd_iff`,
  `areCospectral_strongProd_left`
- `isRoundBurningSeq_strongProd_top_of_redundant_last`,
  `burningNumber_strongProd_top_eq_of_exists_redundant_last`,
  `burningNumber_strongProd_top_eq_of_redundant_last`,
  `burningNumber_strongProd_completeGraph_fin_eq`
- `not_isRedundantSource_last_pathGraph_sq`, `isRedundantSource_last_top`,
  `exists_isRoundBurningSeq_completeGraph_fin_redundant_last`
- `cospectralPairLeft`, `cospectralPairRight`, `charpoly_cospectralPairLeft`,
  `charpoly_cospectralPairRight`, `areCospectral_cospectralPair`, `isEmpty_iso_cospectralPair`,
  `isRoundBurningSeq_cospectralPairLeft`, `burningNumber_cospectralPairLeft`,
  `isRoundBurningSeq_cospectralPairRight`, `burningNumber_cospectralPairRight`
- `areCospectral_strongProd_completeGraph_ne_burningNumber`,
  `exists_infinite_cospectral_nonIso_ne_burningNumber`

## Source correspondence

`main.tex` (`arXiv:2602.13149v1`), Section 4
(`\label{sec:cospectralburning}`, lines 1256–1504).

## Formalization Notes

None (in `\label{coro:burningnumbernotDS}`, the proof explicitly assumes optimal burning
sequences ending in a redundant source as used in `\label{prop:preservation burning number strong
product}`; both the parametric statement with redundant-last hypotheses and the unconditional
explicit infinite family construction are formalized here).
-/

@[expose] public section

namespace Papers.arxiv_2602_13149

open SimpleGraph
open scoped Matrix Kronecker Polynomial

/-! ### 1. Strong Product Adjacency Matrix, Spectrum, and Cospectrality -/

section StrongProductSpectral

variable {V₁ V₂ W₁ W₂ : Type*}

/-- Over any ring `R`, `(G ⊠ H).adjMatrix R = (G.adjMatrix R + 1) ⊗ₖ (H.adjMatrix R + 1) - 1`. -/
theorem adjMatrix_strongProd [DecidableEq V₁] [DecidableEq W₁]
    (G : SimpleGraph V₁) (H : SimpleGraph W₁) (R : Type*) [Ring R]
    [DecidableRel G.Adj] [DecidableRel H.Adj] :
    (G ⊠ H).adjMatrix R = (G.adjMatrix R + 1) ⊗ₖ (H.adjMatrix R + 1) - 1 :=
  SimpleGraph.adjMatrix_strongProd_eq_kronecker_add_one_sub_one G H R

/-- The real spectrum multiset of `G ⊠ H` is the image of `G.spectrumMultiset ×ˢ H.spectrumMultiset`
under `(λ, μ) ↦ (λ + 1) * (μ + 1) - 1`. -/
theorem spectrumMultiset_strongProd_eq [Fintype V₁] [DecidableEq V₁] [Fintype W₁] [DecidableEq W₁]
    (G : SimpleGraph V₁) (H : SimpleGraph W₁) [DecidableRel G.Adj] [DecidableRel H.Adj] :
    (G ⊠ H).spectrumMultiset =
      (G.spectrumMultiset ×ˢ H.spectrumMultiset).map
        (fun p : ℝ × ℝ ↦ (p.1 + 1) * (p.2 + 1) - 1) :=
  SimpleGraph.spectrumMultiset_strongProd G H

/-- Elementwise spectral characterization of the strong product `G ⊠ H`. -/
theorem mem_spectrum_strongProd_iff [Fintype V₁] [DecidableEq V₁] [Fintype W₁] [DecidableEq W₁]
    (G : SimpleGraph V₁) (H : SimpleGraph W₁) [DecidableRel G.Adj] [DecidableRel H.Adj] (θ : ℝ) :
    θ ∈ (G ⊠ H).spectrumMultiset ↔
      ∃ lam ∈ G.spectrumMultiset, ∃ mu ∈ H.spectrumMultiset, θ = (lam + 1) * (mu + 1) - 1 :=
  SimpleGraph.mem_spectrumMultiset_strongProd_iff G H θ

/-- If `G₁` and `G₂` are cospectral, then `G₁ ⊠ H` and `G₂ ⊠ H` are cospectral. -/
theorem areCospectral_strongProd_left [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    [Fintype W₁] [DecidableEq W₁] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {H : SimpleGraph W₁} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel H.Adj]
    (hcos : G₁.AreCospectral G₂) :
    (G₁ ⊠ H).AreCospectral (G₂ ⊠ H) :=
  hcos.strongProd_left

end StrongProductSpectral

/-! ### 2. Burning Number Preservation Under Strong Products with `K_n` -/

section StrongProdPreservation

variable {V W : Type*}

/-- Lifting a round-by-round burning sequence `x` of `G` with a redundant final source into a
single fiber `i ↦ (x i, w₀)` yields a round-by-round burning sequence of `G ⊠ ⊤` whose final source
is also redundant. -/
theorem isRoundBurningSeq_strongProd_top_of_redundant_last [Fintype V] [Fintype W]
    {G : SimpleGraph V} {b : ℕ} {x : Fin (b + 1) → V}
    (hx : G.IsRoundBurningSeq (b + 1) x) (hred : IsRedundantSource G x (Fin.last b)) (w₀ : W) :
    (G ⊠ (⊤ : SimpleGraph W)).IsRoundBurningSeq (b + 1) (fun i ↦ (x i, w₀)) ∧
      IsRedundantSource (G ⊠ (⊤ : SimpleGraph W)) (fun i ↦ (x i, w₀)) (Fin.last b) := by
  let y : Fin (b + 1) → V × W := fun i ↦ (x i, w₀)
  have hcov := (isRedundantSource_last_iff_init_covers hx).mp hred
  have hcov_prod : ∀ q : V × W,
      ∃ j : Fin b, (G ⊠ (⊤ : SimpleGraph W)).edist (y j.castSucc) q ≤ (b - j.val : ℕ) := by
    intro ⟨v, w⟩
    obtain ⟨j, hj⟩ := hcov v
    have hpos : 1 ≤ b - j.val := by omega
    have hmem : (v, w) ∈
        (G ⊠ (⊤ : SimpleGraph W)).closedBallFinset (x j.castSucc, w₀) (b - j.val) := by
      rw [closedBallFinset_strongProd_top_of_pos G (x j.castSucc) w₀ hpos]
      exact Finset.mem_product.mpr ⟨mem_closedBallFinset.mpr hj, Finset.mem_univ w⟩
    exact ⟨j, mem_closedBallFinset.mp hmem⟩
  have hburn : (G ⊠ (⊤ : SimpleGraph W)).IsBurningSeq (b + 1) y := by
    rw [isBurningSeq_succ_iff]
    intro q
    obtain ⟨j, hj⟩ := hcov_prod q
    exact ⟨j.castSucc, hj⟩
  have hround : (G ⊠ (⊤ : SimpleGraph W)).IsRoundBurningSeq (b + 1) y := by
    rw [isRoundBurningSeq_iff_edist_and_isBurningSeq]
    refine ⟨fun i j ↦ ?_, hburn⟩
    have hGdist := (isRoundBurningSeq_iff_edist_and_isBurningSeq.mp hx).1 i j
    exact hGdist.trans (edist_fst_le_edist_strongProd G (⊤ : SimpleGraph W) (y i) (y j))
  exact ⟨hround, (isRedundantSource_last_iff_init_covers hround).mpr hcov_prod⟩

/-- If `G` admits an optimal round-by-round burning sequence of length `b + 1 = G.burningNumber`
whose last source is redundant, then `(G ⊠ ⊤).burningNumber = G.burningNumber` for every nonempty
finite `W`. -/
theorem burningNumber_strongProd_top_eq_of_exists_redundant_last [Fintype V] [Fintype W]
    [Nonempty W] {G : SimpleGraph V}
    (h : ∃ (b : ℕ) (x : Fin (b + 1) → V),
      b + 1 = G.burningNumber ∧ G.IsRoundBurningSeq (b + 1) x ∧
        IsRedundantSource G x (Fin.last b)) :
    (G ⊠ (⊤ : SimpleGraph W)).burningNumber = G.burningNumber := by
  obtain ⟨b, x, hlen, hx, hred⟩ := h
  obtain ⟨w₀⟩ := ‹Nonempty W›
  refine le_antisymm ?_ (G.burningNumber_le_strongProd_left (⊤ : SimpleGraph W))
  have hy := (isRoundBurningSeq_strongProd_top_of_redundant_last hx hred w₀).1.isBurningSeq
  exact ((G ⊠ (⊤ : SimpleGraph W)).burningNumber_le_of_isBurningSeq hy).trans_eq hlen

/-- Direct `Fin G.burningNumber`-indexed form of
`burningNumber_strongProd_top_eq_of_exists_redundant_last`. -/
theorem burningNumber_strongProd_top_eq_of_redundant_last [Fintype V] [Fintype W] [Nonempty W]
    {G : SimpleGraph V} (hpos : 0 < G.burningNumber) {x : Fin G.burningNumber → V}
    (hx : G.IsRoundBurningSeq G.burningNumber x)
    (hred : IsRedundantSource G x ⟨G.burningNumber - 1, Nat.sub_lt hpos Nat.one_pos⟩) :
    (G ⊠ (⊤ : SimpleGraph W)).burningNumber = G.burningNumber := by
  obtain ⟨b, hb⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  refine burningNumber_strongProd_top_eq_of_exists_redundant_last
    ⟨b, x ∘ Fin.cast hb.symm, hb.symm, ?_, ?_⟩
  · refine isRoundBurningSeq_iff.mpr ⟨fun t ↦ ?_, ?_⟩
    · have hcongr : G.burnRoundSet (x ∘ Fin.cast hb.symm) t.val = G.burnRoundSet x t.val := by
        ext v
        rw [mem_burnRoundSet_iff t.isLt.le, mem_burnRoundSet_iff (by omega)]
        constructor
        · rintro ⟨j, hjt, hj⟩
          exact ⟨Fin.cast hb.symm j, hjt, hj⟩
        · rintro ⟨j, hjt, hj⟩
          exact ⟨Fin.cast hb j, hjt, by simpa using hj⟩
      rw [hcongr]
      exact hx.1 (Fin.cast hb.symm t)
    · rw [isBurningSeq_iff]
      intro v
      obtain ⟨j, hj⟩ := isBurningSeq_iff.mp hx.isBurningSeq v
      exact ⟨Fin.cast hb j, by simpa [hb] using hj⟩
  · rcases hred with ⟨u, hu, hadj⟩
    have hlast : Fin.cast hb.symm (Fin.last b) =
        ⟨G.burningNumber - 1, Nat.sub_lt hpos Nat.one_pos⟩ := by
      apply Fin.ext
      simp [hb]
    refine ⟨u, ?_, ?_⟩
    · have hcongr :
          G.burnRoundSet (x ∘ Fin.cast hb.symm) b = G.burnRoundSet x (G.burningNumber - 1) := by
        ext v
        rw [mem_burnRoundSet_iff (Nat.le_succ b), mem_burnRoundSet_iff (Nat.sub_le _ _)]
        constructor
        · rintro ⟨j, hjt, hj⟩
          exact ⟨Fin.cast hb.symm j, by dsimp [Fin.cast]; omega, by simpa [hb] using hj⟩
        · rintro ⟨j, hjt, hj⟩
          exact ⟨Fin.cast hb j, by dsimp [Fin.cast]; omega, by simpa [hb] using hj⟩
      rwa [Fin.val_last, hcongr]
    · simp only [Function.comp_apply, hlast]
      exact hadj

/-- Specialization of `burningNumber_strongProd_top_eq_of_exists_redundant_last` to
`completeGraph (Fin n)` for every `1 ≤ n`. -/
theorem burningNumber_strongProd_completeGraph_fin_eq [Fintype V] {G : SimpleGraph V} {n : ℕ}
    (hn : 1 ≤ n)
    (h : ∃ (b : ℕ) (x : Fin (b + 1) → V),
      b + 1 = G.burningNumber ∧ G.IsRoundBurningSeq (b + 1) x ∧
        IsRedundantSource G x (Fin.last b)) :
    (G ⊠ completeGraph (Fin n)).burningNumber = G.burningNumber := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [completeGraph_eq_top]
  exact burningNumber_strongProd_top_eq_of_exists_redundant_last h

end StrongProdPreservation

/-! ### 3. Square-Length Paths and Complete Graphs -/

section RedundancyFamilies

private lemma sum_fin_path_init_radii (b : ℕ) :
    (∑ j : Fin b, (2 * (b - j.val) + 1)) = (b + 1) ^ 2 - 1 := by
  induction b with
  | zero => simp
  | succ d ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, Nat.succ_sub_succ_eq_sub]
    rw [ih]
    have hsq1 : 1 ≤ (d + 1) ^ 2 := Nat.one_le_pow 2 (d + 1) (Nat.succ_pos d)
    have hsq2 : 1 ≤ (d + 1 + 1) ^ 2 := Nat.one_le_pow 2 (d + 2) (Nat.succ_pos _)
    zify [hsq1, hsq2]
    ring

/-- On the square-length path graph `pathGraph (m ^ 2)` (`1 ≤ m`), no round-by-round burning
sequence of length `m` has a redundant last source. -/
theorem not_isRedundantSource_last_pathGraph_sq {m : ℕ} (hm : 1 ≤ m)
    {x : Fin m → Fin (m ^ 2)} (hx : (pathGraph (m ^ 2)).IsRoundBurningSeq m x) :
    ¬ IsRedundantSource (pathGraph (m ^ 2)) x ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hm)
  intro hred
  have hred' : IsRedundantSource (pathGraph ((b + 1) ^ 2)) x (Fin.last b) := by
    simpa [Fin.last] using hred
  have hcov := (isRedundantSource_last_iff_biUnion_init_eq_univ hx).mp hred'
  have hcard : (b + 1) ^ 2 ≤ (b + 1) ^ 2 - 1 := by
    calc
      (b + 1) ^ 2 = (Finset.univ : Finset (Fin ((b + 1) ^ 2))).card := by simp
      _ = (Finset.univ.biUnion fun j : Fin b ↦
            (pathGraph ((b + 1) ^ 2)).closedBallFinset (x j.castSucc) (b - j.val)).card := by
            rw [hcov]
      _ ≤ ∑ j : Fin b,
            ((pathGraph ((b + 1) ^ 2)).closedBallFinset (x j.castSucc) (b - j.val)).card :=
            Finset.card_biUnion_le
      _ ≤ ∑ j : Fin b, (2 * (b - j.val) + 1) :=
            Finset.sum_le_sum fun j _ ↦
              card_closedBallFinset_pathGraph_le (x j.castSucc) (b - j.val)
      _ = (b + 1) ^ 2 - 1 := sum_fin_path_init_radii b
  have hpos : 0 < (b + 1) ^ 2 := by positivity
  omega

/-- On a complete graph `⊤` over any finite vertex type, every round-by-round burning sequence
of length `2` has a redundant last source. -/
theorem isRedundantSource_last_top {V : Type*} [Fintype V] {x : Fin 2 → V}
    (hx : (⊤ : SimpleGraph V).IsRoundBurningSeq 2 x) :
    IsRedundantSource (⊤ : SimpleGraph V) x (Fin.last 1) := by
  rw [isRedundantSource_last_iff_init_covers hx]
  intro y
  refine ⟨0, ?_⟩
  by_cases hxy : x 0 = y
  · subst hxy; simp
  · simp [edist_top_of_ne hxy]

/-- For every `n ≥ 2`, `completeGraph (Fin n)` has burning number `2` and every optimal
round-by-round burning sequence of length `2` has a redundant last source. -/
theorem exists_isRoundBurningSeq_completeGraph_fin_redundant_last {n : ℕ} (hn : 2 ≤ n) :
    (completeGraph (Fin n)).burningNumber = 2 ∧
      (∃ x : Fin 2 → Fin n, (completeGraph (Fin n)).IsRoundBurningSeq 2 x ∧
        IsRedundantSource (completeGraph (Fin n)) x (Fin.last 1)) ∧
      (∀ x : Fin 2 → Fin n, (completeGraph (Fin n)).IsRoundBurningSeq 2 x →
        IsRedundantSource (completeGraph (Fin n)) x (Fin.last 1)) := by
  have _ : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  have hburn : (completeGraph (Fin n)).burningNumber = 2 :=
    burningNumber_completeGraph_of_nontrivial
  let x₀ : Fin 2 → Fin n := ![⟨0, by omega⟩, ⟨1, by omega⟩]
  have hx₀ : (completeGraph (Fin n)).IsRoundBurningSeq 2 x₀ := by
    rw [isRoundBurningSeq_iff_edist_and_isBurningSeq, completeGraph_eq_top]
    refine ⟨fun i j ↦ ?_, isBurningSeq_succ_iff.mpr fun y ↦ ⟨0, ?_⟩⟩
    · fin_cases i <;> fin_cases j
      · simp
      · rw [edist_top_of_ne (by simp [x₀, Fin.ext_iff])]; simp
      · rw [edist_top_of_ne (by simp [x₀, Fin.ext_iff])]; simp
      · simp
    · by_cases hy : x₀ 0 = y
      · subst hy; simp
      · simp [edist_top_of_ne hy]
  refine ⟨hburn, ⟨x₀, hx₀, ?_⟩, fun x hx ↦ ?_⟩
  · simpa [completeGraph_eq_top] using
      isRedundantSource_last_top (by simpa [completeGraph_eq_top] using hx₀)
  · simpa [completeGraph_eq_top] using
      isRedundantSource_last_top (by simpa [completeGraph_eq_top] using hx)

end RedundancyFamilies

/-! ### 4. Cospectral Non-Isomorphic Pair with Different Burning Numbers -/

section CospectralExample

/-- Decidable boolean adjacency predicate for `cospectralPairLeft`. -/
def cospectralLeftBool (u v : Fin 6) : Bool :=
  let p : ℕ × ℕ := if u.val ≤ v.val then (u.val, v.val) else (v.val, u.val)
  p == (0, 1) || p == (0, 2) || p == (1, 2) || p == (2, 3) ||
    p == (2, 4) || p == (2, 5) || p == (3, 5)

/-- Decidable boolean adjacency predicate for `cospectralPairRight`. -/
def cospectralRightBool (u v : Fin 6) : Bool :=
  let p : ℕ × ℕ := if u.val ≤ v.val then (u.val, v.val) else (v.val, u.val)
  p == (0, 1) || p == (1, 2) || p == (1, 3) || p == (2, 3) ||
    p == (2, 4) || p == (3, 4) || p == (4, 5)

private lemma cospectralLeftBool_symm (u v : Fin 6) :
    cospectralLeftBool u v = cospectralLeftBool v u := by
  fin_cases u <;> fin_cases v <;> rfl

private lemma cospectralLeftBool_irrefl (u : Fin 6) : cospectralLeftBool u u = false := by
  fin_cases u <;> rfl

private lemma cospectralRightBool_symm (u v : Fin 6) :
    cospectralRightBool u v = cospectralRightBool v u := by
  fin_cases u <;> fin_cases v <;> rfl

private lemma cospectralRightBool_irrefl (u : Fin 6) : cospectralRightBool u u = false := by
  fin_cases u <;> rfl

/-- Left 6-vertex graph on `Fin 6` (`v_k ↦ k - 1`) with edges
`{0,1}, {0,2}, {1,2}, {2,3}, {2,4}, {2,5}, {3,5}`. -/
def cospectralPairLeft : SimpleGraph (Fin 6) where
  Adj u v := cospectralLeftBool u v = true
  symm := ⟨fun u v h ↦ by rwa [cospectralLeftBool_symm]⟩
  loopless := ⟨fun u h ↦ by
    have hirr : cospectralLeftBool u u = false := cospectralLeftBool_irrefl u
    rw [hirr] at h
    cases h⟩

/-- Right 6-vertex graph on `Fin 6` (`v_k ↦ k - 1`) with edges
`{0,1}, {1,2}, {1,3}, {2,3}, {2,4}, {3,4}, {4,5}`. -/
def cospectralPairRight : SimpleGraph (Fin 6) where
  Adj u v := cospectralRightBool u v = true
  symm := ⟨fun u v h ↦ by rwa [cospectralRightBool_symm]⟩
  loopless := ⟨fun u h ↦ by
    have hirr : cospectralRightBool u u = false := cospectralRightBool_irrefl u
    rw [hirr] at h
    cases h⟩

/-- Decidable adjacency instance for `cospectralPairLeft`. -/
instance instDecidableRelCospectralPairLeftAdj : DecidableRel cospectralPairLeft.Adj := fun u v ↦
  inferInstanceAs (Decidable (cospectralLeftBool u v = true))

/-- Decidable adjacency instance for `cospectralPairRight`. -/
instance instDecidableRelCospectralPairRightAdj : DecidableRel cospectralPairRight.Adj := fun u v ↦
  inferInstanceAs (Decidable (cospectralRightBool u v = true))

private lemma charmatrix_cospectralPairLeft_entry (i j : Fin 6) :
    (cospectralPairLeft.adjMatrix ℤ).charmatrix i j =
      if i = j then Polynomial.X
      else if cospectralLeftBool i j then (-1 : ℤ[X]) else 0 := by
  rcases eq_or_ne i j with rfl | hij
  · simp [Matrix.charmatrix_apply_eq, adjMatrix_apply]
  · rw [Matrix.charmatrix_apply_ne _ i j hij, adjMatrix_apply]
    by_cases hadj : cospectralPairLeft.Adj i j
    · have hb : cospectralLeftBool i j = true := hadj
      simp [hij, hadj, hb]
    · have hb : cospectralLeftBool i j = false := Bool.eq_false_iff.mpr hadj
      simp [hij, hadj, hb]

private lemma charmatrix_cospectralPairRight_entry (i j : Fin 6) :
    (cospectralPairRight.adjMatrix ℤ).charmatrix i j =
      if i = j then Polynomial.X
      else if cospectralRightBool i j then (-1 : ℤ[X]) else 0 := by
  rcases eq_or_ne i j with rfl | hij
  · simp [Matrix.charmatrix_apply_eq, adjMatrix_apply]
  · rw [Matrix.charmatrix_apply_ne _ i j hij, adjMatrix_apply]
    by_cases hadj : cospectralPairRight.Adj i j
    · have hb : cospectralRightBool i j = true := hadj
      simp [hij, hadj, hb]
    · have hb : cospectralRightBool i j = false := Bool.eq_false_iff.mpr hadj
      simp [hij, hadj, hb]

private lemma det_fin_five {R : Type*} [CommRing R] (A : Matrix (Fin 5) (Fin 5) R) :
    A.det = ∑ j : Fin 5, (-1 : R) ^ (j : ℕ) * A 0 j * (A.submatrix Fin.succ j.succAbove).det :=
  Matrix.det_succ_row_zero A

private lemma det_fin_four {R : Type*} [CommRing R] (A : Matrix (Fin 4) (Fin 4) R) :
    A.det = ∑ j : Fin 4, (-1 : R) ^ (j : ℕ) * A 0 j * (A.submatrix Fin.succ j.succAbove).det :=
  Matrix.det_succ_row_zero A

/-- Exact characteristic polynomial of `cospectralPairLeft` over `ℤ`:
`X^6 - 7X^4 - 4X^3 + 7X^2 + 4X - 1`. -/
theorem charpoly_cospectralPairLeft :
    (cospectralPairLeft.adjMatrix ℤ).charpoly =
      Polynomial.X ^ 6 - 7 * Polynomial.X ^ 4 - 4 * Polynomial.X ^ 3 +
        7 * Polynomial.X ^ 2 + 4 * Polynomial.X - 1 := by
  rw [Matrix.charpoly, Matrix.det_succ_row_zero, Fin.sum_univ_six]
  simp (config := { decide := true }) only [charmatrix_cospectralPairLeft_entry, ↓reduceIte,
    mul_zero, zero_mul, add_zero]
  simp (config := { decide := true }) only [det_fin_five, Fin.sum_univ_five,
    Matrix.submatrix_apply, charmatrix_cospectralPairLeft_entry, ↓reduceIte,
    mul_zero, zero_mul, add_zero]
  simp (config := { decide := true }) only [det_fin_four, Fin.sum_univ_four,
    Matrix.submatrix_apply, charmatrix_cospectralPairLeft_entry, ↓reduceIte]
  simp (config := { decide := true }) only [Matrix.det_fin_three,
    Matrix.submatrix_apply, charmatrix_cospectralPairLeft_entry, ↓reduceIte]
  simp only [Fin.coe_ofNat_eq_mod]
  norm_num
  ring

/-- Exact characteristic polynomial of `cospectralPairRight` over `ℤ`:
`X^6 - 7X^4 - 4X^3 + 7X^2 + 4X - 1`. -/
theorem charpoly_cospectralPairRight :
    (cospectralPairRight.adjMatrix ℤ).charpoly =
      Polynomial.X ^ 6 - 7 * Polynomial.X ^ 4 - 4 * Polynomial.X ^ 3 +
        7 * Polynomial.X ^ 2 + 4 * Polynomial.X - 1 := by
  rw [Matrix.charpoly, Matrix.det_succ_row_zero, Fin.sum_univ_six]
  simp (config := { decide := true }) only [charmatrix_cospectralPairRight_entry, ↓reduceIte,
    mul_zero, zero_mul, add_zero]
  simp (config := { decide := true }) only [det_fin_five, Fin.sum_univ_five,
    Matrix.submatrix_apply, charmatrix_cospectralPairRight_entry, ↓reduceIte,
    mul_zero, zero_mul, add_zero]
  simp (config := { decide := true }) only [det_fin_four, Fin.sum_univ_four,
    Matrix.submatrix_apply, charmatrix_cospectralPairRight_entry, ↓reduceIte,
    mul_zero, zero_mul, add_zero]
  simp (config := { decide := true }) only [Matrix.det_fin_three,
    Matrix.submatrix_apply, charmatrix_cospectralPairRight_entry, ↓reduceIte]
  simp only [Fin.coe_ofNat_eq_mod]
  norm_num
  ring

/-- `cospectralPairLeft` and `cospectralPairRight` are cospectral. -/
theorem areCospectral_cospectralPair : cospectralPairLeft.AreCospectral cospectralPairRight := by
  rw [areCospectral_iff_charpoly_int, charpoly_cospectralPairLeft, charpoly_cospectralPairRight]

/-- `cospectralPairLeft` and `cospectralPairRight` are non-isomorphic (`v₃ = 2` has degree `5` in
`cospectralPairLeft`, whereas every vertex of `cospectralPairRight` has degree at most `3`). -/
theorem isEmpty_iso_cospectralPair : IsEmpty (cospectralPairLeft ≃g cospectralPairRight) := by
  refine ⟨fun e ↦ ?_⟩
  have hdeg : cospectralPairRight.degree (e 2) = cospectralPairLeft.degree 2 := e.degree_eq 2
  have h5 : cospectralPairLeft.degree 2 = 5 := by decide
  rw [h5] at hdeg
  have hle3 : cospectralPairRight.degree (e 2) ≤ 3 := by
    generalize e 2 = v
    fin_cases v <;> decide
  omega

/-- `(v₃, v₁)` (`![2, 0]`) is an optimal round-by-round burning sequence of length `2` in
`cospectralPairLeft` with redundant last source. -/
theorem isRoundBurningSeq_cospectralPairLeft :
    cospectralPairLeft.IsRoundBurningSeq 2 ![2, 0] ∧
      IsRedundantSource cospectralPairLeft ![2, 0] (Fin.last 1) := by
  have hadj2 : ∀ y : Fin 6, y ≠ 2 → cospectralPairLeft.Adj 2 y := by decide
  have hcov : ∀ y : Fin 6, ∃ j : Fin 1,
      cospectralPairLeft.edist (![2, 0] j.castSucc) y ≤ (1 - j.val : ℕ) := by
    intro y
    refine ⟨0, ?_⟩
    by_cases hy : y = 2
    · subst hy; simp
    · simpa using (edist_eq_one_iff_adj.mpr (hadj2 y hy)).le
  have hburn : cospectralPairLeft.IsBurningSeq 2 ![2, 0] := by
    rw [isBurningSeq_succ_iff]
    intro y
    obtain ⟨j, hj⟩ := hcov y
    exact ⟨j.castSucc, hj⟩
  have hround : cospectralPairLeft.IsRoundBurningSeq 2 ![2, 0] := by
    rw [isRoundBurningSeq_iff_edist_and_isBurningSeq]
    refine ⟨fun i j ↦ ?_, hburn⟩
    fin_cases i <;> fin_cases j
    · simp
    · simpa using (edist_eq_one_iff_adj.mpr (by decide : cospectralPairLeft.Adj 2 0)).ge
    · simpa using (edist_eq_one_iff_adj.mpr (by decide : cospectralPairLeft.Adj 0 2)).ge
    · simp
  exact ⟨hround, (isRedundantSource_last_iff_init_covers hround).mpr hcov⟩

/-- The burning number of `cospectralPairLeft` is `2`. -/
theorem burningNumber_cospectralPairLeft : cospectralPairLeft.burningNumber = 2 :=
  le_antisymm
    (cospectralPairLeft.burningNumber_le_of_isBurningSeq
      isRoundBurningSeq_cospectralPairLeft.1.isBurningSeq)
    cospectralPairLeft.two_le_burningNumber

private lemma adj_cospectralPairRight_0_1 : cospectralPairRight.Adj 0 1 := by decide
private lemma adj_cospectralPairRight_1_2 : cospectralPairRight.Adj 1 2 := by decide
private lemma adj_cospectralPairRight_2_3 : cospectralPairRight.Adj 2 3 := by decide
private lemma adj_cospectralPairRight_2_4 : cospectralPairRight.Adj 2 4 := by decide
private lemma adj_cospectralPairRight_4_5 : cospectralPairRight.Adj 4 5 := by decide

private lemma edist_2_0_cospectralPairRight : cospectralPairRight.edist 2 0 = 2 := by
  refine le_antisymm ?_ ?_
  · exact (Walk.cons adj_cospectralPairRight_1_2.symm
      (Walk.cons adj_cospectralPairRight_0_1.symm .nil)).edist_le
  · rw [edist_eq_sInf]
    refine le_sInf ?_
    rintro _ ⟨w, rfl⟩
    cases w with
    | @cons a b c hab w' =>
      cases w' with
      | nil => exact absurd hab (by decide)
      | @cons _ d _ hbd w'' =>
        change ((2 : ℕ) : ℕ∞) ≤ ((w''.length + 1 + 1 : ℕ) : ℕ∞)
        exact Nat.cast_le.mpr (by omega)

private lemma edist_2_5_cospectralPairRight : cospectralPairRight.edist 2 5 = 2 := by
  refine le_antisymm ?_ ?_
  · exact (Walk.cons adj_cospectralPairRight_2_4
      (Walk.cons adj_cospectralPairRight_4_5 .nil)).edist_le
  · rw [edist_eq_sInf]
    refine le_sInf ?_
    rintro _ ⟨w, rfl⟩
    cases w with
    | @cons a b c hab w' =>
      cases w' with
      | nil => exact absurd hab (by decide)
      | @cons _ d _ hbd w'' =>
        change ((2 : ℕ) : ℕ∞) ≤ ((w''.length + 1 + 1 : ℕ) : ℕ∞)
        exact Nat.cast_le.mpr (by omega)

private lemma edist_0_5_cospectralPairRight : (3 : ℕ∞) ≤ cospectralPairRight.edist 0 5 := by
  rw [edist_eq_sInf]
  refine le_sInf ?_
  rintro _ ⟨w, rfl⟩
  cases w with
  | @cons _ b _ h0b w₁ =>
    have hb1 : b = 1 := by
      fin_cases b <;> first | rfl | exact absurd h0b (by decide)
    subst hb1
    cases w₁ with
    | @cons _ c _ h1c w₂ =>
      cases w₂ with
      | nil => exact absurd h1c (by decide)
      | @cons _ d _ hcd w₃ =>
        cases w₃ with
        | nil =>
          have h1c_cases : c = 0 ∨ c = 2 ∨ c = 3 := by
            fin_cases c <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) |
              exact Or.inr (Or.inr rfl) | exact absurd h1c (by decide)
          rcases h1c_cases with rfl | rfl | rfl <;> exact absurd hcd (by decide)
        | cons _ _ =>
          change ((3 : ℕ) : ℕ∞) ≤ _
          simp only [Walk.length_cons]
          exact Nat.cast_le.mpr (by omega)

/-- `(v₃, v₁, v₆)` (`![2, 0, 5]`) is an optimal round-by-round burning sequence of length `3` in
`cospectralPairRight` with redundant last source. -/
theorem isRoundBurningSeq_cospectralPairRight :
    cospectralPairRight.IsRoundBurningSeq 3 ![2, 0, 5] ∧
      IsRedundantSource cospectralPairRight ![2, 0, 5] (Fin.last 2) := by
  have hcov : ∀ y : Fin 6, ∃ j : Fin 2,
      cospectralPairRight.edist (![2, 0, 5] j.castSucc) y ≤ (2 - j.val : ℕ) := by
    intro y
    fin_cases y
    · exact ⟨1, by simp⟩
    · exact ⟨0, (edist_eq_one_iff_adj.mpr adj_cospectralPairRight_1_2.symm).le.trans (by decide)⟩
    · exact ⟨0, by simp⟩
    · exact ⟨0, (edist_eq_one_iff_adj.mpr adj_cospectralPairRight_2_3).le.trans (by decide)⟩
    · exact ⟨0, (edist_eq_one_iff_adj.mpr adj_cospectralPairRight_2_4).le.trans (by decide)⟩
    · exact ⟨0, edist_2_5_cospectralPairRight.le⟩
  have hburn : cospectralPairRight.IsBurningSeq 3 ![2, 0, 5] := by
    rw [isBurningSeq_succ_iff]
    intro y
    obtain ⟨j, hj⟩ := hcov y
    exact ⟨j.castSucc, hj⟩
  have hround : cospectralPairRight.IsRoundBurningSeq 3 ![2, 0, 5] := by
    rw [isRoundBurningSeq_iff_edist_and_isBurningSeq]
    refine ⟨fun i j ↦ ?_, hburn⟩
    fin_cases i <;> fin_cases j
    · simp
    · simp [edist_2_0_cospectralPairRight]
    · simp [edist_2_5_cospectralPairRight]
    · rw [SimpleGraph.edist_comm]; simp [edist_2_0_cospectralPairRight]
    · simp
    · exact le_trans (by decide) edist_0_5_cospectralPairRight
    · rw [SimpleGraph.edist_comm]; simp [edist_2_5_cospectralPairRight]
    · rw [SimpleGraph.edist_comm]; exact le_trans (by decide) edist_0_5_cospectralPairRight
    · simp
  exact ⟨hround, (isRedundantSource_last_iff_init_covers hround).mpr hcov⟩

private lemma card_closedBallFinset_cospectralPairRight_one (x : Fin 6) :
    (cospectralPairRight.closedBallFinset x 1).card ≤ 4 := by
  rw [closedBallFinset_one_eq_insert_neighborFinset]
  refine (Finset.card_insert_le _ _).trans ?_
  fin_cases x <;> decide

/-- The burning number of `cospectralPairRight` is `3`. -/
theorem burningNumber_cospectralPairRight : cospectralPairRight.burningNumber = 3 := by
  refine le_antisymm
    (cospectralPairRight.burningNumber_le_of_isBurningSeq
      isRoundBurningSeq_cospectralPairRight.1.isBurningSeq) ?_
  by_contra! hlt
  have hle2 : cospectralPairRight.burningNumber ≤ 2 := Nat.lt_succ_iff.mp hlt
  obtain ⟨y, hy⟩ := cospectralPairRight.exists_isBurningSeq_burningNumber
  obtain ⟨x, hx⟩ := hy.exists_of_le hle2
  have hcard := cospectralPairRight.card_burnedFinset_succ_le_sum 1 x
  have huniv : cospectralPairRight.burnedFinset (1 + 1) x = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr fun v ↦ by
      rw [mem_burnedFinset]
      exact isBurningSeq_iff.mp hx v
  rw [huniv, Finset.card_univ, Fintype.card_fin] at hcard
  have h0 : (cospectralPairRight.closedBallFinset (x 0) (1 - (0 : Fin 2).val)).card ≤ 4 :=
    card_closedBallFinset_cospectralPairRight_one (x 0)
  have h1 : (cospectralPairRight.closedBallFinset (x 1) (1 - (1 : Fin 2).val)).card = 1 := by
    simp [closedBallFinset_zero]
  rw [Fin.sum_univ_two] at hcard
  omega

end CospectralExample

/-! ### 5. Infinite Family of Cospectral Pairs -/

section InfiniteCospectralFamily

/-- Given cospectral graphs `G` and `H` with `G.burningNumber ≠ H.burningNumber` whose optimal
round-by-round burning sequences each have a redundant last source, `G ⊠ completeGraph (Fin n)`
and `H ⊠ completeGraph (Fin n)` are cospectral graphs with different burning numbers for every
`1 ≤ n`. -/
theorem areCospectral_strongProd_completeGraph_ne_burningNumber {V W : Type*} [Fintype V]
    [DecidableEq V] [Fintype W] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hcos : G.AreCospectral H) (hne : G.burningNumber ≠ H.burningNumber)
    (hGred : ∃ (b : ℕ) (x : Fin (b + 1) → V),
      b + 1 = G.burningNumber ∧ G.IsRoundBurningSeq (b + 1) x ∧ IsRedundantSource G x (Fin.last b))
    (hHred : ∃ (b : ℕ) (x : Fin (b + 1) → W),
      b + 1 = H.burningNumber ∧ H.IsRoundBurningSeq (b + 1) x ∧ IsRedundantSource H x (Fin.last b))
    {n : ℕ} (hn : 1 ≤ n) :
    (G ⊠ completeGraph (Fin n)).AreCospectral (H ⊠ completeGraph (Fin n)) ∧
      (G ⊠ completeGraph (Fin n)).burningNumber ≠
        (H ⊠ completeGraph (Fin n)).burningNumber := by
  refine ⟨hcos.strongProd_left, ?_⟩
  rw [burningNumber_strongProd_completeGraph_fin_eq hn hGred,
    burningNumber_strongProd_completeGraph_fin_eq hn hHred]
  exact hne

private lemma degree_strongProd_le {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] (G : SimpleGraph V) (K : SimpleGraph W) [DecidableRel G.Adj]
    [DecidableRel K.Adj] (p : V × W) :
    (G ⊠ K).degree p ≤ (G.degree p.1 + 1) * Fintype.card W - 1 := by
  have hsub : (G ⊠ K).neighborFinset p ⊆
      (insert p.1 (G.neighborFinset p.1) ×ˢ (Finset.univ : Finset W)).erase p := by
    intro q hq
    rw [mem_neighborFinset] at hq
    simp only [Finset.mem_erase, Finset.mem_product, Finset.mem_insert, mem_neighborFinset,
      Finset.mem_univ, and_true]
    refine ⟨hq.ne', ?_⟩
    rcases (strongProd_adj.mp hq).2.1 with hfst | hadj
    · exact Or.inl hfst.symm
    · exact Or.inr hadj
  have hcard := Finset.card_le_card hsub
  have hp_mem : p ∈ insert p.1 (G.neighborFinset p.1) ×ˢ (Finset.univ : Finset W) :=
    Finset.mem_product.mpr ⟨Finset.mem_insert_self _ _, Finset.mem_univ _⟩
  rw [Finset.card_erase_of_mem hp_mem, Finset.card_product, Finset.card_univ,
    Finset.card_insert_of_notMem (G.notMem_neighborFinset_self p.1)] at hcard
  exact hcard

private lemma degree_strongProd_top_two_zero_cospectralPairLeft {n : ℕ} (hn : 1 ≤ n) :
    (cospectralPairLeft ⊠ completeGraph (Fin n)).degree (2, ⟨0, hn⟩) = 6 * n - 1 := by
  have hset : (cospectralPairLeft ⊠ completeGraph (Fin n)).neighborFinset (2, ⟨0, hn⟩) =
      Finset.univ.erase (2, ⟨0, hn⟩) := by
    ext ⟨u, j⟩
    simp only [mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true, strongProd_adj,
      Prod.ext_iff, ne_eq, completeGraph_eq_top, top_adj]
    constructor
    · intro ⟨hne, _⟩ h; exact hne ⟨h.1.symm, h.2.symm⟩
    · intro hne
      refine ⟨fun h ↦ hne ⟨h.1.symm, h.2.symm⟩, ?_, ?_⟩
      · by_cases hu : u = 2
        · exact Or.inl hu.symm
        · exact Or.inr (by fin_cases u <;> first | exact (hu rfl).elim | decide)
      · by_cases hj : j = ⟨0, hn⟩
        · exact Or.inl hj.symm
        · exact Or.inr (Ne.symm hj)
  rw [SimpleGraph.degree, hset, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- Infinitely many pairs `(G₀ ⊠ K_n, H₀ ⊠ K_n)` (`n ≥ 1`) of pairwise non-isomorphic cospectral
graphs with different burning numbers: `G_n = cospectralPairLeft ⊠ completeGraph (Fin n)` and
`H_n = cospectralPairRight ⊠ completeGraph (Fin n)` are cospectral, non-isomorphic (since `G_n`
has vertex `(2, 0)` of degree `6n - 1` while `H_n` has maximum degree at most `4n - 1`), pairwise
non-isomorphic across distinct `n` by order `6n`, and satisfy `b(G_n) = 2 ≠ 3 = b(H_n)`. -/
theorem exists_infinite_cospectral_nonIso_ne_burningNumber :
    ∃ (V : ℕ → Type) (_ : ∀ n, Fintype (V n)) (_ : ∀ n, DecidableEq (V n))
      (G H : ∀ n, SimpleGraph (V n)) (_ : ∀ n, DecidableRel (G n).Adj)
      (_ : ∀ n, DecidableRel (H n).Adj),
      (∀ n, 1 ≤ n →
        (G n).AreCospectral (H n) ∧ IsEmpty ((G n) ≃g (H n)) ∧
          (G n).burningNumber = 2 ∧ (H n).burningNumber = 3) ∧
      (∀ {m n}, 1 ≤ m → 1 ≤ n → m ≠ n → IsEmpty ((G m) ≃g (G n)) ∧ IsEmpty ((H m) ≃g (H n))) := by
  let V : ℕ → Type := fun n ↦ Fin 6 × Fin n
  let G : ∀ n, SimpleGraph (V n) := fun n ↦ cospectralPairLeft ⊠ completeGraph (Fin n)
  let H : ∀ n, SimpleGraph (V n) := fun n ↦ cospectralPairRight ⊠ completeGraph (Fin n)
  refine ⟨V, inferInstance, inferInstance, G, H, inferInstance, inferInstance, ?_, ?_⟩
  · intro n hn
    have hcos : (G n).AreCospectral (H n) := areCospectral_cospectralPair.strongProd_left
    have hGred : ∃ (b : ℕ) (x : Fin (b + 1) → Fin 6),
        b + 1 = cospectralPairLeft.burningNumber ∧ cospectralPairLeft.IsRoundBurningSeq (b + 1) x ∧
          IsRedundantSource cospectralPairLeft x (Fin.last b) :=
      ⟨1, ![2, 0], burningNumber_cospectralPairLeft.symm, isRoundBurningSeq_cospectralPairLeft.1,
        isRoundBurningSeq_cospectralPairLeft.2⟩
    have hHred : ∃ (b : ℕ) (x : Fin (b + 1) → Fin 6),
        b + 1 = cospectralPairRight.burningNumber ∧
          cospectralPairRight.IsRoundBurningSeq (b + 1) x ∧
          IsRedundantSource cospectralPairRight x (Fin.last b) :=
      ⟨2, ![2, 0, 5], burningNumber_cospectralPairRight.symm,
        isRoundBurningSeq_cospectralPairRight.1, isRoundBurningSeq_cospectralPairRight.2⟩
    have hbG : (G n).burningNumber = 2 := by
      rw [show G n = cospectralPairLeft ⊠ completeGraph (Fin n) from rfl,
        burningNumber_strongProd_completeGraph_fin_eq hn hGred, burningNumber_cospectralPairLeft]
    have hbH : (H n).burningNumber = 3 := by
      rw [show H n = cospectralPairRight ⊠ completeGraph (Fin n) from rfl,
        burningNumber_strongProd_completeGraph_fin_eq hn hHred, burningNumber_cospectralPairRight]
    have hnotIso : IsEmpty ((G n) ≃g (H n)) := by
      refine ⟨fun e ↦ ?_⟩
      have hdeg := e.degree_eq (2, ⟨0, hn⟩)
      have hGdeg : (G n).degree (2, ⟨0, hn⟩) = 6 * n - 1 :=
        degree_strongProd_top_two_zero_cospectralPairLeft hn
      have hHdeg : (H n).degree (e (2, ⟨0, hn⟩)) ≤ 4 * n - 1 := by
        have h1 := degree_strongProd_le cospectralPairRight (completeGraph (Fin n)) (e (2, ⟨0, hn⟩))
        have hdeg_le3 : cospectralPairRight.degree (e (2, ⟨0, hn⟩)).1 ≤ 3 := by
          generalize (e (2, ⟨0, hn⟩)).1 = v
          fin_cases v <;> decide
        calc
          (H n).degree (e (2, ⟨0, hn⟩))
              ≤ (cospectralPairRight.degree (e (2, ⟨0, hn⟩)).1 + 1) * n - 1 := by
                simpa [H, Fintype.card_fin] using h1
          _ ≤ (3 + 1) * n - 1 := Nat.sub_le_sub_right (Nat.mul_le_mul_right n (by omega)) 1
          _ = 4 * n - 1 := by ring
      omega
    exact ⟨hcos, hnotIso, hbG, hbH⟩
  · intro m n _ _ hmn
    refine ⟨⟨fun e ↦ ?_⟩, ⟨fun e ↦ ?_⟩⟩
    · have hcard := Fintype.card_congr e.toEquiv
      simp only [V, Fintype.card_prod, Fintype.card_fin] at hcard
      exact hmn (Nat.mul_left_cancel (by decide : 0 < 6) hcard)
    · have hcard := Fintype.card_congr e.toEquiv
      simp only [V, Fintype.card_prod, Fintype.card_fin] at hcard
      exact hmn (Nat.mul_left_cancel (by decide : 0 < 6) hcard)

end InfiniteCospectralFamily

end Papers.arxiv_2602_13149

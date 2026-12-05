module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarojini Mohapatra, Hiranmoy Pal,
   "Fractional revival in complementary prisms of graphs", arXiv:2609.12725,
   https://arxiv.org/abs/2609.12725v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_12725.PrismRevival
public import Papers.arxiv_2609_12725.Periodicity
public import Papers.arxiv_2609_12725.CompletePrismPST

import Mathlib.NumberTheory.Real.Irrational

/-!
# Pair Perfect State Transfer in Complete Bipartite Complementary Prisms

First half of Section 4.2 (`\label{6s4}`, lines 664–710) of Mohapatra and Pal (*Fractional revival
in complementary prisms of graphs*, `arXiv:2609.12725`): pair PST characterizations for the
complementary prism `(completeBipartiteGraph (Fin m) (Fin n)).complementaryPrism` relative to `A`,
`L`, and `Q`. Plus PST results (lines 711–757) are formalized in `CompleteBipartitePrismPlusPST`.

## Main declarations

- **Theorem `\label{6t10}`**: `completeBipartite_complementaryPrism_pair_samePart_pst_lap_iff`,
  `completeBipartite_complementaryPrism_pair_samePart_pst_signless_iff`,
  `completeBipartite_complementaryPrism_pair_samePart_not_pst_adj` (and `_inr` counterparts).
- **Theorem L700**: `completeBipartite_complementaryPrism_hasPairPST_lap_iff`.

## Source correspondence

Corresponds to Section 4.2 (lines 664–710) of `ComplementaryPrism2026.tex` (`arXiv:2609.12725`).

## Formalization Notes

None (in Theorem L700 we use strong cospectrality and non-squareness of `k ^ 4 + 64` when
`m = 2` or `n = 2`, bypassing the paper's proof remark at L707 which asserts non-periodicity
of cross-part pair states even in periodic cases such as `(m, n) = (6, 5)`).
-/

public section

open scoped Matrix

namespace Papers.arxiv_2609_12725

/-! ### 1. Combinatorial, Spectral, and Irrationality Helpers -/

section Helpers

private lemma completeBipartiteGraph_degree_inl (m n : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin m) (Fin n)).Adj] (a : Fin m) :
    (completeBipartiteGraph (Fin m) (Fin n)).degree (.inl a) = n := by
  have h : (completeBipartiteGraph (Fin m) (Fin n)).neighborFinset (.inl a) =
      Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by ext (x | y) <;> simp
  rw [← SimpleGraph.card_neighborFinset_eq_degree, h, Finset.card_map, Finset.card_fin]

private lemma completeBipartiteGraph_degree_inr (m n : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin m) (Fin n)).Adj] (b : Fin n) :
    (completeBipartiteGraph (Fin m) (Fin n)).degree (.inr b) = m := by
  have h : (completeBipartiteGraph (Fin m) (Fin n)).neighborFinset (.inr b) =
      Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by ext (x | y) <;> simp
  rw [← SimpleGraph.card_neighborFinset_eq_degree, h, Finset.card_map, Finset.card_fin]

private lemma completeBipartiteGraph_symm_isRegular (n : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin n) (Fin n)).Adj] :
    (completeBipartiteGraph (Fin n) (Fin n)).IsRegularOfDegree n := by
  rintro (a | b)
  · exact completeBipartiteGraph_degree_inl n n a
  · exact completeBipartiteGraph_degree_inr n n b

private lemma completeBipartiteGraph_adjMatrix_mulVec_inl {m n : ℕ}
    [DecidableRel (completeBipartiteGraph (Fin m) (Fin n)).Adj]
    (u : Fin m ⊕ Fin n → ℝ) (a : Fin m) :
    ((completeBipartiteGraph (Fin m) (Fin n)).adjMatrix ℝ *ᵥ u) (.inl a) =
      ∑ b : Fin n, u (.inr b) := by
  have h : (completeBipartiteGraph (Fin m) (Fin n)).neighborFinset (.inl a) =
      Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by ext (x | y) <;> simp
  simp [SimpleGraph.adjMatrix_mulVec_apply, h]

private lemma completeBipartiteGraph_adjMatrix_mulVec_inr {m n : ℕ}
    [DecidableRel (completeBipartiteGraph (Fin m) (Fin n)).Adj]
    (u : Fin m ⊕ Fin n → ℝ) (b : Fin n) :
    ((completeBipartiteGraph (Fin m) (Fin n)).adjMatrix ℝ *ᵥ u) (.inr b) =
      ∑ a : Fin m, u (.inl a) := by
  have h : (completeBipartiteGraph (Fin m) (Fin n)).neighborFinset (.inr b) =
      Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by ext (x | y) <;> simp
  simp [SimpleGraph.adjMatrix_mulVec_apply, h]

private lemma completeBipartiteGraph_lapMatrix_mulVec_inl {m n : ℕ}
    [DecidableRel (completeBipartiteGraph (Fin m) (Fin n)).Adj]
    (u : Fin m ⊕ Fin n → ℝ) (a : Fin m) :
    ((completeBipartiteGraph (Fin m) (Fin n)).lapMatrix ℝ *ᵥ u) (.inl a) =
      (n : ℝ) * u (.inl a) - ∑ b : Fin n, u (.inr b) := by
  rw [SimpleGraph.lapMatrix, Matrix.sub_mulVec, Pi.sub_apply,
    completeBipartiteGraph_adjMatrix_mulVec_inl]
  simp [SimpleGraph.degMatrix, Matrix.mulVec_diagonal, completeBipartiteGraph_degree_inl]

private lemma completeBipartiteGraph_lapMatrix_mulVec_inr {m n : ℕ}
    [DecidableRel (completeBipartiteGraph (Fin m) (Fin n)).Adj]
    (u : Fin m ⊕ Fin n → ℝ) (b : Fin n) :
    ((completeBipartiteGraph (Fin m) (Fin n)).lapMatrix ℝ *ᵥ u) (.inr b) =
      (m : ℝ) * u (.inr b) - ∑ a : Fin m, u (.inl a) := by
  rw [SimpleGraph.lapMatrix, Matrix.sub_mulVec, Pi.sub_apply,
    completeBipartiteGraph_adjMatrix_mulVec_inr]
  simp [SimpleGraph.degMatrix, Matrix.mulVec_diagonal, completeBipartiteGraph_degree_inr]

private lemma spectrumFinset_mem_of_eigenvector {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : M.IsHermitian) {v : V → ℝ} {θ : ℝ}
    (hv0 : v ≠ 0) (hv : M *ᵥ v = θ • v) : θ ∈ hM.spectrumFinset := by
  refine hM.activeEigenvalues_subset_spectrumFinset (WithLp.toLp 2 v)
    ((mem_activeEigenvalues_iff_exists_eigenvector hM v θ).mpr
      ⟨v, hv, fun h ↦ hv0 (funext fun x ↦ ?_)⟩)
  have hle := Finset.single_le_sum (f := fun y : V ↦ v y ^ 2) (fun _ _ ↦ sq_nonneg _)
    (Finset.mem_univ x)
  have hsum : ∑ y : V, v y ^ 2 = 0 := by simpa [dotProduct, sq] using h
  rw [hsum] at hle; exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))

private lemma hasRealPST_symm {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : M.IsHermitian) {u v : V → ℝ} (h : HasRealPST M u v) :
    HasRealPST M v u := by
  obtain ⟨τ, hτ⟩ := (hasRealPST_def M u v).mp h
  exact (hasRealPST_def M v u).mpr ⟨τ, hτ.symm hM⟩

private lemma hasRealPST_swap_pairState_left {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} {a b : V} {v : V → ℝ} (h : HasRealPST M (pairState a b) v) :
    HasRealPST M (pairState b a) v := by
  obtain ⟨τ, hτ⟩ := (hasRealPST_def M (pairState a b) v).mp h
  obtain ⟨hu, hv, hli, hτp, γ, hγ, hwalk⟩ := (hasRealPSTAt_def M (pairState a b) v τ).mp hτ
  have hneg : pairState b a = -pairState a b := by ext x; simp [pairState_apply]; ring
  have hne := (linearIndependent_pair_iff_ne_pm hu hv).mp hli
  have hu' : IsRealPureState (-pairState a b) := by simpa [isRealPureState_def] using hu
  rw [hneg]
  refine (hasRealPST_def M _ v).mpr ⟨τ, (hasRealPSTAt_def _ _ _ τ).mpr
    ⟨hu', hv, (linearIndependent_pair_iff_ne_pm hu' hv).mpr
      ⟨fun h1 ↦ hne.2 (by rw [← neg_neg (pairState a b), h1]), fun h2 ↦ hne.1 (by simpa using h2)⟩,
      hτp, -γ, by simpa using hγ, by
        rw [show Complex.ofReal ∘ (-pairState a b) = -(Complex.ofReal ∘ pairState a b) from
          funext fun x ↦ by simp, Matrix.mulVec_neg, hwalk, neg_smul]⟩⟩

private lemma hasRealPST_swap_pairState_right {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} {u : V → ℝ} {a b : V} (h : HasRealPST M u (pairState a b)) :
    HasRealPST M u (pairState b a) := by
  obtain ⟨τ, hτ⟩ := (hasRealPST_def M u (pairState a b)).mp h
  obtain ⟨hu, hv, hli, hτp, γ, hγ, hwalk⟩ := (hasRealPSTAt_def M u (pairState a b) τ).mp hτ
  have hneg : pairState b a = -pairState a b := by ext x; simp [pairState_apply]; ring
  have hne := (linearIndependent_pair_iff_ne_pm hu hv).mp hli
  have hv' : IsRealPureState (-pairState a b) := by simpa [isRealPureState_def] using hv
  rw [hneg]
  refine (hasRealPST_def M u _).mpr ⟨τ, (hasRealPSTAt_def _ _ _ τ).mpr
    ⟨hu, hv', (linearIndependent_pair_iff_ne_pm hu hv').mpr
      ⟨fun h1 ↦ hne.2 h1, fun h2 ↦ hne.1 (by simpa using h2)⟩,
      hτp, -γ, by simpa using hγ, by
        rw [hwalk, show Complex.ofReal ∘ (-pairState a b) = -(Complex.ofReal ∘ pairState a b) from
          funext fun x ↦ by simp, neg_smul, smul_neg, neg_neg]⟩⟩

private lemma ne_pairs_of_hasRealPST_pairState {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} {a b c d : V} (hab : a ≠ b)
    (h : HasRealPST M (pairState a b) (pairState c d)) :
    ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c)) := by
  obtain ⟨τ, hτ⟩ := (hasRealPST_def _ _ _).mp h
  obtain ⟨hu, hv, hli, _⟩ := (hasRealPSTAt_def _ _ _ τ).mp hτ
  have hne := (linearIndependent_pair_iff_ne_pm hu hv).mp hli
  exact fun heq ↦ (pairState_eq_pm_pairState_iff hab).mpr heq |>.elim hne.1 hne.2

private lemma ne_pairs_of_hasRealPST_plusState {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} {a b c d : V} (hab : a ≠ b)
    (h : HasRealPST M (plusState a b) (plusState c d)) :
    ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c)) := by
  obtain ⟨τ, hτ⟩ := (hasRealPST_def _ _ _).mp h
  obtain ⟨hu, hv, hli, _⟩ := (hasRealPSTAt_def _ _ _ τ).mp hτ
  have hne := (linearIndependent_pair_iff_ne_pm hu hv).mp hli
  exact fun heq ↦ (plusState_eq_pm_plusState_iff hab).mpr heq |>.elim hne.1 hne.2

private lemma exists_third_fin {n : ℕ} (hn : 3 ≤ n) (x y : Fin n) :
    ∃ z : Fin n, z ≠ x ∧ z ≠ y := by
  obtain ⟨z, _, hz⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.subset_univ ({x, y} : Finset (Fin n)), fun heq ↦ by
      have hc := congrArg Finset.card heq
      have hle : ({x, y} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
      rw [Finset.card_fin] at hc; omega⟩)
  exact ⟨z, fun h ↦ hz (by simp [h]), fun h ↦ hz (by simp [h])⟩

private lemma not_isSquare_sq_add_four {d : ℕ} (hd : 1 ≤ d) : ¬ IsSquare (d ^ 2 + 4) := by
  rintro ⟨r, hr⟩
  have hsq : d ^ 2 + 4 = r ^ 2 := by simpa [sq] using hr
  have hdr : d < r := by nlinarith
  by_cases hd3 : 3 ≤ d
  · have hrd : r < d + 1 := by nlinarith
    omega
  · have hr3 : r < 3 := by nlinarith
    interval_cases d <;> interval_cases r
    omega

private lemma irrational_sqrt_sq_add_four {d : ℕ} (hd : 1 ≤ d) :
    Irrational (Real.sqrt ((d : ℝ) ^ 2 + 4)) := by
  simpa using irrational_sqrt_natCast_iff.mpr (not_isSquare_sq_add_four hd)

private lemma not_isSquare_pow_four_add_64 {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≠ 2) :
    ¬ IsSquare (k ^ 4 + 64) := by
  rintro ⟨r, hr⟩
  have hsq : k ^ 4 + 64 = r ^ 2 := by simpa [sq] using hr
  have hkr : k ^ 2 < r := by nlinarith
  by_cases hk6 : 6 ≤ k
  · have hrk : r < k ^ 2 + 1 := by nlinarith
    omega
  · have hr27 : r < 27 := by interval_cases k <;> nlinarith
    interval_cases k <;> interval_cases r <;> omega

private lemma not_isSquare_sq_add_one {d : ℕ} (hd : 1 ≤ d) : ¬ IsSquare (d ^ 2 + 1) := by
  rintro ⟨r, hr⟩
  have hsq : d ^ 2 + 1 = r ^ 2 := by simpa [sq] using hr
  have hdr : d < r := by nlinarith
  have hrd : r < d + 1 := by nlinarith
  omega

private lemma irrational_rat_div_sqrt_of_irrational {q : ℚ} (hq : q ≠ 0) {x : ℝ}
    (hx : Irrational x) : Irrational ((q : ℝ) / x) := by
  simpa [div_eq_mul_inv] using hx.inv.ratCast_mul hq

private lemma irrational_eq_pm_rat_div_int_false {c : ℝ} (hc : Irrational c)
    {p k : ℤ} (hp : p ≠ 0) {δ : ℝ} (hδ : δ = 1 ∨ δ = -1)
    (heq : (p : ℝ) = δ * (c * (k : ℝ))) : False := by
  have hk : k ≠ 0 := by
    rintro rfl
    simp only [Int.cast_zero, mul_zero] at heq
    exact hp (Int.cast_eq_zero.mp heq)
  have hkR : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
  rcases hδ with rfl | rfl
  · exact hc.ne_rat (p / k) (by push_cast; exact eq_div_of_mul_eq hkR (by linarith))
  · exact hc.ne_rat (-p / k) (by push_cast; exact eq_div_of_mul_eq hkR (by linarith))

private lemma not_isPeriodicReal_of_sum_ratio_irrational {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : M.IsHermitian) {u : V → ℝ} (hu : u ≠ 0) {μ₁ μ₂ ν₁ ν₂ ρ σ : ℝ}
    (hμ₁ : μ₁ ∈ hM.activeEigenvalues (WithLp.toLp 2 u))
    (hμ₂ : μ₂ ∈ hM.activeEigenvalues (WithLp.toLp 2 u))
    (hν₁ : ν₁ ∈ hM.activeEigenvalues (WithLp.toLp 2 u))
    (hν₂ : ν₂ ∈ hM.activeEigenvalues (WithLp.toLp 2 u))
    (hρ : ρ ∈ hM.activeEigenvalues (WithLp.toLp 2 u))
    (hσ : σ ∈ hM.activeEigenvalues (WithLp.toLp 2 u)) (hne : ρ ≠ σ)
    (hirr : Irrational (((μ₁ - μ₂) + (ν₁ - ν₂)) / (ρ - σ))) : ¬ IsPeriodicReal M u := by
  intro hper
  have hr := (isPeriodicReal_iff_ratio_condition hM hu).mp hper
  rw [ratioCondition_def] at hr
  obtain ⟨q₁, hq₁⟩ := hr μ₁ hμ₁ μ₂ hμ₂ ρ hρ σ hσ hne
  obtain ⟨q₂, hq₂⟩ := hr ν₁ hν₁ ν₂ hν₂ ρ hρ σ hσ hne
  exact hirr.ne_rat (q₁ + q₂) (by push_cast; rw [← hq₁, ← hq₂]; ring)

end Helpers

/-! ### 2. Same-Part Pair PST in `K_{m,n} \overline{K_{m,n}}` (Theorem `\label{6t10}`) -/

section Theorem6t10

/-- On `completeBipartiteGraph (Fin m) (Fin n)`, `pairState (.inl a) (.inl b)` (`a ≠ b`) is
orthogonal to `1` and an eigenvector of `A, L, Q` on `G` and `Gᶜ` with eigenvalues `(0, -1)`,
`(n, m)`, and `(n, m - 2)` respectively. -/
theorem completeBipartite_pairState_inl_eigenvalues (m n : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin m) (Fin n)).Adj] {a b : Fin m} (_hab : a ≠ b) :
    let G := completeBipartiteGraph (Fin m) (Fin n)
    let u := pairState (.inl a : Fin m ⊕ Fin n) (.inl b)
    u ⬝ᵥ (1 : Fin m ⊕ Fin n → ℝ) = 0 ∧
      (graphMatrix G .adj *ᵥ u = (0 : ℝ) • u ∧ graphMatrix Gᶜ .adj *ᵥ u = (-1 : ℝ) • u) ∧
      (graphMatrix G .lap *ᵥ u = (n : ℝ) • u ∧ graphMatrix Gᶜ .lap *ᵥ u = (m : ℝ) • u) ∧
      (graphMatrix G .signless *ᵥ u = (n : ℝ) • u ∧
        graphMatrix Gᶜ .signless *ᵥ u = ((m : ℝ) - 2) • u) := by
  intro G u
  have hu1 : u ⬝ᵥ (1 : Fin m ⊕ Fin n → ℝ) = 0 :=
    pairState_dotProduct_ones (V := Fin m ⊕ Fin n) (.inl a) (.inl b)
  have hadj : G.adjMatrix ℝ *ᵥ u = (0 : ℝ) • u := by
    ext (x | y)
    · rw [completeBipartiteGraph_adjMatrix_mulVec_inl]; simp [u, pairState_apply]
    · rw [completeBipartiteGraph_adjMatrix_mulVec_inr]
      simp [u, pairState_apply, ← Finset.mul_sum, Finset.sum_sub_distrib]
  have hlap : G.lapMatrix ℝ *ᵥ u = (n : ℝ) • u := by
    rw [SimpleGraph.lapMatrix, Matrix.sub_mulVec, hadj, zero_smul, sub_zero]
    ext (x | y) <;> simp [G, SimpleGraph.degMatrix, Matrix.mulVec_diagonal, u, pairState_apply,
      completeBipartiteGraph_degree_inl]
  have hsign : G.signlessLapMatrix ℝ *ᵥ u = (n : ℝ) • u := by
    rw [SimpleGraph.signlessLapMatrix_def, Matrix.add_mulVec, hadj, zero_smul, add_zero]
    ext (x | y) <;> simp [G, SimpleGraph.degMatrix, Matrix.mulVec_diagonal, u, pairState_apply,
      completeBipartiteGraph_degree_inl]
  have hcard : (Fintype.card (Fin m ⊕ Fin n) : ℝ) = (m : ℝ) + (n : ℝ) := by simp [Fintype.card_sum]
  refine ⟨hu1, ⟨by rw [graphMatrix_adj]; exact hadj, ?_⟩,
    ⟨by rw [graphMatrix_lap]; exact hlap, ?_⟩, ⟨by rw [graphMatrix_signless]; exact hsign, ?_⟩⟩
  · rw [graphMatrix_adj, G.adjMatrix_compl_mulVec_of_dotProduct_ones_eq_zero hu1 hadj, sub_zero]
  · rw [graphMatrix_lap, G.lapMatrix_compl_mulVec_of_dotProduct_ones_eq_zero hu1 hlap, hcard]
    simp [add_sub_cancel_right]
  · rw [graphMatrix_signless, G.signlessLapMatrix_compl_mulVec_of_dotProduct_ones_eq_zero hu1 hsign,
      hcard]
    congr 1; ring

/-- Symmetric version of `completeBipartite_pairState_inl_eigenvalues` for `.inr a` and `.inr b`. -/
theorem completeBipartite_pairState_inr_eigenvalues (m n : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin m) (Fin n)).Adj] {a b : Fin n} (_hab : a ≠ b) :
    let G := completeBipartiteGraph (Fin m) (Fin n)
    let u := pairState (.inr a : Fin m ⊕ Fin n) (.inr b)
    u ⬝ᵥ (1 : Fin m ⊕ Fin n → ℝ) = 0 ∧
      (graphMatrix G .adj *ᵥ u = (0 : ℝ) • u ∧ graphMatrix Gᶜ .adj *ᵥ u = (-1 : ℝ) • u) ∧
      (graphMatrix G .lap *ᵥ u = (m : ℝ) • u ∧ graphMatrix Gᶜ .lap *ᵥ u = (n : ℝ) • u) ∧
      (graphMatrix G .signless *ᵥ u = (m : ℝ) • u ∧
        graphMatrix Gᶜ .signless *ᵥ u = ((n : ℝ) - 2) • u) := by
  intro G u
  have hu1 : u ⬝ᵥ (1 : Fin m ⊕ Fin n → ℝ) = 0 :=
    pairState_dotProduct_ones (V := Fin m ⊕ Fin n) (.inr a) (.inr b)
  have hadj : G.adjMatrix ℝ *ᵥ u = (0 : ℝ) • u := by
    ext (x | y)
    · rw [completeBipartiteGraph_adjMatrix_mulVec_inl]
      simp [u, pairState_apply, ← Finset.mul_sum, Finset.sum_sub_distrib]
    · rw [completeBipartiteGraph_adjMatrix_mulVec_inr]; simp [u, pairState_apply]
  have hlap : G.lapMatrix ℝ *ᵥ u = (m : ℝ) • u := by
    rw [SimpleGraph.lapMatrix, Matrix.sub_mulVec, hadj, zero_smul, sub_zero]
    ext (x | y) <;> simp [G, SimpleGraph.degMatrix, Matrix.mulVec_diagonal, u, pairState_apply,
      completeBipartiteGraph_degree_inr]
  have hsign : G.signlessLapMatrix ℝ *ᵥ u = (m : ℝ) • u := by
    rw [SimpleGraph.signlessLapMatrix_def, Matrix.add_mulVec, hadj, zero_smul, add_zero]
    ext (x | y) <;> simp [G, SimpleGraph.degMatrix, Matrix.mulVec_diagonal, u, pairState_apply,
      completeBipartiteGraph_degree_inr]
  have hcard : (Fintype.card (Fin m ⊕ Fin n) : ℝ) = (m : ℝ) + (n : ℝ) := by simp [Fintype.card_sum]
  refine ⟨hu1, ⟨by rw [graphMatrix_adj]; exact hadj, ?_⟩,
    ⟨by rw [graphMatrix_lap]; exact hlap, ?_⟩, ⟨by rw [graphMatrix_signless]; exact hsign, ?_⟩⟩
  · rw [graphMatrix_adj, G.adjMatrix_compl_mulVec_of_dotProduct_ones_eq_zero hu1 hadj, sub_zero]
  · rw [graphMatrix_lap, G.lapMatrix_compl_mulVec_of_dotProduct_ones_eq_zero hu1 hlap, hcard]
    simp [add_sub_cancel_left]
  · rw [graphMatrix_signless, G.signlessLapMatrix_compl_mulVec_of_dotProduct_ones_eq_zero hu1 hsign,
      hcard]
    congr 1; ring

/-- **Theorem `\label{6t10}` (Laplacian, left part)**: for `a ≠ b : Fin m`,
`K_{m,n} \overline{K_{m,n}}` has Laplacian PST between `[pairState (.inl a) (.inl b), 0]^T` and
`[0, pairState (.inl a) (.inl b)]^T` iff `m = n`. -/
theorem completeBipartite_complementaryPrism_pair_samePart_pst_lap_iff (m n : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin m) (Fin n)).Adj] {a b : Fin m} (hab : a ≠ b) :
    HasRealPST (graphMatrix (completeBipartiteGraph (Fin m) (Fin n)).complementaryPrism .lap)
      (Sum.elim (pairState (.inl a) (.inl b)) 0)
      (Sum.elim 0 (pairState (.inl a) (.inl b))) ↔ m = n := by
  let G := completeBipartiteGraph (Fin m) (Fin n)
  obtain ⟨hu1, _, ⟨hG, hGc⟩, _⟩ := completeBipartite_pairState_inl_eigenvalues m n hab
  rw [complementaryPrism_hasRealPST_iff_of_fixedState G .lap
    (isRealPureState_pairState (by simp [hab]))
    (pairState_isFixedRealState_of_isTwin G .lap (completeBipartiteGraph_isTwin_inl hab))
    hu1 hG hGc]
  exact ⟨fun h ↦ (Nat.cast_inj.mp h).symm, fun h ↦ by simp [h]⟩

/-- **Theorem `\label{6t10}` (Signless Laplacian, left part)**: for `a ≠ b : Fin m`,
`K_{m,n} \overline{K_{m,n}}` has signless Laplacian PST between `[pairState (.inl a) (.inl b), 0]^T`
and `[0, pairState (.inl a) (.inl b)]^T` iff `m = n + 2`. -/
theorem completeBipartite_complementaryPrism_pair_samePart_pst_signless_iff (m n : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin m) (Fin n)).Adj] {a b : Fin m} (hab : a ≠ b) :
    HasRealPST (graphMatrix (completeBipartiteGraph (Fin m) (Fin n)).complementaryPrism .signless)
      (Sum.elim (pairState (.inl a) (.inl b)) 0)
      (Sum.elim 0 (pairState (.inl a) (.inl b))) ↔ m = n + 2 := by
  let G := completeBipartiteGraph (Fin m) (Fin n)
  obtain ⟨hu1, _, _, ⟨hG, hGc⟩⟩ := completeBipartite_pairState_inl_eigenvalues m n hab
  rw [complementaryPrism_hasRealPST_iff_of_fixedState G .signless
    (isRealPureState_pairState (by simp [hab]))
    (pairState_isFixedRealState_of_isTwin G .signless (completeBipartiteGraph_isTwin_inl hab))
    hu1 hG hGc]
  exact ⟨fun h ↦ Nat.cast_inj.mp (by push_cast; linarith : (m : ℝ) = ((n + 2 : ℕ) : ℝ)),
    by rintro rfl; push_cast; ring⟩

/-- **Theorem `\label{6t10}` (Adjacency, left part)**: for `a ≠ b : Fin m`,
`K_{m,n} \overline{K_{m,n}}` has no adjacency PST between `[pairState (.inl a) (.inl b), 0]^T`
and `[0, pairState (.inl a) (.inl b)]^T`. -/
theorem completeBipartite_complementaryPrism_pair_samePart_not_pst_adj (m n : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin m) (Fin n)).Adj] {a b : Fin m} (hab : a ≠ b) :
    ¬ HasRealPST (graphMatrix (completeBipartiteGraph (Fin m) (Fin n)).complementaryPrism .adj)
      (Sum.elim (pairState (.inl a) (.inl b)) 0)
      (Sum.elim 0 (pairState (.inl a) (.inl b))) := by
  let G := completeBipartiteGraph (Fin m) (Fin n)
  obtain ⟨hu1, ⟨hG, hGc⟩, _, _⟩ := completeBipartite_pairState_inl_eigenvalues m n hab
  rw [complementaryPrism_hasRealPST_iff_of_fixedState G .adj
    (isRealPureState_pairState (by simp [hab]))
    (pairState_isFixedRealState_of_isTwin G .adj (completeBipartiteGraph_isTwin_inl hab))
    hu1 hG hGc]
  norm_num

/-- **Theorem `\label{6t10}` (Laplacian, right part)**: for `a ≠ b : Fin n`,
`K_{m,n} \overline{K_{m,n}}` has Laplacian PST between `[pairState (.inr a) (.inr b), 0]^T` and
`[0, pairState (.inr a) (.inr b)]^T` iff `m = n`. -/
theorem completeBipartite_complementaryPrism_pair_samePart_pst_lap_iff_inr (m n : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin m) (Fin n)).Adj] {a b : Fin n} (hab : a ≠ b) :
    HasRealPST (graphMatrix (completeBipartiteGraph (Fin m) (Fin n)).complementaryPrism .lap)
      (Sum.elim (pairState (.inr a) (.inr b)) 0)
      (Sum.elim 0 (pairState (.inr a) (.inr b))) ↔ m = n := by
  let G := completeBipartiteGraph (Fin m) (Fin n)
  obtain ⟨hu1, _, ⟨hG, hGc⟩, _⟩ := completeBipartite_pairState_inr_eigenvalues m n hab
  rw [complementaryPrism_hasRealPST_iff_of_fixedState G .lap
    (isRealPureState_pairState (by simp [hab]))
    (pairState_isFixedRealState_of_isTwin G .lap (completeBipartiteGraph_isTwin_inr hab))
    hu1 hG hGc]
  exact ⟨fun h ↦ Nat.cast_inj.mp h, fun h ↦ by simp [h]⟩

/-- **Theorem `\label{6t10}` (Signless Laplacian, right part)**: for `a ≠ b : Fin n`,
`K_{m,n} \overline{K_{m,n}}` has signless Laplacian PST between
`[pairState (.inr a) (.inr b), 0]^T` and `[0, pairState (.inr a) (.inr b)]^T` iff `n = m + 2`. -/
theorem completeBipartite_complementaryPrism_pair_samePart_pst_signless_iff_inr (m n : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin m) (Fin n)).Adj] {a b : Fin n} (hab : a ≠ b) :
    HasRealPST (graphMatrix (completeBipartiteGraph (Fin m) (Fin n)).complementaryPrism .signless)
      (Sum.elim (pairState (.inr a) (.inr b)) 0)
      (Sum.elim 0 (pairState (.inr a) (.inr b))) ↔ n = m + 2 := by
  let G := completeBipartiteGraph (Fin m) (Fin n)
  obtain ⟨hu1, _, _, ⟨hG, hGc⟩⟩ := completeBipartite_pairState_inr_eigenvalues m n hab
  rw [complementaryPrism_hasRealPST_iff_of_fixedState G .signless
    (isRealPureState_pairState (by simp [hab]))
    (pairState_isFixedRealState_of_isTwin G .signless (completeBipartiteGraph_isTwin_inr hab))
    hu1 hG hGc]
  exact ⟨fun h ↦ Nat.cast_inj.mp (by push_cast; linarith : (n : ℝ) = ((m + 2 : ℕ) : ℝ)),
    by rintro rfl; push_cast; ring⟩

/-- **Theorem `\label{6t10}` (Adjacency, right part)**: for `a ≠ b : Fin n`,
`K_{m,n} \overline{K_{m,n}}` has no adjacency PST between `[pairState (.inr a) (.inr b), 0]^T`
and `[0, pairState (.inr a) (.inr b)]^T`. -/
theorem completeBipartite_complementaryPrism_pair_samePart_not_pst_adj_inr (m n : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin m) (Fin n)).Adj] {a b : Fin n} (hab : a ≠ b) :
    ¬ HasRealPST (graphMatrix (completeBipartiteGraph (Fin m) (Fin n)).complementaryPrism .adj)
      (Sum.elim (pairState (.inr a) (.inr b)) 0)
      (Sum.elim 0 (pairState (.inr a) (.inr b))) := by
  let G := completeBipartiteGraph (Fin m) (Fin n)
  obtain ⟨hu1, ⟨hG, hGc⟩, _, _⟩ := completeBipartite_pairState_inr_eigenvalues m n hab
  rw [complementaryPrism_hasRealPST_iff_of_fixedState G .adj
    (isRealPureState_pairState (by simp [hab]))
    (pairState_isFixedRealState_of_isTwin G .adj (completeBipartiteGraph_isTwin_inr hab))
    hu1 hG hGc]
  norm_num

end Theorem6t10

/-! ### 3. Characterization of Laplacian Pair PST in `K_{m,n} \overline{K_{m,n}}` (Theorem L700) -/

section TheoremL700

private def completeBipartite_symm_one_iso_top :
    completeBipartiteGraph (Fin 1) (Fin 1) ≃g (⊤ : SimpleGraph (Fin 2)) where
  toFun | .inl _ => 0 | .inr _ => 1
  invFun | 0 => .inl 0 | 1 => .inr 0
  left_inv := by
    rintro (a | b)
    · fin_cases a; rfl
    · fin_cases b; rfl
  right_inv := by intro i; fin_cases i <;> rfl
  map_rel_iff' {x y} := by rcases x with a | b <;> rcases y with c | d <;> simp

private lemma completeBipartite_wmn_lap_eig {m n : ℕ}
    [DecidableRel (completeBipartiteGraph (Fin m) (Fin n)).Adj] :
    let G := completeBipartiteGraph (Fin m) (Fin n)
    let w : Fin m ⊕ Fin n → ℝ := Sum.elim (fun _ ↦ (n : ℝ)) (fun _ ↦ -(m : ℝ))
    w ⬝ᵥ (1 : Fin m ⊕ Fin n → ℝ) = 0 ∧ G.lapMatrix ℝ *ᵥ w = ((m + n : ℕ) : ℝ) • w := by
  refine ⟨by simp [dotProduct, Fintype.sum_sum_type]; ring, ?_⟩
  ext (a | b)
  · rw [completeBipartiteGraph_lapMatrix_mulVec_inl]; simp; ring
  · rw [completeBipartiteGraph_lapMatrix_mulVec_inr]; simp; ring

private lemma prismLapAlpha_sub_coeff_irrational (m n k : ℕ) (hk : m + n ≠ 2 * k) :
    let d : ℕ := if 2 * k ≤ m + n then m + n - 2 * k else 2 * k - (m + n)
    let cP : ℝ := (k : ℝ) + 1 - SimpleGraph.prismLapAlphaPos (m + n) k
    let cN : ℝ := (k : ℝ) + 1 - SimpleGraph.prismLapAlphaNeg (m + n) k
    1 ≤ d ∧ Irrational cP ∧ Irrational cN ∧ cP ≠ 0 ∧ cN ≠ 0 := by
  intro d cP cN
  have hd1 : 1 ≤ d := by dsimp [d]; split_ifs <;> omega
  have hsq := irrational_sqrt_sq_add_four hd1
  have hrad : (((m + n : ℕ) : ℝ) - 2 * (k : ℝ)) ^ 2 + 4 = (d : ℝ) ^ 2 + 4 := by
    dsimp [d]; split_ifs with h
    · rw [Nat.cast_sub h]; push_cast; ring
    · rw [Nat.cast_sub (by omega : m + n ≤ 2 * k)]; push_cast; ring
  let q : ℚ := (2 * (k : ℤ) - ((m + n : ℕ) : ℤ)) / 2
  have hiP : Irrational cP := by
    rw [show cP = (q : ℝ) + (-1 / 2 : ℚ) * Real.sqrt ((d : ℝ) ^ 2 + 4) by
      dsimp [cP, q]; rw [SimpleGraph.prismLapAlphaPos_def, hrad]; push_cast; ring]
    exact (hsq.ratCast_mul (by norm_num)).ratCast_add q
  have hiN : Irrational cN := by
    rw [show cN = (q : ℝ) + (1 / 2 : ℚ) * Real.sqrt ((d : ℝ) ^ 2 + 4) by
      dsimp [cN, q]; rw [SimpleGraph.prismLapAlphaNeg_def, hrad]; push_cast; ring]
    exact (hsq.ratCast_mul (by norm_num)).ratCast_add q
  exact ⟨hd1, hiP, hiN, by simpa using hiP.ne_rat 0, by simpa using hiN.ne_rat 0⟩

private lemma opp_copy_pairState_not_periodic_lap {m n : ℕ}
    [DecidableRel (completeBipartiteGraph (Fin m) (Fin n)).Adj]
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hne : m ≠ n) (x₀ y₀ : Fin m ⊕ Fin n) :
    ¬ IsPeriodicReal
      (graphMatrix (completeBipartiteGraph (Fin m) (Fin n)).complementaryPrism .lap)
      (pairState (.inl x₀) (.inr y₀)) := by
  let G := completeBipartiteGraph (Fin m) (Fin n)
  let M := graphMatrix G.complementaryPrism .lap
  have hM : M.IsHermitian := graphMatrix_isHermitian G.complementaryPrism .lap
  let u := pairState (.inl x₀ : (Fin m ⊕ Fin n) ⊕ (Fin m ⊕ Fin n)) (.inr y₀)
  have hu_ne : u ≠ 0 := (isRealPureState_pairState (by simp)).ne_zero
  obtain ⟨hw1, hw_eig⟩ := completeBipartite_wmn_lap_eig (m := m) (n := n)
  let w : Fin m ⊕ Fin n → ℝ := Sum.elim (fun _ ↦ (n : ℝ)) (fun _ ↦ -(m : ℝ))
  let αP := SimpleGraph.prismLapAlphaPos (m + n) (m + n)
  let αN := SimpleGraph.prismLapAlphaNeg (m + n) (m + n)
  let cP : ℝ := ((m + n : ℕ) : ℝ) + 1 - αP
  let cN : ℝ := ((m + n : ℕ) : ℝ) + 1 - αN
  obtain ⟨_, hiP, hiN, _, _⟩ := prismLapAlpha_sub_coeff_irrational m n (m + n) (by omega)
  have hcard : Fintype.card (Fin m ⊕ Fin n) = m + n := by simp [Fintype.card_sum]
  have h2_act : (2 : ℝ) ∈ hM.activeEigenvalues (WithLp.toLp 2 u) := by
    rw [mem_activeEigenvalues_iff_exists_eigenvector]
    refine ⟨Sum.elim 1 (-1), ?_, by rw [pairState_dotProduct]; norm_num⟩
    simpa [M, G, graphMatrix_lap] using G.lapMatrix_complementaryPrism_mulVec_two
  have w_dot_ne {c : ℝ} (hc : Irrational c) : (Sum.elim w (c • w)) ⬝ᵥ u ≠ 0 := by
    rw [pairState_dotProduct]
    have hs : (1 / Real.sqrt 2 : ℝ) ≠ 0 := by positivity
    intro h0
    have hdiff : w x₀ - c * w y₀ = 0 := by simpa using (mul_eq_zero.mp h0).resolve_left hs
    have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    rcases x₀ with a | b <;> rcases y₀ with a' | b' <;>
      simp only [w, Sum.elim_inl, Sum.elim_inr] at hdiff
    · have : c = 1 := by
        linarith [(mul_eq_zero.mp (by linarith : (n : ℝ) * (1 - c) = 0)).resolve_left hn_ne]
      exact hc.ne_rat 1 (by simpa using this)
    · exact hc.ne_rat ((-n : ℤ) / (m : ℤ)) (by push_cast; field_simp [hm_ne]; linarith)
    · exact hc.ne_rat ((-m : ℤ) / (n : ℤ)) (by push_cast; field_simp [hn_ne]; linarith)
    · have : c = 1 := by
        linarith [(mul_eq_zero.mp (by linarith : (m : ℝ) * (c - 1) = 0)).resolve_left hm_ne]
      exact hc.ne_rat 1 (by simpa using this)
  have hP_act : αP ∈ hM.activeEigenvalues (WithLp.toLp 2 u) :=
    (mem_activeEigenvalues_iff_exists_eigenvector hM u αP).mpr ⟨_, by
      simpa [M, G, graphMatrix_lap, hcard, αP, cP] using
        G.lapMatrix_complementaryPrism_mulVec_prismLapAlphaPos hw1 hw_eig, w_dot_ne hiP⟩
  have hN_act : αN ∈ hM.activeEigenvalues (WithLp.toLp 2 u) :=
    (mem_activeEigenvalues_iff_exists_eigenvector hM u αN).mpr ⟨_, by
      simpa [M, G, graphMatrix_lap, hcard, αN, cN] using
        G.lapMatrix_complementaryPrism_mulVec_prismLapAlphaNeg hw1 hw_eig, w_dot_ne hiN⟩
  have hratio_irr : ∀ q : ℚ, (αP - 2) / (αP - αN) ≠ (q : ℝ) := by
    intro q hq
    let r : ℝ := Real.sqrt (((m + n : ℕ) : ℝ) ^ 2 + 4)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
    have hr_irr := irrational_sqrt_sq_add_four (by omega : 1 ≤ m + n)
    have hrad : (((m + n : ℝ) - 2 * ((m + n : ℝ))) ^ 2 + 4) = ((m + n : ℝ) ^ 2 + 4) := by ring
    have hdiff : αP - αN = r := by
      dsimp [αP, αN, r]; rw [SimpleGraph.prismLapAlphaPos_def, SimpleGraph.prismLapAlphaNeg_def]
      push_cast at hrad ⊢; rw [hrad]; ring
    have hnum : αP - 2 = (((m + n : ℝ) - 2 + r) / 2) := by
      dsimp [αP, r]; rw [SimpleGraph.prismLapAlphaPos_def]; push_cast at hrad ⊢; rw [hrad]; ring
    rw [hdiff, hnum] at hq
    have h2q : ((((m + n : ℕ) - 2 : ℤ) : ℚ) : ℝ) / (2 * r) = ((q - 1 / 2 : ℚ) : ℝ) := by
      push_cast
      have hsub : ((m + n : ℝ) - 2 + r) / 2 / r = 1 / 2 + ((m + n : ℝ) - 2) / (2 * r) := by
        field_simp [hr_pos.ne']; ring
      linarith
    have hdiv_irr : Irrational (((((m + n : ℕ) - 2 : ℤ) : ℚ) : ℝ) / (2 * r)) := by
      have := irrational_rat_div_sqrt_of_irrational (q := ((m + n : ℕ) - 2 : ℤ) / 2)
        (div_ne_zero (Int.cast_ne_zero.mpr (by omega)) (by norm_num)) hr_irr
      convert this using 1; dsimp [r]; push_cast; ring
    exact hdiv_irr.ne_rat (q - 1 / 2) h2q
  exact not_isPeriodicReal_of_ratio_irrational hM hu_ne hP_act h2_act hP_act hN_act
    (ne_of_gt (SimpleGraph.prismLapAlphaNeg_lt_prismLapAlphaPos (m + n) (m + n))) hratio_irr

private def liftCopy {V : Type*} (copy : Bool) (x : V) : V ⊕ V := if copy then .inl x else .inr x

private lemma liftCopy_injective {V : Type*} (copy : Bool) :
    Function.Injective (liftCopy (V := V) copy) := fun _ _ h ↦ by
  cases copy <;> simp only [liftCopy, Bool.false_eq_true, ↓reduceIte,
    Sum.inl.injEq, Sum.inr.injEq] at h <;> exact h

private lemma sumElim_liftCopy {V : Type*} (copy : Bool) (f : V → ℝ) (c : ℝ) (x : V) :
    Sum.elim f (c • f) (liftCopy copy x) = (if copy then 1 else c) * f x := by
  cases copy <;> simp [liftCopy]

private lemma completeBipartite_lap_prismAlphaPos_eig {m n : ℕ}
    [DecidableRel (completeBipartiteGraph (Fin m) (Fin n)).Adj]
    {v0 : Fin m ⊕ Fin n → ℝ} (hv0 : v0 ≠ 0) (hv1 : v0 ⬝ᵥ (1 : Fin m ⊕ Fin n → ℝ) = 0)
    (k : ℕ) (hvG : (completeBipartiteGraph (Fin m) (Fin n)).lapMatrix ℝ *ᵥ v0 = (k : ℝ) • v0) :
    let G := completeBipartiteGraph (Fin m) (Fin n)
    let M := graphMatrix G.complementaryPrism .lap
    let α := SimpleGraph.prismLapAlphaPos (m + n) k
    let eig := Sum.elim v0 (((k : ℝ) + 1 - α) • v0)
    M *ᵥ eig = α • eig ∧
      α ∈ (graphMatrix_isHermitian G.complementaryPrism .lap).spectrumFinset := by
  intro G M α eig
  have hcard : Fintype.card (Fin m ⊕ Fin n) = m + n := by simp [Fintype.card_sum]
  have heig : M *ᵥ eig = α • eig := by
    simpa [M, G, graphMatrix_lap, hcard, α, eig] using
      G.lapMatrix_complementaryPrism_mulVec_prismLapAlphaPos hv1 hvG
  have heig_ne : eig ≠ 0 := fun h0 ↦ hv0 (funext fun p ↦ by simpa [eig] using congrFun h0 (.inl p))
  exact ⟨heig, spectrumFinset_mem_of_eigenvector (graphMatrix_isHermitian _ .lap) heig_ne heig⟩

private lemma opp_copy_contr {m n : ℕ} [DecidableRel (completeBipartiteGraph (Fin m) (Fin n)).Adj]
    {x₀ y₀ z₀ w₀ : Fin m ⊕ Fin n} (hxy : x₀ ≠ y₀) (hzw : z₀ ≠ w₀)
    {v0 : Fin m ⊕ Fin n → ℝ} (hv0 : v0 ≠ 0) (hv1 : v0 ⬝ᵥ (1 : Fin m ⊕ Fin n → ℝ) = 0)
    (k : ℕ) (hk_ne : m + n ≠ 2 * k)
    (hG : (completeBipartiteGraph (Fin m) (Fin n)).lapMatrix ℝ *ᵥ v0 = (k : ℝ) • v0)
    {s : ℝ} (hs : s ≠ 0) {p r : ℤ} (hp : p ≠ 0)
    (hvL : v0 x₀ - v0 y₀ = (p : ℝ) * s) (hvR : v0 z₀ - v0 w₀ = (r : ℝ) * s)
    (hpst : HasRealPST
      (graphMatrix (completeBipartiteGraph (Fin m) (Fin n)).complementaryPrism .lap)
      (pairState (.inl x₀) (.inl y₀)) (pairState (.inr z₀) (.inr w₀))) : False := by
  let M := graphMatrix (completeBipartiteGraph (Fin m) (Fin n)).complementaryPrism .lap
  have hM : M.IsHermitian := graphMatrix_isHermitian _ .lap
  have hspec := (areStronglyCospectralReal_pairState_iff hM (by simp [hxy]) (by simp [hzw])
    (ne_pairs_of_hasRealPST_pairState (by simp [hxy]) hpst)).mp (hpst.areStronglyCospectralReal hM)
  let α := SimpleGraph.prismLapAlphaPos (m + n) k
  let c := (k : ℝ) + 1 - α
  obtain ⟨_, hc_irr, _, _, _⟩ := prismLapAlpha_sub_coeff_irrational m n k hk_ne
  obtain ⟨heig, hmem⟩ := completeBipartite_lap_prismAlphaPos_eig hv0 hv1 k hG
  obtain ⟨δ, hδ, hfun⟩ := hspec α hmem
  have hval := hfun (Sum.elim v0 (c • v0)) heig
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, ← mul_sub] at hval
  rw [hvL, hvR] at hval
  have heq : (p : ℝ) = δ * (c * (r : ℝ)) :=
    mul_right_cancel₀ hs (by dsimp [c] at hval ⊢; linear_combination hval)
  exact irrational_eq_pm_rat_div_int_false hc_irr hp hδ heq

private lemma same_copy_opp_copy_not_pst_lap {m n : ℕ}
    [DecidableRel (completeBipartiteGraph (Fin m) (Fin n)).Adj]
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hne : m ≠ n) (x₀ y₀ z₀ w₀ : Fin m ⊕ Fin n)
    (hxy : x₀ ≠ y₀) (hzw : z₀ ≠ w₀) :
    ¬ HasRealPST
      (graphMatrix (completeBipartiteGraph (Fin m) (Fin n)).complementaryPrism .lap)
      (pairState (.inl x₀) (.inl y₀)) (pairState (.inr z₀) (.inr w₀)) := by
  intro hpst
  have hpair_int (p₀ q₀ : Fin m ⊕ Fin n) : ∃ r : ℤ,
      pairState p₀ q₀ z₀ - pairState p₀ q₀ w₀ = (r : ℝ) * (1 / Real.sqrt 2) := by
    let f : Fin m ⊕ Fin n → ℤ := fun p ↦ (if p = p₀ then 1 else 0) - if p = q₀ then 1 else 0
    exact ⟨f z₀ - f w₀, by simp [pairState_apply, f]; ring⟩
  rcases x₀ with a | b <;> rcases y₀ with a' | b'
  · have haa' : a ≠ a' := fun h ↦ hxy (by rw [h])
    obtain ⟨hv1, _, ⟨hG, _⟩, _⟩ := completeBipartite_pairState_inl_eigenvalues m n haa'
    obtain ⟨r, hr⟩ := hpair_int (.inl a) (.inl a')
    exact opp_copy_contr hxy hzw (isRealPureState_pairState hxy).ne_zero hv1 n (by omega)
      (by simpa [graphMatrix_lap] using hG) (by positivity) (p := 2) (r := r) (by norm_num)
      (by simp [pairState_apply, haa', haa'.symm]; ring) hr hpst
  · obtain ⟨hw1, hwG⟩ := completeBipartite_wmn_lap_eig (m := m) (n := n)
    let w_mn : Fin m ⊕ Fin n → ℝ := Sum.elim (fun _ ↦ (n : ℝ)) (fun _ ↦ -(m : ℝ))
    let f : Fin m ⊕ Fin n → ℤ := Sum.elim (fun _ ↦ n) (fun _ ↦ -m)
    have hw_ne : w_mn ≠ 0 := fun h0 ↦ by
      have h00 := congrFun h0 (.inl ⟨0, hm⟩); simp [w_mn] at h00; omega
    exact opp_copy_contr hxy hzw hw_ne hw1 (m + n) (by omega) hwG one_ne_zero
      (p := m + n) (r := f z₀ - f w₀) (by omega) (by simp [w_mn]; ring)
      (by rcases z₀ with _ | _ <;> rcases w₀ with _ | _ <;> simp [w_mn, f]) hpst
  · obtain ⟨hw1, hwG⟩ := completeBipartite_wmn_lap_eig (m := m) (n := n)
    let w_mn : Fin m ⊕ Fin n → ℝ := Sum.elim (fun _ ↦ (n : ℝ)) (fun _ ↦ -(m : ℝ))
    let f : Fin m ⊕ Fin n → ℤ := Sum.elim (fun _ ↦ n) (fun _ ↦ -m)
    have hw_ne : w_mn ≠ 0 := fun h0 ↦ by
      have h00 := congrFun h0 (.inl ⟨0, hm⟩); simp [w_mn] at h00; omega
    exact opp_copy_contr hxy.symm hzw hw_ne hw1 (m + n) (by omega) hwG one_ne_zero
      (p := m + n) (r := f z₀ - f w₀) (by omega) (by simp [w_mn]; ring)
      (by rcases z₀ with _ | _ <;> rcases w₀ with _ | _ <;> simp [w_mn, f])
      (hasRealPST_swap_pairState_left hpst)
  · have hbb' : b ≠ b' := fun h ↦ hxy (by rw [h])
    obtain ⟨hv1, _, ⟨hG, _⟩, _⟩ := completeBipartite_pairState_inr_eigenvalues m n hbb'
    obtain ⟨r, hr⟩ := hpair_int (.inr b) (.inr b')
    exact opp_copy_contr hxy hzw (isRealPureState_pairState hxy).ne_zero hv1 m (by omega)
      (by simpa [graphMatrix_lap] using hG) (by positivity) (p := 2) (r := r) (by norm_num)
      (by simp [pairState_apply, hbb', hbb'.symm]; ring) hr hpst

private lemma same_copy_spec_diff_eq {m n : ℕ}
    [DecidableRel (completeBipartiteGraph (Fin m) (Fin n)).Adj]
    (copy : Bool) {x₀ y₀ z₀ w₀ p₀ q₀ : Fin m ⊕ Fin n} (hpq : p₀ ≠ q₀)
    (k : ℕ) (hk_ne : m + n ≠ 2 * k)
    (hG : (completeBipartiteGraph (Fin m) (Fin n)).lapMatrix ℝ *ᵥ pairState p₀ q₀ =
      (k : ℝ) • pairState p₀ q₀)
    (hsp : ∀ θ ∈ (graphMatrix_isHermitian
        (completeBipartiteGraph (Fin m) (Fin n)).complementaryPrism .lap).spectrumFinset,
      ∃ δ : ℝ, (δ = 1 ∨ δ = -1) ∧
        ∀ v, graphMatrix (completeBipartiteGraph (Fin m) (Fin n)).complementaryPrism .lap *ᵥ v =
          θ • v → v (liftCopy copy x₀) - v (liftCopy copy y₀) =
            δ * (v (liftCopy copy z₀) - v (liftCopy copy w₀))) :
    ∃ δ : ℝ, (δ = 1 ∨ δ = -1) ∧
      pairState p₀ q₀ x₀ - pairState p₀ q₀ y₀ = δ * (pairState p₀ q₀ z₀ - pairState p₀ q₀ w₀) := by
  let α := SimpleGraph.prismLapAlphaPos (m + n) k
  let c := (k : ℝ) + 1 - α
  obtain ⟨_, _, _, hc0, _⟩ := prismLapAlpha_sub_coeff_irrational m n k hk_ne
  obtain ⟨heig, hmem⟩ := completeBipartite_lap_prismAlphaPos_eig
    (isRealPureState_pairState hpq).ne_zero (pairState_dotProduct_ones p₀ q₀) k hG
  obtain ⟨δ, hδ, hfun⟩ := hsp α hmem
  have hval := hfun (Sum.elim (pairState p₀ q₀) (c • pairState p₀ q₀)) heig
  simp only [sumElim_liftCopy, ← mul_sub] at hval
  have hs_copy : (if copy then (1 : ℝ) else c) ≠ 0 := by
    cases copy
    · exact hc0
    · norm_num
  rw [mul_left_comm δ] at hval
  exact ⟨δ, hδ, mul_left_cancel₀ hs_copy hval⟩

private lemma same_copy_samePart_contr {m n : ℕ}
    [DecidableRel (completeBipartiteGraph (Fin m) (Fin n)).Adj]
    (copy : Bool) {p₀ q₀ r₀ s₀ : Fin m ⊕ Fin n} (hpq : p₀ ≠ q₀) (hrs : r₀ ≠ s₀)
    (hners : ¬ ((p₀ = r₀ ∧ q₀ = s₀) ∨ (p₀ = s₀ ∧ q₀ = r₀)))
    (k : ℕ) (hk_ne : m + n ≠ 2 * k)
    (hG : (completeBipartiteGraph (Fin m) (Fin n)).lapMatrix ℝ *ᵥ pairState p₀ q₀ =
      (k : ℝ) • pairState p₀ q₀)
    (hsp : ∀ θ ∈ (graphMatrix_isHermitian
        (completeBipartiteGraph (Fin m) (Fin n)).complementaryPrism .lap).spectrumFinset,
      ∃ δ : ℝ, (δ = 1 ∨ δ = -1) ∧
        ∀ v, graphMatrix (completeBipartiteGraph (Fin m) (Fin n)).complementaryPrism .lap *ᵥ v =
          θ • v → v (liftCopy copy p₀) - v (liftCopy copy q₀) =
            δ * (v (liftCopy copy r₀) - v (liftCopy copy s₀))) : False := by
  have hnot_both : ¬ ((r₀ = p₀ ∨ r₀ = q₀) ∧ (s₀ = p₀ ∨ s₀ = q₀)) := by
    rintro ⟨(rfl | rfl), (rfl | rfl)⟩ <;> [exact hrs rfl; exact hners (Or.inl ⟨rfl, rfl⟩);
      exact hners (Or.inr ⟨rfl, rfl⟩); exact hrs rfl]
  obtain ⟨δ, hδ, hdiff⟩ := same_copy_spec_diff_eq copy hpq k hk_ne hG hsp
  have hs_pos : (0 : ℝ) < 1 / Real.sqrt 2 := by positivity
  have hL : |pairState p₀ q₀ p₀ - pairState p₀ q₀ q₀| = 2 * (1 / Real.sqrt 2) := by
    rw [show pairState p₀ q₀ p₀ - pairState p₀ q₀ q₀ = 2 * (1 / Real.sqrt 2) by
      simp [pairState_apply, hpq, hpq.symm]; ring, abs_of_pos (by positivity)]
  have hR_bound : |pairState p₀ q₀ r₀ - pairState p₀ q₀ s₀| ≤ 1 * (1 / Real.sqrt 2) := by
    let vr : ℝ := (if r₀ = p₀ then 1 else 0) - if r₀ = q₀ then 1 else 0
    let vs : ℝ := (if s₀ = p₀ then 1 else 0) - if s₀ = q₀ then 1 else 0
    have hvr_vs : |vr - vs| ≤ 1 := by
      by_cases hr1 : r₀ = p₀ <;> by_cases hr2 : r₀ = q₀ <;>
        by_cases hs1 : s₀ = p₀ <;> by_cases hs2 : s₀ = q₀
      all_goals first
        | exact absurd (hr1.symm.trans hr2) hpq
        | exact absurd (hs1.symm.trans hs2) hpq
        | exact absurd ⟨by tauto, by tauto⟩ hnot_both
        | simp [vr, vs, hr1, hr2, hs1, hs2, hpq, hpq.symm]
    rw [show pairState p₀ q₀ r₀ - pairState p₀ q₀ s₀ = (1 / Real.sqrt 2) * (vr - vs) by
      simp [pairState_apply, vr, vs]; ring, abs_mul, abs_of_pos hs_pos]
    calc 1 / Real.sqrt 2 * |vr - vs| ≤ 1 / Real.sqrt 2 * 1 :=
        mul_le_mul_of_nonneg_left hvr_vs hs_pos.le
      _ = 1 * (1 / Real.sqrt 2) := by ring
  have hδ_abs : |δ| = 1 := by rcases hδ with rfl | rfl <;> norm_num
  have hEq := congrArg abs hdiff
  rw [hL, abs_mul, hδ_abs, one_mul] at hEq
  linarith

private lemma diffPart_m2_contradiction {m n : ℕ}
    [DecidableRel (completeBipartiteGraph (Fin m) (Fin n)).Adj]
    (copy : Bool) (a : Fin m) (b : Fin n) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≠ 2)
    {v_k : Fin m ⊕ Fin n → ℝ} (hv_dot : v_k (.inl a) - v_k (.inr b) ≠ 0)
    (hv1 : v_k ⬝ᵥ (1 : Fin m ⊕ Fin n → ℝ) = 0)
    (hv_eig : (completeBipartiteGraph (Fin m) (Fin n)).lapMatrix ℝ *ᵥ v_k = (k : ℝ) • v_k)
    (hcard_k : m + n = k + 2)
    (hper : IsPeriodicReal
      (graphMatrix (completeBipartiteGraph (Fin m) (Fin n)).complementaryPrism .lap)
      (pairState (liftCopy copy (.inl a)) (liftCopy copy (.inr b)))) : False := by
  let G := completeBipartiteGraph (Fin m) (Fin n)
  let M := graphMatrix G.complementaryPrism .lap
  have hM : M.IsHermitian := graphMatrix_isHermitian G.complementaryPrism .lap
  let u := pairState (liftCopy copy (.inl a : Fin m ⊕ Fin n)) (liftCopy copy (.inr b))
  have hab' : liftCopy copy (.inl a : Fin m ⊕ Fin n) ≠ liftCopy copy (.inr b) :=
    (liftCopy_injective copy).ne (by simp)
  have hu_ne : u ≠ 0 := (isRealPureState_pairState hab').ne_zero
  have hcard : Fintype.card (Fin m ⊕ Fin n) = m + n := by simp [Fintype.card_sum]
  obtain ⟨hw1, hw_eig⟩ := completeBipartite_wmn_lap_eig (m := m) (n := n)
  let αP := SimpleGraph.prismLapAlphaPos (m + n) (m + n)
  let αN := SimpleGraph.prismLapAlphaNeg (m + n) (m + n)
  let βP := SimpleGraph.prismLapAlphaPos (m + n) k
  let βN := SimpleGraph.prismLapAlphaNeg (m + n) k
  obtain ⟨_, _, _, hcP0, hcN0⟩ := prismLapAlpha_sub_coeff_irrational m n (m + n) (by omega)
  obtain ⟨_, _, _, hdP0, hdN0⟩ := prismLapAlpha_sub_coeff_irrational m n k (by omega)
  have act_of_eig {f : Fin m ⊕ Fin n → ℝ} {θ c_f : ℝ} (hc_f : c_f ≠ 0)
      (hf : M *ᵥ Sum.elim f (c_f • f) = θ • Sum.elim f (c_f • f))
      (hfdot : f (.inl a) - f (.inr b) ≠ 0) :
      θ ∈ hM.activeEigenvalues (WithLp.toLp 2 u) := by
    rw [mem_activeEigenvalues_iff_exists_eigenvector]
    refine ⟨Sum.elim f (c_f • f), hf, ?_⟩
    rw [pairState_dotProduct]; simp only [sumElim_liftCopy, ← mul_sub]
    have hs1 : (1 / Real.sqrt 2 : ℝ) ≠ 0 := by positivity
    have hs2 : (if copy then (1 : ℝ) else c_f) ≠ 0 := by
      cases copy
      · exact hc_f
      · norm_num
    exact mul_ne_zero hs1 (mul_ne_zero hs2 hfdot)
  have hαP_act := act_of_eig hcP0 (by simpa [M, G, graphMatrix_lap, hcard, αP] using
    G.lapMatrix_complementaryPrism_mulVec_prismLapAlphaPos hw1 hw_eig) (by
      simp only [Sum.elim_inl, Sum.elim_inr, sub_neg_eq_add, ne_eq]
      exact_mod_cast (by omega : n + m ≠ 0))
  have hαN_act := act_of_eig hcN0 (by simpa [M, G, graphMatrix_lap, hcard, αN] using
    G.lapMatrix_complementaryPrism_mulVec_prismLapAlphaNeg hw1 hw_eig) (by
      simp only [Sum.elim_inl, Sum.elim_inr, sub_neg_eq_add, ne_eq]
      exact_mod_cast (by omega : n + m ≠ 0))
  have hβP_act := act_of_eig hdP0 (by simpa [M, G, graphMatrix_lap, hcard, βP] using
    G.lapMatrix_complementaryPrism_mulVec_prismLapAlphaPos hv1 hv_eig) hv_dot
  have hβN_act := act_of_eig hdN0 (by simpa [M, G, graphMatrix_lap, hcard, βN] using
    G.lapMatrix_complementaryPrism_mulVec_prismLapAlphaNeg hv1 hv_eig) hv_dot
  have hratio_irr : ∀ q : ℚ, (αP - αN) / (βP - βN) ≠ (q : ℝ) := by
    intro q hq
    have hm_eq : (m : ℝ) + (n : ℝ) = (k : ℝ) + 2 := by exact_mod_cast hcard_k
    let A : ℝ := ((k : ℝ) + 2) ^ 2 + 4
    let B : ℝ := ((k : ℝ) - 2) ^ 2 + 4
    have hA_pos : 0 < A := by positivity
    have hB_pos : 0 < B := by positivity
    have hα_diff : αP - αN = Real.sqrt A := by
      dsimp [αP, αN, A]; rw [SimpleGraph.prismLapAlphaPos_def, SimpleGraph.prismLapAlphaNeg_def]
      have h : (((m + n : ℝ) - 2 * ((m + n : ℝ))) ^ 2 + 4) = ((k : ℝ) + 2) ^ 2 + 4 := by
        rw [hm_eq]; ring
      push_cast at h ⊢; rw [h]; ring
    have hβ_diff : βP - βN = Real.sqrt B := by
      dsimp [βP, βN, B]; rw [SimpleGraph.prismLapAlphaPos_def, SimpleGraph.prismLapAlphaNeg_def]
      have h : (((m + n : ℝ) - 2 * (k : ℝ)) ^ 2 + 4) = ((k : ℝ) - 2) ^ 2 + 4 := by
        rw [hm_eq]; ring
      push_cast at h ⊢; rw [h]; ring
    rw [hα_diff, hβ_diff] at hq
    have hAB_nat : ((k ^ 4 + 64 : ℕ) : ℝ) = A * B := by dsimp [A, B]; push_cast; ring
    have hsqrt_AB : Real.sqrt ((k ^ 4 + 64 : ℕ) : ℝ) = (q : ℝ) * B := by
      rw [hAB_nat, Real.sqrt_mul hA_pos.le]
      have hsqB : Real.sqrt B * Real.sqrt B = B := Real.mul_self_sqrt hB_pos.le
      calc Real.sqrt A * Real.sqrt B
          = (Real.sqrt A / Real.sqrt B) * (Real.sqrt B * Real.sqrt B) := by
            have hb0 : Real.sqrt B ≠ 0 := by positivity
            field_simp [hb0]
        _ = (q : ℝ) * B := by rw [hq, hsqB]
    let qB : ℚ := ((k : ℤ) - 2) ^ 2 + 4
    have hB_rat : B = (qB : ℝ) := by dsimp [B, qB]; push_cast; ring
    rw [hB_rat] at hsqrt_AB
    exact (irrational_sqrt_natCast_iff.mpr (not_isSquare_pow_four_add_64 hk1 hk2)).ne_rat
      (q * qB) (by convert hsqrt_AB using 1; push_cast; ring)
  exact not_isPeriodicReal_of_ratio_irrational hM hu_ne hαP_act hαN_act hβP_act hβN_act
    (ne_of_gt (SimpleGraph.prismLapAlphaNeg_lt_prismLapAlphaPos (m + n) k)) hratio_irr hper

private lemma diffPart_both_not_pst_lap {m n : ℕ}
    [DecidableRel (completeBipartiteGraph (Fin m) (Fin n)).Adj]
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hne : m ≠ n) (copy : Bool) (a c : Fin m) (b d : Fin n)
    (habcd : ¬ (a = c ∧ b = d))
    (hpst : HasRealPST
      (graphMatrix (completeBipartiteGraph (Fin m) (Fin n)).complementaryPrism .lap)
      (pairState (liftCopy copy (.inl a)) (liftCopy copy (.inr b)))
      (pairState (liftCopy copy (.inl c)) (liftCopy copy (.inr d)))) : False := by
  let M := graphMatrix (completeBipartiteGraph (Fin m) (Fin n)).complementaryPrism .lap
  have hM : M.IsHermitian := graphMatrix_isHermitian _ .lap
  have hper := hpst.isPeriodicReal hM
  have hab' : liftCopy copy (.inl a : Fin m ⊕ Fin n) ≠ liftCopy copy (.inr b) :=
    (liftCopy_injective copy).ne (by simp)
  have hcd' : liftCopy copy (.inl c : Fin m ⊕ Fin n) ≠ liftCopy copy (.inr d) :=
    (liftCopy_injective copy).ne (by simp)
  have hspec := (areStronglyCospectralReal_pairState_iff hM hab' hcd'
    (ne_pairs_of_hasRealPST_pairState hab' hpst)).mp (hpst.areStronglyCospectralReal hM)
  by_cases hac : a = c
  · have hbd : b ≠ d := fun h ↦ habcd ⟨hac, h⟩
    by_cases hn3 : 3 ≤ n
    · obtain ⟨b'', hb''⟩ := exists_third_fin hn3 b d
      obtain ⟨_, _, ⟨hG, _⟩, _⟩ := completeBipartite_pairState_inr_eigenvalues m n hb''.1.symm
      obtain ⟨_, _, hdiff⟩ := same_copy_spec_diff_eq copy (p₀ := .inr b) (q₀ := .inr b'')
        (by simp [hb''.1.symm]) m (by omega) (by simpa [graphMatrix_lap] using hG) hspec
      rw [show pairState (.inr b : Fin m ⊕ Fin n) (.inr b'') (.inl c) -
          pairState (.inr b : Fin m ⊕ Fin n) (.inr b'') (.inr d) = 0 by
        simp [pairState_apply, hb''.2.symm, hbd.symm], mul_zero] at hdiff
      simp [pairState_apply, hb''.1.symm] at hdiff
    · have hn2 : n = 2 := by
        have := Fintype.one_lt_card_iff.mpr ⟨b, d, hbd⟩
        simp only [Fintype.card_fin] at this; omega
      obtain ⟨hv1, _, ⟨hG, _⟩, _⟩ := completeBipartite_pairState_inr_eigenvalues m n hbd
      exact diffPart_m2_contradiction copy a b m hm (by omega) (by simp [pairState_apply, hbd]) hv1
        (by simpa [graphMatrix_lap] using hG) (by rw [hn2]) hper
  · by_cases hm3 : 3 ≤ m
    · obtain ⟨a'', ha''⟩ := exists_third_fin hm3 a c
      obtain ⟨_, _, ⟨hG, _⟩, _⟩ := completeBipartite_pairState_inl_eigenvalues m n ha''.1.symm
      obtain ⟨_, _, hdiff⟩ := same_copy_spec_diff_eq copy (p₀ := .inl a) (q₀ := .inl a'')
        (by simp [ha''.1.symm]) n (by omega) (by simpa [graphMatrix_lap] using hG) hspec
      rw [show pairState (.inl a : Fin m ⊕ Fin n) (.inl a'') (.inl c) -
          pairState (.inl a : Fin m ⊕ Fin n) (.inl a'') (.inr d) = 0 by
        simp [pairState_apply, ha''.2.symm, Ne.symm hac], mul_zero] at hdiff
      simp [pairState_apply, ha''.1.symm] at hdiff
    · have hm2 : m = 2 := by
        have := Fintype.one_lt_card_iff.mpr ⟨a, c, hac⟩
        simp only [Fintype.card_fin] at this; omega
      obtain ⟨hv1, _, ⟨hG, _⟩, _⟩ := completeBipartite_pairState_inl_eigenvalues m n hac
      exact diffPart_m2_contradiction copy a b n hn (by omega) (by simp [pairState_apply, hac]) hv1
        (by simpa [graphMatrix_lap] using hG) (by rw [hm2]; ring) hper

private lemma same_copy_both_not_pst_lap {m n : ℕ}
    [DecidableRel (completeBipartiteGraph (Fin m) (Fin n)).Adj]
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hne : m ≠ n) (copy : Bool) (x₀ y₀ z₀ w₀ : Fin m ⊕ Fin n)
    (hxy : x₀ ≠ y₀) (hzw : z₀ ≠ w₀) :
    ¬ HasRealPST
      (graphMatrix (completeBipartiteGraph (Fin m) (Fin n)).complementaryPrism .lap)
      (pairState (liftCopy copy x₀) (liftCopy copy y₀))
      (pairState (liftCopy copy z₀) (liftCopy copy w₀)) := by
  intro hpst
  let M := graphMatrix (completeBipartiteGraph (Fin m) (Fin n)).complementaryPrism .lap
  have hM : M.IsHermitian := graphMatrix_isHermitian _ .lap
  have hxy' : liftCopy copy x₀ ≠ liftCopy copy y₀ := (liftCopy_injective copy).ne hxy
  have hzw' : liftCopy copy z₀ ≠ liftCopy copy w₀ := (liftCopy_injective copy).ne hzw
  have hne_pairs := ne_pairs_of_hasRealPST_pairState hxy' hpst
  have hne_base : ¬ ((x₀ = z₀ ∧ y₀ = w₀) ∨ (x₀ = w₀ ∧ y₀ = z₀)) := fun h ↦
    hne_pairs (h.imp (fun ⟨h1, h2⟩ ↦ ⟨congrArg _ h1, congrArg _ h2⟩)
      (fun ⟨h1, h2⟩ ↦ ⟨congrArg _ h1, congrArg _ h2⟩))
  have hspec := (areStronglyCospectralReal_pairState_iff hM hxy' hzw' hne_pairs).mp
    (hpst.areStronglyCospectralReal hM)
  have swapSpec : ∀ θ ∈ hM.spectrumFinset, ∃ δ : ℝ, (δ = 1 ∨ δ = -1) ∧
      ∀ v, M *ᵥ v = θ • v → v (liftCopy copy z₀) - v (liftCopy copy w₀) =
        δ * (v (liftCopy copy x₀) - v (liftCopy copy y₀)) := fun θ hθ ↦ by
    obtain ⟨δ, hδ, hfun⟩ := hspec θ hθ
    exact ⟨δ, hδ, fun v hv ↦ by have h := hfun v hv; rcases hδ with rfl | rfl <;> linarith⟩
  have hne_symm : ¬ ((z₀ = x₀ ∧ w₀ = y₀) ∨ (z₀ = y₀ ∧ w₀ = x₀)) := fun h ↦ hne_base (h.imp
    (fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩) (fun ⟨h1, h2⟩ ↦ ⟨h2.symm, h1.symm⟩))
  have samePart_kill : ∀ {p q r s : Fin m ⊕ Fin n}, p ≠ q → r ≠ s →
      ¬ ((p = r ∧ q = s) ∨ (p = s ∧ q = r)) →
      (∀ θ ∈ hM.spectrumFinset, ∃ δ : ℝ, (δ = 1 ∨ δ = -1) ∧
        ∀ v, M *ᵥ v = θ • v → v (liftCopy copy p) - v (liftCopy copy q) =
          δ * (v (liftCopy copy r) - v (liftCopy copy s))) →
      (∀ {a a' : Fin m}, p = .inl a → q = .inl a' → False) ∧
      (∀ {b b' : Fin n}, p = .inr b → q = .inr b' → False) := by
    intro p q r s hpq hrs hne_pq hs
    refine ⟨fun {a a'} ha ha' ↦ ?_, fun {b b'} hb hb' ↦ ?_⟩
    · subst ha; subst ha'
      obtain ⟨_, _, ⟨hG, _⟩, _⟩ :=
        completeBipartite_pairState_inl_eigenvalues m n (fun h ↦ hpq (congrArg Sum.inl h))
      exact same_copy_samePart_contr copy hpq hrs hne_pq n (by omega)
        (by simpa [graphMatrix_lap] using hG) hs
    · subst hb; subst hb'
      obtain ⟨_, _, ⟨hG, _⟩, _⟩ :=
        completeBipartite_pairState_inr_eigenvalues m n (fun h ↦ hpq (congrArg Sum.inr h))
      exact same_copy_samePart_contr copy hpq hrs hne_pq m (by omega)
        (by simpa [graphMatrix_lap] using hG) hs
  rcases x₀ with a | b <;> rcases y₀ with a' | b'
  · exact (samePart_kill hxy hzw hne_base hspec).1 rfl rfl
  · rcases z₀ with c | d <;> rcases w₀ with c' | d'
    · exact (samePart_kill hzw hxy hne_symm swapSpec).1 rfl rfl
    · exact diffPart_both_not_pst_lap hm hn hne copy a c b' d'
        (by rintro ⟨rfl, rfl⟩; exact hne_base (Or.inl ⟨rfl, rfl⟩)) hpst
    · exact diffPart_both_not_pst_lap hm hn hne copy a c' b' d
        (by rintro ⟨rfl, rfl⟩; exact hne_base (Or.inr ⟨rfl, rfl⟩))
        (hasRealPST_swap_pairState_right hpst)
    · exact (samePart_kill hzw hxy hne_symm swapSpec).2 rfl rfl
  · rcases z₀ with c | d <;> rcases w₀ with c' | d'
    · exact (samePart_kill hzw hxy hne_symm swapSpec).1 rfl rfl
    · exact diffPart_both_not_pst_lap hm hn hne copy a' c b d'
        (by rintro ⟨rfl, rfl⟩; exact hne_base (Or.inr ⟨rfl, rfl⟩))
        (hasRealPST_swap_pairState_left hpst)
    · exact diffPart_both_not_pst_lap hm hn hne copy a' c' b d
        (by rintro ⟨rfl, rfl⟩; exact hne_base (Or.inl ⟨rfl, rfl⟩))
        (hasRealPST_swap_pairState_right (hasRealPST_swap_pairState_left hpst))
    · exact (samePart_kill hzw hxy hne_symm swapSpec).2 rfl rfl
  · exact (samePart_kill hxy hzw hne_base hspec).2 rfl rfl

/-- **Theorem L700 (Characterization of Laplacian pair PST in `K_{m,n} \overline{K_{m,n}}`)**:
for `1 ≤ m` and `1 ≤ n` (nonempty partite sets; note `K_{0,2}` gives `P_4`),
`(completeBipartiteGraph (Fin m) (Fin n)).complementaryPrism` exhibits Laplacian pair PST iff
`m = n`. -/
theorem completeBipartite_complementaryPrism_hasPairPST_lap_iff (m n : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin m) (Fin n)).Adj] (hm : 1 ≤ m) (hn : 1 ≤ n) :
    HasPairPST (completeBipartiteGraph (Fin m) (Fin n)).complementaryPrism .lap ↔ m = n := by
  constructor
  · intro hpst
    by_contra hne
    obtain ⟨x, y, z, w, hxy, hzw, hpst_xy⟩ := (hasPairPST_def _ _).mp hpst
    have hM := graphMatrix_isHermitian
      (completeBipartiteGraph (Fin m) (Fin n)).complementaryPrism .lap
    have hpst_zw := hasRealPST_symm hM hpst_xy
    rcases x with x₀ | x₀ <;> rcases y with y₀ | y₀
    · rcases z with z₀ | z₀ <;> rcases w with w₀ | w₀
      · exact same_copy_both_not_pst_lap hm hn hne true x₀ y₀ z₀ w₀
          (fun h ↦ hxy (by rw [h])) (fun h ↦ hzw (by rw [h])) hpst_xy
      · exact opp_copy_pairState_not_periodic_lap hm hn hne z₀ w₀ (hpst_zw.isPeriodicReal hM)
      · exact opp_copy_pairState_not_periodic_lap hm hn hne w₀ z₀
          ((hasRealPST_swap_pairState_left hpst_zw).isPeriodicReal hM)
      · exact same_copy_opp_copy_not_pst_lap hm hn hne x₀ y₀ z₀ w₀
          (fun h ↦ hxy (by rw [h])) (fun h ↦ hzw (by rw [h])) hpst_xy
    · exact opp_copy_pairState_not_periodic_lap hm hn hne x₀ y₀ (hpst_xy.isPeriodicReal hM)
    · exact opp_copy_pairState_not_periodic_lap hm hn hne y₀ x₀
        ((hasRealPST_swap_pairState_left hpst_xy).isPeriodicReal hM)
    · rcases z with z₀ | z₀ <;> rcases w with w₀ | w₀
      · exact same_copy_opp_copy_not_pst_lap hm hn hne z₀ w₀ x₀ y₀
          (fun h ↦ hzw (by rw [h])) (fun h ↦ hxy (by rw [h])) hpst_zw
      · exact opp_copy_pairState_not_periodic_lap hm hn hne z₀ w₀ (hpst_zw.isPeriodicReal hM)
      · exact opp_copy_pairState_not_periodic_lap hm hn hne w₀ z₀
          ((hasRealPST_swap_pairState_left hpst_zw).isPeriodicReal hM)
      · exact same_copy_both_not_pst_lap hm hn hne false x₀ y₀ z₀ w₀
          (fun h ↦ hxy (by rw [h])) (fun h ↦ hzw (by rw [h])) hpst_xy
  · rintro rfl
    by_cases hm1 : m = 1
    · subst hm1
      let e := (SimpleGraph.complementaryPrismMap completeBipartite_symm_one_iso_top).trans
        SimpleGraph.topFinTwoComplementaryPrismIsoPathGraphFour
      exact (iso_hasPairPST_iff e .lap).mpr <| (hasPairPST_def _ _).mpr ⟨0, 1, 2, 3, by decide,
        by decide, (hasRealPST_def _ _ _).mpr ⟨Real.pi / Real.sqrt 2, pathGraph_four_pairPST_lap⟩⟩
    · let a : Fin m := ⟨0, by omega⟩
      let b : Fin m := ⟨1, by omega⟩
      have hab : a ≠ b := by simp [a, b, Fin.ext_iff]
      have hlin : Sum.elim (pairState (.inl a : Fin m ⊕ Fin m) (.inl b)) (0 : Fin m ⊕ Fin m → ℝ) =
          pairState (.inl (.inl a) : (Fin m ⊕ Fin m) ⊕ (Fin m ⊕ Fin m)) (.inl (.inl b)) := by
        ext (p | p) <;> simp [pairState_apply]
      have hrin : Sum.elim (0 : Fin m ⊕ Fin m → ℝ) (pairState (.inl a : Fin m ⊕ Fin m) (.inl b)) =
          pairState (.inr (.inl a) : (Fin m ⊕ Fin m) ⊕ (Fin m ⊕ Fin m)) (.inr (.inl b)) := by
        ext (p | p) <;> simp [pairState_apply]
      have hp := (completeBipartite_complementaryPrism_pair_samePart_pst_lap_iff m m hab).mpr rfl
      rw [hlin, hrin] at hp
      exact (hasPairPST_def _ _).mpr ⟨_, _, _, _, by simp [hab], by simp [hab], hp⟩

end TheoremL700

end Papers.arxiv_2609_12725

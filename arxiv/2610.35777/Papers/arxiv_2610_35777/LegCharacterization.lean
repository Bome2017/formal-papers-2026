/-
Formalization of "P-stable degree sequence regions for bipartite and directed graphs"
by Péter L. Erdős, Gábor Lippner, Na'ama Nevo, and Lajos Soukup.
Source: https://arxiv.org/abs/2610.35777
Copyright (c) 2026 Péter L. Erdős, Gábor Lippner, Na'ama Nevo, and Lajos Soukup.
Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/).
Modifications: adapted and formalized in Lean 4 (AI-generated formalization).
This formalization is provided without warranties of any kind, and no endorsement
by the original authors or copyright holders is implied.
-/

module

public import Papers.arxiv_2610_35777.Regions

/-!
# Canonical Matching, Berger Criterion, Hinge-Flips, and LEG Characterization

Extremal `LEG` characterization of full `F`-free and bipartite graphicality for simple and basic
degree sequence regions:

1. **Symmetry and canonical matching (`canonicalMatching`)**: `F`-free symmetry via `Prod.swap '' F`
   and the diagonal canonical partial matching `{(i, i) | i < f}` of cardinality `f ≤ min n m`.
2. **Berger criterion for canonical matchings and matching comparison**: exact Berger drop-index
   characterization of `IsFFreeGraphic C D (canonicalMatching n m f)` for antitone `C`, and
   dominance of `canonicalMatching n m f` over every partial matching `F` of size `f` when both `C`
   and `D` are antitone.
3. **LEG sequences (`legAlpha`, `legGamma`, `legSeq`, `legTriple`) and automatic ranges**:
   monotonicity, bounds, sum identity, membership in `simpleFFreeRegion` / `basicBipartiteRegion`,
   automatic graphicality when `δ₁ < α`, `α < δ₂`, `γ₁ < β`, or `β < γ₂`, and sharpness at
   `α = δ₁` on `Fin 3 × Fin 3`.
4. **Hinge-flips and smoothing characterization**: left hinge-flip `hingeFlipLeft`, degree-gap
   existence lemma, left- and right-smoothing lemmas, matching independence for `legTriple`, and
   the `LEG` equivalence for both `simpleFFreeRegion` and `basicBipartiteRegion` (`F = ∅`).

## Main declarations

In `namespace Papers.«arxiv-2610.35777»`:

- `IsFFreeBipartite.symm`, `IsFFreeGraphic.symm`, `isFFreeGraphic_swap_iff`
- `canonicalMatching`, `isPartialMatching_canonicalMatching`, `ncard_canonicalMatching`,
  `swap_canonicalMatching`, `isFFreeGraphic_canonicalMatching_comm`
- `isFFreeGraphic_canonicalMatching_iff_berger`, `isFFreeGraphic_of_canonicalMatching`
- `legAlpha`, `legGamma`, `legSeq`, `legTriple`, `legSeq_antitone`, `legSeq_bounds`,
  `legSeq_sum_eq`, `legTriple_mem_simpleFFreeRegion`, `legPair_mem_basicBipartiteRegion`
- `isFFreeGraphic_legTriple_of_delta₁_lt_legAlpha`,
  `isFFreeGraphic_legTriple_of_legAlpha_lt_delta₂`,
  `isFFreeGraphic_legTriple_of_gamma₁_lt_legBeta`,
  `isFFreeGraphic_legTriple_of_legBeta_lt_gamma₂`,
  `legAlpha_eq_delta₁_not_isFFreeGraphic_fin3`
- `hingeFlipLeft`, `isBipartiteOn_hingeFlipLeft`, `isFFreeBipartite_hingeFlipLeft`,
  `rightDeg_hingeFlipLeft`, `leftDeg_hingeFlipLeft_fst`, `leftDeg_hingeFlipLeft_snd`,
  `leftDeg_hingeFlipLeft_of_ne`, `exists_hingeFlipLeft_of_leftDeg_lt`
- `isFFreeGraphic_of_isFFreeGraphic_legSeq_left`,
  `isFFreeGraphic_of_isFFreeGraphic_legSeq_right`,
  `isFFreeGraphic_legTriple_of_canonicalMatching`,
  `isFullyFFreeGraphic_simpleFFreeRegion_iff_leg`,
  `isFullyBipartiteGraphic_basicBipartiteRegion_iff_leg`

## Source correspondence

- `paper2-arXiv.tex`, Section `\label{sec:char}`:
  - `\label{th:Berg}`: `isFFreeGraphic_canonicalMatching_iff_berger`.
  - `\label{def:LEG}`: `legAlpha`, `legGamma`, `legSeq`, `legTriple`, `legSeq_antitone`,
    `legSeq_bounds`, `legSeq_sum_eq`, `legTriple_mem_simpleFFreeRegion`,
    `legPair_mem_basicBipartiteRegion`.
  - `\label{th:alfa}`: `isFFreeGraphic_legTriple_of_delta₁_lt_legAlpha`,
    `isFFreeGraphic_legTriple_of_legAlpha_lt_delta₂`,
    `isFFreeGraphic_legTriple_of_gamma₁_lt_legBeta`,
    `isFFreeGraphic_legTriple_of_legBeta_lt_gamma₂`,
    `legAlpha_eq_delta₁_not_isFFreeGraphic_fin3`.
  - `\label{lem:canonical-matching}`: `isFFreeGraphic_of_canonicalMatching`.
  - Hinge-flip and left-smoothing lemma: `hingeFlipLeft`, `exists_hingeFlipLeft_of_leftDeg_lt`,
    `isFFreeGraphic_of_isFFreeGraphic_legSeq_left`.
  - `\label{th:biggest}`: `isFFreeGraphic_of_isFFreeGraphic_legSeq_right`.
  - `\label{lem:fdependence}`: `isFFreeGraphic_legTriple_of_canonicalMatching`.
  - `\label{th:DI-LEG}`: `isFullyFFreeGraphic_simpleFFreeRegion_iff_leg`,
    `isFullyBipartiteGraphic_basicBipartiteRegion_iff_leg`.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2610_35777

open SimpleGraph

/-! ### 1. Symmetry of `F`-Free Graphs and Canonical Partial Matchings -/

section SymmetryAndCanonicalMatching

/-- Swapping `U` and `W` sends a partial matching `F` to the partial matching `Prod.swap '' F`. -/
@[simp] theorem isPartialMatching_swap_iff {U W : Type*} (F : Set (U × W)) :
    IsPartialMatching (Prod.swap '' F) ↔ IsPartialMatching F := by
  rw [isPartialMatching_iff, isPartialMatching_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun u w₁ w₂ hw₁ hw₂ ↦ h2 ⟨(u, w₁), hw₁, rfl⟩ ⟨(u, w₂), hw₂, rfl⟩,
      fun u₁ u₂ w hu₁ hu₂ ↦ h1 ⟨(u₁, w), hu₁, rfl⟩ ⟨(u₂, w), hu₂, rfl⟩⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun w u₁ u₂ ⟨⟨a₁, b₁⟩, hab₁, hsw₁⟩ ⟨⟨a₂, b₂⟩, hab₂, hsw₂⟩ ↦ ?_,
        fun w₁ w₂ u ⟨⟨a₁, b₁⟩, hab₁, hsw₁⟩ ⟨⟨a₂, b₂⟩, hab₂, hsw₂⟩ ↦ ?_⟩
    · simp only [Prod.swap_prod_mk, Prod.ext_iff] at hsw₁ hsw₂
      rcases hsw₁ with ⟨rfl, rfl⟩; rcases hsw₂ with ⟨hb, rfl⟩
      rw [hb] at hab₂; exact h2 hab₁ hab₂
    · simp only [Prod.swap_prod_mk, Prod.ext_iff] at hsw₁ hsw₂
      rcases hsw₁ with ⟨rfl, rfl⟩; rcases hsw₂ with ⟨rfl, ha⟩
      rw [ha] at hab₂; exact h1 hab₁ hab₂

/-- Swapping coordinates preserves the cardinality of a forbidden partial matching. -/
@[simp] theorem ncard_swap {U W : Type*} (F : Set (U × W)) :
    (Prod.swap '' F).ncard = F.ncard :=
  Set.ncard_image_of_injective F Prod.swap_injective

private lemma swap_image_swap {U W : Type*} (F : Set (U × W)) :
    Prod.swap '' (Prod.swap '' F) = F := by
  ext ⟨u, w⟩; simp

private lemma leftDeg_comap_sumComm {U W : Type*} (G : SimpleGraph (U ⊕ W)) :
    leftDeg (G.comap (Equiv.sumComm W U)) = rightDeg G := by
  ext w; simp only [leftDeg_def, rightDeg_def, SimpleGraph.comap_adj, Equiv.sumComm_apply,
    Sum.swap_inl, Sum.swap_inr, G.adj_comm]

private lemma rightDeg_comap_sumComm {U W : Type*} (G : SimpleGraph (U ⊕ W)) :
    rightDeg (G.comap (Equiv.sumComm W U)) = leftDeg G := by
  ext u; simp only [leftDeg_def, rightDeg_def, SimpleGraph.comap_adj, Equiv.sumComm_apply,
    Sum.swap_inl, Sum.swap_inr, G.adj_comm]

/-- Exchanging vertex classes `(U, W)` sends an `F`-free bipartite graph `(G, F)` to a
`(Prod.swap '' F)`-free bipartite graph on `(W, U)`. -/
theorem IsFFreeBipartite.symm {U W : Type*} {G : SimpleGraph (U ⊕ W)} {F : Set (U × W)}
    (hGF : IsFFreeBipartite G F) :
    IsFFreeBipartite (G.comap (Equiv.sumComm W U)) (Prod.swap '' F) := by
  rw [isFFreeBipartite_iff]
  refine ⟨(isBipartiteOn_iff _).mpr ⟨fun w w' hadj ↦ hGF.isBipartiteOn.not_adj_inr w w' hadj,
      fun u u' hadj ↦ hGF.isBipartiteOn.not_adj_inl u u' hadj⟩,
    (isPartialMatching_swap_iff F).mpr hGF.isPartialMatching, ?_⟩
  rintro w u ⟨⟨u', w'⟩, huw', hsw⟩ hadj
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hsw
  exact hGF.not_adj_of_mem huw' ((G.adj_comm _ _).mp hadj)

/-- Exchanging the two vertex classes swaps the degrees and replaces `F` by `Prod.swap '' F`. -/
theorem IsFFreeGraphic.symm {U W : Type*} {C : U → ℕ} {D : W → ℕ} {F : Set (U × W)}
    (h : IsFFreeGraphic C D F) : IsFFreeGraphic D C (Prod.swap '' F) := by
  rcases h with ⟨G, hGF, rfl, rfl⟩
  exact ⟨G.comap (Equiv.sumComm W U), hGF.symm,
    leftDeg_comap_sumComm G, rightDeg_comap_sumComm G⟩

/-- Symmetry of `F`-free graphicality under exchanging `(U, W)` and swapping `F`. -/
theorem isFFreeGraphic_swap_iff {U W : Type*} (C : U → ℕ) (D : W → ℕ) (F : Set (U × W)) :
    IsFFreeGraphic D C (Prod.swap '' F) ↔ IsFFreeGraphic C D F :=
  ⟨fun h ↦ by simpa only [swap_image_swap] using h.symm, IsFFreeGraphic.symm⟩

/-- The canonical diagonal partial matching `F₀ = {(i, i) | i < f}` on `Fin n × Fin m`. -/
def canonicalMatching (n m f : ℕ) : Set (Fin n × Fin m) :=
  {p | p.1.1 = p.2.1 ∧ p.1.1 < f}

/-- Definitional unfolding of `canonicalMatching`. -/
lemma canonicalMatching_def (n m f : ℕ) :
    canonicalMatching n m f = {p | p.1.1 = p.2.1 ∧ p.1.1 < f} := rfl

@[simp, grind =]
theorem mem_canonicalMatching_iff {n m f : ℕ} {p : Fin n × Fin m} :
    p ∈ canonicalMatching n m f ↔ p.1.1 = p.2.1 ∧ p.1.1 < f := Iff.rfl

@[simp]
theorem canonicalMatching_zero (n m : ℕ) : canonicalMatching n m 0 = ∅ := by
  ext p; simp

/-- For every `n`, `m`, and `f`, `canonicalMatching n m f` is a partial matching. -/
theorem isPartialMatching_canonicalMatching (n m f : ℕ) :
    IsPartialMatching (canonicalMatching n m f) := by
  rw [isPartialMatching_iff]
  refine ⟨fun u w₁ w₂ h₁ h₂ ↦ Fin.ext ?_, fun u₁ u₂ w h₁ h₂ ↦ Fin.ext ?_⟩
  · rw [mem_canonicalMatching_iff] at h₁ h₂; exact h₁.1.symm.trans h₂.1
  · rw [mem_canonicalMatching_iff] at h₁ h₂; exact h₁.1.trans h₂.1.symm

/-- When `f ≤ min n m`, `canonicalMatching n m f` has cardinality `f`. -/
theorem ncard_canonicalMatching {n m f : ℕ} (hf : f ≤ min n m) :
    (canonicalMatching n m f).ncard = f := by
  let g : Fin f → Fin n × Fin m := fun k ↦
    (⟨k.1, k.2.trans_le (hf.trans (min_le_left n m))⟩,
      ⟨k.1, k.2.trans_le (hf.trans (min_le_right n m))⟩)
  have hginj : Function.Injective g := fun a b hab ↦
    Fin.ext (congrArg (fun p : Fin n × Fin m ↦ p.1.1) hab)
  have hrange : canonicalMatching n m f = g '' Set.univ := by
    ext ⟨u, w⟩
    simp only [mem_canonicalMatching_iff, Set.mem_image, Set.mem_univ, true_and, Prod.ext_iff,
      Fin.ext_iff]
    refine ⟨fun ⟨huw, huf⟩ ↦ ⟨⟨u.1, huf⟩, rfl, huw⟩, ?_⟩
    rintro ⟨k, hk1, hk2⟩
    exact ⟨hk1.symm.trans hk2, hk1 ▸ k.2⟩
  rw [hrange, Set.ncard_image_of_injective _ hginj, Set.ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_fin]

@[simp]
theorem swap_canonicalMatching (n m f : ℕ) :
    Prod.swap '' canonicalMatching n m f = canonicalMatching m n f := by
  ext ⟨w, u⟩
  simp only [Set.mem_image, Prod.exists, Prod.swap_prod_mk, mem_canonicalMatching_iff,
    Prod.ext_iff]
  refine ⟨?_, fun ⟨hwu, hwf⟩ ↦ ⟨u, w, ⟨hwu.symm, hwu ▸ hwf⟩, rfl, rfl⟩⟩
  rintro ⟨a, b, ⟨hab, haf⟩, rfl, rfl⟩
  exact ⟨hab.symm, hab ▸ haf⟩

/-- Exchanging vertex classes preserves `F`-free graphicality for `canonicalMatching`. -/
theorem isFFreeGraphic_canonicalMatching_comm (n m f : ℕ) (C : Fin n → ℕ)
    (D : Fin m → ℕ) :
    IsFFreeGraphic D C (canonicalMatching m n f) ↔
      IsFFreeGraphic C D (canonicalMatching n m f) := by
  simpa only [swap_canonicalMatching] using isFFreeGraphic_swap_iff C D (canonicalMatching n m f)

end SymmetryAndCanonicalMatching

/-! ### 2. Berger Criterion for Canonical Matchings and Matching Comparison -/

section BergerAndCanonicalMatching

private lemma card_filter_lt_eq {n k : ℕ} (hk : k ≤ n) :
    #(univ.filter fun i : Fin n ↦ i.1 < k) = k := by
  have hbij : (univ.filter fun i : Fin n ↦ i.1 < k) = univ.map (Fin.castLEEmb hk) := by
    ext i; simp only [mem_filter, mem_univ, true_and, mem_map, Fin.castLEEmb_apply]
    exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.2⟩
  rw [hbij, Finset.card_map, Finset.card_fin]

private noncomputable def ppbgSumEquiv {n m f : ℕ} {F : Set (Fin n × Fin m)}
    (hF : IsPartialMatching F) (hcard : F.ncard = f) (hf : f ≤ min n m) :
    Fin (n + m - f) ≃ Fin n ⊕ UnpairedRight (Fin m) F :=
  let eU : UnpairedRight (Fin m) F ≃ Fin (m - f) :=
    Fintype.equivFinOfCardEq (by rw [card_unpairedRight hF, Fintype.card_fin, hcard])
  have hfm : f ≤ m := hf.trans (min_le_right n m)
  { toFun := fun r ↦
      if h : r.1 < n then .inl ⟨r.1, h⟩
      else .inr (eU.symm ⟨r.1 - n, by have := r.2; omega⟩)
    invFun := fun x ↦ match x with
      | .inl u => ⟨u.1, by have := u.2; omega⟩
      | .inr w => ⟨n + (eU w).1, by have := (eU w).2; omega⟩
    left_inv := fun r ↦ by
      dsimp only
      split_ifs with h
      · rfl
      · ext; dsimp; rw [Equiv.apply_symm_apply]; dsimp; omega
    right_inv := fun x ↦ by
      cases x with
      | inl u => simp [u.2]
      | inr w =>
        have hnot : ¬ n + (eU w).1 < n := by omega
        simp only [hnot, ↓reduceDIte, Sum.inr.injEq]
        convert eU.symm_apply_apply w using 1
        apply Equiv.injective eU
        ext; simp }

private lemma ppbgSumEquiv_of_lt {n m f : ℕ} {F : Set (Fin n × Fin m)}
    (hF : IsPartialMatching F) (hcard : F.ncard = f) (hf : f ≤ min n m)
    {r : Fin (n + m - f)} (hr : r.1 < n) :
    ppbgSumEquiv hF hcard hf r = .inl ⟨r.1, hr⟩ := by
  dsimp [ppbgSumEquiv]; simp [hr]

private lemma ppbgSumEquiv_of_ge {n m f : ℕ} {F : Set (Fin n × Fin m)}
    (hF : IsPartialMatching F) (hcard : F.ncard = f) (hf : f ≤ min n m)
    {r : Fin (n + m - f)} (hr : n ≤ r.1) :
    ∃ w : UnpairedRight (Fin m) F, ppbgSumEquiv hF hcard hf r = .inr w := by
  dsimp [ppbgSumEquiv]; simp [Nat.not_lt.mpr hr]

private lemma sum_map_ppbgInDeg {U W : Type*} [Fintype U] [Fintype W] (D : W → ℕ)
    {F : Set (U × W)} (hF : IsPartialMatching F) (φ : ℕ → ℕ) (hφ0 : φ 0 = 0) :
    ∑ x : U ⊕ UnpairedRight W F, φ (ppbgInDeg D F x) = ∑ w : W, φ (D w) := by
  classical
  let S : Finset (U ⊕ UnpairedRight W F) := univ.map (ppbgInr hF)
  have hS_zero : ∀ x ∈ Sᶜ, φ (ppbgInDeg D F x) = 0 := by
    intro x hx
    rw [mem_compl] at hx
    cases x with
    | inl u =>
      have hu : ∀ w : W, (u, w) ∉ F := fun w hw ↦
        hx (mem_map.mpr ⟨w, mem_univ w, ppbgInr_of_mem hF hw⟩)
      rw [ppbgInDeg_inl_of_not_mem D hu, hφ0]
    | inr w =>
      exact (hx (mem_map.mpr ⟨w.val, mem_univ w.val, ppbgInr_of_not_mem hF w.not_mem⟩)).elim
  rw [← Finset.sum_add_sum_compl S, Finset.sum_eq_zero hS_zero, add_zero, Finset.sum_map]
  exact Finset.sum_congr rfl fun w _ ↦ by rw [ppbgInDeg_ppbgInr hF D w]

private lemma sum_ppbgOutDeg_comp {n m f : ℕ} (C : Fin n → ℕ) {F : Set (Fin n × Fin m)}
    (hF : IsPartialMatching F) (hcard : F.ncard = f) (hf : f ≤ min n m) :
    ∑ r : Fin (n + m - f), ppbgOutDeg C F (ppbgSumEquiv hF hcard hf r) = ∑ i : Fin n, C i := by
  rw [Equiv.sum_comp (ppbgSumEquiv hF hcard hf) (ppbgOutDeg C F), Fintype.sum_sum_type]
  simp [ppbgOutDeg_inl, ppbgOutDeg_inr]

private lemma sum_ppbgInDeg_comp {n m f : ℕ} (D : Fin m → ℕ) {F : Set (Fin n × Fin m)}
    (hF : IsPartialMatching F) (hcard : F.ncard = f) (hf : f ≤ min n m) :
    ∑ r : Fin (n + m - f), ppbgInDeg D F (ppbgSumEquiv hF hcard hf r) = ∑ j : Fin m, D j := by
  rw [Equiv.sum_comp (ppbgSumEquiv hF hcard hf) (ppbgInDeg D F)]
  exact sum_map_ppbgInDeg D hF id rfl

private lemma antitone_ppbgOutDeg_comp {n m f : ℕ} {C : Fin n → ℕ} (hC : Antitone C)
    {F : Set (Fin n × Fin m)} (hF : IsPartialMatching F) (hcard : F.ncard = f)
    (hf : f ≤ min n m) :
    Antitone (ppbgOutDeg C F ∘ ppbgSumEquiv hF hcard hf) := by
  intro r₁ r₂ hr
  dsimp only [Function.comp_apply]
  by_cases h2 : r₂.1 < n
  · have h1 : r₁.1 < n := lt_of_le_of_lt hr h2
    rw [ppbgSumEquiv_of_lt hF hcard hf h1, ppbgSumEquiv_of_lt hF hcard hf h2,
      ppbgOutDeg_inl, ppbgOutDeg_inl]
    exact hC (Fin.le_def.mpr hr)
  · obtain ⟨w₂, hw₂⟩ := ppbgSumEquiv_of_ge hF hcard hf (Nat.not_lt.mp h2)
    rw [hw₂, ppbgOutDeg_inr]
    exact Nat.zero_le _

private lemma prefixSum_ppbgOutDeg_comp {n m f : ℕ} (C : Fin n → ℕ) {F : Set (Fin n × Fin m)}
    (hF : IsPartialMatching F) (hcard : F.ncard = f) (hf : f ≤ min n m)
    {k : ℕ} (hk : k ≤ n) :
    (∑ r : Fin (n + m - f) with r.1 < k, ppbgOutDeg C F (ppbgSumEquiv hF hcard hf r)) =
      ∑ i : Fin n with i.1 < k, C i := by
  have hfm : f ≤ m := hf.trans (min_le_right n m)
  refine Finset.sum_bij (fun r hr ↦ ⟨r.1, (mem_filter.mp hr).2.trans_le hk⟩)
    (fun r hr ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hr).2⟩)
    (fun r₁ _ r₂ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun i hi ↦ ⟨⟨i.1, i.2.trans_le (by omega)⟩,
      mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩, rfl⟩)
    (fun r hr ↦ ?_)
  rw [ppbgSumEquiv_of_lt hF hcard hf ((mem_filter.mp hr).2.trans_le hk), ppbgOutDeg_inl]

private lemma bergerLHS_ppbgInDeg_comp {n m f : ℕ} (D : Fin m → ℕ) {F : Set (Fin n × Fin m)}
    (hF : IsPartialMatching F) (hcard : F.ncard = f) (hf : f ≤ min n m)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    Digraph.bergerLHS (ppbgInDeg D F ∘ ppbgSumEquiv hF hcard hf) k =
      (∑ j : Fin m, min (D j) k) -
        #(univ.filter fun i : Fin n ↦ i.1 < k ∧ k ≤ ppbgInDeg D F (.inl i)) := by
  have hfm : f ≤ m := hf.trans (min_le_right n m)
  rw [Digraph.bergerLHS_eq_sum_min_sub_card _ hk1]
  dsimp only [Function.comp_apply]
  have hsum_min : ∑ r : Fin (n + m - f), min (ppbgInDeg D F (ppbgSumEquiv hF hcard hf r)) k =
      ∑ j : Fin m, min (D j) k := by
    rw [Equiv.sum_comp (ppbgSumEquiv hF hcard hf) (fun x ↦ min (ppbgInDeg D F x) k)]
    exact sum_map_ppbgInDeg D hF (min · k) (Nat.zero_min k)
  have hfilt_eq : #(univ.filter fun r : Fin (n + m - f) ↦
      r.1 < k ∧ k ≤ ppbgInDeg D F (ppbgSumEquiv hF hcard hf r)) =
      #(univ.filter fun i : Fin n ↦ i.1 < k ∧ k ≤ ppbgInDeg D F (.inl i)) := by
    refine Finset.card_bij (fun r hr ↦ ⟨r.1, (mem_filter.mp hr).2.1.trans_le hkn⟩)
      (fun r hr ↦ ?_) (fun r₁ _ r₂ _ h ↦ Fin.ext (Fin.mk.inj h)) (fun i hi ↦ ?_)
    · obtain ⟨hrk, hle⟩ := (mem_filter.mp hr).2
      rw [ppbgSumEquiv_of_lt hF hcard hf (hrk.trans_le hkn)] at hle
      exact mem_filter.mpr ⟨mem_univ _, hrk, hle⟩
    · obtain ⟨hik, hle⟩ := (mem_filter.mp hi).2
      refine ⟨⟨i.1, i.2.trans_le (by omega)⟩, mem_filter.mpr ⟨mem_univ _, hik, ?_⟩, rfl⟩
      rw [ppbgSumEquiv_of_lt hF hcard hf i.2]; exact hle
  rw [hsum_min, hfilt_eq]

private lemma card_filter_ppbgInDeg_canonicalMatching {n m f : ℕ} (D : Fin m → ℕ)
    (hf : f ≤ min n m) {k : ℕ} :
    #(univ.filter fun i : Fin n ↦
        i.1 < k ∧ k ≤ ppbgInDeg D (canonicalMatching n m f) (.inl i)) =
      #(univ.filter fun j : Fin m ↦ j.1 < min f k ∧ k ≤ D j) := by
  have hfn : f ≤ n := hf.trans (min_le_left n m)
  have hfm : f ≤ m := hf.trans (min_le_right n m)
  have hPM := isPartialMatching_canonicalMatching n m f
  have hif_of : ∀ i : Fin n, k ≤ ppbgInDeg D (canonicalMatching n m f) (.inl i) →
      i.1 < k → i.1 < f := fun i hle hik ↦ by
    by_contra hge
    have hnot : ∀ w : Fin m, (i, w) ∉ canonicalMatching n m f := fun w hw ↦
      hge (mem_canonicalMatching_iff.mp hw).2
    rw [ppbgInDeg_inl_of_not_mem D hnot] at hle
    omega
  refine Finset.card_bij (fun i hi ↦ ⟨i.1,
      (hif_of i (mem_filter.mp hi).2.2 (mem_filter.mp hi).2.1).trans_le hfm⟩)
    (fun i hi ↦ ?_) (fun i₁ _ i₂ _ h ↦ Fin.ext (Fin.mk.inj h)) (fun j hj ↦ ?_)
  · obtain ⟨hik, hle⟩ := (mem_filter.mp hi).2
    have hif := hif_of i hle hik
    have hmem : (i, (⟨i.1, hif.trans_le hfm⟩ : Fin m)) ∈ canonicalMatching n m f := by simp [hif]
    rw [ppbgInDeg_inl_of_mem hPM D hmem] at hle
    exact mem_filter.mpr ⟨mem_univ _, lt_min hif hik, hle⟩
  · obtain ⟨hjmin, hle⟩ := (mem_filter.mp hj).2
    have hjf : j.1 < f := (lt_min_iff.mp hjmin).1
    have hjk : j.1 < k := (lt_min_iff.mp hjmin).2
    have hmem : ((⟨j.1, hjf.trans_le hfn⟩ : Fin n), j) ∈ canonicalMatching n m f := by simp [hjf]
    refine ⟨⟨j.1, hjf.trans_le hfn⟩, mem_filter.mpr ⟨mem_univ _, hjk, ?_⟩, Fin.ext rfl⟩
    rw [ppbgInDeg_inl_of_mem hPM D hmem]; exact hle

private lemma bergerIndex_eq_total_of_gt {n m f : ℕ} (C : Fin n → ℕ) {F : Set (Fin n × Fin m)}
    (hF : IsPartialMatching F) (hcard : F.ncard = f) (hf : f ≤ min n m) {k : ℕ}
    (hk : Digraph.IsBergerIndex (ppbgOutDeg C F ∘ ppbgSumEquiv hF hcard hf) k)
    (hn_lt_k : n < k) :
    k = n + m - f := by
  rw [Digraph.isBergerIndex_iff] at hk
  rcases hk.2.2 with rfl | ⟨hkN_lt, hlt⟩
  · rfl
  · exfalso
    obtain ⟨w₁, hw₁⟩ := ppbgSumEquiv_of_ge hF hcard hf
      (by dsimp; omega : n ≤ (⟨k, hkN_lt⟩ : Fin _).1)
    obtain ⟨w₀, hw₀⟩ := ppbgSumEquiv_of_ge hF hcard hf
      (by dsimp; omega : n ≤ (⟨k - 1, by omega⟩ : Fin _).1)
    change ppbgOutDeg C F (ppbgSumEquiv hF hcard hf ⟨k, hkN_lt⟩) <
        ppbgOutDeg C F (ppbgSumEquiv hF hcard hf ⟨k - 1, by omega⟩) at hlt
    rw [hw₁, hw₀, ppbgOutDeg_inr, ppbgOutDeg_inr] at hlt
    exact lt_irrefl 0 hlt

private lemma bergerLHS_ppbgInDeg_total {n m f : ℕ} (D : Fin m → ℕ) {F : Set (Fin n × Fin m)}
    (hF : IsPartialMatching F) (hcard : F.ncard = f) (hf : f ≤ min n m)
    (hDn : ∀ j : Fin m, D j ≤ n) (hn_lt : n < n + m - f) :
    Digraph.bergerLHS (ppbgInDeg D F ∘ ppbgSumEquiv hF hcard hf) (n + m - f) =
      ∑ r : Fin (n + m - f), (ppbgInDeg D F ∘ ppbgSumEquiv hF hcard hf) r := by
  set N := n + m - f
  set d' := ppbgInDeg D F ∘ ppbgSumEquiv hF hcard hf
  have hd'_lt : ∀ r : Fin N, d' r < N := fun r ↦ by
    dsimp only [d', Function.comp_apply]
    cases hr : ppbgSumEquiv hF hcard hf r with
    | inl u =>
      by_cases hu : ∃ w : Fin m, (u, w) ∈ F
      · obtain ⟨w, hw⟩ := hu
        rw [ppbgInDeg_inl_of_mem hF D hw]; exact (hDn w).trans_lt hn_lt
      · rw [ppbgInDeg_inl_of_not_mem D (fun w hw ↦ hu ⟨w, hw⟩)]; omega
    | inr w =>
      rw [ppbgInDeg_inr]; exact (hDn w.val).trans_lt hn_lt
  rw [Digraph.bergerLHS_eq_sum_min_sub_card d' (by omega)]
  have hmin : ∑ r : Fin N, min (d' r) N = ∑ r : Fin N, d' r :=
    Finset.sum_congr rfl fun r _ ↦ min_eq_left (hd'_lt r).le
  have hfilt : (univ.filter fun r : Fin N ↦ r.1 < N ∧ N ≤ d' r) = ∅ := by
    ext r; simp only [mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false, not_and,
      not_le]
    exact fun _ ↦ hd'_lt r
  rw [hmin, hfilt, Finset.card_empty, Nat.sub_zero]

/-- **Berger characterization for the canonical forbidden matching**: for non-increasing
`C : Fin n → ℕ`, arbitrary `D : Fin m → ℕ`, and `f ≤ min n m`, `(C, D)` has a
`(canonicalMatching n m f)`-free bipartite realization iff `∑ i, C i = ∑ j, D j` and at every drop
index `k` of `C`,
`∑_{i < k} C i ≤ ∑ j, min (D j) k - #{j < min f k | k ≤ D j}`. -/
theorem isFFreeGraphic_canonicalMatching_iff_berger {n m f : ℕ} {C : Fin n → ℕ}
    (hC : Antitone C) (D : Fin m → ℕ) (hf : f ≤ min n m) :
    IsFFreeGraphic C D (canonicalMatching n m f) ↔
      (∑ i, C i = ∑ j, D j) ∧
      ∀ k, Matrix.IsDropIndex C k →
        (∑ i : Fin n with i.1 < k, C i) ≤
          (∑ j : Fin m, min (D j) k) -
            #(univ.filter fun j : Fin m ↦ j.1 < min f k ∧ k ≤ D j) := by
  have hPM := isPartialMatching_canonicalMatching n m f
  have hcard := ncard_canonicalMatching hf
  have hfm : f ≤ m := hf.trans (min_le_right n m)
  let e := ppbgSumEquiv hPM hcard hf
  let c' := ppbgOutDeg C (canonicalMatching n m f) ∘ e
  let d' := ppbgInDeg D (canonicalMatching n m f) ∘ e
  have hc'_anti : Antitone c' := antitone_ppbgOutDeg_comp hC hPM hcard hf
  have hsum_c' : ∑ r, c' r = ∑ i, C i := sum_ppbgOutDeg_comp C hPM hcard hf
  have hsum_d' : ∑ r, d' r = ∑ j, D j := sum_ppbgInDeg_comp D hPM hcard hf
  rw [isFFreeGraphic_iff_isDigraphic C D hPM, ← Digraph.isDigraphic_comp_equiv e]
  change Digraph.IsDigraphic c' d' ↔ _
  rcases Nat.eq_zero_or_pos n with rfl | hnpos
  · have hnodrop : ∀ k, ¬ Matrix.IsDropIndex C k := fun k hk ↦ by
      rw [Matrix.isDropIndex_iff] at hk; omega
    have hsum0 : ∑ i : Fin 0, C i = 0 := by simp
    constructor
    · intro h; refine ⟨hsum_c'.symm.trans (h.sum_eq.trans hsum_d'), fun k hk ↦ (hnodrop k hk).elim⟩
    · rintro ⟨hsum, -⟩
      have hc'0 : c' = 0 := by
        ext r; obtain ⟨w, hw⟩ := ppbgSumEquiv_of_ge hPM hcard hf (Nat.zero_le r.1)
        simp only [c', Function.comp_apply, e, hw, ppbgOutDeg_inr, Pi.zero_apply]
      have hd'0 : d' = 0 := by
        ext r; obtain ⟨w, hw⟩ := ppbgSumEquiv_of_ge hPM hcard hf (Nat.zero_le r.1)
        have hDw : D w.val = 0 := by
          have hsumD : ∑ j' : Fin m, D j' = 0 := hsum.symm.trans hsum0
          have hle := Finset.single_le_sum (f := D) (fun _ _ ↦ Nat.zero_le _) (mem_univ w.val)
          omega
        simp only [d', Function.comp_apply, e, hw, ppbgInDeg_inr, hDw, Pi.zero_apply]
      rw [hc'0, hd'0]; exact Digraph.isDigraphic_zero
  · constructor
    · intro h
      rw [Digraph.isDigraphic_iff_berger_all hc'_anti d'] at h
      refine ⟨hsum_c'.symm.trans (h.1.trans hsum_d'), fun k hk ↦ ?_⟩
      rw [Matrix.isDropIndex_iff] at hk
      have hle := h.2 k hk.1 (hk.2.1.trans (by omega))
      change (∑ r : Fin (n + m - f) with r.1 < k,
          ppbgOutDeg C (canonicalMatching n m f) (e r)) ≤ Digraph.bergerLHS d' k at hle
      rw [prefixSum_ppbgOutDeg_comp C hPM hcard hf hk.2.1,
        bergerLHS_ppbgInDeg_comp D hPM hcard hf hk.1 hk.2.1,
        card_filter_ppbgInDeg_canonicalMatching D hf] at hle
      exact hle
    · rintro ⟨hsum, hdrop⟩
      rw [Digraph.isDigraphic_iff_berger hc'_anti d']
      refine ⟨hsum_c'.trans (hsum.trans hsum_d'.symm), fun k hk ↦ ?_⟩
      have hk' := hk
      rw [Digraph.isBergerIndex_iff] at hk'
      by_cases hkn : k ≤ n
      · have hCdrop : Matrix.IsDropIndex C k := by
          rw [Matrix.isDropIndex_iff]
          refine ⟨hk'.1, hkn, ?_⟩
          rcases eq_or_lt_of_le hkn with rfl | hk_lt
          · exact Or.inl rfl
          · refine Or.inr ⟨hk_lt, ?_⟩
            rcases hk'.2.2 with rfl | ⟨hkN_lt, hlt⟩
            · omega
            · change ppbgOutDeg C (canonicalMatching n m f) (e ⟨k, hkN_lt⟩) <
                  ppbgOutDeg C (canonicalMatching n m f) (e ⟨k - 1, by omega⟩) at hlt
              rw [ppbgSumEquiv_of_lt hPM hcard hf hk_lt,
                ppbgSumEquiv_of_lt hPM hcard hf (by omega : k - 1 < n),
                ppbgOutDeg_inl, ppbgOutDeg_inl] at hlt
              exact hlt
        change (∑ r : Fin (n + m - f) with r.1 < k,
            ppbgOutDeg C (canonicalMatching n m f) (e r)) ≤ Digraph.bergerLHS d' k
        rw [prefixSum_ppbgOutDeg_comp C hPM hcard hf hkn,
          bergerLHS_ppbgInDeg_comp D hPM hcard hf hk'.1 hkn,
          card_filter_ppbgInDeg_canonicalMatching D hf]
        exact hdrop k hCdrop
      · have hn_lt_k : n < k := Nat.lt_of_not_ge hkn
        have hkN := bergerIndex_eq_total_of_gt C hPM hcard hf hk hn_lt_k
        subst hkN
        have hDn : ∀ j : Fin m, D j ≤ n := by
          have hdrop_n := hdrop n (Matrix.isDropIndex_self_of_pos hnpos)
          have hprefix_all : ∑ i : Fin n with i.1 < n, C i = ∑ i : Fin n, C i :=
            Finset.sum_congr (by ext i; simp) fun _ _ ↦ rfl
          rw [hprefix_all, hsum] at hdrop_n
          have hsum_le : ∑ j : Fin m, D j ≤ ∑ j : Fin m, min (D j) n :=
            hdrop_n.trans (Nat.sub_le _ _)
          intro j; by_contra hgt
          have hlt : ∑ j' : Fin m, min (D j') n < ∑ j' : Fin m, D j' :=
            Finset.sum_lt_sum (fun j' _ ↦ min_le_left _ _) ⟨j, mem_univ j, by
              rw [min_eq_right (Nat.lt_of_not_ge hgt).le]; exact Nat.lt_of_not_ge hgt⟩
          omega
        have hpref_eq : (∑ r : Fin (n + m - f) with r.1 < n + m - f, c' r) = ∑ r, c' r :=
          Finset.sum_congr (by ext r; simp) fun _ _ ↦ rfl
        rw [bergerLHS_ppbgInDeg_total D hPM hcard hf hDn hn_lt_k, hpref_eq, hsum_c', hsum_d', hsum]

/-- **Canonical matching dominance**: for non-increasing `C : Fin n → ℕ` and `D : Fin m → ℕ`, and
`f ≤ min n m`, if `(C, D)` admits a `(canonicalMatching n m f)`-free bipartite realization, then
`(C, D)` admits an `F`-free bipartite realization for every partial matching `F` of size `f`. -/
theorem isFFreeGraphic_of_canonicalMatching {n m f : ℕ} {C : Fin n → ℕ} {D : Fin m → ℕ}
    (hC : Antitone C) (hD : Antitone D) (hf : f ≤ min n m)
    (h0 : IsFFreeGraphic C D (canonicalMatching n m f))
    {F : Set (Fin n × Fin m)} (hF : IsPartialMatching F) (hcard : F.ncard = f) :
    IsFFreeGraphic C D F := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hnpos
  · have hf0 : f = 0 := by omega
    have hF_empty : F = ∅ := by rw [← Set.ncard_eq_zero (Set.toFinite F), hcard, hf0]
    rw [hF_empty]; rwa [hf0, canonicalMatching_zero] at h0
  · have hPM0 := isPartialMatching_canonicalMatching n m f
    have hcard0 := ncard_canonicalMatching hf
    have hfm : f ≤ m := hf.trans (min_le_right n m)
    let e0 := ppbgSumEquiv hPM0 hcard0 hf
    let eF := ppbgSumEquiv hF hcard hf
    let A0 := ppbgOutDeg C (canonicalMatching n m f) ∘ e0
    let B0 := ppbgInDeg D (canonicalMatching n m f) ∘ e0
    let AF := ppbgOutDeg C F ∘ eF
    let BF := ppbgInDeg D F ∘ eF
    have hDig0 : Digraph.IsDigraphic A0 B0 :=
      (Digraph.isDigraphic_comp_equiv e0 _ _).mpr ((isFFreeGraphic_iff_isDigraphic C D hPM0).mp h0)
    have hBerg0 := (Digraph.isDigraphic_iff_berger_all
      (antitone_ppbgOutDeg_comp hC hPM0 hcard0 hf) B0).mp hDig0
    have hDn : ∀ j : Fin m, D j ≤ n := fun j ↦ by
      simpa using h0.isBipartiteGraphic.le_card_left j
    have hsumAF : ∑ r, AF r = ∑ r, BF r := by
      dsimp only [AF, BF, Function.comp_apply]
      rw [sum_ppbgOutDeg_comp C hF hcard hf, sum_ppbgInDeg_comp D hF hcard hf]
      exact h0.isBipartiteGraphic.sum_eq
    rw [isFFreeGraphic_iff_isDigraphic C D hF, ← Digraph.isDigraphic_comp_equiv eF]
    change Digraph.IsDigraphic AF BF
    rw [Digraph.isDigraphic_iff_berger (antitone_ppbgOutDeg_comp hC hF hcard hf) BF]
    refine ⟨hsumAF, fun k hk ↦ ?_⟩
    have hk' := hk
    rw [Digraph.isBergerIndex_iff] at hk'
    by_cases hkn : k ≤ n
    · have hle0 := hBerg0.2 k hk'.1 (hkn.trans (by omega))
      change (∑ r : Fin (n + m - f) with r.1 < k,
          ppbgOutDeg C (canonicalMatching n m f) (e0 r)) ≤ Digraph.bergerLHS B0 k at hle0
      rw [prefixSum_ppbgOutDeg_comp C hPM0 hcard0 hf hkn,
        bergerLHS_ppbgInDeg_comp D hPM0 hcard0 hf hk'.1 hkn,
        card_filter_ppbgInDeg_canonicalMatching D hf] at hle0
      change (∑ r : Fin (n + m - f) with r.1 < k, ppbgOutDeg C F (eF r)) ≤
          Digraph.bergerLHS BF k
      rw [prefixSum_ppbgOutDeg_comp C hF hcard hf hkn,
        bergerLHS_ppbgInDeg_comp D hF hcard hf hk'.1 hkn]
      set qk : ℕ := #(univ.filter fun j : Fin m ↦ k ≤ D j)
      have hP0 : #(univ.filter fun j : Fin m ↦ j.1 < min f k ∧ k ≤ D j) = min f (min k qk) := by
        have hq_iff : ∀ j : Fin m, j.1 < qk ↔ k ≤ D j := fun _ ↦
          Tuple.lt_card_ge_iff_apply_ge_of_antitone hD
        have hfilt : (univ.filter fun j : Fin m ↦ j.1 < min f k ∧ k ≤ D j) =
            univ.filter fun j : Fin m ↦ j.1 < min f (min k qk) := by
          ext j; simp only [mem_filter, mem_univ, true_and, lt_min_iff, ← hq_iff j, and_assoc]
        rw [hfilt, card_filter_lt_eq ((min_le_left _ _).trans hfm)]
      set SF : Finset (Fin n) := univ.filter fun i : Fin n ↦ i.1 < k ∧ k ≤ ppbgInDeg D F (.inl i)
      have hPF_k : SF.card ≤ k := by
        have hsub : SF ⊆ univ.filter fun i : Fin n ↦ i.1 < k := fun i hi ↦
          mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2.1⟩
        exact (Finset.card_le_card hsub).trans_eq (card_filter_lt_eq hkn)
      have hSF_wit : ∀ i ∈ SF, ∃ w : Fin m, (i, w) ∈ F ∧ k ≤ D w := fun i hi ↦ by
        have hle : k ≤ ppbgInDeg D F (.inl i) := (mem_filter.mp hi).2.2
        have hex : ∃ w : Fin m, (i, w) ∈ F := by
          by_contra hno
          rw [ppbgInDeg_inl_of_not_mem D (fun w hw ↦ hno ⟨w, hw⟩)] at hle; omega
        obtain ⟨w, hw⟩ := hex
        rw [ppbgInDeg_inl_of_mem hF D hw] at hle
        exact ⟨w, hw, hle⟩
      have hPF_f : SF.card ≤ f := by
        let Ffin : Finset (Fin n × Fin m) := univ.filter (· ∈ F)
        have hFfin : Ffin.card = f := by
          rw [← hcard, ← Set.ncard_coe_finset]; congr 1; ext p; simp [Ffin]
        rw [← hFfin, ← Finset.card_attach (s := SF)]
        exact Finset.card_le_card_of_injOn (fun x ↦ (x.1, (hSF_wit x.1 x.2).choose))
          (fun x _ ↦ mem_filter.mpr ⟨mem_univ _, (hSF_wit x.1 x.2).choose_spec.1⟩)
          (fun _ _ _ _ h ↦ Subtype.ext (congrArg Prod.fst h))
      have hPF_qk : SF.card ≤ qk := by
        rw [← Finset.card_attach (s := SF)]
        exact Finset.card_le_card_of_injOn (fun x ↦ (hSF_wit x.1 x.2).choose)
          (fun x _ ↦ mem_filter.mpr ⟨mem_univ _, (hSF_wit x.1 x.2).choose_spec.2⟩)
          (fun x₁ _ x₂ _ h ↦ by
            dsimp only at h
            have hx₂ := (hSF_wit x₂.1 x₂.2).choose_spec.1
            rw [← h] at hx₂
            exact Subtype.ext (hF.2 (hSF_wit x₁.1 x₁.2).choose_spec.1 hx₂))
      rw [hP0] at hle0
      exact hle0.trans (Nat.sub_le_sub_left (le_min hPF_f (le_min hPF_k hPF_qk)) _)
    · have hn_lt_k : n < k := Nat.lt_of_not_ge hkn
      have hkN := bergerIndex_eq_total_of_gt C hF hcard hf hk hn_lt_k
      subst hkN
      have hpref_eq : (∑ r : Fin (n + m - f) with r.1 < n + m - f, AF r) = ∑ r, AF r :=
        Finset.sum_congr (by ext r; simp) fun _ _ ↦ rfl
      rw [bergerLHS_ppbgInDeg_total D hF hcard hf hDn hn_lt_k, hpref_eq, hsumAF]

end BergerAndCanonicalMatching

/-! ### 3. LEG Sequences and Automatic Parameter Regimes -/

section LEGDefinitionsAndProperties

/-- The prefix length `α = ⌊(s - n * γ₂) / (γ₁ - γ₂)⌋` of `γ₁`-entries in the `LEG` sequence. -/
def legAlpha (n γ₁ γ₂ s : ℕ) : ℕ :=
  (s - n * γ₂) / (γ₁ - γ₂)

/-- Definitional unfolding of `legAlpha`. -/
lemma legAlpha_def (n γ₁ γ₂ s : ℕ) : legAlpha n γ₁ γ₂ s = (s - n * γ₂) / (γ₁ - γ₂) := rfl

/-- The transitional middle entry `γ = s - (α * γ₁ + (n - 1 - α) * γ₂)` in the `LEG` sequence. -/
def legGamma (n γ₁ γ₂ s : ℕ) : ℕ :=
  s - (legAlpha n γ₁ γ₂ s * γ₁ + (n - 1 - legAlpha n γ₁ γ₂ s) * γ₂)

/-- Definitional unfolding of `legGamma`. -/
lemma legGamma_def (n γ₁ γ₂ s : ℕ) :
    legGamma n γ₁ γ₂ s = s - (legAlpha n γ₁ γ₂ s * γ₁ + (n - 1 - legAlpha n γ₁ γ₂ s) * γ₂) := rfl

/-- The canonical extremal `LEG` sequence of length `n`, entries in `[γ₂, γ₁]`, and sum `s`. -/
def legSeq (n γ₁ γ₂ s : ℕ) : Fin n → ℕ :=
  fun i ↦
    if i.1 < legAlpha n γ₁ γ₂ s then γ₁
    else if i.1 = legAlpha n γ₁ γ₂ s then legGamma n γ₁ γ₂ s
    else γ₂

/-- Definitional unfolding of `legSeq`. -/
lemma legSeq_def (n γ₁ γ₂ s : ℕ) :
    legSeq n γ₁ γ₂ s = fun i ↦
      if i.1 < legAlpha n γ₁ γ₂ s then γ₁
      else if i.1 = legAlpha n γ₁ γ₂ s then legGamma n γ₁ γ₂ s
      else γ₂ := rfl

@[simp, grind =]
theorem legSeq_apply (n γ₁ γ₂ s : ℕ) (i : Fin n) :
    legSeq n γ₁ γ₂ s i =
      if i.1 < legAlpha n γ₁ γ₂ s then γ₁
      else if i.1 = legAlpha n γ₁ γ₂ s then legGamma n γ₁ γ₂ s
      else γ₂ := rfl

/-- The canonical extremal `LEG` triple `(C̄, D̄, F₀)` for the simple `F`-free region
`simpleFFreeRegion s n γ₁ γ₂ m δ₁ δ₂ f`. -/
def legTriple (s n γ₁ γ₂ m δ₁ δ₂ f : ℕ) :
    (Fin n → ℕ) × (Fin m → ℕ) × Set (Fin n × Fin m) :=
  (legSeq n γ₁ γ₂ s, legSeq m δ₁ δ₂ s, canonicalMatching n m f)

/-- Definitional unfolding of `legTriple`. -/
lemma legTriple_def (s n γ₁ γ₂ m δ₁ δ₂ f : ℕ) :
    legTriple s n γ₁ γ₂ m δ₁ δ₂ f =
      (legSeq n γ₁ γ₂ s, legSeq m δ₁ δ₂ s, canonicalMatching n m f) := rfl

@[simp, grind =]
theorem legTriple_fst (s n γ₁ γ₂ m δ₁ δ₂ f : ℕ) :
    (legTriple s n γ₁ γ₂ m δ₁ δ₂ f).1 = legSeq n γ₁ γ₂ s := rfl

@[simp, grind =]
theorem legTriple_snd_fst (s n γ₁ γ₂ m δ₁ δ₂ f : ℕ) :
    (legTriple s n γ₁ γ₂ m δ₁ δ₂ f).2.1 = legSeq m δ₁ δ₂ s := rfl

@[simp, grind =]
theorem legTriple_snd_snd (s n γ₁ γ₂ m δ₁ δ₂ f : ℕ) :
    (legTriple s n γ₁ γ₂ m δ₁ δ₂ f).2.2 = canonicalMatching n m f := rfl

/-- Upper bound `legAlpha n γ₁ γ₂ s ≤ n` whenever `γ₂ < γ₁` and `s ≤ n * γ₁`. -/
theorem legAlpha_le {n γ₁ γ₂ s : ℕ} (hγ : γ₂ < γ₁) (hs_hi : s ≤ n * γ₁) :
    legAlpha n γ₁ γ₂ s ≤ n := by
  rw [legAlpha_def, ← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul (Nat.sub_pos_of_lt hγ)]
  have h1 : s - n * γ₂ ≤ (γ₁ - γ₂) * n := by
    calc s - n * γ₂ ≤ n * γ₁ - n * γ₂ := Nat.sub_le_sub_right hs_hi (n * γ₂)
      _ = n * (γ₁ - γ₂) := (Nat.mul_sub_left_distrib n γ₁ γ₂).symm
      _ = (γ₁ - γ₂) * n := Nat.mul_comm _ _
  have h2 : (γ₁ - γ₂) * n < n.succ * (γ₁ - γ₂) := by
    rw [Nat.mul_comm n.succ (γ₁ - γ₂)]
    exact Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self n) (Nat.sub_pos_of_lt hγ)
  exact h1.trans_lt h2

/-- Strict upper bound `legAlpha n γ₁ γ₂ s < n` whenever `γ₂ < γ₁`, `n * γ₂ ≤ s`, and
`s < n * γ₁`. -/
theorem legAlpha_lt {n γ₁ γ₂ s : ℕ} (hγ : γ₂ < γ₁) (hs_lo : n * γ₂ ≤ s) (hs_hi : s < n * γ₁) :
    legAlpha n γ₁ γ₂ s < n := by
  rw [legAlpha_def, Nat.div_lt_iff_lt_mul (Nat.sub_pos_of_lt hγ)]
  calc s - n * γ₂ < n * γ₁ - n * γ₂ := by omega
    _ = n * (γ₁ - γ₂) := (Nat.mul_sub_left_distrib n γ₁ γ₂).symm

/-- At the upper boundary `s = n * γ₁` (with `γ₂ < γ₁`), `legAlpha n γ₁ γ₂ s = n`. -/
theorem legAlpha_eq_of_sum_eq {n γ₁ γ₂ : ℕ} (hγ : γ₂ < γ₁) :
    legAlpha n γ₁ γ₂ (n * γ₁) = n := by
  rw [legAlpha_def, ← Nat.mul_sub_left_distrib]
  exact Nat.mul_div_cancel n (Nat.sub_pos_of_lt hγ)

/-- Remainder formula for `legGamma` when `s < n * γ₁`:
`legGamma n γ₁ γ₂ s = γ₂ + (s - n * γ₂) % (γ₁ - γ₂)`. -/
theorem legGamma_eq_add_mod {n γ₁ γ₂ s : ℕ} (hγ : γ₂ < γ₁) (hs_lo : n * γ₂ ≤ s)
    (hs_hi : s < n * γ₁) :
    legGamma n γ₁ γ₂ s = γ₂ + (s - n * γ₂) % (γ₁ - γ₂) := by
  have hα : legAlpha n γ₁ γ₂ s < n := legAlpha_lt hγ hs_lo hs_hi
  set α := legAlpha n γ₁ γ₂ s
  have hdm : (γ₁ - γ₂) * α + (s - n * γ₂) % (γ₁ - γ₂) = s - n * γ₂ :=
    Nat.div_add_mod (s - n * γ₂) (γ₁ - γ₂)
  have halg : α * γ₁ + (n - 1 - α) * γ₂ + γ₂ = (γ₁ - γ₂) * α + n * γ₂ := by
    have h1 : α * γ₁ + (n - 1 - α) * γ₂ + γ₂ = α * γ₁ + (n - 1 - α + 1) * γ₂ := by ring
    have h2 : n - 1 - α + 1 = n - α := by omega
    rw [h1, h2]
    zify [hγ.le, hα.le]; ring
  rw [legGamma_def]
  change s - (α * γ₁ + (n - 1 - α) * γ₂) = γ₂ + (s - n * γ₂) % (γ₁ - γ₂)
  omega

/-- For `γ₂ < γ₁` and `n * γ₂ ≤ s < n * γ₁`, `γ₂ ≤ legGamma n γ₁ γ₂ s < γ₁`. -/
theorem legGamma_bounds_of_lt {n γ₁ γ₂ s : ℕ} (hγ : γ₂ < γ₁) (hs_lo : n * γ₂ ≤ s)
    (hs_hi : s < n * γ₁) :
    γ₂ ≤ legGamma n γ₁ γ₂ s ∧ legGamma n γ₁ γ₂ s < γ₁ := by
  rw [legGamma_eq_add_mod hγ hs_lo hs_hi]
  have hmod := Nat.mod_lt (s - n * γ₂) (Nat.sub_pos_of_lt hγ)
  omega

/-- At the upper boundary `s = n * γ₁` (with `γ₂ < γ₁`), `legSeq` is identically `γ₁`. -/
theorem legSeq_of_sum_eq {n γ₁ γ₂ : ℕ} (hγ : γ₂ < γ₁) :
    legSeq n γ₁ γ₂ (n * γ₁) = fun _ ↦ γ₁ := by
  ext i
  simp [legSeq_apply, legAlpha_eq_of_sum_eq hγ, i.2]

/-- The `LEG` sequence `legSeq n γ₁ γ₂ s` is antitone whenever `γ₂ < γ₁` and
`n * γ₂ ≤ s ≤ n * γ₁`. -/
theorem legSeq_antitone {n γ₁ γ₂ s : ℕ} (hγ : γ₂ < γ₁) (hs_lo : n * γ₂ ≤ s)
    (hs_hi : s ≤ n * γ₁) : Antitone (legSeq n γ₁ γ₂ s) := by
  rcases eq_or_lt_of_le hs_hi with rfl | hs_lt
  · rw [legSeq_of_sum_eq hγ]; exact antitone_const
  · obtain ⟨hgam_lo, hgam_lt⟩ := legGamma_bounds_of_lt hγ hs_lo hs_lt
    intro i j hij
    simp only [legSeq_apply]
    split_ifs <;> omega

/-- Every entry of `legSeq n γ₁ γ₂ s` lies in `[γ₂, γ₁]` when `γ₂ < γ₁` and
`n * γ₂ ≤ s ≤ n * γ₁`. -/
theorem legSeq_bounds {n γ₁ γ₂ s : ℕ} (hγ : γ₂ < γ₁) (hs_lo : n * γ₂ ≤ s) (hs_hi : s ≤ n * γ₁)
    (i : Fin n) : γ₂ ≤ legSeq n γ₁ γ₂ s i ∧ legSeq n γ₁ γ₂ s i ≤ γ₁ := by
  rcases eq_or_lt_of_le hs_hi with rfl | hs_lt
  · rw [legSeq_of_sum_eq hγ]; exact ⟨hγ.le, le_rfl⟩
  · obtain ⟨hgam_lo, hgam_lt⟩ := legGamma_bounds_of_lt hγ hs_lo hs_lt
    rw [legSeq_apply]
    split_ifs <;> omega

/-- The sum of `legSeq n γ₁ γ₂ s` equals `s` whenever `γ₂ < γ₁` and `n * γ₂ ≤ s ≤ n * γ₁`. -/
theorem legSeq_sum_eq {n γ₁ γ₂ s : ℕ} (hγ : γ₂ < γ₁) (hs_lo : n * γ₂ ≤ s) (hs_hi : s ≤ n * γ₁) :
    ∑ i : Fin n, legSeq n γ₁ γ₂ s i = s := by
  rcases eq_or_lt_of_le hs_hi with rfl | hs_lt
  · rw [legSeq_of_sum_eq hγ]; simp
  · have hα : legAlpha n γ₁ γ₂ s < n := legAlpha_lt hγ hs_lo hs_lt
    set α := legAlpha n γ₁ γ₂ s
    let A : Finset (Fin n) := univ.filter fun i : Fin n ↦ i.1 < α
    let M : Finset (Fin n) := {⟨α, hα⟩}
    let B : Finset (Fin n) := univ.filter fun i : Fin n ↦ α < i.1
    have hA_card : A.card = α := card_filter_lt_eq hα.le
    have hAM_disj : Disjoint A M := by
      rw [Finset.disjoint_left]; intro i h1 h2
      simp only [A, M, mem_filter, mem_singleton, mem_univ, true_and] at h1 h2
      subst h2; exact lt_irrefl _ h1
    have hAMB_disj : Disjoint (A ∪ M) B := by
      rw [Finset.disjoint_left]; intro i hi1 hi2
      simp only [A, M, B, mem_union, mem_filter, mem_singleton, mem_univ, true_and] at hi1 hi2
      rcases hi1 with hi1 | hi1
      · omega
      · have := congrArg Fin.val hi1; dsimp at this; omega
    have hunion : A ∪ M ∪ B = (univ : Finset (Fin n)) := by
      ext i; simp only [A, M, B, mem_union, mem_filter, mem_singleton, mem_univ, true_and, iff_true]
      rcases lt_trichotomy i.1 α with h1 | h2 | h3
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr (Fin.ext h2))
      · exact Or.inr h3
    have hB_card : B.card = n - 1 - α := by
      have hcard := Finset.card_union_of_disjoint hAMB_disj
      rw [hunion, Finset.card_univ, Fintype.card_fin, Finset.card_union_of_disjoint hAM_disj,
        hA_card, Finset.card_singleton] at hcard
      omega
    have hsumA : ∑ i ∈ A, legSeq n γ₁ γ₂ s i = α * γ₁ := by
      have hconst : ∑ i ∈ A, legSeq n γ₁ γ₂ s i = ∑ _i ∈ A, γ₁ :=
        Finset.sum_congr rfl fun i hi ↦ by
          have hik : i.1 < legAlpha n γ₁ γ₂ s := (mem_filter.mp hi).2
          rw [legSeq_apply]; split_ifs; rfl
      rw [hconst, Finset.sum_const, smul_eq_mul, hA_card]
    have hsumM : ∑ i ∈ M, legSeq n γ₁ γ₂ s i = legGamma n γ₁ γ₂ s := by
      simp [legSeq_apply, M, α]
    have hsumB : ∑ i ∈ B, legSeq n γ₁ γ₂ s i = (n - 1 - α) * γ₂ := by
      have hconst : ∑ i ∈ B, legSeq n γ₁ γ₂ s i = ∑ _i ∈ B, γ₂ :=
        Finset.sum_congr rfl fun i hi ↦ by
          have hgt : legAlpha n γ₁ γ₂ s < i.1 := (mem_filter.mp hi).2
          rw [legSeq_apply]
          split_ifs
          · omega
          · omega
          · rfl
      rw [hconst, Finset.sum_const, smul_eq_mul, hB_card]
    have htotal : (∑ i : Fin n, legSeq n γ₁ γ₂ s i) =
        α * γ₁ + legGamma n γ₁ γ₂ s + (n - 1 - α) * γ₂ := by
      rw [← hunion, Finset.sum_union hAMB_disj, Finset.sum_union hAM_disj, hsumA, hsumM, hsumB]
    have hdm : (γ₁ - γ₂) * α + (s - n * γ₂) % (γ₁ - γ₂) = s - n * γ₂ :=
      Nat.div_add_mod (s - n * γ₂) (γ₁ - γ₂)
    have halg : α * γ₁ + (n - 1 - α) * γ₂ + γ₂ = (γ₁ - γ₂) * α + n * γ₂ := by
      have h1 : α * γ₁ + (n - 1 - α) * γ₂ + γ₂ = α * γ₁ + (n - 1 - α + 1) * γ₂ := by ring
      have h2 : n - 1 - α + 1 = n - α := by omega
      rw [h1, h2]
      zify [hγ.le, hα.le]; ring
    have hgam_eq : legGamma n γ₁ γ₂ s = γ₂ + (s - n * γ₂) % (γ₁ - γ₂) :=
      legGamma_eq_add_mod hγ hs_lo hs_lt
    rw [htotal, hgam_eq]
    omega

/-- Under the parameter bounds of `simpleFFreeRegion`, `legTriple` belongs to
`simpleFFreeRegion s n γ₁ γ₂ m δ₁ δ₂ f`. -/
theorem legTriple_mem_simpleFFreeRegion {s n γ₁ γ₂ m δ₁ δ₂ f : ℕ}
    (hγ : γ₂ < γ₁) (hγ₁ : γ₁ + 1 ≤ m) (hδ : δ₂ < δ₁) (hδ₁ : δ₁ + 1 ≤ n)
    (hf : f ≤ min n m) (hs_lo : max (n * γ₂) (m * δ₂) ≤ s)
    (hs_hi : s ≤ min (n * γ₁) (m * δ₁)) :
    legTriple s n γ₁ γ₂ m δ₁ δ₂ f ∈ simpleFFreeRegion s n γ₁ γ₂ m δ₁ δ₂ f := by
  have hsC_lo : n * γ₂ ≤ s := (le_max_left _ _).trans hs_lo
  have hsC_hi : s ≤ n * γ₁ := hs_hi.trans (min_le_left _ _)
  have hsD_lo : m * δ₂ ≤ s := (le_max_right _ _).trans hs_lo
  have hsD_hi : s ≤ m * δ₁ := hs_hi.trans (min_le_right _ _)
  rw [mem_simpleFFreeRegion_iff, legTriple_snd_snd, legTriple_fst, legTriple_snd_fst,
    mem_basicFFreeRegion_iff]
  refine ⟨isPartialMatching_canonicalMatching n m f, ncard_canonicalMatching hf,
    hγ₁, hδ₁, legSeq_bounds hγ hsC_lo hsC_hi, legSeq_bounds hδ hsD_lo hsD_hi,
    legSeq_sum_eq hγ hsC_lo hsC_hi, legSeq_sum_eq hδ hsD_lo hsD_hi⟩

/-- Under the parameter bounds of `basicBipartiteRegion`, `(legSeq n γ₁ γ₂ s, legSeq m δ₁ δ₂ s)`
belongs to `basicBipartiteRegion s n γ₁ γ₂ m δ₁ δ₂`. -/
theorem legPair_mem_basicBipartiteRegion {s n γ₁ γ₂ m δ₁ δ₂ : ℕ}
    (hγ : γ₂ < γ₁) (hδ : δ₂ < δ₁)
    (hs_lo : max (n * γ₂) (m * δ₂) ≤ s) (hs_hi : s ≤ min (n * γ₁) (m * δ₁)) :
    (legSeq n γ₁ γ₂ s, legSeq m δ₁ δ₂ s) ∈ basicBipartiteRegion s n γ₁ γ₂ m δ₁ δ₂ := by
  have hsC_lo : n * γ₂ ≤ s := (le_max_left _ _).trans hs_lo
  have hsC_hi : s ≤ n * γ₁ := hs_hi.trans (min_le_left _ _)
  have hsD_lo : m * δ₂ ≤ s := (le_max_right _ _).trans hs_lo
  have hsD_hi : s ≤ m * δ₁ := hs_hi.trans (min_le_right _ _)
  rw [mem_basicBipartiteRegion_iff]
  exact ⟨legSeq_bounds hγ hsC_lo hsC_hi, legSeq_bounds hδ hsD_lo hsD_hi,
    legSeq_sum_eq hγ hsC_lo hsC_hi, legSeq_sum_eq hδ hsD_lo hsD_hi⟩

/-- Automatic `F₀`-free graphicality of `legTriple` when `δ₁ < legAlpha n γ₁ γ₂ s`. -/
theorem isFFreeGraphic_legTriple_of_delta₁_lt_legAlpha {s n γ₁ γ₂ m δ₁ δ₂ f : ℕ}
    (hγ : γ₂ < γ₁) (hδ : δ₂ < δ₁) (hf : f ≤ min n m)
    (hs_lo : max (n * γ₂) (m * δ₂) ≤ s) (hs_hi : s ≤ min (n * γ₁) (m * δ₁))
    (hα : δ₁ < legAlpha n γ₁ γ₂ s) :
    IsFFreeGraphic (legSeq n γ₁ γ₂ s) (legSeq m δ₁ δ₂ s) (canonicalMatching n m f) := by
  have hsC_lo : n * γ₂ ≤ s := (le_max_left _ _).trans hs_lo
  have hsC_hi : s ≤ n * γ₁ := hs_hi.trans (min_le_left _ _)
  have hsD_lo : m * δ₂ ≤ s := (le_max_right _ _).trans hs_lo
  have hsD_hi : s ≤ m * δ₁ := hs_hi.trans (min_le_right _ _)
  set C := legSeq n γ₁ γ₂ s
  set D := legSeq m δ₁ δ₂ s
  have hC_sum : ∑ i, C i = s := legSeq_sum_eq hγ hsC_lo hsC_hi
  have hD_sum : ∑ j, D j = s := legSeq_sum_eq hδ hsD_lo hsD_hi
  rw [isFFreeGraphic_canonicalMatching_iff_berger (legSeq_antitone hγ hsC_lo hsC_hi) D hf]
  refine ⟨hC_sum.trans hD_sum.symm, fun k hk ↦ ?_⟩
  rw [Matrix.isDropIndex_iff] at hk
  have hα_le_k : legAlpha n γ₁ γ₂ s ≤ k := by
    rcases hk.2.2 with rfl | ⟨hkn, hlt⟩
    · exact legAlpha_le hγ hsC_hi
    · by_contra hkα
      have hk_lt_α : k < legAlpha n γ₁ γ₂ s := Nat.lt_of_not_ge hkα
      have h1 : C ⟨k, hkn⟩ = γ₁ := by simp [C, legSeq_apply, hk_lt_α]
      have h0 : C ⟨k - 1, by omega⟩ = γ₁ := by
        simp [C, legSeq_apply, show k - 1 < legAlpha n γ₁ γ₂ s by omega]
      change C ⟨k, hkn⟩ < C ⟨k - 1, _⟩ at hlt
      rw [h1, h0] at hlt
      exact lt_irrefl _ hlt
  have hDk : ∀ j : Fin m, D j < k := fun j ↦
    lt_of_le_of_lt (legSeq_bounds hδ hsD_lo hsD_hi j).2 (lt_of_lt_of_le hα hα_le_k)
  have hmin_eq : ∑ j : Fin m, min (D j) k = ∑ j : Fin m, D j :=
    Finset.sum_congr rfl fun j _ ↦ min_eq_left (hDk j).le
  have hfilt : (univ.filter fun j : Fin m ↦ j.1 < min f k ∧ k ≤ D j) = ∅ := by
    ext j; simp only [mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false, not_and,
      not_le]
    exact fun _ ↦ hDk j
  rw [hmin_eq, hfilt, Finset.card_empty, Nat.sub_zero, hD_sum]
  calc (∑ i : Fin n with i.1 < k, C i) ≤ ∑ i : Fin n, C i :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = s := hC_sum

/-- Automatic `F₀`-free graphicality of `legTriple` when `legAlpha n γ₁ γ₂ s < δ₂`. -/
theorem isFFreeGraphic_legTriple_of_legAlpha_lt_delta₂ {s n γ₁ γ₂ m δ₁ δ₂ f : ℕ}
    (hγ : γ₂ < γ₁) (hγ₁ : γ₁ + 1 ≤ m) (hδ : δ₂ < δ₁) (hδ₁ : δ₁ + 1 ≤ n)
    (hf : f ≤ min n m) (hs_lo : max (n * γ₂) (m * δ₂) ≤ s)
    (hs_hi : s ≤ min (n * γ₁) (m * δ₁)) (hα : legAlpha n γ₁ γ₂ s < δ₂) :
    IsFFreeGraphic (legSeq n γ₁ γ₂ s) (legSeq m δ₁ δ₂ s) (canonicalMatching n m f) := by
  have hsC_lo : n * γ₂ ≤ s := (le_max_left _ _).trans hs_lo
  have hsC_hi : s ≤ n * γ₁ := hs_hi.trans (min_le_left _ _)
  have hsD_lo : m * δ₂ ≤ s := (le_max_right _ _).trans hs_lo
  have hsD_hi : s ≤ m * δ₁ := hs_hi.trans (min_le_right _ _)
  set C := legSeq n γ₁ γ₂ s
  set D := legSeq m δ₁ δ₂ s
  have hC_sum : ∑ i, C i = s := legSeq_sum_eq hγ hsC_lo hsC_hi
  have hD_sum : ∑ j, D j = s := legSeq_sum_eq hδ hsD_lo hsD_hi
  rw [isFFreeGraphic_canonicalMatching_iff_berger (legSeq_antitone hγ hsC_lo hsC_hi) D hf]
  refine ⟨hC_sum.trans hD_sum.symm, fun k hk ↦ ?_⟩
  rw [Matrix.isDropIndex_iff] at hk
  rcases hk.2.2 with hkn_eq | ⟨hkn, hlt⟩
  · rw [hkn_eq]
    have hDn : ∀ j : Fin m, D j < n := fun j ↦
      lt_of_le_of_lt (legSeq_bounds hδ hsD_lo hsD_hi j).2 (by omega)
    have hmin_eq : ∑ j : Fin m, min (D j) n = ∑ j : Fin m, D j :=
      Finset.sum_congr rfl fun j _ ↦ min_eq_left (hDn j).le
    have hfilt : (univ.filter fun j : Fin m ↦ j.1 < min f n ∧ n ≤ D j) = ∅ := by
      ext j; simp only [mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false, not_and,
        not_le]
      exact fun _ ↦ hDn j
    have hpref : (∑ i : Fin n with i.1 < n, C i) = ∑ i : Fin n, C i :=
      Finset.sum_congr (by ext i; simp) fun _ _ ↦ rfl
    rw [hpref, hmin_eq, hfilt, Finset.card_empty, Nat.sub_zero, hC_sum, hD_sum]
  · have hk_le_α1 : k ≤ legAlpha n γ₁ γ₂ s + 1 := by
      by_contra hk_gt
      have h1 : C ⟨k, hkn⟩ = γ₂ := by
        simp [C, legSeq_apply, show ¬ k < legAlpha n γ₁ γ₂ s by omega,
          show k ≠ legAlpha n γ₁ γ₂ s by omega]
      have h0 : C ⟨k - 1, by omega⟩ = γ₂ := by
        simp [C, legSeq_apply, show ¬ k - 1 < legAlpha n γ₁ γ₂ s by omega,
          show k - 1 ≠ legAlpha n γ₁ γ₂ s by omega]
      change C ⟨k, hkn⟩ < C ⟨k - 1, _⟩ at hlt
      rw [h1, h0] at hlt
      exact lt_irrefl _ hlt
    have hk_le_D : ∀ j : Fin m, k ≤ D j := fun j ↦
      le_trans hk_le_α1 (le_trans hα (legSeq_bounds hδ hsD_lo hsD_hi j).1)
    have hmin_eq : ∑ j : Fin m, min (D j) k = m * k := by
      have hconst : ∑ j : Fin m, min (D j) k = ∑ _j : Fin m, k :=
        Finset.sum_congr rfl fun j _ ↦ min_eq_right (hk_le_D j)
      rw [hconst, Finset.sum_const, smul_eq_mul, Finset.card_fin]
    have hcard_filt : #(univ.filter fun j : Fin m ↦ j.1 < min f k ∧ k ≤ D j) ≤ k := by
      have hsub : (univ.filter fun j : Fin m ↦ j.1 < min f k ∧ k ≤ D j) ⊆
          univ.filter fun j : Fin m ↦ j.1 < min k m := fun j hj ↦
        mem_filter.mpr ⟨mem_univ _, lt_min ((mem_filter.mp hj).2.1.trans_le (min_le_right _ _))
          j.2⟩
      exact ((Finset.card_le_card hsub).trans_eq (card_filter_lt_eq (min_le_right k m))).trans
        (min_le_left k m)
    have hLHS_le : (∑ i : Fin n with i.1 < k, C i) ≤ k * γ₁ := by
      calc (∑ i : Fin n with i.1 < k, C i)
          ≤ ∑ _i ∈ (univ.filter fun i : Fin n ↦ i.1 < k), γ₁ :=
            Finset.sum_le_sum fun i _ ↦ (legSeq_bounds hγ hsC_lo hsC_hi i).2
        _ = k * γ₁ := by rw [Finset.sum_const, smul_eq_mul, card_filter_lt_eq hkn.le]
    rw [hmin_eq]
    have hkm_le : k * γ₁ ≤ m * k - k := by
      have h1 : k * γ₁ ≤ k * (m - 1) := Nat.mul_le_mul_left k (by omega)
      have h2 : k * (m - 1) = m * k - k := by rw [Nat.mul_sub_left_distrib, mul_one, mul_comm]
      omega
    exact hLHS_le.trans (hkm_le.trans (Nat.sub_le_sub_left hcard_filt (m * k)))

/-- Automatic `F₀`-free graphicality of `legTriple` when `γ₁ < β` (`β = legAlpha m δ₁ δ₂ s`). -/
theorem isFFreeGraphic_legTriple_of_gamma₁_lt_legBeta {s n γ₁ γ₂ m δ₁ δ₂ f : ℕ}
    (hγ : γ₂ < γ₁) (hδ : δ₂ < δ₁) (hf : f ≤ min n m)
    (hs_lo : max (n * γ₂) (m * δ₂) ≤ s) (hs_hi : s ≤ min (n * γ₁) (m * δ₁))
    (hβ : γ₁ < legAlpha m δ₁ δ₂ s) :
    IsFFreeGraphic (legSeq n γ₁ γ₂ s) (legSeq m δ₁ δ₂ s) (canonicalMatching n m f) := by
  rw [← isFFreeGraphic_canonicalMatching_comm]
  exact isFFreeGraphic_legTriple_of_delta₁_lt_legAlpha hδ hγ (by simpa [min_comm] using hf)
    (by simpa [max_comm] using hs_lo) (by simpa [min_comm] using hs_hi) hβ

/-- Automatic `F₀`-free graphicality of `legTriple` when `β < γ₂` (`β = legAlpha m δ₁ δ₂ s`). -/
theorem isFFreeGraphic_legTriple_of_legBeta_lt_gamma₂ {s n γ₁ γ₂ m δ₁ δ₂ f : ℕ}
    (hγ : γ₂ < γ₁) (hγ₁ : γ₁ + 1 ≤ m) (hδ : δ₂ < δ₁) (hδ₁ : δ₁ + 1 ≤ n)
    (hf : f ≤ min n m) (hs_lo : max (n * γ₂) (m * δ₂) ≤ s)
    (hs_hi : s ≤ min (n * γ₁) (m * δ₁)) (hβ : legAlpha m δ₁ δ₂ s < γ₂) :
    IsFFreeGraphic (legSeq n γ₁ γ₂ s) (legSeq m δ₁ δ₂ s) (canonicalMatching n m f) := by
  rw [← isFFreeGraphic_canonicalMatching_comm]
  exact isFFreeGraphic_legTriple_of_legAlpha_lt_delta₂ hδ hδ₁ hγ hγ₁
    (by simpa [min_comm] using hf) (by simpa [max_comm] using hs_lo)
    (by simpa [min_comm] using hs_hi) hβ

/-- Sharpness witness for automatic graphicality thresholds: for `n = m = 3`, `f = 2`,
`γ₁ = δ₁ = 2`, `γ₂ = δ₂ = 1`, `s = 5`, we have `α = 2 = δ₁`, the triple belongs to
`simpleFFreeRegion`, yet `(legSeq 3 2 1 5, legSeq 3 2 1 5, canonicalMatching 3 3 2)` is not
`F₀`-free graphic. -/
theorem legAlpha_eq_delta₁_not_isFFreeGraphic_fin3 :
    legAlpha 3 2 1 5 = 2 ∧
      legTriple 5 3 2 1 3 2 1 2 ∈ simpleFFreeRegion 5 3 2 1 3 2 1 2 ∧
      ¬ IsFFreeGraphic (legSeq 3 2 1 5) (legSeq 3 2 1 5) (canonicalMatching 3 3 2) := by
  have hα : legAlpha 3 2 1 5 = 2 := by rw [legAlpha_def]
  have hmem : legTriple 5 3 2 1 3 2 1 2 ∈ simpleFFreeRegion 5 3 2 1 3 2 1 2 :=
    legTriple_mem_simpleFFreeRegion (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hseq : legSeq 3 2 1 5 = ![2, 2, 1] := by
    ext i; fin_cases i <;> simp [legSeq_apply, legAlpha_def, legGamma_def]
  have hmatch : canonicalMatching 3 3 2 = {(0, 0), (1, 1)} := by
    ext ⟨u, w⟩; fin_cases u <;> fin_cases w <;> simp [mem_canonicalMatching_iff]
  refine ⟨hα, hmem, ?_⟩
  rw [hseq, hmatch]
  exact isBipartiteGraphic_and_not_isFFreeGraphic_fin3.2.2.2.2

end LEGDefinitionsAndProperties

/-! ### 4. Hinge-Flip Operation -/

section HingeFlip

/-- Left-class hinge-flip replacing an edge `(.inl u₁, .inr w)` by `(.inl u₂, .inr w)`. -/
def hingeFlipLeft {U W : Type*} (G : SimpleGraph (U ⊕ W)) (u₁ u₂ : U) (w : W) :
    SimpleGraph (U ⊕ W) where
  Adj x y := (G.Adj x y ∧ s(x, y) ≠ s(.inl u₁, .inr w)) ∨ s(x, y) = s(.inl u₂, .inr w)
  symm := ⟨fun _ _ h ↦ h.imp (fun ⟨ha, hs⟩ ↦ ⟨ha.symm, by simpa only [Sym2.eq_swap] using hs⟩)
    (fun hs ↦ by simpa only [Sym2.eq_swap] using hs)⟩
  loopless := ⟨fun x h ↦ by
    rcases h with ⟨hadj, _⟩ | heq
    · exact G.loopless.irrefl x hadj
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> cases h1.symm.trans h2⟩

/-- Definitional characterization of adjacency in `hingeFlipLeft`. -/
lemma hingeFlipLeft_def {U W : Type*} (G : SimpleGraph (U ⊕ W)) (u₁ u₂ : U) (w : W)
    (x y : U ⊕ W) :
    (hingeFlipLeft G u₁ u₂ w).Adj x y ↔
      (G.Adj x y ∧ s(x, y) ≠ s(.inl u₁, .inr w)) ∨ s(x, y) = s(.inl u₂, .inr w) := Iff.rfl

@[simp, grind =]
theorem hingeFlipLeft_adj {U W : Type*} (G : SimpleGraph (U ⊕ W)) (u₁ u₂ : U) (w : W)
    (x y : U ⊕ W) :
    (hingeFlipLeft G u₁ u₂ w).Adj x y ↔
      (G.Adj x y ∧ s(x, y) ≠ s(.inl u₁, .inr w)) ∨ s(x, y) = s(.inl u₂, .inr w) := Iff.rfl

theorem hingeFlipLeft_adj_inl_inr {U W : Type*} (G : SimpleGraph (U ⊕ W)) (u₁ u₂ : U) (w : W)
    (u : U) (w' : W) :
    (hingeFlipLeft G u₁ u₂ w).Adj (.inl u) (.inr w') ↔
      (G.Adj (.inl u) (.inr w') ∧ ¬ (u = u₁ ∧ w' = w)) ∨ (u = u₂ ∧ w' = w) := by
  simp only [hingeFlipLeft_adj, ne_eq, Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq,
    reduceCtorEq, false_and, or_false]

/-- `hingeFlipLeft` preserves bipartiteness on `(U, W)`. -/
theorem isBipartiteOn_hingeFlipLeft {U W : Type*} {G : SimpleGraph (U ⊕ W)}
    (hG : IsBipartiteOn G) (u₁ u₂ : U) (w : W) :
    IsBipartiteOn (hingeFlipLeft G u₁ u₂ w) := by
  rw [isBipartiteOn_iff]
  refine ⟨fun u u' hadj ↦ ?_, fun w₁ w₂ hadj ↦ ?_⟩
  · rw [hingeFlipLeft_adj] at hadj
    rcases hadj with ⟨hadj, _⟩ | heq
    · exact hG.not_adj_inl u u' hadj
    · rw [Sym2.eq_iff] at heq; rcases heq with ⟨_, h⟩ | ⟨h, _⟩ <;> cases h
  · rw [hingeFlipLeft_adj] at hadj
    rcases hadj with ⟨hadj, _⟩ | heq
    · exact hG.not_adj_inr w₁ w₂ hadj
    · rw [Sym2.eq_iff] at heq; rcases heq with ⟨h, _⟩ | ⟨_, h⟩ <;> cases h

/-- `hingeFlipLeft` preserves `IsFFreeBipartite G F` whenever `(u₂, w) ∉ F`. -/
theorem isFFreeBipartite_hingeFlipLeft {U W : Type*} {G : SimpleGraph (U ⊕ W)}
    {F : Set (U × W)} (hGF : IsFFreeBipartite G F) {u₁ u₂ : U} {w : W} (hu₂w : (u₂, w) ∉ F) :
    IsFFreeBipartite (hingeFlipLeft G u₁ u₂ w) F := by
  rw [isFFreeBipartite_iff]
  refine ⟨isBipartiteOn_hingeFlipLeft hGF.isBipartiteOn u₁ u₂ w, hGF.isPartialMatching,
    fun u w' huw' hadj ↦ ?_⟩
  rw [hingeFlipLeft_adj_inl_inr] at hadj
  rcases hadj with ⟨hadj, _⟩ | ⟨rfl, rfl⟩
  · exact hGF.not_adj_of_mem huw' hadj
  · exact hu₂w huw'

/-- Performing a valid left hinge-flip leaves all right-class degrees unchanged. -/
theorem rightDeg_hingeFlipLeft {U W : Type*} [Finite U] {G : SimpleGraph (U ⊕ W)}
    {u₁ u₂ : U} {w : W} (h1 : G.Adj (.inl u₁) (.inr w)) (h2 : ¬ G.Adj (.inl u₂) (.inr w)) :
    rightDeg (hingeFlipLeft G u₁ u₂ w) = rightDeg G := by
  have hne : u₁ ≠ u₂ := fun h ↦ h2 (h ▸ h1)
  ext w'
  by_cases hw' : w' = w
  · rcases hw' with rfl
    let S : Set U := {u : U | G.Adj (.inl u) (.inr w')}
    have heq : {u : U | (hingeFlipLeft G u₁ u₂ w').Adj (.inl u) (.inr w')} =
        insert u₂ (S \ {u₁}) := by
      ext u
      simp only [S, Set.mem_ofPred_eq, hingeFlipLeft_adj_inl_inr, Set.mem_insert_iff,
        Set.mem_sdiff, Set.mem_singleton_iff, and_true]
      tauto
    have hnot : u₂ ∉ S \ {u₁} := fun h ↦ by
      simp only [Set.mem_sdiff, S, Set.mem_ofPred_eq] at h; exact h2 h.1
    rw [rightDeg_def, rightDeg_def, heq,
      Set.ncard_insert_of_notMem hnot (Set.toFinite _),
      Set.ncard_sdiff_singleton_of_mem h1]
    have hpos : 0 < S.ncard := (Set.ncard_pos (Set.toFinite S)).mpr ⟨u₁, h1⟩
    dsimp only [S] at hpos ⊢
    omega
  · rw [rightDeg_def, rightDeg_def]
    congr 1; ext u; simp [hw']

/-- Performing a valid left hinge-flip decreases `leftDeg` at `u₁` by `1`. -/
theorem leftDeg_hingeFlipLeft_fst {U W : Type*} {G : SimpleGraph (U ⊕ W)}
    {u₁ u₂ : U} {w : W} (hne : u₁ ≠ u₂) (h1 : G.Adj (.inl u₁) (.inr w)) :
    leftDeg (hingeFlipLeft G u₁ u₂ w) u₁ = leftDeg G u₁ - 1 := by
  let S : Set W := {w' : W | G.Adj (.inl u₁) (.inr w')}
  have heq : {w' : W | (hingeFlipLeft G u₁ u₂ w).Adj (.inl u₁) (.inr w')} = S \ {w} := by
    ext w'; simp [S, hne]
  rw [leftDeg_def, leftDeg_def, heq, Set.ncard_sdiff_singleton_of_mem h1]

/-- Performing a valid left hinge-flip increases `leftDeg` at `u₂` by `1`. -/
theorem leftDeg_hingeFlipLeft_snd {U W : Type*} [Finite W] {G : SimpleGraph (U ⊕ W)}
    {u₁ u₂ : U} {w : W} (hne : u₁ ≠ u₂) (h2 : ¬ G.Adj (.inl u₂) (.inr w)) :
    leftDeg (hingeFlipLeft G u₁ u₂ w) u₂ = leftDeg G u₂ + 1 := by
  let S : Set W := {w' : W | G.Adj (.inl u₂) (.inr w')}
  have heq : {w' : W | (hingeFlipLeft G u₁ u₂ w).Adj (.inl u₂) (.inr w')} = insert w S := by
    ext w'; simp only [S, Set.mem_ofPred_eq, hingeFlipLeft_adj_inl_inr, Set.mem_insert_iff,
      hne.symm, false_and, not_false_eq_true, and_true, true_and, or_comm]
  rw [leftDeg_def, leftDeg_def, heq, Set.ncard_insert_of_notMem h2 (Set.toFinite S)]

/-- Performing a left hinge-flip preserves `leftDeg` at all vertices other than `u₁` and `u₂`. -/
theorem leftDeg_hingeFlipLeft_of_ne {U W : Type*} (G : SimpleGraph (U ⊕ W))
    {u₁ u₂ u : U} (hnu₁ : u ≠ u₁) (hnu₂ : u ≠ u₂) (w : W) :
    leftDeg (hingeFlipLeft G u₁ u₂ w) u = leftDeg G u := by
  simp only [leftDeg_def, hingeFlipLeft_adj_inl_inr, hnu₁, hnu₂, false_and, not_false_eq_true,
    and_true, or_false]

/-- Whenever `leftDeg G u₂ + 2 ≤ leftDeg G u₁` in a finite right class `W` and `F` is a partial
matching, there exists a vertex `w : W` supporting a valid `F`-free left hinge-flip `u₁ w → u₂ w`.
-/
theorem exists_hingeFlipLeft_of_leftDeg_lt {U W : Type*} [Finite W]
    {G : SimpleGraph (U ⊕ W)} {F : Set (U × W)} (hF : IsPartialMatching F)
    {u₁ u₂ : U} (hdeg : leftDeg G u₂ + 2 ≤ leftDeg G u₁) :
    ∃ w : W, G.Adj (.inl u₁) (.inr w) ∧ ¬ G.Adj (.inl u₂) (.inr w) ∧ (u₂, w) ∉ F := by
  let N₁ : Set W := {w : W | G.Adj (.inl u₁) (.inr w)}
  let N₂ : Set W := {w : W | G.Adj (.inl u₂) (.inr w)}
  let P₂ : Set W := {w : W | (u₂, w) ∈ F}
  have hsub : ¬ N₁ ⊆ N₂ ∪ P₂ := by
    intro h
    have h1 : N₁.ncard ≤ (N₂ ∪ P₂).ncard := Set.ncard_le_ncard h (Set.toFinite _)
    have h2 : (N₂ ∪ P₂).ncard ≤ N₂.ncard + P₂.ncard := Set.ncard_union_le N₂ P₂
    have h3 : P₂.ncard ≤ 1 := hF.ncard_right_le_one u₂
    have hN₁ : N₁.ncard = leftDeg G u₁ := (leftDeg_def G u₁).symm
    have hN₂ : N₂.ncard = leftDeg G u₂ := (leftDeg_def G u₂).symm
    omega
  obtain ⟨w, hw1, hw2⟩ := Set.not_subset.mp hsub
  simp only [N₁, N₂, P₂, Set.mem_union, Set.mem_ofPred_eq, not_or] at hw1 hw2
  exact ⟨w, hw1, hw2.1, hw2.2⟩

end HingeFlip

/-! ### 5. Smoothing Lemmas, `F`-Independence, and `LEG` Characterization -/

section SmoothingAndDILEG

private lemma antitone_shift {n : ℕ} {C Cbar : Fin n → ℕ} (hCa : Antitone C)
    (hCbara : Antitone Cbar) {i j : Fin n} (hij : i < j)
    (hi_min : ∀ k : Fin n, k < i → C k = Cbar k) (hi_lt : C i < Cbar i)
    (hj_drop : ∀ k : Fin n, j < k → C k < C j) :
    Antitone (fun k ↦ if k = i then C i + 1 else if k = j then C j - 1 else C k) := by
  intro a b hab
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · by_cases hai : a = i
    · subst hai
      by_cases hbj : b = j
      · subst hbj; simp only [↓reduceIte, hij.ne']; have := hCa hlt.le; omega
      · simp only [↓reduceIte, hlt.ne', hbj]; have := hCa hlt.le; omega
    · by_cases hbi : b = i
      · subst hbi
        have haj : a ≠ j := (lt_trans hlt hij).ne
        simp only [hai, haj, ↓reduceIte, hi_min a hlt]
        exact Nat.succ_le_of_lt (lt_of_lt_of_le hi_lt (hCbara hlt.le))
      · by_cases haj : a = j
        · subst haj
          simp only [hai, hbi, hlt.ne', ↓reduceIte]
          have hcb := hj_drop b hlt
          omega
        · by_cases hbj : b = j
          · subst hbj
            simp only [hai, haj, hbi, ↓reduceIte]
            have := hCa hlt.le; omega
          · simp only [hai, haj, hbi, hbj, ↓reduceIte]
            exact hCa hlt.le

private lemma potential_shift_lt {n γ₁ : ℕ} {C : Fin n → ℕ} {i j : Fin n} (hij : i < j)
    (hCi : C i < γ₁) (hCj_ge : 1 ≤ C j) (hCj_le : C j ≤ γ₁) :
    (∑ k : Fin n, (γ₁ - (if k = i then C i + 1 else if k = j then C j - 1 else C k)) *
        (n - k.1)) <
      ∑ k : Fin n, (γ₁ - C k) * (n - k.1) := by
  let C' : Fin n → ℕ := fun k ↦ if k = i then C i + 1 else if k = j then C j - 1 else C k
  have hij_ne : i ≠ j := hij.ne
  have hdiff_eq : (∑ k : Fin n, (γ₁ - C' k) * (n - k.1)) + (n - i.1) =
      (∑ k : Fin n, (γ₁ - C k) * (n - k.1)) + (n - j.1) := by
    have hterm : ∀ k : Fin n,
        (γ₁ - C' k) * (n - k.1) + (if k = i then n - i.1 else 0) =
          (γ₁ - C k) * (n - k.1) + (if k = j then n - j.1 else 0) := fun k ↦ by
      dsimp only [C']
      by_cases hki : k = i
      · rcases hki with rfl
        have hci1 : γ₁ - (C k + 1) + 1 = γ₁ - C k := by omega
        simp only [↓reduceIte, hij_ne]
        calc (γ₁ - (C k + 1)) * (n - k.1) + (n - k.1)
            = (γ₁ - (C k + 1) + 1) * (n - k.1) := by ring
          _ = (γ₁ - C k) * (n - k.1) := by rw [hci1]
      · by_cases hkj : k = j
        · rcases hkj with rfl
          have hcj1 : γ₁ - (C k - 1) = (γ₁ - C k) + 1 := by omega
          simp only [hki, ↓reduceIte]
          rw [hcj1]; ring
        · simp [hki, hkj]
    have hsum_eq := Finset.sum_congr rfl fun k (_ : k ∈ univ) ↦ hterm k
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', mem_univ, ↓reduceIte] at hsum_eq
    exact hsum_eq
  have hijv : i.1 < j.1 := hij
  have hjv : j.1 < n := j.2
  dsimp only [C'] at hdiff_eq
  omega

private lemma isFFreeGraphic_of_isFFreeGraphic_legSeq_left_lt {n m : ℕ} {γ₁ γ₂ s : ℕ}
    (hγ : γ₂ < γ₁) (hs_lo : n * γ₂ ≤ s) (hs_hi : s ≤ n * γ₁)
    {D : Fin m → ℕ} {F : Set (Fin n × Fin m)} (hF : IsPartialMatching F)
    (hleg : IsFFreeGraphic (legSeq n γ₁ γ₂ s) D F)
    {C : Fin n → ℕ} (hC_anti : Antitone C) (hC_bounds : ∀ i, γ₂ ≤ C i ∧ C i ≤ γ₁)
    (hC_sum : ∑ i, C i = s) :
    IsFFreeGraphic C D F := by
  classical
  set Cbar := legSeq n γ₁ γ₂ s
  have hCbar_anti : Antitone Cbar := legSeq_antitone hγ hs_lo hs_hi
  have hCbar_bounds : ∀ i, γ₂ ≤ Cbar i ∧ Cbar i ≤ γ₁ := legSeq_bounds hγ hs_lo hs_hi
  have hCbar_sum : ∑ i, Cbar i = s := legSeq_sum_eq hγ hs_lo hs_hi
  suffices h : ∀ p : ℕ, ∀ C : Fin n → ℕ,
      (∑ i : Fin n, (γ₁ - C i) * (n - i.1)) ≤ p →
      Antitone C → (∀ i, γ₂ ≤ C i ∧ C i ≤ γ₁) → (∑ i, C i = s) →
      IsFFreeGraphic C D F by
    exact h (∑ i : Fin n, (γ₁ - C i) * (n - i.1)) C le_rfl hC_anti hC_bounds hC_sum
  intro p
  induction p using Nat.strongRecOn with
  | ind p ih =>
    intro C hp hCa hCb hCs
    by_cases hEq : C = Cbar
    · rwa [hEq]
    · set Sdiff := univ.filter fun k : Fin n ↦ C k ≠ Cbar k
      have hne : Sdiff.Nonempty := by
        rw [Finset.filter_nonempty_iff]
        by_contra h; push Not at h; exact hEq (funext fun k ↦ h k (mem_univ k))
      set i : Fin n := Sdiff.min' hne
      have hi_ne : C i ≠ Cbar i := (mem_filter.mp (Finset.min'_mem Sdiff hne)).2
      have hi_min : ∀ k : Fin n, k < i → C k = Cbar k := fun k hki ↦ by
        by_contra hne_k
        exact not_le_of_gt hki (Finset.min'_le Sdiff k (mem_filter.mpr ⟨mem_univ k, hne_k⟩))
      have hi_lt : C i < Cbar i := by
        by_contra hge
        have hgt : Cbar i < C i := by omega
        have hi_ge_α : legAlpha n γ₁ γ₂ s ≤ i.1 := by
          by_contra hi_lt_α
          have hbar_i : Cbar i = γ₁ := by
            simp [Cbar, legSeq_apply, Nat.lt_of_not_ge hi_lt_α]
          have hbi := (hCb i).2
          omega
        have hsum_lt : ∑ k : Fin n, Cbar k < ∑ k : Fin n, C k := by
          refine Finset.sum_lt_sum (fun k _ ↦ ?_) ⟨i, mem_univ i, hgt⟩
          rcases lt_trichotomy k i with hki | rfl | hik
          · rw [hi_min k hki]
          · exact hgt.le
          · have hk_gt_α : legAlpha n γ₁ γ₂ s < k.1 := lt_of_le_of_lt hi_ge_α hik
            have hbar_k : Cbar k = γ₂ := by
              simp [Cbar, legSeq_apply, show ¬ k.1 < legAlpha n γ₁ γ₂ s by omega,
                show k.1 ≠ legAlpha n γ₁ γ₂ s by omega]
            rw [hbar_k]; exact (hCb k).1
        omega
      have hex_j0 : ∃ j₀ : Fin n, i < j₀ ∧ Cbar j₀ < C j₀ := by
        by_contra hno; push Not at hno
        have hsum_lt : ∑ k : Fin n, C k < ∑ k : Fin n, Cbar k := by
          refine Finset.sum_lt_sum (fun k _ ↦ ?_) ⟨i, mem_univ i, hi_lt⟩
          rcases lt_trichotomy k i with hki | rfl | hik
          · rw [hi_min k hki]
          · exact hi_lt.le
          · exact hno k hik
        omega
      obtain ⟨j₀, hij₀, hj₀_gt⟩ := hex_j0
      set Sblk : Finset (Fin n) := univ.filter fun k : Fin n ↦ j₀ ≤ k ∧ C k = C j₀
      have hSblk_ne : Sblk.Nonempty := ⟨j₀, mem_filter.mpr ⟨mem_univ j₀, le_rfl, rfl⟩⟩
      set j : Fin n := Sblk.max' hSblk_ne
      have hj_mem := Finset.max'_mem Sblk hSblk_ne
      have hj₀_le_j : j₀ ≤ j := (mem_filter.mp hj_mem).2.1
      have hCj_eq : C j = C j₀ := (mem_filter.mp hj_mem).2.2
      have hij : i < j := lt_of_lt_of_le hij₀ hj₀_le_j
      have hj_gt : Cbar j < C j := (hCbar_anti hj₀_le_j).trans_lt (hj₀_gt.trans_eq hCj_eq.symm)
      have hj_drop : ∀ k : Fin n, j < k → C k < C j := fun k hjk ↦
        lt_of_le_of_ne (hCa hjk.le) fun hck ↦ not_le_of_gt hjk
          (Finset.le_max' Sblk k (mem_filter.mpr ⟨mem_univ k, hj₀_le_j.trans hjk.le,
            hck.trans hCj_eq⟩))
      have hCi_lt_γ₁ : C i < γ₁ := lt_of_lt_of_le hi_lt (hCbar_bounds i).2
      have hCj_gt_γ₂ : γ₂ < C j := lt_of_le_of_lt (hCbar_bounds j).1 hj_gt
      let C' : Fin n → ℕ := fun k ↦ if k = i then C i + 1 else if k = j then C j - 1 else C k
      have hC'b : ∀ k, γ₂ ≤ C' k ∧ C' k ≤ γ₁ := fun k ↦ by
        dsimp only [C']; split_ifs
        · exact ⟨by have := (hCb i).1; omega, by omega⟩
        · exact ⟨by omega, by have := (hCb j).2; omega⟩
        · exact hCb k
      have hC'a : Antitone C' := antitone_shift hCa hCbar_anti hij hi_min hi_lt hj_drop
      have hC's : ∑ k, C' k = s := by
        have hij_ne : i ≠ j := hij.ne
        have h1 : ∀ k : Fin n, C' k + (if k = j then 1 else 0) =
            C k + (if k = i then 1 else 0) := fun k ↦ by
          dsimp only [C']
          by_cases hki : k = i
          · subst hki; simp [hij_ne]
          · by_cases hkj : k = j
            · subst hkj; simp [hki]; omega
            · simp [hki, hkj]
        have h2 := Finset.sum_congr rfl fun k (_ : k ∈ univ) ↦ h1 k
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', mem_univ, ↓reduceIte] at h2
        omega
      have hpot := potential_shift_lt hij hCi_lt_γ₁ (by omega) (hCb j).2
      rcases ih (∑ k : Fin n, (γ₁ - C' k) * (n - k.1)) (lt_of_lt_of_le hpot hp) C' le_rfl
        hC'a hC'b hC's with ⟨G', hG'F, hG'l, hG'r⟩
      have hij_deg : leftDeg G' j + 2 ≤ leftDeg G' i := by
        rw [hG'l]
        have hle_ij : C j ≤ C i := hCa hij.le
        simp only [C', ↓reduceIte, hij.ne']
        omega
      obtain ⟨w, hw1, hw2, hwF⟩ := exists_hingeFlipLeft_of_leftDeg_lt hF hij_deg
      refine ⟨hingeFlipLeft G' i j w, isFFreeBipartite_hingeFlipLeft hG'F hwF, ?_, ?_⟩
      · ext k
        by_cases hki : k = i
        · subst hki; rw [leftDeg_hingeFlipLeft_fst hij.ne hw1, hG'l]; simp [C']
        · by_cases hkj : k = j
          · subst hkj; rw [leftDeg_hingeFlipLeft_snd hij.ne hw2, hG'l]
            simp only [C', hij.ne', ↓reduceIte]; omega
          · rw [leftDeg_hingeFlipLeft_of_ne G' hki hkj w, hG'l]
            simp [C', hki, hkj]
      · rw [rightDeg_hingeFlipLeft hw1 hw2, hG'r]

/-- **Left-smoothing lemma**: for fixed `D : Fin m → ℕ` and partial matching `F`, if
`(legSeq n γ₁ γ₂ s, D, F)` is `F`-free graphic (with `γ₂ ≤ γ₁` and `n * γ₂ ≤ s ≤ n * γ₁`),
then `(C, D, F)` is `F`-free graphic for every antitone `C` in `[γ₂, γ₁]` with sum `s`. -/
theorem isFFreeGraphic_of_isFFreeGraphic_legSeq_left {n m : ℕ} {γ₁ γ₂ s : ℕ}
    (hγ : γ₂ ≤ γ₁) (hs_lo : n * γ₂ ≤ s) (hs_hi : s ≤ n * γ₁)
    {D : Fin m → ℕ} {F : Set (Fin n × Fin m)} (hF : IsPartialMatching F)
    (hleg : IsFFreeGraphic (legSeq n γ₁ γ₂ s) D F)
    {C : Fin n → ℕ} (hC_anti : Antitone C) (hC_bounds : ∀ i, γ₂ ≤ C i ∧ C i ≤ γ₁)
    (hC_sum : ∑ i, C i = s) :
    IsFFreeGraphic C D F := by
  rcases eq_or_lt_of_le hγ with hγ_eq | hγ_lt
  · rw [← hγ_eq] at hleg
    have hEq : C = legSeq n γ₂ γ₂ s := by
      ext i
      have hC_i : C i = γ₂ := le_antisymm (hγ_eq ▸ (hC_bounds i).2) (hC_bounds i).1
      have hsum_eq : s = n * γ₂ := by
        calc s = ∑ k : Fin n, C k := hC_sum.symm
          _ = ∑ _k : Fin n, γ₂ := Finset.sum_congr rfl fun k _ ↦
              le_antisymm (hγ_eq ▸ (hC_bounds k).2) (hC_bounds k).1
          _ = n * γ₂ := by simp
      have hleg_i : legSeq n γ₂ γ₂ s i = γ₂ := by
        rw [legSeq_apply]
        have hα0 : legAlpha n γ₂ γ₂ s = 0 := by rw [legAlpha_def, Nat.sub_self, Nat.div_zero]
        have hgam : legGamma n γ₂ γ₂ s = γ₂ := by
          rw [legGamma_def, hα0, zero_mul, zero_add, Nat.sub_zero, hsum_eq]
          have hn1 : 1 ≤ n := Nat.pos_of_ne_zero (fun hn0 ↦ Fin.elim0 (hn0 ▸ i))
          have hm1 : (n - 1) * γ₂ + γ₂ = n * γ₂ := by
            calc (n - 1) * γ₂ + γ₂ = (n - 1 + 1) * γ₂ := by ring
              _ = n * γ₂ := by rw [Nat.sub_add_cancel hn1]
          omega
        simp [hα0, hgam]
      exact hC_i.trans hleg_i.symm
    rwa [hEq]
  · exact isFFreeGraphic_of_isFFreeGraphic_legSeq_left_lt hγ_lt hs_lo hs_hi hF hleg
      hC_anti hC_bounds hC_sum

/-- **Right-smoothing lemma**: for fixed `C : Fin n → ℕ` and partial matching `F`, if
`(C, legSeq m δ₁ δ₂ s, F)` is `F`-free graphic (with `δ₂ ≤ δ₁` and `m * δ₂ ≤ s ≤ m * δ₁`),
then `(C, D, F)` is `F`-free graphic for every antitone `D` in `[δ₂, δ₁]` with sum `s`. -/
theorem isFFreeGraphic_of_isFFreeGraphic_legSeq_right {n m : ℕ} {δ₁ δ₂ s : ℕ}
    (hδ : δ₂ ≤ δ₁) (hs_lo : m * δ₂ ≤ s) (hs_hi : s ≤ m * δ₁)
    {C : Fin n → ℕ} {F : Set (Fin n × Fin m)} (hF : IsPartialMatching F)
    (hleg : IsFFreeGraphic C (legSeq m δ₁ δ₂ s) F)
    {D : Fin m → ℕ} (hD_anti : Antitone D) (hD_bounds : ∀ j, δ₂ ≤ D j ∧ D j ≤ δ₁)
    (hD_sum : ∑ j, D j = s) :
    IsFFreeGraphic C D F := by
  rw [← isFFreeGraphic_swap_iff]
  exact isFFreeGraphic_of_isFFreeGraphic_legSeq_left hδ hs_lo hs_hi
    ((isPartialMatching_swap_iff F).mpr hF) hleg.symm hD_anti hD_bounds hD_sum

/-- Passing from `canonicalMatching n m f` to an arbitrary partial matching `F` of cardinality `f`
on the `LEG` degree sequences `(legSeq n γ₁ γ₂ s, legSeq m δ₁ δ₂ s)`. -/
theorem isFFreeGraphic_legTriple_of_canonicalMatching {s n γ₁ γ₂ m δ₁ δ₂ f : ℕ}
    (hγ : γ₂ < γ₁) (hδ : δ₂ < δ₁) (hf : f ≤ min n m)
    (hs_lo : max (n * γ₂) (m * δ₂) ≤ s) (hs_hi : s ≤ min (n * γ₁) (m * δ₁))
    (hleg : IsFFreeGraphic (legSeq n γ₁ γ₂ s) (legSeq m δ₁ δ₂ s) (canonicalMatching n m f))
    {F : Set (Fin n × Fin m)} (hF : IsPartialMatching F) (hcard : F.ncard = f) :
    IsFFreeGraphic (legSeq n γ₁ γ₂ s) (legSeq m δ₁ δ₂ s) F :=
  isFFreeGraphic_of_canonicalMatching
    (legSeq_antitone hγ ((le_max_left _ _).trans hs_lo) (hs_hi.trans (min_le_left _ _)))
    (legSeq_antitone hδ ((le_max_right _ _).trans hs_lo) (hs_hi.trans (min_le_right _ _)))
    hf hleg hF hcard

/-- **LEG characterization of full `F`-free graphicality**: under the non-emptiness parameter
conditions for `simpleFFreeRegion s n γ₁ γ₂ m δ₁ δ₂ f` (with `γ₂ < γ₁`, `δ₂ < δ₁`), the simple
`F`-free region is fully `F`-free graphic if and only if the single canonical `LEG` triple
`(legSeq n γ₁ γ₂ s, legSeq m δ₁ δ₂ s, canonicalMatching n m f)` is `F`-free graphic. -/
theorem isFullyFFreeGraphic_simpleFFreeRegion_iff_leg {s n γ₁ γ₂ m δ₁ δ₂ f : ℕ}
    (hγ : γ₂ < γ₁) (hγ₁ : γ₁ + 1 ≤ m) (hδ : δ₂ < δ₁) (hδ₁ : δ₁ + 1 ≤ n)
    (hf : f ≤ min n m) (hs_lo : max (n * γ₂) (m * δ₂) ≤ s)
    (hs_hi : s ≤ min (n * γ₁) (m * δ₁)) :
    IsFullyFFreeGraphic (simpleFFreeRegion s n γ₁ γ₂ m δ₁ δ₂ f) ↔
      IsFFreeGraphic (legSeq n γ₁ γ₂ s) (legSeq m δ₁ δ₂ s) (canonicalMatching n m f) := by
  constructor
  · intro hfull
    exact hfull (legTriple s n γ₁ γ₂ m δ₁ δ₂ f)
      (legTriple_mem_simpleFFreeRegion hγ hγ₁ hδ hδ₁ hf hs_lo hs_hi)
  · intro hleg ⟨C, D, F⟩ ht
    rw [mem_simpleFFreeRegion_iff, mem_basicFFreeRegion_iff] at ht
    rcases ht with ⟨hPM, hcard, -, -, hCb, hDb, hCs, hDs⟩
    let σ := Tuple.sortDesc C
    let τ := Tuple.sortDesc D
    let C' := C ∘ σ
    let D' := D ∘ τ
    let F' := relabelMatching σ τ F
    have hF' : IsPartialMatching F' := (isPartialMatching_relabelMatching_iff σ τ F).mpr hPM
    have h1 : IsFFreeGraphic (legSeq n γ₁ γ₂ s) (legSeq m δ₁ δ₂ s) F' :=
      isFFreeGraphic_legTriple_of_canonicalMatching hγ hδ hf hs_lo hs_hi hleg hF'
        ((ncard_relabelMatching σ τ F).trans hcard)
    have h2 : IsFFreeGraphic (legSeq n γ₁ γ₂ s) D' F' :=
      isFFreeGraphic_of_isFFreeGraphic_legSeq_right hδ.le ((le_max_right _ _).trans hs_lo)
        (hs_hi.trans (min_le_right _ _)) hF' h1 (Tuple.antitone_sortDesc D)
        (fun j ↦ hDb (τ j)) ((Equiv.sum_comp τ D).trans hDs)
    have h3 : IsFFreeGraphic C' D' F' :=
      isFFreeGraphic_of_isFFreeGraphic_legSeq_left hγ.le ((le_max_left _ _).trans hs_lo)
        (hs_hi.trans (min_le_left _ _)) hF' h2 (Tuple.antitone_sortDesc C)
        (fun i ↦ hCb (σ i)) ((Equiv.sum_comp σ C).trans hCs)
    exact (isFFreeGraphic_comp_equiv σ τ C D F).mp h3

/-- **LEG characterization of full bipartite graphicality**: under `γ₂ < γ₁`, `δ₂ < δ₁`, and
`max (n * γ₂) (m * δ₂) ≤ s ≤ min (n * γ₁) (m * δ₁)` (allowing full degree bounds `γ₁ ≤ m`,
`δ₁ ≤ n`), `basicBipartiteRegion s n γ₁ γ₂ m δ₁ δ₂` is fully bipartite graphic if and only if
`(legSeq n γ₁ γ₂ s, legSeq m δ₁ δ₂ s)` is bipartite graphic. -/
theorem isFullyBipartiteGraphic_basicBipartiteRegion_iff_leg {s n γ₁ γ₂ m δ₁ δ₂ : ℕ}
    (hγ : γ₂ < γ₁) (hδ : δ₂ < δ₁)
    (hs_lo : max (n * γ₂) (m * δ₂) ≤ s) (hs_hi : s ≤ min (n * γ₁) (m * δ₁)) :
    IsFullyBipartiteGraphic (basicBipartiteRegion s n γ₁ γ₂ m δ₁ δ₂) ↔
      IsBipartiteGraphic (legSeq n γ₁ γ₂ s) (legSeq m δ₁ δ₂ s) := by
  constructor
  · intro hfull
    exact hfull (legSeq n γ₁ γ₂ s, legSeq m δ₁ δ₂ s)
      (legPair_mem_basicBipartiteRegion hγ hδ hs_lo hs_hi)
  · intro hleg ⟨C, D⟩ hp
    rw [mem_basicBipartiteRegion_iff] at hp
    rcases hp with ⟨hCb, hDb, hCs, hDs⟩
    let σ := Tuple.sortDesc C
    let τ := Tuple.sortDesc D
    let C' := C ∘ σ
    let D' := D ∘ τ
    have h1 : IsFFreeGraphic (legSeq n γ₁ γ₂ s) (legSeq m δ₁ δ₂ s) (∅ : Set (Fin n × Fin m)) :=
      (isFFreeGraphic_empty _ _).mpr hleg
    have h2 : IsFFreeGraphic (legSeq n γ₁ γ₂ s) D' (∅ : Set (Fin n × Fin m)) :=
      isFFreeGraphic_of_isFFreeGraphic_legSeq_right hδ.le ((le_max_right _ _).trans hs_lo)
        (hs_hi.trans (min_le_right _ _)) isPartialMatching_empty h1
        (Tuple.antitone_sortDesc D) (fun j ↦ hDb (τ j)) ((Equiv.sum_comp τ D).trans hDs)
    have h3 : IsFFreeGraphic C' D' (∅ : Set (Fin n × Fin m)) :=
      isFFreeGraphic_of_isFFreeGraphic_legSeq_left hγ.le ((le_max_left _ _).trans hs_lo)
        (hs_hi.trans (min_le_left _ _)) isPartialMatching_empty h2
        (Tuple.antitone_sortDesc C) (fun i ↦ hCb (σ i)) ((Equiv.sum_comp σ C).trans hCs)
    exact (isBipartiteGraphic_comp_equiv σ τ C D).mp ((isFFreeGraphic_empty C' D').mp h3)

end SmoothingAndDILEG

end Papers.arxiv_2610_35777

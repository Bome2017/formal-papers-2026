module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghislain Fourier, "On facet gaps of
   order and chain polytopes", arXiv:2608.19989 (v1), https://arxiv.org/abs/2608.19989v1.
   Original paper copyright (c) 2026 Ghislain Fourier, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.OrderPolytope.Facets
public import PaperLib.Order.Lattice.WithBotTop

/-!
# The Facet Gap and Star Elements of Finite Posets

This module formalizes $\mathrm{gap}(P) = f_{|P|-1}(\mathcal{C}(P)) - f_{|P|-1}(\mathcal{O}(P))$
$= \sum_{q \in P} (d(q)-1)(r(q)-1) = \sum_{q \in \mathrm{St}(P)} w(q)$ for a finite poset $P$
(Sections 1–2 of Ghislain Fourier, *On facet gaps of order and chain polytopes*,
`arXiv:2608.19989v1`), in `namespace Papers.arxiv_2608_19989`.

## Main declarations & source correspondence (`main__1_.tex`, `arXiv:2608.19989v1`)

- Section 1 (`\eqref{eq:basic-facets}`, `\eqref{eq:intro-formula}`): `posetFacetGap`,
  `posetFacetGap_def`, `posetFacetGap_of_isEmpty`, `posetFacetGap_eq_card_isFacet_sub`,
  `posetFacetGap_eq_card_add_maxChain_sub`, `posetFacetGap_eq_of_orderIso`, and
  `WithBotTop` covers (`bot_covBy_coe_withBotTop_iff`, `coe_covBy_top_withBotTop_iff`,
  `coe_covBy_coe_withBotTop_iff`, `not_top_covBy_withBotTop`, `not_covBy_bot_withBotTop`).
- Section 2: `downMaxChainCount`, `downMaxChainCount_eq_card_maxChain_Iic`,
  `one_le_downMaxChainCount`, `downMaxChainCount_eq_one_of_isMin`,
  `downMaxChainCount_eq_one_iff_isChain_Iio`, `two_le_downMaxChainCount_iff`,
  `downMaxChainCount_mul_interval_le`, `downMaxChainCount_le_of_le`, `upCoverCount`,
  `upCoverCount_eq_one_of_isMax`, `upCoverCount_eq_card_covBy_of_not_isMax`,
  `one_le_upCoverCount`, `upCoverCount_eq_one_iff`, `IsStarElement`, `starElements`, `starWeight`,
  `starWeight_cast_int`, `starWeight_pos_iff`, `starWeight_eq_zero_iff` (`_def`/`_iff`/`mem_*`).
- Theorem 2.1 (`\label{thm:gap-formula}`, `\eqref{eq:gap-formula}`, `\eqref{eq:dr-doublecount}`):
  `downMaxChainCount_eq_sum_covBy_of_not_isMin`, `sum_upCoverCount`,
  `sum_downMaxChainCount_mul_upCoverCount`, `posetFacetGap_eq_sum`,
  `posetFacetGap_eq_sum_starWeight`, `posetFacetGap_eq_sum_starElements`, `posetFacetGap_nonneg`,
  `faceCount_orderPolytope_add_sum_starElements_eq`.

## Formalization Notes: None. -/

public section

namespace Papers.arxiv_2608_19989

open Order Set Finset

section MaxChainHelpers

private lemma isMaxChain_coe_finset_iff {α : Type*} [LE α] [Finite α] {K : Finset α} :
    IsMaxChain (· ≤ ·) (K : Set α) ↔ IsChain (· ≤ ·) (K : Set α) ∧
      ∀ K' : Finset α, IsChain (· ≤ ·) (K' : Set α) → K ⊆ K' → K = K' := by
  refine ⟨fun h ↦ ⟨h.1, fun K' hK' hsub ↦ Finset.coe_inj.mp (h.2 hK' (coe_subset.mpr hsub))⟩,
    fun ⟨hK, hmax⟩ ↦ ⟨hK, fun T hT hKT ↦ ?_⟩⟩
  have hT' : (T.toFinite.toFinset : Set α) = T := Set.Finite.coe_toFinset _
  rw [← hT', ← hmax T.toFinite.toFinset (hT'.symm ▸ hT) (coe_subset.mp (hT'.symm ▸ hKT))]

private lemma exists_isMaxChain_superset {α : Type*} [PartialOrder α] [Finite α]
    {K₀ : Finset α} (hK₀ : IsChain (· ≤ ·) (K₀ : Set α)) :
    ∃ K : Finset α, IsMaxChain (· ≤ ·) (K : Set α) ∧ K₀ ⊆ K := by
  obtain ⟨M, hM, hsub⟩ := hK₀.exists_maxChain
  exact ⟨M.toFinite.toFinset, M.toFinite.coe_toFinset.symm ▸ hM,
    coe_subset.mp (M.toFinite.coe_toFinset.symm ▸ hsub)⟩

private lemma nonempty_finset_isMaxChain (α : Type*) [PartialOrder α] [Finite α] :
    Nonempty {C : Finset α // IsMaxChain (· ≤ ·) (C : Set α)} :=
  let ⟨C, hC, _⟩ := exists_isMaxChain_superset (α := α) (K₀ := ∅) (by simp); ⟨⟨C, hC⟩⟩

private lemma mem_of_isMaxChain_insert {α : Type*} [LE α] {K : Finset α}
    (hK : IsMaxChain (· ≤ ·) (K : Set α)) {s : α} (hs : ∀ u ∈ K, s ≤ u ∨ u ≤ s) : s ∈ K :=
  Finset.mem_coe.mp (hK.2 (hK.1.insert fun u hu _ ↦ hs u hu) (Set.subset_insert s _) ▸
    Set.mem_insert s _)

private lemma exists_greatest_of_chain {α : Type*} [PartialOrder α] {K : Finset α}
    (hK : IsChain (· ≤ ·) (K : Set α)) (hKne : K.Nonempty) : ∃ m ∈ K, ∀ r ∈ K, r ≤ m := by
  classical
  obtain ⟨m, hmK, hmmax⟩ := K.exists_maximal hKne
  exact ⟨m, hmK, fun r hr ↦ (hK.total hr hmK).elim id (hmmax hr)⟩

private lemma eq_filter_of_isMaxChain_map_subset {α β : Type*} [LE α] [Fintype α] [LE β]
    [DecidableEq β] (ι : α ↪o β) {K : Finset α} (hK : IsMaxChain (· ≤ ·) (K : Set α))
    {T : Finset β} (hT : IsChain (· ≤ ·) (T : Set β)) (hsub : K.map ι.toEmbedding ⊆ T) :
    K = Finset.univ.filter fun u : α ↦ ι u ∈ T := (isMaxChain_coe_finset_iff.mp hK).2 _
  (by simpa [Set.preimage, Finset.coe_filter] using hT.preimage_embedding ι)
  fun _ hu ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub (Finset.mem_map_of_mem _ hu)⟩

private lemma isMaxChain_filter_of_fwd {α β : Type*} [LE α] [Fintype α] [LE β] [Finite β]
    [DecidableEq β] (ι : α ↪o β) {C : Finset β} (hC : IsMaxChain (· ≤ ·) (C : Set β))
    (fwd : Finset α → Finset β) (hfwd_ch : ∀ {T' : Finset α},
      IsChain (· ≤ ·) (T' : Set α) → IsChain (· ≤ ·) (fwd T' : Set β))
    (hfwd_mono : ∀ {A B}, A ⊆ B → fwd A ⊆ fwd B)
    (hmem_fwd : ∀ (T' : Finset α) (v : α), v ∈ T' → ι v ∈ fwd T')
    (hfwd_eq : fwd (Finset.univ.filter fun v : α ↦ ι v ∈ C) = C) :
    IsMaxChain (· ≤ ·) ((Finset.univ.filter fun v : α ↦ ι v ∈ C : Finset α) : Set α) :=
  isMaxChain_coe_finset_iff.mpr
    ⟨(by simpa [Set.preimage, Finset.coe_filter] using hC.1.preimage_embedding ι),
      fun T' hT' hsub ↦ Finset.Subset.antisymm hsub fun v hv ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (isMaxChain_coe_finset_iff.mp hC).2 _ (hfwd_ch hT')
          (hfwd_eq ▸ hfwd_mono hsub) ▸ hmem_fwd T' v hv⟩⟩

private noncomputable def maxChainAdjoinComparableEquiv {α β : Type*} [PartialOrder α] [Finite α]
    [PartialOrder β] [Finite β] (b₀ : β) (hb₀ : ∀ z : β, b₀ ≤ z ∨ z ≤ b₀) (ι : α ↪o β)
    (hne : ∀ u : α, ι u ≠ b₀) (hcases : ∀ z : β, z = b₀ ∨ ∃ u : α, ι u = z) :
    {K : Finset α // IsMaxChain (· ≤ ·) (K : Set α)} ≃
      {C : Finset β // IsMaxChain (· ≤ ·) (C : Set β)} := by classical
  have : Fintype α := Fintype.ofFinite α
  let fwd (K : Finset α) := insert b₀ (K.map ι.toEmbedding)
  have hfwd_ch {K : Finset α} (hK : IsChain (· ≤ ·) (K : Set α)) :
      IsChain (· ≤ ·) (fwd K : Set β) := (Finset.coe_insert b₀ _).symm ▸
    (Finset.coe_map _ _ ▸ IsChain.image_embedding_iff.mpr hK).insert fun z _ _ ↦ hb₀ z
  refine Equiv.ofBijective (fun ⟨K, hK⟩ ↦ ⟨fwd K, isMaxChain_coe_finset_iff.mpr ⟨hfwd_ch hK.1,
    fun C' hC' hsub ↦ Finset.Subset.antisymm hsub fun z hz ↦ (hcases z).elim
      (· ▸ Finset.mem_insert_self _ _) fun ⟨u, hu⟩ ↦ hu ▸ Finset.mem_insert_of_mem
        (Finset.mem_map_of_mem _ (eq_filter_of_isMaxChain_map_subset ι hK hC'
          ((Finset.subset_insert _ _).trans hsub) ▸
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu ▸ hz⟩))⟩⟩) ⟨?_, fun ⟨C, hC⟩ ↦ ?_⟩
  · rintro ⟨K₁, _⟩ ⟨K₂, _⟩ hEq; refine Subtype.ext (Finset.ext fun u ↦ ?_)
    simpa [fwd, hne u, ι.injective.eq_iff] using
      Finset.ext_iff.mp (congrArg Subtype.val hEq) (ι u)
  · have hb := mem_of_isMaxChain_insert hC fun z _ ↦ hb₀ z
    have hfwd_K : fwd (Finset.univ.filter fun u : α ↦ ι u ∈ C) = C := Finset.ext fun z ↦ by
      rcases hcases z with rfl | ⟨u, rfl⟩ <;> simp [fwd, hb, hne]
    exact ⟨⟨_, isMaxChain_filter_of_fwd ι hC fwd hfwd_ch
      (fun h ↦ Finset.insert_subset_insert b₀ (Finset.map_subset_map.mpr h))
      (fun _ _ hv ↦ Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ hv)) hfwd_K⟩,
      Subtype.ext hfwd_K⟩

private def maxChainOrderIsoEquiv {α β : Type*} [PartialOrder α] [PartialOrder β]
    (e : α ≃o β) :
    {C : Finset α // IsMaxChain (· ≤ ·) (C : Set α)} ≃
      {C : Finset β // IsMaxChain (· ≤ ·) (C : Set β)} where
  toFun C := ⟨C.1.map e.toEquiv.toEmbedding, by simpa [Finset.coe_map] using C.2.image e⟩
  invFun D := ⟨D.1.map e.symm.toEquiv.toEmbedding,
    by simpa [Finset.coe_map] using D.2.image e.symm⟩
  left_inv _ := Subtype.ext (by ext; simp)
  right_inv _ := Subtype.ext (by ext; simp)

end MaxChainHelpers

/-! ### Part 1: Facet gap $\mathrm{gap}(P)$ -/

section FacetGap

variable (P : Type*) [PartialOrder P] [Fintype P]

/-- The facet gap $\mathrm{gap}(P) = f_{|P|-1}(\mathcal{C}(P)) - f_{|P|-1}(\mathcal{O}(P))$. -/
noncomputable def posetFacetGap : ℤ :=
  (Convex.faceCount (chainPolytope P) (Fintype.card P - 1) : ℤ) -
    (Convex.faceCount (orderPolytope P) (Fintype.card P - 1) : ℤ)

theorem posetFacetGap_def :
    posetFacetGap P = (Convex.faceCount (chainPolytope P) (Fintype.card P - 1) : ℤ) -
      (Convex.faceCount (orderPolytope P) (Fintype.card P - 1) : ℤ) := by rfl

/-- On an empty poset `P`, both polytopes equal `Set.univ`, so `posetFacetGap P = 0`. -/
@[simp] theorem posetFacetGap_of_isEmpty [IsEmpty P] : posetFacetGap P = 0 := by
  have hO : orderPolytope P = Set.univ :=
    Set.eq_univ_of_forall fun x ↦ Subsingleton.elim x 0 ▸ zero_mem_orderPolytope P
  have hC : chainPolytope P = Set.univ :=
    Set.eq_univ_of_forall fun x ↦ Subsingleton.elim x 0 ▸ zero_mem_chainPolytope P
  rw [posetFacetGap_def, hC, hO, sub_self]

/-- Unconditional facet-cardinality formula for `posetFacetGap P` via `Convex.IsFacet`. -/
theorem posetFacetGap_eq_card_isFacet_sub :
    posetFacetGap P = (Nat.card {F : Set (P → ℝ) // Convex.IsFacet (chainPolytope P) F} : ℤ) -
      (Nat.card {F : Set (P → ℝ) // Convex.IsFacet (orderPolytope P) F} : ℤ) := by
  by_cases hP : IsEmpty P
  · have : IsEmpty {F : Set (P → ℝ) // Convex.IsFacet (chainPolytope P) F} := ⟨fun f ↦ by
      rcases (chainPolytopeFacetEquiv P).symm f with p | ⟨_, _, p, _⟩ <;> exact isEmptyElim p⟩
    have : IsEmpty {F : Set (P → ℝ) // Convex.IsFacet (orderPolytope P) F} := ⟨fun f ↦ by
      rcases (orderPolytopeFacetEquiv P).symm f with ⟨p, _⟩ | ⟨p, _⟩ | ⟨⟨p, _⟩, _⟩ <;>
        exact isEmptyElim p⟩
    rw [posetFacetGap_of_isEmpty, Nat.card_of_isEmpty, Nat.card_of_isEmpty]; norm_num
  · have : Nonempty P := not_isEmpty_iff.mp hP
    have heq (K : Set (P → ℝ)) (hK : Convex.affineDim K = Fintype.card P) :
        {F : Set (P → ℝ) // Convex.IsKFace K (Fintype.card P - 1) F} ≃
          {F : Set (P → ℝ) // Convex.IsFacet K F} := Equiv.subtypeEquivRight fun _ ↦ by
      rw [← hK, Convex.isFacet_iff_isKFace_sub_one (hK ▸ Fintype.card_pos)]
    rw [posetFacetGap_def, Convex.faceCount_def, Convex.faceCount_def,
      Nat.card_congr (heq _ (affineDim_chainPolytope P)),
      Nat.card_congr (heq _ (affineDim_orderPolytope P))]

/-- Combinatorial expansion of `posetFacetGap P` via `|P|`, maximal chains, and covers. -/
theorem posetFacetGap_eq_card_add_maxChain_sub : posetFacetGap P = (Fintype.card P : ℤ) +
    (Nat.card {K : Finset P // IsMaxChain (· ≤ ·) (K : Set P) ∧ K.Nonempty} : ℤ) -
    (Nat.card {p : P // IsMin p} : ℤ) - (Nat.card {p : P // IsMax p} : ℤ) -
    (Nat.card {pq : P × P // pq.1 ⋖ pq.2} : ℤ) := by classical
  rw [posetFacetGap_eq_card_isFacet_sub, ← Nat.card_congr (chainPolytopeFacetEquiv P),
    ← Nat.card_congr (orderPolytopeFacetEquiv P)]
  simp only [Nat.card_eq_fintype_card, Fintype.card_sum]; push_cast; ring

variable {P} in
/-- Order-isomorphic finite posets have the same facet gap. -/
theorem posetFacetGap_eq_of_orderIso {Q : Type*} [PartialOrder Q] [Fintype Q] (e : P ≃o Q) :
    posetFacetGap P = posetFacetGap Q := by
  let φ : (P → ℝ) ≃ᵃ[ℝ] (Q → ℝ) := (LinearEquiv.funCongrLeft ℝ ℝ e.toEquiv.symm).toAffineEquiv
  rw [posetFacetGap_def, posetFacetGap_def, ← image_orderPolytope_orderIso e,
    ← image_chainPolytope_orderIso e, ← Fintype.card_congr e.toEquiv,
    ← Convex.faceCount_image_affineEquiv φ _, ← Convex.faceCount_image_affineEquiv φ _]; rfl

end FacetGap

/-! ### Part 2: Bounded extension `WithBotTop P`, $d(q)$, $r(q)$, star elements, and weights -/

section WithBotTopCovers

variable {P : Type*} [PartialOrder P]

/-- In `WithBotTop P`, `⊥` is covered by `(q : WithBotTop P)` iff `q` is minimal in `P`. -/
@[grind =] theorem bot_covBy_coe_withBotTop_iff {q : P} :
    (⊥ : WithBotTop P) ⋖ (q : WithBotTop P) ↔ IsMin q := by
  refine ⟨fun h p hpq ↦ by_contra fun hnot ↦ h.2 (bot_lt_iff_ne_bot.mpr <|
    WithBotTop.coe_ne_bot p) (WithBotTop.coe_lt_coe.mpr (lt_of_le_of_ne hpq fun heq ↦
      hnot (heq ▸ le_rfl))), fun hq ↦ ⟨bot_lt_iff_ne_bot.mpr (WithBotTop.coe_ne_bot q),
    fun z hbz hzq ↦ ?_⟩⟩
  rcases WithBotTop.eq_bot_or_eq_top_or_exists_coe z with rfl | rfl | ⟨p, rfl⟩
  exacts [hbz.false, WithBotTop.not_top_le_coe q hzq.le,
    (WithBotTop.coe_lt_coe.mp hzq).not_ge (hq (WithBotTop.coe_lt_coe.mp hzq).le)]

/-- In `WithBotTop P`, `(q : WithBotTop P)` is covered by `⊤` iff `q` is maximal in `P`. -/
@[grind =] theorem coe_covBy_top_withBotTop_iff {q : P} :
    (q : WithBotTop P) ⋖ (⊤ : WithBotTop P) ↔ IsMax q := by
  refine ⟨fun h p hqp ↦ by_contra fun hnot ↦ h.2 (WithBotTop.coe_lt_coe.mpr (lt_of_le_of_ne hqp
    fun heq ↦ hnot (heq ▸ le_rfl))) (lt_top_iff_ne_top.mpr (WithBotTop.coe_ne_top p)),
    fun hq ↦ ⟨lt_top_iff_ne_top.mpr (WithBotTop.coe_ne_top q), fun z hqz hzt ↦ ?_⟩⟩
  rcases WithBotTop.eq_bot_or_eq_top_or_exists_coe z with rfl | rfl | ⟨p, rfl⟩
  exacts [WithBotTop.not_coe_le_bot q hqz.le, hzt.false,
    (WithBotTop.coe_lt_coe.mp hqz).not_ge (hq (WithBotTop.coe_lt_coe.mp hqz).le)]

/-- Coercion into `WithBotTop P` preserves and reflects cover relations. -/
@[grind =] theorem coe_covBy_coe_withBotTop_iff {p q : P} :
    (p : WithBotTop P) ⋖ (q : WithBotTop P) ↔ p ⋖ q := by
  refine ⟨fun h ↦ ⟨WithBotTop.coe_lt_coe.mp h.1, fun _ hpr hrq ↦ h.2
    (WithBotTop.coe_lt_coe.mpr hpr) (WithBotTop.coe_lt_coe.mpr hrq)⟩, fun h ↦
    ⟨WithBotTop.coe_lt_coe.mpr h.1, fun z hpz hzq ↦ ?_⟩⟩
  rcases WithBotTop.eq_bot_or_eq_top_or_exists_coe z with rfl | rfl | ⟨r, rfl⟩
  exacts [WithBotTop.not_coe_le_bot p hpz.le, WithBotTop.not_top_le_coe q hzq.le,
    h.2 (WithBotTop.coe_lt_coe.mp hpz) (WithBotTop.coe_lt_coe.mp hzq)]

/-- The top element `⊤` of `WithBotTop P` is never covered by any element. -/
theorem not_top_covBy_withBotTop (z : WithBotTop P) : ¬ ((⊤ : WithBotTop P) ⋖ z) :=
  fun h ↦ not_lt_of_ge le_top h.lt

/-- No element of `WithBotTop P` is covered by `⊥`. -/
theorem not_covBy_bot_withBotTop (z : WithBotTop P) : ¬ (z ⋖ (⊥ : WithBotTop P)) :=
  fun h ↦ not_lt_of_ge bot_le h.lt

end WithBotTopCovers

section DownMaxChainCount

/-- Number $d(q)$ of maximal chains in `WithBotTop P` from `⊥` to `(q : WithBotTop P)`. -/
noncomputable def downMaxChainCount (P : Type*) [PartialOrder P] (q : P) : ℕ :=
  Nat.card {C : Finset (Set.Icc (⊥ : WithBotTop P) (q : WithBotTop P)) //
    IsMaxChain (· ≤ ·) (C : Set (Set.Icc (⊥ : WithBotTop P) (q : WithBotTop P)))}
theorem downMaxChainCount_def (P : Type*) [PartialOrder P] (q : P) :
    downMaxChainCount P q =
      Nat.card {C : Finset (Set.Icc (⊥ : WithBotTop P) (q : WithBotTop P)) //
        IsMaxChain (· ≤ ·) (C : Set (Set.Icc (⊥ : WithBotTop P) (q : WithBotTop P)))} := by rfl

variable {P : Type*} [PartialOrder P] [Finite P]

/-- Bijection identifying `downMaxChainCount P q` with maximal chains in `{p : P // p ≤ q}`. -/
theorem downMaxChainCount_eq_card_maxChain_Iic (q : P) : downMaxChainCount P q =
    Nat.card {K : Finset {p : P // p ≤ q} //
      IsMaxChain (· ≤ ·) (K : Set {p : P // p ≤ q})} := by
  have : Finite (WithBotTop P) := inferInstanceAs (Finite (Option (Option P)))
  let ι : {p : P // p ≤ q} ↪o Set.Icc (⊥ : WithBotTop P) (q : WithBotTop P) :=
    ⟨⟨fun u ↦ ⟨(u.1 : WithBotTop P), bot_le, WithBotTop.coe_le_coe.mpr u.2⟩,
      fun _ _ h ↦ Subtype.ext (WithBotTop.coe_inj.mp (Subtype.mk.inj h))⟩, WithBotTop.coe_le_coe⟩
  rw [downMaxChainCount_def]; exact (Nat.card_congr <| maxChainAdjoinComparableEquiv
    ⟨⊥, le_rfl, bot_le⟩ (fun z ↦ Or.inl z.2.1) ι
    (fun u h ↦ WithBotTop.coe_ne_bot u.1 (congrArg Subtype.val h)) fun z ↦ by
      rcases WithBotTop.eq_bot_or_eq_top_or_exists_coe z.1 with hz | hz | ⟨p, hp⟩
      exacts [Or.inl (Subtype.ext hz), (WithBotTop.not_top_le_coe q (hz ▸ z.2.2)).elim,
        Or.inr ⟨⟨p, WithBotTop.coe_le_coe.mp (hp ▸ z.2.2)⟩, Subtype.ext hp.symm⟩]).symm

private lemma card_maxChain_nonempty_eq_sum_isMax (Q : Type*) [PartialOrder Q] [Fintype Q]
    [DecidablePred (IsMax : Q → Prop)] :
    Nat.card {K : Finset Q // IsMaxChain (· ≤ ·) (K : Set Q) ∧ K.Nonempty} =
      ∑ q : Q, if IsMax q then downMaxChainCount Q q else 0 := by classical
  have hRHS : (∑ q : Q, if IsMax q then downMaxChainCount Q q else 0) = Fintype.card
      (Σ q : {q : Q // IsMax q}, {K' : Finset {r : Q // r ≤ q.1} //
        IsMaxChain (· ≤ ·) (K' : Set {r : Q // r ≤ q.1})}) := by
    rw [Fintype.card_sigma, ← Finset.sum_filter]
    exact (Finset.sum_bij (fun (q : {q : Q // IsMax q}) _ ↦ q.1) (fun q _ ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, q.2⟩) (fun _ _ _ _ h ↦ Subtype.ext h) (fun q hq ↦
      ⟨⟨q, (Finset.mem_filter.mp hq).2⟩, Finset.mem_univ _, rfl⟩) fun _ _ ↦ by
        rw [downMaxChainCount_eq_card_maxChain_Iic, Nat.card_eq_fintype_card]).symm
  rw [Nat.card_eq_fintype_card, hRHS]
  let emb (q : {q : Q // IsMax q}) : {r : Q // r ≤ q.1} ↪o Q :=
    ⟨Function.Embedding.subtype _, Iff.rfl⟩
  have hbwd_max (q : {q : Q // IsMax q}) {K' : Finset {r : Q // r ≤ q.1}}
      (hK' : IsMaxChain (· ≤ ·) (K' : Set {r : Q // r ≤ q.1})) :
      IsMaxChain (· ≤ ·) ((K'.map (emb q).toEmbedding : Finset Q) : Set Q) ∧
        (K'.map (emb q).toEmbedding).Nonempty := by
    have hqK' := mem_of_isMaxChain_insert hK' (s := ⟨q.1, le_rfl⟩) fun u _ ↦ Or.inr u.2
    refine ⟨isMaxChain_coe_finset_iff.mpr ⟨Finset.coe_map _ _ ▸ IsChain.image_embedding_iff.mpr
      hK'.1, fun T hT hsub ↦ Finset.Subset.antisymm hsub fun u hu ↦ ?_⟩,
      ⟨q.1, Finset.mem_map.mpr ⟨⟨q.1, le_rfl⟩, hqK', rfl⟩⟩⟩
    have hqT : q.1 ∈ T := hsub (Finset.mem_map.mpr ⟨⟨q.1, le_rfl⟩, hqK', rfl⟩)
    exact Finset.mem_map.mpr ⟨⟨u, if hwq : u = q.1 then hwq.le else (hT hu hqT hwq).elim id
      (q.2 ·)⟩, eq_filter_of_isMaxChain_map_subset (emb q) hK' hT hsub ▸
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩, rfl⟩
  symm; refine Fintype.card_congr <| Equiv.ofBijective
    (fun ⟨q, K', hK'⟩ ↦ ⟨K'.map (emb q).toEmbedding, hbwd_max q hK'⟩) ⟨?_, ?_⟩
  · rintro ⟨q₁, K₁, hK₁⟩ ⟨q₂, K₂, hK₂⟩ hEq
    have hf : K₁.map (emb q₁).toEmbedding = K₂.map (emb q₂).toEmbedding :=
      congrArg Subtype.val hEq
    have hmem {a b : {q : Q // IsMax q}} {L₁ : Finset {r : Q // r ≤ a.1}}
        {L₂ : Finset {r : Q // r ≤ b.1}} (hL₁ : IsMaxChain (· ≤ ·) (L₁ : Set {r : Q // r ≤ a.1}))
        (hL : L₁.map (emb a).toEmbedding = L₂.map (emb b).toEmbedding) : a.1 ≤ b.1 := by
      rcases Finset.mem_map.mp (show a.1 ∈ L₂.map (emb b).toEmbedding from hL ▸ Finset.mem_map.mpr
        ⟨⟨a.1, le_rfl⟩, mem_of_isMaxChain_insert hL₁ fun v _ ↦ Or.inr v.2, rfl⟩) with ⟨v, _, hv⟩
      exact hv ▸ v.2
    obtain rfl : q₁ = q₂ := Subtype.ext (le_antisymm (hmem hK₁ hf) (hmem hK₂ hf.symm))
    refine congrArg (Sigma.mk q₁) (Subtype.ext (Finset.ext fun v ↦ ?_))
    simpa [emb, Subtype.ext_iff, v.2] using Finset.ext_iff.mp hf v.1
  · rintro ⟨K, hK, hne⟩; obtain ⟨m, _, hm_ge⟩ := exists_greatest_of_chain hK.1 hne
    let q : {q : Q // IsMax q} := ⟨m, fun s hms ↦ hm_ge s <|
      mem_of_isMaxChain_insert hK fun r hr ↦ Or.inr ((hm_ge r hr).trans hms)⟩
    have hmap_K' : (Finset.univ.filter fun v ↦ emb q v ∈ K).map (emb q).toEmbedding = K :=
      Finset.ext fun r ↦ ⟨fun h ↦ let ⟨_, hv, hvr⟩ := Finset.mem_map.mp h;
        hvr ▸ (Finset.mem_filter.mp hv).2, fun hr ↦ Finset.mem_map.mpr
          ⟨⟨r, hm_ge r hr⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩, rfl⟩⟩
    exact ⟨⟨q, _, isMaxChain_filter_of_fwd (emb q) hK (·.map (emb q).toEmbedding)
      (fun h ↦ Finset.coe_map _ _ ▸ IsChain.image_embedding_iff.mpr h) (fun h ↦
        Finset.map_subset_map.mpr h) (fun _ _ hv ↦ Finset.mem_map_of_mem _ hv) hmap_K'⟩,
      Subtype.ext hmap_K'⟩

/-- For every element `q` of a finite poset `P`, `1 ≤ d(q)`. -/
theorem one_le_downMaxChainCount (q : P) : 1 ≤ downMaxChainCount P q := by
  rw [downMaxChainCount_eq_card_maxChain_Iic]
  have := nonempty_finset_isMaxChain {p : P // p ≤ q}; exact Nat.card_pos

/-- Every element `q` satisfies `d(q) = 1` iff `{p : P | p < q}` is a chain. -/
theorem downMaxChainCount_eq_one_iff_isChain_Iio {q : P} :
    downMaxChainCount P q = 1 ↔ IsChain (· ≤ ·) {p : P | p < q} := by classical
  let J := {p : P // p ≤ q}; have : Fintype J := Fintype.ofFinite J
  rw [downMaxChainCount_eq_card_maxChain_Iic]
  have huniv : IsChain (· ≤ ·) (Set.univ : Set J) ↔ IsChain (· ≤ ·) {p : P | p < q} :=
    ⟨fun h a ha b hb hab ↦ h (x := ⟨a, ha.le⟩) trivial (y := ⟨b, hb.le⟩) trivial
      (fun hEq ↦ hab (congrArg Subtype.val hEq)), fun h u _ v _ huv ↦
      (eq_or_lt_of_le u.2).elim (fun hu ↦ Or.inr (v.2.trans_eq hu.symm)) fun hu ↦
        (eq_or_lt_of_le v.2).elim (fun hv ↦ Or.inl (u.2.trans_eq hv.symm)) fun hv ↦
          h hu hv fun hEq ↦ huv (Subtype.ext hEq)⟩
  rw [← huniv]; refine ⟨fun hcard u _ v _ huv ↦ ?_, fun huniv ↦ ?_⟩
  · obtain ⟨K₁, hK₁, huK₁⟩ := exists_isMaxChain_superset (K₀ := ({u} : Finset J)) (by simp)
    obtain ⟨K₂, hK₂, hvK₂⟩ := exists_isMaxChain_superset (K₀ := ({v} : Finset J)) (by simp)
    have hEq : K₁ = K₂ := congrArg Subtype.val
      ((Finite.card_le_one_iff_subsingleton.mp hcard.le).elim ⟨K₁, hK₁⟩ ⟨K₂, hK₂⟩)
    exact hK₁.1 (huK₁ (Finset.mem_singleton_self u))
      (hEq ▸ hvK₂ (Finset.mem_singleton_self v)) huv
  · have : Unique {K : Finset J // IsMaxChain (· ≤ ·) (K : Set J)} :=
      ⟨⟨Finset.univ, isMaxChain_coe_finset_iff.mpr ⟨by simpa using huniv, fun _ _ h ↦
        Finset.Subset.antisymm h (Finset.subset_univ _)⟩⟩, fun ⟨_, hK⟩ ↦ Subtype.ext <|
        (isMaxChain_coe_finset_iff.mp hK).2 _ (by simpa using huniv) (Finset.subset_univ _)⟩
    exact Nat.card_unique

/-- For a minimal element `q` of a finite poset `P`, `d(q) = 1`. -/
theorem downMaxChainCount_eq_one_of_isMin {q : P} (hq : IsMin q) : downMaxChainCount P q = 1 :=
  downMaxChainCount_eq_one_iff_isChain_Iio.mpr fun _ ha ↦ (ha.not_ge (hq ha.le)).elim

/-- Characterization of `2 ≤ d(q)`: `2 ≤ d(q)` iff `{p : P | p < q}` is not a chain. -/
theorem two_le_downMaxChainCount_iff {q : P} :
    2 ≤ downMaxChainCount P q ↔ ¬ IsChain (· ≤ ·) {p : P | p < q} := by
  rw [← downMaxChainCount_eq_one_iff_isChain_Iio]; have := one_le_downMaxChainCount q; omega

/-- Supermultiplicativity of `downMaxChainCount` along `p ≤ q`. -/
theorem downMaxChainCount_mul_interval_le {p q : P} (hpq : p ≤ q) : downMaxChainCount P p *
    Nat.card {C : Finset (Set.Icc p q) // IsMaxChain (· ≤ ·) (C : Set (Set.Icc p q))} ≤
    downMaxChainCount P q := by classical
  rw [downMaxChainCount_eq_card_maxChain_Iic p, downMaxChainCount_eq_card_maxChain_Iic q,
    ← Nat.card_prod]
  let Jp := {r : P // r ≤ p}; let Jpq := Set.Icc p q; let Jq := {r : P // r ≤ q}
  let ι₁ : Jp ↪o Jq :=
    ⟨⟨fun u ↦ ⟨u.1, u.2.trans hpq⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩, Iff.rfl⟩
  let ι₂ : Jpq ↪o Jq :=
    ⟨⟨fun u ↦ ⟨u.1, u.2.2⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩, Iff.rfl⟩
  let glue (K₁ : Finset Jp) (C : Finset Jpq) := K₁.map ι₁.toEmbedding ∪ C.map ι₂.toEmbedding
  have hglue_max {K₁ : Finset Jp} {C : Finset Jpq} (h₁ : IsMaxChain (· ≤ ·) (K₁ : Set Jp))
      (h₂ : IsMaxChain (· ≤ ·) (C : Set Jpq)) : IsMaxChain (· ≤ ·) (glue K₁ C : Set Jq) := by
    have : Fintype Jp := Fintype.ofFinite Jp; have : Fintype Jpq := Fintype.ofFinite Jpq
    have hch : IsChain (· ≤ ·) (glue K₁ C : Set Jq) := by
      rw [Finset.coe_union, isChain_union]
      refine ⟨Finset.coe_map _ _ ▸ IsChain.image_embedding_iff.mpr h₁.1,
        Finset.coe_map _ _ ▸ IsChain.image_embedding_iff.mpr h₂.1, fun _ ha _ hb _ ↦ ?_⟩
      rcases Finset.mem_map.mp ha with ⟨u, _, rfl⟩; rcases Finset.mem_map.mp hb with ⟨v, _, rfl⟩
      exact Or.inl (u.2.trans v.2.1)
    refine isMaxChain_coe_finset_iff.mpr ⟨hch, fun T hT hsub ↦ Finset.Subset.antisymm hsub
      fun w hw ↦ ?_⟩
    have hpT : (⟨p, hpq⟩ : Jq) ∈ T := hsub (Finset.mem_union_left _ (Finset.mem_map.mpr
      ⟨⟨p, le_rfl⟩, mem_of_isMaxChain_insert h₁ fun u _ ↦ Or.inr u.2, rfl⟩))
    rcases (if hEq : w = ⟨p, hpq⟩ then Or.inl (congrArg Subtype.val hEq).le else hT hw hpT hEq)
      with hwp | hpw
    · exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨⟨w.1, hwp⟩,
        eq_filter_of_isMaxChain_map_subset ι₁ h₁ hT (Finset.subset_union_left.trans hsub) ▸
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨⟨w.1, hpw, w.2⟩,
        eq_filter_of_isMaxChain_map_subset ι₂ h₂ hT (Finset.subset_union_right.trans hsub) ▸
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, rfl⟩)
  refine Nat.card_le_card_of_injective
    (fun kc ↦ ⟨glue kc.1.1 kc.2.1, hglue_max kc.1.2 kc.2.2⟩) fun ⟨⟨K₁, h₁⟩, ⟨C₁, g₁⟩⟩
      ⟨⟨K₂, h₂⟩, ⟨C₂, g₂⟩⟩ hEq ↦ ?_
  have hval : glue K₁ C₁ = glue K₂ C₂ := congrArg Subtype.val hEq
  have hmem₁ {K : Finset Jp} {C : Finset Jpq} (hpK : (⟨p, le_rfl⟩ : Jp) ∈ K) (u : Jp) :
      ι₁ u ∈ glue K C ↔ u ∈ K := ⟨fun h ↦ (Finset.mem_union.mp h).elim
    (fun hL ↦ let ⟨_, hw, hwEq⟩ := Finset.mem_map.mp hL; ι₁.injective hwEq ▸ hw)
    (fun hR ↦ let ⟨v, _, hv⟩ := Finset.mem_map.mp hR
      (Subtype.ext (le_antisymm u.2 ((Subtype.mk.inj hv).symm ▸ v.2.1)) : u = ⟨p, le_rfl⟩) ▸ hpK),
    fun h ↦ Finset.mem_union_left _ (Finset.mem_map_of_mem _ h)⟩
  have hmem₂ {K : Finset Jp} {C : Finset Jpq} (hpC : (⟨p, le_rfl, hpq⟩ : Jpq) ∈ C) (v : Jpq) :
      ι₂ v ∈ glue K C ↔ v ∈ C := ⟨fun h ↦ (Finset.mem_union.mp h).elim
    (fun hL ↦ let ⟨u, _, hu⟩ := Finset.mem_map.mp hL
      (Subtype.ext (le_antisymm (Subtype.mk.inj hu ▸ u.2) v.2.1) : v = ⟨p, le_rfl, hpq⟩) ▸ hpC)
    (fun hR ↦ let ⟨_, hw, hwEq⟩ := Finset.mem_map.mp hR; ι₂.injective hwEq ▸ hw),
    fun h ↦ Finset.mem_union_right _ (Finset.mem_map_of_mem _ h)⟩
  exact Prod.ext (Subtype.ext (Finset.ext fun u ↦ by rw [← hmem₁ (mem_of_isMaxChain_insert h₁
    fun x _ ↦ Or.inr x.2), hval, hmem₁ (mem_of_isMaxChain_insert h₂ fun x _ ↦ Or.inr x.2)]))
    (Subtype.ext (Finset.ext fun v ↦ by rw [← hmem₂ (mem_of_isMaxChain_insert g₁ fun x _ ↦
      Or.inl x.2.1), hval, hmem₂ (mem_of_isMaxChain_insert g₂ fun x _ ↦ Or.inl x.2.1)]))

/-- Monotonicity of `downMaxChainCount`: `p ≤ q` implies `d(p) ≤ d(q)`. -/
theorem downMaxChainCount_le_of_le {p q : P} (hpq : p ≤ q) :
    downMaxChainCount P p ≤ downMaxChainCount P q := by
  have := nonempty_finset_isMaxChain (Set.Icc p q)
  exact (Nat.le_mul_of_pos_right _ Nat.card_pos).trans (downMaxChainCount_mul_interval_le hpq)

/-- Lower-cover recursion: if `x` is not minimal in `P`, $d(x) = \sum_{q \lessdot x} d(q)$. -/
theorem downMaxChainCount_eq_sum_covBy_of_not_isMin {x : P} (hx : ¬ IsMin x) :
    downMaxChainCount P x = ∑ᶠ q : {q : P // q ⋖ x}, downMaxChainCount P q.1 := by classical
  have : Fintype P := Fintype.ofFinite P; obtain ⟨r₀, hr₀⟩ := not_isMin_iff.mp hx
  rw [finsum_eq_sum_of_fintype, downMaxChainCount_eq_card_maxChain_Iic x]
  let Q := {r : P // r < x}; let Jx := {r : P // r ≤ x}; let xTop : Jx := ⟨x, le_rfl⟩
  let ι : Q ↪o Jx :=
    ⟨⟨fun u ↦ ⟨u.1, u.2.le⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩, Iff.rfl⟩
  have hQx : Nat.card {C : Finset Jx // IsMaxChain (· ≤ ·) (C : Set Jx)} =
      Nat.card {K : Finset Q // IsMaxChain (· ≤ ·) (K : Set Q) ∧ K.Nonempty} :=
    Nat.card_congr <| (maxChainAdjoinComparableEquiv xTop (fun z ↦ Or.inr z.2) ι
      (fun u h ↦ u.2.ne (congrArg Subtype.val h)) fun z ↦ if hzx : z = xTop then Or.inl hzx
        else Or.inr ⟨⟨z.1, lt_of_le_of_ne z.2 fun h ↦ hzx (Subtype.ext h)⟩, rfl⟩).symm.trans <|
      Equiv.subtypeEquivRight fun K ↦ ⟨fun hK ↦ ⟨hK, by
        by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
        exact Finset.notMem_empty _ (hemp ▸ mem_of_isMaxChain_insert hK (s := (⟨r₀, hr₀⟩ : Q))
          fun u hu ↦ (Finset.notMem_empty u (hemp ▸ hu)).elim)⟩, And.left⟩
  rw [hQx, card_maxChain_nonempty_eq_sum_isMax Q, ← Finset.sum_filter]
  refine (Finset.sum_bij (fun (q : {q : P // q ⋖ x}) _ ↦ (⟨q.1, q.2.lt⟩ : Q)) (fun q _ ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun (s : Q) hqs ↦ le_of_eq <| by_contra fun hne ↦
      q.2.2 (lt_of_le_of_ne (hqs : q.1 ≤ s.1) fun h : q.1 = s.1 ↦ hne (Subtype.ext h.symm)) s.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h)) (fun u hu ↦ ?_) fun q _ ↦ ?_).symm
  · have hu_max : IsMax u := (Finset.mem_filter.mp hu).2
    exact ⟨⟨u.1, ⟨u.2, fun s hus hsx ↦ hus.not_ge (hu_max (b := (⟨s, hsx⟩ : Q)) hus.le)⟩⟩,
      Finset.mem_univ _, rfl⟩
  · rw [downMaxChainCount_eq_card_maxChain_Iic, downMaxChainCount_eq_card_maxChain_Iic]
    exact Nat.card_congr <| maxChainOrderIsoEquiv ⟨⟨fun r ↦ ⟨⟨r.1, lt_of_le_of_lt r.2 q.2.lt⟩,
      r.2⟩, fun v ↦ ⟨v.1.1, v.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩

end DownMaxChainCount

section UpCoverAndStars

/-- Number $r(q)$ of upper covers of `(q : WithBotTop P)` in `WithBotTop P`. -/
noncomputable def upCoverCount (P : Type*) [PartialOrder P] (q : P) : ℕ :=
  Nat.card {x : WithBotTop P // (q : WithBotTop P) ⋖ x}
theorem upCoverCount_def (P : Type*) [PartialOrder P] (q : P) :
    upCoverCount P q = Nat.card {x : WithBotTop P // (q : WithBotTop P) ⋖ x} := by rfl

/-- An element `q` of a poset `P` is a *star element* if $d(q) \ge 2$ and $r(q) \ge 2$. -/
def IsStarElement (P : Type*) [PartialOrder P] (q : P) : Prop :=
  2 ≤ downMaxChainCount P q ∧ 2 ≤ upCoverCount P q
theorem isStarElement_def (P : Type*) [PartialOrder P] (q : P) :
    IsStarElement P q = (2 ≤ downMaxChainCount P q ∧ 2 ≤ upCoverCount P q) := by rfl
@[simp, grind =] theorem isStarElement_iff {P : Type*} [PartialOrder P] {q : P} :
    IsStarElement P q ↔ 2 ≤ downMaxChainCount P q ∧ 2 ≤ upCoverCount P q := by rfl

/-- The finite set $\mathrm{St}(P)$ of star elements of a finite poset `P`. -/
noncomputable def starElements (P : Type*) [PartialOrder P] [Fintype P] : Finset P :=
  (Set.toFinite {q : P | IsStarElement P q}).toFinset
theorem starElements_def (P : Type*) [PartialOrder P] [Fintype P] :
    starElements P = (Set.toFinite {q : P | IsStarElement P q}).toFinset := by rfl
@[simp, grind =] theorem mem_starElements {P : Type*} [PartialOrder P] [Fintype P] {q : P} :
    q ∈ starElements P ↔ IsStarElement P q := by
  rw [starElements_def, Set.Finite.mem_toFinset]; rfl

/-- The local star weight $w(q) = (d(q) - 1)(r(q) - 1) \in \mathbb{N}$ of an element `q : P`. -/
noncomputable def starWeight (P : Type*) [PartialOrder P] (q : P) : ℕ :=
  (downMaxChainCount P q - 1) * (upCoverCount P q - 1)
theorem starWeight_def (P : Type*) [PartialOrder P] (q : P) :
    starWeight P q = (downMaxChainCount P q - 1) * (upCoverCount P q - 1) := by rfl

variable {P : Type*} [PartialOrder P]

/-- If `q` is maximal in `P`, its unique upper cover in `WithBotTop P` is `⊤`, so `r(q) = 1`. -/
theorem upCoverCount_eq_one_of_isMax {q : P} (hq : IsMax q) : upCoverCount P q = 1 := by
  rw [upCoverCount_def]
  have : Unique {x : WithBotTop P // (q : WithBotTop P) ⋖ x} :=
    ⟨⟨⊤, coe_covBy_top_withBotTop_iff.mpr hq⟩, fun ⟨z, hz⟩ ↦ Subtype.ext <| by
      rcases WithBotTop.eq_bot_or_eq_top_or_exists_coe z with rfl | rfl | ⟨x, rfl⟩
      exacts [(not_covBy_bot_withBotTop _ hz).elim, rfl, ((coe_covBy_coe_withBotTop_iff.mp
        hz).lt.not_ge (hq (coe_covBy_coe_withBotTop_iff.mp hz).le)).elim]⟩
  exact Nat.card_unique

/-- If `q` is not maximal in `P`, `r(q)` equals the number of upper covers of `q` inside `P`. -/
theorem upCoverCount_eq_card_covBy_of_not_isMax {q : P} (hq : ¬ IsMax q) :
    upCoverCount P q = Nat.card {x : P // q ⋖ x} := by
  rw [upCoverCount_def]; symm
  refine Nat.card_congr <| Equiv.ofBijective
    (fun ⟨x, hx⟩ ↦ ⟨(x : WithBotTop P), coe_covBy_coe_withBotTop_iff.mpr hx⟩)
    ⟨fun _ _ h ↦ Subtype.ext (WithBotTop.coe_inj.mp (Subtype.mk.inj h)), fun ⟨z, hz⟩ ↦ ?_⟩
  rcases WithBotTop.eq_bot_or_eq_top_or_exists_coe z with rfl | rfl | ⟨x, rfl⟩
  exacts [(not_covBy_bot_withBotTop _ hz).elim, (hq (coe_covBy_top_withBotTop_iff.mp hz)).elim,
    ⟨⟨x, coe_covBy_coe_withBotTop_iff.mp hz⟩, rfl⟩]

/-- Every element `q` of a finite poset `P` satisfies `1 ≤ r(q)`. -/
theorem one_le_upCoverCount [Finite P] (q : P) : 1 ≤ upCoverCount P q := by classical
  have := Fintype.ofFinite P; by_cases hq : IsMax q
  · rw [upCoverCount_eq_one_of_isMax hq]
  · obtain ⟨r, hqr⟩ := not_isMax_iff.mp hq
    obtain ⟨x, hx, hmin⟩ := (Finset.univ.filter (q < ·)).exists_minimal
      ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqr⟩⟩
    have : Nonempty {x : P // q ⋖ x} := ⟨⟨x, (Finset.mem_filter.mp hx).2, fun s hqs hsx ↦
      hsx.not_ge (hmin (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqs⟩) hsx.le)⟩⟩
    rw [upCoverCount_eq_card_covBy_of_not_isMax hq]; exact Nat.card_pos

/-- `r(q) = 1` iff `q` is maximal in `P` or `q` has a unique upper cover in `P`. -/
theorem upCoverCount_eq_one_iff {q : P} :
    upCoverCount P q = 1 ↔ IsMax q ∨ ∃! x : P, q ⋖ x := by
  by_cases hq : IsMax q
  · exact iff_of_true (upCoverCount_eq_one_of_isMax hq) (Or.inl hq)
  · rw [upCoverCount_eq_card_covBy_of_not_isMax hq]; simp only [hq, false_or]
    refine ⟨fun h1 ↦ let ⟨⟨x, hx⟩, hu⟩ := Nat.card_eq_one_iff_exists.mp h1
      ⟨x, hx, fun y hy ↦ congrArg Subtype.val (hu ⟨y, hy⟩)⟩, fun ⟨x, hx, hu⟩ ↦ ?_⟩
    have : Unique {y : P // q ⋖ y} := ⟨⟨x, hx⟩, fun ⟨y, hy⟩ ↦ Subtype.ext (hu y hy)⟩
    exact Nat.card_unique

/-- Integer-cast identity `(w(q) : ℤ) = (d(q) - 1) * (r(q) - 1)`, since $1 \le d(q), r(q)$. -/
theorem starWeight_cast_int [Finite P] (q : P) :
    (starWeight P q : ℤ) = ((downMaxChainCount P q : ℤ) - 1) * ((upCoverCount P q : ℤ) - 1) := by
  rw [starWeight_def, Nat.cast_mul, Nat.cast_sub (one_le_downMaxChainCount q),
    Nat.cast_sub (one_le_upCoverCount q), Nat.cast_one]

/-- The local weight $w(q)$ is strictly positive iff `q` is a star element. -/
theorem starWeight_pos_iff {q : P} : 0 < starWeight P q ↔ IsStarElement P q := by
  rw [starWeight_def, isStarElement_iff, Nat.pos_iff_ne_zero, mul_ne_zero_iff]; omega

/-- The local weight $w(q)$ vanishes iff `q` is not a star element. -/
theorem starWeight_eq_zero_iff {q : P} : starWeight P q = 0 ↔ ¬ IsStarElement P q := by
  rw [← not_iff_not, ← ne_eq, ← Nat.pos_iff_ne_zero, starWeight_pos_iff, not_not]

end UpCoverAndStars

/-! ### Part 3: Double-counting identities and local facet-gap formula -/

section DoubleCountingAndGapFormula

variable (P : Type*) [PartialOrder P] [Fintype P]

private lemma upCoverCount_eq_sum_ite_add_ite {Q : Type*} [PartialOrder Q] [Fintype Q]
    [DecidableRel (· ⋖ · : Q → Q → Prop)] [DecidablePred (IsMax : Q → Prop)] (q : Q) :
    upCoverCount Q q = (∑ x : Q, if q ⋖ x then 1 else 0) + if IsMax q then 1 else 0 := by
  rw [← Finset.card_filter, ← Fintype.card_subtype]; by_cases hq : IsMax q
  · have : IsEmpty {x : Q // q ⋖ x} := ⟨fun ⟨_, hx⟩ ↦ hx.lt.not_ge (hq hx.le)⟩
    simp [hq, upCoverCount_eq_one_of_isMax hq]
  · simp [hq, upCoverCount_eq_card_covBy_of_not_isMax hq, Nat.card_eq_fintype_card]

/-- Total upper-cover identity: $\sum_{q \in P} r(q) = \mathrm{edges}(P) + \mathrm{max}(P)$. -/
theorem sum_upCoverCount : ∑ q : P, upCoverCount P q =
    Nat.card {pq : P × P // pq.1 ⋖ pq.2} + Nat.card {p : P // IsMax p} := by classical
  simp_rw [upCoverCount_eq_sum_ite_add_ite, Finset.sum_add_distrib]; congr 1
  · rw [Nat.card_eq_fintype_card, show Fintype.card {pq : P × P // pq.1 ⋖ pq.2} = Fintype.card
        (Σ q : P, {x : P // q ⋖ x}) from Fintype.card_congr ⟨fun ⟨⟨q, x⟩, h⟩ ↦ ⟨q, x, h⟩,
        fun ⟨q, x, h⟩ ↦ ⟨(q, x), h⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩, Fintype.card_sigma]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [← Finset.card_filter, Fintype.card_subtype]
  · rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]

/-- Double-counting identity
$\sum_{q \in P} d(q) r(q) = \sum_{q \in P} d(q) - \mathrm{min}(P) + \mathrm{mc}(P)$. -/
theorem sum_downMaxChainCount_mul_upCoverCount :
    (∑ q : P, (downMaxChainCount P q * upCoverCount P q : ℤ)) =
      (∑ q : P, (downMaxChainCount P q : ℤ)) - (Nat.card {p : P // IsMin p} : ℤ) +
        (Nat.card {K : Finset P // IsMaxChain (· ≤ ·) (K : Set P) ∧
          K.Nonempty} : ℤ) := by classical
  have hterm (q : P) : (downMaxChainCount P q * upCoverCount P q : ℤ) = (∑ x : P, if q ⋖ x
      then (downMaxChainCount P q : ℤ) else 0) + if IsMax q then (downMaxChainCount P q : ℤ)
      else 0 := by
    rw [← Nat.cast_mul, upCoverCount_eq_sum_ite_add_ite, mul_add, Finset.mul_sum]; push_cast
    simp [mul_ite]
  simp_rw [hterm, Finset.sum_add_distrib]; rw [Finset.sum_comm]
  have hinner (x : P) : (∑ q : P, if q ⋖ x then (downMaxChainCount P q : ℤ) else 0) =
      (downMaxChainCount P x : ℤ) - if IsMin x then 1 else 0 := by
    by_cases hx : IsMin x
    · simp only [hx, ↓reduceIte, downMaxChainCount_eq_one_of_isMin hx, Nat.cast_one, sub_self]
      exact Finset.sum_eq_zero fun q _ ↦ ite_eq_right_iff.mpr fun h ↦ (h.lt.not_ge (hx h.le)).elim
    · simp only [hx, ↓reduceIte, sub_zero]
      rw [downMaxChainCount_eq_sum_covBy_of_not_isMin hx, finsum_eq_sum_of_fintype, Nat.cast_sum,
        ← Finset.sum_filter]
      exact Finset.sum_bij (fun a ha ↦ (⟨a, (Finset.mem_filter.mp ha).2⟩ : {q : P // q ⋖ x}))
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h) (fun q _ ↦
          ⟨q.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2⟩, Subtype.ext rfl⟩) fun _ _ ↦ rfl
  simp_rw [hinner, Finset.sum_sub_distrib]
  rw [show (∑ x : P, if IsMin x then (1 : ℤ) else 0) = (Nat.card {p : P // IsMin p} : ℤ) by
      simp [Finset.sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype],
    show (∑ q : P, if IsMax q then (downMaxChainCount P q : ℤ) else 0) =
      (Nat.card {K : Finset P // IsMaxChain (· ≤ ·) (K : Set P) ∧ K.Nonempty} : ℤ) by
      rw [card_maxChain_nonempty_eq_sum_isMax P, Nat.cast_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> rfl]

/-- Exact local formula $\mathrm{gap}(P) = \sum_{q \in P} (d(q) - 1)(r(q) - 1)$. -/
theorem posetFacetGap_eq_sum : posetFacetGap P =
    ∑ q : P, ((downMaxChainCount P q : ℤ) - 1) * ((upCoverCount P q : ℤ) - 1) := by
  have hr : (∑ q : P, (upCoverCount P q : ℤ)) = (Nat.card {pq : P × P // pq.1 ⋖ pq.2} : ℤ) +
      (Nat.card {p : P // IsMax p} : ℤ) := by exact_mod_cast sum_upCoverCount P
  simp_rw [show ∀ q : P, ((downMaxChainCount P q : ℤ) - 1) * ((upCoverCount P q : ℤ) - 1) =
    (downMaxChainCount P q * upCoverCount P q : ℤ) - downMaxChainCount P q - upCoverCount P q + 1
    from fun _ ↦ by ring, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_one, sum_downMaxChainCount_mul_upCoverCount, hr,
    posetFacetGap_eq_card_add_maxChain_sub]; ring

/-- The facet gap $\mathrm{gap}(P)$ equals $\sum_{q \in P} w(q)$. -/
theorem posetFacetGap_eq_sum_starWeight : posetFacetGap P = ∑ q : P, (starWeight P q : ℤ) := by
  rw [posetFacetGap_eq_sum]; exact Finset.sum_congr rfl fun q _ ↦ (starWeight_cast_int q).symm

/-- Exact star-element formula $\mathrm{gap}(P) = \sum_{q \in \mathrm{St}(P)} w(q)$. -/
theorem posetFacetGap_eq_sum_starElements :
    posetFacetGap P = ∑ q ∈ starElements P, (starWeight P q : ℤ) := by
  rw [posetFacetGap_eq_sum_starWeight]; symm
  exact Finset.sum_subset (Finset.subset_univ _) fun q _ hq ↦ by
    rw [mem_starElements] at hq; simp [starWeight_eq_zero_iff.mpr hq]

/-- Hibi–Li facet inequality $0 \le \mathrm{gap}(P)$ from nonnegativity of star weights. -/
theorem posetFacetGap_nonneg : 0 ≤ posetFacetGap P := by
  rw [posetFacetGap_eq_sum_starWeight]; exact Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _

/-- Natural-number facet identity
$f_{|P|-1}(\mathcal{O}(P)) + \sum_{q \in \mathrm{St}(P)} w(q) = f_{|P|-1}(\mathcal{C}(P))$. -/
theorem faceCount_orderPolytope_add_sum_starElements_eq :
    Convex.faceCount (orderPolytope P) (Fintype.card P - 1) +
      ∑ q ∈ starElements P, starWeight P q =
      Convex.faceCount (chainPolytope P) (Fintype.card P - 1) := by
  rw [← Nat.cast_inj (R := ℤ)]; push_cast
  linarith [posetFacetGap_eq_sum_starElements P, posetFacetGap_def P]

end DoubleCountingAndGapFormula

end Papers.arxiv_2608_19989

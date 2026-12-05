module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aiswarya T, Srijanani Anurag Prasad,
   "Construction and Box-counting Dimension of the Edelstein Hidden Variable Fractal
   Interpolation Function", arXiv:2601.15658, https://arxiv.org/abs/2601.15658. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_15658.Preliminaries
public import Papers.arxiv_2601_15658.Setup
public import Papers.arxiv_2601_15658.WeightedIFS

/-!
# Construction of the Edelstein Hidden Variable Fractal Interpolation Function

Formalization of the Read–Bajraktarević fixed-point theorem, attractor–graph identification, and
EHVFIF extraction from Section 3 (, lines 173–181) of Aiswarya T and Srijanani
Anurag Prasad, *Construction and Box-counting Dimension of the Edelstein Hidden Variable Fractal
Interpolation Function* (`arXiv:2601.15658v1`): the unique Read–Bajraktarević fixed point
$f \in C_d(I)$ whose graph equals the IFS attractor (`Papers.arxiv_2601_15658.ehvfifFixedPoint`,
`Papers.arxiv_2601_15658.ehvfifGraphCompacts_eq_ehvfifAttractor`), and the resulting Edelstein
hidden variable fractal interpolation function (`Papers.arxiv_2601_15658.ehvfifFunction`,
`Papers.arxiv_2601_15658.ehvfifRealFun`).

## Main declarations

- `Papers.arxiv_2601_15658.eq_of_ehvfifRBOp_eq`,
  `Papers.arxiv_2601_15658.existsUnique_fixedPt_ehvfifRBOp`,
  `Papers.arxiv_2601_15658.ehvfifRBOp_mapsTo_and_existsUnique_fixedPt`,
  `Papers.arxiv_2601_15658.ehvfifFixedPoint`: uniqueness and existence of the Read–Bajraktarević
  fixed point in $C_d(I)$.
- `Papers.arxiv_2601_15658.ehvfifGraphCompacts`,
  `Papers.arxiv_2601_15658.ehvfifGraphCompacts_eq_ehvfifAttractor`,
  `Papers.arxiv_2601_15658.exists_theta_edelstein_and_graph_eq_attractor`: equality of the
  fixed-point graph with the IFS attractor.
- `Papers.arxiv_2601_15658.ehvfifFunction`, `Papers.arxiv_2601_15658.ehvfifRealFun`: the
  Edelstein hidden variable fractal interpolation function, node interpolation, functional
  equations, and `Papers.arxiv_2601_15658.planarGraphVec` bridge.

## Source correspondence

- `main.tex` (, lines 173–181):
  - Theorem 1 (, lines 173–175):
    `Papers.arxiv_2601_15658.existsUnique_fixedPt_ehvfifRBOp`,
    `Papers.arxiv_2601_15658.ehvfifRBOp_mapsTo_and_existsUnique_fixedPt`,
    `Papers.arxiv_2601_15658.ehvfifFixedPoint`.
  - Theorem 2 (lines 176–178, graph-attractor equality):
    `Papers.arxiv_2601_15658.ehvfifGraphCompacts_eq_ehvfifAttractor`,
    `Papers.arxiv_2601_15658.exists_theta_edelstein_and_graph_eq_attractor`.
  - Definition 6 (lines 179–181): `Papers.arxiv_2601_15658.ehvfifFunction`,
    `Papers.arxiv_2601_15658.ehvfifRealFun`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_15658

open Dynamics

section RBOpUniqueness

open Set

/-- For $N \ge 1$, strictly increasing nodes $t$, weak column bounds `IsWeakColumnBounded`,
continuous $b_j, c_j, d_j, e_j, p_j, q_j$, Edelstein contractions $s_j, r_j$, and
`IsEHVFIFJoined`, `ehvfifRBOp` admits at most one fixed point in
`ehvfifEndpointSpace t v w`. -/
theorem eq_of_ehvfifRBOp_eq {N : ℕ} [NeZero N] {t v w : Fin (N + 1) → ℝ}
    {b c d e s r p q : Fin N → ℝ → ℝ} (ht : StrictMono t)
    (hb : ∀ j, ContinuousOn (b j) (Icc (t 0) (t (Fin.last N))))
    (hc : ∀ j, ContinuousOn (c j) (Icc (t 0) (t (Fin.last N))))
    (hd : ∀ j, ContinuousOn (d j) (Icc (t 0) (t (Fin.last N))))
    (he : ∀ j, ContinuousOn (e j) (Icc (t 0) (t (Fin.last N))))
    (hs : ∀ j, IsEdelsteinContractive (s j)) (hr : ∀ j, IsEdelsteinContractive (r j))
    (hp : ∀ j, ContinuousOn (p j) (Icc (t 0) (t (Fin.last N))))
    (hq : ∀ j, ContinuousOn (q j) (Icc (t 0) (t (Fin.last N))))
    (hcol : IsWeakColumnBounded (Icc (t 0) (t (Fin.last N))) b c d e)
    (hjoin : IsEHVFIFJoined t v w b c d e s r p q) {f g : ehvfifEndpointSpace t v w}
    (hf : ehvfifRBOp ht hb hc hd he (fun j ↦ (hs j).continuous) (fun j ↦ (hr j).continuous)
      hp hq hjoin f = f.1)
    (hg : ehvfifRBOp ht hb hc hd he (fun j ↦ (hs j).continuous) (fun j ↦ (hr j).continuous)
      hp hq hjoin g = g.1) : f = g := by
  have _ : Nonempty (Icc (t 0) (t (Fin.last N))) :=
    ⟨⟨t 0, left_mem_Icc.mpr (ht.monotone (Fin.zero_le _))⟩⟩
  obtain ⟨x_max, _, hmax⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    (f.1.continuous.dist g.1.continuous).continuousOn
  obtain ⟨j, hj⟩ := mem_iUnion.mp (by rw [iUnion_Icc_eq_Icc ht.monotone]; exact x_max.2)
  let y_max : Icc (t 0) (t (Fin.last N)) :=
    ⟨fifSubInvMap t j x_max.1, fifSubInvMap_mapsTo_Icc ht j hj⟩
  have hfx : f.1 x_max = ehvfifVerticalMap b c d e s r p q j y_max.1 (f.1 y_max) := by
    rw [← DFunLike.congr_fun hf x_max, ehvfifRBOp_eq_branch ht hb hc hd he _ _ hp hq hjoin f hj]
  have hgx : g.1 x_max = ehvfifVerticalMap b c d e s r p q j y_max.1 (g.1 y_max) := by
    rw [← DFunLike.congr_fun hg x_max, ehvfifRBOp_eq_branch ht hb hc hd he _ _ hp hq hjoin g hj]
  have hed := hcol.isEdelsteinContractive_ehvfifVerticalMap (p := p) (q := q)
    isCompact_Icc hb hc hd he hs hr j y_max.2
  have hy_eq : f.1 y_max = g.1 y_max := by
    by_contra hne
    have hlt : dist (f.1 x_max) (g.1 x_max) < dist (f.1 y_max) (g.1 y_max) := by
      rw [hfx, hgx]; exact hed.dist_lt hne
    exact lt_irrefl _ (hlt.trans_le (hmax (mem_univ y_max)))
  have hzero : dist (f.1 x_max) (g.1 x_max) = 0 := by rw [hfx, hgx, hy_eq, dist_self]
  ext x : 2
  exact dist_le_zero.mp (hzero ▸ hmax (mem_univ x))

end RBOpUniqueness

section AttractorGraphAndFixedPoint

open Set Filter TopologicalSpace
open scoped NNReal Topology

private lemma subsingleton_of_isCompact_subset_image_isEdelsteinContractive {Y : Type*}
    [MetricSpace Y] {T : Y → Y} (hT : IsEdelsteinContractive T) {S : Set Y} (hS : IsCompact S)
    (hsub : S ⊆ T '' S) : S.Subsingleton := by
  intro a ha b hb
  by_contra hab
  obtain ⟨⟨u₁, u₂⟩, ⟨hu₁, hu₂⟩, hmax⟩ :=
    (hS.prod hS).exists_isMaxOn ⟨(a, b), ha, hb⟩ continuous_dist.continuousOn
  have hpos : 0 < dist u₁ u₂ :=
    (dist_pos.mpr hab).trans_le (isMaxOn_iff.mp hmax (a, b) ⟨ha, hb⟩)
  obtain ⟨w₁, hw₁, rfl⟩ := hsub hu₁
  obtain ⟨w₂, hw₂, rfl⟩ := hsub hu₂
  have hw_ne : w₁ ≠ w₂ := fun h ↦ by simp [h] at hpos
  linarith [hT.dist_lt hw_ne, isMaxOn_iff.mp hmax (w₁, w₂) ⟨hw₁, hw₂⟩]

section Standing

variable {N : ℕ} (hN : 2 ≤ N)
  {t v w : Fin (N + 1) → ℝ} {b c d e s r p q : Fin N → ℝ → ℝ}
  {K : Set (WithLp 1 (ℝ × ℝ))} (ht : StrictMono t)
  (hK : IsEHVFIFInvariantCompact t v w b c d e s r p q K)
  (hb : ∀ j, ∃ L, LipschitzOnWith L (b j) (Icc (t 0) (t (Fin.last N))))
  (hc : ∀ j, ∃ L, LipschitzOnWith L (c j) (Icc (t 0) (t (Fin.last N))))
  (hd : ∀ j, ∃ L, LipschitzOnWith L (d j) (Icc (t 0) (t (Fin.last N))))
  (he : ∀ j, ∃ L, LipschitzOnWith L (e j) (Icc (t 0) (t (Fin.last N))))
  (hp : ∀ j, ∃ L, LipschitzOnWith L (p j) (Icc (t 0) (t (Fin.last N))))
  (hq : ∀ j, ∃ L, LipschitzOnWith L (q j) (Icc (t 0) (t (Fin.last N))))
  (hs : ∀ j, IsEdelsteinContractive (s j)) (hr : ∀ j, IsEdelsteinContractive (r j))
  (hcol : IsWeakColumnBounded (Icc (t 0) (t (Fin.last N))) b c d e)

private lemma mem_ehvfifAttractor_of_fixedPt {j : Fin N}
    {z : Icc (t 0) (t (Fin.last N)) × K} (hfix : ehvfifProdIFSMap ht hK j z = z) :
    z ∈ ehvfifAttractor hN ht hK hb hc hd he hp hq hs hr hcol := by
  have : NeZero N := ⟨by omega⟩
  have _ : Nonempty (Fin N) := ⟨⟨0, NeZero.pos N⟩⟩
  have _ : Nonempty (Icc (t 0) (t (Fin.last N))) :=
    ⟨⟨t 0, left_mem_Icc.mpr (ht.monotone (Fin.zero_le _))⟩⟩
  have _ : Nonempty K := hK.nonempty.to_subtype
  have _ : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  obtain ⟨θ, _, _, hf⟩ := exists_theta_isEdelsteinContractive_ehvfifWeightedIFSMap hN ht hK
    hb hc hd he hp hq hs hr hcol
  let e := WeightedSkewProd.homeomorphProd (Icc (t 0) (t (Fin.last N))) K θ
  have _ : CompactSpace (WeightedSkewProd (Icc (t 0) (t (Fin.last N))) K θ) := e.symm.compactSpace
  let Aθ := edelsteinIFSAttractor hf
  have hA_eq : Aθ.map e e.continuous =
      ehvfifAttractor hN ht hK hb hc hd he hp hq hs hr hcol :=
    (isIFSAttractor_ehvfifAttractor hN ht hK hb hc hd he hp hq hs hr hcol).unique
      (isIFSAttractor_map_homeomorph e (g := ehvfifProdIFSMap ht hK) (fun _ _ ↦ rfl)
        (isIFSAttractor_edelsteinIFSAttractor hf))
  obtain ⟨z₀, hz₀⟩ := Aθ.nonempty
  have hiter_mem : ∀ n : ℕ, (ehvfifWeightedIFSMap ht hK θ j)^[n] z₀ ∈
      (Aθ : Set (WeightedSkewProd (Icc (t 0) (t (Fin.last N))) K θ)) := fun n ↦ by
    induction n with
    | zero => exact hz₀
    | succ n ih =>
      rw [Function.iterate_succ_apply', ← iUnion_image_edelsteinIFSAttractor hf]
      exact mem_iUnion.mpr ⟨j, _, ih, rfl⟩
  have hfix_θ :
      Function.IsFixedPt (ehvfifWeightedIFSMap ht hK θ j) (WeightedSkewProd.ofProd z) := by
    rw [Function.IsFixedPt, ← WeightedSkewProd.toProd_inj, toProd_ehvfifWeightedIFSMap,
      WeightedSkewProd.toProd_ofProd, hfix]
  have htend : Tendsto (fun n ↦ (ehvfifWeightedIFSMap ht hK θ j)^[n] z₀) atTop
      (𝓝 (WeightedSkewProd.ofProd z)) := by
    rw [(hf j).eq_fixedPoint_of_isFixedPt hfix_θ]
    exact (hf j).tendsto_iterate_of_compactSpace z₀
  have hz_mem_θ := Aθ.isCompact.isClosed.mem_of_tendsto htend (Eventually.of_forall hiter_mem)
  rw [← SetLike.mem_coe, ← hA_eq, NonemptyCompacts.coe_map]
  exact ⟨WeightedSkewProd.ofProd z, hz_mem_θ, rfl⟩

private lemma fst_image_ehvfifAttractor_eq_univ :
    Prod.fst '' (ehvfifAttractor hN ht hK hb hc hd he hp hq hs hr hcol :
      Set (Icc (t 0) (t (Fin.last N)) × K)) = univ := by
  have : NeZero N := ⟨by omega⟩
  have _ : Nonempty (Fin N) := ⟨⟨0, NeZero.pos N⟩⟩
  have _ : Nonempty (Icc (t 0) (t (Fin.last N))) :=
    ⟨⟨t 0, left_mem_Icc.mpr (ht.monotone (Fin.zero_le _))⟩⟩
  let A := ehvfifAttractor hN ht hK hb hc hd he hp hq hs hr hcol
  let L_I : Fin N → Icc (t 0) (t (Fin.last N)) → Icc (t 0) (t (Fin.last N)) :=
    fun j x ↦ (fifSubMap_mapsTo_Icc ht j).restrict (fifSubMap t j) _ _ x
  have hL_ed : ∀ j : Fin N, IsEdelsteinContractive (L_I j) :=
    fun j ↦ (contractingWith_fifSubMap_Icc hN ht j).isEdelsteinContractive
  let B : NonemptyCompacts (Icc (t 0) (t (Fin.last N))) := A.map Prod.fst continuous_fst
  let U : NonemptyCompacts (Icc (t 0) (t (Fin.last N))) := ⟨⟨univ, isCompact_univ⟩, univ_nonempty⟩
  have hB_inv : (⋃ j : Fin N, L_I j '' (B : Set (Icc (t 0) (t (Fin.last N))))) =
      (B : Set (Icc (t 0) (t (Fin.last N)))) := by
    have hstep : ∀ j : Fin N, L_I j '' (Prod.fst '' (A : Set (Icc (t 0) (t (Fin.last N)) × K))) =
        Prod.fst '' (ehvfifProdIFSMap ht hK j '' (A : Set (Icc (t 0) (t (Fin.last N)) × K))) :=
      fun j ↦ by
        ext x
        simp only [mem_image, Prod.exists]
        constructor
        · rintro ⟨a, ⟨a', u, ha, rfl⟩, rfl⟩
          exact ⟨L_I j a', ⟨_, hK.ehvfifVerticalMap_mem j a'.2 u.2⟩, ⟨a', u, ha, rfl⟩, rfl⟩
        · rintro ⟨_, _, ⟨a, u, ha, heq⟩, rfl⟩
          exact ⟨a, ⟨a, u, ha, rfl⟩, congrArg Prod.fst heq⟩
    change (⋃ j : Fin N, L_I j '' (Prod.fst '' (A : Set (Icc (t 0) (t (Fin.last N)) × K)))) =
      Prod.fst '' (A : Set (Icc (t 0) (t (Fin.last N)) × K))
    simp_rw [hstep, ← image_iUnion]
    rw [iUnion_image_ehvfifAttractor hN ht hK hb hc hd he hp hq hs hr hcol]
  have hU_inv : (⋃ j : Fin N, L_I j '' (U : Set (Icc (t 0) (t (Fin.last N))))) =
      (U : Set (Icc (t 0) (t (Fin.last N)))) := by
    ext x
    simp only [U, NonemptyCompacts.coe_mk, Compacts.coe_mk, mem_univ, iff_true, mem_iUnion,
      mem_image]
    have hx_un : x.1 ∈ ⋃ j : Fin N, Icc (t j.castSucc) (t j.succ) := by
      rw [iUnion_Icc_eq_Icc ht.monotone]; exact x.2
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx_un
    obtain ⟨y, hy, hyx⟩ : x.1 ∈ fifSubMap t j '' Icc (t 0) (t (Fin.last N)) :=
      (image_fifSubMap_Icc ht j).symm ▸ hj
    exact ⟨j, ⟨y, hy⟩, trivial, Subtype.ext hyx⟩
  exact congrArg SetLike.coe
    ((eq_edelsteinIFSAttractor_of_iUnion_image_eq hL_ed hB_inv).trans
      (eq_edelsteinIFSAttractor_of_iUnion_image_eq hL_ed hU_inv).symm)

variable (hjoin : IsEHVFIFJoined t v w b c d e s r p q)

private lemma eq_endpoint_fiber_of_mem_ehvfifAttractor
    (x₀ : Icc (t 0) (t (Fin.last N))) (u₀ : K) (j₀ : Fin N)
    (hfix : ehvfifProdIFSMap ht hK j₀ (x₀, u₀) = (x₀, u₀))
    (hinj_branch : ∀ (j : Fin N) (z' : Icc (t 0) (t (Fin.last N)) × K),
      fifSubMap t j z'.1.1 = x₀.1 → j = j₀ ∧ z'.1 = x₀)
    {z : Icc (t 0) (t (Fin.last N)) × K}
    (hz : z ∈ ehvfifAttractor hN ht hK hb hc hd he hp hq hs hr hcol) (hx : z.1 = x₀) :
    z.2 = u₀ := by
  let A := ehvfifAttractor hN ht hK hb hc hd he hp hq hs hr hcol
  let S : Set (WithLp 1 (ℝ × ℝ)) :=
    (fun z₁ : Icc (t 0) (t (Fin.last N)) × K ↦ z₁.2.1) ''
      ((A : Set (Icc (t 0) (t (Fin.last N)) × K)) ∩ {z₁ | z₁.1 = x₀})
  have hS_cpct : IsCompact S :=
    (A.isCompact.inter_right (isClosed_eq continuous_fst continuous_const)).image
      (continuous_subtype_val.comp continuous_snd)
  have hS_sub : S ⊆ ehvfifVerticalMap b c d e s r p q j₀ x₀.1 '' S := by
    rintro u ⟨z₁, ⟨hz₁A, hzx₀⟩, rfl⟩
    have hz_un : z₁ ∈ ⋃ j : Fin N,
        ehvfifProdIFSMap ht hK j '' (A : Set (Icc (t 0) (t (Fin.last N)) × K)) := by
      rw [iUnion_image_ehvfifAttractor hN ht hK hb hc hd he hp hq hs hr hcol]; exact hz₁A
    obtain ⟨j, z₂, hz₂A, rfl⟩ := mem_iUnion.mp hz_un
    obtain ⟨rfl, hzx₀'⟩ := hinj_branch j z₂ (congrArg Subtype.val hzx₀)
    exact ⟨z₂.2.1, ⟨z₂, ⟨hz₂A, hzx₀'⟩, rfl⟩,
      by simp [ehvfifProdIFSMap_snd_coe, congrArg Subtype.val hzx₀']⟩
  have hEd : IsEdelsteinContractive (ehvfifVerticalMap b c d e s r p q j₀ x₀.1) :=
    hcol.isEdelsteinContractive_ehvfifVerticalMap isCompact_Icc
      (fun j ↦ (hb j).choose_spec.continuousOn) (fun j ↦ (hc j).choose_spec.continuousOn)
      (fun j ↦ (hd j).choose_spec.continuousOn) (fun j ↦ (he j).choose_spec.continuousOn)
      hs hr j₀ x₀.2
  have hsub := subsingleton_of_isCompact_subset_image_isEdelsteinContractive hEd hS_cpct hS_sub
  have hu₀_mem := mem_ehvfifAttractor_of_fixedPt hN ht hK hb hc hd he hp hq hs hr hcol hfix
  exact Subtype.ext (hsub ⟨z, ⟨hz, hx⟩, rfl⟩ ⟨(x₀, u₀), ⟨hu₀_mem, rfl⟩, rfl⟩)

include hjoin in
private lemma eq_left_node_of_mem_ehvfifAttractor
    (z : Icc (t 0) (t (Fin.last N)) × K)
    (hz : z ∈ ehvfifAttractor hN ht hK hb hc hd he hp hq hs hr hcol) (hx : z.1.1 = t 0) :
    z.2.1 = WithLp.toLp 1 (v 0, w 0) := by
  let x₀ : Icc (t 0) (t (Fin.last N)) := ⟨t 0, left_mem_Icc.mpr (ht.monotone (Fin.zero_le _))⟩
  let u₀ : K := ⟨WithLp.toLp 1 (v 0, w 0), hK.node_mem 0⟩
  let j₀ : Fin N := ⟨0, by omega⟩
  have hj₀ : j₀.castSucc = 0 := rfl
  have hfix : ehvfifProdIFSMap ht hK j₀ (x₀, u₀) = (x₀, u₀) :=
    Prod.ext (Subtype.ext (by simp [ehvfifProdIFSMap_fst_coe, x₀, fifSubMap_zero, hj₀]))
      (Subtype.ext (by simpa [ehvfifProdIFSMap_snd_coe, x₀, u₀, hj₀] using hjoin.left_eq j₀))
  refine congrArg Subtype.val (eq_endpoint_fiber_of_mem_ehvfifAttractor hN ht hK hb hc hd he hp hq
    hs hr hcol x₀ u₀ j₀ hfix (fun j z' hL ↦ ?_) hz (Subtype.ext hx))
  have hm : fifSubMap t j z'.1.1 ∈ Icc (t j.castSucc) (t j.succ) :=
    image_fifSubMap_Icc ht j ▸ mem_image_of_mem _ z'.1.2
  have ht_eq : t j.castSucc = t 0 := le_antisymm (hm.1.trans_eq hL) (ht.monotone (Fin.zero_le _))
  have hj_eq : j = j₀ := Fin.ext (by simpa using congrArg Fin.val (ht.injective ht_eq))
  subst hj_eq
  refine ⟨rfl, Subtype.ext ?_⟩
  have hinv := congrArg (fifSubInvMap t j₀) (show fifSubMap t j₀ z'.1.1 = fifSubMap t j₀ (t 0) by
    rw [hL, fifSubMap_zero]; rfl)
  rwa [fifSubInvMap_fifSubMap ht, fifSubInvMap_fifSubMap ht] at hinv

include hjoin in
private lemma eq_right_node_of_mem_ehvfifAttractor
    (z : Icc (t 0) (t (Fin.last N)) × K)
    (hz : z ∈ ehvfifAttractor hN ht hK hb hc hd he hp hq hs hr hcol)
    (hx : z.1.1 = t (Fin.last N)) :
    z.2.1 = WithLp.toLp 1 (v (Fin.last N), w (Fin.last N)) := by
  let xN : Icc (t 0) (t (Fin.last N)) :=
    ⟨t (Fin.last N), right_mem_Icc.mpr (ht.monotone (Fin.zero_le _))⟩
  let uN : K := ⟨WithLp.toLp 1 (v (Fin.last N), w (Fin.last N)), hK.node_mem (Fin.last N)⟩
  let jN : Fin N := ⟨N - 1, by omega⟩
  have hjN : jN.succ = Fin.last N := Fin.ext (by simp [jN]; omega)
  have hfix : ehvfifProdIFSMap ht hK jN (xN, uN) = (xN, uN) :=
    Prod.ext (Subtype.ext (by simp [ehvfifProdIFSMap_fst_coe, xN, fifSubMap_last ht jN, hjN]))
      (Subtype.ext (by simpa [ehvfifProdIFSMap_snd_coe, xN, uN, hjN] using hjoin.right_eq jN))
  refine congrArg Subtype.val (eq_endpoint_fiber_of_mem_ehvfifAttractor hN ht hK hb hc hd he hp hq
    hs hr hcol xN uN jN hfix (fun j z' hL ↦ ?_) hz (Subtype.ext hx))
  have hm : fifSubMap t j z'.1.1 ∈ Icc (t j.castSucc) (t j.succ) :=
    image_fifSubMap_Icc ht j ▸ mem_image_of_mem _ z'.1.2
  have ht_eq : t j.succ = t (Fin.last N) :=
    le_antisymm (ht.monotone (Fin.le_last _)) (by linarith [hm.2, hL])
  have hj_eq : j = jN := Fin.ext (by
    have hv := congrArg Fin.val (ht.injective ht_eq)
    simp only [Fin.val_succ, Fin.val_last] at hv
    dsimp only [jN]; omega)
  subst hj_eq
  refine ⟨rfl, Subtype.ext ?_⟩
  have hinv := congrArg (fifSubInvMap t jN)
    (show fifSubMap t jN z'.1.1 = fifSubMap t jN (t (Fin.last N)) by
      rw [hL, fifSubMap_last ht jN, hjN])
  rwa [fifSubInvMap_fifSubMap ht, fifSubInvMap_fifSubMap ht] at hinv

include hjoin in
private lemma eq_snd_of_fifSubMap_lt_eq {j₁ j₂ : Fin N} (hj : j₁ < j₂)
    {z₁ z₂ : Icc (t 0) (t (Fin.last N)) × K}
    (hz₁ : z₁ ∈ ehvfifAttractor hN ht hK hb hc hd he hp hq hs hr hcol)
    (hz₂ : z₂ ∈ ehvfifAttractor hN ht hK hb hc hd he hp hq hs hr hcol)
    (hL : fifSubMap t j₁ z₁.1.1 = fifSubMap t j₂ z₂.1.1) :
    ehvfifVerticalMap b c d e s r p q j₁ z₁.1.1 z₁.2.1 =
      ehvfifVerticalMap b c d e s r p q j₂ z₂.1.1 z₂.2.1 := by
  have hm₁ : fifSubMap t j₁ z₁.1.1 ∈ Icc (t j₁.castSucc) (t j₁.succ) :=
    image_fifSubMap_Icc ht j₁ ▸ mem_image_of_mem _ z₁.1.2
  have hm₂ : fifSubMap t j₂ z₂.1.1 ∈ Icc (t j₂.castSucc) (t j₂.succ) :=
    image_fifSubMap_Icc ht j₂ ▸ mem_image_of_mem _ z₂.1.2
  have hle_t : t j₁.succ ≤ t j₂.castSucc := ht.monotone <| by
    rw [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc]; exact hj
  have hL₁ : fifSubMap t j₁ z₁.1.1 = t j₁.succ := by linarith [hm₁.2, hle_t, hm₂.1, hL]
  have hL₂ : fifSubMap t j₂ z₂.1.1 = t j₂.castSucc := by linarith [hm₁.2, hle_t, hm₂.1, hL]
  have hnode_eq : j₁.succ = j₂.castSucc := ht.injective (hL₁.symm.trans (hL.trans hL₂))
  have hz₁_x : z₁.1.1 = t (Fin.last N) := by
    have hinv := congrArg (fifSubInvMap t j₁) (hL₁.trans (fifSubMap_last ht j₁).symm)
    rwa [fifSubInvMap_fifSubMap ht, fifSubInvMap_fifSubMap ht] at hinv
  have hz₂_x : z₂.1.1 = t 0 := by
    have hinv := congrArg (fifSubInvMap t j₂) (hL₂.trans (fifSubMap_zero t j₂).symm)
    rwa [fifSubInvMap_fifSubMap ht, fifSubInvMap_fifSubMap ht] at hinv
  rw [hz₁_x,
    eq_right_node_of_mem_ehvfifAttractor hN ht hK hb hc hd he hp hq hs hr hcol hjoin z₁ hz₁ hz₁_x,
    hjoin.right_eq j₁, hz₂_x,
    eq_left_node_of_mem_ehvfifAttractor hN ht hK hb hc hd he hp hq hs hr hcol hjoin z₂ hz₂ hz₂_x,
    hjoin.left_eq j₂, hnode_eq]

include hjoin in
private lemma ehvfifAttractor_singleValued
    {z₁ z₂ : Icc (t 0) (t (Fin.last N)) × K}
    (hz₁ : z₁ ∈ ehvfifAttractor hN ht hK hb hc hd he hp hq hs hr hcol)
    (hz₂ : z₂ ∈ ehvfifAttractor hN ht hK hb hc hd he hp hq hs hr hcol)
    (hx : z₁.1 = z₂.1) : z₁.2 = z₂.2 := by
  by_contra hne
  let A := ehvfifAttractor hN ht hK hb hc hd he hp hq hs hr hcol
  let AS : Set (Icc (t 0) (t (Fin.last N)) × K) := A
  let P := (AS ×ˢ AS) ∩ {m | m.1.1 = m.2.1}
  have hP_cpct : IsCompact P :=
    (A.isCompact.prod A.isCompact).inter_right
      (isClosed_eq (continuous_fst.comp continuous_fst) (continuous_fst.comp continuous_snd))
  have hφ_cont : Continuous (fun m : (Icc (t 0) (t (Fin.last N)) × K) ×
      (Icc (t 0) (t (Fin.last N)) × K) ↦ dist m.1.2.1 m.2.2.1) :=
    (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).dist
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))
  obtain ⟨⟨m₁, m₂⟩, ⟨⟨hm₁A, hm₂A⟩, hm_fst⟩, hmax⟩ :=
    hP_cpct.exists_isMaxOn ⟨(z₁, z₂), ⟨hz₁, hz₂⟩, hx⟩ hφ_cont.continuousOn
  have hz_ne : z₁.2.1 ≠ z₂.2.1 := fun h ↦ hne (Subtype.ext h)
  have hpos : 0 < dist m₁.2.1 m₂.2.1 :=
    (dist_pos.mpr hz_ne).trans_le (isMaxOn_iff.mp hmax (z₁, z₂) ⟨⟨hz₁, hz₂⟩, hx⟩)
  have hm_ne : m₁.2.1 ≠ m₂.2.1 := dist_pos.mp hpos
  have hm₁_un : m₁ ∈ ⋃ j : Fin N, ehvfifProdIFSMap ht hK j '' AS := by
    rw [iUnion_image_ehvfifAttractor hN ht hK hb hc hd he hp hq hs hr hcol]; exact hm₁A
  have hm₂_un : m₂ ∈ ⋃ j : Fin N, ehvfifProdIFSMap ht hK j '' AS := by
    rw [iUnion_image_ehvfifAttractor hN ht hK hb hc hd he hp hq hs hr hcol]; exact hm₂A
  obtain ⟨j₁, y₁, hy₁A, rfl⟩ := mem_iUnion.mp hm₁_un
  obtain ⟨j₂, y₂, hy₂A, rfl⟩ := mem_iUnion.mp hm₂_un
  have hL_eq : fifSubMap t j₁ y₁.1.1 = fifSubMap t j₂ y₂.1.1 := congrArg Subtype.val hm_fst
  rcases lt_trichotomy j₁ j₂ with hj_lt | rfl | hj_gt
  · exact hm_ne (eq_snd_of_fifSubMap_lt_eq hN ht hK hb hc hd he hp hq hs hr hcol hjoin hj_lt
      hy₁A hy₂A hL_eq)
  · have hy_fst : y₁.1 = y₂.1 := Subtype.ext (by
      have hinv := congrArg (fifSubInvMap t j₁) hL_eq
      rwa [fifSubInvMap_fifSubMap ht, fifSubInvMap_fifSubMap ht] at hinv)
    have hy_ne : y₁.2.1 ≠ y₂.2.1 := fun h ↦
      hm_ne (by simp [ehvfifProdIFSMap_snd_coe, congrArg Subtype.val hy_fst, h])
    have hlt : dist (ehvfifProdIFSMap ht hK j₁ y₁).2.1
        (ehvfifProdIFSMap ht hK j₁ y₂).2.1 < dist y₁.2.1 y₂.2.1 := by
      simp only [ehvfifProdIFSMap_snd_coe, ← congrArg Subtype.val hy_fst]
      exact (hcol.isEdelsteinContractive_ehvfifVerticalMap isCompact_Icc
        (fun j ↦ (hb j).choose_spec.continuousOn) (fun j ↦ (hc j).choose_spec.continuousOn)
        (fun j ↦ (hd j).choose_spec.continuousOn) (fun j ↦ (he j).choose_spec.continuousOn)
        hs hr j₁ y₁.1.2).dist_lt hy_ne
    linarith [isMaxOn_iff.mp hmax (y₁, y₂) ⟨⟨hy₁A, hy₂A⟩, hy_fst⟩]
  · exact hm_ne (eq_snd_of_fifSubMap_lt_eq hN ht hK hb hc hd he hp hq hs hr hcol hjoin hj_gt
      hy₂A hy₁A hL_eq.symm).symm

include hjoin in
private lemma ehvfifAttractor_fst_bijective :
    Function.Bijective
      (fun z : (ehvfifAttractor hN ht hK hb hc hd he hp hq hs hr hcol :
        Set (Icc (t 0) (t (Fin.last N)) × K)) ↦ z.1.1) := by
  refine ⟨fun z₁ z₂ hz_eq ↦ Subtype.ext (Prod.ext hz_eq
    (ehvfifAttractor_singleValued hN ht hK hb hc hd he hp hq hs hr hcol hjoin z₁.2 z₂.2 hz_eq)),
    fun x ↦ ?_⟩
  obtain ⟨z, hzA, rfl⟩ : x ∈ Prod.fst '' (ehvfifAttractor hN ht hK hb hc hd he hp hq hs hr hcol :
      Set (Icc (t 0) (t (Fin.last N)) × K)) := by
    rw [fst_image_ehvfifAttractor_eq_univ hN ht hK hb hc hd he hp hq hs hr hcol]
    exact mem_univ x
  exact ⟨⟨z, hzA⟩, rfl⟩

private noncomputable def ehvfifAttractorFixedFun :
    C(Icc (t 0) (t (Fin.last N)), WithLp 1 (ℝ × ℝ)) :=
  let AS : Set (Icc (t 0) (t (Fin.last N)) × K) :=
    ehvfifAttractor hN ht hK hb hc hd he hp hq hs hr hcol
  let _ : CompactSpace AS := isCompact_iff_compactSpace.mp
    (ehvfifAttractor hN ht hK hb hc hd he hp hq hs hr hcol).isCompact
  let eqv := Equiv.ofBijective (fun z : AS ↦ z.1.1)
    (ehvfifAttractor_fst_bijective hN ht hK hb hc hd he hp hq hs hr hcol hjoin)
  have hproj : Continuous (fun z : AS ↦ z.1.1) := continuous_fst.comp continuous_subtype_val
  have hsymm : Continuous eqv.symm := continuous_iff_isClosed.mpr fun U hU ↦ by
    rw [← eqv.image_eq_preimage_symm]; exact hproj.isClosedMap U hU
  ⟨fun x ↦ (eqv.symm x).1.2.1,
    continuous_subtype_val.comp (continuous_snd.comp (continuous_subtype_val.comp hsymm))⟩

private lemma pair_ehvfifAttractorFixedFun_mem (x : Icc (t 0) (t (Fin.last N))) :
    ∃ hu : ehvfifAttractorFixedFun hN ht hK hb hc hd he hp hq hs hr hcol hjoin x ∈ K,
      (x, ⟨ehvfifAttractorFixedFun hN ht hK hb hc hd he hp hq hs hr hcol hjoin x, hu⟩) ∈
        ehvfifAttractor hN ht hK hb hc hd he hp hq hs hr hcol := by
  let eqv := Equiv.ofBijective
    (fun z : (ehvfifAttractor hN ht hK hb hc hd he hp hq hs hr hcol :
      Set (Icc (t 0) (t (Fin.last N)) × K)) ↦ z.1.1)
    (ehvfifAttractor_fst_bijective hN ht hK hb hc hd he hp hq hs hr hcol hjoin)
  let y := eqv.symm x
  refine ⟨y.1.2.2, ?_⟩
  rw [show (x, ⟨ehvfifAttractorFixedFun hN ht hK hb hc hd he hp hq hs hr hcol hjoin x,
    y.1.2.2⟩) = y.1 from Prod.ext (eqv.apply_symm_apply x).symm rfl]
  exact y.2

private lemma mem_ehvfifAttractor_iff_fixedFun (z : Icc (t 0) (t (Fin.last N)) × K) :
    z ∈ ehvfifAttractor hN ht hK hb hc hd he hp hq hs hr hcol ↔
      z.2.1 = ehvfifAttractorFixedFun hN ht hK hb hc hd he hp hq hs hr hcol hjoin z.1 := by
  obtain ⟨hu, hmem⟩ :=
    pair_ehvfifAttractorFixedFun_mem hN ht hK hb hc hd he hp hq hs hr hcol hjoin z.1
  refine ⟨fun hz ↦ congrArg Subtype.val
    (ehvfifAttractor_singleValued hN ht hK hb hc hd he hp hq hs hr hcol hjoin
      (z₂ := (z.1, ⟨_, hu⟩)) hz hmem rfl), fun hz_eq ↦ ?_⟩
  rwa [show z = (z.1, ⟨_, hu⟩) from Prod.ext rfl (Subtype.ext hz_eq)]

private lemma ehvfifAttractorFixedFun_spec [NeZero N] :
    ∃ hf : ehvfifAttractorFixedFun hN ht hK hb hc hd he hp hq hs hr hcol hjoin ∈
        ehvfifInterpSpace t v w,
      ehvfifRBOp ht (fun j ↦ (hb j).choose_spec.continuousOn)
        (fun j ↦ (hc j).choose_spec.continuousOn) (fun j ↦ (hd j).choose_spec.continuousOn)
        (fun j ↦ (he j).choose_spec.continuousOn) (fun j ↦ (hs j).continuous)
        (fun j ↦ (hr j).continuous) (fun j ↦ (hp j).choose_spec.continuousOn)
        (fun j ↦ (hq j).choose_spec.continuousOn) hjoin
        ⟨ehvfifAttractorFixedFun hN ht hK hb hc hd he hp hq hs hr hcol hjoin,
          ehvfifInterpSpace_subset_endpointSpace t v w hf⟩ =
        ehvfifAttractorFixedFun hN ht hK hb hc hd he hp hq hs hr hcol hjoin := by
  let f := ehvfifAttractorFixedFun hN ht hK hb hc hd he hp hq hs hr hcol hjoin
  let hb' := fun j ↦ (hb j).choose_spec.continuousOn
  let hc' := fun j ↦ (hc j).choose_spec.continuousOn
  let hd' := fun j ↦ (hd j).choose_spec.continuousOn
  let he' := fun j ↦ (he j).choose_spec.continuousOn
  let hs' := fun j ↦ (hs j).continuous
  let hr' := fun j ↦ (hr j).continuous
  let hp' := fun j ↦ (hp j).choose_spec.continuousOn
  let hq' := fun j ↦ (hq j).choose_spec.continuousOn
  have hf_end : f ∈ ehvfifEndpointSpace t v w := by
    rw [mem_ehvfifEndpointSpace_iff]
    refine ⟨fun hx0 ↦ ?_, fun hxN ↦ ?_⟩
    · obtain ⟨hu, hmem⟩ :=
        pair_ehvfifAttractorFixedFun_mem hN ht hK hb hc hd he hp hq hs hr hcol hjoin ⟨t 0, hx0⟩
      exact eq_left_node_of_mem_ehvfifAttractor hN ht hK hb hc hd he hp hq hs hr hcol hjoin
        (⟨t 0, hx0⟩, ⟨f ⟨t 0, hx0⟩, hu⟩) hmem rfl
    · obtain ⟨hu, hmem⟩ := pair_ehvfifAttractorFixedFun_mem hN ht hK hb hc hd he hp hq hs hr hcol
        hjoin ⟨t (Fin.last N), hxN⟩
      exact eq_right_node_of_mem_ehvfifAttractor hN ht hK hb hc hd he hp hq hs hr hcol hjoin
        (⟨t (Fin.last N), hxN⟩, ⟨f ⟨t (Fin.last N), hxN⟩, hu⟩) hmem rfl
  have hf_sub : ∀ (j : Fin N) (y : Icc (t 0) (t (Fin.last N))),
      f ⟨fifSubMap t j y.1, fifSubMap_mapsTo_Icc ht j y.2⟩ =
        ehvfifVerticalMap b c d e s r p q j y.1 (f y) := fun j y ↦ by
    obtain ⟨hu, hy_mem⟩ :=
      pair_ehvfifAttractorFixedFun_mem hN ht hK hb hc hd he hp hq hs hr hcol hjoin y
    have himg_mem : ehvfifProdIFSMap ht hK j (y, ⟨f y, hu⟩) ∈
        ehvfifAttractor hN ht hK hb hc hd he hp hq hs hr hcol := by
      rw [← SetLike.mem_coe, ← iUnion_image_ehvfifAttractor hN ht hK hb hc hd he hp hq hs hr hcol]
      exact mem_iUnion.mpr ⟨j, _, hy_mem, rfl⟩
    exact ((mem_ehvfifAttractor_iff_fixedFun hN ht hK hb hc hd he hp hq hs hr hcol hjoin _).mp
      himg_mem).symm
  have hf_rb : ehvfifRBOp ht hb' hc' hd' he' hs' hr' hp' hq' hjoin ⟨f, hf_end⟩ = f := by
    ext x
    have hx_un : x.1 ∈ ⋃ j : Fin N, Icc (t j.castSucc) (t j.succ) := by
      rw [iUnion_Icc_eq_Icc ht.monotone]; exact x.2
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx_un
    let y : Icc (t 0) (t (Fin.last N)) := ⟨fifSubInvMap t j x.1, fifSubInvMap_mapsTo_Icc ht j hj⟩
    have hxy : (⟨fifSubMap t j y.1, fifSubMap_mapsTo_Icc ht j y.2⟩ :
        Icc (t 0) (t (Fin.last N))) = x := Subtype.ext (fifSubMap_fifSubInvMap ht j x.1)
    rw [ehvfifRBOp_eq_branch ht hb' hc' hd' he' hs' hr' hp' hq' hjoin ⟨f, hf_end⟩ hj,
      ← hf_sub j y, hxy]
  have hf_interp : f ∈ ehvfifInterpSpace t v w := by
    rw [← hf_rb]
    exact ehvfifRBOp_mem_interpSpace ht hb' hc' hd' he' hs' hr' hp' hq' hjoin ⟨f, hf_end⟩
  exact ⟨hf_interp, hf_rb⟩

include hN hK hcol in
/-- Existence and uniqueness of a fixed point $f \in C_d(I)$ of `ehvfifRBOp`. -/
theorem existsUnique_fixedPt_ehvfifRBOp [NeZero N] :
    ∃! f : C(Icc (t 0) (t (Fin.last N)), WithLp 1 (ℝ × ℝ)),
      ∃ hf : f ∈ ehvfifInterpSpace t v w,
        ehvfifRBOp ht (fun j ↦ (hb j).choose_spec.continuousOn)
          (fun j ↦ (hc j).choose_spec.continuousOn) (fun j ↦ (hd j).choose_spec.continuousOn)
          (fun j ↦ (he j).choose_spec.continuousOn) (fun j ↦ (hs j).continuous)
          (fun j ↦ (hr j).continuous) (fun j ↦ (hp j).choose_spec.continuousOn)
          (fun j ↦ (hq j).choose_spec.continuousOn) hjoin
          ⟨f, ehvfifInterpSpace_subset_endpointSpace t v w hf⟩ = f := by
  obtain ⟨hf_interp, hf_rb⟩ :=
    ehvfifAttractorFixedFun_spec hN ht hK hb hc hd he hp hq hs hr hcol hjoin
  exact ⟨_, ⟨hf_interp, hf_rb⟩, fun g ⟨hg_interp, hg_rb⟩ ↦
    congrArg Subtype.val (eq_of_ehvfifRBOp_eq ht
      (fun j ↦ (hb j).choose_spec.continuousOn) (fun j ↦ (hc j).choose_spec.continuousOn)
      (fun j ↦ (hd j).choose_spec.continuousOn) (fun j ↦ (he j).choose_spec.continuousOn)
      hs hr (fun j ↦ (hp j).choose_spec.continuousOn) (fun j ↦ (hq j).choose_spec.continuousOn)
      hcol hjoin hg_rb hf_rb)⟩

include hN hK hcol in
/-- Combined Read–Bajraktarević theorem: `ehvfifRBOp` maps $C_e(I)$ into $C_d(I)$ and
possesses a unique fixed point $f \in C_d(I)$. -/
theorem ehvfifRBOp_mapsTo_and_existsUnique_fixedPt [NeZero N] :
    (∀ h : ehvfifEndpointSpace t v w,
      ehvfifRBOp ht (fun j ↦ (hb j).choose_spec.continuousOn)
        (fun j ↦ (hc j).choose_spec.continuousOn) (fun j ↦ (hd j).choose_spec.continuousOn)
        (fun j ↦ (he j).choose_spec.continuousOn) (fun j ↦ (hs j).continuous)
        (fun j ↦ (hr j).continuous) (fun j ↦ (hp j).choose_spec.continuousOn)
        (fun j ↦ (hq j).choose_spec.continuousOn) hjoin h ∈ ehvfifInterpSpace t v w) ∧
    ∃! f : C(Icc (t 0) (t (Fin.last N)), WithLp 1 (ℝ × ℝ)),
      ∃ hf : f ∈ ehvfifInterpSpace t v w,
        ehvfifRBOp ht (fun j ↦ (hb j).choose_spec.continuousOn)
          (fun j ↦ (hc j).choose_spec.continuousOn) (fun j ↦ (hd j).choose_spec.continuousOn)
          (fun j ↦ (he j).choose_spec.continuousOn) (fun j ↦ (hs j).continuous)
          (fun j ↦ (hr j).continuous) (fun j ↦ (hp j).choose_spec.continuousOn)
          (fun j ↦ (hq j).choose_spec.continuousOn) hjoin
          ⟨f, ehvfifInterpSpace_subset_endpointSpace t v w hf⟩ = f :=
  ⟨fun h ↦ ehvfifRBOp_mem_interpSpace ht
      (fun j ↦ (hb j).choose_spec.continuousOn) (fun j ↦ (hc j).choose_spec.continuousOn)
      (fun j ↦ (hd j).choose_spec.continuousOn) (fun j ↦ (he j).choose_spec.continuousOn)
      (fun j ↦ (hs j).continuous) (fun j ↦ (hr j).continuous)
      (fun j ↦ (hp j).choose_spec.continuousOn) (fun j ↦ (hq j).choose_spec.continuousOn)
      hjoin h,
   existsUnique_fixedPt_ehvfifRBOp hN ht hK hb hc hd he hp hq hs hr hcol hjoin⟩

/-- Unique continuous vector-valued fixed point $f = (f_1, f_2) \in C_d(I)$ of
`ehvfifRBOp`. -/
noncomputable def ehvfifFixedPoint : C(Icc (t 0) (t (Fin.last N)), WithLp 1 (ℝ × ℝ)) :=
  (@existsUnique_fixedPt_ehvfifRBOp N hN t v w b c d e s r p q K ht hK hb hc hd he hp hq hs hr
    hcol hjoin ⟨Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_two hN)⟩).choose

/-- Definitional unfolding of `ehvfifFixedPoint`. -/
lemma ehvfifFixedPoint_def :
    ehvfifFixedPoint hN ht hK hb hc hd he hp hq hs hr hcol hjoin =
      (@existsUnique_fixedPt_ehvfifRBOp N hN t v w b c d e s r p q K ht hK hb hc hd he hp hq hs hr
        hcol hjoin ⟨Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_two hN)⟩).choose := rfl

/-- `ehvfifFixedPoint` belongs to the node-interpolating space $C_d(I)$. -/
theorem ehvfifFixedPoint_mem_interpSpace :
    ehvfifFixedPoint hN ht hK hb hc hd he hp hq hs hr hcol hjoin ∈ ehvfifInterpSpace t v w :=
  (@existsUnique_fixedPt_ehvfifRBOp N hN t v w b c d e s r p q K ht hK hb hc hd he hp hq hs hr
    hcol hjoin ⟨Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_two hN)⟩).choose_spec.1.1

/-- `ehvfifFixedPoint` belongs to the endpoint-interpolating space $C_e(I)$. -/
theorem ehvfifFixedPoint_mem_endpointSpace :
    ehvfifFixedPoint hN ht hK hb hc hd he hp hq hs hr hcol hjoin ∈ ehvfifEndpointSpace t v w :=
  ehvfifInterpSpace_subset_endpointSpace t v w
    (ehvfifFixedPoint_mem_interpSpace hN ht hK hb hc hd he hp hq hs hr hcol hjoin)

/-- Fixed-point equation $\mathcal{R}f = f$ for `ehvfifFixedPoint`. -/
@[simp]
theorem ehvfifRBOp_ehvfifFixedPoint [NeZero N] :
    ehvfifRBOp ht (fun j ↦ (hb j).choose_spec.continuousOn)
      (fun j ↦ (hc j).choose_spec.continuousOn) (fun j ↦ (hd j).choose_spec.continuousOn)
      (fun j ↦ (he j).choose_spec.continuousOn) (fun j ↦ (hs j).continuous)
      (fun j ↦ (hr j).continuous) (fun j ↦ (hp j).choose_spec.continuousOn)
      (fun j ↦ (hq j).choose_spec.continuousOn) hjoin
      ⟨ehvfifFixedPoint hN ht hK hb hc hd he hp hq hs hr hcol hjoin,
        ehvfifFixedPoint_mem_endpointSpace hN ht hK hb hc hd he hp hq hs hr hcol hjoin⟩ =
      ehvfifFixedPoint hN ht hK hb hc hd he hp hq hs hr hcol hjoin :=
  (existsUnique_fixedPt_ehvfifRBOp hN ht hK hb hc hd he hp hq hs hr hcol hjoin).choose_spec.1.2

/-- Any $g \in C_e(I)$ fixed by `ehvfifRBOp` coincides with `ehvfifFixedPoint`. -/
theorem eq_ehvfifFixedPoint_of_ehvfifRBOp_eq [NeZero N]
    {g : C(Icc (t 0) (t (Fin.last N)), WithLp 1 (ℝ × ℝ))}
    (hg_end : g ∈ ehvfifEndpointSpace t v w)
    (hg_rb : ehvfifRBOp ht (fun j ↦ (hb j).choose_spec.continuousOn)
      (fun j ↦ (hc j).choose_spec.continuousOn) (fun j ↦ (hd j).choose_spec.continuousOn)
      (fun j ↦ (he j).choose_spec.continuousOn) (fun j ↦ (hs j).continuous)
      (fun j ↦ (hr j).continuous) (fun j ↦ (hp j).choose_spec.continuousOn)
      (fun j ↦ (hq j).choose_spec.continuousOn) hjoin ⟨g, hg_end⟩ = g) :
    g = ehvfifFixedPoint hN ht hK hb hc hd he hp hq hs hr hcol hjoin := by
  have hg_interp : g ∈ ehvfifInterpSpace t v w :=
    hg_rb ▸ ehvfifRBOp_mem_interpSpace ht
      (fun j ↦ (hb j).choose_spec.continuousOn) (fun j ↦ (hc j).choose_spec.continuousOn)
      (fun j ↦ (hd j).choose_spec.continuousOn) (fun j ↦ (he j).choose_spec.continuousOn)
      (fun j ↦ (hs j).continuous) (fun j ↦ (hr j).continuous)
      (fun j ↦ (hp j).choose_spec.continuousOn) (fun j ↦ (hq j).choose_spec.continuousOn)
      hjoin ⟨g, hg_end⟩
  exact (existsUnique_fixedPt_ehvfifRBOp hN ht hK hb hc hd he hp hq hs hr hcol hjoin).choose_spec.2
    g ⟨hg_interp, hg_rb⟩

private lemma ehvfifFixedPoint_eq_fixedFun :
    ehvfifFixedPoint hN ht hK hb hc hd he hp hq hs hr hcol hjoin =
      ehvfifAttractorFixedFun hN ht hK hb hc hd he hp hq hs hr hcol hjoin := by
  have : NeZero N := ⟨by omega⟩
  obtain ⟨hf_interp, hf_rb⟩ :=
    ehvfifAttractorFixedFun_spec hN ht hK hb hc hd he hp hq hs hr hcol hjoin
  exact (eq_ehvfifFixedPoint_of_ehvfifRBOp_eq hN ht hK hb hc hd he hp hq hs hr hcol hjoin
    (ehvfifInterpSpace_subset_endpointSpace t v w hf_interp) hf_rb).symm

/-- Every value of `ehvfifFixedPoint` lies inside the compact invariant set $K$. -/
theorem ehvfifFixedPoint_mem_compact (x : Icc (t 0) (t (Fin.last N))) :
    ehvfifFixedPoint hN ht hK hb hc hd he hp hq hs hr hcol hjoin x ∈ K := by
  rw [ehvfifFixedPoint_eq_fixedFun]
  exact (pair_ehvfifAttractorFixedFun_mem hN ht hK hb hc hd he hp hq hs hr hcol hjoin x).1

/-- Membership characterization of `ehvfifAttractor` as the graph of
`ehvfifFixedPoint`. -/
theorem mem_ehvfifAttractor_iff_eq_ehvfifFixedPoint
    (z : Icc (t 0) (t (Fin.last N)) × K) :
    z ∈ ehvfifAttractor hN ht hK hb hc hd he hp hq hs hr hcol ↔
      z.2.1 = ehvfifFixedPoint hN ht hK hb hc hd he hp hq hs hr hcol hjoin z.1 := by
  rw [ehvfifFixedPoint_eq_fixedFun]
  exact mem_ehvfifAttractor_iff_fixedFun hN ht hK hb hc hd he hp hq hs hr hcol hjoin z

/-- Node interpolation identity $f(t_k) = (v_k, w_k)$ for `ehvfifFixedPoint`. -/
@[simp]
theorem ehvfifFixedPoint_node (k : Fin (N + 1)) (hk : t k ∈ Icc (t 0) (t (Fin.last N))) :
    ehvfifFixedPoint hN ht hK hb hc hd he hp hq hs hr hcol hjoin ⟨t k, hk⟩ =
      WithLp.toLp 1 (v k, w k) :=
  ehvfifFixedPoint_mem_interpSpace hN ht hK hb hc hd he hp hq hs hr hcol hjoin k hk

/-- Branch evaluation $f(x) = F_j(L_j^{-1}(x), f(L_j^{-1}(x)))$ on $[t_j, t_{j+1}]$. -/
theorem ehvfifFixedPoint_eq_branch (j : Fin N) {x : Icc (t 0) (t (Fin.last N))}
    (hx : x.1 ∈ Icc (t j.castSucc) (t j.succ)) :
    ehvfifFixedPoint hN ht hK hb hc hd he hp hq hs hr hcol hjoin x =
      ehvfifVerticalMap b c d e s r p q j (fifSubInvMap t j x.1)
        (ehvfifFixedPoint hN ht hK hb hc hd he hp hq hs hr hcol hjoin
          ⟨fifSubInvMap t j x.1, fifSubInvMap_mapsTo_Icc ht j hx⟩) := by
  have : NeZero N := ⟨by omega⟩
  conv_lhs => rw [← ehvfifRBOp_ehvfifFixedPoint hN ht hK hb hc hd he hp hq hs hr hcol hjoin]
  exact ehvfifRBOp_eq_branch ht
    (fun i ↦ (hb i).choose_spec.continuousOn) (fun i ↦ (hc i).choose_spec.continuousOn)
    (fun i ↦ (hd i).choose_spec.continuousOn) (fun i ↦ (he i).choose_spec.continuousOn)
    (fun i ↦ (hs i).continuous) (fun i ↦ (hr i).continuous)
    (fun i ↦ (hp i).choose_spec.continuousOn) (fun i ↦ (hq i).choose_spec.continuousOn)
    hjoin ⟨ehvfifFixedPoint hN ht hK hb hc hd he hp hq hs hr hcol hjoin,
      ehvfifFixedPoint_mem_endpointSpace hN ht hK hb hc hd he hp hq hs hr hcol hjoin⟩ hx

/-- Self-referential functional equation $f(L_j(x)) = F_j(x, f(x))$ for
`ehvfifFixedPoint`. -/
theorem ehvfifFixedPoint_fifSubMap (j : Fin N) (x : Icc (t 0) (t (Fin.last N))) :
    ehvfifFixedPoint hN ht hK hb hc hd he hp hq hs hr hcol hjoin
        ⟨fifSubMap t j x.1, fifSubMap_mapsTo_Icc ht j x.2⟩ =
      ehvfifVerticalMap b c d e s r p q j x.1
        (ehvfifFixedPoint hN ht hK hb hc hd he hp hq hs hr hcol hjoin x) := by
  have hmem : fifSubMap t j x.1 ∈ Icc (t j.castSucc) (t j.succ) :=
    image_fifSubMap_Icc ht j ▸ mem_image_of_mem _ x.2
  rw [ehvfifFixedPoint_eq_branch hN ht hK hb hc hd he hp hq hs hr hcol hjoin j hmem]
  have hinv : (⟨fifSubInvMap t j (fifSubMap t j x.1),
      fifSubInvMap_mapsTo_Icc ht j hmem⟩ : Icc (t 0) (t (Fin.last N))) = x :=
    Subtype.ext (fifSubInvMap_fifSubMap ht j x.1)
  rw [hinv, fifSubInvMap_fifSubMap ht j x.1]

/-- Independence of `ehvfifFixedPoint` from the choice of compact invariant set $K$. -/
theorem ehvfifFixedPoint_irrel_compact {K' : Set (WithLp 1 (ℝ × ℝ))}
    (hK' : IsEHVFIFInvariantCompact t v w b c d e s r p q K') :
    ehvfifFixedPoint hN ht hK' hb hc hd he hp hq hs hr hcol hjoin =
      ehvfifFixedPoint hN ht hK hb hc hd he hp hq hs hr hcol hjoin := by
  have : NeZero N := ⟨by omega⟩
  exact eq_ehvfifFixedPoint_of_ehvfifRBOp_eq hN ht hK hb hc hd he hp hq hs hr hcol hjoin
    (ehvfifFixedPoint_mem_endpointSpace hN ht hK' hb hc hd he hp hq hs hr hcol hjoin)
    (ehvfifRBOp_ehvfifFixedPoint hN ht hK' hb hc hd he hp hq hs hr hcol hjoin)

/-- Graph of `ehvfifFixedPoint` bundled in `NonemptyCompacts ([t_0, t_N] × K)`. -/
noncomputable def ehvfifGraphCompacts :
    NonemptyCompacts (Icc (t 0) (t (Fin.last N)) × K) where
  carrier := (fun x : Icc (t 0) (t (Fin.last N)) ↦
    (x, ⟨ehvfifFixedPoint hN ht hK hb hc hd he hp hq hs hr hcol hjoin x,
      ehvfifFixedPoint_mem_compact hN ht hK hb hc hd he hp hq hs hr hcol hjoin x⟩)) '' univ
  isCompact' := isCompact_univ.image (continuous_id.prodMk
    ((ehvfifFixedPoint hN ht hK hb hc hd he hp hq hs hr hcol hjoin).continuous.subtype_mk _))
  nonempty' := (Set.nonempty_of_mem
    (mem_univ (⟨t 0, left_mem_Icc.mpr (ht.monotone (Fin.zero_le _))⟩ :
      Icc (t 0) (t (Fin.last N))))).image _

/-- Definitional unfolding of `ehvfifGraphCompacts`. -/
lemma ehvfifGraphCompacts_def :
    ehvfifGraphCompacts hN ht hK hb hc hd he hp hq hs hr hcol hjoin =
      ⟨⟨(fun x : Icc (t 0) (t (Fin.last N)) ↦
          (x, ⟨ehvfifFixedPoint hN ht hK hb hc hd he hp hq hs hr hcol hjoin x,
            ehvfifFixedPoint_mem_compact hN ht hK hb hc hd he hp hq hs hr hcol hjoin x⟩)) '' univ,
        isCompact_univ.image (continuous_id.prodMk
          ((ehvfifFixedPoint hN ht hK hb hc hd he hp hq hs hr hcol hjoin).continuous.subtype_mk
            _))⟩,
        (Set.nonempty_of_mem (mem_univ
          (⟨t 0, left_mem_Icc.mpr (ht.monotone (Fin.zero_le _))⟩ :
            Icc (t 0) (t (Fin.last N))))).image _⟩ := rfl

@[simp, norm_cast, grind =]
lemma coe_ehvfifGraphCompacts :
    (ehvfifGraphCompacts hN ht hK hb hc hd he hp hq hs hr hcol hjoin :
      Set (Icc (t 0) (t (Fin.last N)) × K)) =
      (fun x : Icc (t 0) (t (Fin.last N)) ↦
        (x, ⟨ehvfifFixedPoint hN ht hK hb hc hd he hp hq hs hr hcol hjoin x,
          ehvfifFixedPoint_mem_compact hN ht hK hb hc hd he hp hq hs hr hcol hjoin x⟩)) ''
        univ := rfl

/-- The graph of `ehvfifFixedPoint` coincides with `ehvfifAttractor`. -/
theorem ehvfifGraphCompacts_eq_ehvfifAttractor :
    ehvfifGraphCompacts hN ht hK hb hc hd he hp hq hs hr hcol hjoin =
      ehvfifAttractor hN ht hK hb hc hd he hp hq hs hr hcol := by
  ext z
  rw [coe_ehvfifGraphCompacts]
  change (∃ x ∈ univ, (x, ⟨ehvfifFixedPoint hN ht hK hb hc hd he hp hq hs hr hcol hjoin x,
      ehvfifFixedPoint_mem_compact hN ht hK hb hc hd he hp hq hs hr hcol hjoin x⟩) = z) ↔
    z ∈ ehvfifAttractor hN ht hK hb hc hd he hp hq hs hr hcol
  rw [mem_ehvfifAttractor_iff_eq_ehvfifFixedPoint hN ht hK hb hc hd he hp hq hs hr hcol hjoin]
  exact ⟨fun ⟨x, _, hxz⟩ ↦ by cases hxz; rfl,
    fun hz_eq ↦ ⟨z.1, mem_univ _, Prod.ext rfl (Subtype.ext hz_eq.symm)⟩⟩

/-- `ehvfifGraphCompacts` satisfies `IsIFSAttractor`. -/
theorem isIFSAttractor_ehvfifGraphCompacts :
    IsIFSAttractor (ehvfifProdIFSMap ht hK)
      (ehvfifGraphCompacts hN ht hK hb hc hd he hp hq hs hr hcol hjoin) := by
  rw [ehvfifGraphCompacts_eq_ehvfifAttractor]
  exact isIFSAttractor_ehvfifAttractor hN ht hK hb hc hd he hp hq hs hr hcol

/-- Ambient graph $\{(x, f(x)) \mid x \in [t_0, t_N]\}$ of `ehvfifFixedPoint`. -/
noncomputable def ehvfifAmbientGraph : Set (ℝ × WithLp 1 (ℝ × ℝ)) :=
  (fun x : Icc (t 0) (t (Fin.last N)) ↦
    (x.1, ehvfifFixedPoint hN ht hK hb hc hd he hp hq hs hr hcol hjoin x)) '' univ

/-- Definitional unfolding of `ehvfifAmbientGraph`. -/
lemma ehvfifAmbientGraph_def :
    ehvfifAmbientGraph hN ht hK hb hc hd he hp hq hs hr hcol hjoin =
      (fun x : Icc (t 0) (t (Fin.last N)) ↦
        (x.1, ehvfifFixedPoint hN ht hK hb hc hd he hp hq hs hr hcol hjoin x)) '' univ := rfl

/-- Ambient self-similarity equation $\bigcup_{j=1}^N g_j(G(f)) = G(f)$ under
`ehvfifIFSMap`. -/
@[simp]
theorem iUnion_ehvfifIFSMap_ehvfifAmbientGraph :
    (⋃ j : Fin N,
      ehvfifIFSMap t b c d e s r p q j ''
        ehvfifAmbientGraph hN ht hK hb hc hd he hp hq hs hr hcol hjoin) =
      ehvfifAmbientGraph hN ht hK hb hc hd he hp hq hs hr hcol hjoin := by
  let emb : Icc (t 0) (t (Fin.last N)) × K → ℝ × WithLp 1 (ℝ × ℝ) := fun z ↦ (z.1.1, z.2.1)
  have hemb : ehvfifAmbientGraph hN ht hK hb hc hd he hp hq hs hr hcol hjoin =
      emb '' (ehvfifAttractor hN ht hK hb hc hd he hp hq hs hr hcol :
        Set (Icc (t 0) (t (Fin.last N)) × K)) := by
    rw [← ehvfifGraphCompacts_eq_ehvfifAttractor hN ht hK hb hc hd he hp hq hs hr hcol hjoin,
      coe_ehvfifGraphCompacts, image_image, ehvfifAmbientGraph_def]
  rw [hemb]
  have hcomm : ∀ j : Fin N,
      ehvfifIFSMap t b c d e s r p q j ''
        (emb '' (ehvfifAttractor hN ht hK hb hc hd he hp hq hs hr hcol :
          Set (Icc (t 0) (t (Fin.last N)) × K))) =
      emb '' (ehvfifProdIFSMap ht hK j ''
        (ehvfifAttractor hN ht hK hb hc hd he hp hq hs hr hcol :
          Set (Icc (t 0) (t (Fin.last N)) × K))) := fun j ↦ by
    simp only [image_image, emb, coe_ehvfifProdIFSMap_eq_ehvfifIFSMap]
  simp_rw [hcomm, ← image_iUnion,
    iUnion_image_ehvfifAttractor hN ht hK hb hc hd he hp hq hs hr hcol]

/-- Full Edelstein IFS contraction and graph-attractor theorem: there exists $\theta > 0$ such
that `Dynamics.WeightedSkewProd` is bi-Lipschitz equivalent to the Euclidean metric, every $g_j$
is Edelstein contractive, and the lifted graph of `ehvfifFixedPoint` is the unique
attractor of $\mathcal{I}$. -/
theorem exists_theta_edelstein_and_graph_eq_attractor :
    ∃ (θ : ℝ) (_ : Fact (0 < θ)),
      (∃ K₁ K₂ : ℝ≥0,
        LipschitzWith K₁
          (ehvfifEuclideanEmbed ∘
            WeightedSkewProd.toProd (X := Icc (t 0) (t (Fin.last N))) (Y := K) (θ := θ)) ∧
        AntilipschitzWith K₂
          (ehvfifEuclideanEmbed ∘
            WeightedSkewProd.toProd (X := Icc (t 0) (t (Fin.last N))) (Y := K) (θ := θ))) ∧
      (∀ j : Fin N, IsEdelsteinContractive (ehvfifWeightedIFSMap ht hK θ j)) ∧
      IsIFSAttractor (ehvfifWeightedIFSMap ht hK θ)
        ((ehvfifGraphCompacts hN ht hK hb hc hd he hp hq hs hr hcol hjoin).map
          (WeightedSkewProd.homeomorphProd (Icc (t 0) (t (Fin.last N))) K θ).symm
          (WeightedSkewProd.homeomorphProd (Icc (t 0) (t (Fin.last N))) K θ).symm.continuous) := by
  obtain ⟨θ, hθ, hbilip, hf⟩ := exists_theta_isEdelsteinContractive_ehvfifWeightedIFSMap hN ht hK
    hb hc hd he hp hq hs hr hcol
  let e := WeightedSkewProd.homeomorphProd (Icc (t 0) (t (Fin.last N))) K θ
  exact ⟨θ, hθ, hbilip, hf, isIFSAttractor_map_homeomorph e.symm
    (g := ehvfifWeightedIFSMap ht hK θ) (fun _ _ ↦ rfl)
    (isIFSAttractor_ehvfifGraphCompacts hN ht hK hb hc hd he hp hq hs hr hcol hjoin)⟩

/-! ### Definition of the Edelstein Hidden Variable Fractal Interpolation Function -/

/-- The Edelstein hidden variable fractal interpolation function (EHVFIF)
$f_1 : [t_0, t_N] \to \mathbb{R}$, defined as the first coordinate of
`ehvfifFixedPoint`. -/
noncomputable def ehvfifFunction (x : Icc (t 0) (t (Fin.last N))) : ℝ :=
  (ehvfifFixedPoint hN ht hK hb hc hd he hp hq hs hr hcol hjoin x).fst

/-- Definitional unfolding of `ehvfifFunction`. -/
lemma ehvfifFunction_def (x : Icc (t 0) (t (Fin.last N))) :
    ehvfifFunction hN ht hK hb hc hd he hp hq hs hr hcol hjoin x =
      (ehvfifFixedPoint hN ht hK hb hc hd he hp hq hs hr hcol hjoin x).fst := rfl

@[simp, grind =]
lemma ehvfifFunction_apply (x : Icc (t 0) (t (Fin.last N))) :
    ehvfifFunction hN ht hK hb hc hd he hp hq hs hr hcol hjoin x =
      (ehvfifFixedPoint hN ht hK hb hc hd he hp hq hs hr hcol hjoin x).fst := rfl

/-- Continuity of `ehvfifFunction` on $[t_0, t_N]$. -/
@[fun_prop]
theorem continuous_ehvfifFunction :
    Continuous (ehvfifFunction hN ht hK hb hc hd he hp hq hs hr hcol hjoin) :=
  (WithLp.continuous_fst 1 ℝ ℝ).comp
    (ehvfifFixedPoint hN ht hK hb hc hd he hp hq hs hr hcol hjoin).continuous

/-- Node interpolation property $f_1(t_k) = v_k$ of `ehvfifFunction`. -/
theorem ehvfifFunction_node (k : Fin (N + 1)) (hk : t k ∈ Icc (t 0) (t (Fin.last N))) :
    ehvfifFunction hN ht hK hb hc hd he hp hq hs hr hcol hjoin ⟨t k, hk⟩ = v k := by
  rw [ehvfifFunction_apply, ehvfifFixedPoint_node]; rfl

/-- First-component functional equation
$f_1(L_j(x)) = b_j(x)\,s_j(f_1(x)) + c_j(x)\,r_j(f_2(x)) + p_j(x)$ on $[t_0, t_N]$. -/
theorem ehvfifFunction_fifSubMap (j : Fin N) (x : Icc (t 0) (t (Fin.last N))) :
    ehvfifFunction hN ht hK hb hc hd he hp hq hs hr hcol hjoin
        ⟨fifSubMap t j x.1, fifSubMap_mapsTo_Icc ht j x.2⟩ =
      b j x.1 * s j (ehvfifFixedPoint hN ht hK hb hc hd he hp hq hs hr hcol hjoin x).fst +
        c j x.1 * r j (ehvfifFixedPoint hN ht hK hb hc hd he hp hq hs hr hcol hjoin x).snd +
        p j x.1 := by
  rw [ehvfifFunction_apply, ehvfifFixedPoint_fifSubMap, ehvfifVerticalMap_fst]

/-- Independence of `ehvfifFunction` from the choice of compact invariant set $K$. -/
theorem ehvfifFunction_irrel_compact {K' : Set (WithLp 1 (ℝ × ℝ))}
    (hK' : IsEHVFIFInvariantCompact t v w b c d e s r p q K') :
    ehvfifFunction hN ht hK' hb hc hd he hp hq hs hr hcol hjoin =
      ehvfifFunction hN ht hK hb hc hd he hp hq hs hr hcol hjoin := by
  funext x
  rw [ehvfifFunction_apply, ehvfifFunction_apply,
    ehvfifFixedPoint_irrel_compact hN ht hK hb hc hd he hp hq hs hr hcol hjoin hK']

/-- Extension of `ehvfifFunction` to $\mathbb{R} \to \mathbb{R}$ by clamping to
$[t_0, t_N]$. -/
noncomputable def ehvfifRealFun (x : ℝ) : ℝ :=
  ehvfifFunction hN ht hK hb hc hd he hp hq hs hr hcol hjoin
    ⟨min (max x (t 0)) (t (Fin.last N)),
      le_min (le_max_right x (t 0)) (ht.monotone (Fin.zero_le _)), min_le_right _ _⟩

/-- Definitional unfolding of `ehvfifRealFun`. -/
lemma ehvfifRealFun_def (x : ℝ) :
    ehvfifRealFun hN ht hK hb hc hd he hp hq hs hr hcol hjoin x =
      ehvfifFunction hN ht hK hb hc hd he hp hq hs hr hcol hjoin
        ⟨min (max x (t 0)) (t (Fin.last N)),
          le_min (le_max_right x (t 0)) (ht.monotone (Fin.zero_le _)), min_le_right _ _⟩ := rfl

/-- On $[t_0, t_N]$, `ehvfifRealFun` agrees with `ehvfifFunction`. -/
theorem ehvfifRealFun_of_mem {x : ℝ} (hx : x ∈ Icc (t 0) (t (Fin.last N))) :
    ehvfifRealFun hN ht hK hb hc hd he hp hq hs hr hcol hjoin x =
      ehvfifFunction hN ht hK hb hc hd he hp hq hs hr hcol hjoin ⟨x, hx⟩ := by
  have hclamp : (⟨min (max x (t 0)) (t (Fin.last N)),
      le_min (le_max_right x (t 0)) (ht.monotone (Fin.zero_le _)),
      min_le_right _ _⟩ : Icc (t 0) (t (Fin.last N))) = ⟨x, hx⟩ :=
    Subtype.ext (by simp [max_eq_left hx.1, min_eq_left hx.2])
  rw [ehvfifRealFun_def, hclamp]

/-- Global continuity of `ehvfifRealFun` on $\mathbb{R}$. -/
@[fun_prop]
theorem continuous_ehvfifRealFun :
    Continuous (ehvfifRealFun hN ht hK hb hc hd he hp hq hs hr hcol hjoin) :=
  (continuous_ehvfifFunction hN ht hK hb hc hd he hp hq hs hr hcol hjoin).comp
    (((continuous_id.max continuous_const).min continuous_const).subtype_mk _)

/-- Continuity of `ehvfifRealFun` on $[t_0, t_N]$. -/
theorem continuousOn_ehvfifRealFun :
    ContinuousOn (ehvfifRealFun hN ht hK hb hc hd he hp hq hs hr hcol hjoin)
      (Icc (t 0) (t (Fin.last N))) :=
  (continuous_ehvfifRealFun hN ht hK hb hc hd he hp hq hs hr hcol hjoin).continuousOn

/-- Node interpolation $f_1(t_k) = v_k$ for `ehvfifRealFun`. -/
@[simp]
theorem ehvfifRealFun_node (k : Fin (N + 1)) :
    ehvfifRealFun hN ht hK hb hc hd he hp hq hs hr hcol hjoin (t k) = v k := by
  have hk : t k ∈ Icc (t 0) (t (Fin.last N)) :=
    ⟨ht.monotone (Fin.zero_le k), ht.monotone (Fin.le_last k)⟩
  rw [ehvfifRealFun_of_mem hN ht hK hb hc hd he hp hq hs hr hcol hjoin hk, ehvfifFunction_node]

/-- Exact planar graph identity connecting `Papers.arxiv_2601_15658.planarGraphVec` of
`Papers.arxiv_2601_15658.ehvfifRealFun` over $[t_0, t_N]$ with the graph of
`Papers.arxiv_2601_15658.ehvfifFunction`. -/
theorem planarGraphVec_ehvfifRealFun_eq :
    planarGraphVec (Icc (t 0) (t (Fin.last N)))
      (ehvfifRealFun hN ht hK hb hc hd he hp hq hs hr hcol hjoin) =
      (fun x : Icc (t 0) (t (Fin.last N)) ↦
        ![x.1, ehvfifFunction hN ht hK hb hc hd he hp hq hs hr hcol hjoin x]) '' univ := by
  ext z
  rw [mem_planarGraphVec_iff]
  refine ⟨fun ⟨x, hx, hxz⟩ ↦ ⟨⟨x, hx⟩, mem_univ _, by
      rw [← hxz, ehvfifRealFun_of_mem hN ht hK hb hc hd he hp hq hs hr hcol hjoin hx]⟩,
    fun ⟨x, _, hxz⟩ ↦ ⟨x.1, x.2, by
      rw [← hxz, ehvfifRealFun_of_mem hN ht hK hb hc hd he hp hq hs hr hcol hjoin x.2]⟩⟩

end Standing

end AttractorGraphAndFixedPoint

end Papers.arxiv_2601_15658

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Fern\'andez-Duque, "Dynamic
   Topological Completeness for $\mathbb R^2$", arXiv:2611.12499,
   https://arxiv.org/abs/2611.12499v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2611_12499.TreeEmbeddings

/-!
# Commutativity of $\dot\omega$ with Tree Maps

Formalization of `Lemma \ref{commutes}` from Section 5 of David Fern\'andez-Duque, *Dynamic
Topological Completeness for $\mathbb R^2$* (`arXiv:2611.12499`, `DTLR2.tex` lines 644–725):

- **`commutes_of_dom`**: Case 1 on `dom(Θ₀)` without needing injectivity of `ι`.
- **`commutes` (`Lemma \ref{commutes}`)**: `g (\dot\omega x) = \dot\omega (f x)` for
  `Θ⁰ →_f Φ¹ ↪_ι Θ¹` when `g` commutes with limits, `ι` is injective on `Φ¹`, and
  `g ∘ ω = ω ∘ ι ∘ f_-`.
- **`erratum_commutes_noninj`**: Counterexample showing `Set.InjOn ι Φ₁.branches` is essential
  for Case 2 (see `Papers/arxiv_2611_12499/README.md` `## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_2611_12499

section Commutes

/-- Every ball `B ∈ Θ.balls` contains a point `z ∈ Θ.dom` whose minimum ball is `B`. -/
lemma exists_dom_minBall_eq (Θ : OpenBallTree) {B : OpenBall} (hB : B ∈ Θ.balls) :
    ∃ z : Plane, z ∈ B.toSet ∧ ∃ hz : z ∈ Θ.dom, Θ.minBall z hz = B := by
  obtain ⟨z, hzB, heq⟩ :=
    dotOmega_eq_at_ball (W := Option OpenBall) (fun _ ↦ none) Θ Option.some hB
  by_cases hzd : z ∈ Θ.dom
  · refine ⟨z, hzB, hzd, ?_⟩
    rw [dotOmega_of_dom (fun _ ↦ none) Θ Option.some (x := ⟨z, hzd.1⟩) hzd] at heq
    exact Option.some.inj heq
  · exfalso
    have hzl : z ∈ Θ.lim := Θ.mem_lim_iff.mpr ⟨Θ.subset_root B hB hzB, hzd⟩
    rw [dotOmega_of_lim (fun _ ↦ none) Θ Option.some (x := ⟨z, hzl.1⟩) hzl] at heq
    cases heq

/-- Case 1 of **`Lemma \ref{commutes}` (`DTLR2.tex:661–681`)**: on `dom(Θ₀)`,
`g (\dot\omega x) = \dot\omega (f x)` unconditionally (without needing injectivity of `ι` or
continuity of `ω`). -/
theorem commutes_of_dom {W : Type*} (lim : (ℕ → W) → W) (g : W → W)
    {f : Plane → Plane} {Θ₀ Θ₁ : OpenBallTree} {Φ₁ : SegmentTree}
    {f_ : OpenBall → AxisSegment} {ι : AxisSegment → OpenBall} (ω : OpenBall → W)
    (hf : IsTreeMap f Θ₀ Φ₁ f_) (hemb : IsEmbedded Φ₁ Θ₁ ι)
    (hgω : ∀ B ∈ Θ₀.balls, g (ω B) = ω (ι (f_ B)))
    {x : Plane} (hx : x ∈ Θ₀.dom) :
    ∃ hfx : f x ∈ Θ₁.root.toSet,
      g (dotOmega lim Θ₀ ω ⟨x, hx.1⟩) = dotOmega lim Θ₁ ω ⟨f x, hfx⟩ := by
  have hx1_dom : f x ∈ Θ₁.dom := hemb.im_subset (hf.maps_dom x hx)
  refine ⟨hx1_dom.1, ?_⟩
  rw [dotOmega_of_dom lim Θ₀ ω (x := ⟨x, hx.1⟩) hx,
    dotOmega_of_dom lim Θ₁ ω (x := ⟨f x, hx1_dom.1⟩) hx1_dom]
  rw [hemb.commutes (f x) (hf.maps_dom x hx), hf.commutes_dom x hx]
  exact hgω _ (Θ₀.minBall_mem_ancestors hx).1

/-- **`Lemma \ref{commutes}` (`DTLR2.tex:644–725`)**: If `g` commutes with `lim` along
`R`-monotone sequences, `Θ₀ →_f Φ₁ ↪_ι Θ₁` with `ι` injective on `Φ₁` (required by Case 2; see
`erratum_commutes_noninj` and `Papers/arxiv_2611_12499/README.md`), `ω` is continuous on `Θ₀`, and
`g ∘ ω = ω ∘ ι ∘ f_-`, then `g (\dot\omega x) = \dot\omega (f x)` for all `x ∈ root(Θ₀)`. -/
theorem commutes {W : Type*} {R : W → W → Prop}
    {lim : (ℕ → W) → W} {g : W → W}
    (hg_comm : ∀ w : ℕ → W, IsRMonotoneSeq R w → g (lim w) = lim (fun n ↦ g (w n)))
    {f : Plane → Plane} {Θ₀ Θ₁ : OpenBallTree} {Φ₁ : SegmentTree}
    {f_ : OpenBall → AxisSegment} {ι : AxisSegment → OpenBall} (ω : OpenBall → W)
    (hf : IsTreeMap f Θ₀ Φ₁ f_) (hemb : IsEmbedded Φ₁ Θ₁ ι)
    (hinj : Set.InjOn ι Φ₁.branches) (hω0 : IsBallTreeCont R Θ₀ ω)
    (hgω : ∀ B ∈ Θ₀.balls, g (ω B) = ω (ι (f_ B)))
    {x : Plane} (hx : x ∈ Θ₀.root.toSet) :
    ∃ hfx : f x ∈ Θ₁.root.toSet,
      g (dotOmega lim Θ₀ ω ⟨x, hx⟩) = dotOmega lim Θ₁ ω ⟨f x, hfx⟩ := by
  classical
  by_cases hdom : x ∈ Θ₀.dom
  · exact commutes_of_dom lim g ω hf hemb hgω hdom
  · have hl : x ∈ Θ₀.lim := Θ₀.mem_lim_iff.mpr ⟨hx, hdom⟩
    let Bseq : ℕ → OpenBall := fun n ↦ Θ₀.chainSeq x hl n
    let Cseq : ℕ → OpenBall := fun n ↦ ι (f_ (Bseq n))
    have hB_mem : ∀ n, Bseq n ∈ Θ₀.balls := fun n ↦ (Θ₀.chainSeq_mem_ancestors hl n).1
    have hfB_mem : ∀ n, f_ (Bseq n) ∈ Φ₁.branches := fun n ↦ hf.bijOn.mapsTo (hB_mem n)
    have hC_mem : ∀ n, Cseq n ∈ Θ₁.balls := fun n ↦ hemb.iota_mem_balls (hfB_mem n)
    have hf0_root : f_ Θ₀.root = Φ₁.root := by
      obtain ⟨D, hD, hD_eq⟩ := hf.bijOn.surjOn Φ₁.root_mem
      have h1 : Φ₁.AttachRelStar Φ₁.root (f_ Θ₀.root) := by
        rw [← hD_eq]
        exact (hf.order_iso Θ₀.root Θ₀.root_mem D hD).mp (Θ₀.subset_root D hD)
      exact Φ₁.attachRelStar_antisymm (Φ₁.attachRelStar_root (hf.bijOn.mapsTo Θ₀.root_mem)) h1
    have hC0 : Cseq 0 = Θ₁.root := by
      have hd0 : Θ₀.depth Θ₀.root = 0 := Θ₀.depth_root
      have hch := Θ₀.chainSeq_eq_of_mem_ancestors hl ⟨Θ₀.root_mem, hx⟩
      rw [hd0] at hch
      dsimp only [Cseq, Bseq]
      rw [hch, hf0_root, hemb.iota_root_eq]
    have hC_ssub : ∀ n, (Cseq (n + 1)).toSet ⊂ (Cseq n).toSet := by
      intro n
      have hB_ss := Θ₀.chainSeq_ssubset_succ hl n
      have hrel : Φ₁.AttachRelStar (f_ (Bseq (n + 1))) (f_ (Bseq n)) :=
        (hf.order_iso _ (hB_mem n) _ (hB_mem (n + 1))).mp hB_ss.1
      have hne_b : f_ (Bseq (n + 1)) ≠ f_ (Bseq n) := by
        intro heq
        have hsub : (Bseq n).toSet ⊆ (Bseq (n + 1)).toSet :=
          (hf.order_iso _ (hB_mem (n + 1)) _ (hB_mem n)).mpr (heq ▸ Relation.ReflTransGen.refl)
        exact hB_ss.2 hsub
      have hsub := hemb.iota_subset_of_attachRelStar hinj hrel
      refine ⟨hsub, fun hsup ↦ hne_b (hinj (hfB_mem (n + 1)) (hfB_mem n)
        (OpenBall.toSet_inj (Set.Subset.antisymm hsub hsup)))⟩
    have hC_sub_le : ∀ {m n}, m ≤ n → (Cseq n).toSet ⊆ (Cseq m).toSet := by
      intro m n hmn
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
      clear hmn
      induction k with
      | zero => exact Set.Subset.rfl
      | succ k ih => exact (hC_ssub (m + k)).1.trans ih
    have hz_ex : ∀ n : ℕ, ∃ z : Plane, z ∈ (Bseq n).toSet ∧
        ∃ hz : z ∈ Θ₀.dom, Θ₀.minBall z hz = Bseq n :=
      fun n ↦ exists_dom_minBall_eq Θ₀ (hB_mem n)
    let zseq : ℕ → Plane := fun n ↦ (hz_ex n).choose
    have hz_B : ∀ n, zseq n ∈ (Bseq n).toSet := fun n ↦ (hz_ex n).choose_spec.1
    have hz_dom : ∀ n, zseq n ∈ Θ₀.dom := fun n ↦ (hz_ex n).choose_spec.2.choose
    have hz_min : ∀ n, Θ₀.minBall (zseq n) (hz_dom n) = Bseq n :=
      fun n ↦ (hz_ex n).choose_spec.2.choose_spec
    have hfz_dom : ∀ n, f (zseq n) ∈ Θ₁.dom := fun n ↦ hemb.im_subset (hf.maps_dom _ (hz_dom n))
    have hfz_min : ∀ n, Θ₁.minBall (f (zseq n)) (hfz_dom n) = Cseq n := fun n ↦ by
      rw [hemb.commutes _ (hf.maps_dom _ (hz_dom n)), hf.commutes_dom _ (hz_dom n), hz_min n]
    have hfz_C : ∀ n, f (zseq n) ∈ (Cseq n).toSet := fun n ↦ by
      rw [← hfz_min n]
      exact (Θ₁.minBall_mem_ancestors (hfz_dom n)).2
    have hz_tendsto : Filter.Tendsto zseq Filter.atTop (nhds x) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (Θ₀.chainSeq_tendsto_diam_zero hl) ε hε
      refine ⟨N, fun n hn ↦ ?_⟩
      have hdiam : dist (Bseq n).diam 0 < ε := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_pos (Bseq n).diam_pos] at hdiam
      have hdist := (Bseq n).dist_lt_diam (hz_B n) (Θ₀.chainSeq_mem_ancestors hl n).2
      exact hdist.trans hdiam
    have hfz_tendsto : Filter.Tendsto (fun n ↦ f (zseq n)) Filter.atTop (nhds (f x)) := by
      have hf_cont_at : ContinuousWithinAt f Θ₀.root.toSet x := hf.cont x hx
      have hnhds : nhdsWithin x Θ₀.root.toSet = nhds x :=
        Θ₀.root.isOpen_toSet.nhdsWithin_eq hx
      rw [ContinuousWithinAt, hnhds] at hf_cont_at
      exact hf_cont_at.comp hz_tendsto
    have hfx_C : ∀ n, f x ∈ (Cseq n).toSet := by
      intro n
      have hcl : f x ∈ closure (Cseq (n + 1)).toSet := by
        refine mem_closure_of_tendsto hfz_tendsto ?_
        rw [Filter.eventually_atTop]
        exact ⟨n + 1, fun m hm ↦ hC_sub_le hm (hfz_C m)⟩
      have hne : Cseq (n + 1) ≠ Cseq n := fun h ↦ (hC_ssub n).2 (h ▸ Set.Subset.rfl)
      exact Θ₁.closure_subset_of_ssubset (hC_mem (n + 1)) (hC_mem n) hne (hC_ssub n).1 hcl
    have hfx_root : f x ∈ Θ₁.root.toSet := hC0 ▸ hfx_C 0
    have hC_inj : Function.Injective Cseq := by
      intro m n heq
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have h1 : (Cseq (m + 1)).toSet ⊂ (Cseq m).toSet := hC_ssub m
        have h2 : (Cseq n).toSet ⊆ (Cseq (m + 1)).toSet := hC_sub_le hlt
        exact h1.2 (heq ▸ h2)
      · have h1 : (Cseq (n + 1)).toSet ⊂ (Cseq n).toSet := hC_ssub n
        have h2 : (Cseq m).toSet ⊆ (Cseq (n + 1)).toSet := hC_sub_le hlt
        exact h1.2 (heq ▸ h2)
    have hfx_lim : f x ∈ Θ₁.lim := by
      refine ⟨hfx_root, ?_⟩
      exact (Set.infinite_range_of_injective hC_inj).mono (by
        rintro _ ⟨n, rfl⟩
        exact ⟨hC_mem n, hfx_C n⟩)
    have hanc_eq : ∀ B ∈ Θ₁.ancestors (f x), ∃ n, B = Cseq n := by
      intro B ⟨hB, hfxB⟩
      have hev : ∀ᶠ n in Filter.atTop, f (zseq n) ∈ B.toSet :=
        hfz_tendsto.eventually (B.isOpen_toSet.mem_nhds hfxB)
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
      have hfN : f (zseq N) ∈ B.toSet := hN N le_rfl
      have hCN_sub : (Cseq N).toSet ⊆ B.toSet := by
        rw [← hfz_min N]
        exact Θ₁.minBall_subset_of_mem_ancestors (hfz_dom N) ⟨hB, hfN⟩
      by_cases hEq : Cseq N = B
      · exact ⟨N, hEq.symm⟩
      · have hss : (Cseq N).toSet ⊂ B.toSet :=
          ⟨hCN_sub, fun hsup ↦ hEq (OpenBall.toSet_inj (Set.Subset.antisymm hCN_sub hsup))⟩
        obtain ⟨b', hb', hbiota, hrel⟩ :=
          hemb.lift_superset (f_ (Bseq N)) (hfB_mem N) B hB hss
        obtain ⟨D, hD, hDf⟩ := hf.bijOn.surjOn hb'
        have hsub_D : (Bseq N).toSet ⊆ D.toSet :=
          (hf.order_iso D hD (Bseq N) (hB_mem N)).mpr (hDf ▸ hrel)
        have hxD : x ∈ D.toSet := hsub_D (Θ₀.chainSeq_mem_ancestors hl N).2
        have hD_eq : D = Bseq (Θ₀.depth D) :=
          (Θ₀.chainSeq_eq_of_mem_ancestors hl ⟨hD, hxD⟩).symm
        refine ⟨Θ₀.depth D, ?_⟩
        dsimp only [Cseq]
        rw [← hD_eq, hDf, hbiota]
    have hC_depth : ∀ n, Θ₁.depth (Cseq n) = n := by
      intro n
      induction n with
      | zero => rw [hC0, Θ₁.depth_root]
      | succ n ih =>
        have hlt : Θ₁.depth (Cseq n) < Θ₁.depth (Cseq (n + 1)) :=
          Θ₁.depth_lt_of_ssubset (hC_mem n) (hC_ssub n)
        have hle : (Θ₁.strictSupersets_finite (Cseq (n + 1))).toFinset ⊆
            (Finset.range (n + 1)).image Cseq := by
          intro B hB
          rw [Set.Finite.mem_toFinset] at hB
          have hB_anc : B ∈ Θ₁.ancestors (f x) := ⟨hB.1, hB.2.1 (hfx_C (n + 1))⟩
          obtain ⟨m, rfl⟩ := hanc_eq B hB_anc
          refine Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr ?_, rfl⟩
          by_contra hm_ge
          have hmn : n + 1 ≤ m := le_of_not_gt hm_ge
          exact hB.2.2 (hC_sub_le hmn)
        have hcard : Θ₁.depth (Cseq (n + 1)) ≤ n + 1 := by
          calc Θ₁.depth (Cseq (n + 1))
              = (Θ₁.strictSupersets_finite (Cseq (n + 1))).toFinset.card := rfl
            _ ≤ ((Finset.range (n + 1)).image Cseq).card := Finset.card_le_card hle
            _ ≤ (Finset.range (n + 1)).card := Finset.card_image_le
            _ = n + 1 := Finset.card_range (n + 1)
        omega
    have hchain_eq : ∀ n, Θ₁.chainSeq (f x) hfx_lim n = Cseq n := by
      intro n
      have hch := Θ₁.chainSeq_eq_of_mem_ancestors hfx_lim ⟨hC_mem n, hfx_C n⟩
      rw [hC_depth n] at hch
      exact hch
    refine ⟨hfx_root, ?_⟩
    rw [dotOmega_of_lim lim Θ₀ ω (x := ⟨x, hx⟩) hl,
      dotOmega_of_lim lim Θ₁ ω (x := ⟨f x, hfx_root⟩) hfx_lim]
    have hmono : IsRMonotoneSeq R (fun n ↦ ω (Bseq n)) := fun n ↦
      hω0 (Bseq n) (hB_mem n) (Bseq (n + 1)) (hB_mem (n + 1)) (Θ₀.chainSeq_ssubset_succ hl n).1
    rw [hg_comm _ hmono]
    congr 1
    funext n
    rw [hchain_eq n]
    exact hgω (Bseq n) (hB_mem n)

private noncomputable def stairHalf (k : ℕ) : ℝ := (1 / 2 : ℝ) ^ (k + 2)

private lemma stairHalf_pos (k : ℕ) : 0 < stairHalf k := by dsimp [stairHalf]; positivity

private lemma stairHalf_lt {a b : ℕ} (h : a < b) : stairHalf b < stairHalf a :=
  pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by omega)

private lemma stairHalf_le {a b : ℕ} (h : a ≤ b) : stairHalf b ≤ stairHalf a :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

private noncomputable def stairSeg (n : ℕ) : AxisSegment :=
  if n = 0 then ⟨true, 0, -1, 1, by norm_num⟩
  else if n = 1 then ⟨false, 0, 0, 1 / 2, by norm_num⟩
  else if n = 2 then ⟨true, stairHalf 0, 0, stairHalf 0, stairHalf_pos 0⟩
  else if n % 2 = 1 then
    ⟨false, stairHalf (n / 2), stairHalf (n / 2 + 1), stairHalf (n / 2 - 1),
      stairHalf_lt (by omega)⟩
  else
    ⟨true, stairHalf (n / 2 - 1), stairHalf (n / 2 + 1), stairHalf (n / 2 - 1),
      stairHalf_lt (by omega)⟩

private lemma stairSeg_isHoriz_iff (n : ℕ) : (stairSeg n).isHoriz = true ↔ n % 2 = 0 := by
  rcases eq_or_ne n 0 with rfl | h0; · simp [stairSeg]
  rcases eq_or_ne n 1 with rfl | h1; · simp [stairSeg]
  rcases eq_or_ne n 2 with rfl | h2; · simp [stairSeg]
  dsimp [stairSeg]; simp only [h0, h1, h2, ↓reduceIte]; split_ifs <;> simp <;> omega

private lemma stairSeg_coords_ge3 {n : ℕ} (hn : 3 ≤ n) {p : Plane} (hp : p ∈ (stairSeg n).toSet) :
    0 < p 0 ∧ 0 < p 1 ∧ p 0 ≤ stairHalf (n / 2 - 1) ∧ p 1 ≤ stairHalf (n / 2 - 1) := by
  have hne : n ≠ 0 ∧ n ≠ 1 ∧ n ≠ 2 := by omega
  by_cases hmod : n % 2 = 1
  · have hv : (stairSeg n).isHoriz = false :=
      Bool.eq_false_iff.mpr fun h ↦ by have := (stairSeg_isHoriz_iff n).mp h; omega
    rw [(stairSeg n).mem_toSet_of_vert hv] at hp
    have hpar : (stairSeg n).fixed = stairHalf (n / 2) ∧
        (stairSeg n).lo = stairHalf (n / 2 + 1) ∧
        (stairSeg n).hi = stairHalf (n / 2 - 1) := by simp [stairSeg, hne.1, hne.2.1, hne.2.2, hmod]
    rw [hpar.1, hpar.2.1, hpar.2.2] at hp
    exact ⟨hp.1 ▸ stairHalf_pos _, lt_of_lt_of_le (stairHalf_pos _) hp.2.1,
      hp.1 ▸ stairHalf_le (by omega), hp.2.2⟩
  · have hh : (stairSeg n).isHoriz = true := (stairSeg_isHoriz_iff n).mpr (by omega)
    rw [(stairSeg n).mem_toSet_of_horiz hh] at hp
    have hpar : (stairSeg n).fixed = stairHalf (n / 2 - 1) ∧
        (stairSeg n).lo = stairHalf (n / 2 + 1) ∧
        (stairSeg n).hi = stairHalf (n / 2 - 1) := by simp [stairSeg, hne.1, hne.2.1, hne.2.2, hmod]
    rw [hpar.1, hpar.2.1, hpar.2.2] at hp
    exact ⟨lt_of_lt_of_le (stairHalf_pos _) hp.2.1, hp.1 ▸ stairHalf_pos _, hp.2.2, hp.1 ▸ le_rfl⟩

private lemma stairSeg_disjoint_of_add_two_le {j n : ℕ} (hjn : j + 2 ≤ n) :
    Disjoint (stairSeg j).toSet (stairSeg n).toSet := by
  rw [Set.disjoint_left]; intro p hpj hpn
  have hn3 : 3 ≤ n ∨ (j = 0 ∧ n = 2) := by omega
  rcases hn3 with hn3 | ⟨rfl, rfl⟩
  · obtain ⟨hp0, hp1, hle0, hle1⟩ := stairSeg_coords_ge3 hn3 hpn
    rcases eq_or_ne j 0 with rfl | hj0
    · rw [(stairSeg 0).mem_toSet_of_horiz (by simp [stairSeg])] at hpj
      have : (stairSeg 0).fixed = 0 := by simp [stairSeg]
      linarith
    rcases eq_or_ne j 1 with rfl | hj1
    · rw [(stairSeg 1).mem_toSet_of_vert (by simp [stairSeg])] at hpj
      have : (stairSeg 1).fixed = 0 := by simp [stairSeg]
      linarith
    rcases eq_or_ne j 2 with rfl | hj2
    · rw [(stairSeg 2).mem_toSet_of_horiz (by simp [stairSeg])] at hpj
      have : (stairSeg 2).fixed = stairHalf 0 := by simp [stairSeg]
      linarith [stairHalf_lt (by omega : 0 < n / 2 - 1)]
    · by_cases hjm : j % 2 = 1
      · have hv : (stairSeg j).isHoriz = false :=
          Bool.eq_false_iff.mpr fun h ↦ by have := (stairSeg_isHoriz_iff j).mp h; omega
        rw [(stairSeg j).mem_toSet_of_vert hv] at hpj
        have hfix : (stairSeg j).fixed = stairHalf (j / 2) := by simp [stairSeg, hj0, hj1, hj2, hjm]
        by_cases hnm : n % 2 = 1
        · have hv' : (stairSeg n).isHoriz = false :=
            Bool.eq_false_iff.mpr fun h ↦ by have := (stairSeg_isHoriz_iff n).mp h; omega
          rw [(stairSeg n).mem_toSet_of_vert hv'] at hpn
          have hn0 : n ≠ 0 := by omega
          have hn1 : n ≠ 1 := by omega
          have hn2 : n ≠ 2 := by omega
          have hfix' : (stairSeg n).fixed = stairHalf (n / 2) := by
            simp [stairSeg, hn0, hn1, hn2, hnm]
          linarith [stairHalf_lt (by omega : j / 2 < n / 2)]
        · linarith [stairHalf_lt (by omega : j / 2 < n / 2 - 1)]
      · have hh : (stairSeg j).isHoriz = true := (stairSeg_isHoriz_iff j).mpr (by omega)
        rw [(stairSeg j).mem_toSet_of_horiz hh] at hpj
        have hfix : (stairSeg j).fixed = stairHalf (j / 2 - 1) := by
          simp [stairSeg, hj0, hj1, hj2, hjm]
        linarith [stairHalf_lt (by omega : j / 2 - 1 < n / 2 - 1)]
  · rw [(stairSeg 0).mem_toSet_of_horiz (by simp [stairSeg])] at hpj
    rw [(stairSeg 2).mem_toSet_of_horiz (by simp [stairSeg])] at hpn
    have h0 : (stairSeg 0).fixed = 0 := by simp [stairSeg]
    have h2 : (stairSeg 2).fixed = stairHalf 0 := by simp [stairSeg]
    linarith [stairHalf_pos 0]

private noncomputable def stairPt (n : ℕ) : Plane :=
  if n = 0 then mkPlane 0 0
  else if n = 1 then mkPlane 0 (stairHalf 0)
  else if n % 2 = 0 then mkPlane (stairHalf (n / 2)) (stairHalf (n / 2 - 1))
  else mkPlane (stairHalf (n / 2)) (stairHalf (n / 2))

private lemma stairSeg_inter_succ (n : ℕ) :
    (stairSeg (n + 1)).toSet ∩ (stairSeg n).toSet = {stairPt n} ∧
    stairPt n ∈ (stairSeg (n + 1)).endpoints ∧ stairPt n ∉ (stairSeg n).endpoints := by
  have hk012 : ∀ (b1 b0 : AxisSegment) (p : Plane), b1.isHoriz = false → b0.isHoriz = true →
      p = mkPlane b1.fixed b0.fixed → b0.lo < b1.fixed → b1.fixed < b0.hi →
      b1.lo ≤ b0.fixed → b0.fixed ≤ b1.hi → (b1.lo = b0.fixed ∨ b1.hi = b0.fixed) →
      b1.toSet ∩ b0.toSet = {p} ∧ p ∈ b1.endpoints ∧ p ∉ b0.endpoints := by
    intro b1 b0 p hv hh hp hlo0 hhi0 hlo1 hhi1 hend
    refine ⟨?_, ?_, ?_⟩
    · ext q; constructor
      · rintro ⟨hq1, hq0⟩
        rw [b1.mem_toSet_of_vert hv] at hq1; rw [b0.mem_toSet_of_horiz hh] at hq0
        rw [Set.mem_singleton_iff, hp]
        exact PiLp.ext fun i ↦ match i with | 0 => hq1.1 | 1 => hq0.1
      · intro hq; rw [Set.mem_singleton_iff.mp hq, hp]
        exact ⟨(b1.mem_toSet_of_vert hv).mpr ⟨by simp, hlo1, hhi1⟩,
          (b0.mem_toSet_of_horiz hh).mpr ⟨by simp, hlo0.le, hhi0.le⟩⟩
    · rcases hend with h | h
      · exact Or.inl (by simp [hp, b1.p1_def, hv, h])
      · exact Or.inr (Set.mem_singleton_iff.mpr (by simp [hp, b1.p2_def, hv, h]))
    · rw [hp]; rintro (h | h)
      · have h0 := congrArg (fun q : Plane ↦ q 0) h
        simp [b0.p1_def, hh] at h0; linarith
      · have h0 := congrArg (fun q : Plane ↦ q 0) (Set.mem_singleton_iff.mp h)
        simp [b0.p2_def, hh] at h0; linarith
  have hk102 : ∀ (b1 b0 : AxisSegment) (p : Plane), b1.isHoriz = true → b0.isHoriz = false →
      p = mkPlane b0.fixed b1.fixed → b0.lo < b1.fixed → b1.fixed < b0.hi →
      b1.lo ≤ b0.fixed → b0.fixed ≤ b1.hi → (b1.lo = b0.fixed ∨ b1.hi = b0.fixed) →
      b1.toSet ∩ b0.toSet = {p} ∧ p ∈ b1.endpoints ∧ p ∉ b0.endpoints := by
    intro b1 b0 p hh hv hp hlo0 hhi0 hlo1 hhi1 hend
    refine ⟨?_, ?_, ?_⟩
    · ext q; constructor
      · rintro ⟨hq1, hq0⟩
        rw [b1.mem_toSet_of_horiz hh] at hq1; rw [b0.mem_toSet_of_vert hv] at hq0
        rw [Set.mem_singleton_iff, hp]
        exact PiLp.ext fun i ↦ match i with | 0 => hq0.1 | 1 => hq1.1
      · intro hq; rw [Set.mem_singleton_iff.mp hq, hp]
        exact ⟨(b1.mem_toSet_of_horiz hh).mpr ⟨by simp, hlo1, hhi1⟩,
          (b0.mem_toSet_of_vert hv).mpr ⟨by simp, hlo0.le, hhi0.le⟩⟩
    · rcases hend with h | h
      · exact Or.inl (by simp [hp, b1.p1_def, hh, h])
      · exact Or.inr (Set.mem_singleton_iff.mpr (by simp [hp, b1.p2_def, hh, h]))
    · rw [hp]; rintro (h | h)
      · have h1 := congrArg (fun q : Plane ↦ q 1) h
        simp [b0.p1_def, hv] at h1; linarith
      · have h1 := congrArg (fun q : Plane ↦ q 1) (Set.mem_singleton_iff.mp h)
        simp [b0.p2_def, hv] at h1; linarith
  rcases eq_or_ne n 0 with rfl | hn0
  · refine hk012 (stairSeg 1) (stairSeg 0) (stairPt 0) (by simp [stairSeg]) (by simp [stairSeg])
      (by simp [stairPt, stairSeg]) (by simp [stairSeg]) (by simp [stairSeg])
      (by simp [stairSeg]) (by simp [stairSeg]) (Or.inl (by simp [stairSeg]))
  rcases eq_or_ne n 1 with rfl | hn1
  · refine hk102 (stairSeg 2) (stairSeg 1) (stairPt 1) (by simp [stairSeg]) (by simp [stairSeg])
      (by simp [stairPt, stairSeg])
      (by
        rw [show (stairSeg 1).lo = 0 by simp [stairSeg],
          show (stairSeg 2).fixed = stairHalf 0 by simp [stairSeg]]
        exact stairHalf_pos 0)
      (by simp [stairSeg, stairHalf]; norm_num) (by simp [stairSeg])
      (by
        rw [show (stairSeg 2).hi = stairHalf 0 by simp [stairSeg],
          show (stairSeg 1).fixed = 0 by simp [stairSeg]]
        exact (stairHalf_pos 0).le)
      (Or.inl (by simp [stairSeg]))
  by_cases hmod : n % 2 = 0
  · have hh : (stairSeg n).isHoriz = true := (stairSeg_isHoriz_iff n).mpr hmod
    have hv : (stairSeg (n + 1)).isHoriz = false :=
      Bool.eq_false_iff.mpr fun h ↦ by have := (stairSeg_isHoriz_iff (n + 1)).mp h; omega
    have hdiv : (n + 1) / 2 = n / 2 := by omega
    have h1m : (n + 1) % 2 = 1 := by omega
    have hfix1 : (stairSeg (n + 1)).fixed = stairHalf (n / 2) := by
      simp [stairSeg, hn0, hn1, h1m, hdiv]
    have hhi1 : (stairSeg (n + 1)).hi = stairHalf (n / 2 - 1) := by
      simp [stairSeg, hn0, hn1, h1m, hdiv]
    have hlo1 : (stairSeg (n + 1)).lo = stairHalf (n / 2 + 1) := by
      simp [stairSeg, hn0, hn1, h1m, hdiv]
    have hnm : n % 2 ≠ 1 := by omega
    have hfix0 : (stairSeg n).fixed = stairHalf (n / 2 - 1) := by
      rcases eq_or_ne n 2 with rfl | hn2; · simp [stairSeg]
      simp [stairSeg, hn0, hn1, hn2, hnm]
    have hlo0_lt : (stairSeg n).lo < (stairSeg (n + 1)).fixed := by
      rw [hfix1]; rcases eq_or_ne n 2 with rfl | hn2
      · rw [show (stairSeg 2).lo = 0 by simp [stairSeg]]; exact stairHalf_pos _
      · have : (stairSeg n).lo = stairHalf (n / 2 + 1) := by
          simp [stairSeg, hn0, hn1, hn2, hnm]
        rw [this]; exact stairHalf_lt (by omega)
    have hhi0 : (stairSeg n).hi = stairHalf (n / 2 - 1) := by
      rcases eq_or_ne n 2 with rfl | hn2; · simp [stairSeg]
      simp [stairSeg, hn0, hn1, hn2, hnm]
    refine hk012 (stairSeg (n + 1)) (stairSeg n) (stairPt n) hv hh
      (by simp [stairPt, hn0, hn1, hmod, hfix1, hfix0]) hlo0_lt
      (by rw [hfix1, hhi0]; exact stairHalf_lt (by omega))
      (by rw [hlo1, hfix0]; exact stairHalf_le (by omega)) (by rw [hhi1, hfix0])
      (Or.inr (by rw [hhi1, hfix0]))
  · have hv : (stairSeg n).isHoriz = false :=
      Bool.eq_false_iff.mpr fun h ↦ hmod ((stairSeg_isHoriz_iff n).mp h)
    have hh : (stairSeg (n + 1)).isHoriz = true := (stairSeg_isHoriz_iff (n + 1)).mpr (by omega)
    have hdiv : (n + 1) / 2 - 1 = n / 2 := by omega
    have h1m : (n + 1) % 2 ≠ 1 := by omega
    have hadd : (n + 1) / 2 + 1 = n / 2 + 2 := by omega
    have hfix1 : (stairSeg (n + 1)).fixed = stairHalf (n / 2) := by
      simp [stairSeg, hn0, hn1, h1m, hdiv]
    have hhi1 : (stairSeg (n + 1)).hi = stairHalf (n / 2) := by
      simp [stairSeg, hn0, hn1, h1m, hdiv]
    have hlo1 : (stairSeg (n + 1)).lo = stairHalf (n / 2 + 2) := by
      simp [stairSeg, hn0, hn1, h1m, hadd]
    have hn2 : n ≠ 2 := by omega
    have hnm : n % 2 = 1 := by omega
    have hfix0 : (stairSeg n).fixed = stairHalf (n / 2) := by
      simp [stairSeg, hn0, hn1, hn2, hnm]
    have hlo0 : (stairSeg n).lo = stairHalf (n / 2 + 1) := by
      simp [stairSeg, hn0, hn1, hn2, hnm]
    have hhi0 : (stairSeg n).hi = stairHalf (n / 2 - 1) := by
      simp [stairSeg, hn0, hn1, hn2, hnm]
    refine hk102 (stairSeg (n + 1)) (stairSeg n) (stairPt n) hh hv
      (by simp [stairPt, hn0, hn1, hmod, hfix0, hfix1])
      (by rw [hlo0, hfix1]; exact stairHalf_lt (by omega))
      (by rw [hhi0, hfix1]; exact stairHalf_lt (by omega))
      (by rw [hlo1, hfix0]; exact stairHalf_le (by omega)) (by rw [hhi1, hfix0])
      (Or.inr (by rw [hhi1, hfix0]))

private lemma stairSeg_inj : Function.Injective stairSeg := by
  have hlt : ∀ {i j : ℕ}, i < j → stairSeg i ≠ stairSeg j := by
    intro i j hij hEq
    by_cases h1 : j = i + 1
    · subst h1
      have hiff := congrArg (fun b ↦ b.isHoriz = true) hEq
      simp only [stairSeg_isHoriz_iff] at hiff
      by_cases hi : i % 2 = 0
      · have := hiff.mp hi; omega
      · have := hiff.mpr (by omega); omega
    · exact Set.disjoint_left.mp (stairSeg_disjoint_of_add_two_le (j := i) (n := j) (by omega))
        (stairSeg i).p1_mem_toSet (hEq ▸ (stairSeg i).p1_mem_toSet)
  intro i j hij
  rcases lt_trichotomy i j with h | rfl | h
  · exact absurd hij (hlt h)
  · rfl
  · exact absurd hij.symm (hlt h)

private lemma stairCurve_piece_exists {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ∃ n : ℕ, (1 / 2 : ℝ) ^ (n + 1) ≤ t ∧ t < (1 / 2 : ℝ) ^ n := by
  obtain ⟨N, _⟩ := exists_pow_lt_of_lt_one ht0 (by norm_num : (1 / 2 : ℝ) < 1)
  let S : Finset ℕ := (Finset.range (N + 1)).filter (fun k ↦ t < (1 / 2 : ℝ) ^ k)
  have h0S : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simpa using ht1⟩
  refine ⟨S.max' ⟨0, h0S⟩, ?_, (Finset.mem_filter.mp (S.max'_mem ⟨0, h0S⟩)).2⟩
  by_contra hlt; push Not at hlt
  have hltN : S.max' ⟨0, h0S⟩ + 1 < N + 1 := by
    by_contra hge
    have := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
      (by omega : N ≤ S.max' ⟨0, h0S⟩ + 1)
    linarith
  have := S.le_max' (S.max' ⟨0, h0S⟩ + 1) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hltN, hlt⟩)
  omega

private noncomputable def stairAff (m : ℕ) (t : ℝ) : Plane :=
  let s := (t - (1 / 2 : ℝ) ^ (m + 1)) / ((1 / 2 : ℝ) ^ m - (1 / 2 : ℝ) ^ (m + 1))
  (1 - s) • stairPt m + s • (if m = 0 then mkPlane 1 0 else stairPt (m - 1))

private lemma continuous_stairAff (m : ℕ) : Continuous (stairAff m) :=
  (continuous_const.sub ((continuous_id.sub continuous_const).div_const _)).smul continuous_const
    |>.add (((continuous_id.sub continuous_const).div_const _).smul continuous_const)

private noncomputable def stairCurve (t : ℝ) : Plane :=
  let _ := Classical.propDecidable
  if h0 : t ≤ 0 then mkPlane 0 0
  else if h1 : 1 ≤ t then mkPlane 1 0
  else stairAff (stairCurve_piece_exists (not_le.mp h0) (not_le.mp h1)).choose t

private lemma stairCurve_of_interval {n : ℕ} {t : ℝ}
    (hlo : (1 / 2 : ℝ) ^ (n + 1) ≤ t) (hhi : t < (1 / 2 : ℝ) ^ n) :
    stairCurve t = stairAff n t := by
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) hlo
  have ht1 : t < 1 := lt_of_lt_of_le hhi (pow_le_one₀ (by norm_num) (by norm_num))
  simp only [stairCurve, not_le.mpr ht0, not_le.mpr ht1, ↓reduceDIte]
  set hex := stairCurve_piece_exists ht0 ht1
  have hm : hex.choose = n := by
    obtain ⟨h1, h2⟩ := hex.choose_spec; by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ (hex.choose + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      linarith
    · have : (1 / 2 : ℝ) ^ hex.choose ≤ (1 / 2 : ℝ) ^ (n + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      linarith
  rw [hm]

private lemma norm_stairPt_le (n : ℕ) : ‖stairPt n‖ ≤ 2 * (1 / 2 : ℝ) ^ (n / 2 + 1) := by
  have hcoord : ∀ x y r : ℝ, 0 ≤ x → 0 ≤ y → x ≤ r → y ≤ r → ‖mkPlane x y‖ ≤ 2 * r := by
    intro x y r hx hy hxr hyr
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, mkPlane_zero, mkPlane_one, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg hx, abs_of_nonneg hy]
    exact Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [show stairPt 0 = mkPlane 0 0 by simp [stairPt]]
    exact (hcoord 0 0 (1 / 2) le_rfl le_rfl (by norm_num) (by norm_num)).trans (by norm_num)
  rcases eq_or_ne n 1 with rfl | hn1
  · rw [show stairPt 1 = mkPlane 0 (1 / 4) by simp [stairPt, stairHalf]; norm_num]
    have h1 := hcoord 0 (1 / 4) (1 / 2) le_rfl (by norm_num) (by norm_num) (by norm_num)
    norm_num at h1 ⊢
    exact h1
  by_cases hmod : n % 2 = 0
  · simp only [stairPt, hn0, hn1, hmod, ↓reduceIte]
    have hp : stairHalf (n / 2 - 1) = (1 / 2 : ℝ) ^ (n / 2 + 1) := by
      dsimp [stairHalf]; congr 1; omega
    exact hcoord _ _ _ (stairHalf_pos _).le (stairHalf_pos _).le
      ((stairHalf_le (by omega : n / 2 - 1 ≤ n / 2)).trans hp.le) hp.le
  · simp only [stairPt, hn0, hn1, hmod, ↓reduceIte]
    have hp : stairHalf (n / 2) ≤ (1 / 2 : ℝ) ^ (n / 2 + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    exact hcoord _ _ _ (stairHalf_pos _).le (stairHalf_pos _).le hp hp

private lemma continuousOn_stairCurve_Icc : ContinuousOn stairCurve (Set.Icc 0 1) := by
  intro t₀ ht0; rw [Metric.continuousWithinAt_iff]; intro ε hε
  have hmk0 : mkPlane 0 0 = 0 := by ext i; fin_cases i <;> simp
  rcases eq_or_ne t₀ 0 with rfl | ht0_ne0
  · obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < ε / 4)
      (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨(1 / 2 : ℝ) ^ (2 * K + 2), by positivity, fun t ht hdist ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1] at hdist
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simpa using hε
    · have ht1 : t < 1 := lt_of_lt_of_le hdist (pow_le_one₀ (by norm_num) (by norm_num))
      obtain ⟨n, hlo, hhi⟩ := stairCurve_piece_exists ht_pos ht1
      have hn_ge : 2 * K + 2 ≤ n := by
        by_contra hlt
        have := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) ≤ 1) (by omega : n + 1 ≤ 2 * K + 2)
        linarith
      have hcurve0 : stairCurve 0 = 0 := by simp [stairCurve, hmk0]
      rw [hcurve0, stairCurve_of_interval hlo hhi, dist_eq_norm, sub_zero]
      dsimp only [stairAff]
      set s := (t - (1 / 2 : ℝ) ^ (n + 1)) / ((1 / 2 : ℝ) ^ n - (1 / 2 : ℝ) ^ (n + 1))
      have hden : 0 < (1 / 2 : ℝ) ^ n - (1 / 2 : ℝ) ^ (n + 1) := by
        linarith [pow_lt_pow_right_of_lt_one₀ (by norm_num : (0 : ℝ) < 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1) (Nat.lt_succ_self n)]
      have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr hlo) hden.le
      have hs1 : s ≤ 1 := (div_le_one hden).mpr (by linarith)
      have hn0 : n ≠ 0 := by omega
      simp only [hn0, ↓reduceIte]
      have htri : ‖(1 - s) • stairPt n + s • stairPt (n - 1)‖ ≤
          (1 - s) * ‖stairPt n‖ + s * ‖stairPt (n - 1)‖ := (norm_add_le _ _).trans (by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr hs1), abs_of_nonneg hs0])
      have h1 : ‖stairPt n‖ < ε / 2 := lt_of_le_of_lt ((norm_stairPt_le n).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num)
          (by omega : K ≤ n / 2 + 1)) zero_le_two)) (by linarith)
      have h2 : ‖stairPt (n - 1)‖ < ε / 2 := lt_of_le_of_lt ((norm_stairPt_le (n - 1)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num)
          (by omega : K ≤ (n - 1) / 2 + 1)) zero_le_two)) (by linarith)
      nlinarith
  rcases eq_or_ne t₀ 1 with rfl | ht0_ne1
  · obtain ⟨δ, hδ, hδ_sub⟩ := Metric.continuousAt_iff.mp (continuous_stairAff 0).continuousAt ε hε
    refine ⟨min δ (1 / 2), lt_min hδ (by norm_num), fun t ht hdist ↦ ?_⟩
    have ht_gt : 1 / 2 < t := by
      rw [Real.dist_eq, abs_lt] at hdist; linarith [(min_le_right δ (1 / 2))]
    have hval1 : stairCurve 1 = stairAff 0 1 := by
      have : stairCurve 1 = mkPlane 1 0 := by simp [stairCurve]
      rw [this]; dsimp [stairAff]; norm_num [stairPt]
    rcases eq_or_lt_of_le ht.2 with rfl | ht_lt1
    · simpa using hε
    · rw [stairCurve_of_interval (n := 0) (by norm_num; exact ht_gt.le) (by simpa using ht_lt1),
        hval1]
      exact hδ_sub (lt_of_lt_of_le hdist (min_le_left _ _))
  · have ht_pos : 0 < t₀ := lt_of_le_of_ne ht0.1 ht0_ne0.symm
    have ht_lt1 : t₀ < 1 := lt_of_le_of_ne ht0.2 ht0_ne1
    obtain ⟨m, hmlo, hmhi⟩ := stairCurve_piece_exists ht_pos ht_lt1
    have hval_m : stairAff m ((1 / 2 : ℝ) ^ (m + 1)) = stairPt m := by
      dsimp [stairAff]; simp
    have hval_succ : stairAff (m + 1) ((1 / 2 : ℝ) ^ (m + 1)) = stairPt m := by
      dsimp [stairAff]
      have hden : (1 / 2 : ℝ) ^ (m + 1) - (1 / 2 : ℝ) ^ (m + 1 + 1) ≠ 0 := by
        have := pow_lt_pow_right_of_lt_one₀ (by norm_num : (0 : ℝ) < 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1) (Nat.lt_add_one (m + 1))
        linarith
      rw [div_self hden, sub_self, zero_smul, zero_add, one_smul]
    rcases eq_or_lt_of_le hmlo with hm_eq | hm_lt
    · obtain ⟨δ₁, hδ1, hsub1⟩ :=
        Metric.continuousAt_iff.mp (continuous_stairAff m).continuousAt ε hε
      obtain ⟨δ₂, hδ2, hsub2⟩ := Metric.continuousAt_iff.mp
        (continuous_stairAff (m + 1)).continuousAt ε hε
      let g1 : ℝ := (1 / 2 : ℝ) ^ m - t₀
      let g2 : ℝ := t₀ - (1 / 2 : ℝ) ^ (m + 2)
      have hg1 : 0 < g1 := sub_pos.mpr hmhi
      have hg2 : 0 < g2 := sub_pos.mpr (hm_eq ▸ pow_lt_pow_right_of_lt_one₀
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) (Nat.lt_succ_self (m + 1)))
      refine ⟨min (min δ₁ δ₂) (min g1 g2), lt_min (lt_min hδ1 hδ2) (lt_min hg1 hg2),
        fun t _ hdist ↦ ?_⟩
      rw [stairCurve_of_interval hmlo hmhi, ← hm_eq, hval_m]
      rcases le_or_gt t₀ t with hle | hlt
      · have hhi' : t < (1 / 2 : ℝ) ^ m := by
          rw [Real.dist_eq, abs_lt] at hdist
          linarith [(min_le_right (min δ₁ δ₂) (min g1 g2)).trans (min_le_left g1 g2)]
        rw [stairCurve_of_interval (hm_eq ▸ hle) hhi', ← hval_m, hm_eq]
        exact hsub1 (lt_of_lt_of_le hdist ((min_le_left _ _).trans (min_le_left _ _)))
      · have hlo' : (1 / 2 : ℝ) ^ (m + 2) ≤ t := by
          rw [Real.dist_eq, abs_lt] at hdist
          linarith [(min_le_right (min δ₁ δ₂) (min g1 g2)).trans (min_le_right g1 g2)]
        rw [stairCurve_of_interval hlo' (hm_eq ▸ hlt), ← hval_succ, hm_eq]
        exact hsub2 (lt_of_lt_of_le hdist ((min_le_left _ _).trans (min_le_right _ _)))
    · obtain ⟨δ, hδ, hsub⟩ := Metric.continuousAt_iff.mp (continuous_stairAff m).continuousAt ε hε
      let g : ℝ := min (t₀ - (1 / 2 : ℝ) ^ (m + 1)) ((1 / 2 : ℝ) ^ m - t₀)
      have hg : 0 < g := lt_min (sub_pos.mpr hm_lt) (sub_pos.mpr hmhi)
      refine ⟨min δ g, lt_min hδ hg, fun t _ hdist ↦ ?_⟩
      have hlo' : (1 / 2 : ℝ) ^ (m + 1) ≤ t := by
        rw [Real.dist_eq, abs_lt] at hdist
        linarith [(min_le_right δ g).trans (min_le_left _ _)]
      have hhi' : t < (1 / 2 : ℝ) ^ m := by
        rw [Real.dist_eq, abs_lt] at hdist
        linarith [(min_le_right δ g).trans (min_le_right _ _)]
      rw [stairCurve_of_interval hlo' hhi', stairCurve_of_interval hmlo hmhi]
      exact hsub (lt_of_lt_of_le hdist (min_le_left _ _))

/-- **Erratum counterexample for `Lemma \ref{commutes}` without injectivity of `ι`
(`DTLR2.tex:644–656`, `arXiv:2611.12499`)**: if `ι` is not required to be injective on
`Φ₁.branches`, two distinct branches can share the same image ball (`ι bₙ = C_ball`), causing
`f(0) = (0, 0)` to remain outside `C_ball` while the descending balls `Θ₀` all map into `C_ball`. -/
theorem erratum_commutes_noninj :
    ∃ (W : Type) (R : W → W → Prop) (_ : IsPreorder W R) (lim : (ℕ → W) → W) (g : W → W)
      (f : Plane → Plane) (Θ₀ Θ₁ : OpenBallTree) (Φ₁ : SegmentTree)
      (f_ : OpenBall → AxisSegment) (ι : AxisSegment → OpenBall) (ω : OpenBall → W)
      (x : Plane) (hx : x ∈ Θ₀.root.toSet),
      HasLimitMap R lim ∧
      (∀ u v, R u v → R (g u) (g v)) ∧
      (∀ w : ℕ → W, IsRMonotoneSeq R w → g (lim w) = lim (fun n ↦ g (w n))) ∧
      IsTreeMap f Θ₀ Φ₁ f_ ∧
      IsEmbedded Φ₁ Θ₁ ι ∧
      IsBallTreeCont R Θ₀ ω ∧
      IsBallTreeCont R Θ₁ ω ∧
      (∀ B ∈ Θ₀.balls, g (ω B) = ω (ι (f_ B))) ∧
      ¬ (∃ hfx : f x ∈ Θ₁.root.toSet,
          g (dotOmega lim Θ₀ ω ⟨x, hx⟩) = dotOmega lim Θ₁ ω ⟨f x, hfx⟩) := by
  classical
  let R : Bool → Bool → Prop := fun a b ↦ a = false ∨ b = true
  have instR : IsPreorder Bool R :=
    { refl := fun a ↦ by cases a <;> simp [R]
      trans := fun a b c h1 h2 ↦ by cases a <;> cases b <;> cases c <;> simp_all [R] }
  let lim : (ℕ → Bool) → Bool := fun w ↦ if ∃ n, w n = true then true else false
  have hlim : HasLimitMap R lim := by
    intro w hw
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [lim]; split_ifs with h
      · exact h
      · exact ⟨0, Bool.eq_false_iff.mpr fun h0 ↦ h ⟨0, h0⟩⟩
    · intro n; dsimp only [lim]; by_cases h : w n = true
      · have hex : ∃ m, w m = true := ⟨n, h⟩
        simp [R, hex]
      · rw [Bool.eq_false_iff.mpr h]; exact Or.inl rfl
    · dsimp only [lim]; split_ifs with h
      · obtain ⟨k, hk⟩ := h
        have hge : ∀ n ≥ k, w n = true := by
          intro n hn
          induction hn with
          | refl => exact hk
          | @step m _ ih => rcases hw m with hm | hm <;> simp_all
        exact ⟨k, fun n hn ↦ Or.inr (hge n hn)⟩
      · exact ⟨0, fun _ _ ↦ Or.inl rfl⟩
  let D (n : ℕ) : OpenBall := ⟨mkPlane 0 0, (1 / 2 : ℝ) ^ n, by positivity⟩
  have hD_inj : Function.Injective D := fun m n h ↦ by
    have hr := congrArg OpenBall.radius h
    dsimp only [D] at hr
    exact (pow_right_injective₀ (by norm_num) (by norm_num : (1 / 2 : ℝ) ≠ 1)) hr
  have hD_sub : ∀ {m n}, n ≤ m → (D m).toSet ⊆ (D n).toSet := fun hnm z hz ↦ by
    rw [OpenBall.mem_toSet] at hz ⊢
    exact hz.trans_le (pow_le_pow_of_le_one (by norm_num) (by norm_num) hnm)
  let Θ₀ : OpenBallTree :=
    { balls := Set.range D
      root := D 0
      root_mem := ⟨0, rfl⟩
      subset_root := by rintro _ ⟨n, rfl⟩; exact hD_sub (Nat.zero_le n)
      disjoint_frontier := by
        rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ ⟨z, hzm, hzn⟩
        rw [OpenBall.frontier_toSet, Metric.mem_sphere] at hzm hzn
        exact congrArg D ((pow_right_injective₀ (by norm_num) (by norm_num : (1 / 2 : ℝ) ≠ 1))
          (hzm.symm.trans hzn))
      finite_diam_ge := fun ε hε ↦ by
        obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 2 : ℝ) < 1)
        refine ((Finset.range N).image D).finite_toSet.subset ?_
        rintro _ ⟨⟨n, rfl⟩, hdiam⟩
        rw [Finset.mem_coe, Finset.mem_image]
        refine ⟨n, Finset.mem_range.mpr ?_, rfl⟩
        by_contra hge
        have : (D n).diam < ε := by
          rw [OpenBall.diam_def]; dsimp only [D]
          have := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
            (by norm_num : (1 / 2 : ℝ) ≤ 1) (not_lt.mp hge)
          linarith
        linarith }
  let B_root : OpenBall := ⟨mkPlane 0 0, 3, by norm_num⟩
  let C_ball : OpenBall := ⟨mkPlane 0 1, 1, one_pos⟩
  have hC_sub_B : C_ball.toSet ⊆ B_root.toSet := fun z hz ↦ by
    rw [OpenBall.mem_toSet] at hz ⊢
    have htri := dist_triangle z (mkPlane 0 1) (mkPlane 0 0)
    have h01 : dist (mkPlane 0 1) (mkPlane 0 0) = 1 := by
      rw [dist_eq_norm]; simp [EuclideanSpace.norm_eq]
    dsimp only [B_root, C_ball] at *; linarith
  let Θ₁ : OpenBallTree :=
    { balls := {B_root, C_ball}
      root := B_root
      root_mem := Or.inl rfl
      subset_root := by
        rintro B (rfl | rfl)
        · exact Set.Subset.rfl
        · exact hC_sub_B
      disjoint_frontier := by
        rintro B₁ (rfl | rfl) B₂ (rfl | rfl) ⟨z, hz1, hz2⟩
        · rfl
        · exfalso; rw [OpenBall.frontier_toSet, Metric.mem_sphere] at hz1 hz2
          have := dist_triangle z (mkPlane 0 1) (mkPlane 0 0)
          have h01 : dist (mkPlane 0 1) (mkPlane 0 0) = 1 := by
            rw [dist_eq_norm]; simp [EuclideanSpace.norm_eq]
          dsimp only [B_root, C_ball] at *; linarith
        · exfalso; rw [OpenBall.frontier_toSet, Metric.mem_sphere] at hz1 hz2
          have := dist_triangle z (mkPlane 0 1) (mkPlane 0 0)
          have h01 : dist (mkPlane 0 1) (mkPlane 0 0) = 1 := by
            rw [dist_eq_norm]; simp [EuclideanSpace.norm_eq]
          dsimp only [B_root, C_ball] at *; linarith
        · rfl
      finite_diam_ge := fun _ _ ↦
        ((Set.finite_singleton C_ball).insert B_root).subset (Set.sep_subset _ _) }
  let Φ₁ : SegmentTree :=
    { branches := Set.range stairSeg
      root := stairSeg 0
      root_mem := ⟨0, rfl⟩
      seg1 := by
        rintro _ ⟨i, rfl⟩ hne
        have hi0 : i ≠ 0 := fun h ↦ hne (congrArg stairSeg h)
        rcases eq_or_ne i 1 with rfl | hi1
        · rw [Set.disjoint_left]; intro p hp0 hp1
          have hmem : p ∈ (stairSeg 1).toSet ∩ (stairSeg 0).toSet :=
            ⟨hp1, (stairSeg 0).endpoints_subset_toSet hp0⟩
          rw [(stairSeg_inter_succ 0).1, Set.mem_singleton_iff] at hmem
          exact (stairSeg_inter_succ 0).2.2 (hmem ▸ hp0)
        · exact (stairSeg_disjoint_of_add_two_le (j := 0) (n := i) (by omega)).mono_left
            (stairSeg 0).endpoints_subset_toSet
      seg2 := by
        rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne ⟨p, hpi, hpj⟩
        have hlt : i + 1 = j ∨ j + 1 = i := by
          by_contra hnot
          rcases lt_or_gt_of_ne (fun h ↦ hne (congrArg stairSeg h)) with h | h
          · exact Set.disjoint_left.mp (stairSeg_disjoint_of_add_two_le (by omega)) hpi hpj
          · exact Set.disjoint_left.mp (stairSeg_disjoint_of_add_two_le (by omega)) hpj hpi
        rcases hlt with rfl | rfl
        · refine ⟨stairPt i, (Set.inter_comm _ _).trans (stairSeg_inter_succ i).1,
            Or.inr ⟨(stairSeg_inter_succ i).2.1, (stairSeg_inter_succ i).2.2⟩⟩
        · refine ⟨stairPt j, (stairSeg_inter_succ j).1,
            Or.inl ⟨(stairSeg_inter_succ j).2.1, (stairSeg_inter_succ j).2.2⟩⟩
      seg3 := by
        rintro _ ⟨i, rfl⟩ hne
        rcases eq_or_ne i 0 with rfl | hi0; · exact absurd rfl hne
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0
        refine ⟨(stairPt k, stairSeg k),
          ⟨(stairSeg_inter_succ k).2.1, ⟨k, rfl⟩,
            fun h ↦ absurd (stairSeg_inj h) (by omega),
            (by have h := Set.mem_singleton (stairPt k); rw [← (stairSeg_inter_succ k).1] at h
                exact h.2)⟩, ?_⟩
        rintro ⟨p', bpar⟩ ⟨hp'_end, ⟨j, rfl⟩, hne_par, hpb⟩
        have hj : j = k := by
          by_contra hne_j
          rcases lt_or_gt_of_ne hne_j with hlt | hlt
          · exact Set.disjoint_left.mp (stairSeg_disjoint_of_add_two_le (by omega)) hpb
              ((stairSeg (k + 1)).endpoints_subset_toSet hp'_end)
          · rcases eq_or_ne j (k + 1) with rfl | hj1
            · exact hne_par rfl
            · rcases eq_or_ne j (k + 2) with rfl | hj2
              · have hmem : p' ∈ (stairSeg (k + 2)).toSet ∩ (stairSeg (k + 1)).toSet :=
                  ⟨hpb, (stairSeg (k + 1)).endpoints_subset_toSet hp'_end⟩
                rw [(stairSeg_inter_succ (k + 1)).1, Set.mem_singleton_iff] at hmem
                exact (stairSeg_inter_succ (k + 1)).2.2 (hmem ▸ hp'_end)
              · exact Set.disjoint_left.mp (stairSeg_disjoint_of_add_two_le (by omega))
                  ((stairSeg (k + 1)).endpoints_subset_toSet hp'_end) hpb
        rw [hj] at hpb ⊢
        have hmem : p' ∈ (stairSeg (k + 1)).toSet ∩ (stairSeg k).toSet :=
          ⟨(stairSeg (k + 1)).endpoints_subset_toSet hp'_end, hpb⟩
        rw [(stairSeg_inter_succ k).1, Set.mem_singleton_iff] at hmem
        exact Prod.ext hmem rfl
      seg4 := by
        rintro ⟨seq, hmem, hrel⟩
        choose idx hidx using hmem
        have hdec : ∀ n, idx n = idx (n + 1) + 1 := by
          intro n
          obtain ⟨hne, p, hp1, hp2⟩ := hrel n
          have hp_mem : p ∈ (stairSeg (idx n)).toSet ∩ (stairSeg (idx (n + 1))).toSet :=
            ⟨hidx n ▸ (seq n).endpoints_subset_toSet hp1, hidx (n + 1) ▸ hp2⟩
          by_contra hnot
          have h1 : idx n ≠ idx (n + 1) := fun heq ↦ hne ((hidx n).symm.trans (heq ▸ hidx (n + 1)))
          rcases lt_or_gt_of_ne h1 with hlt | hlt
          · rcases eq_or_ne (idx (n + 1)) (idx n + 1) with heq | h2
            · rw [heq, Set.inter_comm, (stairSeg_inter_succ (idx n)).1, Set.mem_singleton_iff]
                at hp_mem
              exact (stairSeg_inter_succ (idx n)).2.2 (hp_mem ▸ hidx n ▸ hp1)
            · exact Set.disjoint_left.mp
                (stairSeg_disjoint_of_add_two_le (by omega)) hp_mem.1 hp_mem.2
          · exact Set.disjoint_left.mp
              (stairSeg_disjoint_of_add_two_le (by omega)) hp_mem.2 hp_mem.1
        have hbound : ∀ n, idx n + n = idx 0 := by
          intro n; induction n with
          | zero => rfl
          | succ n ih => have := hdec n; omega
        have := hbound (idx 0 + 1); omega }
  let f (p : Plane) : Plane := stairCurve (dist p (mkPlane 0 0))
  let f_ (B : OpenBall) : AxisSegment :=
    if h : ∃ n, D n = B then stairSeg h.choose else stairSeg 0
  have hf_D : ∀ n, f_ (D n) = stairSeg n := fun n ↦ by
    dsimp only [f_]
    split_ifs with h
    · exact congrArg stairSeg (hD_inj h.choose_spec)
    · exact absurd ⟨n, rfl⟩ h
  let ι (b : AxisSegment) : OpenBall := if b = stairSeg 0 then B_root else C_ball
  let ω (B : OpenBall) : Bool := if B = D 0 ∨ B = B_root then false else true
  have hω_D0 : ω (D 0) = false := by simp [ω]
  have hω_Dn : ∀ n, ω (D (n + 1)) = true := fun n ↦ by
    have h1 : D (n + 1) ≠ D 0 := fun h ↦ absurd (hD_inj h) (by omega)
    have h2 : D (n + 1) ≠ B_root := fun h ↦ by
      have hr := congrArg OpenBall.radius h
      dsimp only [D, B_root] at hr
      have := pow_le_one₀ (n := n + 1) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) ≤ 1)
      linarith
    simp [ω, h1, h2]
  have hω_Broot : ω B_root = false := by simp [ω]
  have hω_Cball : ω C_ball = true := by
    have h1 : C_ball ≠ D 0 := fun h ↦ by
      have hc := congrArg OpenBall.center h; have hc1 := congrArg (fun p : Plane ↦ p 1) hc
      simp [C_ball, D] at hc1
    have h2 : C_ball ≠ B_root := fun h ↦ by
      have hc := congrArg OpenBall.center h; have hc1 := congrArg (fun p : Plane ↦ p 1) hc
      simp [C_ball, B_root] at hc1
    simp [ω, h1, h2]
  have hattach_iff : ∀ i j, Φ₁.AttachRelStar (stairSeg i) (stairSeg j) ↔ j ≤ i := by
    intro i j; constructor
    · intro hrel
      suffices hmain : ∀ b₁ b₂, Φ₁.AttachRelStar b₁ b₂ →
          ∀ i' j', b₁ = stairSeg i' → b₂ = stairSeg j' → j' ≤ i' from
        hmain _ _ hrel i j rfl rfl
      intro b₁ b₂ hrel'
      induction hrel' with
      | refl => intro i' j' h1 h2; rw [stairSeg_inj (h1.symm.trans h2)]
      | tail _ hstep ih =>
        intro i' j' h1 h2
        obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, hne, p, hp1, hp2⟩ := hstep
        have hp1' : p ∈ (stairSeg a).endpoints := ha ▸ hp1
        have hp2' : p ∈ (stairSeg b).toSet := hb ▸ hp2
        have hp_mem : p ∈ (stairSeg a).toSet ∩ (stairSeg b).toSet :=
          ⟨(stairSeg a).endpoints_subset_toSet hp1', hp2'⟩
        have hab : a = b + 1 := by
          by_contra hnot
          have hne_ab : a ≠ b := fun h ↦ hne (ha.symm.trans ((congrArg stairSeg h).trans hb))
          rcases lt_or_gt_of_ne hne_ab with hlt | hlt
          · rcases eq_or_ne b (a + 1) with rfl | h2'
            · rw [Set.inter_comm, (stairSeg_inter_succ a).1, Set.mem_singleton_iff] at hp_mem
              exact (stairSeg_inter_succ a).2.2 (hp_mem ▸ hp1')
            · exact Set.disjoint_left.mp
                (stairSeg_disjoint_of_add_two_le (j := a) (n := b) (by omega)) hp_mem.1 hp_mem.2
          · exact Set.disjoint_left.mp
              (stairSeg_disjoint_of_add_two_le (j := b) (n := a) (by omega)) hp_mem.2 hp_mem.1
        have hbi : b = j' := stairSeg_inj (hb.trans h2)
        have hia : a ≤ i' := ih i' a h1 ha.symm
        omega
    · intro hji
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hji
      clear hji
      induction k with
      | zero => exact Relation.ReflTransGen.refl
      | succ k ih =>
        refine Relation.ReflTransGen.head ⟨⟨j + k + 1, rfl⟩, ⟨j + k, rfl⟩, ?_⟩ ih
        refine ⟨fun h ↦ absurd (stairSeg_inj h) (by omega), stairPt (j + k),
          (stairSeg_inter_succ (j + k)).2.1, ?_⟩
        exact ((stairSeg_inter_succ (j + k)).1 ▸ Set.mem_singleton (stairPt (j + k))).2
  have hcurve_mem : ∀ n {t : ℝ}, (1 / 2 : ℝ) ^ (n + 1) ≤ t → t < (1 / 2 : ℝ) ^ n →
      stairCurve t ∈ (stairSeg n).toSet ∧
      (0 < n → stairCurve t ≠ stairPt (n - 1)) := by
    intro n t hlo hhi
    rw [stairCurve_of_interval hlo hhi]; dsimp only [stairAff]
    have hden : 0 < (1 / 2 : ℝ) ^ n - (1 / 2 : ℝ) ^ (n + 1) := by
      linarith [pow_lt_pow_right_of_lt_one₀ (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1) (Nat.lt_succ_self n)]
    set s := (t - (1 / 2 : ℝ) ^ (n + 1)) / ((1 / 2 : ℝ) ^ n - (1 / 2 : ℝ) ^ (n + 1))
    have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr hlo) hden.le
    have hs1 : s < 1 := (div_lt_one hden).mpr (by linarith)
    have hpn : stairPt n ∈ (stairSeg n).toSet := by
      have : stairPt n ∈ (stairSeg (n + 1)).toSet ∩ (stairSeg n).toSet :=
        (stairSeg_inter_succ n).1 ▸ Set.mem_singleton _
      exact this.2
    have hqhi : (if n = 0 then mkPlane 1 0 else stairPt (n - 1)) ∈ (stairSeg n).toSet := by
      split_ifs with h0
      · subst h0; rw [(stairSeg 0).mem_toSet_of_horiz (by simp [stairSeg])]
        simp [stairSeg]
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
        have : stairPt k ∈ (stairSeg (k + 1)).toSet ∩ (stairSeg k).toSet :=
          (stairSeg_inter_succ k).1 ▸ Set.mem_singleton _
        exact this.1
    have hconv : (1 - s) • stairPt n + s • (if n = 0 then mkPlane 1 0 else stairPt (n - 1)) ∈
        (stairSeg n).toSet := by
      have := (stairSeg n).convex_toSet hpn hqhi (sub_nonneg.mpr hs1.le) hs0 (by ring)
      simpa [smul_eq_mul] using this
    refine ⟨hconv, fun hn heq ↦ ?_⟩
    have hn0 : n ≠ 0 := Nat.ne_of_gt hn
    simp only [hn0, ↓reduceIte] at heq
    have hsub : (1 - s) • (stairPt n - stairPt (n - 1)) = 0 := by
      have : (1 - s) • stairPt n + s • stairPt (n - 1) - stairPt (n - 1) =
          (1 - s) • (stairPt n - stairPt (n - 1)) := by module
      rw [← this, heq, sub_self]
    rcases smul_eq_zero.mp hsub with hs_zero | hpt_eq
    · linarith
    · have hne : stairPt n ≠ stairPt (n - 1) := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
        intro heq'
        have : stairPt k ∈ (stairSeg (k + 1)).toSet ∩ (stairSeg k).toSet :=
          (stairSeg_inter_succ k).1 ▸ Set.mem_singleton _
        exact (stairSeg_inter_succ (k + 1)).2.2 (heq' ▸ (stairSeg_inter_succ k).2.1)
      exact hne (sub_eq_zero.mp hpt_eq)
  have htree_map : IsTreeMap f Θ₀ Φ₁ f_ := by
    refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · refine continuousOn_stairCurve_Icc.comp ?_ (fun p hp ↦ ⟨dist_nonneg, ?_⟩)
      · exact (continuous_id.dist continuous_const).continuousOn
      · change p ∈ (D 0).toSet at hp; rw [OpenBall.mem_toSet] at hp
        simpa [D] using hp.le
    · rintro _ ⟨n, rfl⟩; rw [hf_D n]; exact ⟨n, rfl⟩
    · rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ heq
      rw [hf_D m, hf_D n] at heq; rw [stairSeg_inj heq]
    · rintro _ ⟨n, rfl⟩; exact ⟨D n, ⟨n, rfl⟩, hf_D n⟩
    · rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
      rw [hf_D m, hf_D n, hattach_iff n m]; constructor
      · intro hsub
        by_contra hnot; have hlt : n < m := Nat.lt_of_not_le hnot
        have hrad := OpenBall.radius_le_of_subset hsub
        dsimp only [D] at hrad
        have : (1 / 2 : ℝ) ^ m < (1 / 2 : ℝ) ^ n :=
          pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) hlt
        linarith
      · exact hD_sub
    · intro p hp
      have hp0 : p ∈ (D 0).toSet := hp.1
      have hp_ne : p ≠ mkPlane 0 0 := by
        rintro rfl
        have hinf : ({B ∈ Θ₀.balls | mkPlane 0 0 ∈ B.toSet}).Infinite :=
          (Set.infinite_range_of_injective hD_inj).mono (by
            rintro _ ⟨n, rfl⟩; exact ⟨⟨n, rfl⟩, (D n).center_mem_toSet⟩)
        exact hinf hp.2
      have hd_pos : 0 < dist p (mkPlane 0 0) := dist_pos.mpr hp_ne
      have hd_lt1 : dist p (mkPlane 0 0) < 1 := by
        rw [OpenBall.mem_toSet] at hp0; simpa [D] using hp0
      obtain ⟨n, hlo, hhi⟩ := stairCurve_piece_exists hd_pos hd_lt1
      exact Φ₁.mem_im_iff.mpr ⟨stairSeg n, ⟨n, rfl⟩, (hcurve_mem n hlo hhi).1⟩
    · intro p hp
      have hp0 : p ∈ (D 0).toSet := hp.1
      have hp_ne : p ≠ mkPlane 0 0 := by
        rintro rfl
        have hinf : ({B ∈ Θ₀.balls | mkPlane 0 0 ∈ B.toSet}).Infinite :=
          (Set.infinite_range_of_injective hD_inj).mono (by
            rintro _ ⟨n, rfl⟩; exact ⟨⟨n, rfl⟩, (D n).center_mem_toSet⟩)
        exact hinf hp.2
      have hd_pos : 0 < dist p (mkPlane 0 0) := dist_pos.mpr hp_ne
      have hd_lt1 : dist p (mkPlane 0 0) < 1 := by
        rw [OpenBall.mem_toSet] at hp0; simpa [D] using hp0
      obtain ⟨n, hlo, hhi⟩ := stairCurve_piece_exists hd_pos hd_lt1
      have hmin_eq : Θ₀.minBall p hp = D n := by
        refine Θ₀.minBall_eq_of_subset_and_mem hp ⟨⟨n, rfl⟩, ?_⟩ ?_
        · rw [OpenBall.mem_toSet]; exact hhi
        · rintro _ ⟨⟨k, rfl⟩, hpk⟩
          rw [OpenBall.mem_toSet] at hpk
          have hkn : k ≤ n := by
            by_contra hnot
            have : (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ (n + 1) :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
            dsimp only [D] at hpk; linarith
          exact hD_sub hkn
      rw [hmin_eq, hf_D n]
      obtain ⟨hmem_sn, hne_prev⟩ := hcurve_mem n hlo hhi
      refine Φ₁.branchAt_eq_of_spec (Φ₁.mem_im_iff.mpr ⟨stairSeg n, ⟨n, rfl⟩, hmem_sn⟩)
        ⟨n, rfl⟩ hmem_sn ?_
      rintro _ ⟨j, rfl⟩ hfx_j hne_b
      have hne_jn : j ≠ n := fun h ↦ hne_b (congrArg stairSeg h)
      rcases lt_or_gt_of_ne hne_jn with hlt | hlt
      · by_cases hj1 : n = j + 1
        · subst hj1
          have hmem : f p ∈ (stairSeg (j + 1)).toSet ∩ (stairSeg j).toSet := ⟨hmem_sn, hfx_j⟩
          rw [(stairSeg_inter_succ j).1, Set.mem_singleton_iff] at hmem
          exact False.elim (hne_prev (Nat.zero_lt_succ j) (by simpa using hmem))
        · exact False.elim (Set.disjoint_left.mp
            (stairSeg_disjoint_of_add_two_le (j := j) (n := n) (by omega)) hfx_j hmem_sn)
      · by_cases hn1 : j = n + 1
        · subst hn1
          exact ⟨hne_b, stairPt n, (stairSeg_inter_succ n).2.1,
            ((stairSeg_inter_succ n).1 ▸ Set.mem_singleton (stairPt n)).2⟩
        · exact False.elim (Set.disjoint_left.mp
            (stairSeg_disjoint_of_add_two_le (j := n) (n := j) (by omega)) hmem_sn hfx_j)
  have hseg_C : ∀ n, 1 ≤ n → ∀ p ∈ (stairSeg n).toSet, p ≠ mkPlane 0 0 → p ∈ C_ball.toSet := by
    intro n hn p hp hp0
    rw [OpenBall.mem_toSet]; change dist p (mkPlane 0 1) < 1
    rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have hsub0 : (p - mkPlane 0 1) 0 = p 0 := by simp
    have hsub1 : (p - mkPlane 0 1) 1 = p 1 - 1 := by simp
    rw [hsub0, hsub1, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    have hlt1 : p 0 ^ 2 + (p 1 - 1) ^ 2 < 1 := by
      rcases eq_or_ne n 1 with rfl | hn1
      · rw [(stairSeg 1).mem_toSet_of_vert (by simp [stairSeg])] at hp
        have hf : (stairSeg 1).fixed = 0 := by simp [stairSeg]
        have hl : (stairSeg 1).lo = 0 := by simp [stairSeg]
        have hh : (stairSeg 1).hi = 1 / 2 := by simp [stairSeg]
        rw [hf, hl, hh] at hp
        have hp1_pos : 0 < p 1 := lt_of_le_of_ne hp.2.1 fun h ↦ hp0 (PiLp.ext fun i ↦
          match i with | 0 => hp.1 | 1 => h.symm)
        nlinarith
      rcases eq_or_ne n 2 with rfl | hn2
      · rw [(stairSeg 2).mem_toSet_of_horiz (by simp [stairSeg])] at hp
        have hf : (stairSeg 2).fixed = 1 / 4 := by simp [stairSeg, stairHalf]; norm_num
        have hl : (stairSeg 2).lo = 0 := by simp [stairSeg]
        have hh : (stairSeg 2).hi = 1 / 4 := by simp [stairSeg, stairHalf]; norm_num
        rw [hf, hl, hh] at hp; nlinarith
      · have hn3 : 3 ≤ n := by omega
        obtain ⟨hx_pos, hy_pos, _, _⟩ := stairSeg_coords_ge3 hn3 hp
        by_cases hmod : n % 2 = 1
        · have hv : (stairSeg n).isHoriz = false :=
            Bool.eq_false_iff.mpr fun h ↦ by have := (stairSeg_isHoriz_iff n).mp h; omega
          rw [(stairSeg n).mem_toSet_of_vert hv] at hp
          have hne : n ≠ 0 ∧ n ≠ 1 ∧ n ≠ 2 := by omega
          have hfx : (stairSeg n).fixed = stairHalf (n / 2) := by
            simp [stairSeg, hne.1, hne.2.1, hne.2.2, hmod]
          have hlo : (stairSeg n).lo = stairHalf (n / 2 + 1) := by
            simp [stairSeg, hne.1, hne.2.1, hne.2.2, hmod]
          have hhi : (stairSeg n).hi = stairHalf (n / 2 - 1) := by
            simp [stairSeg, hne.1, hne.2.1, hne.2.2, hmod]
          rw [hfx, hlo, hhi] at hp
          have hrel1 : p 0 = 2 * stairHalf (n / 2 + 1) := by
            rw [hp.1]; dsimp [stairHalf]; ring
          have h12 : p 0 ≤ 2 * p 1 := by linarith [hp.2.1]
          have hy_le : p 1 ≤ 1 / 4 := hp.2.2.trans (stairHalf_le (Nat.zero_le _)) |>.trans (by
            norm_num [stairHalf])
          nlinarith
        · have hh : (stairSeg n).isHoriz = true := (stairSeg_isHoriz_iff n).mpr (by omega)
          rw [(stairSeg n).mem_toSet_of_horiz hh] at hp
          have hne : n ≠ 0 ∧ n ≠ 1 ∧ n ≠ 2 := by omega
          have hfx : (stairSeg n).fixed = stairHalf (n / 2 - 1) := by
            simp [stairSeg, hne.1, hne.2.1, hne.2.2, hmod]
          have hhi : (stairSeg n).hi = stairHalf (n / 2 - 1) := by
            simp [stairSeg, hne.1, hne.2.1, hne.2.2, hmod]
          rw [hfx, hhi] at hp
          have hxy : p 0 ≤ p 1 := by linarith [hp.1, hp.2.2]
          have hy_le : p 1 ≤ 1 / 4 := hp.1 ▸ (stairHalf_le (Nat.zero_le _)).trans (by
            norm_num [stairHalf])
          nlinarith
    have hlt : Real.sqrt (p 0 ^ 2 + (p 1 - 1) ^ 2) < 1 :=
      (Real.sqrt_lt' one_pos).mpr (by simpa using hlt1)
    simpa using hlt
  have hmk0 : mkPlane 0 0 = 0 := by ext i; fin_cases i <;> simp
  have hseg_B : ∀ n, (stairSeg n).toSet ⊆ B_root.toSet := fun n p hp ↦ by
    rw [OpenBall.mem_toSet]; change dist p (mkPlane 0 0) < 3
    rw [dist_eq_norm, hmk0, sub_zero, EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs]
    refine (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 3)).mpr ?_
    rcases eq_or_ne n 0 with rfl | hn0
    · rw [(stairSeg 0).mem_toSet_of_horiz (by simp [stairSeg])] at hp
      have : (stairSeg 0).fixed = 0 ∧ (stairSeg 0).lo = -1 ∧ (stairSeg 0).hi = 1 := by
        simp [stairSeg]
      nlinarith
    · by_cases hp0 : p = mkPlane 0 0
      · subst hp0; simp
      · have hC := hseg_C n (Nat.pos_of_ne_zero hn0) p hp hp0
        rw [OpenBall.mem_toSet] at hC; exact by
          have := hC_sub_B hC; rw [OpenBall.mem_toSet] at this; dsimp only [B_root] at this
          rw [dist_eq_norm, hmk0, sub_zero, EuclideanSpace.norm_eq, Fin.sum_univ_two,
            Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at this
          exact (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 3)).mp this
  have h0_notin_C : mkPlane 0 0 ∉ C_ball.toSet := by
    rw [OpenBall.mem_toSet]; dsimp only [C_ball]
    rw [dist_eq_norm]; simp [EuclideanSpace.norm_eq]
  have hemb : IsEmbedded Φ₁ Θ₁ ι := by
    refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_, fun b hb B hB hss ↦ ?_⟩
    · obtain ⟨b, ⟨n, rfl⟩, hpb⟩ := Φ₁.mem_im_iff.mp hp
      exact Θ₁.mem_dom_of_finite ((Set.finite_singleton C_ball).insert B_root) (hseg_B n hpb)
    · have hp_dom : p ∈ Θ₁.dom :=
        Θ₁.mem_dom_of_finite ((Set.finite_singleton C_ball).insert B_root) (by
          obtain ⟨b, ⟨n, rfl⟩, hpb⟩ := Φ₁.mem_im_iff.mp hp; exact hseg_B n hpb)
      by_cases hp_b0 : p ∈ (stairSeg 0).toSet
      · have hbr : Φ₁.branchAt p = stairSeg 0 := Φ₁.branchAt_eq_of_spec hp ⟨0, rfl⟩ hp_b0
          (fun b₁ ⟨n, hn⟩ hpb1 hne ↦ by
            have hn0 : n ≠ 0 := fun h ↦ hne (hn ▸ h ▸ rfl)
            rcases eq_or_ne n 1 with rfl | hn1
            · refine ⟨hne, stairPt 0, ?_, ?_⟩
              · rw [← hn]; exact (stairSeg_inter_succ 0).2.1
              · have hmem : p ∈ (stairSeg 1).toSet ∩ (stairSeg 0).toSet := ⟨hn ▸ hpb1, hp_b0⟩
                rw [(stairSeg_inter_succ 0).1, Set.mem_singleton_iff] at hmem
                rw [hmem] at hp_b0; exact hp_b0
            · exact False.elim (Set.disjoint_left.mp
                (stairSeg_disjoint_of_add_two_le (j := 0) (n := n) (by omega))
                hp_b0 (hn ▸ hpb1)))
        rw [hbr]; simp only [ι, ↓reduceIte]
        refine Θ₁.minBall_eq_of_subset_and_mem hp_dom ⟨Or.inl rfl, hseg_B 0 hp_b0⟩ ?_
        rintro B ⟨rfl | rfl, hpB⟩
        · exact Set.Subset.rfl
        · exfalso
          rw [(stairSeg 0).mem_toSet_of_horiz (by simp [stairSeg])] at hp_b0
          have : (stairSeg 0).fixed = 0 := by simp [stairSeg]
          dsimp only [C_ball] at hpB
          rw [OpenBall.mem_toSet, dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two] at hpB
          have h1 : ‖(p - mkPlane 0 1) 1‖ ^ 2 = 1 := by simp [hp_b0.1, this]
          have hle :
              1 ≤ Real.sqrt (‖(p - mkPlane 0 1) 0‖ ^ 2 + ‖(p - mkPlane 0 1) 1‖ ^ 2) :=
            Real.le_sqrt_of_sq_le (by rw [h1]; nlinarith [sq_nonneg ‖(p - mkPlane 0 1) 0‖])
          linarith
      · obtain ⟨b, ⟨n, rfl⟩, hpb⟩ := Φ₁.mem_im_iff.mp hp
        have hn0 : 1 ≤ n := Nat.pos_of_ne_zero fun h ↦ hp_b0 (h ▸ hpb)
        have hp0 : p ≠ mkPlane 0 0 := fun h ↦ hp_b0 (by
          rw [h, (stairSeg 0).mem_toSet_of_horiz (by simp [stairSeg])]
          simp [stairSeg])
        have hp_C := hseg_C n hn0 p hpb hp0
        obtain ⟨k, hk⟩ := Φ₁.branchAt_mem hp
        have hk0 : k ≠ 0 := by
          intro h; apply hp_b0
          have := Φ₁.mem_branchAt hp; rw [← hk, h] at this; exact this
        have hι : ι (Φ₁.branchAt p) = C_ball := by
          have hne0 : Φ₁.branchAt p ≠ stairSeg 0 := fun h' ↦ hk0 (stairSeg_inj (hk.trans h'))
          simp [ι, hne0]
        rw [hι]
        refine Θ₁.minBall_eq_of_subset_and_mem hp_dom ⟨Or.inr rfl, hp_C⟩ ?_
        rintro B ⟨rfl | rfl, _⟩
        · exact hC_sub_B
        · exact Set.Subset.rfl
    · obtain ⟨n, rfl⟩ := hb
      rcases hB with rfl | rfl
      · rcases eq_or_ne n 0 with rfl | hn0
        · exfalso; simp [ι] at hss
        · refine ⟨stairSeg 0, ⟨0, rfl⟩, ?_, (hattach_iff n 0).mpr (Nat.zero_le n)⟩
          simp [ι]
      · exfalso
        by_cases hn : n = 0
        · subst hn; simp only [ι, ↓reduceIte] at hss
          exact absurd (hss.1 (by
            rw [OpenBall.mem_toSet]; dsimp [B_root]; rw [dist_self]; norm_num)) h0_notin_C
        · have hne : stairSeg n ≠ stairSeg 0 := fun h ↦ hn (stairSeg_inj h)
          simp [ι, hne] at hss
  have hω_Θ₀ : IsBallTreeCont R Θ₀ ω := by
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ hsub
    rcases eq_or_ne m 0 with rfl | hm0
    · rw [hω_D0]; exact Or.inl rfl
    · have hn0 : 1 ≤ n := by
        by_contra hlt; have hn : n = 0 := by omega
        subst hn; have hrad := OpenBall.radius_le_of_subset hsub; dsimp [D] at hrad
        have : (1 / 2 : ℝ) ^ m < (1 / 2 : ℝ) ^ 0 :=
          pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (Nat.pos_of_ne_zero hm0)
        linarith
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn0
      rw [show 1 + k = k + 1 by omega, hω_Dn k]; exact Or.inr rfl
  have hω_Θ₁ : IsBallTreeCont R Θ₁ ω := by
    rintro B₁ (rfl | rfl) B₂ (rfl | rfl) hsub
    · rw [hω_Broot]; exact Or.inl rfl
    · rw [hω_Broot]; exact Or.inl rfl
    · exfalso; have hrad := OpenBall.radius_le_of_subset hsub; dsimp [C_ball, B_root] at hrad
      linarith
    · rw [hω_Cball]; exact Or.inr rfl
  have h0_lim : mkPlane 0 0 ∈ Θ₀.lim := by
    refine ⟨(D 0).center_mem_toSet, ?_⟩
    exact (Set.infinite_range_of_injective hD_inj).mono (by
      rintro _ ⟨n, rfl⟩; exact ⟨⟨n, rfl⟩, (D n).center_mem_toSet⟩)
  have hch_eq : ∀ n, Θ₀.chainSeq (mkPlane 0 0) h0_lim n = D n := by
    intro n
    have hanc : D n ∈ Θ₀.ancestors (mkPlane 0 0) := ⟨⟨n, rfl⟩, (D n).center_mem_toSet⟩
    have hdep : Θ₀.depth (D n) = n := by
      have hss_eq : {B ∈ Θ₀.balls | (D n).toSet ⊂ B.toSet} =
          (Finset.range n).image D := by
        ext B; constructor
        · rintro ⟨⟨k, rfl⟩, hss⟩
          refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr ?_, rfl⟩)
          by_contra hle; exact hss.2 (hD_sub (not_lt.mp hle))
        · intro hmem
          obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hmem)
          refine ⟨⟨k, rfl⟩, hD_sub (Finset.mem_range.mp hk).le, fun hsup ↦ ?_⟩
          have hrad := OpenBall.radius_le_of_subset hsup; dsimp [D] at hrad
          have := pow_lt_pow_right_of_lt_one₀ (by norm_num : (0 : ℝ) < 1 / 2)
            (by norm_num : (1 / 2 : ℝ) < 1) (Finset.mem_range.mp hk)
          linarith
      have hcard : (Θ₀.strictSupersets_finite (D n)).toFinset = (Finset.range n).image D := by
        ext B; simp [hss_eq]
      calc Θ₀.depth (D n)
          = (Θ₀.strictSupersets_finite (D n)).toFinset.card := rfl
        _ = ((Finset.range n).image D).card := congrArg Finset.card hcard
        _ = n := (Finset.card_image_of_injective _ hD_inj).trans (Finset.card_range n)
    have hch := Θ₀.chainSeq_eq_of_mem_ancestors h0_lim hanc
    rwa [hdep] at hch
  refine ⟨Bool, R, instR, lim, id, f, Θ₀, Θ₁, Φ₁, f_, ι, ω, mkPlane 0 0,
    (D 0).center_mem_toSet, hlim, fun _ _ h ↦ h, fun _ _ ↦ rfl, htree_map, hemb, hω_Θ₀, hω_Θ₁,
    ?_, ?_⟩
  · rintro _ ⟨n, rfl⟩; rw [hf_D n]
    cases n with
    | zero => simp [ι, hω_D0, hω_Broot]
    | succ k =>
      have hne : stairSeg (k + 1) ≠ stairSeg 0 := fun h ↦ absurd (stairSeg_inj h) (by omega)
      simp [ι, hne, hω_Dn k, hω_Cball]
  · rintro ⟨hfx, heq⟩
    have hf0 : f (mkPlane 0 0) = mkPlane 0 0 := by simp [f, stairCurve]
    have hdom1 : f (mkPlane 0 0) ∈ Θ₁.dom :=
      Θ₁.mem_dom_of_finite ((Set.finite_singleton C_ball).insert B_root) hfx
    have hmin1 : Θ₁.minBall (f (mkPlane 0 0)) hdom1 = B_root := by
      refine Θ₁.minBall_eq_of_subset_and_mem hdom1
        ⟨Or.inl rfl, by rw [hf0]; exact B_root.center_mem_toSet⟩ ?_
      rintro B ⟨rfl | rfl, hmem⟩
      · exact Set.Subset.rfl
      · exact False.elim (h0_notin_C (hf0 ▸ hmem))
    have hdot0 : dotOmega lim Θ₀ ω ⟨mkPlane 0 0, (D 0).center_mem_toSet⟩ = true := by
      rw [dotOmega_of_lim lim Θ₀ ω (x := ⟨mkPlane 0 0, (D 0).center_mem_toSet⟩) h0_lim]
      have hex1 : ∃ n, ω (D n) = true := ⟨1, hω_Dn 0⟩
      dsimp only [lim]; simp [hch_eq, hex1]
    have hdot1 : dotOmega lim Θ₁ ω ⟨f (mkPlane 0 0), hfx⟩ = false := by
      rw [dotOmega_of_dom lim Θ₁ ω (x := ⟨f (mkPlane 0 0), hfx⟩) hdom1, hmin1]; exact hω_Broot
    rw [hdot0, hdot1] at heq; cases heq

end Commutes

end Papers.arxiv_2611_12499

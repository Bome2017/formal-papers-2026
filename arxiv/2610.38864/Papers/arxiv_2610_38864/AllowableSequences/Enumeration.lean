module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Kalmanovich, Gabriel Nivasch,
   "All-even sets in $\mathbb{R}^2$ and $\mathbb{R}^3$", arXiv:2610.38864 (v1),
   https://arxiv.org/abs/2610.38864. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.AllEven.Defs
public import PaperLib.Geometry.Euclidean.AllEven.Basic
public import PaperLib.Geometry.Euclidean.AllEven.Obstructions
public import Papers.arxiv_2610_38864.AllowableSequences.Table2
public import Papers.arxiv_2610_38864.AllowableSequences.SweepAction
public import Papers.arxiv_2610_38864.AllowableSequences.Extraction

/-!
# Symmetry Transport and Six-Point Table 2 Reduction for Allowable Sequences

Formalization of the dihedral symmetry transport (`rotate1`, `mirrorSeq`, `FlipSeqEquiv`) and the
6-point reduction to the five canonical Table 2 sequences from Appendix A of Kalmanovich and
Nivasch (*All-even sets in $\mathbb{R}^2$ and $\mathbb{R}^3$*, `arXiv:2610.38864v1`,
`AE_paper_v4.tex`, lines 1154–1222):

* **Half-turn rotation transport (`RealizesFlipSeqOnSet.rotate1`)**: rotating the plane to just
  past the first critical angle $\alpha_0$ and relabeling by the first flip vector transports a
  geometric realization of `seq` to a geometric realization of `rotate1 n seq`.
* **Vertical reflection transport (`RealizesFlipSeqOnSet.mirrorSeq`)**: reflecting the plane
  across the vertical axis $(x, y) \mapsto (-x, y)$ and reversing index order transports a
  geometric realization of `seq` to a geometric realization of `mirrorSeq seq`.
* **Equivalence transport and 6-point capstone (`RealizesFlipSeqOnSet.of_flipSeqEquiv`,
  `exists_affineEquiv_realizes_table2_of_card_six`)**: every 6-point planar set without
  singly-determined directions is an invertible affine image of a realization of one of the five
  Table 2 sequences `seq0`–`seq4`.
-/

public section

namespace Papers.arxiv_2610_38864

open EuclideanGeometry

/-! ### Geometric Symmetry Transport and Table 2 Reduction -/

section SymmetryTransport

open scoped LinearAlgebra.Projectivization

/-- Transporting a geometric realization along a single half-turn rotation `rotate1 n seq` by
rotating the planar configuration slightly past the first critical angle and relabeling points
according to the first flip vector. -/
theorem RealizesFlipSeqOnSet.rotate1 {P : Finset (EuclideanSpace ℝ (Fin 2))} {n : ℕ}
    {seq : FlipSeq} (hseq : IsValidHalfTurnSeq n seq) (hreal : RealizesFlipSeqOnSet P n seq) :
    ∃ φ : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2),
      RealizesFlipSeqOnSet (P.map φ.toEquiv.toEmbedding) n (rotate1 n seq) := by
  cases seq with
  | nil =>
    refine ⟨AffineEquiv.refl ℝ _, ?_⟩
    simpa [rotate1_nil] using hreal
  | cons v₀ rest =>
    rw [isValidHalfTurnSeq_def, isValidHalfTurnSeqFrom_iff_steps] at hseq
    rcases hseq with ⟨hall_v, hall_app, hall_fin⟩
    have hv₀ : IsValidFlipVector n v₀ := (hall_v v₀ (by simp)).1
    have hrest_v : ∀ w ∈ rest, IsValidFlipVector n w :=
      fun w hw ↦ (hall_v w (List.mem_cons_of_mem _ hw)).1
    rw [realizesFlipSeqOnSet_iff] at hreal
    rcases hreal with ⟨pts, hgeom, hpts_img⟩
    rw [isGeometricRealization_iff] at hgeom
    rcases hgeom with ⟨hpts_mono, α, hα_pos, hα_lt_pi, hα_mono, hcrit_mem, hstep⟩
    have hinj : Function.Injective pts :=
      fun _ _ h ↦ hpts_mono.injective (congrArg (fun p ↦ p 0) h)
    let θ₁ : ℝ :=
      if hrest : rest.length = 0 then (α ⟨0, Nat.zero_lt_succ _⟩ + Real.pi) / 2
      else (α ⟨0, Nat.zero_lt_succ _⟩ +
        α ⟨1, Nat.succ_lt_succ (Nat.pos_of_ne_zero hrest)⟩) / 2
    have hα0_lt_θ₁ : α ⟨0, Nat.zero_lt_succ _⟩ < θ₁ := by
      simp only [θ₁]; split_ifs with hrest
      · linarith [hα_lt_pi ⟨0, Nat.zero_lt_succ _⟩]
      · linarith [hα_mono (show (⟨0, Nat.zero_lt_succ _⟩ : Fin (v₀ :: rest).length) <
          ⟨1, Nat.succ_lt_succ (Nat.pos_of_ne_zero hrest)⟩ from Nat.zero_lt_one)]
    have hθ₁_lt_pi : θ₁ < Real.pi := by
      simp only [θ₁]; split_ifs with hrest
      · linarith [hα_lt_pi ⟨0, Nat.zero_lt_succ _⟩]
      · linarith [hα_lt_pi ⟨0, Nat.zero_lt_succ _⟩,
          hα_lt_pi ⟨1, Nat.succ_lt_succ (Nat.pos_of_ne_zero hrest)⟩]
    have hθ₁_pos : 0 < θ₁ := lt_trans (hα_pos _) hα0_lt_θ₁
    have hθ₁_lt_succ : ∀ k : ℕ, (hk : k < rest.length) →
        θ₁ < α ⟨k + 1, Nat.succ_lt_succ hk⟩ := by
      intro k hk
      have hne : rest.length ≠ 0 := by omega
      simp only [θ₁, hne, ↓reduceDIte]
      have h1_le : (⟨1, Nat.succ_lt_succ (Nat.pos_of_ne_zero hne)⟩ :
          Fin (v₀ :: rest).length) ≤ ⟨k + 1, Nat.succ_lt_succ hk⟩ :=
        show 1 ≤ k + 1 by omega
      have h0_lt_1 : α ⟨0, Nat.zero_lt_succ _⟩ <
          α ⟨1, Nat.succ_lt_succ (Nat.pos_of_ne_zero hne)⟩ :=
        hα_mono (show (⟨0, Nat.zero_lt_succ _⟩ : Fin (v₀ :: rest).length) <
          ⟨1, Nat.succ_lt_succ (Nat.pos_of_ne_zero hne)⟩ from Nat.zero_lt_one)
      linarith [hα_mono.monotone h1_le]
    set perm₁ := applyFlipVector (initialPermList n) v₀
    have hlen₁ : perm₁.length = n :=
      applyFlipVector_length hv₀ (by simp [initialPermList_def])
    have hperm₁_get : ∀ i < n, perm₁[i]! = flipIndex v₀ i := by
      intro i hi
      rw [applyFlipVector_getElem! hv₀ (by simp [initialPermList_def]) hi,
        initialPermList_def, getElem!_pos (List.range n) (flipIndex v₀ i)
          (by simp [flipIndex_lt hv₀ hi]), List.getElem_range]
    have hperm₁_eq : perm₁ = (initialPermList n).map (flipIndex v₀) := by
      refine List.ext_getElem (by simp [hlen₁, initialPermList_def]) fun i hi1 hi2 ↦ ?_
      rw [← getElem!_pos perm₁ i hi1, hperm₁_get i (hlen₁ ▸ hi1)]
      simp [initialPermList_def]
    have hrest_fin : applyFlipSeq perm₁ rest = finalPermList n := by
      simpa [applyFlipSeq_def, perm₁] using hall_fin
    have hreach : ∀ s : ℕ, s ≤ rest.length →
        applyFlipSeq perm₁ (rest.take s) =
          (applyFlipSeq (initialPermList n) (rest.take s)).map (flipIndex v₀) := by
      intro s _
      rw [hperm₁_eq, applyFlipSeq_map]
    let pts' : Fin n → EuclideanSpace ℝ (Fin 2) := fun i ↦
      rotEquiv θ₁ (pts ⟨perm₁[i.1]! % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩)
    have hpts'_idx : ∀ (i : ℕ) (hi : i < n),
        (⟨perm₁[i]! % n, Nat.mod_lt _ (Nat.zero_lt_of_lt hi)⟩ : Fin n) =
          ⟨flipIndex v₀ i, flipIndex_lt hv₀ hi⟩ := by
      intro i hi; ext; simp [hperm₁_get i hi, Nat.mod_eq_of_lt (flipIndex_lt hv₀ hi)]
    have hstep0_idx : ∀ (i : ℕ) (hi : i < n),
        (⟨(permAtSeqStep n (v₀ :: rest) 0)[i]! % n, Nat.mod_lt _ (Nat.zero_lt_of_lt hi)⟩ :
          Fin n) = ⟨i, hi⟩ := by
      intro i hi; ext
      simp [permAtSeqStep_def, applyFlipSeq_def, initialPermList_def,
        getElem!_pos (List.range n) i (by simp [hi]), Nat.mod_eq_of_lt hi]
    have hpts'_mono : StrictMono (fun i : Fin n ↦ (pts' i) 0) := by
      intro i j hij
      dsimp only [pts']
      rw [rotEquiv_apply_zero, rotEquiv_apply_zero, hpts'_idx i.1 i.2, hpts'_idx j.1 j.2]
      set a : Fin n := ⟨flipIndex v₀ i.1, flipIndex_lt hv₀ i.2⟩
      set b : Fin n := ⟨flipIndex v₀ j.1, flipIndex_lt hv₀ j.2⟩
      have hab : a ≠ b := fun h ↦ by
        have h1 : flipIndex v₀ i.1 = flipIndex v₀ j.1 := Fin.ext_iff.mp h
        have := congrArg (flipIndex v₀) h1
        rw [flipIndex_invol hv₀, flipIndex_invol hv₀] at this
        exact absurd (Fin.ext this) (ne_of_lt hij)
      by_cases hblk : ∃ lr ∈ v₀, lr.1 ≤ i.1 ∧ j.1 ≤ lr.2
      · rcases hblk with ⟨lr, hlr, hi1, hj2⟩
        have hlr_b := hv₀.2.2 lr hlr
        have ha_val : a.1 = lr.1 + lr.2 - i.1 :=
          flipIndex_eq_sub_of_mem hv₀.2.1 hlr ⟨hi1, by omega⟩
        have hb_val : b.1 = lr.1 + lr.2 - j.1 :=
          flipIndex_eq_sub_of_mem hv₀.2.1 hlr ⟨by omega, hj2⟩
        have hba_lt : b.1 < a.1 := by omega
        have h0 := hstep ⟨0, Nat.zero_lt_succ _⟩ b.1 a.1 hba_lt a.2
        dsimp only at h0
        rw [hstep0_idx b.1 (by omega), hstep0_idx a.1 a.2] at h0
        have hrotX0 : rotX (α ⟨0, Nat.zero_lt_succ _⟩) (pts b - pts a) = 0 := by
          rw [rotX_sub, h0.1.mpr ⟨lr, hlr, by omega, by omega⟩, sub_self]
        have hrotY_neg : rotY (α ⟨0, Nat.zero_lt_succ _⟩) (pts b - pts a) < 0 := by
          rw [rotY_sub]; linarith [h0.2 ⟨lr, hlr, by omega, by omega⟩]
        have hsin_pos : 0 < Real.sin (θ₁ - α ⟨0, Nat.zero_lt_succ _⟩) :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hα_pos ⟨0, Nat.zero_lt_succ _⟩])
        have hshift := rotX_add_eq (θ₁ - α ⟨0, Nat.zero_lt_succ _⟩)
          (α ⟨0, Nat.zero_lt_succ _⟩) (pts b - pts a)
        rw [sub_add_cancel, hrotX0, mul_zero, zero_sub, rotX_sub] at hshift
        nlinarith
      · have hab_lt : a < b :=
          (flipIndex_lt_iff_of_not_same_block hv₀ i.2 j.2 (fun lr hlr ⟨h1, _, _, h4⟩ ↦
            hblk ⟨lr, hlr, h1, h4⟩)).mpr hij
        obtain ⟨t, ht⟩ := hcrit_mem a b hab
        have ht_ne0 : t.1 ≠ 0 := by
          intro ht0
          have ht_eq : t = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext ht0
          subst ht_eq
          have hrotX0 : rotX (α ⟨0, Nat.zero_lt_succ _⟩) (pts b) =
              rotX (α ⟨0, Nat.zero_lt_succ _⟩) (pts a) := by
            have := rotX_critAngle (pts b - pts a)
            rw [← ht, rotX_sub, sub_eq_zero] at this
            exact this
          have h0 := hstep ⟨0, Nat.zero_lt_succ _⟩ a.1 b.1 hab_lt b.2
          dsimp only at h0
          rw [hstep0_idx a.1 (by omega), hstep0_idx b.1 b.2] at h0
          obtain ⟨lr, hlr, ha1, hb2⟩ := h0.1.mp hrotX0.symm
          have hlr_b := hv₀.2.2 lr hlr
          have hi_eq := flipIndex_eq_sub_of_mem hv₀.2.1 hlr ⟨ha1, by omega⟩
          have hj_eq := flipIndex_eq_sub_of_mem hv₀.2.1 hlr ⟨by omega, hb2⟩
          have hi_inv := flipIndex_invol hv₀ i.1
          have hj_inv := flipIndex_invol hv₀ j.1
          change flipIndex v₀ a.1 = i.1 at hi_inv
          change flipIndex v₀ b.1 = j.1 at hj_inv
          exact hblk ⟨lr, hlr, by omega, by omega⟩
        have hθ₁_lt_t : θ₁ < critAngle (pts b - pts a) := by
          rw [← ht]
          have ht_lt : t.1 - 1 < rest.length := by
            have := t.2; simp only [List.length_cons] at this; omega
          have h1 := hθ₁_lt_succ (t.1 - 1) ht_lt
          have hidx_eq : (⟨(t.1 - 1) + 1, Nat.succ_lt_succ ht_lt⟩ : Fin (v₀ :: rest).length) =
              t := by ext; simp only; omega
          rwa [hidx_eq] at h1
        have hpos := rotX_pos_of_lt_critAngle
          (show 0 < (pts b - pts a) 0 by
            have := hpts_mono hab_lt; simp only [PiLp.sub_apply]; linarith)
          (le_of_lt hθ₁_pos) hθ₁_lt_t
        rw [rotX_sub] at hpos; linarith
    refine ⟨(rotEquiv θ₁).toAffineEquiv, realizesFlipSeqOnSet_iff _ _ _ |>.mpr
      ⟨pts', isGeometricRealization_iff _ _ _ |>.mpr ⟨hpts'_mono, ?_⟩, ?_⟩⟩
    · have hlen_rot : (Papers.arxiv_2610_38864.rotate1 n (v₀ :: rest)).length =
          rest.length + 1 := by simp [rotate1_cons]
      let α' : Fin (Papers.arxiv_2610_38864.rotate1 n (v₀ :: rest)).length → ℝ := fun s ↦
        if hs : s.1 < rest.length then α ⟨s.1 + 1, Nat.succ_lt_succ hs⟩ - θ₁
        else α ⟨0, Nat.zero_lt_succ _⟩ + Real.pi - θ₁
      refine ⟨α', fun s ↦ ?_, fun s ↦ ?_, fun s₁ s₂ hs12 ↦ ?_, fun i j hij ↦ ?_,
        fun s i j hij hj ↦ ?_⟩
      · simp only [α']; split_ifs with hs
        · linarith [hθ₁_lt_succ s.1 hs]
        · linarith [hα_pos ⟨0, Nat.zero_lt_succ _⟩, hθ₁_lt_pi]
      · simp only [α']; split_ifs with hs
        · linarith [hα_lt_pi ⟨s.1 + 1, Nat.succ_lt_succ hs⟩, hθ₁_pos]
        · linarith [hα0_lt_θ₁]
      · simp only [α']; split_ifs with h1 h2 h2
        · linarith [hα_mono (show (⟨s₁.1 + 1, Nat.succ_lt_succ h1⟩ : Fin (v₀ :: rest).length) <
            ⟨s₂.1 + 1, Nat.succ_lt_succ h2⟩ from Nat.add_lt_add_right hs12 1)]
        · linarith [hα_lt_pi ⟨s₁.1 + 1, Nat.succ_lt_succ h1⟩, hα_pos ⟨0, Nat.zero_lt_succ _⟩]
        · omega
        · omega
      · set a : Fin n := ⟨perm₁[i.1]! % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩
        set b : Fin n := ⟨perm₁[j.1]! % n, Nat.mod_lt _ (Nat.zero_lt_of_lt j.2)⟩
        have hab : a ≠ b := fun h ↦ by
          have ha' : a = ⟨flipIndex v₀ i.1, flipIndex_lt hv₀ i.2⟩ := hpts'_idx i.1 i.2
          have hb' : b = ⟨flipIndex v₀ j.1, flipIndex_lt hv₀ j.2⟩ := hpts'_idx j.1 j.2
          rw [ha', hb'] at h
          have h1 : flipIndex v₀ i.1 = flipIndex v₀ j.1 := Fin.ext_iff.mp h
          have := congrArg (flipIndex v₀) h1
          rw [flipIndex_invol hv₀, flipIndex_invol hv₀] at this
          exact hij (Fin.ext this)
        have hdiff : pts' j - pts' i = rotEquiv θ₁ (pts b - pts a) := by
          dsimp only [pts']; rw [map_sub]
        have hne' : pts' j - pts' i ≠ 0 := by
          rw [hdiff]
          exact fun h ↦
            hab (hinj (sub_eq_zero.mp ((rotEquiv θ₁).injective (by simpa using h))).symm)
        obtain ⟨t, ht⟩ := hcrit_mem a b hab
        by_cases ht0 : t.1 = 0
        · have ht_eq : t = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext ht0
          subst ht_eq
          refine ⟨⟨rest.length, hlen_rot ▸ Nat.lt_succ_self _⟩, ?_⟩
          have hnot_lt : ¬ rest.length < rest.length := lt_irrefl _
          simp only [α', hnot_lt, ↓reduceDIte]
          exact (rotX_eq_zero_iff_eq_critAngle hne'
            (by linarith [hα_pos ⟨0, Nat.zero_lt_succ _⟩, hθ₁_lt_pi])
            (by linarith [hα0_lt_θ₁])).mp (by
              rw [hdiff, rotX_rotEquiv,
                show θ₁ + (α ⟨0, Nat.zero_lt_succ _⟩ + Real.pi - θ₁) =
                  α ⟨0, Nat.zero_lt_succ _⟩ + Real.pi by ring,
                rotX_add_pi, ht, rotX_critAngle, neg_zero])
        · have hlt_rest : t.1 - 1 < rest.length := by
            have := t.2; simp only [List.length_cons] at this; omega
          refine ⟨⟨t.1 - 1, hlen_rot ▸ Nat.lt_succ_of_lt hlt_rest⟩, ?_⟩
          simp only [α', hlt_rest, ↓reduceDIte]
          have hidx_eq : (⟨(t.1 - 1) + 1, Nat.succ_lt_succ hlt_rest⟩ : Fin (v₀ :: rest).length) =
              t := by ext; simp only; omega
          rw [hidx_eq]
          exact (rotX_eq_zero_iff_eq_critAngle hne'
            (by linarith [hidx_eq ▸ hθ₁_lt_succ (t.1 - 1) hlt_rest])
            (by linarith [hα_lt_pi t, hθ₁_pos])).mp (by
              rw [hdiff, rotX_rotEquiv, add_sub_cancel, ht, rotX_critAngle])
      · set s_val := s.1
        by_cases hs : s_val < rest.length
        · have htake_eq : (Papers.arxiv_2610_38864.rotate1 n (v₀ :: rest)).take s_val =
              rest.take s_val := by
            simp [rotate1_cons, List.take_append_of_le_length (Nat.le_of_lt hs)]
          have hget_eq :
              (Papers.arxiv_2610_38864.rotate1 n (v₀ :: rest))[s_val]! = rest[s_val]! := by
            rw [rotate1_cons,
              getElem!_pos (rest ++ [mirrorFlipVector n v₀]) s_val (by simp; omega),
              List.getElem_append_left hs, ← getElem!_pos rest s_val hs]
          have hperm_eq :
              permAtSeqStep n (Papers.arxiv_2610_38864.rotate1 n (v₀ :: rest)) s_val =
                applyFlipSeq (initialPermList n) (rest.take s_val) := by
            rw [permAtSeqStep_def, htake_eq]
          have hperm_next : permAtSeqStep n (v₀ :: rest) (s_val + 1) =
              (applyFlipSeq (initialPermList n) (rest.take s_val)).map (flipIndex v₀) := by
            rw [permAtSeqStep_def, List.take_succ_cons, applyFlipSeq_def, List.foldl_cons]
            exact hreach s_val (Nat.le_of_lt hs)
          set L := applyFlipSeq (initialPermList n) (rest.take s_val)
          have hlen_L : L.length = n :=
            applyFlipSeq_length (fun u hu ↦ hrest_v u (List.mem_of_mem_take hu))
              (by simp [initialPermList_def])
          have hL_lt : ∀ k < n, L[k]! < n := fun k hk ↦ by
            have hperm_L : L.Perm (initialPermList n) :=
              applyFlipSeq_perm (fun u hu ↦ hrest_v u (List.mem_of_mem_take hu)) _
            have hmem_elem : L[k]'(hlen_L.symm ▸ hk) ∈ L := List.getElem_mem _
            have hmem := hperm_L.mem_iff.mp hmem_elem
            rw [initialPermList_def] at hmem
            rw [getElem!_pos L k (hlen_L.symm ▸ hk)]
            exact List.mem_range.mp hmem
          have hmap_idx : ∀ k < n,
              (⟨perm₁[(permAtSeqStep n
                  (Papers.arxiv_2610_38864.rotate1 n (v₀ :: rest)) s_val)[k]! % n]! % n,
                Nat.mod_lt _ (Nat.zero_lt_of_lt hj)⟩ : Fin n) =
              ⟨(permAtSeqStep n (v₀ :: rest) (s_val + 1))[k]! % n,
                Nat.mod_lt _ (Nat.zero_lt_of_lt hj)⟩ := by
            intro k hk; ext
            rw [hperm_eq, hperm_next]
            change perm₁[L[k]! % n]! % n = (L.map (flipIndex v₀))[k]! % n
            rw [Nat.mod_eq_of_lt (hL_lt k hk), hperm₁_get _ (hL_lt k hk),
              getElem!_pos (L.map (flipIndex v₀)) k (by simp [hlen_L, hk]), List.getElem_map,
              ← getElem!_pos L k (hlen_L.symm ▸ hk)]
          dsimp only [pts', α']
          change (rotX (if hs' : s_val < rest.length then α ⟨s_val + 1, Nat.succ_lt_succ hs'⟩ - θ₁
                else α ⟨0, Nat.zero_lt_succ _⟩ + Real.pi - θ₁)
                (rotEquiv θ₁ (pts ⟨perm₁[(permAtSeqStep n _ s_val)[i]! % n]! % n, _⟩)) =
              rotX (if hs' : s_val < rest.length then α ⟨s_val + 1, Nat.succ_lt_succ hs'⟩ - θ₁
                else α ⟨0, Nat.zero_lt_succ _⟩ + Real.pi - θ₁)
                (rotEquiv θ₁ (pts ⟨perm₁[(permAtSeqStep n _ s_val)[j]! % n]! % n, _⟩)) ↔
              ∃ lr ∈ (Papers.arxiv_2610_38864.rotate1 n (v₀ :: rest))[s_val]!,
                lr.1 ≤ i ∧ j ≤ lr.2) ∧
            ((∃ lr ∈ (Papers.arxiv_2610_38864.rotate1 n (v₀ :: rest))[s_val]!,
                lr.1 ≤ i ∧ j ≤ lr.2) →
              rotY (if hs' : s_val < rest.length then α ⟨s_val + 1, Nat.succ_lt_succ hs'⟩ - θ₁
                else α ⟨0, Nat.zero_lt_succ _⟩ + Real.pi - θ₁)
                (rotEquiv θ₁ (pts ⟨perm₁[(permAtSeqStep n _ s_val)[i]! % n]! % n, _⟩)) <
              rotY (if hs' : s_val < rest.length then α ⟨s_val + 1, Nat.succ_lt_succ hs'⟩ - θ₁
                else α ⟨0, Nat.zero_lt_succ _⟩ + Real.pi - θ₁)
                (rotEquiv θ₁ (pts ⟨perm₁[(permAtSeqStep n _ s_val)[j]! % n]! % n, _⟩)))
          simp only [hs, ↓reduceDIte, rotX_rotEquiv, rotY_rotEquiv, add_sub_cancel, hget_eq]
          rw [hmap_idx i (by omega), hmap_idx j hj]
          have hstep_s := hstep ⟨s_val + 1, Nat.succ_lt_succ hs⟩ i j hij hj
          simpa using hstep_s
        · have hs_eq : s_val = rest.length := by have := s.2; omega
          have htake_eq : (Papers.arxiv_2610_38864.rotate1 n (v₀ :: rest)).take s_val = rest := by
            rw [hs_eq]; simp [rotate1_cons]
          have hget_eq : (Papers.arxiv_2610_38864.rotate1 n (v₀ :: rest))[s_val]! =
              mirrorFlipVector n v₀ := by
            rw [hs_eq, rotate1_cons,
              getElem!_pos (rest ++ [mirrorFlipVector n v₀]) rest.length (by simp),
              List.getElem_append_right le_rfl]
            simp
          set L := applyFlipSeq (initialPermList n) rest
          have hlen_L : L.length = n :=
            applyFlipSeq_length hrest_v (by simp [initialPermList_def])
          have hL_val : ∀ k < n, L[k]! = flipIndex v₀ (n - 1 - k) := by
            intro k hk
            have h1 : (applyFlipSeq perm₁ rest)[k]! = n - 1 - k := by
              rw [hrest_fin, finalPermList_def, getElem!_pos _ k (by simp [hk]),
                List.getElem_reverse]
              simp
            have hreach_m := hreach rest.length le_rfl
            rw [List.take_length] at hreach_m
            rw [hreach_m, getElem!_pos _ k (by rw [List.length_map]; exact hlen_L.symm ▸ hk),
              List.getElem_map, ← getElem!_pos (applyFlipSeq (initialPermList n) rest) k
                (hlen_L.symm ▸ hk)] at h1
            have h2 := congrArg (flipIndex v₀) h1
            rwa [flipIndex_invol hv₀] at h2
          have hmap_rev : ∀ k < n,
              (⟨perm₁[(permAtSeqStep n
                  (Papers.arxiv_2610_38864.rotate1 n (v₀ :: rest)) s_val)[k]! % n]! % n,
                Nat.mod_lt _ (Nat.zero_lt_of_lt hj)⟩ : Fin n) =
              ⟨n - 1 - k, by omega⟩ := by
            intro k hk; ext
            rw [permAtSeqStep_def, htake_eq]
            change perm₁[L[k]! % n]! % n = n - 1 - k
            rw [hL_val k hk, Nat.mod_eq_of_lt (flipIndex_lt hv₀ (by omega)),
              hperm₁_get _ (flipIndex_lt hv₀ (by omega)), flipIndex_invol hv₀,
              Nat.mod_eq_of_lt (by omega)]
          dsimp only [pts', α']
          change (rotX (if hs' : s_val < rest.length then α ⟨s_val + 1, Nat.succ_lt_succ hs'⟩ - θ₁
                else α ⟨0, Nat.zero_lt_succ _⟩ + Real.pi - θ₁)
                (rotEquiv θ₁ (pts ⟨perm₁[(permAtSeqStep n _ s_val)[i]! % n]! % n, _⟩)) =
              rotX (if hs' : s_val < rest.length then α ⟨s_val + 1, Nat.succ_lt_succ hs'⟩ - θ₁
                else α ⟨0, Nat.zero_lt_succ _⟩ + Real.pi - θ₁)
                (rotEquiv θ₁ (pts ⟨perm₁[(permAtSeqStep n _ s_val)[j]! % n]! % n, _⟩)) ↔
              ∃ lr ∈ (Papers.arxiv_2610_38864.rotate1 n (v₀ :: rest))[s_val]!,
                lr.1 ≤ i ∧ j ≤ lr.2) ∧
            ((∃ lr ∈ (Papers.arxiv_2610_38864.rotate1 n (v₀ :: rest))[s_val]!,
                lr.1 ≤ i ∧ j ≤ lr.2) →
              rotY (if hs' : s_val < rest.length then α ⟨s_val + 1, Nat.succ_lt_succ hs'⟩ - θ₁
                else α ⟨0, Nat.zero_lt_succ _⟩ + Real.pi - θ₁)
                (rotEquiv θ₁ (pts ⟨perm₁[(permAtSeqStep n _ s_val)[i]! % n]! % n, _⟩)) <
              rotY (if hs' : s_val < rest.length then α ⟨s_val + 1, Nat.succ_lt_succ hs'⟩ - θ₁
                else α ⟨0, Nat.zero_lt_succ _⟩ + Real.pi - θ₁)
                (rotEquiv θ₁ (pts ⟨perm₁[(permAtSeqStep n _ s_val)[j]! % n]! % n, _⟩)))
          simp only [hs, ↓reduceDIte, rotX_rotEquiv, rotY_rotEquiv,
            show θ₁ + (α ⟨0, Nat.zero_lt_succ _⟩ + Real.pi - θ₁) =
              α ⟨0, Nat.zero_lt_succ _⟩ + Real.pi by ring,
            rotX_add_pi, rotY_add_pi, hget_eq]
          rw [hmap_rev i (by omega), hmap_rev j hj]
          have h0 := hstep ⟨0, Nat.zero_lt_succ _⟩ (n - 1 - j) (n - 1 - i) (by omega) (by omega)
          dsimp only at h0
          rw [hstep0_idx (n - 1 - j) (by omega), hstep0_idx (n - 1 - i) (by omega)] at h0
          have hcons0 : (v₀ :: rest)[0]! = v₀ := rfl
          rw [hcons0] at h0
          have hblk_iff : (∃ lr ∈ mirrorFlipVector n v₀, lr.1 ≤ i ∧ j ≤ lr.2) ↔
              (∃ lr ∈ v₀, lr.1 ≤ n - 1 - j ∧ n - 1 - i ≤ lr.2) := by
            simp only [mirrorFlipVector_def, List.mem_map, List.mem_reverse]
            constructor
            · rintro ⟨_, ⟨lr, hlr, rfl⟩, h1, h2⟩
              have hb := hv₀.2.2 lr hlr
              exact ⟨lr, hlr, by dsimp only at h2; omega, by dsimp only at h1; omega⟩
            · rintro ⟨lr, hlr, h1, h2⟩
              have hb := hv₀.2.2 lr hlr
              exact ⟨(n - 1 - lr.2, n - 1 - lr.1), ⟨lr, hlr, rfl⟩,
                by dsimp only; omega, by dsimp only; omega⟩
          refine ⟨?_, ?_⟩
          · rw [neg_inj, eq_comm, h0.1, hblk_iff]
          · intro hblk
            have hlt_y := h0.2 (hblk_iff.mp hblk)
            linarith
    · rw [← hpts_img]
      ext p
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_map,
        Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨pts ⟨perm₁[i.1]! % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩,
          ⟨⟨perm₁[i.1]! % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
        refine ⟨⟨flipIndex v₀ k.1, flipIndex_lt hv₀ k.2⟩, ?_⟩
        dsimp only [pts']
        change rotEquiv θ₁ _ = rotEquiv θ₁ (pts k)
        congr 1
        rw [hpts'_idx (flipIndex v₀ k.1) (flipIndex_lt hv₀ k.2)]
        ext; simp [flipIndex_invol hv₀]

/-- Transporting a geometric realization along vertical mirror reversal `mirrorSeq seq` by
reflecting the planar configuration across the vertical axis `(x, y) ↦ (-x, y)` and reversing
index order. -/
theorem RealizesFlipSeqOnSet.mirrorSeq {P : Finset (EuclideanSpace ℝ (Fin 2))} {n : ℕ}
    {seq : FlipSeq} (hseq : IsValidHalfTurnSeq n seq) (hreal : RealizesFlipSeqOnSet P n seq) :
    ∃ φ : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2),
      RealizesFlipSeqOnSet (P.map φ.toEquiv.toEmbedding) n
        (Papers.arxiv_2610_38864.mirrorSeq seq) := by
  rw [isValidHalfTurnSeq_def, isValidHalfTurnSeqFrom_iff_steps] at hseq
  rcases hseq with ⟨hall_v, _, hall_fin⟩
  have hvalid : ∀ v ∈ seq, IsValidFlipVector n v := fun v hv ↦ (hall_v v hv).1
  have hstep_map := applyFlipSeq_mirrorSeq_take hvalid hall_fin
  rw [realizesFlipSeqOnSet_iff] at hreal
  rcases hreal with ⟨pts, hgeom, hpts_img⟩
  rw [isGeometricRealization_iff] at hgeom
  rcases hgeom with ⟨hpts_mono, α, hα_pos, hα_lt_pi, hα_mono, hcrit_mem, hstep⟩
  have hinj : Function.Injective pts :=
    fun _ _ h ↦ hpts_mono.injective (congrArg (fun p ↦ p 0) h)
  let pts' : Fin n → EuclideanSpace ℝ (Fin 2) := fun i ↦ reflectXEquiv (pts i.rev)
  have hpts'_mono : StrictMono (fun i : Fin n ↦ (pts' i) 0) := by
    intro i j hij
    dsimp only [pts']
    rw [reflectXEquiv_apply_zero, reflectXEquiv_apply_zero]
    have hrev : j.rev < i.rev := Fin.rev_lt_rev.mpr hij
    linarith [hpts_mono hrev]
  have hlen_mir : (Papers.arxiv_2610_38864.mirrorSeq seq).length = seq.length := by
    simp [mirrorSeq_def]
  let α' : Fin (Papers.arxiv_2610_38864.mirrorSeq seq).length → ℝ :=
    fun s ↦ Real.pi - α ⟨seq.length - 1 - s.1, by have := s.2; omega⟩
  refine ⟨reflectXEquiv.toAffineEquiv, realizesFlipSeqOnSet_iff _ _ _ |>.mpr
    ⟨pts', isGeometricRealization_iff _ _ _ |>.mpr ⟨hpts'_mono, α', fun s ↦ ?_, fun s ↦ ?_,
      fun s₁ s₂ hs12 ↦ ?_, fun i j hij ↦ ?_, fun s i j hij hj ↦ ?_⟩, ?_⟩⟩
  · dsimp only [α']; linarith [hα_lt_pi ⟨seq.length - 1 - s.1, by have := s.2; omega⟩]
  · dsimp only [α']; linarith [hα_pos ⟨seq.length - 1 - s.1, by have := s.2; omega⟩]
  · dsimp only [α']
    have hs1_lt : s₁.1 < seq.length := hlen_mir ▸ s₁.2
    have hs2_lt : s₂.1 < seq.length := hlen_mir ▸ s₂.2
    have h12 : s₁.1 < s₂.1 := hs12
    have hlt : (⟨seq.length - 1 - s₂.1, by omega⟩ : Fin seq.length) <
        ⟨seq.length - 1 - s₁.1, by omega⟩ :=
      show seq.length - 1 - s₂.1 < seq.length - 1 - s₁.1 by omega
    linarith [hα_mono hlt]
  · have hdiff : pts' j - pts' i = reflectXEquiv (pts j.rev - pts i.rev) := by
      dsimp only [pts']; rw [map_sub]
    have hne' : pts' j - pts' i ≠ 0 := by
      rw [hdiff]; exact fun h ↦ hij (Fin.rev_injective (hinj (sub_eq_zero.mp
        (reflectXEquiv.injective (by simpa using h))).symm))
    obtain ⟨t, ht⟩ := hcrit_mem i.rev j.rev (Fin.rev_injective.ne hij)
    have ht_lt : t.1 < seq.length := t.2
    have ht_mir : seq.length - 1 - t.1 < (Papers.arxiv_2610_38864.mirrorSeq seq).length := by
      omega
    refine ⟨⟨seq.length - 1 - t.1, ht_mir⟩, ?_⟩
    dsimp only [α']
    have hidx_eq : (⟨seq.length - 1 - (seq.length - 1 - t.1), by omega⟩ :
        Fin seq.length) = t := by
      ext; simp only; omega
    rw [hidx_eq]
    exact (rotX_eq_zero_iff_eq_critAngle hne'
      (by linarith [hα_lt_pi t]) (by linarith [hα_pos t])).mp (by
        rw [hdiff, rotX_pi_sub_reflectX, ht, rotX_critAngle])
  · set s_val := s.1
    have hs_val_lt : s_val < seq.length := by have := s.2; omega
    set s' := seq.length - 1 - s_val
    have hs'_lt : s' < seq.length := by omega
    have hv := hvalid seq[s'] (List.getElem_mem hs'_lt)
    have hget_mir : (Papers.arxiv_2610_38864.mirrorSeq seq)[s_val]! = seq[s']! := by
      rw [mirrorSeq_def, getElem!_pos seq.reverse s_val (by simp [hs_val_lt]),
        List.getElem_reverse, getElem!_pos seq s' hs'_lt]
    set L := permAtSeqStep n seq s'
    have hperm_L : L.Perm (initialPermList n) := by
      rw [show L = applyFlipSeq (initialPermList n) (seq.take s') from permAtSeqStep_def n seq s']
      exact applyFlipSeq_perm (fun w hw ↦ hvalid w (List.mem_of_mem_take hw)) _
    have hlen_L : L.length = n := hperm_L.length_eq.trans (by simp [initialPermList_def])
    have hL_lt : ∀ k < n, L[k]! < n := fun k hk ↦ by
      have hmem_elem : L[k]'(hlen_L.symm ▸ hk) ∈ L := List.getElem_mem _
      have hmem := hperm_L.mem_iff.mp hmem_elem
      rw [initialPermList_def] at hmem
      rw [getElem!_pos L k (hlen_L.symm ▸ hk)]
      exact List.mem_range.mp hmem
    have hperm_mir : permAtSeqStep n (Papers.arxiv_2610_38864.mirrorSeq seq) s_val =
        (applyFlipVector L seq[s']).map (fun k ↦ n - 1 - k) := by
      rw [permAtSeqStep_def, hstep_map s_val (Nat.le_of_lt hs_val_lt)]
      have heq : seq.length - s_val = s' + 1 := by omega
      rw [heq, List.take_add_one, List.getElem?_eq_getElem hs'_lt]
      simp only [Option.toList_some, applyFlipSeq_def, List.foldl_append, List.foldl_cons,
        List.foldl_nil, L, permAtSeqStep_def]
    have hidx_rev : ∀ k < n,
        (⟨(permAtSeqStep n (Papers.arxiv_2610_38864.mirrorSeq seq) s_val)[k]! % n,
          Nat.mod_lt _ (Nat.zero_lt_of_lt hj)⟩ : Fin n) =
        (⟨L[flipIndex seq[s'] k]! % n, Nat.mod_lt _ (Nat.zero_lt_of_lt hj)⟩ : Fin n).rev := by
      intro k hk; ext
      simp only [Fin.val_rev]
      rw [hperm_mir]
      have hlen_fv : (applyFlipVector L seq[s']).length = n := applyFlipVector_length hv hlen_L
      rw [getElem!_pos _ k (by simp [hlen_fv, hk]), List.getElem_map,
        ← getElem!_pos (applyFlipVector L seq[s']) k (hlen_fv.symm ▸ hk),
        applyFlipVector_getElem! hv hlen_L hk]
      have hlt_fv := hL_lt _ (flipIndex_lt hv hk)
      rw [Nat.mod_eq_of_lt hlt_fv, Nat.mod_eq_of_lt (by omega)]
      omega
    dsimp only [pts', α']
    change (rotX _ (reflectXEquiv (pts (⟨(permAtSeqStep n _ s_val)[i]! % n, _⟩ : Fin n).rev)) =
        rotX _ (reflectXEquiv (pts (⟨(permAtSeqStep n _ s_val)[j]! % n, _⟩ : Fin n).rev)) ↔
        ∃ lr ∈ (Papers.arxiv_2610_38864.mirrorSeq seq)[s_val]!, lr.1 ≤ i ∧ j ≤ lr.2) ∧
      ((∃ lr ∈ (Papers.arxiv_2610_38864.mirrorSeq seq)[s_val]!, lr.1 ≤ i ∧ j ≤ lr.2) →
        rotY _ (reflectXEquiv (pts (⟨(permAtSeqStep n _ s_val)[i]! % n, _⟩ : Fin n).rev)) <
        rotY _ (reflectXEquiv (pts (⟨(permAtSeqStep n _ s_val)[j]! % n, _⟩ : Fin n).rev)))
    rw [hidx_rev i (by omega), hidx_rev j hj]
    simp only [Fin.rev_rev, rotX_pi_sub_reflectX, rotY_pi_sub_reflectX, hget_mir]
    rw [getElem!_pos seq s' hs'_lt]
    set fi := flipIndex seq[s'] i
    set fj := flipIndex seq[s'] j
    have hfi_lt : fi < n := flipIndex_lt hv (by omega)
    have hfj_lt : fj < n := flipIndex_lt hv hj
    have hfi_inv : flipIndex seq[s'] fi = i := flipIndex_invol hv i
    have hfj_inv : flipIndex seq[s'] fj = j := flipIndex_invol hv j
    have hfi_ne_fj : fi ≠ fj := fun h ↦ by
      have := congrArg (flipIndex seq[s']) h; omega
    refine ⟨?_, ?_⟩
    · rcases lt_or_gt_of_ne hfi_ne_fj with hlt | hgt
      · have hs' := hstep ⟨s', hs'_lt⟩ fi fj hlt hfj_lt
        dsimp only [L] at hs'
        rw [getElem!_pos seq s' hs'_lt] at hs'
        rw [hs'.1]
        constructor
        · rintro ⟨lr, hlr, h1, h2⟩
          exfalso
          have hfi_eq : i = lr.1 + lr.2 - fi :=
            hfi_inv.symm.trans (flipIndex_eq_sub_of_mem hv.2.1 hlr ⟨h1, by omega⟩)
          have hfj_eq : j = lr.1 + lr.2 - fj :=
            hfj_inv.symm.trans (flipIndex_eq_sub_of_mem hv.2.1 hlr ⟨by omega, h2⟩)
          omega
        · rintro ⟨lr, hlr, hi1, hj2⟩
          exfalso
          have hfi_eq := flipIndex_eq_sub_of_mem hv.2.1 hlr ⟨hi1, by omega⟩
          have hfj_eq := flipIndex_eq_sub_of_mem hv.2.1 hlr ⟨by omega, hj2⟩
          omega
      · have hs' := hstep ⟨s', hs'_lt⟩ fj fi hgt hfi_lt
        dsimp only [L] at hs'
        rw [getElem!_pos seq s' hs'_lt] at hs'
        rw [eq_comm, hs'.1]
        constructor
        · rintro ⟨lr, hlr, h1, h2⟩
          have hfi_eq : i = lr.1 + lr.2 - fi :=
            hfi_inv.symm.trans (flipIndex_eq_sub_of_mem hv.2.1 hlr ⟨by omega, h2⟩)
          have hfj_eq : j = lr.1 + lr.2 - fj :=
            hfj_inv.symm.trans (flipIndex_eq_sub_of_mem hv.2.1 hlr ⟨h1, by omega⟩)
          exact ⟨lr, hlr, by omega, by omega⟩
        · rintro ⟨lr, hlr, hi1, hj2⟩
          have hfi_eq := flipIndex_eq_sub_of_mem hv.2.1 hlr ⟨hi1, by omega⟩
          have hfj_eq := flipIndex_eq_sub_of_mem hv.2.1 hlr ⟨by omega, hj2⟩
          exact ⟨lr, hlr, by omega, by omega⟩
    · intro hblk
      obtain ⟨lr, hlr, hi1, hj2⟩ := hblk
      have hlr_b := hv.2.2 lr hlr
      have hfi_eq := flipIndex_eq_sub_of_mem hv.2.1 hlr ⟨hi1, by omega⟩
      have hfj_eq := flipIndex_eq_sub_of_mem hv.2.1 hlr ⟨by omega, hj2⟩
      have hgt : fj < fi := by omega
      have hs' := hstep ⟨s', hs'_lt⟩ fj fi hgt hfi_lt
      dsimp only [L] at hs'
      rw [getElem!_pos seq s' hs'_lt] at hs'
      linarith [hs'.2 ⟨lr, hlr, by omega, by omega⟩]
  · rw [← hpts_img]
    ext p
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_map,
      Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨pts i.rev, ⟨i.rev, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
      exact ⟨k.rev, by dsimp only [pts']; simp⟩

private theorem finset_map_affineEquiv_trans {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (φ₁ φ₂ : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    (P.map φ₁.toEquiv.toEmbedding).map φ₂.toEquiv.toEmbedding =
      P.map (φ₁.trans φ₂).toEquiv.toEmbedding := by
  ext p
  simp only [Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨φ₁ x, ⟨x, hx, rfl⟩, rfl⟩

/-- Transporting a geometric realization along any dihedral equivalence `FlipSeqEquiv n seq seq'`
via an invertible planar affine transformation. -/
theorem RealizesFlipSeqOnSet.of_flipSeqEquiv {P : Finset (EuclideanSpace ℝ (Fin 2))} {n : ℕ}
    {seq seq' : FlipSeq} (hseq : IsValidHalfTurnSeq n seq)
    (heq : FlipSeqEquiv n seq seq') (hreal : RealizesFlipSeqOnSet P n seq) :
    ∃ φ : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2),
      RealizesFlipSeqOnSet (P.map φ.toEquiv.toEmbedding) n seq' := by
  have hvalid : ∀ v ∈ seq, IsValidFlipVector n v := by
    rw [isValidHalfTurnSeq_def, isValidHalfTurnSeqFrom_iff_steps] at hseq
    exact fun v hv ↦ (hseq.1 v hv).1
  have hfwd := flipSeqFwdEquiv_of_flipSeqEquiv hvalid heq
  clear heq hvalid
  induction hfwd generalizing P with
  | refl _ => exact ⟨AffineEquiv.refl ℝ _, by simpa using hreal⟩
  | rot hrest ih =>
    obtain ⟨φ₁, h1⟩ := RealizesFlipSeqOnSet.rotate1 hseq hreal
    obtain ⟨φ₂, h2⟩ := ih (isValidHalfTurnSeq_rotate1 hseq) h1
    rw [finset_map_affineEquiv_trans] at h2
    exact ⟨φ₁.trans φ₂, h2⟩
  | mirror hrest ih =>
    obtain ⟨φ₁, h1⟩ := RealizesFlipSeqOnSet.mirrorSeq hseq hreal
    obtain ⟨φ₂, h2⟩ := ih (isValidHalfTurnSeq_mirrorSeq hseq) h1
    rw [finset_map_affineEquiv_trans] at h2
    exact ⟨φ₁.trans φ₂, h2⟩

/-- Every 6-point planar set $P \subset \mathbb{R}^2$ with no singly-determined direction is an
invertible affine image of a planar configuration realizing one of the five canonical Table 2
flip-vector sequences `seq0`, `seq1`, `seq2`, `seq3`, `seq4`. -/
theorem exists_affineEquiv_realizes_table2_of_card_six
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (hcard : P.card = 6)
    (hno_single : ∀ ℓ : ℙ ℝ (EuclideanSpace ℝ (Fin 2)), ¬ SinglyDetermines P ℓ) :
    ∃ seq ∈ table2Seqs,
      ∃ φ : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2),
        RealizesFlipSeqOnSet (P.map φ.toEquiv.toEmbedding) 6 seq := by
  obtain ⟨θ₀, seq, hseq, hreal⟩ :=
    exists_valid_halfTurnSeq_of_not_singlyDetermines (by omega) hcard hno_single
  obtain ⟨seq', hmem, heq⟩ := halfTurnSeq_six_equiv_table2 hseq
  obtain ⟨φ₂, hreal'⟩ := RealizesFlipSeqOnSet.of_flipSeqEquiv hseq heq hreal
  rw [finset_map_affineEquiv_trans] at hreal'
  exact ⟨seq', hmem, (rotEquiv θ₀).toAffineEquiv.trans φ₂, hreal'⟩

end SymmetryTransport

end Papers.arxiv_2610_38864

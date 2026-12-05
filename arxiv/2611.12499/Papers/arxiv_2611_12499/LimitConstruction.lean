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

public import Papers.arxiv_2611_12499.SequenceLimits

/-!
# Limit Dynamic Sequences

Formalizes **`Lemma \ref{isdyn}`** (`dynamicSequence_limit`, `DTLR2.tex:1020–1086`): given a
sequence `(Ω_seq m)_{m ∈ ℕ}` of finite dynamic sequences where each `Ω_seq (m + 1)` is a
`(1 / 2) ^ (m + 1)`-dense extension of `Ω_seq m`, constructs the limit dynamic sequence
`Ω_lim` with `IsStrongDenseSeq` on every component tree `Ω_lim.Theta n`.
-/

@[expose] public section

namespace Papers.arxiv_2611_12499

section SequenceLimit

/-- Helper: in an ascending union of `SegmentTree`s sharing the same root, a point `y` in the
image at stage `m₀` has the exact same `branchAt` in every stage `m ≥ m₀` and in the union. -/
private lemma union_branchAt_stable {Φ : ℕ → SegmentTree}
    (hmono : ∀ m, (Φ m).branches ⊆ (Φ (m + 1)).branches)
    (hroot : ∀ m, (Φ m).root = (Φ 0).root)
    (Φ_lim : SegmentTree) (hlim_branches : Φ_lim.branches = ⋃ m, (Φ m).branches)
    (_hlim_root : Φ_lim.root = (Φ 0).root)
    {m₀ : ℕ} {y : Plane} (hy₀ : y ∈ (Φ m₀).im) :
    (∀ m, m₀ ≤ m → (Φ m).branchAt y = (Φ m₀).branchAt y) ∧
    Φ_lim.branchAt y = (Φ m₀).branchAt y := by
  have hmono_le : ∀ {a b}, a ≤ b → (Φ a).branches ⊆ (Φ b).branches := by
    intro a b hab
    induction hab with
    | refl => exact Set.Subset.rfl
    | step _ ih => exact ih.trans (hmono _)
  let b_star := (Φ m₀).branchAt y
  have hb_star_mem : b_star ∈ (Φ m₀).branches := (Φ m₀).branchAt_mem hy₀
  have hy_b_star : y ∈ b_star.toSet := (Φ m₀).mem_branchAt hy₀
  have hattach_all : ∀ m ≥ m₀, ∀ b' ∈ (Φ m).branches, y ∈ b'.toSet → b' ≠ b_star →
      AttachRel b' b_star := by
    intro m hm b' hb' hyb' hne
    have hnot_ep : y ∉ b_star.endpoints := by
      intro hy_ep
      by_cases hrt : b_star = (Φ m₀).root
      · rw [hrt, hroot m₀, ← hroot m] at hy_ep
        exact Set.disjoint_left.mp
          ((Φ m).seg1 b' hb' (fun h ↦ hne (hrt ▸ hroot m₀ ▸ hroot m ▸ h))) hy_ep hyb'
      · obtain ⟨⟨p, b₁⟩, ⟨hp_ep, hb1_mem, hb1_ne, hp_in1⟩, hp_uniq⟩ :=
          (Φ m₀).seg3 b_star hb_star_mem hrt
        have h_yp : y ≠ p := by
          intro hyp; subst hyp
          have har1 : AttachRel b_star b₁ := ⟨hb1_ne.symm, ⟨y, hp_ep, hp_in1⟩⟩
          have har2 := (Φ m₀).branchAt_attachRel_of_mem hy₀ hb1_mem hp_in1 hb1_ne
          exact hb1_ne ((Φ m₀).attachRelStar_antisymm
            (Relation.ReflTransGen.single ⟨hb1_mem, hb_star_mem, har2⟩)
            (Relation.ReflTransGen.single ⟨hb_star_mem, hb1_mem, har1⟩))
        rcases (Φ m).seg2 b_star (hmono_le hm hb_star_mem) b' hb' hne.symm
            ⟨y, hy_b_star, hyb'⟩ with ⟨z, hcap, hz1 | hz2⟩
        · have hyz : y = z := by
            have := hcap ▸ Set.mem_inter hy_b_star hyb'; simpa using this
          obtain ⟨_, _, h_m0_uniq⟩ := (Φ m).seg3 b_star (hmono_le hm hb_star_mem)
            (fun h ↦ hrt (hroot m₀ ▸ hroot m ▸ h))
          have h_pair1 : (y, b') = (p, b₁) := by
            have h1 := h_m0_uniq (y, b') ⟨hy_ep, hb', hne, hyb'⟩
            have h2 := h_m0_uniq (p, b₁)
              ⟨hp_ep, hmono_le hm hb1_mem, hb1_ne, hp_in1⟩
            exact h1.trans h2.symm
          exact h_yp (congrArg Prod.fst h_pair1)
        · have hyz : y = z := by
            have := hcap ▸ Set.mem_inter hy_b_star hyb'; simpa using this
          exact False.elim (hz2.2 (hyz ▸ hy_ep))
    rcases (Φ m).seg2 b' hb' b_star (hmono_le hm hb_star_mem) hne
        ⟨y, hyb', hy_b_star⟩ with ⟨z, hcap, hz1 | hz2⟩
    · have hyz : y = z := by
        have := hcap ▸ Set.mem_inter hyb' hy_b_star; simpa using this
      exact ⟨hne, ⟨y, hyz ▸ hz1.1, hy_b_star⟩⟩
    · have hyz : y = z := by
        have := hcap ▸ Set.mem_inter hyb' hy_b_star; simpa using this
      exact False.elim (hnot_ep (hyz ▸ hz2.1))
  refine ⟨fun m hm ↦ ?_, ?_⟩
  · have hym : y ∈ (Φ m).im :=
      SegmentTree.mem_im_iff.mpr ⟨b_star, hmono_le hm hb_star_mem, hy_b_star⟩
    exact (Φ m).branchAt_eq_of_spec hym (hmono_le hm hb_star_mem) hy_b_star (hattach_all m hm)
  · have hylim : y ∈ Φ_lim.im :=
      SegmentTree.mem_im_iff.mpr
        ⟨b_star, hlim_branches ▸ Set.mem_iUnion.mpr ⟨m₀, hb_star_mem⟩, hy_b_star⟩
    refine Φ_lim.branchAt_eq_of_spec hylim
      (hlim_branches ▸ Set.mem_iUnion.mpr ⟨m₀, hb_star_mem⟩) hy_b_star fun b' hb' hyb' hne ↦ ?_
    rw [hlim_branches, Set.mem_iUnion] at hb'
    obtain ⟨m, hm⟩ := hb'
    exact hattach_all (max m₀ m) (le_max_left _ _) b' (hmono_le (le_max_right _ _) hm) hyb' hne

/-- **`Lemma \ref{isdyn}` (`DTLR2.tex:1020–1086`)**: given a sequence `(Ω_seq m)_{m ∈ ℕ}` of
finite dynamic sequences where each `Ω_seq (m + 1)` is a `(1 / 2) ^ (m + 1)`-dense extension of
`Ω_seq m` preserving `omega` on old balls, there exists a limit dynamic sequence `Ω_lim` whose
trees `Ω_lim.Theta n` are the unions `treeUnion` (with `IsStrongDenseSeq` for every `n`), whose
maps `f` and `omega` agree with the uniform / pointwise limits of `Ω_seq m`, and whose `Phi n`
branches are `⋃ m, ((Ω_seq m).Phi n).branches`. -/
theorem dynamicSequence_limit {W : Type*} {R : W → W → Prop} {g : W → W}
    (Ω_seq : ℕ → DynamicSequence W R g)
    (hfin : ∀ m, (Ω_seq m).IsFinite)
    (hdense : ∀ m n, IsStrongEpsDense R ((Ω_seq m).Theta n) ((Ω_seq (m + 1)).Theta n)
      (Ω_seq (m + 1)).omega ((1 / 2 : ℝ) ^ (m + 1)))
    (hω_old : ∀ m n, ∀ B ∈ ((Ω_seq m).Theta n).balls,
      (Ω_seq (m + 1)).omega B = (Ω_seq m).omega B)
    (hext : ∀ m n, IsEpsExtension ((Ω_seq m).Theta n) ((Ω_seq m).Theta (n + 1))
      ((Ω_seq m).Phi n) (Ω_seq m).f ((Ω_seq m).f_ n) ((Ω_seq m).iota n)
      ((Ω_seq (m + 1)).Theta n) ((Ω_seq (m + 1)).Theta (n + 1))
      ((Ω_seq (m + 1)).Phi n) (Ω_seq (m + 1)).f ((Ω_seq (m + 1)).f_ n)
      ((Ω_seq (m + 1)).iota n) ((1 / 2 : ℝ) ^ (m + 1))) :
    ∃ Ω_lim : DynamicSequence W R g,
      (∀ n, (Ω_lim.Theta n).balls = ⋃ m, ((Ω_seq m).Theta n).balls) ∧
      (∀ n, (Ω_lim.Theta n).root = ((Ω_seq 0).Theta n).root) ∧
      (∀ n, IsStrongDenseSeq R (fun m ↦ (Ω_seq m).Theta n) Ω_lim.omega) ∧
      (∀ m n, ∀ B ∈ ((Ω_seq m).Theta n).balls, Ω_lim.omega B = (Ω_seq m).omega B) ∧
      (∀ m n, ∀ B ∈ ((Ω_seq m).Theta n).balls, Ω_lim.f_ n B = (Ω_seq m).f_ n B) ∧
      (∀ m n, ∀ b ∈ ((Ω_seq m).Phi n).branches, Ω_lim.iota n b = (Ω_seq m).iota n b) ∧
      (∀ n, ∀ x ∈ closure ((Ω_seq 0).Theta n).root.toSet,
        Filter.Tendsto (fun m ↦ (Ω_seq m).f x) Filter.atTop (nhds (Ω_lim.f x))) := by
  classical
  have hTheta_mono : ∀ n m, ((Ω_seq m).Theta n).balls ⊆ ((Ω_seq (m + 1)).Theta n).balls :=
    fun n m ↦ (hext m n).theta0_sub
  have hTheta_mono_le : ∀ n {a b}, a ≤ b →
      ((Ω_seq a).Theta n).balls ⊆ ((Ω_seq b).Theta n).balls := by
    intro n a b hab
    induction hab with
    | refl => exact Set.Subset.rfl
    | step _ ih => exact ih.trans (hTheta_mono n _)
  have hTheta_root : ∀ n m, ((Ω_seq m).Theta n).root = ((Ω_seq 0).Theta n).root := by
    intro n m
    induction m with
    | zero => rfl
    | succ m ih => exact (hext m n).theta0_root.trans ih
  have hPhi_mono : ∀ n m, ((Ω_seq m).Phi n).branches ⊆ ((Ω_seq (m + 1)).Phi n).branches :=
    fun n m ↦ (hext m n).phi1_sub
  have hPhi_mono_le : ∀ n {a b}, a ≤ b →
      ((Ω_seq a).Phi n).branches ⊆ ((Ω_seq b).Phi n).branches := by
    intro n a b hab
    induction hab with
    | refl => exact Set.Subset.rfl
    | step _ ih => exact ih.trans (hPhi_mono n _)
  have hPhi_root : ∀ n m, ((Ω_seq m).Phi n).root = ((Ω_seq 0).Phi n).root := by
    intro n m
    induction m with
    | zero => rfl
    | succ m ih => exact (hext m n).phi1_root.trans ih
  have hω_stable : ∀ {n a b}, a ≤ b → ∀ B ∈ ((Ω_seq a).Theta n).balls,
      (Ω_seq b).omega B = (Ω_seq a).omega B := by
    intro n a b hab B hB
    induction hab with
    | refl => rfl
    | @step m hm ih =>
      rw [hω_old m n B (hTheta_mono_le n hm hB), ih]
  have hf_stable : ∀ {n a b}, a ≤ b → ∀ B ∈ ((Ω_seq a).Theta n).balls,
      (Ω_seq b).f_ n B = (Ω_seq a).f_ n B := by
    intro n a b hab B hB
    induction hab with
    | refl => rfl
    | @step m hm ih =>
      rw [(hext m n).etm1 B (hTheta_mono_le n hm hB), ih]
  have hiota_stable : ∀ {n a b}, a ≤ b → ∀ b_seg ∈ ((Ω_seq a).Phi n).branches,
      (Ω_seq b).iota n b_seg = (Ω_seq a).iota n b_seg := by
    intro n a b hab b_seg hb_seg
    induction hab with
    | refl => rfl
    | @step m hm ih =>
      rw [(hext m n).iota_eq b_seg (hPhi_mono_le n hm hb_seg), ih]
  let ω_lim (B : OpenBall) : W :=
    if h : ∃ p : ℕ × ℕ, B ∈ ((Ω_seq p.1).Theta p.2).balls then
      (Ω_seq h.choose.1).omega B
    else (Ω_seq 0).omega B
  have hω_lim_eq : ∀ m n, ∀ B ∈ ((Ω_seq m).Theta n).balls, ω_lim B = (Ω_seq m).omega B := by
    intro m n B hB
    have hex : ∃ p : ℕ × ℕ, B ∈ ((Ω_seq p.1).Theta p.2).balls := ⟨(m, n), hB⟩
    dsimp only [ω_lim]; rw [dite_eq_left hex]
    have hn_eq : hex.choose.2 = n := by
      by_contra hne
      have h1 : B.center ∈ closure ((Ω_seq 0).Theta hex.choose.2).root.toSet := by
        rw [← hTheta_root hex.choose.2 hex.choose.1]
        exact subset_closure (((Ω_seq hex.choose.1).Theta hex.choose.2).subset_root B
          hex.choose_spec B.center_mem_toSet)
      have h2 : B.center ∈ closure ((Ω_seq 0).Theta n).root.toSet := by
        rw [← hTheta_root n m]
        exact subset_closure (((Ω_seq m).Theta n).subset_root B hB B.center_mem_toSet)
      exact Set.disjoint_left.mp ((Ω_seq 0).root_disjoint _ _ hne) h1 h2
    let k := max hex.choose.1 m
    have h1 := hω_stable (le_max_left hex.choose.1 m) B (hn_eq ▸ hex.choose_spec)
    have h2 := hω_stable (le_max_right hex.choose.1 m) B hB
    rw [← h1, h2]
  have hdiam_bound : ∀ n m, ∀ B ∈ ((Ω_seq (m + 1)).Theta n).balls \ ((Ω_seq m).Theta n).balls,
      B.diam < (1 / 2 : ℝ) ^ m := by
    intro n m B hB
    exact ((hdense m n).2.2 B hB).trans
      (pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (Nat.lt_succ_self m))
  let Θ_lim (n : ℕ) : OpenBallTree :=
    treeUnion (fun m ↦ (Ω_seq m).Theta n) (hTheta_mono n) (hTheta_root n)
      (hfin 0 n) (fun m ↦ hfin (m + 1) n) (hdiam_bound n)
  have hdense_seq : ∀ n, IsStrongDenseSeq R (fun m ↦ (Ω_seq m).Theta n) ω_lim := by
    intro n
    refine ⟨hTheta_mono n, hTheta_root n, hfin 0 n, fun m ↦ ?_, fun B₁ h1 B₂ h2 hsub ↦ ?_⟩
    · refine ⟨hfin (m + 1) n, fun hfin_m1 x hx₀ hx₁ w hw ↦ ?_, hdiam_bound n m⟩
      have hEq_min : ω_lim (((Ω_seq (m + 1)).Theta n).minBallOfFinite hfin_m1 x hx₁) =
          (Ω_seq (m + 1)).omega (((Ω_seq (m + 1)).Theta n).minBallOfFinite hfin_m1 x hx₁) :=
        hω_lim_eq (m + 1) n _ (by
          rw [OpenBallTree.minBallOfFinite_eq_minBall]
          exact (((Ω_seq (m + 1)).Theta n).minBall_mem_ancestors _).1)
      rw [hEq_min] at hw
      obtain ⟨B, hB, hωB, hsubB⟩ := (hdense m n).2.1 hfin_m1 x hx₀ hx₁ w hw
      refine ⟨B, hB, (hω_lim_eq (m + 1) n B hB).trans hωB,
        hsubB.trans (Metric.ball_subset_ball ?_)⟩
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ m)
    · rw [mem_treeUnion_iff] at h1 h2
      obtain ⟨m₁, hm1⟩ := h1
      obtain ⟨m₂, hm2⟩ := h2
      let m := max m₁ m₂
      have hm1' := hTheta_mono_le n (le_max_left m₁ m₂) hm1
      have hm2' := hTheta_mono_le n (le_max_right m₁ m₂) hm2
      rw [hω_lim_eq m n B₁ hm1', hω_lim_eq m n B₂ hm2']
      exact (Ω_seq m).omega_cont n B₁ hm1' B₂ hm2' hsub
  let Φ_lim (n : ℕ) : SegmentTree :=
    { branches := ⋃ m, ((Ω_seq m).Phi n).branches
      root := ((Ω_seq 0).Phi n).root
      root_mem := Set.mem_iUnion.mpr ⟨0, ((Ω_seq 0).Phi n).root_mem⟩
      seg1 := fun b hb hne ↦ by
        rw [Set.mem_iUnion] at hb
        obtain ⟨m, hm⟩ := hb
        rw [← hPhi_root n m] at hne ⊢
        exact ((Ω_seq m).Phi n).seg1 b hm hne
      seg2 := fun b₀ hb₀ b₁ hb₁ hne hinter ↦ by
        rw [Set.mem_iUnion] at hb₀ hb₁
        obtain ⟨m₀, hm₀⟩ := hb₀
        obtain ⟨m₁, hm₁⟩ := hb₁
        let m := max m₀ m₁
        exact ((Ω_seq m).Phi n).seg2 b₀ (hPhi_mono_le n (le_max_left _ _) hm₀)
          b₁ (hPhi_mono_le n (le_max_right _ _) hm₁) hne hinter
      seg3 := fun b hb hne ↦ by
        rw [Set.mem_iUnion] at hb
        obtain ⟨m₀, hm₀⟩ := hb
        have hne_m0 : b ≠ ((Ω_seq m₀).Phi n).root := by rwa [hPhi_root n m₀]
        obtain ⟨⟨p, b'⟩, ⟨hp1, hp2, hp3, hp4⟩, huniq⟩ := ((Ω_seq m₀).Phi n).seg3 b hm₀ hne_m0
        refine ⟨(p, b'), ⟨hp1, Set.mem_iUnion.mpr ⟨m₀, hp2⟩, hp3, hp4⟩, ?_⟩
        rintro ⟨q, b₂⟩ ⟨hq1, hq2, hq3, hq4⟩
        rw [Set.mem_iUnion] at hq2
        obtain ⟨m₁, hm₁⟩ := hq2
        let m := max m₀ m₁
        obtain ⟨_, _, h_uniq_m⟩ := ((Ω_seq m).Phi n).seg3 b
          (hPhi_mono_le n (le_max_left _ _) hm₀) (by rwa [hPhi_root n m])
        have h1 := h_uniq_m (q, b₂) ⟨hq1, hPhi_mono_le n (le_max_right _ _) hm₁, hq3, hq4⟩
        have h2 := h_uniq_m (p, b') ⟨hp1, hPhi_mono_le n (le_max_left _ _) hp2, hp3, hp4⟩
        exact h1.trans h2.symm
      seg4 := by
        rintro ⟨seq, hseq_mem, hseq_att⟩
        have h0 := hseq_mem 0
        rw [Set.mem_iUnion] at h0
        obtain ⟨m₀, hm0⟩ := h0
        have h_stay : ∀ k, seq k ∈ ((Ω_seq m₀).Phi n).branches := by
          intro k
          induction k with
          | zero => exact hm0
          | succ k ih =>
            have hne_rt : seq k ≠ ((Ω_seq m₀).Phi n).root := by
              intro hrt
              obtain ⟨hne, y, hy1, hy2⟩ := hseq_att k
              have hk1 := hseq_mem (k + 1)
              rw [Set.mem_iUnion] at hk1
              obtain ⟨m₁, hm1⟩ := hk1
              let m := max m₀ m₁
              rw [hrt, hPhi_root n m₀, ← hPhi_root n m] at hy1
              exact Set.disjoint_left.mp (((Ω_seq m).Phi n).seg1 _
                (hPhi_mono_le n (le_max_right _ _) hm1)
                (by rw [hPhi_root n m, ← hPhi_root n m₀, ← hrt]; exact hne.symm)) hy1 hy2
            obtain ⟨⟨p, b'⟩, ⟨hp1, hp2, hp3, hp4⟩, _⟩ := ((Ω_seq m₀).Phi n).seg3 (seq k) ih hne_rt
            obtain ⟨hne, y, hy1, hy2⟩ := hseq_att k
            have hk1 := hseq_mem (k + 1)
            rw [Set.mem_iUnion] at hk1
            obtain ⟨m₁, hm1⟩ := hk1
            let m := max m₀ m₁
            obtain ⟨_, _, h_uniq_m⟩ := ((Ω_seq m).Phi n).seg3 (seq k)
              (hPhi_mono_le n (le_max_left _ _) ih) (by rwa [hPhi_root n m, ← hPhi_root n m₀])
            have h1 := h_uniq_m (y, seq (k + 1))
              ⟨hy1, hPhi_mono_le n (le_max_right _ _) hm1, hne.symm, hy2⟩
            have h2 := h_uniq_m (p, b') ⟨hp1, hPhi_mono_le n (le_max_left _ _) hp2, hp3, hp4⟩
            have h_eq : seq (k + 1) = b' := congrArg Prod.snd (h1.trans h2.symm)
            rwa [h_eq]
        exact ((Ω_seq m₀).Phi n).seg4 ⟨seq, h_stay, hseq_att⟩ }
  let f_lim_ (n : ℕ) (B : OpenBall) : AxisSegment :=
    if h : ∃ m, B ∈ ((Ω_seq m).Theta n).balls then (Ω_seq h.choose).f_ n B
    else (Ω_seq 0).f_ n B
  have hf_lim__eq : ∀ m n, ∀ B ∈ ((Ω_seq m).Theta n).balls, f_lim_ n B = (Ω_seq m).f_ n B := by
    intro m n B hB
    have hex : ∃ k, B ∈ ((Ω_seq k).Theta n).balls := ⟨m, hB⟩
    dsimp only [f_lim_]; rw [dite_eq_left hex]
    let k := max hex.choose m
    have h1 := hf_stable (le_max_left hex.choose m) B hex.choose_spec
    have h2 := hf_stable (le_max_right hex.choose m) B hB
    rw [← h1, h2]
  let ι_lim (n : ℕ) (b : AxisSegment) : OpenBall :=
    if h : ∃ m, b ∈ ((Ω_seq m).Phi n).branches then (Ω_seq h.choose).iota n b
    else (Ω_seq 0).iota n b
  have hiota_lim_eq : ∀ m n, ∀ b ∈ ((Ω_seq m).Phi n).branches, ι_lim n b = (Ω_seq m).iota n b := by
    intro m n b hb
    have hex : ∃ k, b ∈ ((Ω_seq k).Phi n).branches := ⟨m, hb⟩
    dsimp only [ι_lim]; rw [dite_eq_left hex]
    let k := max hex.choose m
    have h1 := hiota_stable (le_max_left hex.choose m) b hex.choose_spec
    have h2 := hiota_stable (le_max_right hex.choose m) b hb
    rw [← h1, h2]
  -- Pointwise / uniform Cauchy convergence of `(Ω_seq m).f` on root closures
  have hf_dist_cl : ∀ n m, ∀ x ∈ closure ((Ω_seq 0).Theta n).root.toSet,
      dist ((Ω_seq (m + 1)).f x) ((Ω_seq m).f x) ≤ (1 / 2 : ℝ) ^ (m + 1) := by
    intro n m x hx
    have hf_cont_diff : ContinuousOn
        (fun y ↦ dist ((Ω_seq (m + 1)).f y) ((Ω_seq m).f y))
        (closure ((Ω_seq 0).Theta n).root.toSet) := by
      have h1 : ContinuousOn (Ω_seq (m + 1)).f (closure ((Ω_seq 0).Theta n).root.toSet) := by
        rw [← hTheta_root n (m + 1)]; exact (Ω_seq (m + 1)).f_cont_at n
      have h2 : ContinuousOn (Ω_seq m).f (closure ((Ω_seq 0).Theta n).root.toSet) := by
        rw [← hTheta_root n m]; exact (Ω_seq m).f_cont_at n
      exact fun y hy ↦ (h1 y hy).dist (h2 y hy)
    have hclosed : IsClosed
        {y ∈ closure ((Ω_seq 0).Theta n).root.toSet |
          dist ((Ω_seq (m + 1)).f y) ((Ω_seq m).f y) ≤ (1 / 2 : ℝ) ^ (m + 1)} :=
      hf_cont_diff.preimage_isClosed_of_isClosed isClosed_closure isClosed_Iic
    have hsub : ((Ω_seq 0).Theta n).root.toSet ⊆
        {y ∈ closure ((Ω_seq 0).Theta n).root.toSet |
          dist ((Ω_seq (m + 1)).f y) ((Ω_seq m).f y) ≤ (1 / 2 : ℝ) ^ (m + 1)} := by
      intro y hy
      refine ⟨subset_closure hy, ?_⟩
      rw [← hTheta_root n m] at hy
      exact ((hext m n).etm2 y hy).le
    exact (closure_minimal hsub hclosed hx).2
  have hf_cauchy : ∀ n, ∀ x ∈ closure ((Ω_seq 0).Theta n).root.toSet,
      CauchySeq (fun m ↦ (Ω_seq m).f x) := fun n x hx ↦
    cauchySeq_of_le_geometric (1 / 2) (1 / 2) (by norm_num) fun m ↦ by
      have h := hf_dist_cl n m x hx
      rw [dist_comm]
      simpa [pow_succ'] using h
  let f_lim (x : Plane) : Plane :=
    if x ∈ ⋃ n, closure ((Ω_seq 0).Theta n).root.toSet then
      Filter.limUnder Filter.atTop (fun m ↦ (Ω_seq m).f x)
    else x
  have hf_tendsto : ∀ n, ∀ x ∈ closure ((Ω_seq 0).Theta n).root.toSet,
      Filter.Tendsto (fun m ↦ (Ω_seq m).f x) Filter.atTop (nhds (f_lim x)) := by
    intro n x hx
    have hmem : x ∈ ⋃ k, closure ((Ω_seq 0).Theta k).root.toSet := Set.mem_iUnion.mpr ⟨n, hx⟩
    dsimp only [f_lim]; rw [ite_eq_left hmem]
    exact (hf_cauchy n x hx).tendsto_limUnder
  have hf_tail_dist : ∀ n M, ∀ x ∈ closure ((Ω_seq 0).Theta n).root.toSet,
      dist ((Ω_seq M).f x) (f_lim x) ≤ (1 / 2 : ℝ) ^ M := by
    intro n M x hx
    have h2 := dist_le_of_le_geometric_of_tendsto₀ (1 / 2 : ℝ) ((1 / 2 : ℝ) ^ (M + 1))
      (by norm_num) (f := fun k ↦ (Ω_seq (M + k)).f x) (a := f_lim x)
      (fun k ↦ by
        have hle := hf_dist_cl n (M + k) x hx
        rw [dist_comm]
        rwa [show ((1 / 2 : ℝ) ^ (M + k + 1)) = (1 / 2 : ℝ) ^ (M + 1) * (1 / 2 : ℝ) ^ k by ring]
          at hle)
      ((hf_tendsto n x hx).comp (by simpa [add_comm] using Filter.tendsto_add_atTop_nat M))
    exact h2.trans_eq (by rw [pow_succ]; ring)
  have hf_lim_cont : ContinuousOn f_lim (⋃ n, closure (Θ_lim n).root.toSet) := by
    have hEq : (⋃ n, closure (Θ_lim n).root.toSet) =
        ⋃ n, closure ((Ω_seq 0).Theta n).root.toSet := rfl
    rw [hEq]
    refine continuousOn_of_locallyFinite_disjoint _ (fun _ ↦ isClosed_closure)
      (Ω_seq 0).root_disjoint (locallyFinite_root_closures (Ω_seq 0)) f_lim fun n ↦ ?_
    rw [Metric.continuousOn_iff]
    intro x hx ε hε
    obtain ⟨M, hM⟩ :=
      exists_pow_lt_of_lt_one (by positivity : 0 < ε / 3) (by norm_num : (1 / 2 : ℝ) < 1)
    have hcont_M : ContinuousOn (Ω_seq M).f (closure ((Ω_seq 0).Theta n).root.toSet) := by
      rw [← hTheta_root n M]; exact (Ω_seq M).f_cont_at n
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.continuousOn_iff.mp hcont_M x hx (ε / 3) (by positivity)
    refine ⟨δ, hδ_pos, fun y hy hxy ↦ ?_⟩
    have hd_y := (hf_tail_dist n M y hy).trans_lt hM
    have hd_x := (hf_tail_dist n M x hx).trans_lt hM
    have hd_M := hδ_sub y hy hxy
    have htri1 := dist_triangle (f_lim y) ((Ω_seq M).f y) ((Ω_seq M).f x)
    have htri2 := dist_triangle (f_lim y) ((Ω_seq M).f x) (f_lim x)
    rw [dist_comm (f_lim y) ((Ω_seq M).f y)] at htri1
    linarith
  have hPhi_stay : ∀ {n m} {b₀ b₁ : AxisSegment},
      b₀ ∈ ((Ω_seq m).Phi n).branches →
      (Φ_lim n).AttachRelStar b₀ b₁ →
      b₁ ∈ ((Ω_seq m).Phi n).branches ∧ ((Ω_seq m).Phi n).AttachRelStar b₀ b₁ := by
    intro n m b₀ b₁ hb0 hrel
    induction hrel with
    | refl => exact ⟨hb0, Relation.ReflTransGen.refl⟩
    | @tail b b' _ hstep ih =>
      obtain ⟨hb_mem, hb_star⟩ := ih
      rcases hstep with ⟨_, hb'_lim, h_att⟩
      have hb_ne : b ≠ ((Ω_seq m).Phi n).root := by
        intro hrt
        obtain ⟨hne, y, hy1, hy2⟩ := h_att
        rw [hrt, hPhi_root n m] at hy1
        obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hb'_lim
        let M := max m k
        have hk' := hPhi_mono_le n (le_max_right m k) hk
        rw [← hPhi_root n M] at hy1
        exact Set.disjoint_left.mp (((Ω_seq M).Phi n).seg1 b' hk'
          (fun h ↦ hne (hrt ▸ hPhi_root n m ▸ hPhi_root n M ▸ h.symm))) hy1 hy2
      obtain ⟨⟨p, b_par⟩, ⟨hp1, hp2, hp3, hp4⟩, _⟩ := ((Ω_seq m).Phi n).seg3 b hb_mem hb_ne
      have ⟨hne, y, hy1, hy2⟩ := h_att
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hb'_lim
      let M := max m k
      obtain ⟨_, _, h_uniq⟩ := ((Ω_seq M).Phi n).seg3 b
        (hPhi_mono_le n (le_max_left m k) hb_mem) (by rwa [hPhi_root n M, ← hPhi_root n m])
      have h1 := h_uniq (y, b') ⟨hy1, hPhi_mono_le n (le_max_right m k) hk, hne.symm, hy2⟩
      have h2 := h_uniq (p, b_par) ⟨hp1, hPhi_mono_le n (le_max_left m k) hp2, hp3, hp4⟩
      have h_eq : b' = b_par := congrArg Prod.snd (h1.trans h2.symm)
      subst h_eq
      exact ⟨hp2, hb_star.tail ⟨hb_mem, hp2, h_att⟩⟩
  have htree_map : ∀ n, IsTreeMap f_lim (Θ_lim n) (Φ_lim n) (f_lim_ n) := by
    intro n
    refine ⟨hf_lim_cont.mono
      (subset_closure.trans (Set.subset_iUnion (fun k ↦ closure (Θ_lim k).root.toSet) n)),
      ?_, ?_, ?_, ?_⟩
    · refine ⟨fun B hB ↦ ?_, fun B₁ h1 B₂ h2 heq ↦ ?_, fun b hb ↦ ?_⟩
      · obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hB
        rw [hf_lim__eq m n B hm]
        exact Set.mem_iUnion.mpr ⟨m, ((Ω_seq m).tree_map n).bijOn.mapsTo hm⟩
      · obtain ⟨m₁, hm1⟩ := Set.mem_iUnion.mp h1
        obtain ⟨m₂, hm2⟩ := Set.mem_iUnion.mp h2
        let m := max m₁ m₂
        have hm1' := hTheta_mono_le n (le_max_left m₁ m₂) hm1
        have hm2' := hTheta_mono_le n (le_max_right m₁ m₂) hm2
        rw [hf_lim__eq m n B₁ hm1', hf_lim__eq m n B₂ hm2'] at heq
        exact ((Ω_seq m).tree_map n).bijOn.injOn hm1' hm2' heq
      · obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hb
        obtain ⟨B, hB, hfb⟩ := ((Ω_seq m).tree_map n).bijOn.surjOn hm
        exact ⟨B, Set.mem_iUnion.mpr ⟨m, hB⟩, (hf_lim__eq m n B hB).trans hfb⟩
    · intro B₁ h1 B₂ h2
      obtain ⟨m₁, hm1⟩ := Set.mem_iUnion.mp h1
      obtain ⟨m₂, hm2⟩ := Set.mem_iUnion.mp h2
      let m := max m₁ m₂
      have hm1' := hTheta_mono_le n (le_max_left m₁ m₂) hm1
      have hm2' := hTheta_mono_le n (le_max_right m₁ m₂) hm2
      rw [hf_lim__eq m n B₁ hm1', hf_lim__eq m n B₂ hm2',
        ((Ω_seq m).tree_map n).order_iso B₁ hm1' B₂ hm2']
      constructor
      · exact fun h ↦ Relation.ReflTransGen.mono (fun _ _ hstep ↦
          ⟨Set.mem_iUnion.mpr ⟨m, hstep.1⟩, Set.mem_iUnion.mpr ⟨m, hstep.2.1⟩, hstep.2.2⟩) _ _ h
      · intro hrel
        exact (hPhi_stay (((Ω_seq m).tree_map n).bijOn.mapsTo hm2') hrel).2
    · intro x hx
      let B₀ := (Θ_lim n).minBall x hx
      have hB₀_mem := ((Θ_lim n).minBall_mem_ancestors hx).1
      obtain ⟨M₀, hM0⟩ := Set.mem_iUnion.mp hB₀_mem
      have hB₀_min : ∀ m ≥ M₀, ((Ω_seq m).Theta n).minBall x
          (((Ω_seq m).Theta n).mem_dom_of_finite (hfin m n)
            ((hTheta_root n m).symm ▸ hx.1)) = B₀ := by
        intro m hm
        have hm_ball : B₀ ∈ ((Ω_seq m).Theta n).balls := hTheta_mono_le n hm hM0
        refine ((Ω_seq m).Theta n).minBall_eq_of_subset_and_mem _
          ⟨hm_ball, ((Θ_lim n).minBall_mem_ancestors hx).2⟩ ?_
        intro D ⟨hD, hxD⟩
        exact (Θ_lim n).minBall_subset_of_mem_ancestors hx ⟨Set.mem_iUnion.mpr ⟨m, hD⟩, hxD⟩
      let b₀ := (Ω_seq M₀).f_ n B₀
      have hb₀_mem : b₀ ∈ (Φ_lim n).branches :=
        Set.mem_iUnion.mpr ⟨M₀, ((Ω_seq M₀).tree_map n).bijOn.mapsTo hM0⟩
      have hfx_m : ∀ m ≥ M₀, (Ω_seq m).f x ∈ b₀.toSet := by
        intro m hm
        have hx_m : x ∈ ((Ω_seq m).Theta n).dom :=
          ((Ω_seq m).Theta n).mem_dom_of_finite (hfin m n) ((hTheta_root n m).symm ▸ hx.1)
        have hcomm := ((Ω_seq m).tree_map n).commutes_dom x hx_m
        rw [hB₀_min m hm, hf_stable hm B₀ hM0] at hcomm
        have hmem := ((Ω_seq m).Phi n).mem_branchAt (((Ω_seq m).tree_map n).maps_dom x hx_m)
        rwa [hcomm] at hmem
      have hfx_b₀ : f_lim x ∈ b₀.toSet :=
        b₀.isClosed_toSet.mem_of_tendsto (hf_tendsto n x (subset_closure hx.1))
          (Filter.eventually_atTop.mpr ⟨M₀, hfx_m⟩)
      exact SegmentTree.mem_im_iff.mpr ⟨b₀, hb₀_mem, hfx_b₀⟩
    · intro x hx
      let B₀ := (Θ_lim n).minBall x hx
      have hB₀_mem := ((Θ_lim n).minBall_mem_ancestors hx).1
      obtain ⟨M₀, hM0⟩ := Set.mem_iUnion.mp hB₀_mem
      have hB₀_min : ∀ m ≥ M₀, ((Ω_seq m).Theta n).minBall x
          (((Ω_seq m).Theta n).mem_dom_of_finite (hfin m n)
            ((hTheta_root n m).symm ▸ hx.1)) = B₀ := by
        intro m hm
        refine ((Ω_seq m).Theta n).minBall_eq_of_subset_and_mem _
          ⟨hTheta_mono_le n hm hM0, ((Θ_lim n).minBall_mem_ancestors hx).2⟩ ?_
        intro D ⟨hD, hxD⟩
        exact (Θ_lim n).minBall_subset_of_mem_ancestors hx ⟨Set.mem_iUnion.mpr ⟨m, hD⟩, hxD⟩
      let b₀ := (Ω_seq M₀).f_ n B₀
      let C₀ := (Ω_seq M₀).iota n b₀
      have hb₀_mem0 : b₀ ∈ ((Ω_seq M₀).Phi n).branches :=
        ((Ω_seq M₀).tree_map n).bijOn.mapsTo hM0
      have hb₀_mem : b₀ ∈ (Φ_lim n).branches := Set.mem_iUnion.mpr ⟨M₀, hb₀_mem0⟩
      have hfx_m : ∀ m ≥ M₀, (Ω_seq m).f x ∈ b₀.toSet := by
        intro m hm
        have hx_m : x ∈ ((Ω_seq m).Theta n).dom :=
          ((Ω_seq m).Theta n).mem_dom_of_finite (hfin m n) ((hTheta_root n m).symm ▸ hx.1)
        have hcomm := ((Ω_seq m).tree_map n).commutes_dom x hx_m
        rw [hB₀_min m hm, hf_stable hm B₀ hM0] at hcomm
        have hmem := ((Ω_seq m).Phi n).mem_branchAt (((Ω_seq m).tree_map n).maps_dom x hx_m)
        rwa [hcomm] at hmem
      have hfx_b₀ : f_lim x ∈ b₀.toSet :=
        b₀.isClosed_toSet.mem_of_tendsto (hf_tendsto n x (subset_closure hx.1))
          (Filter.eventually_atTop.mpr ⟨M₀, hfx_m⟩)
      let M' := max M₀ 2
      have hM0_M' : M₀ ≤ M' := le_max_left _ _
      have h2_M' : 2 ≤ M' := le_max_right _ _
      have hC₀_mem' : C₀ ∈ ((Ω_seq M').Theta (n + 1)).balls := by
        dsimp only [C₀]
        rw [← hiota_stable hM0_M' b₀ hb₀_mem0]
        exact ((Ω_seq M').embedded n).iota_mem_balls (hPhi_mono_le n hM0_M' hb₀_mem0)
      have hmin_fx_m : ∀ m ≥ M₀,
          ((Ω_seq m).Theta (n + 1)).minBall ((Ω_seq m).f x)
            (((Ω_seq m).Theta (n + 1)).mem_dom_of_finite (hfin m (n + 1))
              ((Ω_seq m).maps_root_of_finite (hfin m) n
                ((hTheta_root n m).symm ▸ hx.1))) = C₀ := by
        intro m hm
        have hx_m : x ∈ ((Ω_seq m).Theta n).dom :=
          ((Ω_seq m).Theta n).mem_dom_of_finite (hfin m n) ((hTheta_root n m).symm ▸ hx.1)
        have hfx_im := ((Ω_seq m).tree_map n).maps_dom x hx_m
        have hcomm_e := ((Ω_seq m).embedded n).commutes ((Ω_seq m).f x) hfx_im
        rw [((Ω_seq m).tree_map n).commutes_dom x hx_m, hB₀_min m hm,
          hf_stable hm B₀ hM0, hiota_stable hm b₀ hb₀_mem0] at hcomm_e
        exact hcomm_e
      have hfM'_mem_C₀ : (Ω_seq M').f x ∈ C₀.toSet := by
        rw [← hmin_fx_m M' hM0_M']
        exact (((Ω_seq M').Theta (n + 1)).minBall_mem_ancestors _).2
      let d₀ : ℝ := distToBoundary ((Ω_seq M').f x) C₀
      have hd₀_pos : 0 < d₀ := distToBoundary_pos_iff.mpr hfM'_mem_C₀
      have hgeom : ∀ k : ℕ, dist ((Ω_seq (M' + k)).f x) ((Ω_seq M').f x) ≤
          (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ) ^ k) * d₀ := by
        intro k
        induction k with
        | zero => simp
        | @succ k ih =>
          have hMk : M₀ ≤ M' + k := hM0_M'.trans (Nat.le_add_right _ _)
          have hfx_root : (Ω_seq (M' + k)).f x ∈ ((Ω_seq (M' + k)).Theta (n + 1)).root.toSet :=
            (Ω_seq (M' + k)).maps_root_of_finite (hfin (M' + k)) n
              ((hTheta_root n (M' + k)).symm ▸ hx.1)
          have hstep := (hext (M' + k) n).etm3 (hfin (M' + k) (n + 1)) x
            ((hTheta_root n (M' + k)).symm ▸ hx.1) hfx_root
          rw [OpenBallTree.minBallOfFinite_eq_minBall, hmin_fx_m (M' + k) hMk] at hstep
          have hdb_le : distToBoundary ((Ω_seq (M' + k)).f x) C₀ ≤ (3 / 2 : ℝ) * d₀ := by
            have h1 := (abs_le.mp (abs_distToBoundary_sub_le
              ((Ω_seq (M' + k)).f x) ((Ω_seq M').f x) C₀)).2
            have h2 : (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ) ^ k) * d₀ ≤ (1 / 2 : ℝ) * d₀ := by
              have hpow : 0 ≤ (1 / 2 : ℝ) ^ k := by positivity
              nlinarith
            linarith
          have hpow_le : (1 / 2 : ℝ) ^ (M' + k + 1) ≤ (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ k := by
            rw [show (1 / 2 : ℝ) ^ (M' + k + 1) = (1 / 2 : ℝ) ^ (M' + 1) * (1 / 2 : ℝ) ^ k by ring]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have h3 : (3 : ℕ) ≤ M' + 1 := by omega
            have hpow3 : (1 / 2 : ℝ) ^ (M' + 1) ≤ (1 / 2 : ℝ) ^ 3 :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) h3
            norm_num at hpow3 ⊢
            exact hpow3
          have hstep_bd : dist ((Ω_seq (M' + (k + 1))).f x) ((Ω_seq (M' + k)).f x) ≤
              (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k * d₀ := by
            have h_mul1 : (1 / 2 : ℝ) ^ (M' + k + 1) *
                distToBoundary ((Ω_seq (M' + k)).f x) C₀ ≤
                (1 / 2 : ℝ) ^ (M' + k + 1) * ((3 / 2 : ℝ) * d₀) :=
              mul_le_mul_of_nonneg_left hdb_le (by positivity)
            have h_mul2 : (1 / 2 : ℝ) ^ (M' + k + 1) * ((3 / 2 : ℝ) * d₀) ≤
                ((1 / 8 : ℝ) * (1 / 2 : ℝ) ^ k) * ((3 / 2 : ℝ) * d₀) :=
              mul_le_mul_of_nonneg_right hpow_le (by positivity)
            have h_three : ((1 / 8 : ℝ) * (1 / 2 : ℝ) ^ k) * ((3 / 2 : ℝ) * d₀) ≤
                (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k * d₀ := by
              have : 0 ≤ (1 / 2 : ℝ) ^ k * d₀ := by positivity
              nlinarith
            exact ((hstep.le.trans h_mul1).trans h_mul2).trans h_three
          have htri := dist_triangle ((Ω_seq (M' + (k + 1))).f x)
            ((Ω_seq (M' + k)).f x) ((Ω_seq M').f x)
          have heq_alg : (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ) ^ (k + 1)) * d₀ =
              (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ) ^ k) * d₀ + (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k * d₀ := by
            rw [pow_succ]; ring
          linarith
      have hlim_dist : dist (f_lim x) ((Ω_seq M').f x) ≤ (1 / 2 : ℝ) * d₀ := by
        refine isClosed_le continuous_id continuous_const |>.mem_of_tendsto
          (((hf_tendsto n x (subset_closure hx.1)).comp
            (by simpa [add_comm] using Filter.tendsto_add_atTop_nat M')).dist
            tendsto_const_nhds) ?_
        filter_upwards with k
        change dist ((Ω_seq (k + M')).f x) ((Ω_seq M').f x) ≤ (1 / 2 : ℝ) * d₀
        rw [add_comm k M']
        refine (hgeom k).trans ?_
        have : 0 ≤ (1 / 2 : ℝ) ^ k := by positivity
        nlinarith
      have hfx_C₀ : f_lim x ∈ C₀.toSet := by
        rw [OpenBall.mem_toSet]
        dsimp only [d₀] at hlim_dist hd₀_pos
        rw [distToBoundary_def] at hlim_dist hd₀_pos
        have htri := dist_triangle (f_lim x) ((Ω_seq M').f x) C₀.center
        linarith
      have hyim : f_lim x ∈ (Φ_lim n).im :=
        SegmentTree.mem_im_iff.mpr ⟨b₀, hb₀_mem, hfx_b₀⟩
      rw [hf_lim__eq M₀ n B₀ hM0]
      refine (Φ_lim n).branchAt_eq_of_spec hyim hb₀_mem hfx_b₀ fun b₁ hb1 hfx_1 hne ↦ ?_
      obtain ⟨m₁, hm1⟩ := Set.mem_iUnion.mp hb1
      let m := max M₀ m₁
      have hb0_m : b₀ ∈ ((Ω_seq m).Phi n).branches := hPhi_mono_le n (le_max_left _ _) hb₀_mem0
      have hb1_m : b₁ ∈ ((Ω_seq m).Phi n).branches := hPhi_mono_le n (le_max_right _ _) hm1
      rcases ((Ω_seq m).Phi n).attachRel_or_symm_of_mem_inter hb1_m hb0_m hne hfx_1 hfx_b₀
          with h | h
      · exact h.1
      · exfalso
        have hss_iota := ((Ω_seq m).embedded n).iota_ssubset_of_attachRel
          ((Ω_seq m).injOn_iota n) hb0_m hb1_m h.1
        rw [hiota_stable (le_max_left M₀ m₁) b₀ hb₀_mem0] at hss_iota
        have hfx_im_m : f_lim x ∈ ((Ω_seq m).Phi n).im :=
          SegmentTree.mem_im_iff.mpr ⟨b₁, hb1_m, hfx_1⟩
        have hbr := ((Ω_seq m).Phi n).branchAt_eq_of_attach hb1_m hb0_m h.1 hfx_1 hfx_b₀
        have hcomm_m := ((Ω_seq m).embedded n).commutes (f_lim x) hfx_im_m
        rw [hbr] at hcomm_m
        have hC₀_m : C₀ ∈ ((Ω_seq m).Theta (n + 1)).balls := by
          dsimp only [C₀]
          rw [← hiota_stable (le_max_left M₀ m₁) b₀ hb₀_mem0]
          exact ((Ω_seq m).embedded n).iota_mem_balls hb0_m
        have hsub_min := ((Ω_seq m).Theta (n + 1)).minBall_subset_of_mem_ancestors
          (((Ω_seq m).embedded n).im_subset hfx_im_m) ⟨hC₀_m, hfx_C₀⟩
        rw [hcomm_m] at hsub_min
        exact hss_iota.not_subset hsub_min
  have hemb_lim : ∀ n, IsEmbedded (Φ_lim n) (Θ_lim (n + 1)) (ι_lim n) := by
    intro n
    have him_sub : (Φ_lim n).im ⊆ (Θ_lim (n + 1)).dom := by
      intro y hy
      rw [SegmentTree.mem_im_iff] at hy
      obtain ⟨b, hb, hyb⟩ := hy
      obtain ⟨m₀, hm0⟩ := Set.mem_iUnion.mp hb
      have hy0 : y ∈ ((Ω_seq m₀).Phi n).im := SegmentTree.mem_im_iff.mpr ⟨b, hm0, hyb⟩
      obtain ⟨hstab_br, _⟩ := union_branchAt_stable (hPhi_mono n) (hPhi_root n) (Φ_lim n)
        rfl rfl hy0
      let b_star := ((Ω_seq m₀).Phi n).branchAt y
      let C_star := (Ω_seq m₀).iota n b_star
      have hb_star_mem : b_star ∈ ((Ω_seq m₀).Phi n).branches :=
        ((Ω_seq m₀).Phi n).branchAt_mem hy0
      have hC_star_mem : C_star ∈ (Θ_lim (n + 1)).balls :=
        Set.mem_iUnion.mpr ⟨m₀, ((Ω_seq m₀).embedded n).iota_mem_balls hb_star_mem⟩
      have hy_C_star : y ∈ C_star.toSet := by
        dsimp only [C_star]
        rw [← ((Ω_seq m₀).embedded n).commutes y hy0]
        exact (((Ω_seq m₀).Theta (n + 1)).minBall_mem_ancestors
          (((Ω_seq m₀).embedded n).im_subset hy0)).2
      refine ⟨(Θ_lim (n + 1)).subset_root C_star hC_star_mem hy_C_star, ?_⟩
      have hanc_sub : (Θ_lim (n + 1)).ancestors y ⊆
          {D ∈ (Θ_lim (n + 1)).balls | C_star.toSet ⊆ D.toSet} := by
        intro D ⟨hD, hyD⟩
        refine ⟨hD, ?_⟩
        obtain ⟨m₁, hm1⟩ := Set.mem_iUnion.mp hD
        let m := max m₀ m₁
        have hy_m : y ∈ ((Ω_seq m).Phi n).im :=
          SegmentTree.mem_im_iff.mpr
            ⟨b, hPhi_mono_le n (le_max_left _ _) hm0, hyb⟩
        have hmin_eq := ((Ω_seq m).embedded n).commutes y hy_m
        rw [hstab_br m (le_max_left _ _), hiota_stable (le_max_left m₀ m₁) b_star hb_star_mem]
          at hmin_eq
        have hsub := ((Ω_seq m).Theta (n + 1)).minBall_subset_of_mem_ancestors
          (((Ω_seq m).embedded n).im_subset hy_m)
          ⟨hTheta_mono_le (n + 1) (le_max_right _ _) hm1, hyD⟩
        rwa [hmin_eq] at hsub
      exact (Θ_lim (n + 1)).supersets_finite.subset hanc_sub
    refine ⟨him_sub, fun y hy ↦ ?_, fun b hb B hB hss ↦ ?_⟩
    · rw [SegmentTree.mem_im_iff] at hy
      obtain ⟨b, hb, hyb⟩ := hy
      obtain ⟨m₀, hm0⟩ := Set.mem_iUnion.mp hb
      have hy0 : y ∈ ((Ω_seq m₀).Phi n).im := SegmentTree.mem_im_iff.mpr ⟨b, hm0, hyb⟩
      obtain ⟨hstab_br, hlim_br⟩ := union_branchAt_stable (hPhi_mono n) (hPhi_root n) (Φ_lim n)
        rfl rfl hy0
      let b_star := ((Ω_seq m₀).Phi n).branchAt y
      have hb_star_mem : b_star ∈ ((Ω_seq m₀).Phi n).branches :=
        ((Ω_seq m₀).Phi n).branchAt_mem hy0
      rw [hlim_br, hiota_lim_eq m₀ n b_star hb_star_mem]
      refine (Θ_lim (n + 1)).minBall_eq_of_subset_and_mem _
        ⟨Set.mem_iUnion.mpr ⟨m₀, ((Ω_seq m₀).embedded n).iota_mem_balls hb_star_mem⟩, by
          rw [← ((Ω_seq m₀).embedded n).commutes y hy0]
          exact (((Ω_seq m₀).Theta (n + 1)).minBall_mem_ancestors
            (((Ω_seq m₀).embedded n).im_subset hy0)).2⟩ ?_
      intro D ⟨hD, hyD⟩
      obtain ⟨m₁, hm1⟩ := Set.mem_iUnion.mp hD
      let m := max m₀ m₁
      have hy_m : y ∈ ((Ω_seq m).Phi n).im :=
        SegmentTree.mem_im_iff.mpr ⟨b, hPhi_mono_le n (le_max_left _ _) hm0, hyb⟩
      have hmin_eq := ((Ω_seq m).embedded n).commutes y hy_m
      rw [hstab_br m (le_max_left _ _), hiota_stable (le_max_left m₀ m₁) b_star hb_star_mem]
        at hmin_eq
      have hsub := ((Ω_seq m).Theta (n + 1)).minBall_subset_of_mem_ancestors
        (((Ω_seq m).embedded n).im_subset hy_m)
        ⟨hTheta_mono_le (n + 1) (le_max_right _ _) hm1, hyD⟩
      rwa [hmin_eq] at hsub
    · obtain ⟨m₀, hm0⟩ := Set.mem_iUnion.mp hb
      obtain ⟨m₁, hm1⟩ := Set.mem_iUnion.mp hB
      let m := max m₀ m₁
      have hm0' := hPhi_mono_le n (le_max_left m₀ m₁) hm0
      have hm1' := hTheta_mono_le (n + 1) (le_max_right m₀ m₁) hm1
      rw [hiota_lim_eq m n b hm0'] at hss
      obtain ⟨b', hb', hbiota, hrel⟩ :=
        ((Ω_seq m).embedded n).lift_superset b hm0' B hm1' hss
      refine ⟨b', Set.mem_iUnion.mpr ⟨m, hb'⟩, (hiota_lim_eq m n b' hb').trans hbiota, ?_⟩
      clear hbiota hb'
      induction hrel with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih =>
        exact ih.tail ⟨Set.mem_iUnion.mpr ⟨m, hstep.1⟩,
          Set.mem_iUnion.mpr ⟨m, hstep.2.1⟩, hstep.2.2⟩
  let Ω_lim : DynamicSequence W R g :=
    { Theta := Θ_lim
      Phi := Φ_lim
      omega := ω_lim
      f := f_lim
      f_ := f_lim_
      iota := ι_lim
      root_radius_one := fun n ↦ (Ω_seq 0).root_radius_one n
      root_disjoint := fun m n hmn ↦ (Ω_seq 0).root_disjoint m n hmn
      f_cont := hf_lim_cont
      tree_map := htree_map
      embedded := hemb_lim
      injOn_iota := fun n b₁ hb1 b₂ hb2 heq ↦ by
        obtain ⟨m₁, hm1⟩ := Set.mem_iUnion.mp hb1
        obtain ⟨m₂, hm2⟩ := Set.mem_iUnion.mp hb2
        let m := max m₁ m₂
        have hm1' := hPhi_mono_le n (le_max_left m₁ m₂) hm1
        have hm2' := hPhi_mono_le n (le_max_right m₁ m₂) hm2
        rw [hiota_lim_eq m n b₁ hm1', hiota_lim_eq m n b₂ hm2'] at heq
        exact (Ω_seq m).injOn_iota n hm1' hm2' heq
      omega_cont := fun n B₁ h1 B₂ h2 hsub ↦ (hdense_seq n).cont_union B₁ h1 B₂ h2 hsub
      comm_omega := fun n B hB ↦ by
        obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hB
        rw [hω_lim_eq m n B hm, hf_lim__eq m n B hm,
          hiota_lim_eq m n _ (((Ω_seq m).tree_map n).bijOn.mapsTo hm),
          hω_lim_eq m (n + 1) _
            (((Ω_seq m).embedded n).iota_mem_balls (((Ω_seq m).tree_map n).bijOn.mapsTo hm))]
        exact (Ω_seq m).comm_omega n B hm }
  refine ⟨Ω_lim, fun _ ↦ rfl, fun _ ↦ rfl, hdense_seq, hω_lim_eq, hf_lim__eq,
    hiota_lim_eq, hf_tendsto⟩

end SequenceLimit

end Papers.arxiv_2611_12499
